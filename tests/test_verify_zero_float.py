"""
Pytest Suite + AST Zero-Float Audit + Hostile Tamper Controls for
QMC C_50 Depth-1 Commuting Circuit Exact-Q Verification.
"""
import ast
import copy
import json
from fractions import Fraction
from pathlib import Path
import pytest

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "python"))
import verify_zero_float as vzf


CERT_PATH = Path(__file__).resolve().parent.parent / "data" / "qmc_c50_exact_certificate.json"


def test_ast_zero_float_audit():
    """Verify verify_zero_float.py contains ZERO float literals, ZERO float() calls, and ZERO float-library imports."""
    src = Path(vzf.__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_literals = 0
    float_calls = 0
    banned_imports = 0
    banned_mods = {"numpy", "scipy", "sympy", "mpmath", "decimal", "cmath"}

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_mods:
                    banned_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_mods:
                banned_imports += 1

    assert (float_literals, float_calls, banned_imports) == (0, 0, 0), (
        f"AST_AUDIT failed: {(float_literals, float_calls, banned_imports)}"
    )


def test_pillar1_and_pillar2_all_three_world_records():
    """Full independent zero-float recomputation & interval tiling audit of all 3 regimes."""
    res = vzf.run_all_verifications(CERT_PATH)
    assert res["General_Oblate_k4_5"]["target"] == "15539/25000"
    assert res["General_Isotropic_k1"]["target"] == "497/800"
    assert res["TriFree_Oblate_k7_10"]["target"] == "7821/12500"
    assert Fraction(7821, 12500) > Fraction(5, 8)


def test_pillar3_exact_k4_lab_frame_qi():
    """Exact Q[i] 2^4=16 lab-frame quantum statevector Pauli check on all 6 edges of K_4."""
    assert vzf.verify_exact_k4_statevector_qi() is True


def test_pillar4_antipodal_and_unequal_norm():
    """Exact Pythagorean frame identities, antipodal symmetry, and unequal-norm kink witness."""
    assert vzf.verify_pillar4_exact_identities() is True


def test_hostile_tamper_gap_in_tiling():
    """Hostile tamper: dropping a single covering subinterval MUST fail immediately."""
    cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    bad = copy.deepcopy(cert)
    bad["regimes"]["TriFree_Oblate_k7_10"]["r1_intervals"].pop(10)
    with pytest.raises(AssertionError):
        vzf.verify_certificate_dict(bad, recompute_series=False)


def test_hostile_tamper_inflated_target():
    """Hostile tamper: inflating General_Oblate target above true minimum MUST fail."""
    cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    bad = copy.deepcopy(cert)
    # Bypass expected_targets check by testing eval_series directly against inflated target 622/1000
    reg = bad["regimes"]["General_Oblate_k4_5"]
    reg["target_alpha"] = [622, 1000]
    with pytest.raises(AssertionError):
        vzf.verify_certificate_dict(bad, recompute_series=False)


def test_hostile_tamper_non_orthonormal_frame():
    """Hostile tamper: breaking sin^2(psi) + cos^2(psi) == 1 MUST fail."""
    cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    bad = copy.deepcopy(cert)
    bad["regimes"]["General_Oblate_k4_5"]["sin_psi"] = [29, 53]
    with pytest.raises(AssertionError):
        vzf.verify_certificate_dict(bad, recompute_series=False)
