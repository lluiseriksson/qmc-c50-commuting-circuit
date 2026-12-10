# Breaking the 0.621 Barrier for Quantum Max-Cut Without Matchings

**Oblate 3D Gaussian Rounding, Antipodally-Conjugate Pythagorean Tangent Frames, and Depth-1 Commuting Pauli Circuits**

Author: Lluis Eriksson (December 2026)

## Main Certified World Records (`C_50` Quantum Max-Cut)

Directly from polynomial-time **Lasserre level-2 star monogamy** ($\sum_{j \neq i} z_{ij} \le 1$, $z_{ij} = \max(0, (-1-3s_{ij})/2)$) with **zero matching rounding, zero odd-set polytopes, zero Kikuchi hierarchy, and zero algorithm mixing**, our single deterministic depth-1 commuting Pauli-rotation circuit achieves:

| Regime | $\kappa$ | Frame $(\sin\psi, \cos\psi)$ | $\lambda$ | Certified Exact-$\mathbb{Q}$ Bound | Exact Infimum | Covering Intervals |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **General Weighted (Oblate)** | $4/5$ | $(28/53, 45/53)$ | $79/1000$ | **$\mathbf{15539/25000 = 0.62156}$** | $0.62157292$ | $1{,}897$ |
| **General Weighted (Isotropic)** | $1$ | $(60/109, 91/109)$ | $2/25$ | **$\mathbf{497/800 = 0.62125}$** | $0.62126480$ | $1{,}302$ |
| **Triangle-Free Weighted** | $7/10$ | $(1/\sqrt{2}, 1/\sqrt{2})$ | $31/500$ | **$\mathbf{7821/12500 = 0.62568 > 5/8}$** | $0.62570072$ | $289$ |

## Verification Artifacts

1. **AST-Audited Zero-Float Exact-$\mathbb{Q}$ Verifier (`python/verify_zero_float.py` & `tests/test_verify_zero_float.py`):**
   - `pytest -v tests/test_verify_zero_float.py` passes **7/7 tests** (`AST_AUDIT = (0, 0, 0)`: zero float literals, zero `float()` calls, zero `numpy`/`scipy`/`sympy` imports).
   - Independently recomputes Machin's $\pi$ bracket (width $< 7.1 \times 10^{-37}$) and all Wallis-binomial Mehler–Hermite coefficients ($K_{\max}=26$, $R_{\mathrm{Wallis}}=36$), verifies all $3{,}488$ gap-free rational subintervals across $s \in [-1, 1/3]$, verifies an exact $\mathbb{Q}[i]$ $2^4$-dimensional lab-frame $K_4$ statevector across all 6 edges and all 9 local Pauli expectations, and validates 3 hostile tamper controls.
2. **Pure `Init`-Only Lean 4.36.0 Formalization (`lean/QmcC50Commuting.lean`):**
   - `cd lean && lake build && lake env lean AuditAxioms.lean` builds **27/27 theorems** under `-DwarningAsError=true` with **`0 sorryAx`**, **`0 Classical.choice`**, **`0 Quot.sound`**, and **`0 Lean.ofReduceBool`** (12 zero-axiom + 15 `[propext]`-only theorems).
   - Proves the all-$n$ simultaneous structural induction for fixed-sign triangle positivity ($\langle Z_i Z_j \rangle_U \ge C_{i\setminus j} C_{j\setminus i}$, $0 \le \langle Y_i Y_j \rangle_U \le 1 - \langle Z_i Z_j \rangle_U$), universal symbolic antipodal frame identities, exact $2^4$ $\mathbb{Z}[i]$ $K_4$ Pauli formulas, unequal-norm singlet kink PSD witness, and all strict rational world-record inequalities.
3. **Manuscript & Vector Figures:** `paper/paper.tex`, `paper/paper.pdf` (12 pp., 0 warnings, 0 overfull hboxes), `figures/fig{1,2,3}_*.pdf`.

## License

MIT License (see `LICENSE`).
