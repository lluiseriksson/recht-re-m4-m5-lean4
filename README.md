# Complete Resolution of the Recht-Re Noncommutative AM-GM Conjecture at Degrees 4 and 5

Exact rational noncommutative sum-of-squares (NC-SOS) certificates, exact rational Farkas dual refutation, pure-stdlib zero-float verification, and Lean 4.36.0 formalization resolving the Recht-Re (COLT 2012) noncommutative arithmetic-geometric mean (AM-GM) conjecture for every degree `m = 4` (`n >= 4`) and `m = 5` (`n >= 5`).

## Main Results

For positive semidefinite matrices `A_1, ..., A_n` with `||A_i|| <= 1`, let `S_m(A)` be the elementary symmetric noncommutative polynomial of degree `m` (averaged over ordered `m`-tuples of distinct indices) and `P_m(A)` the symmetric power mean `1/n^m * (sum_i A_i)^m`. The Recht-Re conjecture asks whether `||S_m(A)|| <= ||P_m(A)||` for all `n >= m`.

| Theorem | Degree `m` | Regime `n` | Certified Statement | Certificate Type |
| :--- | :---: | :---: | :--- | :--- |
| **Theorem 1** | `4` | `n = 4` and all `n >= 5` | `S_4(A) <= P_4(A)` (`lambda_1 = 1`) | Exact `Q` (`21 x 21` `LDL^T`) + Exact `Q(n)` (25 Bareiss minors) |
| **Theorem 2** | `4` | `n = 4` and all `n >= 5` | `S_4(A) >= -lambda_2 P_4(A)` with `lambda_2 <= 15/16` (`n=4`), `(3n+7)/(10(n-2))` (`n>=5`) | Exact `Q` (`21 x 21` `LDL^T`) + Exact `Q(n)` (26 Bareiss minors) |
| **Theorem 3** | `5` | `n = 5` and all `n >= 6` | `S_5(A) <= P_5(A)` (`lambda_1 = 1`) | Exact `Q` (`31 x 31` `LDL^T`) + Exact `Q(n)` (25 Bareiss minors) |
| **Theorem 4a** | `5` | `n = 6` and all `n >= 7` | `S_5(A) >= -lambda_2 P_5(A)` with `lambda_2 <= 19/20` (`n=6`), `(2n+7)/(5(n-2))` (`n>=7`) | Exact `Q` (`43 x 43` `LDL^T`) + Exact `Q(n)` (26 Bareiss minors) |
| **Theorem 4b** | `5` | `n = 5` | `lambda_2^(5)(5) >= 7444/6193 > 6/5 > 1` (unique degree-5 violation) | Exact `Q` unsymmetrized `31 x 31` Farkas dual (6 PD moment blocks) |
| **Theorem 5** | `4` | all `n >= 4` | Pure degree-`<= 4` NC-SOS is infeasible; degree-5 cancellation iff `Y_r|_{deg 2} = Y_B|_{deg 2}` | Exact algebraic proof + Lean 4.36.0 |
| **Proposition 6** | `4` | all `n >= 4` | Rank-1 witness `A_i in B_n` attains Rayleigh quotient `-27/256` for all `n >= 4` | Exact symbolic witness + Lean 4.36.0 |

## Repository Structure

- `src/certs_data.py`: All 9 exact rational certificates (`Q` and `Q(n)`) stored purely as integer tuples (0 floating-point literals).
- `src/verify_zero_float.py`: Self-contained verifier using ONLY the Python standard library (`ast`, `collections`, `fractions`, `math`). Performs an AST audit asserting `0` floats, `0` scientific-notation literals, and `0` numeric library imports across `src/certs_data.py` and `src/verify_zero_float.py`, then checks all 9 certificates via exact `Q` `LDL^T`, fraction-free Bareiss minors in `Z[n]`, exact shifted-polynomial positivity, and exact polynomial-identity interpolation over all 76 `S_n` word orbits.
- `tests/test_certificates.py`: 18-test verification suite including 3 adversarial red-team controls (perturbed Gram entries, non-PD matrix injection, perturbed Farkas dual moment).
- `lean/`: Zero-Mathlib (`Init`-only) Lean 4.36.0 formalization:
  - `lean/RechtReCore.lean`: 17 audited structural and algebraic theorems (`polyEval_pos_for_all_ge`, `nc_sos_pos` [0 axioms], `farkas_weak_duality`, `degree_five_unique_split`, `pure_degree_four_obstruction`, `rank1_witness_m4_identities`, dimension & envelope bounds).
  - `lean/RechtReCerts.lean`: Kernel-checked (`by decide`, zero `native_decide`, zero `sorry`) all-`n >= n_0` positivity of all 134 exact integer polynomials (32 common denominators and 102 positive-content-reduced Bareiss leading principal minors) across all 4 infinite families.
  - `lean/AuditAxioms.lean`: Axiom audit confirming all 21 theorems depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `paper/`: Self-contained LaTeX manuscript (`main.tex`), compiled PDF (`main.pdf`), and 300-DPI figures (`figures/`).

## Quick Verification

### 1. Zero-Float Pure-Stdlib Python Verification
```bash
python3 -u src/verify_zero_float.py
pytest -W error -v tests/test_certificates.py
```

### 2. Lean 4.36.0 Build and Axiom Audit
```bash
cd lean
lake build
lake env lean AuditAxioms.lean
```

### 3. Recompile LaTeX Manuscript
```bash
cd paper
pdflatex -interaction=nonstopmode main.tex
pdflatex -interaction=nonstopmode main.tex
```

## License

MIT License (see `LICENSE`).
