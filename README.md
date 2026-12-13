# Complete Resolution of the Recht-Re Noncommutative AM-GM Conjecture at Degrees 4 and 5

Exact rational noncommutative sum-of-squares (NC-SOS) certificates, constructive exact 31x31 truncated-GNS matrix counterexample and Farkas dual refutation, pure-stdlib zero-float verification, and Init-only Lean 4.36.0 formalization resolving the Recht-Re (COLT 2012) noncommutative arithmetic-geometric mean (AM-GM) conjecture for every degree `m = 4` (`n >= 4`) and `m = 5` (`n >= 5`).

## Main Results

For bounded positive semidefinite operators `A_1, ..., A_n >= 0` normalized to the operator spectrahedron `B_n := { (A_1, ..., A_n) : A_i >= 0, sum_i A_i <= n I }`, let `Etilde_{n,m}(A_1, ..., A_n)` denote the distinct-index product average `((n-m)!/n!) sum_{i_1,...,i_m distinct} A_{i_1} ... A_{i_m}`. By homogeneity, the Recht-Re operator-norm conjecture `||Etilde_{n,m}(A)||_op <= ||((1/n) sum_i A_i)^m||_op` is equivalent to the two-sided Loewner inequality `-I <= Etilde_{n,m}(A) <= I` on `B_n`.

| Result | Degree `m` | Regime `n` | Certified Statement on `B_n` | Certificate Type |
| :--- | :---: | :---: | :--- | :--- |
| **Theorem 1.1** | `4` | `n = 4` and all `n >= 5` | `Etilde_{n,4}(A) <= I` (`lambda_1 = 1`) | Exact `Q` (`21 x 21` `LDL^T`) + Exact `Q(n)` (25 Bareiss minors + symbolic `Z[n]` 76-orbit proof) |
| **Theorem 1.2** | `4` | `n = 4` and all `n >= 5` | `Etilde_{n,4}(A) >= -gamma_4(n) I > -I` with `gamma_4(4) = 15/16`, `gamma_4(n) = (3n+7)/(10(n-2))` (`n >= 5`); rank-1 witness `-27/256` for all `n >= 4` | Exact `Q` (`21 x 21` `LDL^T`) + Exact `Q(n)` (26 Bareiss minors + symbolic `Z[n]` 76-orbit proof) |
| **Theorem 1.3** | `5` | `n = 5` and all `n >= 6` | `Etilde_{n,5}(A) <= I` (`lambda_1 = 1`) | Exact `Q` (`31 x 31` `LDL^T`) + Exact `Q(n)` (25 Bareiss minors + symbolic `Z[n]` 76-orbit proof) |
| **Theorem 1.4(a)** | `5` | `n = 6` and all `n >= 7` | `Etilde_{n,5}(A) >= -gamma_5(n) I > -I` with `gamma_5(6) = 19/20`, `gamma_5(n) = (2n+7)/(5(n-2))` (`n >= 7`) | Exact `Q` (`43 x 43` `LDL^T`) + Exact `Q(n)` (26 Bareiss minors + symbolic `Z[n]` 76-orbit proof) |
| **Theorem 1.4(b)** | `5` | `n = 5` | Explicit `31 x 31` matrices `(A_1,...,A_5) in int(B_5)` attaining Rayleigh quotient `-7444/6193 < -6/5 < -1` (unique degree-5 violation; zero Positivstellensatz dependence) + exact `31 x 31` Farkas dual `lambda_2 >= 7444/6193` | Constructive truncated GNS (`M_r = G^{-1} H_r`, 120 permutations exact) + 6 PD `31 x 31` moment blocks |
| **Proposition 1.5** | `4` | all `n >= 4` | Pure degree-`<= 4` NC-SOS is infeasible; degree-5 cancellation iff `Y_r|_{deg 2} = Y_B|_{deg 2}` | Elementary algebraic proof + Lean 4.36.0 |

## Repository Structure

- `src/certs_data.py`: All 9 exact rational certificates (`Q` and `Q(n)`) stored purely as integer tuples (0 floating-point literals).
- `src/verify_zero_float.py`: Self-contained verifier using ONLY the Python standard library (`ast`, `collections`, `fractions`, `itertools`, `math`, `os`, `sys`). Enforces an automated AST gate (`AST=(0, 0, 0)`), asserts explicit matrix symmetry, proves all 4 infinite families directly via fraction-free Bareiss leading principal minors in `Z[n]` and exact symbolic `Z[n]` verification of all 76 `S_n` word orbits (zero interpolation), runs unsymmetrized full-matrix brute-force word checks on all 4 base cases and at both `n_0` and `n_0 + 1` for every infinite family (up to `73 x 73` and `37,449` words at `n = 8`), verifies the `6 x (31 x 31)` Farkas dual, and directly multiplies all 120 permutations of the explicit `31 x 31` GNS rational matrix counterexample (`Rayleigh = -7444/6193`).
- `tests/test_certificates.py`: 25-test verification suite including 5 adversarial red-team controls (corrupted bound, negated Gram pivot, lowered `n_0` shift, perturbed Farkas dual moment, and asymmetric matrix rejection).
- `lean/`: Zero-Mathlib (`Init`-only) Lean 4.36.0 formalization:
  - `lean/RechtReCore.lean`: 18 audited structural and algebraic theorems (`polyEval_pos_for_all_ge`, `nc_sos_pos` [0 axioms], `gns_degree_five_exact_identity` [0 axioms], `farkas_weak_duality`, `degree_five_unique_split`, `degree_five_cancellation_eq`, `degree_four_diagonal_word_unique_split` [0 axioms], `pure_degree_four_obstruction`, `rank1_witness_m4_identities`, dimension and envelope bounds).
  - `lean/RechtReCerts.lean`: Kernel-checked (`by decide`, zero `native_decide`, zero `sorry`) all-`n >= n_0` positivity of all 134 exact integer polynomials (32 common denominators and 102 positive-content-reduced Bareiss leading principal minors) across all 4 infinite families.
  - `lean/AuditAxioms.lean`: Axiom audit confirming all 22 theorems depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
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
