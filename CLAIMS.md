# Claims Ledger — Pillar 1 (`01_Graded_SliceRank_Nilpotent_EG`)

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA, ORCID [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))
- **Status:** *Not peer reviewed.* Preprint + machine-checked formalization (`v1.0.0`, 2026-12-14).
- **Global Benchmark Matrix Rows Addressed:** M18, M28, M33

## A. Machine-Checked Lean 4.35.0 Kernel Theorems (Zero Mathlib)

- `ellenberg_gijswijt_F3_sharp`: `|A| <= 3 * 2.755105^n` for every 3-AP-free `A <= F_3^n`.
- `ellenberg_gijswijt_F5_sharp`: `|A| <= 3 * 4.46158^n` for every 3-AP-free `A <= F_5^n`.
- `ellenberg_gijswijt_F7_sharp`: `|A| <= 3 * 6.15621^n` for every 3-AP-free `A <= F_7^n`.
- `ellenberg_gijswijt_universal_saving`: strict exponential saving `c_p < p` for EVERY odd prime `p >= 3`.
- `torus_reducible_all_dim_exp_decay`: unconditional exponential decay on `(Z/(3m)Z)^d` for all `d, m >= 1`.
- `unitriangular_U4_F3_beats_sabatini`, `unitriangular_U5_F3_beats_sabatini`, `unitriangular_U7_F3_beats_sabatini`, `unitriangular_U8_F3_beats_sabatini`: graded matrix-weight slice-rank bounds strictly beating Sabatini's class-2 barrier across nilpotency classes 3, 4, 6, and 7.
- `unitriangular_U4_F5_palindromic_878066`, `unitriangular_U4_F7_palindromic_61399`: palindromic BCH subadditive bounds with exponential bases below the stated Sabatini class-2 benchmark and the evaluated superadditive matrix-coordinate gradings. This is not a proved infimum comparison over the full grading cone. Selected absolute bounds retain the factor 3; see the separate Cartesian-power argument in the paper.

## B. Independent Exact Computational Certificates and Oracle Checks

- `scripts/oracle_verify.py` (`audit_artifacts/oracle_report.json`): independent exact integer Chernoff checks for F_3/F_5/F_7, all 15 odd primes p in [3, 53], all 6 unitriangular groups, palindromic BCH subadditive vs superadditive comparisons, and 800 randomized F_p identity trials (all PASS).

## C. Explicit Non-Claims (Open Problems)

- **Erdos Problem #142 remains OPEN.** Nothing in this package claims an asymptotic formula for integer `r_k(N)`.
- No external peer review, journal acceptance, or unissued DOI is claimed.
