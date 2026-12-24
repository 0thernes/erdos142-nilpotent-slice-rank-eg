# Graded Matrix-Weight and Palindromic BCH Slice-Rank Bounds on Higher-Class Unitriangular Groups and Ellenberg–Gijswijt in Zero-Mathlib Lean 4

[Revised paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Reproduction guide](REPLICATION.md) · [Statement checks](STATEMENT_FIDELITY.md)

The finite Lean inequalities retain their constants. The paper separately explains how Cartesian powers remove a fixed prefactor. Floating-point projections for large matrix dimensions are numerical illustrations.

[CITATION.cff](CITATION.cff) and [VERSION](VERSION) identify the original 1.0.0 edition. The subsequent [software release v1.0.1](https://github.com/0thernes/erdos142-nilpotent-slice-rank-eg/releases/tag/v1.0.1) points to [commit 26f18aa7ae](https://github.com/0thernes/erdos142-nilpotent-slice-rank-eg/tree/26f18aa7ae23cd5576eda9f2f85a84908d1af149). The revised paper and replay checks on this branch postdate those tags. Include the commit you actually verified when reporting results.

## Verify the Lean dependencies

The 28 core declarations include 25 that use `Classical.choice`, two that use only `propext` and `Quot.sound`, and one with no axioms. All 11 comparator targets use `propext`, `Quot.sound` and `Classical.choice`.

Run these commands from the repository root with Lean 4.35.0 and Python 3.11 or later.

```sh
lake build
python3 -B scripts/test_dependencies.py
python3 -B scripts/check_dependencies.py
```

To run the complete Lean workflow including fresh kernel replay and the positive and negative controls, run `python3 -B scripts/verify_six_kernels.py --core`. The [replication guide](REPLICATION.md) describes the distinct scope of the extended run.

The [checker](scripts/check_dependencies.py) requires one exact report for each of 39 declarations in [VerifyAxioms.lean](VerifyAxioms.lean), including the 11 targets in [comparator.json](comparator.json). It fails on a missing or repeated report, a changed dependency set or a failed Lean process. This checks dependencies of these named declarations. Statement comparison and the mathematical interpretation of the hypotheses require separate review.

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [GitHub](https://github.com/0thernes)
- **Release Version:** `v1.0.0` (Zenodo DOI [`10.5281/zenodo.25225153`](https://doi.org/10.5281/zenodo.25225153) · SWHID `swh:1:snp:c9d0199bcbda76066efb3b734ce042935ded7567`) · **Status:** *Not peer reviewed*
- **License:** **Apache-2.0** (`LICENSE` governs the entire repository snapshot, including code, documentation, and included manuscript files).

## Scope: Selected Palomar Targets vs. Project-Level Theorems

### Selected Targets (`Challenge.lean` / `Solution.lean` / `comparator.json`, 11 declarations)
1. **Ellenberg–Gijswijt Cap-Set Formalization (`4` targets):** Formalizes the exponential cap-set theorem of Ellenberg and Gijswijt (*Ann. of Math.* 2017, `doi:10.4007/annals.2017.185.1.8`) in zero-Mathlib Lean 4.35.0, contributing explicit rational upper estimates `|A| ≤ 3 * 2.755105^n` in `𝔽_3^n`, `|A| ≤ 3 * 4.46158^n` in `𝔽_5^n`, `|A| ≤ 3 * 6.15621^n` in `𝔽_7^n` (explicit upper estimates rounding the optimal Chernoff bases `c_3 ≈ 2.75510461`, `c_5 ≈ 4.46157777`, `c_7 ≈ 6.15620486` upward, not optimality claims), plus universal strict exponential saving `c_p < p` for every odd prime `p ≥ 3`.
2. **All-Dimension Torus-Reducible Decay (`1` target):** Proves `|E| ≤ 3 * (2.755105 / 3)^d * (3m)^d` on `(ℤ/(3m)ℤ)^d` for every `m ≥ 1` and `d ≥ 0`. Here `TorusMidpointReducible (3*m) d E` is the hereditary distinct-endpoint condition: *every nonempty subset `B ⊆ E` contains a point `y ∈ B` that is the midpoint of no pair of distinct endpoints `x ≠ z` in `B` satisfying `x + z ≡ 2y (mod 3m)`*.
3. **Graded Matrix-Weight Unitriangular Specializations (`4` targets in `p = 3`):** Proves absolute right-3-AP-free cardinality bounds `|S| ≤ 3 * B^n` on `U_4(𝔽_3)^n` (`B = 474.24`), `U_5(𝔽_3)^n` (`B = 29691`), `U_7(𝔽_3)^n` (`B = 2634515671`), and `U_8(𝔽_3)^n` (`B = 3742593812185`).
4. **Palindromic BCH Unitriangular Specializations (`2` targets in `p ∈ {5, 7}`):** Proves absolute right-3-AP-free cardinality bounds `|S| ≤ 3 * 8780.66^n` on `U_4(𝔽_5)^n` and `|S| ≤ 3 * 61399^n` on `U_4(𝔽_7)^n`.

### Additional Project-Level Theorems (`GradedSliceRank/`, outside `comparator.json`)
Alongside the 11 selected specializations above, the library modules in `GradedSliceRank/` also prove the general arbitrary-class graded theorem (`unitriangular_graded_chernoff`), graded specializations for `U_4(𝔽_5)` and `U_5(𝔽_5)`, the general all-primes `p ≥ 5` palindromic BCH theorem (`unitriangular_U4_palindromic_chernoff`), and the non-superadditivity lemma `palWt_10_19_not_superadditive`.

## Substantiated Benchmark Comparisons

### 1. Comparison Against Sabatini's Class-2 Subgroup Coset Bound (`arXiv:2611.14464`)
In `U_d(𝔽_p)` (order `p^{dim}` with `dim = d(d-1)/2`, nilpotency class `d - 1`), partitioning `{0, …, d-1}` into three balanced blocks yields a largest nilpotency class-2 subgroup of dimension `k = ⌊d²/3⌋`. Applying Sabatini's class-2 Baer–Ellenberg–Gijswijt bound (`arXiv:2611.14464`) to cosets of such a subgroup yields the exponential base `B_Sab(d, p) = p^{dim - k} * c_p^k`, where `c_3 ≈ 2.7551046130`, `c_5 ≈ 4.4615777657`, and `c_7 ≈ 6.1562048632` are the exact Ellenberg–Gijswijt optimal bases:

| Group `U_d(𝔽_p)` | `dim` | `k = ⌊d²/3⌋` | Sabatini Class-2 Base `p^{dim-k} c_p^k` | Selected Lean Base `B` | Ratio `B / B_Sab` | Selected Lean Declaration |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `U_4(𝔽_3)` | 6 | 5 | `476.224` | `474.24` | `0.995833` | `unitriangular_U4_F3_beats_sabatini` |
| `U_5(𝔽_3)` | 10 | 8 | `29,877.707` | `29,691` | `0.993751` | `unitriangular_U5_F3_beats_sabatini` |
| `U_7(𝔽_3)` | 21 | 16 | `2,678,032,088.574` | `2,634,515,671` | `0.983751` | `unitriangular_U7_F3_beats_sabatini` |
| `U_8(𝔽_3)` | 28 | 21 | `3,826,033,387,889.865` | `3,742,593,812,185` | `0.978192` | `unitriangular_U8_F3_beats_sabatini` |
| `U_4(𝔽_5)` | 6 | 5 | `8,839.187` | `8,780.66` | `0.993379` | `unitriangular_U4_F5_palindromic_878066` |
| `U_4(𝔽_7)` | 6 | 5 | `61,896.110` | `61,399` | `0.991969` | `unitriangular_U4_F7_palindromic_61399` |

### 2. Comparison Against Evaluated Superadditive Matrix-Coordinate Gradings on `U_4(𝔽_p)`
An *admissible superadditive matrix-coordinate grading* on `U_4(𝔽_p)` assigns non-negative real weights `w(i, j)` (`0 ≤ i < j < 4`) satisfying `w(i, k) ≥ w(i, j) + w(j, k)` for every `0 ≤ i < j < k < 4` (in particular, `w(0,2) ≥ w(0,1)+w(1,2)`, `w(1,3) ≥ w(1,2)+w(2,3)`, and `w(0,3) ≥ max(w(0,1)+w(1,3), w(0,2)+w(2,3))`). Numerical evaluation of selected admissible gradings in this symmetric superadditive cone (`w(0,1)=w(1,2)=w(2,3)=a`, `w(0,2)=w(1,3)=b ≥ 2a`, `w(0,3) ≥ a+b`) gives benchmark bases approximately `8782.185` for `U_4(𝔽_5)` and `61409.57` for `U_4(𝔽_7)`. These are evaluated values, not proved lower bounds over every grading in the cone. Our selected Lean declarations certify the absolute upper bounds `3 * 8780.66^n` and `3 * 61399^n` using subadditive palindromic BCH weights (`(a,b)=(10,19)` and `(8,15)`), whose exponential bases are smaller than the evaluated superadditive benchmarks. The separate Cartesian-power argument removes the fixed factor 3 in prose. Novelty beyond these explicit comparisons has not been established.

## Verification Summary (Palomar CI vs. Local Self-Assessment)

The [registered v1 record](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000037&version=1) binds commit `2639936cdf191e74068cafc111ccd458d139a2a1` and selected declarations. It records editorial warnings about novelty, omitted prefactors, and the cone-wide comparison. This revised README and source address those warnings without changing the historical registration.

- **Palomar Registry Mechanical Verification:** Prior submission `kbx5yfxne5ya` (`PalomarSubmission` run `49483914068`, `1m 51s`) passed mechanical verification across all 11 selected declarations using Lean `4.35.0`, `con-ron` (from Lean `4.37.0-rc2`), and `NanoDa`.
- [Historical verification record](audit_artifacts/six_kernel_report.json). The Lean build and the two checker modes use Lean's kernel. The archived runs also cover three external tools. The attempted `lean4lean` run failed to read the file header.
- **Axioms:** All 11 selected declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms.

## Honest Boundary Notice

- **Erdős Problem #142 remains OPEN.** This repository is an unrefereed research formalization produced with disclosed AI assistance under human direction. See `CLAIMS.md` and `LIMITATIONS.md`.
