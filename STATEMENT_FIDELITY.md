# Statement Fidelity Audit — Pillar 1 (`01_Graded_SliceRank_Nilpotent_EG`)

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)
- **Version:** 1.0.0 (2026-12-14)
- **Lean Toolchain:** Lean `4.35.0` (zero Mathlib, `autoImplicit = false`, Palomar `module` headers)

## What is compared

`Challenge.lean` declares the target statements with placeholder proofs. `Solution.lean` supplies proof terms. The local script compares each listed theorem header through the text preceding the first `:=`, after trimming outer whitespace. This is a textual regression check for the current syntax. It does not compare the definitions used by the two files or prove equivalence of elaborated statements.

| # | Fully Qualified Target Name | Signature Match | Axiom Boundary |
| :---: | :--- | :--- | :--- |
| 1 | `GradedSliceRank.Palomar.ellenberg_gijswijt_F3_sharp` | Matching header text | `propext`, `Classical.choice`, `Quot.sound` |
| 2 | `GradedSliceRank.Palomar.ellenberg_gijswijt_F5_sharp` | Matching header text | `propext`, `Classical.choice`, `Quot.sound` |
| 3 | `GradedSliceRank.Palomar.ellenberg_gijswijt_F7_sharp` | Matching header text | `propext`, `Classical.choice`, `Quot.sound` |
| 4 | `GradedSliceRank.Palomar.ellenberg_gijswijt_universal_saving` | Matching header text | `propext`, `Classical.choice`, `Quot.sound` |
| 5 | `GradedSliceRank.Palomar.torus_reducible_all_dim_exp_decay` | Matching header text | `propext`, `Classical.choice`, `Quot.sound` |
| 6 | `GradedSliceRank.Palomar.unitriangular_U4_F3_beats_sabatini` | Matching header text | `propext`, `Classical.choice`, `Quot.sound` |
| 7 | `GradedSliceRank.Palomar.unitriangular_U5_F3_beats_sabatini` | Matching header text | `propext`, `Classical.choice`, `Quot.sound` |
| 8 | `GradedSliceRank.Palomar.unitriangular_U7_F3_beats_sabatini` | Matching header text | `propext`, `Classical.choice`, `Quot.sound` |
| 9 | `GradedSliceRank.Palomar.unitriangular_U8_F3_beats_sabatini` | Matching header text | `propext`, `Classical.choice`, `Quot.sound` |
| 10 | `GradedSliceRank.Palomar.unitriangular_U4_F5_palindromic_878066` | Matching header text | `propext`, `Classical.choice`, `Quot.sound` |
| 11 | `GradedSliceRank.Palomar.unitriangular_U4_F7_palindromic_61399` | Matching header text | `propext`, `Classical.choice`, `Quot.sound` |

## Reproducible checks

* [Dependency audit](scripts/check_dependencies.py) compares exact names and axiom sets in the live output from Lean.
* [Source screen and paired comparisons](scripts/verify_six_kernels.py) examine proof files and run two short examples. The lexical screen is a diagnostic aid. The kernel checks remain essential.
* [Tests](scripts/test_replay.py) reject missing tools, invalid proposition text, unexpected diagnostics and false positives from a stale success record.
