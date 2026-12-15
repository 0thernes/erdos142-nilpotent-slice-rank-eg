# Statement Fidelity Audit — Pillar 1 (`01_Graded_SliceRank_Nilpotent_EG`)

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)
- **Version:** 1.0.0 (2026-12-14)
- **Lean Toolchain:** Lean `4.35.0` (zero Mathlib, `autoImplicit = false`, Palomar `module` headers)

## Isolated Palomar Specification

All 11 headline theorems are declared in the zero-import file `Challenge.lean`
using completely self-contained definitions (no external imports, no implicit axioms,
no division-by-zero junk values, no empty-set vacuity) and proved byte-for-byte with
matching type signatures in `Solution.lean`.

| # | Fully Qualified Target Name | Signature Match | Axiom Boundary |
| :---: | :--- | :--- | :--- |
| 1 | `GradedSliceRank.Palomar.ellenberg_gijswijt_F3_sharp` | `Challenge.lean` == `Solution.lean` (byte-exact) | Standard axioms only (`<= [propext, Classical.choice, Quot.sound]`) |
| 2 | `GradedSliceRank.Palomar.ellenberg_gijswijt_F5_sharp` | `Challenge.lean` == `Solution.lean` (byte-exact) | Standard axioms only (`<= [propext, Classical.choice, Quot.sound]`) |
| 3 | `GradedSliceRank.Palomar.ellenberg_gijswijt_F7_sharp` | `Challenge.lean` == `Solution.lean` (byte-exact) | Standard axioms only (`<= [propext, Classical.choice, Quot.sound]`) |
| 4 | `GradedSliceRank.Palomar.ellenberg_gijswijt_universal_saving` | `Challenge.lean` == `Solution.lean` (byte-exact) | Standard axioms only (`<= [propext, Classical.choice, Quot.sound]`) |
| 5 | `GradedSliceRank.Palomar.torus_reducible_all_dim_exp_decay` | `Challenge.lean` == `Solution.lean` (byte-exact) | Standard axioms only (`<= [propext, Classical.choice, Quot.sound]`) |
| 6 | `GradedSliceRank.Palomar.unitriangular_U4_F3_beats_sabatini` | `Challenge.lean` == `Solution.lean` (byte-exact) | Standard axioms only (`<= [propext, Classical.choice, Quot.sound]`) |
| 7 | `GradedSliceRank.Palomar.unitriangular_U5_F3_beats_sabatini` | `Challenge.lean` == `Solution.lean` (byte-exact) | Standard axioms only (`<= [propext, Classical.choice, Quot.sound]`) |
| 8 | `GradedSliceRank.Palomar.unitriangular_U7_F3_beats_sabatini` | `Challenge.lean` == `Solution.lean` (byte-exact) | Standard axioms only (`<= [propext, Classical.choice, Quot.sound]`) |
| 9 | `GradedSliceRank.Palomar.unitriangular_U8_F3_beats_sabatini` | `Challenge.lean` == `Solution.lean` (byte-exact) | Standard axioms only (`<= [propext, Classical.choice, Quot.sound]`) |
| 10 | `GradedSliceRank.Palomar.unitriangular_U4_F5_palindromic_878066` | `Challenge.lean` == `Solution.lean` (byte-exact) | Standard axioms only (`<= [propext, Classical.choice, Quot.sound]`) |
| 11 | `GradedSliceRank.Palomar.unitriangular_U4_F7_palindromic_61399` | `Challenge.lean` == `Solution.lean` (byte-exact) | Standard axioms only (`<= [propext, Classical.choice, Quot.sound]`) |

## Anti-Loophole Checklist

- Zero `sorry`, `admit`, `native_decide`, `decide +native`, `bv_decide`, `partial`, `unsafe`, or custom `axiom` declarations in any proof file (intentional `by sorry` appears exclusively in the isolated problem statement file `Challenge.lean`).
- Exact signature parity between `Challenge.lean` and `Solution.lean` is checked automatically by `scripts/verify_six_kernels.py` (`11/11` PASS).
- Live negative tamper test (mutating a theorem statement to a false bound and verifying Lean kernel rejection) is executed on every audit run (PASS).
