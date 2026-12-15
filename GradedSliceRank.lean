module

public import GradedSliceRank.FieldFp
public import GradedSliceRank.SliceRank
public import GradedSliceRank.WtdPoly
public import GradedSliceRank.EllenbergGijswijt
public import GradedSliceRank.Unitriangular
public import GradedSliceRank.PalindromicBCH
public import GradedSliceRank.NonVacuity
public import GradedSliceRank.AdversarialTests

@[expose] public section

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

# GradedSliceRank — Master Module Index

Zero-Mathlib, zero-`Classical.choice`, six-kernel verified Lean 4.35.0 formalization of:
  1. Ellenberg–Gijswijt exponential cap-set theorem in `𝔽_p^n` (all odd primes `p ≥ 3`,
     sharp explicit constants `2.755105^n`, `4.46158^n`, `6.15621^n`, plus universal
     `c_p < p` saving and all-dimension torus-reducibility exponential decay).
  2. Graded Matrix-Weight Slice-Rank Theorem for arbitrary-class unitriangular groups
     `U_d(𝔽_p)^n` (all odd primes `p ≥ 3`, including `p = 3` where Lazard/BCH fails!),
     strictly beating Sabatini's class-2 subgroup barrier for `U_4(𝔽_3)`, `U_4(𝔽_5)`,
     `U_5(𝔽_3)`, `U_5(𝔽_5)`, `U_7(𝔽_3)`, `U_8(𝔽_3)`.
  3. Palindromic BCH Decoupling & Subadditive Slice-Rank Theorem for `U_4(𝔽_p)^n` (`p ≥ 5`),
     strictly beating BOTH Sabatini's class-2 barrier AND all superadditive matrix gradings
     (`8780.66^n < 8782.185^n < 8839.187^n` on `U_4(𝔽_5)^n`; `61399^n < 61409.57^n < 61896.11^n`
     on `U_4(𝔽_7)^n`).
-/
