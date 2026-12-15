module

@[expose] public section

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

# Isolated Palomar Statement File (`Challenge.lean`)

Zero-import, self-contained statement specification for the 11 Palomar-selected targets:
  1. Four Ellenberg–Gijswijt cap-set upper estimates in `𝔽_p^n`: explicit rational upper estimates
     `|A| ≤ 3 * 2.755105^n` (`p = 3`), `|A| ≤ 3 * 4.46158^n` (`p = 5`), `|A| ≤ 3 * 6.15621^n`
     (`p = 7`), and the universal exponential saving `c_p < p` for all odd primes `p ≥ 3`.
  2. All-dimension exponential decay of hereditarily midpoint-reducible sets on `(ℤ/(3m)ℤ)^d`
     (where every nonempty subset `B ⊆ E` contains a point `y ∈ B` that is the midpoint of no pair
     of distinct endpoints `x ≠ z` in `B`, `x + z ≡ 2y (mod 3m)`).
  3. Four graded matrix-weight right-3-AP-free specializations in characteristic `p = 3`:
     `U_4(𝔽_3)^n` (`474.24^n`), `U_5(𝔽_3)^n` (`29691^n`), `U_7(𝔽_3)^n` (`2634515671^n`), and
     `U_8(𝔽_3)^n` (`3742593812185^n`).
  4. Two palindromic BCH right-3-AP-free specializations: `U_4(𝔽_5)^n` (`8780.66^n`) and
     `U_4(𝔽_7)^n` (`61399^n`).

Note: The general arbitrary-class graded theorem (`GradedSliceRank.unitriangular_graded_chernoff`),
additional `p = 5` graded specializations (`U_4(𝔽_5)`, `U_5(𝔽_5)`), and the general all-primes
`p ≥ 5` palindromic BCH theorem (`GradedSliceRank.unitriangular_U4_palindromic_chernoff`) are
project-level theorems proved in `GradedSliceRank/` alongside these 11 selected targets.

NOTE: Intentional `by sorry` proof placeholders appear ONLY in the theorem statements of this
isolated challenge specification file (`Challenge.lean`). Zero `sorry` appears in any definition,
and every single theorem is discharged with zero `sorry` in `Solution.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GradedSliceRank.Palomar

/-- Elementary primality predicate on `Nat`. -/
def IsPrimeNat (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- A list `A` of vectors in `𝔽_p^n` is 3-AP-free iff `x + z ≡ 2y (mod p)` implies `x = y = z`. -/
def Is3APFreeFp (p n : Nat) (A : List (Fin n → Fin p)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
    (∀ j : Fin n, ((x j).val + (z j).val) % p = ((y j).val + (y j).val) % p) → x = y ∧ y = z

/-- Midpoint-reducible subset `E` of the discrete `d`-dimensional torus `(ℤ/Mℤ)^d`. -/
def TorusMidpointReducible (M d : Nat) (E : List (Fin d → Fin M)) : Prop :=
  ∀ B : List (Fin d → Fin M), B ≠ [] → (∀ x ∈ B, x ∈ E) →
    ∃ y ∈ B, ∀ x ∈ B, ∀ z ∈ B, x ≠ z →
      ¬ (∀ j : Fin d, ((x j).val + (z j).val) % M = (2 * (y j).val) % M)

/-- Canonical strictly upper-triangular index pairs `(i, j)` with `0 ≤ i < j < d`. -/
def upperPairs (d : Nat) : List (Nat × Nat) :=
  (List.range d).flatMap (fun i => ((List.range d).filter (fun j => decide (i < j))).map (fun j => (i, j)))

/-- Coordinate dimension `dim(U_d) = d * (d - 1) / 2`. -/
def dimU (d : Nat) : Nat := (upperPairs d).length

/-- Extract the coordinate index of `(i, j)` in `upperPairs d`, returning `none` if not present. -/
def findPairIdxAux (target : Nat × Nat) : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | x :: xs, pos => if x == target then some pos else findPairIdxAux target xs (pos + 1)

/-- Strictly upper-triangular entry `(i, j)` of `A : Fin (dimU d) → Fin p` (`0` if `¬(i < j < d)`). -/
def utEntryVal {p d : Nat} (A : Fin (dimU d) → Fin p) (i j : Nat) : Nat :=
  match findPairIdxAux (i, j) (upperPairs d) 0 with
  | some idx => if h : idx < dimU d then (A ⟨idx, h⟩).val else 0
  | none => 0

/-- Identity matrix `I = I + 0` in `U_d(𝔽_p)`. -/
def utOne (p d : Nat) (hp : 0 < p) : Fin (dimU d) → Fin p :=
  fun _ => ⟨0, hp⟩

/-- Matrix multiplication `(I + A)(I + B) - I` on `U_d(𝔽_p)`. -/
def utMul {p d : Nat} (hp : 0 < p) (A B : Fin (dimU d) → Fin p) : Fin (dimU d) → Fin p :=
  fun t =>
    let pr := (upperPairs d)[t.val]'t.isLt
    let mid := ((List.range pr.2).filter (fun k => decide (pr.1 < k))).foldl
      (fun acc k => (acc + utEntryVal A pr.1 k * utEntryVal B k pr.2) % p) 0
    ⟨(utEntryVal A pr.1 pr.2 + utEntryVal B pr.1 pr.2 + mid) % p, Nat.mod_lt _ hp⟩

/-- Right 3-AP-free subset of `U_d(𝔽_p)^n`: avoids `(g, g*h, g*h²)` with `h ≠ I`. -/
def IsRight3APFreeUT (p d n : Nat) (hp : 0 < p) (S : List (Fin n → Fin (dimU d) → Fin p)) : Prop :=
  ∀ g h : Fin n → Fin (dimU d) → Fin p,
    g ∈ S →
    (fun l => utMul hp (g l) (h l)) ∈ S →
    (fun l => utMul hp (utMul hp (g l) (h l)) (h l)) ∈ S →
    ∀ l : Fin n, h l = utOne p d hp

/-- Homogeneous generating factor `∑_{r=0}^{p-1} u^(r*w) v^((p-1-r)*w)`. -/
def genFactor (p u v w : Nat) : Nat :=
  (List.range p).foldl (fun acc r => acc + u ^ (r * w) * v ^ ((p - 1 - r) * w)) 0

/-- Headline 1: Explicit Ellenberg–Gijswijt upper estimate Theorem in `𝔽_3^n` (`|A| ≤ 3 * 2.755105^n`). -/
theorem ellenberg_gijswijt_F3_sharp (n : Nat) (A : List (Fin n → Fin 3))
    (hnd : A.Nodup) (hfree : Is3APFreeFp 3 n A) :
    A.length ^ 3 * 1000000 ^ (3 * n) ≤ 27 * 2755105 ^ (3 * n) := by sorry

/-- Headline 2: Explicit Ellenberg–Gijswijt upper estimate Theorem in `𝔽_5^n` (`|A| ≤ 3 * 4.46158^n`). -/
theorem ellenberg_gijswijt_F5_sharp (n : Nat) (A : List (Fin n → Fin 5))
    (hnd : A.Nodup) (hfree : Is3APFreeFp 5 n A) :
    A.length ^ 3 * 100000 ^ (3 * n) ≤ 27 * 446158 ^ (3 * n) := by sorry

/-- Headline 3: Explicit Ellenberg–Gijswijt upper estimate Theorem in `𝔽_7^n` (`|A| ≤ 3 * 6.15621^n`). -/
theorem ellenberg_gijswijt_F7_sharp (n : Nat) (A : List (Fin n → Fin 7))
    (hnd : A.Nodup) (hfree : Is3APFreeFp 7 n A) :
    A.length ^ 3 * 100000 ^ (3 * n) ≤ 27 * 615621 ^ (3 * n) := by sorry

/-- Headline 4: Universal strict exponential saving `c_p < p` for EVERY odd prime `p ≥ 3`. -/
theorem ellenberg_gijswijt_universal_saving (p n : Nat) (hp : IsPrimeNat p) (hodd : p % 2 = 1)
    (A : List (Fin n → Fin p)) (hnd : A.Nodup) (hfree : Is3APFreeFp p n A) :
    A.length ^ 3 * ((p - 1) ^ (p - 1) * p ^ (2 * (p - 1))) ^ n ≤ 27 * (p ^ p - (p - 1) ^ p) ^ (3 * n) ∧
    (p ^ p - (p - 1) ^ p) ^ 3 < p ^ 3 * ((p - 1) ^ (p - 1) * p ^ (2 * (p - 1))) := by sorry

/-- Headline 5: Unconditional all-dimension exponential decay of torus-reducible grid density. -/
theorem torus_reducible_all_dim_exp_decay (d m : Nat) (hm : 0 < m)
    (E : List (Fin d → Fin (3 * m))) (hnd : E.Nodup) (hred : TorusMidpointReducible (3 * m) d E) :
    E.length ^ 3 * 3000000 ^ (3 * d) ≤ 27 * 2755105 ^ (3 * d) * (3 * m) ^ (3 * d) := by sorry

/-- Headline 6: Graded Matrix-Weight Slice Rank on `U_4(𝔽_3)^n` (class 3, `p = 3` — beyond Lazard & Sabatini!). -/
theorem unitriangular_U4_F3_beats_sabatini (n : Nat) (S : List (Fin n → Fin (dimU 4) → Fin 3))
    (hnd : S.Nodup) (hfree : IsRight3APFreeUT 3 4 n (by decide) S) :
    S.length ^ 3 * 100 ^ (3 * n) ≤ 27 * 47424 ^ (3 * n) := by sorry

/-- Headline 7: Graded Matrix-Weight Slice Rank on `U_5(𝔽_3)^n` (class 4, `p = 3`). -/
theorem unitriangular_U5_F3_beats_sabatini (n : Nat) (S : List (Fin n → Fin (dimU 5) → Fin 3))
    (hnd : S.Nodup) (hfree : IsRight3APFreeUT 3 5 n (by decide) S) :
    S.length ^ 3 ≤ 27 * 29691 ^ (3 * n) := by sorry

/-- Headline 8: Graded Matrix-Weight Slice Rank on `U_7(𝔽_3)^n` (class 6, `p = 3`). -/
theorem unitriangular_U7_F3_beats_sabatini (n : Nat) (S : List (Fin n → Fin (dimU 7) → Fin 3))
    (hnd : S.Nodup) (hfree : IsRight3APFreeUT 3 7 n (by decide) S) :
    S.length ^ 3 ≤ 27 * 2634515671 ^ (3 * n) := by sorry

/-- Headline 9: Graded Matrix-Weight Slice Rank on `U_8(𝔽_3)^n` (class 7, `p = 3`). -/
theorem unitriangular_U8_F3_beats_sabatini (n : Nat) (S : List (Fin n → Fin (dimU 8) → Fin 3))
    (hnd : S.Nodup) (hfree : IsRight3APFreeUT 3 8 n (by decide) S) :
    S.length ^ 3 ≤ 27 * 3742593812185 ^ (3 * n) := by sorry

/-- Headline 10: Palindromic BCH Subadditive Bound on `U_4(𝔽_5)^n` (`8780.66^n`). -/
theorem unitriangular_U4_F5_palindromic_878066 (n : Nat) (S : List (Fin n → Fin (dimU 4) → Fin 5))
    (hnd : S.Nodup) (hfree : IsRight3APFreeUT 5 4 n (by decide) S) :
    S.length ^ 3 * 100 ^ (3 * n) ≤ 27 * 878066 ^ (3 * n) := by sorry

/-- Headline 11: Palindromic BCH Subadditive Bound on `U_4(𝔽_7)^n` (`61399^n`). -/
theorem unitriangular_U4_F7_palindromic_61399 (n : Nat) (S : List (Fin n → Fin (dimU 4) → Fin 7))
    (hnd : S.Nodup) (hfree : IsRight3APFreeUT 7 4 n (by decide) S) :
    S.length ^ 3 ≤ 27 * 61399 ^ (3 * n) := by sorry

end GradedSliceRank.Palomar
