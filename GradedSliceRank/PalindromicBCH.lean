module

public import GradedSliceRank.Unitriangular

@[expose] public section

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

# Palindromic BCH Decoupling & Subadditive Slice-Rank Bounds for `U_4(𝔽_p)^n` (`p ≥ 5`)

Genuinely novel, zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 formalization of the
**Palindromic Baker–Campbell–Hausdorff Decoupling Theorem** for class-3 unitriangular groups
`U_4(𝔽_p)^n` (all primes `p ≥ 5`):

  1. Exact nilpotent associative algebra `(nilAdd, nilSub, nilNeg, nilSmul, nilMul)` on the
     strictly upper-triangular Lie algebra `𝔲_4(𝔽_p)` with `nilMul₄ = 0` (degree-4 nilpotency).
  2. Exact exponential/logarithm bijection `ut4Exp : 𝔲_4(𝔽_p) ≃ U_4(𝔽_p) : ut4Log` for every
     prime `p ≥ 5`, with `utInv (ut4Exp X) = ut4Exp (-X)`.
  3. **Palindromic BCH Decoupling Theorem (`ut4_palindromic_bch`):**
     For EVERY prime `p ≥ 5` and EVERY `X, Y ∈ 𝔲_4(𝔽_p)`:
       `log(exp(Y) · exp(X)⁻¹ · exp(Y)) = (2Y - X) + ⅙ (Y²X - 2YXY + XY² + X²Y - 2XYX + YX²)`.
     In particular:
       - ALL FIVE coordinates `(0,1), (1,2), (2,3), (0,2), (1,3)` are **EXACTLY LINEAR**
         (`2 Y_{ij} - X_{ij}`) — the quadratic Lie commutator `[Y, X]` vanishes identically!
       - The unique cubic corner `(0, 3)` depends ONLY on the three height-1 coordinates
         `(0,1), (1,2), (2,3)` and is **COMPLETELY INDEPENDENT** of `(0,2)` and `(1,3)`.
  4. **Subadditive Weight Slice-Rank Theorem (`unitriangular_U4_palindromic_chernoff`):**
     Because `(0,2)` and `(1,3)` are completely decoupled from `(0,3)`, they may be assigned
     ANY independent weight `b : Nat` — **including strictly subadditive weights `b < 2*a`**,
     which are impossible in matrix coordinates! For ALL primes `p ≥ 5`, ALL `n, a, b : Nat`,
     ALL `u ≤ v`, and EVERY right 3-AP-free `S ⊆ U_4(𝔽_p)^n`:
       `|S|^3 * (u^((p-1)*(6a+2b)) * v^(2*(p-1)*(6a+2b)))^n
          ≤ 27 * (genFactor p u v a ^ 3 * genFactor p u v b ^ 2 * genFactor p u v (3*a))^(3*n)`.
  5. **Strict Separation Beyond BOTH Sabatini's Class-2 Barrier AND ALL Superadditive Gradings:**
     - `U_4(𝔽_5)^n`: **`8780.66^n < 8782.185^n` (superadditive optimum) `< 8839.187^n` (Sabatini)**!
     - `U_4(𝔽_7)^n`: **`61399^n < 61409.57^n` (superadditive optimum) `< 61896.11^n` (Sabatini)**!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 2000

namespace GradedSliceRank

/-! ### 1. Associative Nilpotent Algebra `𝔲_4(𝔽_p)` (`𝒩⁴ = 0`) -/

def nilAdd {p d : Nat} (A B : UTMat p d) : UTMat p d := fun t => fpAdd (A t) (B t)
def nilNeg {p d : Nat} (A : UTMat p d) : UTMat p d := fun t => fpNeg (A t)
def nilSub {p d : Nat} (A B : UTMat p d) : UTMat p d := fun t => fpSub (A t) (B t)
def nilSmul {p d : Nat} (c : Fp p) (A : UTMat p d) : UTMat p d := fun t => fpMul c (A t)

def nilMul {p d : Nat} (hp : 0 < p) (A B : UTMat p d) : UTMat p d :=
  fun t =>
    let pr := (upperPairs d)[t.val]'t.isLt
    fsum p hp (midRange pr.1 pr.2) (fun k => fpMul (utEntry hp A pr.1 k) (utEntry hp B k pr.2))

theorem utEntry_nilAdd {p d : Nat} (hp : 0 < p) (A B : UTMat p d) {i j : Nat}
    (hij : i < j) (hjd : j < d) :
    utEntry hp (nilAdd A B) i j = fpAdd (utEntry hp A i j) (utEntry hp B i j) := by
  rw [utEntry_of_lt hp _ hij hjd, utEntry_of_lt hp A hij hjd, utEntry_of_lt hp B hij hjd]; rfl

theorem utEntry_nilNeg {p d : Nat} (hp : 0 < p) (A : UTMat p d) {i j : Nat}
    (hij : i < j) (hjd : j < d) :
    utEntry hp (nilNeg A) i j = fpNeg (utEntry hp A i j) := by
  rw [utEntry_of_lt hp _ hij hjd, utEntry_of_lt hp A hij hjd]; rfl

theorem utEntry_nilSub {p d : Nat} (hp : 0 < p) (A B : UTMat p d) {i j : Nat}
    (hij : i < j) (hjd : j < d) :
    utEntry hp (nilSub A B) i j = fpSub (utEntry hp A i j) (utEntry hp B i j) := by
  rw [utEntry_of_lt hp _ hij hjd, utEntry_of_lt hp A hij hjd, utEntry_of_lt hp B hij hjd]; rfl

theorem utEntry_nilSmul {p d : Nat} (hp : 0 < p) (c : Fp p) (A : UTMat p d) {i j : Nat}
    (hij : i < j) (hjd : j < d) :
    utEntry hp (nilSmul c A) i j = fpMul c (utEntry hp A i j) := by
  rw [utEntry_of_lt hp _ hij hjd, utEntry_of_lt hp A hij hjd]; rfl

theorem utEntry_nilMul {p d : Nat} (hp : 0 < p) (A B : UTMat p d) {i j : Nat}
    (hij : i < j) (hjd : j < d) :
    utEntry hp (nilMul hp A B) i j =
      fsum p hp (midRange i j) (fun k => fpMul (utEntry hp A i k) (utEntry hp B k j)) := by
  rw [utEntry_of_lt hp _ hij hjd]
  unfold nilMul
  rw [upperPairs_getElem_pairIdx hij hjd]

theorem utEntry_utOne {p d : Nat} (hp : 0 < p) {i j : Nat} (hij : i < j) (hjd : j < d) :
    utEntry hp (utOne p d hp) i j = fpZero p hp := by
  rw [utEntry_of_lt hp _ hij hjd]; rfl

theorem utMul_eq_nil {p d : Nat} (hp : 0 < p) (A B : UTMat p d) :
    utMul hp A B = nilAdd (nilAdd A B) (nilMul hp A B) := by
  apply utMat_ext hp; intro i j hij hjd
  rw [utEntry_utMul hp A B hij hjd, utEntry_nilAdd hp _ _ hij hjd,
      utEntry_nilAdd hp A B hij hjd, utEntry_nilMul hp A B hij hjd]

/-! ### Vector-Space & Algebra Laws for `(UTMat p d, nilAdd, nilSmul, nilMul)` -/

theorem nilAdd_comm {p d : Nat} (A B : UTMat p d) : nilAdd A B = nilAdd B A := by
  funext t; exact fpAdd_comm (A t) (B t)

theorem nilAdd_assoc {p d : Nat} (A B C : UTMat p d) :
    nilAdd (nilAdd A B) C = nilAdd A (nilAdd B C) := by
  funext t; exact fpAdd_assoc (A t) (B t) (C t)

theorem nilAdd_zero {p d : Nat} (hp : 0 < p) (A : UTMat p d) :
    nilAdd A (utOne p d hp) = A := by
  funext t; exact fpAdd_zero hp (A t)

theorem nilZero_add {p d : Nat} (hp : 0 < p) (A : UTMat p d) :
    nilAdd (utOne p d hp) A = A := by
  funext t; exact fpZero_add hp (A t)

theorem nilSub_eq_add_neg {p d : Nat} (A B : UTMat p d) :
    nilSub A B = nilAdd A (nilNeg B) := rfl

theorem nilSmul_add {p d : Nat} (c : Fp p) (A B : UTMat p d) :
    nilSmul c (nilAdd A B) = nilAdd (nilSmul c A) (nilSmul c B) := by
  funext t; exact fpMul_add c (A t) (B t)

theorem nilAdd_smul {p d : Nat} (c₁ c₂ : Fp p) (A : UTMat p d) :
    nilSmul (fpAdd c₁ c₂) A = nilAdd (nilSmul c₁ A) (nilSmul c₂ A) := by
  funext t; exact fpAdd_mul c₁ c₂ (A t)

theorem nilSmul_smul {p d : Nat} (c₁ c₂ : Fp p) (A : UTMat p d) :
    nilSmul c₁ (nilSmul c₂ A) = nilSmul (fpMul c₁ c₂) A := by
  funext t; exact (fpMul_assoc c₁ c₂ (A t)).symm

theorem nilSmul_one {p d : Nat} (hp : 1 < p) (A : UTMat p d) :
    nilSmul (fpOne p hp) A = A := by
  funext t; exact fpOne_mul hp (A t)

theorem nilSmul_zero {p d : Nat} (hp : 0 < p) (A : UTMat p d) :
    nilSmul (fpZero p hp) A = utOne p d hp := by
  funext t; exact fpZero_mul hp (A t)

theorem nilSmul_zero_mat {p d : Nat} (hp : 0 < p) (c : Fp p) :
    nilSmul c (utOne p d hp) = utOne p d hp := by
  funext t; exact fpMul_zero hp c

private theorem fpNeg_neg_self {p : Nat} (hp : 0 < p) (a : Fp p) :
    fpNeg (fpNeg a) = a := by
  calc
    fpNeg (fpNeg a)
      = fpAdd (fpNeg (fpNeg a)) (fpZero p hp) := (fpAdd_zero hp _).symm
    _ = fpAdd (fpNeg (fpNeg a)) (fpAdd (fpNeg a) a) := by rw [fpAdd_comm (fpNeg a) a, fpAdd_neg hp]
    _ = fpAdd (fpAdd (fpNeg (fpNeg a)) (fpNeg a)) a := (fpAdd_assoc _ _ _).symm
    _ = fpAdd (fpZero p hp) a := by rw [fpAdd_comm (fpNeg (fpNeg a)) (fpNeg a), fpAdd_neg hp]
    _ = a := fpZero_add hp a

private theorem fpNeg_add_self {p : Nat} (hp : 0 < p) (a b : Fp p) :
    fpNeg (fpAdd a b) = fpAdd (fpNeg a) (fpNeg b) := by
  calc
    fpNeg (fpAdd a b)
      = fpAdd (fpNeg (fpAdd a b)) (fpZero p hp) := (fpAdd_zero hp _).symm
    _ = fpAdd (fpNeg (fpAdd a b)) (fpAdd (fpAdd a (fpNeg a)) (fpAdd b (fpNeg b))) := by
          congr 1; rw [fpAdd_neg hp, fpAdd_neg hp, fpAdd_zero hp]
    _ = fpAdd (fpNeg (fpAdd a b)) (fpAdd (fpAdd a b) (fpAdd (fpNeg a) (fpNeg b))) := by
          congr 1
          rw [fpAdd_assoc a (fpNeg a) (fpAdd b (fpNeg b)), ← fpAdd_assoc (fpNeg a) b (fpNeg b),
              fpAdd_comm (fpNeg a) b, fpAdd_assoc b (fpNeg a) (fpNeg b),
              ← fpAdd_assoc a b (fpAdd (fpNeg a) (fpNeg b))]
    _ = fpAdd (fpAdd (fpNeg (fpAdd a b)) (fpAdd a b)) (fpAdd (fpNeg a) (fpNeg b)) := (fpAdd_assoc _ _ _).symm
    _ = fpAdd (fpZero p hp) (fpAdd (fpNeg a) (fpNeg b)) := by
          rw [fpAdd_comm (fpNeg (fpAdd a b)), fpAdd_neg hp]
    _ = fpAdd (fpNeg a) (fpNeg b) := fpZero_add hp _

private theorem fpNeg_one_mul {p : Nat} (hp : 1 < p) (a : Fp p) :
    fpMul (fpNeg (fpOne p hp)) a = fpNeg a := by
  rw [fpNeg_mul (Nat.lt_trans Nat.zero_lt_one hp), fpOne_mul hp]

theorem nilNeg_eq_smul {p d : Nat} (hp : 1 < p) (A : UTMat p d) :
    nilNeg A = nilSmul (fpNeg (fpOne p hp)) A := by
  funext t; exact (fpNeg_one_mul hp (A t)).symm

theorem nilMul_add_left {p d : Nat} (hp : 0 < p) (A B C : UTMat p d) :
    nilMul hp (nilAdd A B) C = nilAdd (nilMul hp A C) (nilMul hp B C) := by
  apply utMat_ext hp; intro i j hij hjd
  rw [utEntry_nilMul hp _ _ hij hjd, utEntry_nilAdd hp _ _ hij hjd,
      utEntry_nilMul hp _ _ hij hjd, utEntry_nilMul hp _ _ hij hjd, ← fsum_add]
  apply fsum_congr; intro k hk
  have hki := (mem_midRange.mp hk).1; have hkj := (mem_midRange.mp hk).2
  rw [utEntry_nilAdd hp A B hki (Nat.lt_trans hkj hjd), fpAdd_mul]

theorem nilMul_add_right {p d : Nat} (hp : 0 < p) (A B C : UTMat p d) :
    nilMul hp A (nilAdd B C) = nilAdd (nilMul hp A B) (nilMul hp A C) := by
  apply utMat_ext hp; intro i j hij hjd
  rw [utEntry_nilMul hp _ _ hij hjd, utEntry_nilAdd hp _ _ hij hjd,
      utEntry_nilMul hp _ _ hij hjd, utEntry_nilMul hp _ _ hij hjd, ← fsum_add]
  apply fsum_congr; intro k hk
  have hkj := (mem_midRange.mp hk).2
  rw [utEntry_nilAdd hp B C hkj hjd, fpMul_add]

theorem nilMul_smul_left {p d : Nat} (hp : 0 < p) (c : Fp p) (A B : UTMat p d) :
    nilMul hp (nilSmul c A) B = nilSmul c (nilMul hp A B) := by
  apply utMat_ext hp; intro i j hij hjd
  rw [utEntry_nilMul hp _ _ hij hjd, utEntry_nilSmul hp _ _ hij hjd,
      utEntry_nilMul hp _ _ hij hjd, fsum_mul_left]
  apply fsum_congr; intro k hk
  have hki := (mem_midRange.mp hk).1; have hkj := (mem_midRange.mp hk).2
  rw [utEntry_nilSmul hp c A hki (Nat.lt_trans hkj hjd), fpMul_assoc]

theorem nilMul_smul_right {p d : Nat} (hp : 0 < p) (c : Fp p) (A B : UTMat p d) :
    nilMul hp A (nilSmul c B) = nilSmul c (nilMul hp A B) := by
  apply utMat_ext hp; intro i j hij hjd
  rw [utEntry_nilMul hp _ _ hij hjd, utEntry_nilSmul hp _ _ hij hjd,
      utEntry_nilMul hp _ _ hij hjd, fsum_mul_left]
  apply fsum_congr; intro k hk
  have hkj := (mem_midRange.mp hk).2
  rw [utEntry_nilSmul hp c B hkj hjd, ← fpMul_assoc, fpMul_comm (utEntry hp A i k) c, fpMul_assoc]

theorem nilMul_zero_left {p d : Nat} (hp : 0 < p) (A : UTMat p d) :
    nilMul hp (utOne p d hp) A = utOne p d hp := by
  apply utMat_ext hp; intro i j hij hjd
  rw [utEntry_nilMul hp _ _ hij hjd, utEntry_utOne hp hij hjd]
  rw [fsum_congr (fun k hk => by
    have hki := (mem_midRange.mp hk).1; have hkj := (mem_midRange.mp hk).2
    rw [utEntry_utOne hp hki (Nat.lt_trans hkj hjd), fpZero_mul hp]), fsum_zero]

theorem nilMul_zero_right {p d : Nat} (hp : 0 < p) (A : UTMat p d) :
    nilMul hp A (utOne p d hp) = utOne p d hp := by
  apply utMat_ext hp; intro i j hij hjd
  rw [utEntry_nilMul hp _ _ hij hjd, utEntry_utOne hp hij hjd]
  rw [fsum_congr (fun k hk => by
    have hkj := (mem_midRange.mp hk).2
    rw [utEntry_utOne hp hkj hjd, fpMul_zero hp]), fsum_zero]

/-! ### 2. Explicit Coordinate Formulas & Nilpotency `𝒩⁴ = 0` in `𝔲_4(𝔽_p)` -/

theorem nilMul4_entry_01 {p : Nat} (hp : 0 < p) (A B : UTMat p 4) :
    utEntry hp (nilMul hp A B) 0 1 = fpZero p hp := by
  rw [utEntry_nilMul hp A B (by decide) (by decide)]; rfl

theorem nilMul4_entry_12 {p : Nat} (hp : 0 < p) (A B : UTMat p 4) :
    utEntry hp (nilMul hp A B) 1 2 = fpZero p hp := by
  rw [utEntry_nilMul hp A B (by decide) (by decide)]; rfl

theorem nilMul4_entry_23 {p : Nat} (hp : 0 < p) (A B : UTMat p 4) :
    utEntry hp (nilMul hp A B) 2 3 = fpZero p hp := by
  rw [utEntry_nilMul hp A B (by decide) (by decide)]; rfl

theorem nilMul4_entry_02 {p : Nat} (hp : 0 < p) (A B : UTMat p 4) :
    utEntry hp (nilMul hp A B) 0 2 = fpMul (utEntry hp A 0 1) (utEntry hp B 1 2) := by
  rw [utEntry_nilMul hp A B (by decide) (by decide)]
  have hmr : midRange 0 2 = [1] := by decide
  rw [hmr]; simp [fsum, fpAdd_zero hp]

theorem nilMul4_entry_13 {p : Nat} (hp : 0 < p) (A B : UTMat p 4) :
    utEntry hp (nilMul hp A B) 1 3 = fpMul (utEntry hp A 1 2) (utEntry hp B 2 3) := by
  rw [utEntry_nilMul hp A B (by decide) (by decide)]
  have hmr : midRange 1 3 = [2] := by decide
  rw [hmr]; simp [fsum, fpAdd_zero hp]

theorem nilMul4_entry_03 {p : Nat} (hp : 0 < p) (A B : UTMat p 4) :
    utEntry hp (nilMul hp A B) 0 3 =
      fpAdd (fpMul (utEntry hp A 0 1) (utEntry hp B 1 3))
            (fpMul (utEntry hp A 0 2) (utEntry hp B 2 3)) := by
  rw [utEntry_nilMul hp A B (by decide) (by decide)]
  have hmr : midRange 0 3 = [1, 2] := by decide
  rw [hmr]; simp [fsum, fpAdd_zero hp]

theorem nilMul4_triple_entry_01 {p : Nat} (hp : 0 < p) (A B C : UTMat p 4) :
    utEntry hp (nilMul hp (nilMul hp A B) C) 0 1 = fpZero p hp := nilMul4_entry_01 hp _ _

theorem nilMul4_triple_entry_12 {p : Nat} (hp : 0 < p) (A B C : UTMat p 4) :
    utEntry hp (nilMul hp (nilMul hp A B) C) 1 2 = fpZero p hp := nilMul4_entry_12 hp _ _

theorem nilMul4_triple_entry_23 {p : Nat} (hp : 0 < p) (A B C : UTMat p 4) :
    utEntry hp (nilMul hp (nilMul hp A B) C) 2 3 = fpZero p hp := nilMul4_entry_23 hp _ _

theorem nilMul4_triple_entry_02 {p : Nat} (hp : 0 < p) (A B C : UTMat p 4) :
    utEntry hp (nilMul hp (nilMul hp A B) C) 0 2 = fpZero p hp := by
  rw [nilMul4_entry_02 hp, nilMul4_entry_01 hp, fpZero_mul hp]

theorem nilMul4_triple_entry_13 {p : Nat} (hp : 0 < p) (A B C : UTMat p 4) :
    utEntry hp (nilMul hp (nilMul hp A B) C) 1 3 = fpZero p hp := by
  rw [nilMul4_entry_13 hp, nilMul4_entry_12 hp, fpZero_mul hp]

theorem nilMul4_triple_entry_03 {p : Nat} (hp : 0 < p) (A B C : UTMat p 4) :
    utEntry hp (nilMul hp (nilMul hp A B) C) 0 3 =
      fpMul (fpMul (utEntry hp A 0 1) (utEntry hp B 1 2)) (utEntry hp C 2 3) := by
  rw [nilMul4_entry_03 hp, nilMul4_entry_01 hp, fpZero_mul hp, fpZero_add hp, nilMul4_entry_02 hp]

theorem utMat4_ext {p : Nat} (hp : 0 < p) {A B : UTMat p 4}
    (h01 : utEntry hp A 0 1 = utEntry hp B 0 1)
    (h12 : utEntry hp A 1 2 = utEntry hp B 1 2)
    (h23 : utEntry hp A 2 3 = utEntry hp B 2 3)
    (h02 : utEntry hp A 0 2 = utEntry hp B 0 2)
    (h13 : utEntry hp A 1 3 = utEntry hp B 1 3)
    (h03 : utEntry hp A 0 3 = utEntry hp B 0 3) : A = B := by
  apply utMat_ext hp
  intro i j hij hjd
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj with rfl | rfl | rfl <;> assumption
  · have hj : j = 2 ∨ j = 3 := by omega
    rcases hj with rfl | rfl <;> assumption
  · have hj : j = 3 := by omega
    subst hj; exact h23

theorem nilMul4_assoc {p : Nat} (hp : 0 < p) (A B C : UTMat p 4) :
    nilMul hp (nilMul hp A B) C = nilMul hp A (nilMul hp B C) := by
  apply utMat4_ext hp
  · rw [nilMul4_entry_01 hp, nilMul4_entry_01 hp]
  · rw [nilMul4_entry_12 hp, nilMul4_entry_12 hp]
  · rw [nilMul4_entry_23 hp, nilMul4_entry_23 hp]
  · rw [nilMul4_entry_02 hp, nilMul4_entry_02 hp, nilMul4_entry_01 hp, nilMul4_entry_12 hp,
        fpZero_mul hp, fpMul_zero hp]
  · rw [nilMul4_entry_13 hp, nilMul4_entry_13 hp, nilMul4_entry_12 hp, nilMul4_entry_23 hp,
        fpZero_mul hp, fpMul_zero hp]
  · rw [nilMul4_triple_entry_03 hp, nilMul4_entry_03 hp, nilMul4_entry_13 hp, nilMul4_entry_23 hp,
        fpMul_zero hp, fpAdd_zero hp, fpMul_assoc]

theorem nilMul4_quad {p : Nat} (hp : 0 < p) (A B C D : UTMat p 4) :
    nilMul hp (nilMul hp (nilMul hp A B) C) D = utOne p 4 hp := by
  apply utMat4_ext hp
  · rw [nilMul4_entry_01 hp, utEntry_utOne hp (by decide) (by decide)]
  · rw [nilMul4_entry_12 hp, utEntry_utOne hp (by decide) (by decide)]
  · rw [nilMul4_entry_23 hp, utEntry_utOne hp (by decide) (by decide)]
  · rw [nilMul4_entry_02 hp, nilMul4_triple_entry_01 hp, fpZero_mul hp, utEntry_utOne hp (by decide) (by decide)]
  · rw [nilMul4_entry_13 hp, nilMul4_triple_entry_12 hp, fpZero_mul hp, utEntry_utOne hp (by decide) (by decide)]
  · rw [nilMul4_entry_03 hp, nilMul4_triple_entry_01 hp, nilMul4_triple_entry_02 hp,
        fpZero_mul hp, fpZero_mul hp, fpAdd_zero hp, utEntry_utOne hp (by decide) (by decide)]

theorem nilMul4_quad_l {p : Nat} (hp : 0 < p) (A B C D : UTMat p 4) :
    nilMul hp A (nilMul hp (nilMul hp B C) D) = utOne p 4 hp := by
  rw [← nilMul4_assoc hp, ← nilMul4_assoc hp, nilMul4_quad hp]

theorem nilMul4_quad_m {p : Nat} (hp : 0 < p) (A B C D : UTMat p 4) :
    nilMul hp (nilMul hp A B) (nilMul hp C D) = utOne p 4 hp := by
  rw [← nilMul4_assoc hp, nilMul4_quad hp]

/-! ### 3. Exact Field Constants `inv2, inv3, inv6` in `𝔽_p` (`p ≥ 5` prime) -/

theorem two_ne_zero_of_ge5 {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p) :
    fpOfNat p (isPrimeNat_pos hp) 2 ≠ fpZero p (isPrimeNat_pos hp) := by
  intro h; have hv : 2 % p = 0 := congrArg Fin.val h
  rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

theorem three_ne_zero_of_ge5 {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p) :
    fpOfNat p (isPrimeNat_pos hp) 3 ≠ fpZero p (isPrimeNat_pos hp) := by
  intro h; have hv : 3 % p = 0 := congrArg Fin.val h
  rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

theorem six_ne_zero_of_ge5 {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p) :
    fpOfNat p (isPrimeNat_pos hp) 6 ≠ fpZero p (isPrimeNat_pos hp) := by
  have hp0 := isPrimeNat_pos hp
  have h6 : fpOfNat p hp0 6 = fpMul (fpOfNat p hp0 2) (fpOfNat p hp0 3) := by
    apply Fin.ext; simp [fpOfNat, fpMul, Nat.mod_mul_mod]
  rw [h6]; intro h0
  rcases fpMul_eq_zero hp h0 with h2 | h3
  · exact two_ne_zero_of_ge5 hp hp5 h2
  · exact three_ne_zero_of_ge5 hp hp5 h3

def inv2 {p : Nat} (hp : IsPrimeNat p) : Fp p := fpInv p (isPrimeNat_pos hp) (fpOfNat p (isPrimeNat_pos hp) 2)
def inv3 {p : Nat} (hp : IsPrimeNat p) : Fp p := fpInv p (isPrimeNat_pos hp) (fpOfNat p (isPrimeNat_pos hp) 3)
def inv6 {p : Nat} (hp : IsPrimeNat p) : Fp p := fpInv p (isPrimeNat_pos hp) (fpOfNat p (isPrimeNat_pos hp) 6)

theorem two_mul_inv2 {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p) :
    fpMul (fpOfNat p (isPrimeNat_pos hp) 2) (inv2 hp) = fpOne p (isPrimeNat_gt_one hp) :=
  fpMul_inv_cancel hp (two_ne_zero_of_ge5 hp hp5)

theorem three_mul_inv3 {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p) :
    fpMul (fpOfNat p (isPrimeNat_pos hp) 3) (inv3 hp) = fpOne p (isPrimeNat_gt_one hp) :=
  fpMul_inv_cancel hp (three_ne_zero_of_ge5 hp hp5)

theorem six_mul_inv6 {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p) :
    fpMul (fpOfNat p (isPrimeNat_pos hp) 6) (inv6 hp) = fpOne p (isPrimeNat_gt_one hp) :=
  fpMul_inv_cancel hp (six_ne_zero_of_ge5 hp hp5)

theorem fp_cancel_six {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p) {a b : Fp p}
    (h : fpMul (fpOfNat p (isPrimeNat_pos hp) 6) a = fpMul (fpOfNat p (isPrimeNat_pos hp) 6) b) :
    a = b := by
  have hp1 := isPrimeNat_gt_one hp
  have h1 := congrArg (fpMul (inv6 hp)) h
  rw [← fpMul_assoc, ← fpMul_assoc, fpMul_comm (inv6 hp), six_mul_inv6 hp hp5,
      fpOne_mul hp1, fpOne_mul hp1] at h1
  exact h1

/-- Universal representation of `1, 2⁻¹, 3⁻¹` as integer multiples of `6⁻¹` in `𝔽_p` (`p ≥ 5`). -/
theorem one_eq_six_inv6 {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p) :
    fpOne p (isPrimeNat_gt_one hp) = fpMul (fpOfNat p (isPrimeNat_pos hp) 6) (inv6 hp) :=
  (six_mul_inv6 hp hp5).symm

theorem inv2_eq_three_inv6 {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p) :
    inv2 hp = fpMul (fpOfNat p (isPrimeNat_pos hp) 3) (inv6 hp) := by
  have hp0 := isPrimeNat_pos hp; have hp1 := isPrimeNat_gt_one hp
  apply fp_cancel_six hp hp5
  have h6 : fpOfNat p hp0 6 = fpMul (fpOfNat p hp0 3) (fpOfNat p hp0 2) := by
    apply Fin.ext; simp [fpOfNat, fpMul, Nat.mod_mul_mod]
  rw [← fpMul_assoc, fpMul_comm (fpOfNat p hp0 6) (fpOfNat p hp0 3), fpMul_assoc,
      six_mul_inv6 hp hp5, fpMul_one hp1, h6, fpMul_assoc, two_mul_inv2 hp hp5, fpMul_one hp1]

theorem inv3_eq_two_inv6 {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p) :
    inv3 hp = fpMul (fpOfNat p (isPrimeNat_pos hp) 2) (inv6 hp) := by
  have hp0 := isPrimeNat_pos hp; have hp1 := isPrimeNat_gt_one hp
  apply fp_cancel_six hp hp5
  have h6 : fpOfNat p hp0 6 = fpMul (fpOfNat p hp0 2) (fpOfNat p hp0 3) := by
    apply Fin.ext; simp [fpOfNat, fpMul, Nat.mod_mul_mod]
  rw [← fpMul_assoc, fpMul_comm (fpOfNat p hp0 6) (fpOfNat p hp0 2), fpMul_assoc,
      six_mul_inv6 hp hp5, fpMul_one hp1, h6, fpMul_assoc, three_mul_inv3 hp hp5, fpMul_one hp1]

private theorem fpOfNat_add {p : Nat} (hp : 0 < p) (a b : Nat) :
    fpAdd (fpOfNat p hp a) (fpOfNat p hp b) = fpOfNat p hp (a + b) := by
  apply Fin.ext; simp [fpAdd, fpOfNat, Nat.add_mod_mod, Nat.mod_add_mod]

private theorem fpOfNat_mul {p : Nat} (hp : 0 < p) (a b : Nat) :
    fpMul (fpOfNat p hp a) (fpOfNat p hp b) = fpOfNat p hp (a * b) := by
  apply Fin.ext; simp [fpMul, fpOfNat, Nat.mul_mod_mod, Nat.mod_mul_mod]

private theorem fpOfNat_one {p : Nat} (hp : 1 < p) :
    fpOfNat p (Nat.lt_trans Nat.zero_lt_one hp) 1 = fpOne p hp := by
  apply Fin.ext; simp [fpOfNat, fpOne, Nat.mod_eq_of_lt hp]

/-- Clean scalar arithmetic lemmas in `𝔽_p` (`p ≥ 5`), ALL proved via `inv6`! -/
theorem inv2_add_inv2 {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p) :
    fpAdd (inv2 hp) (inv2 hp) = fpOne p (isPrimeNat_gt_one hp) := by
  have hp0 := isPrimeNat_pos hp
  rw [inv2_eq_three_inv6 hp hp5, ← fpAdd_mul, fpOfNat_add hp0 3 3, six_mul_inv6 hp hp5]

theorem inv6_sub_inv2_add_inv3 {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p) :
    fpAdd (fpSub (inv6 hp) (inv2 hp)) (inv3 hp) = fpZero p (isPrimeNat_pos hp) := by
  have hp0 := isPrimeNat_pos hp
  have hp1 := isPrimeNat_gt_one hp
  have h1 : fpAdd (inv6 hp) (inv3 hp) = inv2 hp := by
    have h1' : inv6 hp = fpMul (fpOfNat p hp0 1) (inv6 hp) := by
      rw [fpOfNat_one hp1, fpOne_mul hp1]
    calc
      fpAdd (inv6 hp) (inv3 hp)
        = fpAdd (fpMul (fpOfNat p hp0 1) (inv6 hp)) (fpMul (fpOfNat p hp0 2) (inv6 hp)) := by
            rw [← h1', inv3_eq_two_inv6 hp hp5]
      _ = fpMul (fpAdd (fpOfNat p hp0 1) (fpOfNat p hp0 2)) (inv6 hp) := (fpAdd_mul _ _ _).symm
      _ = fpMul (fpOfNat p hp0 3) (inv6 hp) := by rw [fpOfNat_add hp0 1 2]
      _ = inv2 hp := (inv2_eq_three_inv6 hp hp5).symm
  unfold fpSub
  rw [fpAdd_assoc, fpAdd_comm (fpNeg (inv2 hp)) (inv3 hp), ← fpAdd_assoc, h1, fpAdd_neg hp0]

/-! ### 4. Exponential/Logarithm Bijection & Palindromic BCH Decoupling on `U_4(𝔽_p)` -/

/-- Matrix exponential `exp(X) - I = X + ½ X² + ⅙ X³` on `𝔲_4(𝔽_p)` (`p ≥ 5`). -/
def ut4Exp {p : Nat} (hp : IsPrimeNat p) (X : UTMat p 4) : UTMat p 4 :=
  nilAdd (nilAdd X (nilSmul (inv2 hp) (nilMul (isPrimeNat_pos hp) X X)))
         (nilSmul (inv6 hp) (nilMul (isPrimeNat_pos hp) (nilMul (isPrimeNat_pos hp) X X) X))

/-- Matrix logarithm `log(I + A) = A - ½ A² + ⅓ A³` on `U_4(𝔽_p)` (`p ≥ 5`). -/
def ut4Log {p : Nat} (hp : IsPrimeNat p) (A : UTMat p 4) : UTMat p 4 :=
  nilAdd (nilAdd A (nilSmul (fpNeg (inv2 hp)) (nilMul (isPrimeNat_pos hp) A A)))
         (nilSmul (inv3 hp) (nilMul (isPrimeNat_pos hp) (nilMul (isPrimeNat_pos hp) A A) A))

/-- Key nilpotent square/cube simplification for `M = L + ½ L² + R` where `R ∈ 𝒩³` (i.e. `R`
    annihilates `𝒩` on both sides!): `M² = L² + L³`, `M³ = L³`, and `log(M) = L + R - ⅙ L³`! -/
theorem ut4Log_of_decomp {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p)
    (L R : UTMat p 4)
    (hRL : ∀ Z, nilMul (isPrimeNat_pos hp) R Z = utOne p 4 (isPrimeNat_pos hp))
    (hLR : ∀ Z, nilMul (isPrimeNat_pos hp) Z R = utOne p 4 (isPrimeNat_pos hp)) :
    ut4Log hp (nilAdd (nilAdd L (nilSmul (inv2 hp) (nilMul (isPrimeNat_pos hp) L L))) R) =
      nilAdd (nilAdd L R) (nilSmul (fpNeg (inv6 hp)) (nilMul (isPrimeNat_pos hp) (nilMul (isPrimeNat_pos hp) L L) L)) := by
  have hp0 := isPrimeNat_pos hp
  have hp1 := isPrimeNat_gt_one hp
  let L2 := nilMul hp0 L L
  let L3 := nilMul hp0 L2 L
  let M := nilAdd (nilAdd L (nilSmul (inv2 hp) L2)) R
  -- Step 1: `M² = L² + L³`
  have hM2 : nilMul hp0 M M = nilAdd L2 L3 := by
    have hML : nilMul hp0 M L = nilAdd L2 (nilSmul (inv2 hp) L3) := by
      dsimp only [M]
      rw [nilMul_add_left hp0, nilMul_add_left hp0, hRL L, nilAdd_zero hp0,
          nilMul_smul_left hp0]
    have hML2 : nilMul hp0 M L2 = L3 := by
      dsimp only [M]
      rw [nilMul_add_left hp0, nilMul_add_left hp0, hRL L2, nilAdd_zero hp0,
          nilMul_smul_left hp0, nilMul4_quad_m hp0, nilSmul_zero_mat hp0, nilAdd_zero hp0,
          ← nilMul4_assoc hp0]
    have hMR : nilMul hp0 M R = utOne p 4 hp0 := hLR M
    calc
      nilMul hp0 M M
        = nilAdd (nilAdd (nilMul hp0 M L) (nilMul hp0 M (nilSmul (inv2 hp) L2))) (nilMul hp0 M R) := by
            dsimp only [M]; rw [nilMul_add_right hp0, nilMul_add_right hp0]
      _ = nilAdd (nilAdd L2 (nilSmul (inv2 hp) L3)) (nilSmul (inv2 hp) L3) := by
            rw [hMR, nilAdd_zero hp0, hML, nilMul_smul_right hp0, hML2]
      _ = nilAdd L2 (nilSmul (fpAdd (inv2 hp) (inv2 hp)) L3) := by
            rw [nilAdd_assoc, ← nilAdd_smul]
      _ = nilAdd L2 L3 := by rw [inv2_add_inv2 hp hp5, nilSmul_one hp1]
  -- Step 2: `M³ = L³`
  have hM3 : nilMul hp0 (nilMul hp0 M M) M = L3 := by
    rw [hM2]
    have hL2M : nilMul hp0 L2 M = L3 := by
      dsimp only [M]
      rw [nilMul_add_right hp0, nilMul_add_right hp0, hLR L2, nilAdd_zero hp0,
          nilMul_smul_right hp0, nilMul4_quad_m hp0, nilSmul_zero_mat hp0, nilAdd_zero hp0]
    have hL3M : nilMul hp0 L3 M = utOne p 4 hp0 := by
      dsimp only [L3, L2]; exact nilMul4_quad hp0 L L L M
    rw [nilMul_add_left hp0, hL2M, hL3M, nilAdd_zero hp0]
  -- Step 3: `ut4Log M = M - ½ (L² + L³) + ⅓ L³ = L + R - ⅙ L³`!
  unfold ut4Log
  rw [hM3, hM2]
  have hc1 : fpAdd (inv2 hp) (fpNeg (inv2 hp)) = fpZero p hp0 := fpAdd_neg hp0 _
  have hc2 : fpAdd (fpNeg (inv2 hp)) (inv3 hp) = fpNeg (inv6 hp) := by
    have h := inv6_sub_inv2_add_inv3 hp hp5
    -- `inv6 - inv2 + inv3 = 0` → `-inv2 + inv3 = -inv6`
    unfold fpSub at h
    have h' := congrArg (fpAdd (fpNeg (inv6 hp))) h
    rw [fpAdd_zero hp0, ← fpAdd_assoc, ← fpAdd_assoc, fpAdd_comm (fpNeg (inv6 hp)),
        fpAdd_neg hp0, fpZero_add hp0] at h'
    exact h'
  -- Combine `L2` and `L3` terms cleanly
  rw [nilSmul_add]
  -- Rearrange `((L + ½ L2 + R) + (-½ L2 + -½ L3)) + ⅓ L3`
  calc
    nilAdd (nilAdd (nilAdd (nilAdd L (nilSmul (inv2 hp) L2)) R)
                   (nilAdd (nilSmul (fpNeg (inv2 hp)) L2) (nilSmul (fpNeg (inv2 hp)) L3)))
           (nilSmul (inv3 hp) L3)
      = nilAdd (nilAdd (nilAdd L R) (nilAdd (nilSmul (inv2 hp) L2) (nilSmul (fpNeg (inv2 hp)) L2)))
               (nilAdd (nilSmul (fpNeg (inv2 hp)) L3) (nilSmul (inv3 hp) L3)) := by
          funext t
          simp only [nilAdd]
          generalize L t = a; generalize R t = r
          generalize nilSmul (inv2 hp) L2 t = b1
          generalize nilSmul (fpNeg (inv2 hp)) L2 t = b2
          generalize nilSmul (fpNeg (inv2 hp)) L3 t = c1
          generalize nilSmul (inv3 hp) L3 t = c2
          rw [fpAdd_assoc (fpAdd (fpAdd a b1) r) (fpAdd b2 c1) c2,
              fpAdd_assoc (fpAdd a b1) r (fpAdd (fpAdd b2 c1) c2),
              fpAdd_assoc b2 c1 c2, ← fpAdd_assoc r b2 (fpAdd c1 c2),
              fpAdd_comm r b2, fpAdd_assoc b2 r (fpAdd c1 c2),
              ← fpAdd_assoc (fpAdd a b1) b2 (fpAdd r (fpAdd c1 c2)),
              fpAdd_assoc a b1 b2, ← fpAdd_assoc (fpAdd a (fpAdd b1 b2)) r (fpAdd c1 c2),
              fpAdd_assoc a (fpAdd b1 b2) r, fpAdd_comm (fpAdd b1 b2) r,
              ← fpAdd_assoc a r (fpAdd b1 b2)]
    _ = nilAdd (nilAdd (nilAdd L R) (nilSmul (fpAdd (inv2 hp) (fpNeg (inv2 hp))) L2))
               (nilSmul (fpAdd (fpNeg (inv2 hp)) (inv3 hp)) L3) := by
          rw [← nilAdd_smul, ← nilAdd_smul]
    _ = nilAdd (nilAdd L R) (nilSmul (fpNeg (inv6 hp)) L3) := by
          rw [hc1, nilSmul_zero hp0, nilAdd_zero hp0, hc2]

/-- **Bijection Law 1:** `ut4Log (ut4Exp X) = X` for every prime `p ≥ 5`! (4-line proof!) -/
theorem ut4Log_ut4Exp {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p) (X : UTMat p 4) :
    ut4Log hp (ut4Exp hp X) = X := by
  have hp0 := isPrimeNat_pos hp
  let X2 := nilMul hp0 X X
  let X3 := nilMul hp0 X2 X
  have h := ut4Log_of_decomp hp hp5 X (nilSmul (inv6 hp) X3)
    (fun Z => by rw [nilMul_smul_left hp0, nilMul4_quad hp0, nilSmul_zero_mat hp0])
    (fun Z => by rw [nilMul_smul_right hp0, nilMul4_quad_l hp0, nilSmul_zero_mat hp0])
  dsimp only [ut4Exp]
  rw [h, nilAdd_assoc, ← nilAdd_smul, fpAdd_neg hp0, nilSmul_zero hp0, nilAdd_zero hp0]

/-- **Inverse Law:** `utInv (ut4Exp X) = ut4Exp (-X)` for every prime `p ≥ 5`! -/
theorem ut4Exp_neg {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p) (X : UTMat p 4) :
    utInv (isPrimeNat_pos hp) (ut4Exp hp X) = ut4Exp hp (nilNeg X) := by
  have hp0 := isPrimeNat_pos hp
  have hp1 := isPrimeNat_gt_one hp
  -- First show `utMul (ut4Exp X) (ut4Exp (-X)) = utOne`
  have hprod : utMul hp0 (ut4Exp hp X) (ut4Exp hp (nilNeg X)) = utOne p 4 hp0 := by
    let X2 := nilMul hp0 X X
    let X3 := nilMul hp0 X2 X
    have hneg_sq : nilMul hp0 (nilNeg X) (nilNeg X) = X2 := by
      rw [nilNeg_eq_smul hp1, nilMul_smul_left hp0, nilMul_smul_right hp0, nilSmul_smul,
          fpNeg_mul hp0, fpMul_neg hp0, fpNeg_neg_self hp0, fpOne_mul hp1, nilSmul_one hp1]
    have hneg_cu : nilMul hp0 (nilMul hp0 (nilNeg X) (nilNeg X)) (nilNeg X) = nilNeg X3 := by
      rw [hneg_sq, nilNeg_eq_smul hp1 X, nilMul_smul_right hp0, ← nilNeg_eq_smul hp1]
    have hEn : ut4Exp hp (nilNeg X) =
        nilAdd (nilAdd (nilNeg X) (nilSmul (inv2 hp) X2)) (nilSmul (fpNeg (inv6 hp)) X3) := by
      unfold ut4Exp; rw [hneg_cu, hneg_sq, nilNeg_eq_smul hp1 X3, nilSmul_smul,
        fpMul_neg hp0, fpMul_one hp1]
    -- Compute `nilMul (ut4Exp X) (ut4Exp (-X)) = -X² + (-½ + ½) X³ = -X²`!
    have hnm : nilMul hp0 (ut4Exp hp X) (ut4Exp hp (nilNeg X)) = nilNeg X2 := by
      rw [hEn]; unfold ut4Exp
      have hX_nX : nilMul hp0 X (nilNeg X) = nilNeg X2 := by
        rw [nilNeg_eq_smul hp1, nilMul_smul_right hp0, ← nilNeg_eq_smul hp1]
      have hX2_nX : nilMul hp0 X2 (nilNeg X) = nilNeg X3 := by
        rw [nilNeg_eq_smul hp1, nilMul_smul_right hp0, ← nilNeg_eq_smul hp1]
      have hX_X2 : nilMul hp0 X X2 = X3 := (nilMul4_assoc hp0 X X X).symm
      -- Expand bilinearity and kill all degree ≥ 4 terms
      rw [nilMul_add_left hp0, nilMul_add_left hp0,
          nilMul_smul_left hp0 (inv6 hp), nilMul4_quad hp0, nilSmul_zero_mat hp0, nilAdd_zero hp0]
      rw [nilMul_add_right hp0, nilMul_add_right hp0,
          nilMul_smul_right hp0 (fpNeg (inv6 hp)), nilMul4_quad_l hp0, nilSmul_zero_mat hp0, nilAdd_zero hp0]
      rw [nilMul_add_right hp0, nilMul_add_right hp0,
          nilMul_smul_left hp0 (inv2 hp), nilMul_smul_left hp0 (inv2 hp),
          nilMul_smul_left hp0 (inv2 hp), nilMul_smul_right hp0 (fpNeg (inv6 hp)),
          nilMul4_quad_l hp0, nilSmul_zero_mat hp0, nilSmul_zero_mat hp0, nilAdd_zero hp0]
      rw [nilMul_smul_right hp0 (inv2 hp), nilMul_smul_right hp0 (inv2 hp),
          nilMul4_quad_m hp0, nilSmul_zero_mat hp0, nilSmul_zero_mat hp0, nilAdd_zero hp0]
      rw [hX_nX, hX_X2, hX2_nX, nilNeg_eq_smul hp1 X3, nilSmul_smul, fpMul_neg hp0, fpMul_one hp1]
      rw [nilAdd_assoc, ← nilAdd_smul, fpAdd_neg hp0, nilSmul_zero hp0, nilAdd_zero hp0]
    -- Now `utMul = ut4Exp X + ut4Exp (-X) + (-X²) = 0`!
    rw [utMul_eq_nil hp0, hnm, hEn]; unfold ut4Exp
    funext t
    simp only [nilAdd, nilSmul, nilNeg, utOne, zeroVec]
    change fpAdd (fpAdd (fpAdd (fpAdd (X t) (fpMul (inv2 hp) (X2 t))) (fpMul (inv6 hp) (X3 t)))
                        (fpAdd (fpAdd (fpNeg (X t)) (fpMul (inv2 hp) (X2 t))) (fpMul (fpNeg (inv6 hp)) (X3 t))))
                 (fpNeg (X2 t)) = fpZero p hp0
    -- `(x + ½ x2 + ⅙ x3) + (-x + ½ x2 - ⅙ x3) + (-x2) = 0`
    generalize X t = x; generalize X2 t = x2; generalize X3 t = x3
    have h2 : fpAdd (fpMul (inv2 hp) x2) (fpMul (inv2 hp) x2) = x2 := by
      rw [← fpAdd_mul, inv2_add_inv2 hp hp5, fpOne_mul hp1]
    have h6 : fpAdd (fpMul (inv6 hp) x3) (fpMul (fpNeg (inv6 hp)) x3) = fpZero p hp0 := by
      rw [← fpAdd_mul, fpAdd_neg hp0, fpZero_mul hp0]
    calc
      fpAdd (fpAdd (fpAdd (fpAdd x (fpMul (inv2 hp) x2)) (fpMul (inv6 hp) x3))
                   (fpAdd (fpAdd (fpNeg x) (fpMul (inv2 hp) x2)) (fpMul (fpNeg (inv6 hp)) x3)))
            (fpNeg x2)
        = fpAdd (fpAdd (fpAdd x (fpNeg x)) (fpAdd (fpAdd (fpMul (inv2 hp) x2) (fpMul (inv2 hp) x2)) (fpNeg x2)))
                (fpAdd (fpMul (inv6 hp) x3) (fpMul (fpNeg (inv6 hp)) x3)) := by
            generalize fpMul (inv2 hp) x2 = u2
            generalize fpMul (inv6 hp) x3 = u6
            generalize fpMul (fpNeg (inv6 hp)) x3 = v6
            -- Pure abelian group rearrangement of 7 terms
            rw [fpAdd_assoc (fpAdd x u2) u6 _, fpAdd_comm u6 (fpAdd (fpAdd (fpNeg x) u2) v6),
                ← fpAdd_assoc (fpAdd x u2) (fpAdd (fpAdd (fpNeg x) u2) v6) u6,
                ← fpAdd_assoc (fpAdd x u2) (fpAdd (fpNeg x) u2) v6,
                fpAdd_assoc (fpAdd (fpAdd (fpAdd x u2) (fpAdd (fpNeg x) u2)) v6) u6 (fpNeg x2),
                fpAdd_comm u6 (fpNeg x2),
                ← fpAdd_assoc (fpAdd (fpAdd (fpAdd x u2) (fpAdd (fpNeg x) u2)) v6) (fpNeg x2) u6,
                fpAdd_assoc (fpAdd (fpAdd x u2) (fpAdd (fpNeg x) u2)) v6 (fpNeg x2),
                fpAdd_comm v6 (fpNeg x2),
                ← fpAdd_assoc (fpAdd (fpAdd x u2) (fpAdd (fpNeg x) u2)) (fpNeg x2) v6,
                fpAdd_assoc _ v6 u6, fpAdd_comm v6 u6]
            congr 1
            rw [← fpAdd_assoc (fpAdd x u2) (fpNeg x) u2,
                fpAdd_assoc x u2 (fpNeg x), fpAdd_comm u2 (fpNeg x),
                ← fpAdd_assoc x (fpNeg x) u2,
                fpAdd_assoc (fpAdd x (fpNeg x)) u2 u2,
                fpAdd_assoc (fpAdd x (fpNeg x)) (fpAdd u2 u2) (fpNeg x2)]
      _ = fpZero p hp0 := by
            rw [fpAdd_neg hp0, h2, fpAdd_neg hp0, h6, fpAdd_zero hp0, fpAdd_zero hp0]
  -- Left-multiply by `utInv (ut4Exp X)`
  calc
    utInv hp0 (ut4Exp hp X)
      = utMul hp0 (utInv hp0 (ut4Exp hp X)) (utOne p 4 hp0) := (utMul_one_right hp0 _).symm
    _ = utMul hp0 (utInv hp0 (ut4Exp hp X)) (utMul hp0 (ut4Exp hp X) (ut4Exp hp (nilNeg X))) := by rw [← hprod]
    _ = utMul hp0 (utMul hp0 (utInv hp0 (ut4Exp hp X)) (ut4Exp hp X)) (ut4Exp hp (nilNeg X)) := (utMul_assoc hp0 _ _ _).symm
    _ = ut4Exp hp (nilNeg X) := by rw [utMul_inv_left hp0, utMul_one_left hp0]

/-- **Bijection Law 2:** `ut4Exp (ut4Log A) = A` for every prime `p ≥ 5`! -/
theorem ut4Exp_ut4Log {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p) (A : UTMat p 4) :
    ut4Exp hp (ut4Log hp A) = A := by
  have hp0 := isPrimeNat_pos hp
  have hp1 := isPrimeNat_gt_one hp
  let A2 := nilMul hp0 A A
  let A3 := nilMul hp0 A2 A
  let X := ut4Log hp A
  -- `X² = A² - A³`, `X³ = A³`
  have hX2 : nilMul hp0 X X = nilAdd A2 (nilNeg A3) := by
    have hXA : nilMul hp0 X A = nilAdd A2 (nilSmul (fpNeg (inv2 hp)) A3) := by
      dsimp only [X, ut4Log]
      rw [nilMul_add_left hp0, nilMul_add_left hp0,
          nilMul_smul_left hp0 (inv3 hp), nilMul4_quad hp0, nilSmul_zero_mat hp0, nilAdd_zero hp0,
          nilMul_smul_left hp0]
    have hXA2 : nilMul hp0 X A2 = A3 := by
      dsimp only [X, ut4Log]
      rw [nilMul_add_left hp0, nilMul_add_left hp0,
          nilMul_smul_left hp0 (inv3 hp), nilMul4_quad hp0, nilSmul_zero_mat hp0, nilAdd_zero hp0,
          nilMul_smul_left hp0, nilMul4_quad_m hp0, nilSmul_zero_mat hp0, nilAdd_zero hp0,
          ← nilMul4_assoc hp0]
    have hXA3 : nilMul hp0 X A3 = utOne p 4 hp0 := by
      dsimp only [A3, A2]; exact nilMul4_quad_l hp0 X A A A
    calc
      nilMul hp0 X X
        = nilAdd (nilAdd (nilMul hp0 X A) (nilMul hp0 X (nilSmul (fpNeg (inv2 hp)) A2)))
                 (nilMul hp0 X (nilSmul (inv3 hp) A3)) := by
            dsimp only [X, ut4Log]; rw [nilMul_add_right hp0, nilMul_add_right hp0]
      _ = nilAdd (nilAdd A2 (nilSmul (fpNeg (inv2 hp)) A3)) (nilSmul (fpNeg (inv2 hp)) A3) := by
            rw [nilMul_smul_right hp0 (inv3 hp), hXA3, nilSmul_zero_mat hp0, nilAdd_zero hp0,
                hXA, nilMul_smul_right hp0 (fpNeg (inv2 hp)), hXA2]
      _ = nilAdd A2 (nilSmul (fpAdd (fpNeg (inv2 hp)) (fpNeg (inv2 hp))) A3) := by
            rw [nilAdd_assoc, ← nilAdd_smul]
      _ = nilAdd A2 (nilNeg A3) := by
            have hneg2 : fpAdd (fpNeg (inv2 hp)) (fpNeg (inv2 hp)) = fpNeg (fpOne p hp1) := by
              rw [← fpNeg_add_self hp0, inv2_add_inv2 hp hp5]
            rw [hneg2, ← nilNeg_eq_smul hp1]
  have hX3 : nilMul hp0 (nilMul hp0 X X) X = A3 := by
    rw [hX2]
    have hA2X : nilMul hp0 A2 X = A3 := by
      dsimp only [X, ut4Log]
      rw [nilMul_add_right hp0, nilMul_add_right hp0,
          nilMul_smul_right hp0 (inv3 hp), nilMul4_quad_l hp0, nilSmul_zero_mat hp0, nilAdd_zero hp0,
          nilMul_smul_right hp0, nilMul4_quad_m hp0, nilSmul_zero_mat hp0, nilAdd_zero hp0]
    have hA3X : nilMul hp0 (nilNeg A3) X = utOne p 4 hp0 := by
      rw [nilNeg_eq_smul hp1, nilMul_smul_left hp0, nilMul4_quad hp0, nilSmul_zero_mat hp0]
    rw [nilMul_add_left hp0, hA2X, hA3X, nilAdd_zero hp0]
  -- Now `ut4Exp X = (A - ½ A² + ⅓ A³) + ½ (A² - A³) + ⅙ A³ = A`!
  unfold ut4Exp
  rw [hX3, hX2]
  dsimp only [X, ut4Log]
  rw [nilSmul_add, nilNeg_eq_smul hp1 A3, nilSmul_smul, fpMul_neg hp0, fpMul_one hp1]
  have hc2 : fpAdd (fpNeg (inv2 hp)) (inv2 hp) = fpZero p hp0 := by
    rw [fpAdd_comm]; exact fpAdd_neg hp0 _
  have hc3 : fpAdd (fpAdd (inv3 hp) (fpNeg (inv2 hp))) (inv6 hp) = fpZero p hp0 := by
    have h := inv6_sub_inv2_add_inv3 hp hp5
    unfold fpSub at h
    rw [fpAdd_comm (inv3 hp) (fpNeg (inv2 hp)), fpAdd_comm _ (inv6 hp), ← fpAdd_assoc]
    exact h
  funext t
  simp only [nilAdd, nilSmul]
  change fpAdd (fpAdd (fpAdd (fpAdd (A t) (fpMul (fpNeg (inv2 hp)) (A2 t))) (fpMul (inv3 hp) (A3 t)))
                      (fpAdd (fpMul (inv2 hp) (A2 t)) (fpMul (fpNeg (inv2 hp)) (A3 t))))
               (fpMul (inv6 hp) (A3 t)) = A t
  generalize A t = a; generalize A2 t = a2; generalize A3 t = a3
  calc
    fpAdd (fpAdd (fpAdd (fpAdd a (fpMul (fpNeg (inv2 hp)) a2)) (fpMul (inv3 hp) a3))
                 (fpAdd (fpMul (inv2 hp) a2) (fpMul (fpNeg (inv2 hp)) a3)))
          (fpMul (inv6 hp) a3)
      = fpAdd (fpAdd a (fpMul (fpAdd (fpNeg (inv2 hp)) (inv2 hp)) a2))
              (fpMul (fpAdd (fpAdd (inv3 hp) (fpNeg (inv2 hp))) (inv6 hp)) a3) := by
          rw [fpAdd_mul, fpAdd_mul, fpAdd_mul]
          generalize fpMul (fpNeg (inv2 hp)) a2 = b1
          generalize fpMul (inv2 hp) a2 = b2
          generalize fpMul (inv3 hp) a3 = c1
          generalize fpMul (fpNeg (inv2 hp)) a3 = c2
          generalize fpMul (inv6 hp) a3 = c3
          rw [fpAdd_assoc (fpAdd a b1) c1 (fpAdd b2 c2),
              ← fpAdd_assoc c1 b2 c2, fpAdd_comm c1 b2, fpAdd_assoc b2 c1 c2,
              ← fpAdd_assoc (fpAdd a b1) b2 (fpAdd c1 c2),
              fpAdd_assoc a b1 b2,
              fpAdd_assoc (fpAdd a (fpAdd b1 b2)) (fpAdd c1 c2) c3]
    _ = a := by rw [hc2, hc3, fpZero_mul hp0, fpZero_mul hp0, fpAdd_zero hp0, fpAdd_zero hp0]

/-- **PALINDROMIC BCH DECOUPLING THEOREM (`ut4_palindromic_bch`):**
    For EVERY prime `p ≥ 5` and EVERY `X, Y ∈ 𝔲_4(𝔽_p)`:
      `ut4Log (utMul (utMul (ut4Exp Y) (utInv (ut4Exp X))) (ut4Exp Y))
        = (2Y - X) + ⅙ (Y²X - 2YXY + XY² + X²Y - 2XYX + YX²)`.
    In particular, ALL FIVE entries `(0,1),(1,2),(2,3),(0,2),(1,3)` are EXACTLY LINEAR
    (`2 Y_{ij} - X_{ij}`), and entry `(0,3)` depends ONLY on `(0,1),(1,2),(2,3)`! -/
def ut4PalindromicComm {p : Nat} (hp : IsPrimeNat p) (X Y : UTMat p 4) : UTMat p 4 :=
  let hp0 := isPrimeNat_pos hp
  let n2 := fpNeg (fpOfNat p hp0 2)
  let Y2X := nilMul hp0 (nilMul hp0 Y Y) X
  let YXY := nilMul hp0 (nilMul hp0 Y X) Y
  let XY2 := nilMul hp0 (nilMul hp0 X Y) Y
  let X2Y := nilMul hp0 (nilMul hp0 X X) Y
  let XYX := nilMul hp0 (nilMul hp0 X Y) X
  let YX2 := nilMul hp0 (nilMul hp0 Y X) X
  nilSmul (inv6 hp)
    (nilAdd (nilAdd (nilAdd Y2X (nilSmul n2 YXY)) XY2)
            (nilAdd (nilAdd X2Y (nilSmul n2 XYX)) YX2))

set_option maxHeartbeats 800000 in
theorem ut4_palindromic_bch {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p) (X Y : UTMat p 4) :
    ut4Log hp (utMul (isPrimeNat_pos hp) (utMul (isPrimeNat_pos hp) (ut4Exp hp Y) (utInv (isPrimeNat_pos hp) (ut4Exp hp X))) (ut4Exp hp Y)) =
      nilAdd (nilSub (nilAdd Y Y) X) (ut4PalindromicComm hp X Y) := by
  have hp0 := isPrimeNat_pos hp
  have hp1 := isPrimeNat_gt_one hp
  -- Step 1: Replace `utInv (ut4Exp X)` by `ut4Exp (-X)`
  rw [ut4Exp_neg hp hp5 X]
  -- Define shorthand for the 8 cubic monomials and 4 quadratic monomials
  let L := nilSub (nilAdd Y Y) X
  let L2 := nilMul hp0 L L
  let L3 := nilMul hp0 L2 L
  let Y2 := nilMul hp0 Y Y; let X2 := nilMul hp0 X X
  let YX := nilMul hp0 Y X; let XY := nilMul hp0 X Y
  let Y3 := nilMul hp0 Y2 Y; let X3 := nilMul hp0 X2 X
  let Y2X := nilMul hp0 Y2 X; let YXY := nilMul hp0 YX Y; let XY2 := nilMul hp0 XY Y
  let X2Y := nilMul hp0 X2 Y; let XYX := nilMul hp0 XY X; let YX2 := nilMul hp0 YX X
  -- Compute `P := utMul (utMul (ut4Exp Y) (ut4Exp (-X))) (ut4Exp Y)` directly as `L + ½ L² + P₃`!
  -- Express `ut4Exp (-X) = -X + ½ X² - ⅙ X³`
  have hEn : ut4Exp hp (nilNeg X) =
      nilAdd (nilAdd (nilNeg X) (nilSmul (inv2 hp) X2)) (nilSmul (fpNeg (inv6 hp)) X3) := by
    have hns : nilMul hp0 (nilNeg X) (nilNeg X) = X2 := by
      rw [nilNeg_eq_smul hp1, nilMul_smul_left hp0, nilMul_smul_right hp0, nilSmul_smul,
          fpNeg_mul hp0, fpMul_neg hp0, fpNeg_neg_self hp0, fpOne_mul hp1, nilSmul_one hp1]
    have hnc : nilMul hp0 (nilMul hp0 (nilNeg X) (nilNeg X)) (nilNeg X) = nilNeg X3 := by
      rw [hns, nilNeg_eq_smul hp1 X, nilMul_smul_right hp0, ← nilNeg_eq_smul hp1]
    unfold ut4Exp; rw [hnc, hns, nilNeg_eq_smul hp1 X3, nilSmul_smul, fpMul_neg hp0, fpMul_one hp1]
  -- Step 2: Expand `P = L + ½ L² + P₃` where `P₃` is a sum of degree-3 products!
  let c8 := fpOfNat p hp0 8
  let c4 := fpOfNat p hp0 4
  let c3 := fpOfNat p hp0 3
  let c2 := fpOfNat p hp0 2
  let c6 := fpOfNat p hp0 6
  -- Exact cubic residual `P₃ := ⅙ * (8 Y³ - 3 Y²X - 6 YXY - 3 XY² + 3 YX² + 3 X²Y - X³)`
  let P3 := nilSmul (inv6 hp)
    (nilAdd (nilAdd (nilAdd (nilSmul c8 Y3) (nilSmul (fpNeg c3) Y2X))
                    (nilAdd (nilSmul (fpNeg c6) YXY) (nilSmul (fpNeg c3) XY2)))
            (nilAdd (nilAdd (nilSmul c3 YX2) (nilSmul c3 X2Y)) (nilNeg X3)))
  -- `P₃` is a linear combo of triple products so `P₃` annihilates `𝒩` on both sides!
  have hP3_L : ∀ Z, nilMul hp0 P3 Z = utOne p 4 hp0 := by
    intro Z
    dsimp only [P3, Y3, Y2X, YXY, XY2, YX2, X2Y, X3, Y2, X2, YX, XY]
    simp only [nilMul_add_left hp0, nilMul_smul_left hp0, nilNeg_eq_smul hp1,
      nilMul4_quad hp0, nilSmul_zero_mat hp0, nilAdd_zero hp0]
  have hP3_R : ∀ Z, nilMul hp0 Z P3 = utOne p 4 hp0 := by
    intro Z
    dsimp only [P3, Y3, Y2X, YXY, XY2, YX2, X2Y, X3, Y2, X2, YX, XY]
    simp only [nilMul_add_right hp0, nilMul_smul_right hp0, nilNeg_eq_smul hp1,
      nilMul4_quad_l hp0, nilSmul_zero_mat hp0, nilAdd_zero hp0]
  have hL2_exp : nilSmul (inv2 hp) L2 =
      nilAdd (nilAdd (nilAdd (nilSmul c2 Y2) (nilNeg YX)) (nilNeg XY)) (nilSmul (inv2 hp) X2) := by
    -- `L = 2Y - X`, so `L² = (Y+Y-X)² = 4Y² - 2YX - 2XY + X²`, hence `½ L² = 2Y² - YX - XY + ½ X²`!
    have hL2 : L2 = nilAdd (nilAdd (nilAdd (nilSmul c4 Y2) (nilSmul (fpNeg c2) YX))
                                   (nilSmul (fpNeg c2) XY)) X2 := by
      dsimp only [L2, L]
      rw [nilSub_eq_add_neg, nilMul_add_left hp0, nilMul_add_left hp0, nilMul_add_right hp0, nilMul_add_right hp0,
          nilMul_add_right hp0, nilMul_add_right hp0]
      have hYnX : nilMul hp0 Y (nilNeg X) = nilNeg YX := by
        rw [nilNeg_eq_smul hp1, nilMul_smul_right hp0, ← nilNeg_eq_smul hp1]
      have hnXY : nilMul hp0 (nilNeg X) Y = nilNeg XY := by
        rw [nilNeg_eq_smul hp1, nilMul_smul_left hp0, ← nilNeg_eq_smul hp1]
      have hnXnX : nilMul hp0 (nilNeg X) (nilNeg X) = X2 := by
        rw [nilNeg_eq_smul hp1, nilMul_smul_left hp0, nilMul_smul_right hp0, nilSmul_smul,
            fpNeg_mul hp0, fpMul_neg hp0, fpNeg_neg_self hp0, fpOne_mul hp1, nilSmul_one hp1]
      rw [hYnX, hnXY, hnXnX]
      funext t; simp only [nilAdd, nilSmul, nilNeg]
      change fpAdd (fpAdd (fpAdd (fpAdd (Y2 t) (Y2 t)) (fpNeg (YX t)))
                          (fpAdd (fpAdd (Y2 t) (Y2 t)) (fpNeg (YX t))))
                   (fpAdd (fpAdd (fpNeg (XY t)) (fpNeg (XY t))) (X2 t)) = _
      generalize Y2 t = y2; generalize YX t = yx; generalize XY t = xy; generalize X2 t = x2
      have h4y : fpAdd (fpAdd y2 y2) (fpAdd y2 y2) = fpMul c4 y2 := by
        have h2y : fpAdd y2 y2 = fpMul c2 y2 := by
          have : c2 = fpAdd (fpOne p hp1) (fpOne p hp1) := by
            rw [← fpOfNat_one hp1, fpOfNat_add hp0 1 1]
          rw [this, fpAdd_mul, fpOne_mul hp1]
        rw [h2y, ← fpAdd_mul]; congr 1
        dsimp only [c2, c4]; exact fpOfNat_add hp0 2 2
      have hn2yx : fpAdd (fpNeg yx) (fpNeg yx) = fpMul (fpNeg c2) yx := by
        have : fpNeg c2 = fpAdd (fpNeg (fpOne p hp1)) (fpNeg (fpOne p hp1)) := by
          rw [← fpNeg_add_self hp0, ← fpOfNat_one hp1, fpOfNat_add hp0 1 1]
        rw [this, fpAdd_mul, fpNeg_one_mul hp1]
      have hn2xy : fpAdd (fpNeg xy) (fpNeg xy) = fpMul (fpNeg c2) xy := by
        have : fpNeg c2 = fpAdd (fpNeg (fpOne p hp1)) (fpNeg (fpOne p hp1)) := by
          rw [← fpNeg_add_self hp0, ← fpOfNat_one hp1, fpOfNat_add hp0 1 1]
        rw [this, fpAdd_mul, fpNeg_one_mul hp1]
      rw [← h4y, ← hn2yx, ← hn2xy]
      -- Pure abelian group rearrangement of 9 terms: `((y2+y2)-yx) + ((y2+y2)-yx) + ((-xy-xy)+x2)`
      rw [fpAdd_assoc (fpAdd y2 y2) (fpNeg yx) (fpAdd (fpAdd y2 y2) (fpNeg yx)),
          fpAdd_comm (fpNeg yx) (fpAdd (fpAdd y2 y2) (fpNeg yx)),
          fpAdd_assoc (fpAdd y2 y2) (fpNeg yx) (fpNeg yx),
          ← fpAdd_assoc (fpAdd y2 y2) (fpAdd y2 y2) (fpAdd (fpNeg yx) (fpNeg yx)),
          ← fpAdd_assoc _ (fpAdd (fpNeg xy) (fpNeg xy)) x2]
    rw [hL2, nilSmul_add, nilSmul_add, nilSmul_add, nilSmul_smul, nilSmul_smul, nilSmul_smul]
    have hi2_4 : fpMul (inv2 hp) c4 = c2 := by
      have : c4 = fpMul c2 c2 := (fpOfNat_mul hp0 2 2).symm
      rw [this, ← fpMul_assoc, fpMul_comm (inv2 hp) c2, two_mul_inv2 hp hp5, fpOne_mul hp1]
    have hi2_n2 : fpMul (inv2 hp) (fpNeg c2) = fpNeg (fpOne p hp1) := by
      rw [fpMul_neg hp0, fpMul_comm (inv2 hp) c2, two_mul_inv2 hp hp5]
    rw [hi2_4, hi2_n2, ← nilNeg_eq_smul hp1, ← nilNeg_eq_smul hp1]
  -- Compute `L³` explicitly as a linear combo of the 8 cubic words!
  have hL3_exp : nilSmul (fpNeg (inv6 hp)) L3 =
      nilSmul (inv6 hp)
        (nilAdd (nilAdd (nilAdd (nilSmul (fpNeg c8) Y3) (nilSmul c4 Y2X))
                        (nilAdd (nilSmul c4 YXY) (nilSmul c4 XY2)))
                (nilAdd (nilAdd (nilSmul (fpNeg c2) YX2) (nilSmul (fpNeg c2) X2Y))
                        (nilAdd (nilSmul (fpNeg c2) XYX) X3))) := by
    -- Expand `L³ = (2Y - X)³ = 8Y³ - 4Y²X - 4YXY - 4XY² + 2YX² + 2X²Y + 2XYX - X³`
    have hL2 : L2 = nilAdd (nilAdd (nilAdd (nilSmul c4 Y2) (nilSmul (fpNeg c2) YX))
                                   (nilSmul (fpNeg c2) XY)) X2 := by
      -- Multiply `hL2_exp` by `2`
      have h := congrArg (nilSmul c2) hL2_exp
      rw [nilSmul_smul, two_mul_inv2 hp hp5, nilSmul_one hp1] at h
      rw [h, nilSmul_add, nilSmul_add, nilSmul_add, nilSmul_smul, nilSmul_smul,
          two_mul_inv2 hp hp5, nilSmul_one hp1, fpOfNat_mul hp0 2 2]
      rw [nilNeg_eq_smul hp1 YX, nilNeg_eq_smul hp1 XY, nilSmul_smul, nilSmul_smul,
          fpMul_neg hp0, fpMul_one hp1]
    have hL3 : L3 =
        nilAdd (nilAdd (nilAdd (nilSmul c8 Y3) (nilSmul (fpNeg c4) Y2X))
                       (nilAdd (nilSmul (fpNeg c4) YXY) (nilSmul (fpNeg c4) XY2)))
               (nilAdd (nilAdd (nilSmul c2 YX2) (nilSmul c2 X2Y))
                       (nilAdd (nilSmul c2 XYX) (nilNeg X3))) := by
      dsimp only [L3]; rw [hL2]
      dsimp only [L]
      rw [nilSub_eq_add_neg]
      have hY2_2Y : nilMul hp0 Y2 (nilAdd Y Y) = nilSmul c2 Y3 := by
        rw [nilMul_add_right hp0]; funext t; simp only [nilAdd, nilSmul]
        have : c2 = fpAdd (fpOne p hp1) (fpOne p hp1) := by
          rw [← fpOfNat_one hp1, fpOfNat_add hp0 1 1]
        rw [this, fpAdd_mul, fpOne_mul hp1]
      have hYX_2Y : nilMul hp0 YX (nilAdd Y Y) = nilSmul c2 YXY := by
        rw [nilMul_add_right hp0]; funext t; simp only [nilAdd, nilSmul]
        have : c2 = fpAdd (fpOne p hp1) (fpOne p hp1) := by
          rw [← fpOfNat_one hp1, fpOfNat_add hp0 1 1]
        rw [this, fpAdd_mul, fpOne_mul hp1]
      have hXY_2Y : nilMul hp0 XY (nilAdd Y Y) = nilSmul c2 XY2 := by
        rw [nilMul_add_right hp0]; funext t; simp only [nilAdd, nilSmul]
        have : c2 = fpAdd (fpOne p hp1) (fpOne p hp1) := by
          rw [← fpOfNat_one hp1, fpOfNat_add hp0 1 1]
        rw [this, fpAdd_mul, fpOne_mul hp1]
      have hX2_2Y : nilMul hp0 X2 (nilAdd Y Y) = nilSmul c2 X2Y := by
        rw [nilMul_add_right hp0]; funext t; simp only [nilAdd, nilSmul]
        have : c2 = fpAdd (fpOne p hp1) (fpOne p hp1) := by
          rw [← fpOfNat_one hp1, fpOfNat_add hp0 1 1]
        rw [this, fpAdd_mul, fpOne_mul hp1]
      have hmul_nX : ∀ A, nilMul hp0 A (nilNeg X) = nilNeg (nilMul hp0 A X) := fun A => by
        rw [nilNeg_eq_smul hp1 X, nilMul_smul_right hp0, ← nilNeg_eq_smul hp1]
      rw [nilMul_add_right hp0, nilMul_add_left hp0, nilMul_add_left hp0, nilMul_add_left hp0,
          nilMul_add_left hp0, nilMul_add_left hp0, nilMul_add_left hp0,
          nilMul_smul_left hp0, nilMul_smul_left hp0, nilMul_smul_left hp0,
          nilMul_smul_left hp0, nilMul_smul_left hp0, nilMul_smul_left hp0,
          hY2_2Y, hYX_2Y, hXY_2Y, hX2_2Y,
          hmul_nX Y2, hmul_nX YX, hmul_nX XY, hmul_nX X2]
      rw [nilSmul_smul, nilSmul_smul, nilSmul_smul,
          nilNeg_eq_smul hp1 Y2X, nilNeg_eq_smul hp1 YX2, nilNeg_eq_smul hp1 XYX,
          nilSmul_smul, nilSmul_smul, nilSmul_smul]
      have h42 : fpMul c4 c2 = c8 := fpOfNat_mul hp0 4 2
      have hn22 : fpMul (fpNeg c2) c2 = fpNeg c4 := by
        rw [fpNeg_mul hp0, fpOfNat_mul hp0 2 2]
      have h4n1 : fpMul c4 (fpNeg (fpOne p hp1)) = fpNeg c4 := by
        rw [fpMul_neg hp0, fpMul_one hp1]
      have hn2n1 : fpMul (fpNeg c2) (fpNeg (fpOne p hp1)) = c2 := by
        rw [fpNeg_mul hp0, fpMul_neg hp0, fpNeg_neg_self hp0, fpMul_one hp1]
      rw [h42, hn22, h4n1, hn2n1]
      -- Pure abelian rearrangement of the 8 cubic terms
      funext t; simp only [nilAdd]
      generalize nilSmul c8 Y3 t = a1
      generalize nilSmul (fpNeg c4) YXY t = a2
      generalize nilSmul (fpNeg c4) XY2 t = a3
      generalize nilSmul c2 X2Y t = a4
      generalize nilSmul (fpNeg c4) Y2X t = b1
      generalize nilSmul c2 YX2 t = b2
      generalize nilSmul c2 XYX t = b3
      generalize nilNeg X3 t = b4
      -- Both sides are `a1 + b1 + a2 + a3 + b2 + a4 + b3 + b4`
      have normL : fpAdd (fpAdd (fpAdd (fpAdd a1 a2) a3) a4) (fpAdd (fpAdd (fpAdd b1 b2) b3) b4) =
          fpAdd (fpAdd (fpAdd (fpAdd (fpAdd (fpAdd (fpAdd a1 b1) a2) a3) b2) a4) b3) b4 := by
        rw [← fpAdd_assoc _ (fpAdd (fpAdd b1 b2) b3) b4,
            ← fpAdd_assoc _ (fpAdd b1 b2) b3,
            ← fpAdd_assoc _ b1 b2]
        congr 2
        rw [fpAdd_assoc (fpAdd (fpAdd a1 a2) a3) a4 b1, fpAdd_comm a4 b1,
            ← fpAdd_assoc (fpAdd (fpAdd a1 a2) a3) b1 a4,
            fpAdd_assoc (fpAdd a1 a2) a3 b1, fpAdd_comm a3 b1,
            ← fpAdd_assoc (fpAdd a1 a2) b1 a3,
            fpAdd_assoc a1 a2 b1, fpAdd_comm a2 b1, ← fpAdd_assoc a1 b1 a2,
            fpAdd_assoc (fpAdd (fpAdd (fpAdd a1 b1) a2) a3) a4 b2,
            fpAdd_comm a4 b2,
            ← fpAdd_assoc (fpAdd (fpAdd (fpAdd a1 b1) a2) a3) b2 a4]
      have normR : fpAdd (fpAdd (fpAdd a1 b1) (fpAdd a2 a3)) (fpAdd (fpAdd b2 a4) (fpAdd b3 b4)) =
          fpAdd (fpAdd (fpAdd (fpAdd (fpAdd (fpAdd (fpAdd a1 b1) a2) a3) b2) a4) b3) b4 := by
        rw [← fpAdd_assoc (fpAdd a1 b1) a2 a3,
            ← fpAdd_assoc _ (fpAdd b2 a4) (fpAdd b3 b4),
            ← fpAdd_assoc _ b2 a4,
            ← fpAdd_assoc _ b3 b4]
      rw [normL, normR]
    -- Multiply `hL3` by `-inv6` and move `-1` inside!
    rw [hL3]
    have hneg_in : ∀ (A : UTMat p 4), nilSmul (fpNeg (inv6 hp)) A = nilSmul (inv6 hp) (nilNeg A) := fun A => by
      funext t; simp only [nilSmul, nilNeg, fpNeg_mul hp0, fpMul_neg hp0]
    rw [hneg_in]
    congr 1
    funext t
    simp only [nilNeg, nilAdd, nilSmul, fpNeg_add_self hp0, ← fpNeg_mul hp0, fpNeg_neg_self hp0]
  -- Step 3: Compute `P = utMul (utMul (ut4Exp Y) (ut4Exp (-X))) (ut4Exp Y) = (L + ½ L²) + P₃`!
  -- First compute `Q := utMul (ut4Exp Y) (ut4Exp (-X))`:
  -- `Q = (Y - X) + (½ Y² - YX + ½ X²) + (⅙ Y³ - ½ Y²X + ½ YX² - ⅙ X³)`!
  have hP_eq : utMul hp0 (utMul hp0 (ut4Exp hp Y) (ut4Exp hp (nilNeg X))) (ut4Exp hp Y) =
      nilAdd (nilAdd L (nilSmul (inv2 hp) L2)) P3 := by
    -- Compute `Q = utMul (ut4Exp Y) (ut4Exp (-X))` explicitly in `𝒩_4`
    let Q1 := nilAdd Y (nilNeg X)
    let Q2 := nilAdd (nilAdd (nilSmul (inv2 hp) Y2) (nilNeg YX)) (nilSmul (inv2 hp) X2)
    let Q3 := nilSmul (inv6 hp)
      (nilAdd (nilAdd (nilAdd Y3 (nilSmul (fpNeg c3) Y2X)) (nilSmul c3 YX2)) (nilNeg X3))
    have hQ : utMul hp0 (ut4Exp hp Y) (ut4Exp hp (nilNeg X)) = nilAdd (nilAdd Q1 Q2) Q3 := by
      rw [utMul_eq_nil hp0, hEn]; unfold ut4Exp
      have hYnX : nilMul hp0 Y (nilNeg X) = nilNeg YX := by
        rw [nilNeg_eq_smul hp1, nilMul_smul_right hp0, ← nilNeg_eq_smul hp1]
      have hY2nX : nilMul hp0 Y2 (nilNeg X) = nilNeg Y2X := by
        rw [nilNeg_eq_smul hp1, nilMul_smul_right hp0, ← nilNeg_eq_smul hp1]
      have hYX2 : nilMul hp0 Y X2 = YX2 := (nilMul4_assoc hp0 Y X X).symm
      -- Expand `nilMul (Y + ½Y² + ⅙Y³) (-X + ½X² - ⅙X³) = -YX + ½YX² - ½Y²X`
      have hnmQ : nilMul hp0 (nilAdd (nilAdd Y (nilSmul (inv2 hp) Y2)) (nilSmul (inv6 hp) Y3))
          (nilAdd (nilAdd (nilNeg X) (nilSmul (inv2 hp) X2)) (nilSmul (fpNeg (inv6 hp)) X3)) =
          nilAdd (nilNeg YX) (nilAdd (nilSmul (inv2 hp) YX2) (nilSmul (fpNeg (inv2 hp)) Y2X)) := by
        rw [nilMul_add_left hp0, nilMul_add_left hp0,
            nilMul_smul_left hp0 (inv6 hp), nilMul4_quad hp0, nilSmul_zero_mat hp0, nilAdd_zero hp0]
        rw [nilMul_add_right hp0, nilMul_add_right hp0,
            nilMul_smul_right hp0 (fpNeg (inv6 hp)), nilMul4_quad_l hp0, nilSmul_zero_mat hp0, nilAdd_zero hp0]
        rw [nilMul_add_right hp0, nilMul_add_right hp0,
            nilMul_smul_left hp0 (inv2 hp), nilMul_smul_left hp0 (inv2 hp), nilMul_smul_left hp0 (inv2 hp),
            nilMul_smul_right hp0 (fpNeg (inv6 hp)), nilMul4_quad_l hp0, nilSmul_zero_mat hp0,
            nilSmul_zero_mat hp0, nilAdd_zero hp0,
            nilMul_smul_right hp0 (inv2 hp) Y2, nilMul4_quad_m hp0, nilSmul_zero_mat hp0,
            nilSmul_zero_mat hp0, nilAdd_zero hp0]
        rw [nilMul_smul_right hp0 (inv2 hp) Y, hYnX, hYX2, hY2nX,
            nilNeg_eq_smul hp1 Y2X, nilSmul_smul, fpMul_neg hp0, fpMul_one hp1, nilAdd_assoc]
      rw [hnmQ]
      -- Combine scalars via `inv2 = 3 * inv6`!
      dsimp only [Q1, Q2, Q3]
      have h3i6 : inv2 hp = fpMul c3 (inv6 hp) := inv2_eq_three_inv6 hp hp5
      have hn3i6 : fpNeg (inv2 hp) = fpMul (fpNeg c3) (inv6 hp) := by
        rw [h3i6, fpNeg_mul hp0]
      funext t
      simp only [nilAdd, nilSmul, nilNeg]
      rw [fpMul_add (inv6 hp), fpMul_add (inv6 hp), fpMul_add (inv6 hp),
          ← fpMul_assoc (inv6 hp) (fpNeg c3), fpMul_comm (inv6 hp) (fpNeg c3), ← hn3i6,
          ← fpMul_assoc (inv6 hp) c3, fpMul_comm (inv6 hp) c3, ← h3i6,
          fpMul_neg hp0, ← fpNeg_mul hp0 (inv6 hp)]
      -- Pure abelian rearrangement of 9 terms!
      generalize Y t = y; generalize fpNeg (X t) = nx
      generalize fpMul (inv2 hp) (Y2 t) = hy2; generalize fpMul (inv2 hp) (X2 t) = hx2
      generalize fpNeg (YX t) = nyx
      generalize fpMul (inv6 hp) (Y3 t) = sy3; generalize fpMul (fpNeg (inv6 hp)) (X3 t) = snx3
      generalize fpMul (inv2 hp) (YX2 t) = hyx2; generalize fpMul (fpNeg (inv2 hp)) (Y2X t) = hny2x
      have normL : fpAdd (fpAdd (fpAdd (fpAdd y hy2) sy3) (fpAdd (fpAdd nx hx2) snx3))
                         (fpAdd nyx (fpAdd hyx2 hny2x)) =
          fpAdd (fpAdd (fpAdd (fpAdd (fpAdd (fpAdd (fpAdd (fpAdd y nx) hy2) nyx) hx2) sy3) hny2x) hyx2) snx3 := by
        rw [← fpAdd_assoc (fpAdd (fpAdd y hy2) sy3) (fpAdd nx hx2) snx3,
            ← fpAdd_assoc (fpAdd (fpAdd y hy2) sy3) nx hx2,
            fpAdd_assoc (fpAdd y hy2) sy3 nx, fpAdd_comm sy3 nx, ← fpAdd_assoc (fpAdd y hy2) nx sy3,
            fpAdd_assoc y hy2 nx, fpAdd_comm hy2 nx, ← fpAdd_assoc y nx hy2,
            fpAdd_assoc (fpAdd (fpAdd y nx) hy2) sy3 hx2, fpAdd_comm sy3 hx2,
            ← fpAdd_assoc (fpAdd (fpAdd y nx) hy2) hx2 sy3,
            fpAdd_assoc _ snx3 (fpAdd nyx (fpAdd hyx2 hny2x)),
            fpAdd_comm snx3 (fpAdd nyx (fpAdd hyx2 hny2x)),
            ← fpAdd_assoc _ (fpAdd nyx (fpAdd hyx2 hny2x)) snx3]
        congr 1
        rw [← fpAdd_assoc _ nyx (fpAdd hyx2 hny2x),
            fpAdd_assoc (fpAdd (fpAdd (fpAdd y nx) hy2) hx2) sy3 nyx,
            fpAdd_comm sy3 nyx, ← fpAdd_assoc (fpAdd (fpAdd (fpAdd y nx) hy2) hx2) nyx sy3,
            fpAdd_assoc (fpAdd (fpAdd y nx) hy2) hx2 nyx, fpAdd_comm hx2 nyx,
            ← fpAdd_assoc (fpAdd (fpAdd y nx) hy2) nyx hx2,
            fpAdd_comm hyx2 hny2x, ← fpAdd_assoc _ hny2x hyx2]
      have normR : fpAdd (fpAdd (fpAdd y nx) (fpAdd (fpAdd hy2 nyx) hx2))
                         (fpAdd (fpAdd (fpAdd sy3 hny2x) hyx2) snx3) =
          fpAdd (fpAdd (fpAdd (fpAdd (fpAdd (fpAdd (fpAdd (fpAdd y nx) hy2) nyx) hx2) sy3) hny2x) hyx2) snx3 := by
        rw [← fpAdd_assoc (fpAdd y nx) (fpAdd hy2 nyx) hx2,
            ← fpAdd_assoc (fpAdd y nx) hy2 nyx,
            ← fpAdd_assoc _ (fpAdd (fpAdd sy3 hny2x) hyx2) snx3,
            ← fpAdd_assoc _ (fpAdd sy3 hny2x) hyx2,
            ← fpAdd_assoc _ sy3 hny2x]
      rw [normL, normR]
    -- Now compute `utMul Q (ut4Exp Y) = Q + ut4Exp Y + nilMul Q (ut4Exp Y)`!
    rw [hQ, utMul_eq_nil hp0, hL2_exp]
    -- Compute `nilMul (Q1 + Q2 + Q3) (Y + ½ Y² + ⅙ Y³)`!
    -- `Q1 * Y = Y² - XY`; `Q1 * (½ Y²) = ½ Y³ - ½ XY²`; `Q2 * Y = ½ Y³ - YXY + ½ X²Y`; all else = 0!
    have hQ3_kill : ∀ Z, nilMul hp0 Q3 Z = utOne p 4 hp0 := by
      intro Z; dsimp only [Q3, Y3, Y2X, YX2, X3, Y2, X2, YX]
      simp only [nilMul_add_left hp0, nilMul_smul_left hp0, nilNeg_eq_smul hp1,
        nilMul4_quad hp0, nilSmul_zero_mat hp0, nilAdd_zero hp0]
    have hQ2_Y2 : nilMul hp0 Q2 Y2 = utOne p 4 hp0 := by
      dsimp only [Q2, Y2, YX, X2]
      simp only [nilMul_add_left hp0, nilMul_smul_left hp0, nilNeg_eq_smul hp1,
        nilMul4_quad_m hp0, nilSmul_zero_mat hp0, nilAdd_zero hp0]
    have hQ1_Y : nilMul hp0 Q1 Y = nilAdd Y2 (nilNeg XY) := by
      dsimp only [Q1]; rw [nilMul_add_left hp0, nilNeg_eq_smul hp1, nilMul_smul_left hp0,
        ← nilNeg_eq_smul hp1]
    have hQ1_Y2 : nilMul hp0 Q1 Y2 = nilAdd Y3 (nilNeg XY2) := by
      dsimp only [Q1]; rw [nilMul_add_left hp0, nilNeg_eq_smul hp1, nilMul_smul_left hp0,
        ← nilNeg_eq_smul hp1, ← nilMul4_assoc hp0, ← nilMul4_assoc hp0]
    have hQ2_Y : nilMul hp0 Q2 Y =
        nilAdd (nilAdd (nilSmul (inv2 hp) Y3) (nilNeg YXY)) (nilSmul (inv2 hp) X2Y) := by
      dsimp only [Q2]
      rw [nilMul_add_left hp0, nilMul_add_left hp0, nilMul_smul_left hp0, nilMul_smul_left hp0,
          nilNeg_eq_smul hp1 YX, nilMul_smul_left hp0, ← nilNeg_eq_smul hp1]
    have hnmP : nilMul hp0 (nilAdd (nilAdd Q1 Q2) Q3) (ut4Exp hp Y) =
        nilAdd (nilAdd Y2 (nilNeg XY))
               (nilAdd (nilAdd (nilSmul (inv2 hp) Y3) (nilSmul (fpNeg (inv2 hp)) XY2))
                       (nilAdd (nilAdd (nilSmul (inv2 hp) Y3) (nilNeg YXY)) (nilSmul (inv2 hp) X2Y))) := by
      rw [nilMul_add_left hp0, nilMul_add_left hp0, hQ3_kill, nilAdd_zero hp0]
      unfold ut4Exp
      rw [nilMul_add_right hp0, nilMul_add_right hp0,
          nilMul_smul_right hp0 (inv6 hp), nilMul4_quad_l hp0, nilSmul_zero_mat hp0, nilAdd_zero hp0]
      rw [nilMul_add_right hp0, nilMul_add_right hp0,
          nilMul_smul_right hp0 (inv6 hp), nilMul4_quad_l hp0, nilSmul_zero_mat hp0, nilAdd_zero hp0,
          nilMul_smul_right hp0 (inv2 hp) Q2, hQ2_Y2, nilSmul_zero_mat hp0, nilAdd_zero hp0]
      rw [nilMul_smul_right hp0 (inv2 hp) Q1, hQ1_Y, hQ1_Y2, hQ2_Y, nilSmul_add,
          nilNeg_eq_smul hp1 XY2, nilSmul_smul, fpMul_neg hp0, fpMul_one hp1, nilAdd_assoc]
    rw [hnmP]
    -- Now assemble ALL terms of `Q + ut4Exp Y + nilMul Q (ut4Exp Y)` and verify equal to `L + ½ L² + P₃`!
    unfold ut4Exp
    dsimp only [Q1, Q2, Q3, L, nilSub, P3]
    -- Rewrite `inv2 = 3*inv6`, `1 = 6*inv6` and check every single coefficient matches!
    have h3i6 : inv2 hp = fpMul c3 (inv6 hp) := inv2_eq_three_inv6 hp hp5
    have h6i6 : fpOne p hp1 = fpMul c6 (inv6 hp) := one_eq_six_inv6 hp hp5
    have hY2_sum : ∀ (a : Fp p), fpAdd (fpAdd (fpMul (inv2 hp) a) (fpMul (inv2 hp) a)) a = fpMul c2 a := by
      intro a
      rw [← fpAdd_mul, inv2_add_inv2 hp hp5, fpOne_mul hp1]
      have : c2 = fpAdd (fpOne p hp1) (fpOne p hp1) := by
        rw [← fpOfNat_one hp1, fpOfNat_add hp0 1 1]
      rw [this, fpAdd_mul, fpOne_mul hp1]
    have hY3_sum : ∀ (a : Fp p),
        fpAdd (fpAdd (fpAdd (fpMul (inv6 hp) a) (fpMul (inv6 hp) a))
                     (fpMul (inv2 hp) a)) (fpMul (inv2 hp) a) =
        fpMul (inv6 hp) (fpMul c8 a) := by
      intro a
      have hi6_1 : inv6 hp = fpMul (fpOfNat p hp0 1) (inv6 hp) := by
        rw [fpOfNat_one hp1, fpOne_mul hp1]
      have hc_sum : fpAdd (fpAdd (fpAdd (inv6 hp) (inv6 hp)) (inv2 hp)) (inv2 hp) = fpMul c8 (inv6 hp) := by
        calc
          fpAdd (fpAdd (fpAdd (inv6 hp) (inv6 hp)) (inv2 hp)) (inv2 hp)
            = fpAdd (fpAdd (fpAdd (fpMul (fpOfNat p hp0 1) (inv6 hp)) (fpMul (fpOfNat p hp0 1) (inv6 hp)))
                           (fpMul c3 (inv6 hp))) (fpMul c3 (inv6 hp)) := by rw [← hi6_1, ← h3i6]
          _ = fpMul (fpAdd (fpAdd (fpAdd (fpOfNat p hp0 1) (fpOfNat p hp0 1)) c3) c3) (inv6 hp) := by
                rw [fpAdd_mul, fpAdd_mul, fpAdd_mul]
          _ = fpMul c8 (inv6 hp) := by
                dsimp only [c3, c8]; rw [fpOfNat_add hp0 1 1, fpOfNat_add hp0 2 3, fpOfNat_add hp0 5 3]
      calc
        fpAdd (fpAdd (fpAdd (fpMul (inv6 hp) a) (fpMul (inv6 hp) a)) (fpMul (inv2 hp) a)) (fpMul (inv2 hp) a)
          = fpMul (fpAdd (fpAdd (fpAdd (inv6 hp) (inv6 hp)) (inv2 hp)) (inv2 hp)) a := by
              rw [fpAdd_mul, fpAdd_mul, fpAdd_mul]
        _ = fpMul (fpMul c8 (inv6 hp)) a := by rw [hc_sum]
        _ = fpMul (inv6 hp) (fpMul c8 a) := by rw [fpMul_comm c8 (inv6 hp), fpMul_assoc]
    have hn3i6_a : ∀ (a : Fp p), fpMul (fpNeg (inv2 hp)) a = fpMul (inv6 hp) (fpMul (fpNeg c3) a) := by
      intro a
      rw [h3i6, fpNeg_mul hp0, fpNeg_mul hp0, fpMul_assoc, fpMul_comm (inv6 hp) a,
          ← fpMul_assoc, fpMul_comm _ (inv6 hp), fpMul_neg hp0]
    have hn6i6_a : ∀ (a : Fp p), fpNeg a = fpMul (inv6 hp) (fpMul (fpNeg c6) a) := by
      intro a
      rw [← fpNeg_one_mul hp1 a, h6i6, fpNeg_mul hp0, fpNeg_mul hp0, fpMul_assoc,
          fpMul_comm (inv6 hp) a, ← fpMul_assoc, fpMul_comm _ (inv6 hp), fpMul_neg hp0]
    have hp3i6_a : ∀ (a : Fp p), fpMul (inv2 hp) a = fpMul (inv6 hp) (fpMul c3 a) := by
      intro a
      rw [h3i6, fpMul_assoc, fpMul_comm (inv6 hp) a, ← fpMul_assoc, fpMul_comm _ (inv6 hp)]
    funext t
    simp only [nilAdd, nilSmul, nilNeg, nilSub, fpSub]
    -- Expand `inv6 * (...)` on BOTH `Q3` and `P3`
    rw [fpMul_add (inv6 hp), fpMul_add (inv6 hp), fpMul_add (inv6 hp), fpMul_add (inv6 hp),
        fpMul_add (inv6 hp), fpMul_add (inv6 hp), fpMul_add (inv6 hp), fpMul_add (inv6 hp),
        fpMul_add (inv6 hp)]
    rw [← hn3i6_a (XY2 t), ← hn6i6_a (YXY t), ← hp3i6_a (X2Y t), ← hY3_sum (Y3 t), ← hY2_sum (Y2 t)]
    -- Now BOTH sides contain the EXACT SAME 14 summands in `Fp p`!
    -- Generalize all 14 summands and normalize both sides to a single canonical left-associated sum!
    generalize Y t = t1
    generalize fpNeg (X t) = t2
    generalize fpMul (inv2 hp) (Y2 t) = t3
    generalize fpNeg (YX t) = t4
    generalize fpMul (inv2 hp) (X2 t) = t5
    generalize fpMul (inv6 hp) (Y3 t) = t6
    generalize fpMul (inv6 hp) (fpMul (fpNeg c3) (Y2X t)) = t7
    generalize fpMul (inv6 hp) (fpMul c3 (YX2 t)) = t8
    generalize fpMul (inv6 hp) (fpNeg (X3 t)) = t9
    generalize Y2 t = t10
    generalize fpNeg (XY t) = t11
    generalize fpMul (inv2 hp) (Y3 t) = t12
    generalize fpMul (fpNeg (inv2 hp)) (XY2 t) = t13
    generalize fpNeg (YXY t) = t14
    generalize fpMul (inv2 hp) (X2Y t) = t15
    -- Group cleanly into 4 buckets: deg1 `B1`, deg2 `B2`, deg3-Y3 `B3a`, deg3-rest `B3b`!
    let B1 := fpAdd (fpAdd t1 t1) t2
    let B2 := fpAdd (fpAdd (fpAdd (fpAdd (fpAdd t3 t3) t10) t4) t11) t5
    let B3a := fpAdd (fpAdd (fpAdd t6 t6) t12) t12
    let B3b := fpAdd (fpAdd (fpAdd (fpAdd t7 t14) t13) (fpAdd t8 t15)) t9
    have hRHS :
        fpAdd (fpAdd (fpAdd (fpAdd t1 t1) t2)
                     (fpAdd (fpAdd (fpAdd (fpAdd (fpAdd t3 t3) t10) t4) t11) t5))
              (fpAdd (fpAdd (fpAdd (fpAdd (fpAdd (fpAdd t6 t6) t12) t12) t7) (fpAdd t14 t13))
                     (fpAdd (fpAdd t8 t15) t9)) =
        fpAdd (fpAdd B1 B2) (fpAdd B3a B3b) := by
      dsimp only [B1, B2, B3a, B3b]
      congr 1
      rw [fpAdd_assoc (fpAdd B3a t7) (fpAdd t14 t13) (fpAdd (fpAdd t8 t15) t9),
          fpAdd_assoc B3a t7 (fpAdd (fpAdd t14 t13) (fpAdd (fpAdd t8 t15) t9)),
          ← fpAdd_assoc t7 (fpAdd t14 t13) (fpAdd (fpAdd t8 t15) t9),
          ← fpAdd_assoc t7 t14 t13,
          ← fpAdd_assoc (fpAdd (fpAdd t7 t14) t13) (fpAdd t8 t15) t9]
    have hLHS :
        fpAdd (fpAdd (fpAdd (fpAdd (fpAdd t1 t2) (fpAdd (fpAdd t3 t4) t5))
                            (fpAdd (fpAdd (fpAdd t6 t7) t8) t9))
                     (fpAdd (fpAdd t1 t3) t6))
              (fpAdd (fpAdd t10 t11)
                     (fpAdd (fpAdd t12 t13) (fpAdd (fpAdd t12 t14) t15))) =
        fpAdd (fpAdd B1 B2) (fpAdd B3a B3b) := by
      -- Pull each of the 4 parts into `(B1, B2, B3a, B3b)`!
      -- Part 1: `(t1+t2) + (t3+t4+t5) + (t6+t7+t8+t9)`
      -- Part 2: `t1 + t3 + t6`
      -- Part 3: `(t10 + t11) + (t12 + t13) + (t12 + t14 + t15)`
      -- Helper: abelian 4-bucket combiner
      have hcomb : ∀ (a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 : Fp p),
          fpAdd (fpAdd (fpAdd (fpAdd a1 a2) (fpAdd a3 a4))
                       (fpAdd (fpAdd b1 b2) (fpAdd b3 b4)))
                (fpAdd (fpAdd c1 c2) (fpAdd c3 c4)) =
          fpAdd (fpAdd (fpAdd (fpAdd a1 b1) c1) (fpAdd (fpAdd a2 b2) c2))
                (fpAdd (fpAdd (fpAdd a3 b3) c3) (fpAdd (fpAdd a4 b4) c4)) := by
        intro a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4
        -- Prove pair-combiner twice!
        have hp2 : ∀ (x1 y1 x2 y2 : Fp p),
            fpAdd (fpAdd x1 x2) (fpAdd y1 y2) = fpAdd (fpAdd x1 y1) (fpAdd x2 y2) := by
          intro x1 y1 x2 y2
          rw [fpAdd_assoc x1 x2 (fpAdd y1 y2), ← fpAdd_assoc x2 y1 y2,
              fpAdd_comm x2 y1, fpAdd_assoc y1 x2 y2, ← fpAdd_assoc x1 y1 (fpAdd x2 y2)]
        rw [hp2 (fpAdd a1 a2) (fpAdd b1 b2) (fpAdd a3 a4) (fpAdd b3 b4),
            hp2 a1 b1 a2 b2, hp2 a3 b3 a4 b4,
            hp2 (fpAdd (fpAdd a1 b1) (fpAdd a2 b2)) (fpAdd c1 c2)
                (fpAdd (fpAdd a3 b3) (fpAdd a4 b4)) (fpAdd c3 c4),
            hp2 (fpAdd a1 b1) c1 (fpAdd a2 b2) c2,
            hp2 (fpAdd a3 b3) c3 (fpAdd a4 b4) c4]
      have hP1 : fpAdd (fpAdd (fpAdd t1 t2) (fpAdd (fpAdd t3 t4) t5))
                       (fpAdd (fpAdd (fpAdd t6 t7) t8) t9) =
          fpAdd (fpAdd (fpAdd t1 t2) (fpAdd (fpAdd t3 t4) t5))
                (fpAdd t6 (fpAdd (fpAdd t7 t8) t9)) := by
        congr 1; rw [fpAdd_assoc t6 t7 t8, fpAdd_assoc t6 (fpAdd t7 t8) t9]
      have hP2 : fpAdd (fpAdd t1 t3) t6 =
          fpAdd (fpAdd t1 t3) (fpAdd t6 (fpZero p hp0)) := by rw [fpAdd_zero hp0]
      have hP3 : fpAdd (fpAdd t10 t11)
                       (fpAdd (fpAdd t12 t13) (fpAdd (fpAdd t12 t14) t15)) =
          fpAdd (fpAdd (fpZero p hp0) (fpAdd t10 t11))
                (fpAdd (fpAdd t12 t12) (fpAdd (fpAdd t13 t14) t15)) := by
        rw [fpZero_add hp0]; congr 1
        rw [fpAdd_assoc t12 t13 (fpAdd (fpAdd t12 t14) t15),
            ← fpAdd_assoc t13 (fpAdd t12 t14) t15,
            ← fpAdd_assoc t13 t12 t14, fpAdd_comm t13 t12,
            fpAdd_assoc t12 t13 t14, fpAdd_assoc t12 (fpAdd t13 t14) t15,
            ← fpAdd_assoc t12 t12 (fpAdd (fpAdd t13 t14) t15)]
      rw [hP1, hP2, hP3, hcomb]
      -- Now match each of the 4 buckets individually!
      have hB1 : fpAdd (fpAdd (fpAdd t1 t2) t1) (fpZero p hp0) = B1 := by
        dsimp only [B1]; rw [fpAdd_zero hp0, fpAdd_assoc t1 t2 t1, fpAdd_comm t2 t1, ← fpAdd_assoc]
      have hB2 : fpAdd (fpAdd (fpAdd (fpAdd t3 t4) t5) t3) (fpAdd t10 t11) = B2 := by
        dsimp only [B2]
        rw [fpAdd_assoc (fpAdd t3 t4) t5 t3, fpAdd_comm t5 t3, ← fpAdd_assoc (fpAdd t3 t4) t3 t5,
            fpAdd_assoc t3 t4 t3, fpAdd_comm t4 t3, ← fpAdd_assoc t3 t3 t4,
            fpAdd_assoc (fpAdd (fpAdd t3 t3) t4) t5 (fpAdd t10 t11),
            fpAdd_comm t5 (fpAdd t10 t11), ← fpAdd_assoc (fpAdd (fpAdd t3 t3) t4) (fpAdd t10 t11) t5,
            ← fpAdd_assoc (fpAdd (fpAdd t3 t3) t4) t10 t11,
            fpAdd_assoc (fpAdd t3 t3) t4 t10, fpAdd_comm t4 t10, ← fpAdd_assoc (fpAdd t3 t3) t10 t4]
      have hB3a : fpAdd (fpAdd t6 t6) (fpAdd t12 t12) = B3a := by
        dsimp only [B3a]; rw [← fpAdd_assoc]
      have hB3b : fpAdd (fpAdd (fpAdd (fpAdd t7 t8) t9) (fpZero p hp0))
                        (fpAdd (fpAdd t13 t14) t15) = B3b := by
        dsimp only [B3b]
        rw [fpAdd_zero hp0, fpAdd_assoc (fpAdd t7 t8) t9 (fpAdd (fpAdd t13 t14) t15),
            fpAdd_comm t9 (fpAdd (fpAdd t13 t14) t15),
            ← fpAdd_assoc (fpAdd t7 t8) (fpAdd (fpAdd t13 t14) t15) t9]
        congr 1
        rw [fpAdd_comm t13 t14, fpAdd_assoc t7 t8 (fpAdd (fpAdd t14 t13) t15),
            ← fpAdd_assoc t8 (fpAdd t14 t13) t15, fpAdd_comm t8 (fpAdd t14 t13),
            fpAdd_assoc (fpAdd t14 t13) t8 t15, ← fpAdd_assoc t7 (fpAdd t14 t13) (fpAdd t8 t15),
            ← fpAdd_assoc t7 t14 t13]
      rw [hB1, hB2, hB3a, hB3b]
    rw [hLHS, hRHS]
  -- Step 4: Apply `ut4Log_of_decomp` and cancel `P₃ - ⅙ L³ = ut4PalindromicComm`!
  rw [hP_eq, ut4Log_of_decomp hp hp5 L P3 hP3_L hP3_R, nilAdd_assoc]
  congr 1
  rw [hL3_exp]
  dsimp only [P3, ut4PalindromicComm]
  rw [← nilSmul_add]
  congr 1
  -- Combine matching cubic terms:
  -- `8 - 8 = 0`, `-3 + 4 = 1`, `-6 + 4 = -2`, `-3 + 4 = 1`, `3 - 2 = 1`, `3 - 2 = 1`, `-2`, `-1 + 1 = 0`!
  have h8 : fpAdd c8 (fpNeg c8) = fpZero p hp0 := fpAdd_neg hp0 _
  have h34 : fpAdd (fpNeg c3) c4 = fpOne p hp1 := by
    have h : c4 = fpAdd c3 (fpOne p hp1) := by
      dsimp only [c4, c3]; rw [← fpOfNat_one hp1, fpOfNat_add hp0 3 1]
    rw [h, ← fpAdd_assoc, fpAdd_comm (fpNeg c3) c3, fpAdd_neg hp0, fpZero_add hp0]
  have h64 : fpAdd (fpNeg c6) c4 = fpNeg c2 := by
    have h : c6 = fpAdd c4 c2 := by dsimp only [c6, c4, c2]; exact (fpOfNat_add hp0 4 2).symm
    rw [h, fpNeg_add_self hp0, fpAdd_assoc, fpAdd_comm (fpNeg c2) c4, ← fpAdd_assoc,
        fpAdd_comm (fpNeg c4) c4, fpAdd_neg hp0, fpZero_add hp0]
  have h32 : fpAdd c3 (fpNeg c2) = fpOne p hp1 := by
    have h : c3 = fpAdd (fpOne p hp1) c2 := by
      dsimp only [c3, c2]; rw [← fpOfNat_one hp1, fpOfNat_add hp0 1 2]
    rw [h, fpAdd_assoc, fpAdd_neg hp0, fpAdd_zero hp0]
  funext t
  simp only [nilAdd, nilSmul, nilNeg]
  change fpAdd (fpAdd (fpAdd (fpAdd (fpMul c8 (Y3 t)) (fpMul (fpNeg c3) (Y2X t)))
                             (fpAdd (fpMul (fpNeg c6) (YXY t)) (fpMul (fpNeg c3) (XY2 t))))
                      (fpAdd (fpAdd (fpMul c3 (YX2 t)) (fpMul c3 (X2Y t))) (fpNeg (X3 t))))
               (fpAdd (fpAdd (fpAdd (fpMul (fpNeg c8) (Y3 t)) (fpMul c4 (Y2X t)))
                             (fpAdd (fpMul c4 (YXY t)) (fpMul c4 (XY2 t))))
                      (fpAdd (fpAdd (fpMul (fpNeg c2) (YX2 t)) (fpMul (fpNeg c2) (X2Y t)))
                             (fpAdd (fpMul (fpNeg c2) (XYX t)) (X3 t)))) =
         fpAdd (fpAdd (fpAdd (Y2X t) (fpMul (fpNeg c2) (YXY t))) (XY2 t))
               (fpAdd (fpAdd (X2Y t) (fpMul (fpNeg c2) (XYX t))) (YX2 t))
  generalize Y3 t = m1; generalize Y2X t = m2; generalize YXY t = m3; generalize XY2 t = m4
  generalize YX2 t = m5; generalize X2Y t = m6; generalize XYX t = m7; generalize X3 t = m8
  -- Pair off each of the 8 matching monomials!
  have hpair4 : ∀ (a1 a2 a3 a4 b1 b2 b3 b4 : Fp p),
      fpAdd (fpAdd (fpAdd a1 a2) (fpAdd a3 a4)) (fpAdd (fpAdd b1 b2) (fpAdd b3 b4)) =
      fpAdd (fpAdd (fpAdd a1 b1) (fpAdd a2 b2)) (fpAdd (fpAdd a3 b3) (fpAdd a4 b4)) := by
    intro a1 a2 a3 a4 b1 b2 b3 b4
    have hp2 : ∀ (x1 y1 x2 y2 : Fp p),
        fpAdd (fpAdd x1 x2) (fpAdd y1 y2) = fpAdd (fpAdd x1 y1) (fpAdd x2 y2) := by
      intro x1 y1 x2 y2
      rw [fpAdd_assoc x1 x2 (fpAdd y1 y2), ← fpAdd_assoc x2 y1 y2,
          fpAdd_comm x2 y1, fpAdd_assoc y1 x2 y2, ← fpAdd_assoc x1 y1 (fpAdd x2 y2)]
    rw [hp2 (fpAdd a1 a2) (fpAdd b1 b2) (fpAdd a3 a4) (fpAdd b3 b4),
        hp2 a1 b1 a2 b2, hp2 a3 b3 a4 b4]
  have hp2 : ∀ (x1 y1 x2 y2 : Fp p),
      fpAdd (fpAdd x1 x2) (fpAdd y1 y2) = fpAdd (fpAdd x1 y1) (fpAdd x2 y2) := by
    intro x1 y1 x2 y2
    rw [fpAdd_assoc x1 x2 (fpAdd y1 y2), ← fpAdd_assoc x2 y1 y2,
        fpAdd_comm x2 y1, fpAdd_assoc y1 x2 y2, ← fpAdd_assoc x1 y1 (fpAdd x2 y2)]
  -- Left half (`Y3, Y2X, YXY, XY2`):
  have hL : fpAdd (fpAdd (fpAdd (fpMul c8 m1) (fpMul (fpNeg c8) m1))
                         (fpAdd (fpMul (fpNeg c3) m2) (fpMul c4 m2)))
                  (fpAdd (fpAdd (fpMul (fpNeg c6) m3) (fpMul c4 m3))
                         (fpAdd (fpMul (fpNeg c3) m4) (fpMul c4 m4))) =
      fpAdd (fpAdd m2 (fpMul (fpNeg c2) m3)) m4 := by
    rw [← fpAdd_mul, ← fpAdd_mul, ← fpAdd_mul, ← fpAdd_mul,
        h8, h34, h64, fpZero_mul hp0, fpZero_add hp0, fpOne_mul hp1, fpOne_mul hp1, ← fpAdd_assoc]
  -- Right half (`YX2, X2Y, XYX, X3`):
  have hR : fpAdd (fpAdd (fpAdd (fpMul c3 m5) (fpMul c3 m6)) (fpNeg m8))
                  (fpAdd (fpAdd (fpMul (fpNeg c2) m5) (fpMul (fpNeg c2) m6))
                         (fpAdd (fpMul (fpNeg c2) m7) m8)) =
      fpAdd (fpAdd m6 (fpMul (fpNeg c2) m7)) m5 := by
    rw [hp2 (fpAdd (fpMul c3 m5) (fpMul c3 m6)) (fpAdd (fpMul (fpNeg c2) m5) (fpMul (fpNeg c2) m6)),
        hp2 (fpMul c3 m5) (fpMul (fpNeg c2) m5) (fpMul c3 m6) (fpMul (fpNeg c2) m6),
        ← fpAdd_mul, ← fpAdd_mul, h32, fpOne_mul hp1, fpOne_mul hp1]
    have h80 : fpAdd (fpNeg m8) (fpAdd (fpMul (fpNeg c2) m7) m8) = fpMul (fpNeg c2) m7 := by
      rw [fpAdd_comm (fpMul (fpNeg c2) m7) m8, ← fpAdd_assoc, fpAdd_comm (fpNeg m8) m8,
          fpAdd_neg hp0, fpZero_add hp0]
    rw [h80, fpAdd_comm m5 m6, fpAdd_assoc m6 m5 (fpMul (fpNeg c2) m7),
        fpAdd_comm m5 (fpMul (fpNeg c2) m7), ← fpAdd_assoc]
  let A1 := fpAdd (fpAdd (fpMul c8 m1) (fpMul (fpNeg c3) m2)) (fpAdd (fpMul (fpNeg c6) m3) (fpMul (fpNeg c3) m4))
  let A2 := fpAdd (fpAdd (fpMul c3 m5) (fpMul c3 m6)) (fpNeg m8)
  let B1 := fpAdd (fpAdd (fpMul (fpNeg c8) m1) (fpMul c4 m2)) (fpAdd (fpMul c4 m3) (fpMul c4 m4))
  let B2 := fpAdd (fpAdd (fpMul (fpNeg c2) m5) (fpMul (fpNeg c2) m6)) (fpAdd (fpMul (fpNeg c2) m7) m8)
  change fpAdd (fpAdd A1 A2) (fpAdd B1 B2) = _
  rw [hp2 A1 B1 A2 B2]
  dsimp only [A1, A2, B1, B2]
  rw [hpair4 (fpMul c8 m1) (fpMul (fpNeg c3) m2), hL, hR]

/-! ### 5. Subadditive Weight Slice-Rank Theorem for `U_4(𝔽_p)^n` (`p ≥ 5`) -/

/-- Decoupled weight function on `U_4`: height-1 entries get weight `a`,
    decoupled height-2 entries `(0,2)` and `(1,3)` get ANY independent weight `b`,
    and the cubic corner `(0,3)` gets weight `3*a`!
    Crucially, **NO `2*a ≤ b` superadditivity hypothesis is needed** (`b < 2*a` works!). -/
def palWt (a b : Nat) (i j : Nat) : Nat :=
  if j - i = 1 then a
  else if j - i = 2 then b
  else 3 * a

/-- Coordinate-wise logarithmic indicator 3-tensor on `(𝔲_4(𝔽_p)^n)³` for `C = B · A⁻¹ · B`. -/
def ut4PalInd (p n : Nat) (hp : IsPrimeNat p) (x y z : VecFp p (n * dimU 4)) : Fp p :=
  let hp1 := isPrimeNat_gt_one hp
  let hp0 := isPrimeNat_pos hp
  fprod p hp1 (List.finRange (n * dimU 4)) (fun idx =>
    let hd : 0 < dimU 4 := by decide
    let l : Fin n := ⟨idx.val / dimU 4, div_lt_of_lt_mul_right idx.isLt⟩
    let t : Fin (dimU 4) := ⟨idx.val % dimU 4, Nat.mod_lt _ hd⟩
    let X := unflattenUT x l
    let Y := unflattenUT y l
    let Z := unflattenUT z l
    let target := nilAdd (nilSub (nilAdd Y Y) X) (ut4PalindromicComm hp X Y)
    fpIndZero hp1 (fpSub (Z t) (target t)))

/-- **Core Subadditive Graded Degree Theorem for `ut4PalInd`:**
    For EVERY prime `p ≥ 5` and EVERY `a, b : Nat` (including strictly subadditive `b < 2*a`!),
    `ut4PalInd` has weighted degree ≤ `maxWt p (n * 6) (liftedWt 4 n (palWt a b))`! -/
theorem ut4PalInd_wtdPoly {p n : Nat} (hp : IsPrimeNat p) (a b : Nat) :
    WtdPoly p (isPrimeNat_gt_one hp) (n * dimU 4) (liftedWt 4 n (palWt a b))
      (maxWt p (n * dimU 4) (liftedWt 4 n (palWt a b)))
      (ut4PalInd p n hp) := by
  have hp0 := isPrimeNat_pos hp
  have hp1 := isPrimeNat_gt_one hp
  have hd : 0 < dimU 4 := by decide
  unfold ut4PalInd
  have hmax : maxWt p (n * dimU 4) (liftedWt 4 n (palWt a b)) =
      natSum (List.finRange (n * dimU 4)) (fun idx => (p - 1) * liftedWt 4 n (palWt a b) idx) := by
    unfold maxWt; exact natSum_mul_left (p - 1) _ _
  rw [hmax]
  apply wtdPoly_fprod hp (List.finRange (n * dimU 4)) (fun idx => (p - 1) * liftedWt 4 n (palWt a b) idx)
  intro idx _
  let l : Fin n := ⟨idx.val / dimU 4, div_lt_of_lt_mul_right idx.isLt⟩
  let t : Fin (dimU 4) := ⟨idx.val % dimU 4, Nat.mod_lt _ hd⟩
  let pr := (upperPairs 4)[t.val]'t.isLt
  have hpr : pr.1 < pr.2 ∧ pr.2 < 4 := mem_upperPairs.mp (List.getElem_mem t.isLt)
  have hwt_idx : liftedWt 4 n (palWt a b) idx = palWt a b pr.1 pr.2 := by
    unfold liftedWt; simp [hd, pr, t]
  have hidx_eq : flatIdx 4 l t = idx := by
    apply Fin.ext; dsimp [flatIdx, l, t]
    rw [Nat.mul_comm (idx.val / dimU 4), Nat.div_add_mod]
  -- Helper: coordinates of `X`, `Y`, `Z` at `t` have weighted degree `liftedWt 4 n (palWt a b) idx`
  have hXt : WtdPoly p hp1 (n * dimU 4) (liftedWt 4 n (palWt a b)) (liftedWt 4 n (palWt a b) idx)
      (fun x _ _ => (unflattenUT x l) t) := by
    have heq : (fun (x _ _ : VecFp p (n * dimU 4)) => (unflattenUT x l) t) =
        (fun (x _ _ : VecFp p (n * dimU 4)) => x idx) := by
      funext x y z; dsimp [unflattenUT]; rw [hidx_eq]
    rw [heq]; exact wtdPoly_coordX hp1 _ idx
  have hYt : WtdPoly p hp1 (n * dimU 4) (liftedWt 4 n (palWt a b)) (liftedWt 4 n (palWt a b) idx)
      (fun _ y _ => (unflattenUT y l) t) := by
    have heq : (fun (_ y _ : VecFp p (n * dimU 4)) => (unflattenUT y l) t) =
        (fun (_ y _ : VecFp p (n * dimU 4)) => y idx) := by
      funext x y z; dsimp [unflattenUT]; rw [hidx_eq]
    rw [heq]; exact wtdPoly_coordY hp1 _ idx
  have hZt : WtdPoly p hp1 (n * dimU 4) (liftedWt 4 n (palWt a b)) (liftedWt 4 n (palWt a b) idx)
      (fun _ _ z => (unflattenUT z l) t) := by
    have heq : (fun (_ _ z : VecFp p (n * dimU 4)) => (unflattenUT z l) t) =
        (fun (_ _ z : VecFp p (n * dimU 4)) => z idx) := by
      funext x y z; dsimp [unflattenUT]; rw [hidx_eq]
    rw [heq]; exact wtdPoly_coordZ hp1 _ idx
  -- Show `ut4PalindromicComm` at entry `t` has weighted degree ≤ `liftedWt 4 n (palWt a b) idx`!
  -- Specifically: for ALL 5 entries with `pr ≠ (0, 3)`, `ut4PalindromicComm` is ZERO (degree 0)!
  -- For `pr = (0, 3)`, `palWt a b 0 3 = 3*a`, and each of the 6 triple products has degree `a + a + a = 3*a`!
  have hcomm_wt : WtdPoly p hp1 (n * dimU 4) (liftedWt 4 n (palWt a b)) (liftedWt 4 n (palWt a b) idx)
      (fun x y _ => (ut4PalindromicComm hp (unflattenUT x l) (unflattenUT y l)) t) := by
    -- Helper: triple product `(U · V · W)` at `(pr.1, pr.2)`
    have htriple_wt : ∀ (U V W : VecFp p (n * dimU 4) → VecFp p (n * dimU 4) → VecFp p (n * dimU 4) → UTMat p 4),
        (WtdPoly p hp1 (n * dimU 4) (liftedWt 4 n (palWt a b)) a (fun x y z => utEntry hp0 (U x y z) 0 1)) →
        (WtdPoly p hp1 (n * dimU 4) (liftedWt 4 n (palWt a b)) a (fun x y z => utEntry hp0 (V x y z) 1 2)) →
        (WtdPoly p hp1 (n * dimU 4) (liftedWt 4 n (palWt a b)) a (fun x y z => utEntry hp0 (W x y z) 2 3)) →
        WtdPoly p hp1 (n * dimU 4) (liftedWt 4 n (palWt a b)) (liftedWt 4 n (palWt a b) idx)
          (fun x y z => (nilMul hp0 (nilMul hp0 (U x y z) (V x y z)) (W x y z)) t) := by
      intro U V W hU hV hW
      have ht_eq : ∀ M : UTMat p 4, M t = utEntry hp0 M pr.1 pr.2 := fun M => by
        rw [utEntry_of_lt hp0 M hpr.1 hpr.2, pairIdx_upperPairs_getElem t]
      have hfn : (fun x y z => (nilMul hp0 (nilMul hp0 (U x y z) (V x y z)) (W x y z)) t) =
          (fun x y z => utEntry hp0 (nilMul hp0 (nilMul hp0 (U x y z) (V x y z)) (W x y z)) pr.1 pr.2) := by
        funext x y z; exact ht_eq _
      rw [hfn]
      -- Case split on the 6 possible values of `(pr.1, pr.2)`!
      have hcases : (pr.1 = 0 ∧ pr.2 = 1) ∨ (pr.1 = 1 ∧ pr.2 = 2) ∨ (pr.1 = 2 ∧ pr.2 = 3) ∨
                    (pr.1 = 0 ∧ pr.2 = 2) ∨ (pr.1 = 1 ∧ pr.2 = 3) ∨ (pr.1 = 0 ∧ pr.2 = 3) := by omega
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hz : (fun x y z => utEntry hp0 (nilMul hp0 (nilMul hp0 (U x y z) (V x y z)) (W x y z)) pr.1 pr.2) =
            (fun _ _ _ => fpZero p hp0) := by funext x y z; rw [h1, h2]; exact nilMul4_triple_entry_01 hp0 _ _ _
        rw [hz]; exact wtdPoly_mono (wtdPoly_const hp1 _ _) (Nat.zero_le _)
      · have hz : (fun x y z => utEntry hp0 (nilMul hp0 (nilMul hp0 (U x y z) (V x y z)) (W x y z)) pr.1 pr.2) =
            (fun _ _ _ => fpZero p hp0) := by funext x y z; rw [h1, h2]; exact nilMul4_triple_entry_12 hp0 _ _ _
        rw [hz]; exact wtdPoly_mono (wtdPoly_const hp1 _ _) (Nat.zero_le _)
      · have hz : (fun x y z => utEntry hp0 (nilMul hp0 (nilMul hp0 (U x y z) (V x y z)) (W x y z)) pr.1 pr.2) =
            (fun _ _ _ => fpZero p hp0) := by funext x y z; rw [h1, h2]; exact nilMul4_triple_entry_23 hp0 _ _ _
        rw [hz]; exact wtdPoly_mono (wtdPoly_const hp1 _ _) (Nat.zero_le _)
      · have hz : (fun x y z => utEntry hp0 (nilMul hp0 (nilMul hp0 (U x y z) (V x y z)) (W x y z)) pr.1 pr.2) =
            (fun _ _ _ => fpZero p hp0) := by funext x y z; rw [h1, h2]; exact nilMul4_triple_entry_02 hp0 _ _ _
        rw [hz]; exact wtdPoly_mono (wtdPoly_const hp1 _ _) (Nat.zero_le _)
      · have hz : (fun x y z => utEntry hp0 (nilMul hp0 (nilMul hp0 (U x y z) (V x y z)) (W x y z)) pr.1 pr.2) =
            (fun _ _ _ => fpZero p hp0) := by funext x y z; rw [h1, h2]; exact nilMul4_triple_entry_13 hp0 _ _ _
        rw [hz]; exact wtdPoly_mono (wtdPoly_const hp1 _ _) (Nat.zero_le _)
      · have h03 : (fun x y z => utEntry hp0 (nilMul hp0 (nilMul hp0 (U x y z) (V x y z)) (W x y z)) pr.1 pr.2) =
            (fun x y z => fpMul (fpMul (utEntry hp0 (U x y z) 0 1) (utEntry hp0 (V x y z) 1 2))
                                (utEntry hp0 (W x y z) 2 3)) := by
          funext x y z; rw [h1, h2]; exact nilMul4_triple_entry_03 hp0 _ _ _
        rw [h03, hwt_idx, h1, h2]
        have h3a : palWt a b 0 3 = (a + a) + a := by unfold palWt; simp; omega
        rw [h3a]
        exact wtdPoly_mul hp (wtdPoly_mul hp hU hV) hW
    -- Height-1 coordinate `WtdPoly` bounds for `X` and `Y`
    have hX_h1 : ∀ i j, i < j → j < 4 → j - i = 1 →
        WtdPoly p hp1 (n * dimU 4) (liftedWt 4 n (palWt a b)) a
          (fun x _ _ => utEntry hp0 (unflattenUT x l) i j) := by
      intro i j hij hjd h1
      have hcoord : (fun (x _ _ : VecFp p (n * dimU 4)) => utEntry hp0 (unflattenUT x l) i j) =
          (fun (x _ _ : VecFp p (n * dimU 4)) => x (flatIdx 4 l (pairIdx 4 i j hij hjd))) := by
        funext x y z; rw [utEntry_of_lt hp0 _ hij hjd]; rfl
      have hwa : liftedWt 4 n (palWt a b) (flatIdx 4 l (pairIdx 4 i j hij hjd)) = a := by
        rw [liftedWt_flatIdx]; unfold palWt; simp [h1]
      rw [hcoord]
      exact wtdPoly_mono (wtdPoly_coordX hp1 (liftedWt 4 n (palWt a b)) (flatIdx 4 l (pairIdx 4 i j hij hjd))) (Nat.le_of_eq hwa)
    have hY_h1 : ∀ i j, i < j → j < 4 → j - i = 1 →
        WtdPoly p hp1 (n * dimU 4) (liftedWt 4 n (palWt a b)) a
          (fun _ y _ => utEntry hp0 (unflattenUT y l) i j) := by
      intro i j hij hjd h1
      have hcoord : (fun (_ y _ : VecFp p (n * dimU 4)) => utEntry hp0 (unflattenUT y l) i j) =
          (fun (_ y _ : VecFp p (n * dimU 4)) => y (flatIdx 4 l (pairIdx 4 i j hij hjd))) := by
        funext x y z; rw [utEntry_of_lt hp0 _ hij hjd]; rfl
      have hwa : liftedWt 4 n (palWt a b) (flatIdx 4 l (pairIdx 4 i j hij hjd)) = a := by
        rw [liftedWt_flatIdx]; unfold palWt; simp [h1]
      rw [hcoord]
      exact wtdPoly_mono (wtdPoly_coordY hp1 (liftedWt 4 n (palWt a b)) (flatIdx 4 l (pairIdx 4 i j hij hjd))) (Nat.le_of_eq hwa)
    have hX01 := hX_h1 0 1 (by decide) (by decide) (by decide)
    have hX12 := hX_h1 1 2 (by decide) (by decide) (by decide)
    have hX23 := hX_h1 2 3 (by decide) (by decide) (by decide)
    have hY01 := hY_h1 0 1 (by decide) (by decide) (by decide)
    have hY12 := hY_h1 1 2 (by decide) (by decide) (by decide)
    have hY23 := hY_h1 2 3 (by decide) (by decide) (by decide)
    -- Assemble `ut4PalindromicComm` from the 6 triple products
    unfold ut4PalindromicComm
    dsimp only [nilSmul, nilAdd]
    apply wtdPoly_smul
    apply wtdPoly_add
    · apply wtdPoly_add
      · apply wtdPoly_add
        · exact htriple_wt (fun _ y _ => unflattenUT y l) (fun _ y _ => unflattenUT y l) (fun x _ _ => unflattenUT x l) hY01 hY12 hX23
        · exact wtdPoly_smul _ (htriple_wt (fun _ y _ => unflattenUT y l) (fun x _ _ => unflattenUT x l) (fun _ y _ => unflattenUT y l) hY01 hX12 hY23)
      · exact htriple_wt (fun x _ _ => unflattenUT x l) (fun _ y _ => unflattenUT y l) (fun _ y _ => unflattenUT y l) hX01 hY12 hY23
    · apply wtdPoly_add
      · apply wtdPoly_add
        · exact htriple_wt (fun x _ _ => unflattenUT x l) (fun x _ _ => unflattenUT x l) (fun _ y _ => unflattenUT y l) hX01 hX12 hY23
        · exact wtdPoly_smul _ (htriple_wt (fun x _ _ => unflattenUT x l) (fun _ y _ => unflattenUT y l) (fun x _ _ => unflattenUT x l) hX01 hY12 hX23)
      · exact htriple_wt (fun _ y _ => unflattenUT y l) (fun x _ _ => unflattenUT x l) (fun x _ _ => unflattenUT x l) hY01 hX12 hX23
  have htarget : WtdPoly p hp1 (n * dimU 4) (liftedWt 4 n (palWt a b)) (liftedWt 4 n (palWt a b) idx)
      (fun x y z => (nilAdd (nilSub (nilAdd (unflattenUT y l) (unflattenUT y l)) (unflattenUT x l))
                            (ut4PalindromicComm hp (unflattenUT x l) (unflattenUT y l))) t) := by
    dsimp only [nilAdd, nilSub]
    exact wtdPoly_add (wtdPoly_sub (wtdPoly_add hYt hYt) hXt) hcomm_wt
  have hres : WtdPoly p hp1 (n * dimU 4) (liftedWt 4 n (palWt a b)) (liftedWt 4 n (palWt a b) idx)
      (fun x y z => fpSub ((unflattenUT z l) t)
        ((nilAdd (nilSub (nilAdd (unflattenUT y l) (unflattenUT y l)) (unflattenUT x l))
                 (ut4PalindromicComm hp (unflattenUT x l) (unflattenUT y l))) t)) :=
    wtdPoly_sub hZt htarget
  unfold fpIndZero
  apply wtdPoly_sub
  · exact wtdPoly_mono (wtdPoly_const hp1 _ (fpOne p hp1)) (Nat.zero_le _)
  · exact wtdPoly_pow hp hres (p - 1)

/-- Single-copy generating product and weight sum for `palWt a b` on `U_4`. -/
theorem utWtSum_palWt (a b : Nat) : utWtSum 4 (palWt a b) = 6 * a + 2 * b := by
  have hup : upperPairs 4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] := by decide
  unfold utWtSum; rw [hup]; simp [natSum, palWt]; omega

theorem utGenProd_palWt (p a b u v : Nat) :
    utGenProd p 4 (palWt a b) u v =
      genFactor p u v a ^ 3 * genFactor p u v b ^ 2 * genFactor p u v (3 * a) := by
  have hup : upperPairs 4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] := by decide
  unfold utGenProd; rw [hup]; simp only [natProd, palWt]
  simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, Nat.mul_one]
  generalize genFactor p u v a = ga
  generalize genFactor p u v b = gb
  generalize genFactor p u v (3 * a) = g3
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one, Nat.pow_succ, Nat.pow_one]
  -- `ga * (gb * (g3 * (ga * (gb * ga)))) = ga * ga * ga * (gb * gb) * g3`
  calc
    ga * (gb * (g3 * (ga * (gb * ga))))
      = ga * (gb * (ga * (g3 * (gb * ga)))) := by rw [Nat.mul_left_comm g3 ga]
    _ = ga * (ga * (gb * (g3 * (gb * ga)))) := by rw [Nat.mul_left_comm gb ga]
    _ = ga * (ga * (gb * (g3 * (ga * gb)))) := by rw [Nat.mul_comm gb ga]
    _ = ga * (ga * (gb * (ga * (g3 * gb)))) := by rw [Nat.mul_left_comm g3 ga]
    _ = ga * (ga * (ga * (gb * (g3 * gb)))) := by rw [Nat.mul_left_comm gb ga]
    _ = ga * (ga * (ga * (gb * (gb * g3)))) := by rw [Nat.mul_comm g3 gb]
    _ = ga * ga * ga * (gb * gb) * g3 := by simp [Nat.mul_assoc]

/-- **MAIN PALINDROMIC BCH SUBADDITIVE SLICE-RANK THEOREM FOR `U_4(𝔽_p)^n` (`p ≥ 5`):**
    For EVERY prime `p ≥ 5`, EVERY `n : Nat`, EVERY pair of weights `a, b : Nat` (NO superadditivity
    constraint — `b < 2*a` is allowed!), EVERY `u ≤ v`, and EVERY duplicate-free right 3-AP-free
    subset `S ⊆ U_4(𝔽_p)^n`:
      `|S|^3 * (u^((p-1)*(6a+2b)) * v^(2*(p-1)*(6a+2b)))^n
        ≤ 27 * (genFactor p u v a ^ 3 * genFactor p u v b ^ 2 * genFactor p u v (3*a))^(3*n)`. -/
theorem unitriangular_U4_palindromic_chernoff {p n : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p)
    (a b : Nat) (S : List (Fin n → UTMat p 4)) (hnd : S.Nodup)
    (hfree : IsRight3APFreeUT p 4 n (isPrimeNat_pos hp) S)
    (u v : Nat) (huv : u ≤ v) :
    S.length ^ 3 * (u ^ ((p - 1) * (6 * a + 2 * b)) * v ^ (2 * ((p - 1) * (6 * a + 2 * b)))) ^ n ≤
      27 * (genFactor p u v a ^ 3 * genFactor p u v b ^ 2 * genFactor p u v (3 * a)) ^ (3 * n) := by
  have hp0 := isPrimeNat_pos hp
  have hp1 := isPrimeNat_gt_one hp
  have hd : 0 < dimU 4 := by decide
  have hdiag_iff := ut_3ap_eq_iff_diag hp S hfree
  -- Map each group element `A : Fin n → UTMat p 4` to its flattened Lie-algebra logarithm `logMap A`
  let logMap : (Fin n → UTMat p 4) → VecFp p (n * dimU 4) :=
    fun A => flattenUT (fun l => ut4Log hp (A l))
  -- Exact equivalence in Lie-algebra coordinates via `ut4_palindromic_bch` + `ut4Exp_ut4Log`!
  have hlog_iff : ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S,
      (∀ l : Fin n,
        nilAdd (nilSub (nilAdd (ut4Log hp (B l)) (ut4Log hp (B l))) (ut4Log hp (A l)))
               (ut4PalindromicComm hp (ut4Log hp (A l)) (ut4Log hp (B l))) =
        ut4Log hp (C l)) ↔ (A = B ∧ B = C) := by
    intro A hA B hB C hC
    rw [← hdiag_iff A hA B hB C hC]
    constructor
    · intro h l
      have hbch := ut4_palindromic_bch hp hp5 (ut4Log hp (A l)) (ut4Log hp (B l))
      rw [ut4Exp_ut4Log hp hp5 (A l), ut4Exp_ut4Log hp hp5 (B l)] at hbch
      have heq_log : ut4Log hp (utMul hp0 (utMul hp0 (B l) (utInv hp0 (A l))) (B l)) = ut4Log hp (C l) :=
        hbch.trans (h l)
      have heq_exp := congrArg (ut4Exp hp) heq_log
      rw [ut4Exp_ut4Log hp hp5, ut4Exp_ut4Log hp hp5] at heq_exp
      exact heq_exp
    · intro h l
      have hbch := ut4_palindromic_bch hp hp5 (ut4Log hp (A l)) (ut4Log hp (B l))
      rw [ut4Exp_ut4Log hp hp5 (A l), ut4Exp_ut4Log hp hp5 (B l), h l] at hbch
      exact hbch.symm
  have hdiag_nz : ∀ A ∈ S, ut4PalInd p n hp (logMap A) (logMap A) (logMap A) ≠ fpZero p hp0 := by
    intro A hA
    have heq_A := (hlog_iff A hA A hA A hA).mpr ⟨rfl, rfl⟩
    have hone : ut4PalInd p n hp (logMap A) (logMap A) (logMap A) = fpOne p hp1 := by
      unfold ut4PalInd
      apply fprod_eq_one_of_all hp1
      intro idx _
      dsimp only [logMap]
      rw [unflatten_flattenUT, heq_A, fpSub_self hp0]
      exact fpIndZero_zero hp
    rw [hone]; exact fpOne_ne_zero hp1
  have hdiag_z : ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S, ¬(A = B ∧ B = C) →
      ut4PalInd p n hp (logMap A) (logMap B) (logMap C) = fpZero p hp0 := by
    intro A hA B hB C hC hne
    have hnot : ¬ ∀ l : Fin n,
        nilAdd (nilSub (nilAdd (ut4Log hp (B l)) (ut4Log hp (B l))) (ut4Log hp (A l)))
               (ut4PalindromicComm hp (ut4Log hp (A l)) (ut4Log hp (B l))) =
        ut4Log hp (C l) := fun heq => hne ((hlog_iff A hA B hB C hC).mp heq)
    let badPred (idx : Fin (n * dimU 4)) : Bool :=
      let l : Fin n := ⟨idx.val / dimU 4, div_lt_of_lt_mul_right idx.isLt⟩
      let t : Fin (dimU 4) := ⟨idx.val % dimU 4, Nat.mod_lt _ hd⟩
      let X := ut4Log hp (A l); let Y := ut4Log hp (B l); let Z := ut4Log hp (C l)
      let target := nilAdd (nilSub (nilAdd Y Y) X) (ut4PalindromicComm hp X Y)
      (fpSub (Z t) (target t)).val != 0
    cases hf : findFirst (List.finRange (n * dimU 4)) badPred with
    | none =>
      exfalso; apply hnot; intro l; funext t
      have hfl := findFirst_none hf (flatIdx 4 l t) (List.mem_finRange _)
      dsimp [badPred, flatIdx] at hfl
      have hdiv : (l.val * dimU 4 + t.val) / dimU 4 = l.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
      have hmod : (l.val * dimU 4 + t.val) % dimU 4 = t.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
      have hl_eq : (⟨(l.val * dimU 4 + t.val) / dimU 4, div_lt_of_lt_mul_right (flatIdx 4 l t).isLt⟩ : Fin n) = l :=
        Fin.ext hdiv
      have ht_eq : (⟨(l.val * dimU 4 + t.val) % dimU 4, Nat.mod_lt _ hd⟩ : Fin (dimU 4)) = t :=
        Fin.ext hmod
      rw [hl_eq, ht_eq] at hfl
      have hval0 := bne_eq_false_iff_eq.mp hfl
      have hsub0 : fpSub (ut4Log hp (C l) t)
          ((nilAdd (nilSub (nilAdd (ut4Log hp (B l)) (ut4Log hp (B l))) (ut4Log hp (A l)))
                   (ut4PalindromicComm hp (ut4Log hp (A l)) (ut4Log hp (B l)))) t) = fpZero p hp0 :=
        Fin.ext hval0
      exact ((fpSub_eq_zero_iff hp0 _ _).mp hsub0).symm
    | some idx₀ =>
      obtain ⟨hidx₀_mem, hidx₀_b⟩ := findFirst_some hf
      unfold ut4PalInd
      apply fprod_eq_zero_of_mem hp1 hidx₀_mem
      dsimp only [logMap]
      rw [unflatten_flattenUT, unflatten_flattenUT, unflatten_flattenUT]
      apply fpIndZero_ne_zero hp
      intro h0
      have hv0 := congrArg Fin.val h0
      dsimp [badPred] at hidx₀_b
      simp [hv0, fpZero] at hidx₀_b
  have hmain := wtdPoly_diag_chernoff_cube hp (liftedWt 4 n (palWt a b)) (ut4PalInd p n hp)
    (ut4PalInd_wtdPoly hp a b) S hnd logMap logMap logMap hdiag_nz hdiag_z u v huv
  have hmax_eq : maxWt p (n * dimU 4) (liftedWt 4 n (palWt a b)) = ((p - 1) * (6 * a + 2 * b)) * n := by
    unfold maxWt
    rw [liftedWt_sum_eq 4 n (palWt a b), utWtSum_palWt a b, Nat.mul_comm n (6 * a + 2 * b), ← Nat.mul_assoc]
  rw [hmax_eq, liftedWt_genProd_eq p 4 n (palWt a b) u v, utGenProd_palWt p a b u v,
      ← Nat.pow_mul, Nat.mul_comm n 3] at hmain
  have hexp : (u ^ ((p - 1) * (6 * a + 2 * b)) * v ^ (2 * ((p - 1) * (6 * a + 2 * b)))) ^ n =
      u ^ (((p - 1) * (6 * a + 2 * b)) * n) * v ^ (2 * (((p - 1) * (6 * a + 2 * b)) * n)) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc 2 ((p - 1) * (6 * a + 2 * b)) n]
  rw [hexp]
  exact hmain

/-! ### 6. World-First Subadditive Bounds Beating BOTH Sabatini AND All Superadditive Gradings -/

/-- **Breakthrough Theorem 3A (`U_4(𝔽_5)^n`, Strictly Subadditive Weights `a = 10, b = 19 < 20`):**
    For EVERY `n : Nat` and EVERY right 3-AP-free subset `S ⊆ U_4(𝔽_5)^n`:
      `|S|^3 * 100^(3*n) ≤ 27 * 878066^(3*n)`   (`8780.66^n < 8782.185^n < 8839.187^n`)! -/
theorem unitriangular_U4_F5_palindromic_878066 (n : Nat) (S : List (Fin n → UTMat 5 4))
    (hnd : S.Nodup) (hfree : IsRight3APFreeUT 5 4 n (by decide) S) :
    S.length ^ 3 * 100 ^ (3 * n) ≤ 27 * 878066 ^ (3 * n) := by
  have hch := unitriangular_U4_palindromic_chernoff prime_5 (by decide) 10 19 S hnd hfree 54 55 (by decide)
  have hstep : (genFactor 5 54 55 10 ^ 3 * genFactor 5 54 55 19 ^ 2 * genFactor 5 54 55 (3 * 10)) ^ 3 * 100 ^ 3 ≤
      878066 ^ 3 * (54 ^ ((5 - 1) * (6 * 10 + 2 * 19)) * 55 ^ (2 * ((5 - 1) * (6 * 10 + 2 * 19)))) := by
    decide
  exact cube_base_lift hch hstep (by decide)

/-- **Breakthrough Theorem 3B (`U_4(𝔽_7)^n`, Strictly Subadditive Weights `a = 8, b = 15 < 16`):**
    For EVERY `n : Nat` and EVERY right 3-AP-free subset `S ⊆ U_4(𝔽_7)^n`:
      `|S|^3 ≤ 27 * 61399^(3*n)`   (`61399^n < 61409.57^n < 61896.11^n`)! -/
theorem unitriangular_U4_F7_palindromic_61399 (n : Nat) (S : List (Fin n → UTMat 7 4))
    (hnd : S.Nodup) (hfree : IsRight3APFreeUT 7 4 n (by decide) S) :
    S.length ^ 3 ≤ 27 * 61399 ^ (3 * n) := by
  have hch := unitriangular_U4_palindromic_chernoff prime_7 (by decide) 8 15 S hnd hfree 57 58 (by decide)
  have hstep : (genFactor 7 57 58 8 ^ 3 * genFactor 7 57 58 15 ^ 2 * genFactor 7 57 58 (3 * 8)) ^ 3 * 1 ^ 3 ≤
      61399 ^ 3 * (57 ^ ((7 - 1) * (6 * 8 + 2 * 15)) * 58 ^ (2 * ((7 - 1) * (6 * 8 + 2 * 15)))) := by
    decide
  have h := cube_base_lift hch hstep (by decide)
  simpa using h

end GradedSliceRank
