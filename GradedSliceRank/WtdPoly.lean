module

public import GradedSliceRank.SliceRank

@[expose] public section

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

# Weighted Reduced Polynomials, Master Slice-Rank Extraction, and Exact Generating-Function Chernoff Bounds

Zero-Mathlib, zero-`Classical.choice` engine connecting:
  1. Reduced monomials `e : Fin K → Fp p` with coordinate weights `w : Fin K → Nat`.
  2. Automatic Fermat exponent reduction (`fpExpAdd`) preserving weighted degree bounds.
  3. `WtdPoly p hp K w D F`: weighted-degree-≤-D polynomial representation of 3-tensors
     on `(Fin K → Fp p)³`, closed under constants, coordinates, `+`, `-`, `*`, powers,
     and finite products.
  4. `wtdPoly_diag_card_le`: Master slice-rank extraction via Tao's Slice-Rank Lemma,
     proving `|TList| ≤ 3 * lowWtCount p K w (D / 3)`.
  5. `lowWtCount_chernoff` & `wtdPoly_diag_chernoff_cube`: Exact homogeneous `Nat`
     generating-function bound eliminating floor losses completely:
       `M^3 * u^maxWt * v^(2 * maxWt) ≤ 27 * (∏_j ∑_{r=0}^{p-1} u^(r*w_j) * v^((p-1-r)*w_j))^3`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GradedSliceRank

/-! ### Elementary `Nat` List Sums and Products -/

def natSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x + natSum xs f

def natProd {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 1
  | x :: xs => f x * natProd xs f

theorem natSum_append {α : Type} (l₁ l₂ : List α) (f : α → Nat) :
    natSum (l₁ ++ l₂) f = natSum l₁ f + natSum l₂ f := by
  induction l₁ with
  | nil => simp [natSum]
  | cons x xs ih => simp [natSum, ih, Nat.add_assoc]

theorem natSum_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    natSum (l.map g) f = natSum l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [natSum, ih]

theorem natSum_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Nat) :
    natSum (l.flatMap g) f = natSum l (fun x => natSum (g x) f) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, natSum_append, natSum, ih]

theorem natSum_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : natSum l f = natSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [natSum]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem natSum_le_natSum {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x ≤ g x) : natSum l f ≤ natSum l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [natSum]
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem natSum_add {α : Type} (l : List α) (f g : α → Nat) :
    natSum l (fun x => f x + g x) = natSum l f + natSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [natSum, ih]; omega

theorem natSum_mul_left {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    c * natSum l f = natSum l (fun x => c * f x) := by
  induction l with
  | nil => simp [natSum]
  | cons x xs ih => simp [natSum, Nat.mul_add, ih]

theorem natSum_mul_right {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    natSum l f * c = natSum l (fun x => f x * c) := by
  induction l with
  | nil => simp [natSum]
  | cons x xs ih => simp [natSum, Nat.add_mul, ih]

theorem natSum_const {α : Type} (l : List α) (c : Nat) :
    natSum l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [natSum]
  | cons _ xs ih => simp [natSum, ih, Nat.succ_mul, Nat.add_comm]

theorem natSum_filter_le {α : Type} (l : List α) (P : α → Bool) (f : α → Nat) :
    natSum (l.filter P) f ≤ natSum l f := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    cases h : P x
    · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, natSum]; omega
    · simp only [List.filter_cons, h, ↓reduceIte, natSum]; omega

theorem natSum_finRange_succ {n : Nat} (f : Fin (n + 1) → Nat) :
    natSum (List.finRange (n + 1)) f =
      f ⟨0, Nat.zero_lt_succ n⟩ + natSum (List.finRange n) (fun j => f j.succ) := by
  rw [List.finRange_succ, natSum, natSum_map]
  rfl

theorem natProd_finRange_succ {n : Nat} (f : Fin (n + 1) → Nat) :
    natProd (List.finRange (n + 1)) f =
      f ⟨0, Nat.zero_lt_succ n⟩ * natProd (List.finRange n) (fun j => f j.succ) := by
  rw [List.finRange_succ, natProd]
  congr 1
  have hmap : ∀ {α β : Type} (l : List α) (g : α → β) (h : β → Nat),
      natProd (l.map g) h = natProd l (fun x => h (g x)) := by
    intro α β l g h
    induction l with
    | nil => rfl
    | cons x xs ih => simp [natProd, ih]
  exact hmap _ _ _

theorem natProd_const {α : Type} (l : List α) (c : Nat) :
    natProd l (fun _ => c) = c ^ l.length := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [natProd, ih, Nat.pow_succ, Nat.mul_comm]

theorem natProd_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : natProd l f = natProd l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [natProd]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem natProd_le_natProd {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x ≤ g x) : natProd l f ≤ natProd l g := by
  induction l with
  | nil => exact Nat.le_refl 1
  | cons x xs ih =>
    simp only [natProd]
    exact Nat.mul_le_mul (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-! ### 1. Vectors in `𝔽_p^K`, Reduced Monomials, and Weighted Degree -/

abbrev VecFp (p K : Nat) := Fin K → Fp p

/-- Decidable equality on `VecFp p K` via scan over `List.finRange K`. -/
def vecEqBool {p K : Nat} (e₁ e₂ : VecFp p K) : Bool :=
  (List.finRange K).all (fun j => e₁ j == e₂ j)

theorem vecEqBool_iff {p K : Nat} (e₁ e₂ : VecFp p K) :
    vecEqBool e₁ e₂ = true ↔ e₁ = e₂ := by
  unfold vecEqBool
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
  constructor
  · intro h; funext j; exact h j
  · intro h j; subst h; rfl

/-- Zero exponent vector `0 : Fin K → Fp p`. -/
def zeroVec (p : Nat) (hp : 0 < p) (K : Nat) : VecFp p K :=
  fun _ => fpZero p hp

/-- Unit basis exponent vector `e_j : Fin K → Fp p` (1 at `j`, 0 elsewhere). -/
def basisVec (p : Nat) (hp : 1 < p) {K : Nat} (j : Fin K) : VecFp p K :=
  fun i => if i = j then fpOne p hp else fpZero p (by omega)

/-- Evaluation of monomial `x^e = ∏_j (x j)^(e j).val` in `𝔽_p`. -/
def evalMon {p K : Nat} (hp : 1 < p) (e x : VecFp p K) : Fp p :=
  fprod p hp (List.finRange K) (fun j => fpPow p hp (x j) (e j).val)

/-- Weighted degree `∑_j w(j) * e(j)` of an exponent vector `e`. -/
def monWt {p K : Nat} (w : Fin K → Nat) (e : VecFp p K) : Nat :=
  natSum (List.finRange K) (fun j => w j * (e j).val)

theorem evalMon_zeroVec {p K : Nat} (hp : 1 < p) (x : VecFp p K) :
    evalMon hp (zeroVec p (by omega) K) x = fpOne p hp := by
  unfold evalMon zeroVec
  exact fprod_eq_one_of_all hp (fun j _ => rfl)

theorem monWt_zeroVec {p K : Nat} (hp : 0 < p) (w : Fin K → Nat) :
    monWt w (zeroVec p hp K) = 0 := by
  unfold monWt zeroVec
  have h : natSum (List.finRange K) (fun j => w j * (fpZero p hp).val) =
      natSum (List.finRange K) (fun _ => 0) :=
    natSum_congr (fun j _ => by simp [fpZero])
  rw [h, natSum_const, Nat.mul_zero]

theorem evalMon_basisVec {p K : Nat} (hp : 1 < p) (j : Fin K) (x : VecFp p K) :
    evalMon hp (basisVec p hp j) x = x j := by
  unfold evalMon basisVec
  have hmem : j ∈ List.finRange K := List.mem_finRange j
  rw [fprod_erase p hp (List.finRange K) j hmem]
  have hj : fpPow p hp (x j) (if j = j then fpOne p hp else fpZero p (by omega)).val = x j := by
    simp only [↓reduceIte, fpOne, fpPow]
    exact fpMul_one hp (x j)
  rw [hj]
  have hrest : fprod p hp ((List.finRange K).erase j)
      (fun i => fpPow p hp (x i) (if i = j then fpOne p hp else fpZero p (by omega)).val) =
      fpOne p hp := by
    apply fprod_eq_one_of_all hp
    intro i hi
    have hne : i ≠ j := fun heq => by
      subst heq
      exact List.Nodup.not_mem_erase (List.nodup_finRange K) hi
    simp [hne, fpZero, fpPow]
  rw [hrest, fpMul_one hp]

theorem monWt_basisVec {p K : Nat} (hp : 1 < p) (w : Fin K → Nat) (j : Fin K) :
    monWt w (basisVec p hp j) = w j := by
  unfold monWt basisVec
  have haux : ∀ (l : List (Fin K)), l.Nodup → j ∈ l →
      natSum l (fun i => w i * (if i = j then fpOne p hp else fpZero p (by omega)).val) = w j := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      simp only [natSum]
      by_cases haj : a = j
      · subst haj
        have h0 : natSum as (fun i => w i * (if i = a then fpOne p hp else fpZero p (by omega)).val) = 0 := by
          have hc : natSum as (fun i => w i * (if i = a then fpOne p hp else fpZero p (by omega)).val) =
              natSum as (fun _ => 0) :=
            natSum_congr (fun i hi => by
              have hne : i ≠ a := fun h => hnd.1 (h ▸ hi)
              simp [hne, fpZero])
          rw [hc, natSum_const, Nat.mul_zero]
        rw [h0]
        simp [fpOne]
      · have hmem' : j ∈ as := by
          rcases List.mem_cons.mp hmem with rfl | h'
          · exact absurd rfl haj
          · exact h'
        rw [ih hnd.2 hmem']
        simp [haj, fpZero]
  exact haux (List.finRange K) (List.nodup_finRange K) (List.mem_finRange j)

/-! ### 2. Fermat-Reduced Exponent Addition -/

def fpExpAdd {p : Nat} (hp : 1 < p) (a b : Fp p) : Fp p :=
  if h : a.val + b.val < p then ⟨a.val + b.val, h⟩
  else ⟨a.val + b.val - (p - 1), by have := a.isLt; have := b.isLt; omega⟩

theorem val_fpExpAdd_le {p : Nat} (hp : 1 < p) (a b : Fp p) :
    (fpExpAdd hp a b).val ≤ a.val + b.val := by
  unfold fpExpAdd
  split <;> simp <;> omega

theorem fpPow_fpExpAdd {p : Nat} (hp : IsPrimeNat p) (u a b : Fp p) :
    fpPow p (isPrimeNat_gt_one hp) u (fpExpAdd (isPrimeNat_gt_one hp) a b).val =
    fpMul (fpPow p (isPrimeNat_gt_one hp) u a.val) (fpPow p (isPrimeNat_gt_one hp) u b.val) := by
  have hp1 := isPrimeNat_gt_one hp
  unfold fpExpAdd
  by_cases h : a.val + b.val < p
  · simp only [h, ↓reduceDIte]
    exact fpPow_add hp1 u a.val b.val
  · simp only [h, ↓reduceDIte]
    have hge : p ≤ a.val + b.val := by omega
    rw [← fpPow_reduce hp u hge, fpPow_add hp1 u a.val b.val]

def expAdd {p K : Nat} (hp : 1 < p) (e₁ e₂ : VecFp p K) : VecFp p K :=
  fun j => fpExpAdd hp (e₁ j) (e₂ j)

theorem evalMon_expAdd {p K : Nat} (hp : IsPrimeNat p) (e₁ e₂ x : VecFp p K) :
    evalMon (isPrimeNat_gt_one hp) (expAdd (isPrimeNat_gt_one hp) e₁ e₂) x =
    fpMul (evalMon (isPrimeNat_gt_one hp) e₁ x) (evalMon (isPrimeNat_gt_one hp) e₂ x) := by
  have hp1 := isPrimeNat_gt_one hp
  unfold evalMon expAdd
  rw [← fprod_mul]
  exact fprod_congr (fun j _ => fpPow_fpExpAdd hp (x j) (e₁ j) (e₂ j))

theorem monWt_expAdd_le {p K : Nat} (hp : 1 < p) (w : Fin K → Nat) (e₁ e₂ : VecFp p K) :
    monWt w (expAdd hp e₁ e₂) ≤ monWt w e₁ + monWt w e₂ := by
  unfold monWt expAdd
  rw [← natSum_add]
  apply natSum_le_natSum
  intro j _
  have hle := val_fpExpAdd_le hp (e₁ j) (e₂ j)
  have hm := Nat.mul_le_mul_left (w j) hle
  rw [Nat.mul_add] at hm
  exact hm

/-! ### 3. Weighted-Degree 3-Tensor Polynomials `WtdPoly` -/

abbrev TriTerm (p K : Nat) := Fp p × VecFp p K × VecFp p K × VecFp p K

def evalTriTerm {p K : Nat} (hp : 1 < p) (t : TriTerm p K) (x y z : VecFp p K) : Fp p :=
  fpMul t.1 (fpMul (evalMon hp t.2.1 x) (fpMul (evalMon hp t.2.2.1 y) (evalMon hp t.2.2.2 z)))

def triTermWt {p K : Nat} (w : Fin K → Nat) (t : TriTerm p K) : Nat :=
  monWt w t.2.1 + monWt w t.2.2.1 + monWt w t.2.2.2

/-- `WtdPoly p hp K w D F` holds iff the 3-tensor `F : (𝔽_p^K)³ → 𝔽_p` is represented
    by a finite sum of reduced monomials of total weighted degree at most `D`. -/
def WtdPoly (p : Nat) (hp : 1 < p) (K : Nat) (w : Fin K → Nat) (D : Nat)
    (F : VecFp p K → VecFp p K → VecFp p K → Fp p) : Prop :=
  ∃ L : List (TriTerm p K),
    (∀ t ∈ L, triTermWt w t ≤ D) ∧
    (∀ x y z : VecFp p K, F x y z = fsum p (by omega) L (fun t => evalTriTerm hp t x y z))

theorem wtdPoly_mono {p K D₁ D₂ : Nat} {hp : 1 < p} {w : Fin K → Nat}
    {F : VecFp p K → VecFp p K → VecFp p K → Fp p}
    (hF : WtdPoly p hp K w D₁ F) (hle : D₁ ≤ D₂) : WtdPoly p hp K w D₂ F := by
  obtain ⟨L, hwt, hev⟩ := hF
  exact ⟨L, fun t ht => Nat.le_trans (hwt t ht) hle, hev⟩

theorem wtdPoly_const {p K : Nat} (hp : 1 < p) (w : Fin K → Nat) (c : Fp p) :
    WtdPoly p hp K w 0 (fun _ _ _ => c) := by
  have hp0 : 0 < p := by omega
  let z0 := zeroVec p hp0 K
  refine ⟨[(c, z0, z0, z0)], ?_, ?_⟩
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    simp [triTermWt, z0, monWt_zeroVec]
  · intro x y z
    simp [fsum, evalTriTerm, z0, evalMon_zeroVec, fpOne_mul hp, fpMul_one hp, fpAdd_zero hp0]

theorem wtdPoly_coordX {p K : Nat} (hp : 1 < p) (w : Fin K → Nat) (j : Fin K) :
    WtdPoly p hp K w (w j) (fun x _ _ => x j) := by
  have hp0 : 0 < p := by omega
  let z0 := zeroVec p hp0 K
  let bj := basisVec p hp j
  refine ⟨[(fpOne p hp, bj, z0, z0)], ?_, ?_⟩
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    simp [triTermWt, z0, bj, monWt_zeroVec, monWt_basisVec]
  · intro x y z
    simp [fsum, evalTriTerm, z0, bj, evalMon_zeroVec, evalMon_basisVec,
      fpOne_mul hp, fpMul_one hp, fpAdd_zero hp0]

theorem wtdPoly_coordY {p K : Nat} (hp : 1 < p) (w : Fin K → Nat) (j : Fin K) :
    WtdPoly p hp K w (w j) (fun _ y _ => y j) := by
  have hp0 : 0 < p := by omega
  let z0 := zeroVec p hp0 K
  let bj := basisVec p hp j
  refine ⟨[(fpOne p hp, z0, bj, z0)], ?_, ?_⟩
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    simp [triTermWt, z0, bj, monWt_zeroVec, monWt_basisVec]
  · intro x y z
    simp [fsum, evalTriTerm, z0, bj, evalMon_zeroVec, evalMon_basisVec,
      fpOne_mul hp, fpMul_one hp, fpAdd_zero hp0]

theorem wtdPoly_coordZ {p K : Nat} (hp : 1 < p) (w : Fin K → Nat) (j : Fin K) :
    WtdPoly p hp K w (w j) (fun _ _ z => z j) := by
  have hp0 : 0 < p := by omega
  let z0 := zeroVec p hp0 K
  let bj := basisVec p hp j
  refine ⟨[(fpOne p hp, z0, z0, bj)], ?_, ?_⟩
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    simp [triTermWt, z0, bj, monWt_zeroVec, monWt_basisVec]
  · intro x y z
    simp [fsum, evalTriTerm, z0, bj, evalMon_zeroVec, evalMon_basisVec,
      fpOne_mul hp, fpAdd_zero hp0]

theorem wtdPoly_add {p K D : Nat} {hp : 1 < p} {w : Fin K → Nat}
    {F G : VecFp p K → VecFp p K → VecFp p K → Fp p}
    (hF : WtdPoly p hp K w D F) (hG : WtdPoly p hp K w D G) :
    WtdPoly p hp K w D (fun x y z => fpAdd (F x y z) (G x y z)) := by
  obtain ⟨L₁, hwt₁, hev₁⟩ := hF
  obtain ⟨L₂, hwt₂, hev₂⟩ := hG
  refine ⟨L₁ ++ L₂, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with h₁ | h₂
    · exact hwt₁ t h₁
    · exact hwt₂ t h₂
  · intro x y z
    dsimp only
    rw [hev₁ x y z, hev₂ x y z, fsum_append]

theorem wtdPoly_smul {p K D : Nat} {hp : 1 < p} {w : Fin K → Nat} (c : Fp p)
    {F : VecFp p K → VecFp p K → VecFp p K → Fp p}
    (hF : WtdPoly p hp K w D F) :
    WtdPoly p hp K w D (fun x y z => fpMul c (F x y z)) := by
  obtain ⟨L, hwt, hev⟩ := hF
  refine ⟨L.map (fun t => (fpMul c t.1, t.2)), ?_, ?_⟩
  · intro t ht
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    exact hwt t₀ ht₀
  · intro x y z
    dsimp only
    rw [hev x y z, fsum_mul_left, fsum_map]
    exact fsum_congr (fun t _ => by simp [evalTriTerm, fpMul_assoc])

theorem wtdPoly_neg {p K D : Nat} {hp : 1 < p} {w : Fin K → Nat}
    {F : VecFp p K → VecFp p K → VecFp p K → Fp p}
    (hF : WtdPoly p hp K w D F) :
    WtdPoly p hp K w D (fun x y z => fpNeg (F x y z)) := by
  have hp0 : 0 < p := by omega
  have heq : (fun x y z => fpNeg (F x y z)) =
      (fun x y z => fpMul (fpNeg (fpOne p hp)) (F x y z)) := by
    funext x y z
    rw [fpNeg_mul hp0, fpOne_mul hp]
  rw [heq]
  exact wtdPoly_smul (fpNeg (fpOne p hp)) hF

theorem wtdPoly_sub {p K D : Nat} {hp : 1 < p} {w : Fin K → Nat}
    {F G : VecFp p K → VecFp p K → VecFp p K → Fp p}
    (hF : WtdPoly p hp K w D F) (hG : WtdPoly p hp K w D G) :
    WtdPoly p hp K w D (fun x y z => fpSub (F x y z) (G x y z)) :=
  wtdPoly_add hF (wtdPoly_neg hG)

/-- Multiplication of weighted polynomials with automatic Fermat exponent reduction (`x^p = x`). -/
theorem wtdPoly_mul {p K D₁ D₂ : Nat} (hp : IsPrimeNat p) {w : Fin K → Nat}
    {F G : VecFp p K → VecFp p K → VecFp p K → Fp p}
    (hF : WtdPoly p (isPrimeNat_gt_one hp) K w D₁ F)
    (hG : WtdPoly p (isPrimeNat_gt_one hp) K w D₂ G) :
    WtdPoly p (isPrimeNat_gt_one hp) K w (D₁ + D₂) (fun x y z => fpMul (F x y z) (G x y z)) := by
  have hp1 := isPrimeNat_gt_one hp
  obtain ⟨L₁, hwt₁, hev₁⟩ := hF
  obtain ⟨L₂, hwt₂, hev₂⟩ := hG
  let mulTerm (t₁ t₂ : TriTerm p K) : TriTerm p K :=
    (fpMul t₁.1 t₂.1, expAdd hp1 t₁.2.1 t₂.2.1, expAdd hp1 t₁.2.2.1 t₂.2.2.1, expAdd hp1 t₁.2.2.2 t₂.2.2.2)
  refine ⟨L₁.flatMap (fun t₁ => L₂.map (fun t₂ => mulTerm t₁ t₂)), ?_, ?_⟩
  · intro t ht
    obtain ⟨t₁, ht₁, ht'⟩ := List.mem_flatMap.mp ht
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp ht'
    dsimp [triTermWt, mulTerm]
    have h1 := monWt_expAdd_le hp1 w t₁.2.1 t₂.2.1
    have h2 := monWt_expAdd_le hp1 w t₁.2.2.1 t₂.2.2.1
    have h3 := monWt_expAdd_le hp1 w t₁.2.2.2 t₂.2.2.2
    have hw1 := hwt₁ t₁ ht₁
    have hw2 := hwt₂ t₂ ht₂
    unfold triTermWt at hw1 hw2
    omega
  · intro x y z
    dsimp only
    rw [hev₁ x y z, hev₂ x y z, fsum_flatMap]
    rw [fsum_mul_right]
    apply fsum_congr
    intro t₁ _
    rw [fsum_mul_left, fsum_map]
    apply fsum_congr
    intro t₂ _
    dsimp [evalTriTerm, mulTerm]
    rw [evalMon_expAdd hp, evalMon_expAdd hp, evalMon_expAdd hp]
    -- Rearrange 8-factor commutative/associative product in 𝔽_p
    generalize t₁.1 = c₁; generalize t₂.1 = c₂
    generalize evalMon hp1 t₁.2.1 x = x₁; generalize evalMon hp1 t₂.2.1 x = x₂
    generalize evalMon hp1 t₁.2.2.1 y = y₁; generalize evalMon hp1 t₂.2.2.1 y = y₂
    generalize evalMon hp1 t₁.2.2.2 z = z₁; generalize evalMon hp1 t₂.2.2.2 z = z₂
    -- Both sides equal c₁ * c₂ * x₁ * x₂ * y₁ * y₂ * z₁ * z₂
    have swap4 (a b c d : Fp p) :
        fpMul (fpMul a b) (fpMul c d) = fpMul (fpMul a c) (fpMul b d) := by
      rw [fpMul_assoc, ← fpMul_assoc b c d, fpMul_comm b c, fpMul_assoc c b d, ← fpMul_assoc]
    rw [swap4 c₁ _ c₂ _, swap4 x₁ _ x₂ _, swap4 y₁ z₁ y₂ z₂]

theorem wtdPoly_pow {p K D : Nat} (hp : IsPrimeNat p) {w : Fin K → Nat}
    {F : VecFp p K → VecFp p K → VecFp p K → Fp p}
    (hF : WtdPoly p (isPrimeNat_gt_one hp) K w D F) (m : Nat) :
    WtdPoly p (isPrimeNat_gt_one hp) K w (m * D) (fun x y z => fpPow p (isPrimeNat_gt_one hp) (F x y z) m) := by
  induction m with
  | zero =>
    simpa [fpPow] using wtdPoly_const (isPrimeNat_gt_one hp) w (fpOne p (isPrimeNat_gt_one hp))
  | succ m ih =>
    have hmul := wtdPoly_mul hp hF ih
    have hdeg : D + m * D = (m + 1) * D := by rw [Nat.succ_mul, Nat.add_comm]
    rw [hdeg] at hmul
    exact hmul

theorem wtdPoly_fprod {α : Type} {p K : Nat} (hp : IsPrimeNat p) {w : Fin K → Nat}
    (l : List α) (deg : α → Nat)
    (F : α → VecFp p K → VecFp p K → VecFp p K → Fp p)
    (hF : ∀ a ∈ l, WtdPoly p (isPrimeNat_gt_one hp) K w (deg a) (F a)) :
    WtdPoly p (isPrimeNat_gt_one hp) K w (natSum l deg)
      (fun x y z => fprod p (isPrimeNat_gt_one hp) l (fun a => F a x y z)) := by
  induction l with
  | nil =>
    simpa [natSum, fprod] using wtdPoly_const (isPrimeNat_gt_one hp) w (fpOne p (isPrimeNat_gt_one hp))
  | cons a as ih =>
    simp only [natSum, fprod]
    exact wtdPoly_mul hp (hF a (List.mem_cons_self ..))
      (ih (fun b hb => hF b (List.mem_cons_of_mem a hb)))

theorem wtdPoly_fsum {α : Type} {p K D : Nat} {hp : 1 < p} {w : Fin K → Nat}
    (l : List α) (F : α → VecFp p K → VecFp p K → VecFp p K → Fp p)
    (hF : ∀ a ∈ l, WtdPoly p hp K w D (F a)) :
    WtdPoly p hp K w D (fun x y z => fsum p (by omega) l (fun a => F a x y z)) := by
  induction l with
  | nil =>
    exact wtdPoly_mono (wtdPoly_const hp w (fpZero p (by omega))) (Nat.zero_le D)
  | cons a as ih =>
    simp only [fsum]
    exact wtdPoly_add (hF a (List.mem_cons_self ..))
      (ih (fun b hb => hF b (List.mem_cons_of_mem a hb)))

/-! ### 4. Complete Enumeration of Exponent Vectors & Master Slice-Rank Extraction -/

def vecCons {p K : Nat} (a : Fp p) (e : VecFp p K) : VecFp p (K + 1) :=
  fun j => Fin.cases a e j

theorem vecCons_inj {p K : Nat} {a₁ a₂ : Fp p} {e₁ e₂ : VecFp p K}
    (h : vecCons a₁ e₁ = vecCons a₂ e₂) : a₁ = a₂ ∧ e₁ = e₂ := by
  constructor
  · have h0 := congrFun h ⟨0, Nat.zero_lt_succ K⟩
    simpa [vecCons] using h0
  · funext j
    have hj := congrFun h j.succ
    simpa [vecCons] using hj

/-- Complete duplicate-free enumeration of all exponent vectors `Fin K → Fp p`. -/
def allExps (p : Nat) : (K : Nat) → List (VecFp p K)
  | 0 => [fun j => Fin.elim0 j]
  | K + 1 => (List.finRange p).flatMap (fun a => (allExps p K).map (fun e => vecCons a e))

theorem mem_allExps (p : Nat) : ∀ (K : Nat) (e : VecFp p K), e ∈ allExps p K
  | 0, e => by
    simp only [allExps, List.mem_singleton]
    funext j; exact Fin.elim0 j
  | K + 1, e => by
    simp only [allExps, List.mem_flatMap, List.mem_map]
    refine ⟨e ⟨0, Nat.zero_lt_succ K⟩, List.mem_finRange _,
      fun j => e j.succ, mem_allExps p K _, ?_⟩
    funext j
    cases j using Fin.cases <;> rfl

theorem nodup_flatMap_disj {α β : Type} {l : List α} {f : α → List β}
    (hnd : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ y, y ∈ f a → y ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons]
    have hnd_a := hf a (List.mem_cons_self ..)
    have hnd_as := ih hnd.2 (fun b hb => hf b (List.mem_cons_of_mem a hb))
      (fun b hb c hc hbc => hdisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) hbc)
    rw [List.nodup_append]
    refine ⟨hnd_a, hnd_as, ?_⟩
    intro x hxa y hyas heq
    subst heq
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hyas
    have hne : a ≠ b := fun h => hnd.1 (h ▸ hb)
    exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hne x hxa hxb

theorem nodup_allExps (p : Nat) : ∀ K : Nat, (allExps p K).Nodup
  | 0 => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | K + 1 => by
    unfold allExps
    apply nodup_flatMap_disj (List.nodup_finRange p)
    · intro a _
      exact nodup_map_of_inj (fun e₁ e₂ h => (vecCons_inj h).2) (nodup_allExps p K)
    · intro a _ b _ hab y hya hyb
      obtain ⟨e₁, _, rfl⟩ := List.mem_map.mp hya
      obtain ⟨e₂, _, heq⟩ := List.mem_map.mp hyb
      exact hab (vecCons_inj heq).1.symm

/-- Duplicate-free list of exponent vectors of weighted degree at most `D`. -/
def lowWtExps (p K : Nat) (w : Fin K → Nat) (D : Nat) : List (VecFp p K) :=
  (allExps p K).filter (fun e => decide (monWt w e ≤ D))

/-- Exact count `m_{w, p}(D)` of reduced monomials of weighted degree at most `D`. -/
def lowWtCount (p K : Nat) (w : Fin K → Nat) (D : Nat) : Nat :=
  (lowWtExps p K w D).length

/-- Grouping a finite sum over a list `L` by a key falling inside a `Nodup` bucket list `B`. -/
theorem fsum_group_by {α β : Type} (p : Nat) (hp : 0 < p)
    (eqB : β → β → Bool) (heqB : ∀ u v, eqB u v = true ↔ u = v)
    (B : List β) (hBnd : B.Nodup) (L : List α) (key : α → β)
    (hcover : ∀ t ∈ L, key t ∈ B) (val : α → Fp p) :
    fsum p hp L val = fsum p hp B (fun b => fsum p hp (L.filter (fun t => eqB (key t) b)) val) := by
  induction L with
  | nil =>
    simp only [fsum, List.filter_nil]
    exact (fsum_zero p hp B).symm
  | cons t ts ih =>
    simp only [fsum]
    have hts := ih (fun u hu => hcover u (List.mem_cons_of_mem t hu))
    rw [hts]
    have htB : key t ∈ B := hcover t (List.mem_cons_self ..)
    -- Split each bucket `b ∈ B`: if `eqB (key t) b` it gets `val t + rest`, else `rest`
    have hsplit : ∀ b ∈ B,
        fsum p hp ((t :: ts).filter (fun u => eqB (key u) b)) val =
        fpAdd (if eqB (key t) b then val t else fpZero p hp)
              (fsum p hp (ts.filter (fun u => eqB (key u) b)) val) := by
      intro b _
      simp only [List.filter_cons]
      cases hb : eqB (key t) b
      · simp [fpZero_add hp]
      · simp [fsum]
    rw [fsum_congr hsplit, fsum_add]
    congr 1
    symm
    have hsingle : ∀ (M : List β), M.Nodup → key t ∈ M →
        fsum p hp M (fun b => if eqB (key t) b then val t else fpZero p hp) = val t := by
      intro M hMnd hMmem
      induction M with
      | nil => cases hMmem
      | cons b bs ihM =>
        rw [List.nodup_cons] at hMnd
        simp only [fsum]
        cases hb : eqB (key t) b
        · have hne : key t ≠ b := fun h => by
            have htr : eqB (key t) b = true := (heqB _ _).mpr h
            rw [hb] at htr; cases htr
          have hmem' : key t ∈ bs := by
            rcases List.mem_cons.mp hMmem with rfl | h'
            · exact absurd rfl hne
            · exact h'
          simp only [Bool.false_eq_true, ↓reduceIte, fpZero_add hp]
          exact ihM hMnd.2 hmem'
        · have hkeq : key t = b := (heqB _ _).mp hb
          have hrest : fsum p hp bs (fun c => if eqB (key t) c then val t else fpZero p hp) = fpZero p hp := by
            have hc : fsum p hp bs (fun c => if eqB (key t) c then val t else fpZero p hp) =
                fsum p hp bs (fun _ => fpZero p hp) :=
              fsum_congr (fun c hc => by
                have hne : key t ≠ c := fun h => hMnd.1 (hkeq ▸ h ▸ hc)
                have hbf : eqB (key t) c = false := by
                  cases hcb : eqB (key t) c
                  · rfl
                  · exact absurd ((heqB _ _).mp hcb) hne
                simp [hbf])
            rw [hc]
            exact fsum_zero p hp bs
          simp [hrest, fpAdd_zero hp]
    exact hsingle B hBnd htB

/-- **Master Graded Polynomial Slice-Rank Extraction Theorem (Zero Mathlib, Zero `Classical.choice`):**
    If `F` has weighted degree ≤ `D` on `(𝔽_p^K)³` and restricts to a nonzero diagonal 3-tensor
    on a duplicate-free collection `TList` via `(ax, ay, az)`, then
      `TList.length ≤ 3 * lowWtCount p K w (D / 3)`. -/
theorem wtdPoly_diag_card_le {α : Type} [DecidableEq α] {p K D : Nat} (hp : IsPrimeNat p)
    (w : Fin K → Nat) (F : VecFp p K → VecFp p K → VecFp p K → Fp p)
    (hF : WtdPoly p (isPrimeNat_gt_one hp) K w D F)
    (TList : List α) (hnd : TList.Nodup)
    (ax ay az : α → VecFp p K)
    (hdiag_nz : ∀ a ∈ TList, F (ax a) (ay a) (az a) ≠ fpZero p (isPrimeNat_pos hp))
    (hdiag_z : ∀ a ∈ TList, ∀ b ∈ TList, ∀ d ∈ TList, ¬(a = b ∧ b = d) →
      F (ax a) (ay b) (az d) = fpZero p (isPrimeNat_pos hp)) :
    TList.length ≤ 3 * lowWtCount p K w (D / 3) := by
  have hp0 := isPrimeNat_pos hp
  have hp1 := isPrimeNat_gt_one hp
  obtain ⟨L, hwt, hev⟩ := hF
  let B := lowWtExps p K w (D / 3)
  have hBnd : B.Nodup := (nodup_allExps p K).filter _
  let r := B.length
  let L₁ := L.filter (fun t => decide (monWt w t.2.1 ≤ D / 3))
  let L₂ := L.filter (fun t => !decide (monWt w t.2.1 ≤ D / 3) && decide (monWt w t.2.2.1 ≤ D / 3))
  let L₃ := L.filter (fun t => !decide (monWt w t.2.1 ≤ D / 3) && !decide (monWt w t.2.2.1 ≤ D / 3))
  -- Partition identity: fsum L = fsum L₁ + (fsum L₂ + fsum L₃)
  have hpart_sum : ∀ (g : TriTerm p K → Fp p),
      fsum p hp0 L g = fpAdd (fsum p hp0 L₁ g) (fpAdd (fsum p hp0 L₂ g) (fsum p hp0 L₃ g)) := by
    intro g
    have haux : ∀ (M : List (TriTerm p K)),
        fsum p hp0 M g =
        fpAdd (fsum p hp0 (M.filter (fun t => decide (monWt w t.2.1 ≤ D / 3))) g)
        (fpAdd (fsum p hp0 (M.filter (fun t => !decide (monWt w t.2.1 ≤ D / 3) && decide (monWt w t.2.2.1 ≤ D / 3))) g)
               (fsum p hp0 (M.filter (fun t => !decide (monWt w t.2.1 ≤ D / 3) && !decide (monWt w t.2.2.1 ≤ D / 3))) g)) := by
      intro M
      induction M with
      | nil => simp [fsum, fpZero_add hp0]
      | cons t ts ih =>
        simp only [List.filter_cons, fsum]
        cases h1 : decide (monWt w t.2.1 ≤ D / 3)
        · cases h2 : decide (monWt w t.2.2.1 ≤ D / 3)
          · simp only [Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, fsum]
            rw [ih]
            -- rearrange: g t + (A + (B + C)) = A + (B + (g t + C))
            rw [← fpAdd_assoc, fpAdd_comm (g t), fpAdd_assoc,
                ← fpAdd_assoc (g t), fpAdd_comm (g t), fpAdd_assoc]
          · simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, fsum]
            rw [ih]
            rw [← fpAdd_assoc, fpAdd_comm (g t), fpAdd_assoc, ← fpAdd_assoc (g t)]
        · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, fsum]
          rw [ih, fpAdd_assoc]
    exact haux L
  -- Every key in L₁, L₂, L₃ lands inside B
  have hc1 : ∀ t ∈ L₁, t.2.1 ∈ B := by
    intro t ht
    have hf := List.mem_filter.mp ht
    exact List.mem_filter.mpr ⟨mem_allExps p K _, hf.2⟩
  have hc2 : ∀ t ∈ L₂, t.2.2.1 ∈ B := by
    intro t ht
    have hf := List.mem_filter.mp ht
    have h2 : decide (monWt w t.2.2.1 ≤ D / 3) = true := (Bool.and_eq_true ..).mp hf.2 |>.2
    exact List.mem_filter.mpr ⟨mem_allExps p K _, h2⟩
  have hc3 : ∀ t ∈ L₃, t.2.2.2 ∈ B := by
    intro t ht
    have hf := List.mem_filter.mp ht
    have htL := hf.1
    have h12 := (Bool.and_eq_true ..).mp hf.2
    have hn1 : ¬(monWt w t.2.1 ≤ D / 3) := by
      intro h; simp [h] at h12
    have hn2 : ¬(monWt w t.2.2.1 ≤ D / 3) := by
      intro h; simp [h] at h12
    have htot := hwt t htL
    unfold triTermWt at htot
    have h3 : monWt w t.2.2.2 ≤ D / 3 := by omega
    exact List.mem_filter.mpr ⟨mem_allExps p K _, decide_eq_true h3⟩
  -- Helper: fsum over B equals fsum over List.finRange B.length
  have hfsum_B : ∀ (h : VecFp p K → Fp p),
      fsum p hp0 B h = fsum p hp0 (List.finRange r) (fun i => h (B[i.val]'i.isLt)) := by
    intro h
    have haux : ∀ (M : List (VecFp p K)),
        fsum p hp0 M h = fsum p hp0 (List.finRange M.length) (fun i => h (M[i.val]'i.isLt)) := by
      intro M
      induction M with
      | nil => rfl
      | cons e es ih =>
        rw [fsum_cons]
        change fpAdd (h e) (fsum p hp0 es h) =
          fsum p hp0 (List.finRange (es.length + 1)) (fun i => h ((e :: es)[i.val]'i.isLt))
        rw [fsum_finRange_succ]
        congr 1
    exact haux B
  -- Define slice-rank factors indexed by `Fin r`
  let f₁ : Fin r → α → Fp p := fun i a => evalMon hp1 (B[i.val]'i.isLt) (ax a)
  let g₁ : Fin r → α → α → Fp p := fun i b d =>
    fsum p hp0 (L₁.filter (fun t => vecEqBool t.2.1 (B[i.val]'i.isLt)))
      (fun t => fpMul t.1 (fpMul (evalMon hp1 t.2.2.1 (ay b)) (evalMon hp1 t.2.2.2 (az d))))
  let f₂ : Fin r → α → Fp p := fun j b => evalMon hp1 (B[j.val]'j.isLt) (ay b)
  let g₂ : Fin r → α → α → Fp p := fun j a d =>
    fsum p hp0 (L₂.filter (fun t => vecEqBool t.2.2.1 (B[j.val]'j.isLt)))
      (fun t => fpMul t.1 (fpMul (evalMon hp1 t.2.1 (ax a)) (evalMon hp1 t.2.2.2 (az d))))
  let f₃ : Fin r → α → Fp p := fun k d => evalMon hp1 (B[k.val]'k.isLt) (az d)
  let g₃ : Fin r → α → α → Fp p := fun k a b =>
    fsum p hp0 (L₃.filter (fun t => vecEqBool t.2.2.2 (B[k.val]'k.isLt)))
      (fun t => fpMul t.1 (fpMul (evalMon hp1 t.2.1 (ax a)) (evalMon hp1 t.2.2.1 (ay b))))
  have hdecomp : ∀ a ∈ TList, ∀ b ∈ TList, ∀ d ∈ TList,
      F (ax a) (ay b) (az d) =
        fpAdd (fsum p hp0 (List.finRange r) (fun i => fpMul (f₁ i a) (g₁ i b d)))
        (fpAdd (fsum p hp0 (List.finRange r) (fun j => fpMul (f₂ j b) (g₂ j a d)))
               (fsum p hp0 (List.finRange r) (fun k => fpMul (f₃ k d) (g₃ k a b)))) := by
    intro a _ b _ d _
    rw [hev (ax a) (ay b) (az d), hpart_sum]
    congr 1
    · rw [fsum_group_by p hp0 vecEqBool vecEqBool_iff B hBnd L₁ (fun t => t.2.1) hc1]
      rw [hfsum_B]
      apply fsum_congr
      intro i _
      dsimp [f₁, g₁]
      rw [fsum_mul_left]
      apply fsum_congr
      intro t ht
      have hteq : t.2.1 = B[i.val]'i.isLt := (vecEqBool_iff _ _).mp (List.mem_filter.mp ht).2
      dsimp [evalTriTerm]
      rw [hteq]
      rw [← fpMul_assoc, fpMul_comm t.1, fpMul_assoc]
    · congr 1
      · rw [fsum_group_by p hp0 vecEqBool vecEqBool_iff B hBnd L₂ (fun t => t.2.2.1) hc2]
        rw [hfsum_B]
        apply fsum_congr
        intro j _
        dsimp [f₂, g₂]
        rw [fsum_mul_left]
        apply fsum_congr
        intro t ht
        have hteq : t.2.2.1 = B[j.val]'j.isLt := (vecEqBool_iff _ _).mp (List.mem_filter.mp ht).2
        dsimp [evalTriTerm]
        rw [hteq]
        generalize t.1 = c0
        generalize evalMon hp1 t.2.1 (ax a) = ex
        generalize evalMon hp1 (B[j.val]'j.isLt) (ay b) = ey
        generalize evalMon hp1 t.2.2.2 (az d) = ez
        rw [fpMul_comm ey ez, ← fpMul_assoc ex ez ey, fpMul_comm (fpMul ex ez) ey,
            ← fpMul_assoc c0 ey, fpMul_comm c0 ey, fpMul_assoc ey c0]
      · rw [fsum_group_by p hp0 vecEqBool vecEqBool_iff B hBnd L₃ (fun t => t.2.2.2) hc3]
        rw [hfsum_B]
        apply fsum_congr
        intro k _
        dsimp [f₃, g₃]
        rw [fsum_mul_left]
        apply fsum_congr
        intro t ht
        have hteq : t.2.2.2 = B[k.val]'k.isLt := (vecEqBool_iff _ _).mp (List.mem_filter.mp ht).2
        dsimp [evalTriTerm]
        rw [hteq]
        generalize t.1 = c0
        generalize evalMon hp1 t.2.1 (ax a) = ex
        generalize evalMon hp1 t.2.2.1 (ay b) = ey
        generalize evalMon hp1 (B[k.val]'k.isLt) (az d) = ez
        rw [← fpMul_assoc ex ey ez, fpMul_comm (fpMul ex ey) ez,
            ← fpMul_assoc c0 ez, fpMul_comm c0 ez, fpMul_assoc ez c0]
  have hle := tao_slice_rank_diag hp TList hnd
    (fun a b d => F (ax a) (ay b) (az d)) hdiag_nz hdiag_z r r r f₁ g₁ f₂ g₂ f₃ g₃ hdecomp
  have h3r : r + r + r = 3 * lowWtCount p K w (D / 3) := by
    dsimp [r, lowWtCount, B]; omega
  omega

/-! ### 5. Exact Homogeneous `Nat` Generating-Function Chernoff Bound -/

/-- Single-coordinate generating factor `∑_{r=0}^{p-1} u^(r * wj) * v^((p-1-r) * wj)`. -/
def genFactor (p u v wj : Nat) : Nat :=
  natSum (List.finRange p) (fun r => u ^ (r.val * wj) * v ^ ((p - 1 - r.val) * wj))

/-- Product of generating factors across all `K` coordinates. -/
def genProd (p K : Nat) (w : Fin K → Nat) (u v : Nat) : Nat :=
  natProd (List.finRange K) (fun j => genFactor p u v (w j))

/-- Maximum possible weighted degree `(p - 1) * ∑_j w(j)`. -/
def maxWt (p K : Nat) (w : Fin K → Nat) : Nat :=
  (p - 1) * natSum (List.finRange K) w

theorem monWt_le_maxWt {p K : Nat} (w : Fin K → Nat) (e : VecFp p K) :
    monWt w e ≤ maxWt p K w := by
  unfold monWt maxWt
  rw [natSum_mul_left]
  apply natSum_le_natSum
  intro j _
  have hlt : (e j).val ≤ p - 1 := by have := (e j).isLt; omega
  rw [Nat.mul_comm (p - 1)]
  exact Nat.mul_le_mul_left (w j) hlt

/-- Exact polynomial expansion identity over all reduced exponent vectors in `𝔽_p^K`. -/
theorem allExps_gen_identity (p u v : Nat) :
    ∀ (K : Nat) (w : Fin K → Nat),
      natSum (allExps p K) (fun e => u ^ monWt w e * v ^ (maxWt p K w - monWt w e)) =
      genProd p K w u v := by
  intro K
  induction K with
  | zero =>
    intro w
    simp [allExps, natSum, genProd, natProd, monWt, maxWt]
  | succ K ih =>
    intro w
    let w0 := w ⟨0, Nat.zero_lt_succ K⟩
    let wTail : Fin K → Nat := fun j => w j.succ
    have hmax_split : maxWt p (K + 1) w = (p - 1) * w0 + maxWt p K wTail := by
      unfold maxWt
      rw [natSum_finRange_succ, Nat.mul_add]
    have hwt_cons : ∀ (a : Fp p) (e : VecFp p K),
        monWt w (vecCons a e) = a.val * w0 + monWt wTail e := by
      intro a e
      unfold monWt
      rw [natSum_finRange_succ]
      simp [vecCons, w0, wTail, Nat.mul_comm]
    unfold allExps genProd
    rw [natSum_flatMap, natProd_finRange_succ]
    change natSum (List.finRange p) (fun a =>
      natSum ((allExps p K).map (fun e => vecCons a e))
        (fun e => u ^ monWt w e * v ^ (maxWt p (K + 1) w - monWt w e))) =
      genFactor p u v w0 * genProd p K wTail u v
    unfold genFactor
    rw [natSum_mul_right]
    apply natSum_congr
    intro a _
    rw [natSum_map, ← ih wTail, natSum_mul_left]
    apply natSum_congr
    intro e _
    rw [hwt_cons a e, hmax_split]
    have ha_le : a.val * w0 ≤ (p - 1) * w0 :=
      Nat.mul_le_mul_right w0 (by have := a.isLt; omega)
    have he_le : monWt wTail e ≤ maxWt p K wTail := monWt_le_maxWt wTail e
    have hsub : ((p - 1) * w0 + maxWt p K wTail) - (a.val * w0 + monWt wTail e) =
        ((p - 1) - a.val) * w0 + (maxWt p K wTail - monWt wTail e) := by
      have h1 : ((p - 1) - a.val) * w0 = (p - 1) * w0 - a.val * w0 := Nat.sub_mul (p - 1) a.val w0
      rw [h1]
      omega
    rw [hsub, Nat.pow_add, Nat.pow_add]
    -- Rearrange (u^A * u^B) * (v^C * v^D) = (u^A * v^C) * (u^B * v^D)
    rw [Nat.mul_assoc, ← Nat.mul_assoc (u ^ monWt wTail e),
        Nat.mul_comm (u ^ monWt wTail e) (v ^ ((p - 1 - a.val) * w0)),
        Nat.mul_assoc (v ^ ((p - 1 - a.val) * w0)), ← Nat.mul_assoc]

/-- Exact Chernoff bound for `lowWtCount p K w D`: for any `0 ≤ u ≤ v` and `D ≤ maxWt`,
      `lowWtCount p K w D * u^D * v^(maxWt - D) ≤ genProd p K w u v`. -/
theorem lowWtCount_chernoff {p K D u v : Nat} (w : Fin K → Nat)
    (huv : u ≤ v) (hD : D ≤ maxWt p K w) :
    lowWtCount p K w D * (u ^ D * v ^ (maxWt p K w - D)) ≤ genProd p K w u v := by
  rw [← allExps_gen_identity p u v K w]
  unfold lowWtCount
  rw [← natSum_const]
  apply Nat.le_trans _ (natSum_filter_le (allExps p K) (fun e => decide (monWt w e ≤ D)) _)
  apply natSum_le_natSum
  intro e he
  have hle : monWt w e ≤ D := decide_eq_true_eq.mp (List.mem_filter.mp he).2
  have hDsplit : D = monWt w e + (D - monWt w e) := by omega
  have hMsplit : maxWt p K w - monWt w e = (D - monWt w e) + (maxWt p K w - D) := by omega
  have hpow : u ^ (D - monWt w e) ≤ v ^ (D - monWt w e) := Nat.pow_le_pow_left huv _
  calc
    u ^ D * v ^ (maxWt p K w - D)
      = u ^ (monWt w e + (D - monWt w e)) * v ^ (maxWt p K w - D) := by rw [← hDsplit]
    _ = u ^ monWt w e * (u ^ (D - monWt w e) * v ^ (maxWt p K w - D)) := by rw [Nat.pow_add, Nat.mul_assoc]
    _ ≤ u ^ monWt w e * (v ^ (D - monWt w e) * v ^ (maxWt p K w - D)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
    _ = u ^ monWt w e * v ^ ((D - monWt w e) + (maxWt p K w - D)) := by rw [← Nat.pow_add]
    _ = u ^ monWt w e * v ^ (maxWt p K w - monWt w e) := by rw [← hMsplit]

/-- Cube-form floor-free Chernoff bound: for `D = maxWt / 3` and any `u ≤ v`,
      `(lowWtCount p K w (maxWt / 3))^3 * u^maxWt * v^(2 * maxWt) ≤ (genProd p K w u v)^3`. -/
theorem lowWtCount_chernoff_cube {p K u v : Nat} (w : Fin K → Nat) (huv : u ≤ v) :
    (lowWtCount p K w (maxWt p K w / 3)) ^ 3 * (u ^ maxWt p K w * v ^ (2 * maxWt p K w)) ≤
      (genProd p K w u v) ^ 3 := by
  let M := maxWt p K w
  let D := M / 3
  have hD : D ≤ M := Nat.div_le_self M 3
  have h1 := lowWtCount_chernoff w huv hD
  have h3 : (lowWtCount p K w D * (u ^ D * v ^ (M - D))) ^ 3 ≤ (genProd p K w u v) ^ 3 :=
    Nat.pow_le_pow_left h1 3
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h3
  apply Nat.le_trans _ h3
  apply Nat.mul_le_mul_left
  have hrem : D * 3 ≤ M := by dsimp [D]; omega
  let r := M - D * 3
  have hM : M = D * 3 + r := by omega
  have hV : (M - D) * 3 = r + 2 * M := by omega
  calc
    u ^ M * v ^ (2 * M)
      = u ^ (D * 3 + r) * v ^ (2 * M) := by rw [← hM]
    _ = u ^ (D * 3) * (u ^ r * v ^ (2 * M)) := by rw [Nat.pow_add, Nat.mul_assoc]
    _ ≤ u ^ (D * 3) * (v ^ r * v ^ (2 * M)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left huv r))
    _ = u ^ (D * 3) * v ^ (r + 2 * M) := by rw [← Nat.pow_add]
    _ = u ^ (D * 3) * v ^ ((M - D) * 3) := by rw [← hV]

/-- **Master Cube-Form Graded Slice-Rank Exponential Bound:**
    If `F` has weighted degree ≤ `maxWt p K w` on `(𝔽_p^K)³` and is nonzero diagonal on `TList`,
    then for EVERY `u ≤ v` (no floor loss, no real numbers, no `Classical.choice`!):
      `TList.length^3 * u^maxWt * v^(2 * maxWt) ≤ 27 * (genProd p K w u v)^3`. -/
theorem wtdPoly_diag_chernoff_cube {α : Type} [DecidableEq α] {p K : Nat} (hp : IsPrimeNat p)
    (w : Fin K → Nat) (F : VecFp p K → VecFp p K → VecFp p K → Fp p)
    (hF : WtdPoly p (isPrimeNat_gt_one hp) K w (maxWt p K w) F)
    (TList : List α) (hnd : TList.Nodup)
    (ax ay az : α → VecFp p K)
    (hdiag_nz : ∀ a ∈ TList, F (ax a) (ay a) (az a) ≠ fpZero p (isPrimeNat_pos hp))
    (hdiag_z : ∀ a ∈ TList, ∀ b ∈ TList, ∀ d ∈ TList, ¬(a = b ∧ b = d) →
      F (ax a) (ay b) (az d) = fpZero p (isPrimeNat_pos hp))
    (u v : Nat) (huv : u ≤ v) :
    TList.length ^ 3 * (u ^ maxWt p K w * v ^ (2 * maxWt p K w)) ≤
      27 * (genProd p K w u v) ^ 3 := by
  have hcard := wtdPoly_diag_card_le hp w F hF TList hnd ax ay az hdiag_nz hdiag_z
  have hcube : TList.length ^ 3 ≤ 27 * (lowWtCount p K w (maxWt p K w / 3)) ^ 3 := by
    have h := Nat.pow_le_pow_left hcard 3
    rw [Nat.mul_pow] at h
    exact h
  have hch := @lowWtCount_chernoff_cube p K u v w huv
  calc
    TList.length ^ 3 * (u ^ maxWt p K w * v ^ (2 * maxWt p K w))
      ≤ (27 * (lowWtCount p K w (maxWt p K w / 3)) ^ 3) * (u ^ maxWt p K w * v ^ (2 * maxWt p K w)) :=
        Nat.mul_le_mul_right _ hcube
    _ = 27 * ((lowWtCount p K w (maxWt p K w / 3)) ^ 3 * (u ^ maxWt p K w * v ^ (2 * maxWt p K w))) :=
        Nat.mul_assoc 27 _ _
    _ ≤ 27 * (genProd p K w u v) ^ 3 := Nat.mul_le_mul_left 27 hch

end GradedSliceRank
