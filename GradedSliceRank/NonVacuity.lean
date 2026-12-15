module

public import GradedSliceRank.PalindromicBCH

@[expose] public section

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

# Non-Vacuity Witnesses for Pillar 1 (`GradedSliceRank`)

Constructs concrete, nontrivial, decidably verified witnesses demonstrating that every
hypothesis predicate in our headline theorems is genuinely inhabited:
  1. `cap4_F3_2` : A 4-element cap set in `𝔽_3^2` (`Nodup` and `Is3APFreeFp 3 2`).
  2. `cap9_F3_3` : The maximal 9-element paraboloid cap set `{(x, y, x² + y²)}` in `𝔽_3^3`.
  3. `ut4_witness_F3` : A 4-element non-commuting right 3-AP-free set in `U_4(𝔽_3)^1`.
  4. `ut4_witness_F5` : A 4-element non-commuting right 3-AP-free set in `U_4(𝔽_5)^1`.
  5. `torus_witness_3x3` : A 4-element midpoint-reducible witness in `(ℤ/3ℤ)^2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GradedSliceRank

/-- Helper constructor for 2D vectors in `𝔽_3^2`. -/
def mkVec3_2 (a b : Fin 3) : VecFp 3 2 :=
  fun j => if j.val = 0 then a else b

/-- Helper constructor for 3D vectors in `𝔽_3^3`. -/
def mkVec3_3 (a b c : Fin 3) : VecFp 3 3 :=
  fun j => if j.val = 0 then a else if j.val = 1 then b else c

/-- Helper constructor for `UTMat p 4` matching `upperPairs 4 = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]`. -/
def mkUT4 {p : Nat} (x01 x02 x03 x12 x13 x23 : Fp p) : UTMat p 4 :=
  fun t =>
    match t.val with
    | 0 => x01
    | 1 => x02
    | 2 => x03
    | 3 => x12
    | 4 => x13
    | _ => x23

/-- Concrete 4-cap in `𝔽_3^2`: `{(0,0), (0,1), (1,0), (1,1)}`. -/
def cap4_F3_2 : List (VecFp 3 2) :=
  [mkVec3_2 0 0, mkVec3_2 0 1, mkVec3_2 1 0, mkVec3_2 1 1]

/-- Decidable checker for `Is3APFreeFp p n A` on finite lists (zero `Classical.choice`). -/
def is3APFreeFpBool {p n : Nat} (A : List (VecFp p n)) : Bool :=
  A.all (fun x => A.all (fun y => A.all (fun z =>
    if (List.finRange n).all (fun j => fpAdd (x j) (z j) == fpAdd (y j) (y j)) then
      vecEqBool x y && vecEqBool y z
    else true)))

theorem is3APFreeFp_of_bool {p n : Nat} {A : List (VecFp p n)}
    (hb : is3APFreeFpBool A = true) : Is3APFreeFp p n A := by
  intro x hx y hy z hz h3ap
  have h1 := List.all_eq_true.mp hb x hx
  have h2 := List.all_eq_true.mp h1 y hy
  have h3 := List.all_eq_true.mp h2 z hz
  have hall : (List.finRange n).all (fun j => fpAdd (x j) (z j) == fpAdd (y j) (y j)) = true := by
    apply List.all_eq_true.mpr
    intro j _
    exact beq_iff_eq.mpr (h3ap j)
  simp only [hall, ↓reduceIte, Bool.and_eq_true] at h3
  exact ⟨(vecEqBool_iff x y).mp h3.1, (vecEqBool_iff y z).mp h3.2⟩

theorem cap4_F3_2_length : cap4_F3_2.length = 4 := rfl

theorem cap4_F3_2_nodup : cap4_F3_2.Nodup := by decide

theorem cap4_F3_2_3apFree : Is3APFreeFp 3 2 cap4_F3_2 :=
  is3APFreeFp_of_bool (by decide)

/-- Concrete maximal 9-cap in `𝔽_3^3`: the anisotropic paraboloid `{(x, y, x² + y²) : x, y ∈ 𝔽_3}`. -/
def cap9_F3_3 : List (VecFp 3 3) :=
  [mkVec3_3 0 0 0, mkVec3_3 0 1 1, mkVec3_3 0 2 1,
   mkVec3_3 1 0 1, mkVec3_3 1 1 2, mkVec3_3 1 2 2,
   mkVec3_3 2 0 1, mkVec3_3 2 1 2, mkVec3_3 2 2 2]

theorem cap9_F3_3_length : cap9_F3_3.length = 9 := rfl

theorem cap9_F3_3_nodup : cap9_F3_3.Nodup := by decide

theorem cap9_F3_3_3apFree : Is3APFreeFp 3 3 cap9_F3_3 :=
  is3APFreeFp_of_bool (by decide)

/-- Decidable checker for `IsRight3APFreeUT p d n hp S` via the algebraic criterion
    `b * a⁻¹ * b = c → a = b ∧ b = c` (zero `Classical.choice`). -/
def isRight3APFreeUTBool {p d n : Nat} (hp : 0 < p) (S : List (Fin n → UTMat p d)) : Bool :=
  S.all (fun a => S.all (fun b => S.all (fun c =>
    if (List.finRange n).all (fun l =>
      vecEqBool (utMul hp (utMul hp (b l) (utInv hp (a l))) (b l)) (c l)) then
      vecEqBool (flattenUT a) (flattenUT b) && vecEqBool (flattenUT b) (flattenUT c)
    else true)))

theorem isRight3APFreeUT_of_bool {p d n : Nat} (hp : 0 < p) {S : List (Fin n → UTMat p d)}
    (hb : isRight3APFreeUTBool hp S = true) : IsRight3APFreeUT p d n hp S := by
  intro g h hg hgh hgh2 l
  let b : Fin n → UTMat p d := fun k => utMul hp (g k) (h k)
  let c : Fin n → UTMat p d := fun k => utMul hp (utMul hp (g k) (h k)) (h k)
  have h1 := List.all_eq_true.mp hb g hg
  have h2 := List.all_eq_true.mp h1 b hgh
  have h3 := List.all_eq_true.mp h2 c hgh2
  have heq : (List.finRange n).all (fun k =>
      vecEqBool (utMul hp (utMul hp (b k) (utInv hp (g k))) (b k)) (c k)) = true := by
    apply List.all_eq_true.mpr
    intro k _
    apply (vecEqBool_iff _ _).mpr
    dsimp only [b, c]
    calc
      utMul hp (utMul hp (utMul hp (g k) (h k)) (utInv hp (g k))) (utMul hp (g k) (h k))
        = utMul hp (utMul hp (g k) (h k)) (utMul hp (utInv hp (g k)) (utMul hp (g k) (h k))) :=
            utMul_assoc hp _ _ _
      _ = utMul hp (utMul hp (g k) (h k)) (utMul hp (utMul hp (utInv hp (g k)) (g k)) (h k)) := by
            rw [← utMul_assoc hp (utInv hp (g k))]
      _ = utMul hp (utMul hp (g k) (h k)) (h k) := by
            rw [utMul_inv_left hp, utMul_one_left hp]
  simp only [heq, ↓reduceIte, Bool.and_eq_true] at h3
  have hgb_flat := (vecEqBool_iff _ _).mp h3.1
  have hgb : g = b := by
    rw [← unflatten_flattenUT g, ← unflatten_flattenUT b, hgb_flat]
  have hgl : g l = utMul hp (g l) (h l) := congrFun hgb l
  have hcancel := congrArg (fun M => utMul hp (utInv hp (g l)) M) hgl
  rw [utMul_inv_left hp, ← utMul_assoc hp, utMul_inv_left hp, utMul_one_left hp] at hcancel
  exact hcancel.symm

/-- Elementary superdiagonal generators `E01, E12, E23` of `U_4(𝔽_p)` (`p ≥ 3`). -/
def ut4E01 (p : Nat) (hp : 1 < p) : UTMat p 4 :=
  mkUT4 (fpOne p hp) (fpZero p (by omega)) (fpZero p (by omega))
        (fpZero p (by omega)) (fpZero p (by omega)) (fpZero p (by omega))

def ut4E12 (p : Nat) (hp : 1 < p) : UTMat p 4 :=
  mkUT4 (fpZero p (by omega)) (fpZero p (by omega)) (fpZero p (by omega))
        (fpOne p hp) (fpZero p (by omega)) (fpZero p (by omega))

def ut4E23 (p : Nat) (hp : 1 < p) : UTMat p 4 :=
  mkUT4 (fpZero p (by omega)) (fpZero p (by omega)) (fpZero p (by omega))
        (fpZero p (by omega)) (fpZero p (by omega)) (fpOne p hp)

/-- Concrete 4-element non-commuting right 3-AP-free set in `U_4(𝔽_3)^1`. -/
def ut4_witness_F3 : List (Fin 1 → UTMat 3 4) :=
  [fun _ => utOne 3 4 (by decide),
   fun _ => ut4E01 3 (by decide),
   fun _ => ut4E12 3 (by decide),
   fun _ => ut4E23 3 (by decide)]

theorem ut4_witness_F3_length : ut4_witness_F3.length = 4 := rfl

theorem ut4_witness_F3_nodup : ut4_witness_F3.Nodup := by decide

theorem ut4_witness_F3_3apFree : IsRight3APFreeUT 3 4 1 (by decide) ut4_witness_F3 :=
  isRight3APFreeUT_of_bool (by decide) (by decide)

/-- Concrete 4-element non-commuting right 3-AP-free set in `U_4(𝔽_5)^1`. -/
def ut4_witness_F5 : List (Fin 1 → UTMat 5 4) :=
  [fun _ => utOne 5 4 (by decide),
   fun _ => ut4E01 5 (by decide),
   fun _ => ut4E12 5 (by decide),
   fun _ => ut4E23 5 (by decide)]

theorem ut4_witness_F5_length : ut4_witness_F5.length = 4 := rfl

theorem ut4_witness_F5_nodup : ut4_witness_F5.Nodup := by decide

theorem ut4_witness_F5_3apFree : IsRight3APFreeUT 5 4 1 (by decide) ut4_witness_F5 :=
  isRight3APFreeUT_of_bool (by decide) (by decide)

/-- Non-vacuity of `TorusMidpointReducible` on `(ℤ/3ℤ)^2`: the 4-cap is midpoint-reducible (`|E| = 4`). -/
theorem torus_witness_3x3_reducible :
    TorusMidpointReducible (3 * 1) 2 cap4_F3_2 := by
  intro B hne hsub
  cases B with
  | nil => exact absurd rfl hne
  | cons y ys =>
    refine ⟨y, List.mem_cons_self .., ?_⟩
    intro x hx z hz hxz hmid
    have h3ap : ∀ j : Fin 2, fpAdd (x j) (z j) = fpAdd (y j) (y j) := by
      intro j
      have hj := hmid j
      apply Fin.ext
      have h2 : 2 * (y j).val = (y j).val + (y j).val := Nat.two_mul _
      simpa [fpAdd, h2] using hj
    obtain ⟨hxy, hyz⟩ := cap4_F3_2_3apFree x (hsub x hx) y (hsub y (List.mem_cons_self ..)) z (hsub z hz) h3ap
    exact hxz (hxy.trans hyz)

end GradedSliceRank
