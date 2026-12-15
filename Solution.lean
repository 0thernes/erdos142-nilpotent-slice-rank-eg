module

public import GradedSliceRank

@[expose] public section

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

# Palomar Solution Module (`Solution.lean`)

Discharges ALL 11 headline theorems of `Challenge.lean` with ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, ZERO custom axioms, and ZERO Mathlib!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GradedSliceRank.Palomar

def IsPrimeNat (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def Is3APFreeFp (p n : Nat) (A : List (Fin n → Fin p)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
    (∀ j : Fin n, ((x j).val + (z j).val) % p = ((y j).val + (y j).val) % p) → x = y ∧ y = z

def TorusMidpointReducible (M d : Nat) (E : List (Fin d → Fin M)) : Prop :=
  ∀ B : List (Fin d → Fin M), B ≠ [] → (∀ x ∈ B, x ∈ E) →
    ∃ y ∈ B, ∀ x ∈ B, ∀ z ∈ B, x ≠ z →
      ¬ (∀ j : Fin d, ((x j).val + (z j).val) % M = (2 * (y j).val) % M)

def upperPairs (d : Nat) : List (Nat × Nat) :=
  (List.range d).flatMap (fun i => ((List.range d).filter (fun j => decide (i < j))).map (fun j => (i, j)))

def dimU (d : Nat) : Nat := (upperPairs d).length

def findPairIdxAux (target : Nat × Nat) : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | x :: xs, pos => if x == target then some pos else findPairIdxAux target xs (pos + 1)

def utEntryVal {p d : Nat} (A : Fin (dimU d) → Fin p) (i j : Nat) : Nat :=
  match findPairIdxAux (i, j) (upperPairs d) 0 with
  | some idx => if h : idx < dimU d then (A ⟨idx, h⟩).val else 0
  | none => 0

def utOne (p d : Nat) (hp : 0 < p) : Fin (dimU d) → Fin p :=
  fun _ => ⟨0, hp⟩

def utMul {p d : Nat} (hp : 0 < p) (A B : Fin (dimU d) → Fin p) : Fin (dimU d) → Fin p :=
  fun t =>
    let pr := (upperPairs d)[t.val]'t.isLt
    let mid := ((List.range pr.2).filter (fun k => decide (pr.1 < k))).foldl
      (fun acc k => (acc + utEntryVal A pr.1 k * utEntryVal B k pr.2) % p) 0
    ⟨(utEntryVal A pr.1 pr.2 + utEntryVal B pr.1 pr.2 + mid) % p, Nat.mod_lt _ hp⟩

def IsRight3APFreeUT (p d n : Nat) (hp : 0 < p) (S : List (Fin n → Fin (dimU d) → Fin p)) : Prop :=
  ∀ g h : Fin n → Fin (dimU d) → Fin p,
    g ∈ S →
    (fun l => utMul hp (g l) (h l)) ∈ S →
    (fun l => utMul hp (utMul hp (g l) (h l)) (h l)) ∈ S →
    ∀ l : Fin n, h l = utOne p d hp

def genFactor (p u v w : Nat) : Nat :=
  (List.range p).foldl (fun acc r => acc + u ^ (r * w) * v ^ ((p - 1 - r) * w)) 0

/-! ### Exact Definitional/Propositional Bridges between `Palomar` and `GradedSliceRank` -/

private theorem bridge_3ap {p n : Nat} {A : List (Fin n → Fin p)}
    (h : Is3APFreeFp p n A) : GradedSliceRank.Is3APFreeFp p n A := by
  intro x hx y hy z hz hap
  apply h x hx y hy z hz
  intro j
  exact congrArg Fin.val (hap j)

private theorem bridge_utEntryVal {p d : Nat} (hp : 0 < p) (A : GradedSliceRank.UTMat p d) (i j : Nat) :
    utEntryVal A i j = (GradedSliceRank.utEntry hp A i j).val := by
  unfold utEntryVal
  have hup : upperPairs d = GradedSliceRank.upperPairs d := rfl
  have hfind : findPairIdxAux (i, j) (upperPairs d) 0 =
      GradedSliceRank.findPairIdxAux (i, j) (GradedSliceRank.upperPairs d) 0 := by
    have haux : ∀ l pos, findPairIdxAux (i, j) l pos = GradedSliceRank.findPairIdxAux (i, j) l pos := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro pos; unfold findPairIdxAux GradedSliceRank.findPairIdxAux
        by_cases hx : (x == (i, j)) = true
        · simp [hx]
        · simp [hx, ih]
    exact haux _ 0
  rw [hfind]
  by_cases hcond : i < j ∧ j < d
  · rw [GradedSliceRank.utEntry_of_lt hp A hcond.1 hcond.2]
    cases heq : GradedSliceRank.findPairIdxAux (i, j) (GradedSliceRank.upperPairs d) 0 with
    | some idx =>
      have hspec := (GradedSliceRank.findPairIdxAux_spec (i, j) (GradedSliceRank.upperPairs d) 0).1 idx heq
      have hlt : idx < dimU d := by have := hspec.2.1; unfold dimU; rw [hup]; omega
      simp only [hlt, ↓reduceDIte]
      have hfin : (⟨idx, hlt⟩ : Fin (GradedSliceRank.dimU d)) = GradedSliceRank.pairIdx d i j hcond.1 hcond.2 := by
        apply Fin.ext
        unfold GradedSliceRank.pairIdx
        split
        · next idx' heq' =>
          have hsome : some idx = some idx' := heq.symm.trans heq'
          exact Option.some.inj hsome
        · next heq' => rw [heq] at heq'; cases heq'
      exact congrArg (fun t => (A t).val) hfin
    | none =>
      exfalso
      obtain ⟨idx, hidx⟩ := (GradedSliceRank.findPairIdxAux_spec (i, j) (GradedSliceRank.upperPairs d) 0).2
        (GradedSliceRank.mem_upperPairs.mpr hcond)
      rw [heq] at hidx; cases hidx
  · unfold GradedSliceRank.utEntry
    simp only [hcond, ↓reduceDIte]
    cases heq : GradedSliceRank.findPairIdxAux (i, j) (GradedSliceRank.upperPairs d) 0 with
    | none => rfl
    | some idx =>
      exfalso
      have hspec := (GradedSliceRank.findPairIdxAux_spec (i, j) (GradedSliceRank.upperPairs d) 0).1 idx heq
      have hmem : (i, j) ∈ GradedSliceRank.upperPairs d := hspec.2.2 ▸ List.getElem_mem hspec.2.1
      exact hcond (GradedSliceRank.mem_upperPairs.mp hmem)

private theorem foldl_fsum_eq {p : Nat} (hp : 0 < p) (L : List Nat) (f : Nat → Fp p) :
    ∀ acc : Nat,
      (L.foldl (fun a k => (a + (f k).val) % p) (acc % p)) =
      (acc + (GradedSliceRank.fsum p hp L f).val) % p := by
  induction L with
  | nil => intro acc; simp [GradedSliceRank.fsum, GradedSliceRank.fpZero]
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, GradedSliceRank.fsum, GradedSliceRank.fpAdd]
    have h1 : (acc % p + (f x).val) % p = (acc + (f x).val) % p := Nat.mod_add_mod _ _ _
    rw [h1, ih (acc + (f x).val), Nat.add_mod_mod, Nat.add_assoc]

private theorem bridge_utMul {p d : Nat} (hp : 0 < p) (A B : GradedSliceRank.UTMat p d) :
    utMul hp A B = GradedSliceRank.utMul hp A B := by
  funext t
  apply Fin.ext
  unfold utMul GradedSliceRank.utMul
  dsimp only [GradedSliceRank.fpAdd, GradedSliceRank.midRange]
  let pr := (GradedSliceRank.upperPairs d)[t.val]'t.isLt
  have h1 : utEntryVal A pr.1 pr.2 = (GradedSliceRank.utEntry hp A pr.1 pr.2).val := bridge_utEntryVal hp A _ _
  have h2 : utEntryVal B pr.1 pr.2 = (GradedSliceRank.utEntry hp B pr.1 pr.2).val := bridge_utEntryVal hp B _ _
  have hfold : ((List.range pr.2).filter (fun k => decide (pr.1 < k))).foldl
      (fun acc k => (acc + utEntryVal A pr.1 k * utEntryVal B k pr.2) % p) 0 =
      (GradedSliceRank.fsum p hp ((List.range pr.2).filter (fun k => decide (pr.1 < k)))
        (fun k => GradedSliceRank.fpMul (GradedSliceRank.utEntry hp A pr.1 k)
                                        (GradedSliceRank.utEntry hp B k pr.2))).val := by
    have hcongr : ∀ (L : List Nat) (acc : Nat),
        L.foldl (fun a k => (a + utEntryVal A pr.1 k * utEntryVal B k pr.2) % p) acc =
        L.foldl (fun a k => (a + (GradedSliceRank.fpMul (GradedSliceRank.utEntry hp A pr.1 k)
                                                        (GradedSliceRank.utEntry hp B k pr.2)).val) % p) acc := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons k ks ihk =>
        intro acc
        simp only [List.foldl_cons, GradedSliceRank.fpMul]
        rw [bridge_utEntryVal hp A pr.1 k, bridge_utEntryVal hp B k pr.2, Nat.add_mod_mod]
        exact ihk _
    rw [hcongr]
    have h0 : (0 : Nat) = 0 % p := (Nat.zero_mod p).symm
    rw [h0, foldl_fsum_eq hp _ _ 0, Nat.zero_add, Nat.mod_eq_of_lt (Fin.isLt _)]
  change (utEntryVal A pr.1 pr.2 + utEntryVal B pr.1 pr.2 +
    ((List.range pr.2).filter (fun k => decide (pr.1 < k))).foldl
      (fun acc k => (acc + utEntryVal A pr.1 k * utEntryVal B k pr.2) % p) 0) % p =
    (((GradedSliceRank.utEntry hp A pr.1 pr.2).val + (GradedSliceRank.utEntry hp B pr.1 pr.2).val) % p +
      (GradedSliceRank.fsum p hp ((List.range pr.2).filter (fun k => decide (pr.1 < k)))
        (fun k => GradedSliceRank.fpMul (GradedSliceRank.utEntry hp A pr.1 k)
                                        (GradedSliceRank.utEntry hp B k pr.2))).val) % p
  rw [h1, h2, hfold, Nat.mod_add_mod]

private theorem bridge_ut3ap {p d n : Nat} (hp : 0 < p) {S : List (Fin n → Fin (dimU d) → Fin p)}
    (h : IsRight3APFreeUT p d n hp S) : GradedSliceRank.IsRight3APFreeUT p d n hp S := by
  intro g h' hg hgh hgh2 l
  have hmul : (fun k => utMul hp (g k) (h' k)) = (fun k => GradedSliceRank.utMul hp (g k) (h' k)) := by
    funext k; exact bridge_utMul hp _ _
  have hmul2 : (fun k => utMul hp (utMul hp (g k) (h' k)) (h' k)) =
      (fun k => GradedSliceRank.utMul hp (GradedSliceRank.utMul hp (g k) (h' k)) (h' k)) := by
    funext k; rw [bridge_utMul hp, bridge_utMul hp]
  exact h g h' hg (hmul.symm ▸ hgh) (hmul2.symm ▸ hgh2) l

/-! ### Discharging ALL 11 Palomar Challenge Theorems (Zero `sorry`) -/

theorem ellenberg_gijswijt_F3_sharp (n : Nat) (A : List (Fin n → Fin 3))
    (hnd : A.Nodup) (hfree : Is3APFreeFp 3 n A) :
    A.length ^ 3 * 1000000 ^ (3 * n) ≤ 27 * 2755105 ^ (3 * n) :=
  GradedSliceRank.ellenberg_gijswijt_F3_sharp n A hnd (bridge_3ap hfree)

theorem ellenberg_gijswijt_F5_sharp (n : Nat) (A : List (Fin n → Fin 5))
    (hnd : A.Nodup) (hfree : Is3APFreeFp 5 n A) :
    A.length ^ 3 * 100000 ^ (3 * n) ≤ 27 * 446158 ^ (3 * n) :=
  GradedSliceRank.ellenberg_gijswijt_F5_sharp n A hnd (bridge_3ap hfree)

theorem ellenberg_gijswijt_F7_sharp (n : Nat) (A : List (Fin n → Fin 7))
    (hnd : A.Nodup) (hfree : Is3APFreeFp 7 n A) :
    A.length ^ 3 * 100000 ^ (3 * n) ≤ 27 * 615621 ^ (3 * n) :=
  GradedSliceRank.ellenberg_gijswijt_F7_sharp n A hnd (bridge_3ap hfree)

theorem ellenberg_gijswijt_universal_saving (p n : Nat) (hp : IsPrimeNat p) (hodd : p % 2 = 1)
    (A : List (Fin n → Fin p)) (hnd : A.Nodup) (hfree : Is3APFreeFp p n A) :
    A.length ^ 3 * ((p - 1) ^ (p - 1) * p ^ (2 * (p - 1))) ^ n ≤ 27 * (p ^ p - (p - 1) ^ p) ^ (3 * n) ∧
    (p ^ p - (p - 1) ^ p) ^ 3 < p ^ 3 * ((p - 1) ^ (p - 1) * p ^ (2 * (p - 1))) :=
  GradedSliceRank.ellenberg_gijswijt_universal_saving p n hp hodd A hnd (bridge_3ap hfree)

theorem torus_reducible_all_dim_exp_decay (d m : Nat) (hm : 0 < m)
    (E : List (Fin d → Fin (3 * m))) (hnd : E.Nodup) (hred : TorusMidpointReducible (3 * m) d E) :
    E.length ^ 3 * 3000000 ^ (3 * d) ≤ 27 * 2755105 ^ (3 * d) * (3 * m) ^ (3 * d) :=
  GradedSliceRank.torus_reducible_all_dim_exp_decay d m hm E hnd hred

theorem unitriangular_U4_F3_beats_sabatini (n : Nat) (S : List (Fin n → Fin (dimU 4) → Fin 3))
    (hnd : S.Nodup) (hfree : IsRight3APFreeUT 3 4 n (by decide) S) :
    S.length ^ 3 * 100 ^ (3 * n) ≤ 27 * 47424 ^ (3 * n) :=
  GradedSliceRank.unitriangular_U4_F3_beats_sabatini n S hnd (bridge_ut3ap (by decide) hfree)

theorem unitriangular_U5_F3_beats_sabatini (n : Nat) (S : List (Fin n → Fin (dimU 5) → Fin 3))
    (hnd : S.Nodup) (hfree : IsRight3APFreeUT 3 5 n (by decide) S) :
    S.length ^ 3 ≤ 27 * 29691 ^ (3 * n) :=
  GradedSliceRank.unitriangular_U5_F3_beats_sabatini n S hnd (bridge_ut3ap (by decide) hfree)

theorem unitriangular_U7_F3_beats_sabatini (n : Nat) (S : List (Fin n → Fin (dimU 7) → Fin 3))
    (hnd : S.Nodup) (hfree : IsRight3APFreeUT 3 7 n (by decide) S) :
    S.length ^ 3 ≤ 27 * 2634515671 ^ (3 * n) :=
  GradedSliceRank.unitriangular_U7_F3_beats_sabatini n S hnd (bridge_ut3ap (by decide) hfree)

theorem unitriangular_U8_F3_beats_sabatini (n : Nat) (S : List (Fin n → Fin (dimU 8) → Fin 3))
    (hnd : S.Nodup) (hfree : IsRight3APFreeUT 3 8 n (by decide) S) :
    S.length ^ 3 ≤ 27 * 3742593812185 ^ (3 * n) :=
  GradedSliceRank.unitriangular_U8_F3_beats_sabatini n S hnd (bridge_ut3ap (by decide) hfree)

theorem unitriangular_U4_F5_palindromic_878066 (n : Nat) (S : List (Fin n → Fin (dimU 4) → Fin 5))
    (hnd : S.Nodup) (hfree : IsRight3APFreeUT 5 4 n (by decide) S) :
    S.length ^ 3 * 100 ^ (3 * n) ≤ 27 * 878066 ^ (3 * n) :=
  GradedSliceRank.unitriangular_U4_F5_palindromic_878066 n S hnd (bridge_ut3ap (by decide) hfree)

theorem unitriangular_U4_F7_palindromic_61399 (n : Nat) (S : List (Fin n → Fin (dimU 4) → Fin 7))
    (hnd : S.Nodup) (hfree : IsRight3APFreeUT 7 4 n (by decide) S) :
    S.length ^ 3 ≤ 27 * 61399 ^ (3 * n) :=
  GradedSliceRank.unitriangular_U4_F7_palindromic_61399 n S hnd (bridge_ut3ap (by decide) hfree)

end GradedSliceRank.Palomar
