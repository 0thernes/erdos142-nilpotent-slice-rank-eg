module

public import GradedSliceRank.FieldFp

@[expose] public section

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

# Constructive Steinitz Exchange and Tao's 3-Tensor Slice-Rank Theorem (Zero Mathlib)

Proves over every prime finite field `𝔽_p` (`IsPrimeNat p`), strictly constructively
(zero `Classical.choice`, zero Mathlib):
  1. `steinitz_dep`: Any `> d` vectors in `𝔽_p^d` admit a nontrivial linear dependence.
  2. `diag_matrix_rank_le`: A diagonal `m × m` matrix with nonzero diagonal entries
     cannot be written as a sum of fewer than `m` rank-1 matrices.
  3. `exists_ker_large_support`: Any linear map `𝔽_p^A → 𝔽_p^r` admits a kernel vector
     of support size at least `|A| - r`.
  4. `tao_slice_rank_diag`: **Tao's Slice-Rank Lemma** — any diagonal 3-tensor on `A³`
     with nonzero diagonal entries has slice rank at least `|A|` (`|A| ≤ r₁ + r₂ + r₃`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GradedSliceRank

/-! ### Helper Lemmas on `List.filter` and `fsum` over `Fin` -/

theorem fsum_finRange_zero {p : Nat} (hp : 0 < p) (f : Fin 0 → Fp p) :
    fsum p hp (List.finRange 0) f = fpZero p hp := rfl

theorem fsum_finRange_succ {p : Nat} (hp : 0 < p) {n : Nat} (f : Fin (n + 1) → Fp p) :
    fsum p hp (List.finRange (n + 1)) f =
      fpAdd (f ⟨0, Nat.zero_lt_succ n⟩) (fsum p hp (List.finRange n) (fun j => f j.succ)) := by
  rw [List.finRange_succ, fsum_cons, fsum_map]
  rfl

theorem fsum_erase {α : Type} [DecidableEq α] (p : Nat) (hp : 0 < p)
    (l : List α) (a : α) (ha : a ∈ l) (f : α → Fp p) :
    fsum p hp l f = fpAdd (f a) (fsum p hp (l.erase a) f) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      simp [List.erase_cons_head, fsum]
    · have hmem' : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | h'
        · exact absurd rfl hxa
        · exact h'
      have hbeq : (x == a) = false := beq_false_of_ne hxa
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, fsum]
      rw [ih hmem', ← fpAdd_assoc, fpAdd_comm (f x) (f a), fpAdd_assoc]

/-- Constructive search for a list element satisfying a decidable predicate. -/
def findFirst {α : Type} (l : List α) (P : α → Bool) : Option α :=
  match l with
  | [] => none
  | x :: xs => if P x then some x else findFirst xs P

theorem findFirst_some {α : Type} {l : List α} {P : α → Bool} {a : α}
    (h : findFirst l P = some a) : a ∈ l ∧ P a = true := by
  induction l with
  | nil => simp [findFirst] at h
  | cons x xs ih =>
    unfold findFirst at h
    by_cases hx : P x = true
    · simp only [hx, ↓reduceIte] at h
      cases h
      exact ⟨List.mem_cons_self .., hx⟩
    · simp only [hx] at h
      obtain ⟨hm, hp⟩ := ih h
      exact ⟨List.mem_cons_of_mem x hm, hp⟩

theorem findFirst_none {α : Type} {l : List α} {P : α → Bool}
    (h : findFirst l P = none) : ∀ x ∈ l, P x = false := by
  induction l with
  | nil => intro _ hx; cases hx
  | cons x xs ih =>
    unfold findFirst at h
    by_cases hx : P x = true
    · simp only [hx, ↓reduceIte] at h; cases h
    · simp only [hx] at h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · cases hpx : P y
        · rfl
        · exact absurd hpx hx
      · exact ih h y hy'

/-! ### 1. Constructive Steinitz Exchange / Linear Dependence Lemma over `𝔽_p` -/

theorem steinitz_dep {α : Type} [DecidableEq α] {p : Nat} (hp : IsPrimeNat p) :
    ∀ (d : Nat) (l : List α), l.Nodup → d < l.length → ∀ (v : α → Fin d → Fp p),
      ∃ c : α → Fp p,
        (∃ x ∈ l, c x ≠ fpZero p (isPrimeNat_pos hp)) ∧
        (∀ x, x ∉ l → c x = fpZero p (isPrimeNat_pos hp)) ∧
        (∀ j : Fin d, fsum p (isPrimeNat_pos hp) l (fun x => fpMul (c x) (v x j)) =
          fpZero p (isPrimeNat_pos hp)) := by
  have hp0 := isPrimeNat_pos hp
  have hp1 := isPrimeNat_gt_one hp
  intro d
  induction d with
  | zero =>
    intro l _ hlen _
    cases l with
    | nil => simp at hlen
    | cons x₀ xs =>
      refine ⟨fun x => if x = x₀ then fpOne p hp1 else fpZero p hp0, ?_, ?_, ?_⟩
      · refine ⟨x₀, List.mem_cons_self .., ?_⟩
        simp [fpOne_ne_zero hp1]
      · intro x hx
        have hne : x ≠ x₀ := fun h => hx (h ▸ List.mem_cons_self ..)
        simp [hne]
      · intro j; exact Fin.elim0 j
  | succ d ih =>
    intro l hnd hlen v
    let j0 : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩
    cases hf : findFirst l (fun x => (v x j0).val != 0) with
    | none =>
      -- All vectors have coordinate 0 equal to 0; drop coordinate 0 and apply IH
      have hall0 : ∀ x ∈ l, v x j0 = fpZero p hp0 := by
        intro x hx
        have hfl := findFirst_none hf x hx
        simp only [bne_eq_false_iff_eq] at hfl
        exact Fin.ext hfl
      obtain ⟨c, hnz, hsupp, hsum⟩ :=
        ih l hnd (by omega) (fun x j => v x j.succ)
      refine ⟨c, hnz, hsupp, ?_⟩
      intro j
      cases j using Fin.cases with
      | zero =>
        change fsum p hp0 l (fun x => fpMul (c x) (v x j0)) = fpZero p hp0
        rw [fsum_congr (fun x hx => by rw [hall0 x hx, fpMul_zero hp0])]
        exact fsum_zero p hp0 l
      | succ j' =>
        exact hsum j'
    | some p₀ =>
      obtain ⟨hp₀_mem, hp₀_nz_b⟩ := findFirst_some hf
      have hp₀_nz : v p₀ j0 ≠ fpZero p hp0 := by
        intro h0
        have hv0 : (v p₀ j0).val = 0 := congrArg Fin.val h0
        simp [hv0] at hp₀_nz_b
      let inv0 : Fp p := fpInv p hp0 (v p₀ j0)
      have hinv0 : fpMul inv0 (v p₀ j0) = fpOne p hp1 := fpInv_mul_cancel hp hp₀_nz
      let l' : List α := l.erase p₀
      have hnd' : l'.Nodup := hnd.erase p₀
      have hlen' : d < l'.length := by
        have heq : l'.length = l.length - 1 := List.length_erase_of_mem hp₀_mem
        omega
      -- Eliminated vectors on l'
      let w : α → Fin d → Fp p := fun x j =>
        fpSub (v x j.succ) (fpMul (fpMul (v x j0) inv0) (v p₀ j.succ))
      obtain ⟨c', ⟨x₁, hx₁_mem, hx₁_nz⟩, hsupp', hsum'⟩ := ih l' hnd' hlen' w
      have hx₁_ne : x₁ ≠ p₀ := fun h => by
        subst h
        exact List.Nodup.not_mem_erase hnd hx₁_mem
      have hx₁_l : x₁ ∈ l := List.mem_of_mem_erase hx₁_mem
      -- Define c(p₀) so coordinate 0 cancels, and c(x) = c'(x) for x ≠ p₀
      let S0 : Fp p := fsum p hp0 l' (fun x => fpMul (c' x) (v x j0))
      let c0 : Fp p := fpNeg (fpMul S0 inv0)
      let c : α → Fp p := fun x => if x = p₀ then c0 else c' x
      have hc_l' : ∀ x ∈ l', c x = c' x := by
        intro x hx
        have hne : x ≠ p₀ := fun h => by
          subst h; exact List.Nodup.not_mem_erase hnd hx
        simp [c, hne]
      refine ⟨c, ?_, ?_, ?_⟩
      · refine ⟨x₁, hx₁_l, ?_⟩
        rw [hc_l' x₁ hx₁_mem]
        exact hx₁_nz
      · intro x hx
        have hne : x ≠ p₀ := fun h => hx (h ▸ hp₀_mem)
        have hnotl' : x ∉ l' := fun h => hx (List.mem_of_mem_erase h)
        simp [c, hne, hsupp' x hnotl']
      · intro j
        rw [fsum_erase p hp0 l p₀ hp₀_mem]
        have hcp₀ : c p₀ = c0 := by simp [c]
        rw [hcp₀]
        have hrest : fsum p hp0 l' (fun x => fpMul (c x) (v x j)) =
            fsum p hp0 l' (fun x => fpMul (c' x) (v x j)) :=
          fsum_congr (fun x hx => by rw [hc_l' x hx])
        rw [hrest]
        cases j using Fin.cases with
        | zero =>
          change fpAdd (fpMul c0 (v p₀ j0)) S0 = fpZero p hp0
          dsimp [c0]
          rw [fpNeg_mul hp0, fpMul_assoc, hinv0, fpMul_one hp1, fpNeg_add hp0]
        | succ j' =>
          -- c0 * v(p₀, j'.succ) + ∑_{l'} c'(x) * v(x, j'.succ)
          -- = ∑_{l'} c'(x) * (v(x, j'.succ) - v(x, j0) * inv0 * v(p₀, j'.succ)) = 0
          have hterm : fpMul c0 (v p₀ j'.succ) =
              fsum p hp0 l' (fun x => fpNeg (fpMul (c' x) (fpMul (fpMul (v x j0) inv0) (v p₀ j'.succ)))) := by
            dsimp [c0, S0]
            rw [fpNeg_mul hp0, fpMul_assoc, fsum_mul_right]
            have hneg_sum : ∀ (L : List α) (g : α → Fp p),
                fpNeg (fsum p hp0 L g) = fsum p hp0 L (fun x => fpNeg (g x)) := by
              intro L g
              have h1 : fpNeg (fsum p hp0 L g) = fpMul (fpNeg (fpOne p hp1)) (fsum p hp0 L g) := by
                rw [fpNeg_mul hp0, fpOne_mul hp1]
              rw [h1, fsum_mul_left]
              exact fsum_congr (fun x _ => by rw [fpNeg_mul hp0, fpOne_mul hp1])
            rw [hneg_sum]
            exact fsum_congr (fun x _ => by rw [fpMul_assoc, fpMul_assoc])
          rw [hterm, fpAdd_comm, ← fsum_add]
          have hcongr : fsum p hp0 l' (fun x =>
              fpAdd (fpMul (c' x) (v x j'.succ))
                (fpNeg (fpMul (c' x) (fpMul (fpMul (v x j0) inv0) (v p₀ j'.succ))))) =
              fsum p hp0 l' (fun x => fpMul (c' x) (w x j')) := by
            apply fsum_congr
            intro x _
            dsimp [w]
            rw [fpSub, fpMul_add, fpMul_neg hp0]
          rw [hcongr]
          exact hsum' j'

/-! ### 2. Diagonal Matrix Rank Lower Bound -/

/-- A diagonal `|S| × |S|` matrix with nonzero diagonal cannot be a sum of `< |S|` rank-1 matrices. -/
theorem diag_matrix_rank_le {α : Type} [DecidableEq α] {p : Nat} (hp : IsPrimeNat p)
    (S : List α) (hnd : S.Nodup) (M : α → α → Fp p)
    (hdiag_nz : ∀ a ∈ S, M a a ≠ fpZero p (isPrimeNat_pos hp))
    (hdiag_z : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → M a b = fpZero p (isPrimeNat_pos hp))
    (r : Nat) (u w : Fin r → α → Fp p)
    (hdecomp : ∀ a ∈ S, ∀ b ∈ S,
      M a b = fsum p (isPrimeNat_pos hp) (List.finRange r) (fun t => fpMul (u t a) (w t b))) :
    S.length ≤ r := by
  have hp0 := isPrimeNat_pos hp
  by_cases hle : S.length ≤ r
  · exact hle
  · exfalso
    have hlt : r < S.length := by omega
    obtain ⟨c, ⟨a₀, ha₀_mem, ha₀_nz⟩, _, hker⟩ :=
      steinitz_dep hp r S hnd hlt (fun a t => u t a)
    -- Compute ∑_{a ∈ S} c(a) * M(a, a₀) in two ways
    have h1 : fsum p hp0 S (fun a => fpMul (c a) (M a a₀)) = fpMul (c a₀) (M a₀ a₀) := by
      apply fsum_eq_single p hp0 S a₀ _ hnd ha₀_mem
      intro a ha hne
      rw [hdiag_z a ha a₀ ha₀_mem hne, fpMul_zero hp0]
    have h2 : fsum p hp0 S (fun a => fpMul (c a) (M a a₀)) = fpZero p hp0 := by
      rw [fsum_congr (fun a ha => by rw [hdecomp a ha a₀ ha₀_mem, fsum_mul_left])]
      rw [fsum_swap]
      rw [fsum_congr (fun t _ => by
        have hrew : fsum p hp0 S (fun a => fpMul (c a) (fpMul (u t a) (w t a₀))) =
            fpMul (fsum p hp0 S (fun a => fpMul (c a) (u t a))) (w t a₀) := by
          rw [fsum_mul_right]
          exact fsum_congr (fun a _ => (fpMul_assoc (c a) (u t a) (w t a₀)).symm)
        rw [hrew, hker t, fpZero_mul hp0])]
      exact fsum_zero p hp0 (List.finRange r)
    rw [h1] at h2
    rcases fpMul_eq_zero hp h2 with hc0 | hM0
    · exact ha₀_nz hc0
    · exact hdiag_nz a₀ ha₀_mem hM0

/-! ### 3. Constructive Maximal-Support Kernel Vector -/

private theorem length_filter_le_of_imp {α : Type} (l : List α) (P Q : α → Bool)
    (himp : ∀ x ∈ l, P x = true → Q x = true) :
    (l.filter P).length ≤ (l.filter Q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => himp y (List.mem_cons_of_mem x hy))
    simp only [List.filter_cons]
    cases hpx : P x
    · cases hqx : Q x <;> simp <;> omega
    · have hqx : Q x = true := himp x (List.mem_cons_self ..) hpx
      simp [hqx]
      omega

private theorem length_filter_lt_of_witness {α : Type} (l : List α) (P Q : α → Bool)
    (himp : ∀ x ∈ l, P x = true → Q x = true)
    (z : α) (hz_mem : z ∈ l) (hzP : P z = false) (hzQ : Q z = true) :
    (l.filter P).length < (l.filter Q).length := by
  induction l with
  | nil => cases hz_mem
  | cons x xs ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hz_mem with rfl | hz'
    · simp only [hzP, hzQ, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hle := length_filter_le_of_imp xs P Q (fun y hy => himp y (List.mem_cons_of_mem z hy))
      omega
    · have hlt := ih (fun y hy => himp y (List.mem_cons_of_mem x hy)) hz'
      cases hpx : P x
      · cases hqx : Q x <;> simp <;> omega
      · have hqx : Q x = true := himp x (List.mem_cons_self ..) hpx
        simp [hqx]
        omega

/-- Every linear map `𝔽_p^A → 𝔽_p^r` admits a kernel vector supported on at least `|A| - r` sites. -/
theorem exists_ker_large_support {α : Type} [DecidableEq α] {p : Nat} (hp : IsPrimeNat p)
    (A : List α) (hnd : A.Nodup) (r : Nat) (v : α → Fin r → Fp p) :
    ∃ c : α → Fp p,
      (∀ t : Fin r, fsum p (isPrimeNat_pos hp) A (fun a => fpMul (c a) (v a t)) =
        fpZero p (isPrimeNat_pos hp)) ∧
      A.length ≤ (A.filter (fun a => (c a).val != 0)).length + r := by
  have hp0 := isPrimeNat_pos hp
  -- Auxiliary lemma by induction on `budget = A.length - |supp(c)|`
  have haux : ∀ (budget : Nat) (c : α → Fp p),
      (∀ t : Fin r, fsum p hp0 A (fun a => fpMul (c a) (v a t)) = fpZero p hp0) →
      A.length - (A.filter (fun a => (c a).val != 0)).length ≤ budget →
      ∃ c' : α → Fp p,
        (∀ t : Fin r, fsum p hp0 A (fun a => fpMul (c' a) (v a t)) = fpZero p hp0) ∧
        A.length ≤ (A.filter (fun a => (c' a).val != 0)).length + r := by
    intro budget
    induction budget with
    | zero =>
      intro c hker hbud
      refine ⟨c, hker, ?_⟩
      omega
    | succ b ih =>
      intro c hker hbud
      by_cases hdone : A.length ≤ (A.filter (fun a => (c a).val != 0)).length + r
      · exact ⟨c, hker, hdone⟩
      · -- Complement Z = {a ∈ A : c a = 0} has length > r
        let Z := A.filter (fun a => (c a).val == 0)
        have hpart : (A.filter (fun a => (c a).val != 0)).length + Z.length = A.length := by
          have h := length_filter_add_not A (fun a => (c a).val != 0)
          have hZeq : A.filter (fun a => !((c a).val != 0)) = Z := by
            congr 1; funext a; simp [bne]
          rw [hZeq] at h
          exact h
        have hZlen : r < Z.length := by omega
        have hZnd : Z.Nodup := hnd.filter _
        obtain ⟨c1, ⟨z₀, hz₀_mem, hz₀_nz⟩, hc1_supp, hc1_ker⟩ :=
          steinitz_dep hp r Z hZnd hZlen v
        let cNew : α → Fp p := fun a => fpAdd (c a) (c1 a)
        have hker_new : ∀ t : Fin r,
            fsum p hp0 A (fun a => fpMul (cNew a) (v a t)) = fpZero p hp0 := by
          intro t
          have hsplit : fsum p hp0 A (fun a => fpMul (cNew a) (v a t)) =
              fpAdd (fsum p hp0 A (fun a => fpMul (c a) (v a t)))
                    (fsum p hp0 A (fun a => fpMul (c1 a) (v a t))) := by
            rw [← fsum_add]
            exact fsum_congr (fun a _ => by dsimp [cNew]; rw [fpAdd_mul])
          rw [hsplit, hker t, fpZero_add hp0]
          -- Show ∑_{a ∈ A} c1(a)*v(a,t) = ∑_{a ∈ Z} c1(a)*v(a,t) = 0
          have hfilter_sum : ∀ (L : List α) (P : α → Bool) (g : α → Fp p),
              (∀ x ∈ L, P x = false → g x = fpZero p hp0) →
              fsum p hp0 L g = fsum p hp0 (L.filter P) g := by
            intro L P g hgz
            induction L with
            | nil => rfl
            | cons x xs ihL =>
              simp only [List.filter_cons, fsum]
              cases hpx : P x
              · simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hgz x (List.mem_cons_self ..) hpx, fpZero_add hp0]
                exact ihL (fun y hy => hgz y (List.mem_cons_of_mem x hy))
              · simp only [↓reduceIte, fsum]
                congr 1
                exact ihL (fun y hy => hgz y (List.mem_cons_of_mem x hy))
          rw [hfilter_sum A (fun a => (c a).val == 0) (fun a => fpMul (c1 a) (v a t))]
          · exact hc1_ker t
          · intro x hx hPx
            have hx_notZ : x ∉ Z := by
              intro hmem
              have htrue := (List.mem_filter.mp hmem).2
              rw [hPx] at htrue; cases htrue
            rw [hc1_supp x hx_notZ, fpZero_mul hp0]
        -- Support strictly grows: old support ⊆ new support and z₀ ∈ new support \ old support
        have himp : ∀ a ∈ A, ((c a).val != 0) = true → ((cNew a).val != 0) = true := by
          intro a ha hca
          have ha_notZ : a ∉ Z := by
            intro hmem
            have h0 := (List.mem_filter.mp hmem).2
            simp only [beq_iff_eq] at h0
            simp [h0] at hca
          have hc1_0 : c1 a = fpZero p hp0 := hc1_supp a ha_notZ
          have hcn : cNew a = c a := by dsimp [cNew]; rw [hc1_0, fpAdd_zero hp0]
          rw [hcn]; exact hca
        have hz₀_A : z₀ ∈ A := (List.mem_filter.mp hz₀_mem).1
        have hz₀_old0 : (c z₀).val = 0 := beq_iff_eq.mp (List.mem_filter.mp hz₀_mem).2
        have hz₀_P : ((c z₀).val != 0) = false := by simp [hz₀_old0]
        have hz₀_Q : ((cNew z₀).val != 0) = true := by
          have hc_eq : c z₀ = fpZero p hp0 := Fin.ext hz₀_old0
          have hcn : cNew z₀ = c1 z₀ := by dsimp [cNew]; rw [hc_eq, fpZero_add hp0]
          rw [hcn]
          simp only [bne_iff_ne, ne_eq]
          intro h0; exact hz₀_nz (Fin.ext h0)
        have hlt_supp : (A.filter (fun a => (c a).val != 0)).length <
            (A.filter (fun a => (cNew a).val != 0)).length :=
          length_filter_lt_of_witness A _ _ himp z₀ hz₀_A hz₀_P hz₀_Q
        exact ih cNew hker_new (by omega)
  exact haux A.length (fun _ => fpZero p hp0)
    (fun t => by
      rw [fsum_congr (fun a _ => fpZero_mul hp0 (v a t))]
      exact fsum_zero p hp0 A)
    (by omega)

/-! ### 4. Tao's 3-Tensor Slice-Rank Theorem -/

/-- **Tao's Slice-Rank Lemma (2016) over any prime field `𝔽_p` (Zero Mathlib, Zero `Classical.choice`):**
    If a 3-tensor `T : α → α → α → 𝔽_p` is diagonal with nonzero diagonal on a duplicate-free
    list `A`, and `T` decomposes as a sum of `r₁ + r₂ + r₃` rank-1 slices along the three modes,
    then `A.length ≤ r₁ + r₂ + r₃`. -/
theorem tao_slice_rank_diag {α : Type} [DecidableEq α] {p : Nat} (hp : IsPrimeNat p)
    (A : List α) (hnd : A.Nodup) (T : α → α → α → Fp p)
    (hdiag_nz : ∀ a ∈ A, T a a a ≠ fpZero p (isPrimeNat_pos hp))
    (hdiag_z : ∀ a ∈ A, ∀ b ∈ A, ∀ d ∈ A, ¬(a = b ∧ b = d) → T a b d = fpZero p (isPrimeNat_pos hp))
    (r₁ r₂ r₃ : Nat)
    (f₁ : Fin r₁ → α → Fp p) (g₁ : Fin r₁ → α → α → Fp p)
    (f₂ : Fin r₂ → α → Fp p) (g₂ : Fin r₂ → α → α → Fp p)
    (f₃ : Fin r₃ → α → Fp p) (g₃ : Fin r₃ → α → α → Fp p)
    (hdecomp : ∀ a ∈ A, ∀ b ∈ A, ∀ d ∈ A,
      T a b d =
        fpAdd (fsum p (isPrimeNat_pos hp) (List.finRange r₁) (fun i => fpMul (f₁ i a) (g₁ i b d)))
        (fpAdd (fsum p (isPrimeNat_pos hp) (List.finRange r₂) (fun j => fpMul (f₂ j b) (g₂ j a d)))
               (fsum p (isPrimeNat_pos hp) (List.finRange r₃) (fun k => fpMul (f₃ k d) (g₃ k a b))))) :
    A.length ≤ r₁ + r₂ + r₃ := by
  have hp0 := isPrimeNat_pos hp
  obtain ⟨c, hker, hsupp_len⟩ :=
    exists_ker_large_support hp A hnd r₁ (fun a i => f₁ i a)
  let S : List α := A.filter (fun a => (c a).val != 0)
  have hSnd : S.Nodup := hnd.filter _
  -- Contract mode 1 with `c`: M b d = ∑_{a ∈ A} c(a) * T(a, b, d)
  let M : α → α → Fp p := fun b d => fsum p hp0 A (fun a => fpMul (c a) (T a b d))
  -- M is diagonal and nonzero on S
  have hM_nz : ∀ b ∈ S, M b b ≠ fpZero p hp0 := by
    intro b hb
    have hbA : b ∈ A := (List.mem_filter.mp hb).1
    have hcb : c b ≠ fpZero p hp0 := by
      intro h0
      have hb_b := (List.mem_filter.mp hb).2
      have hv0 : (c b).val = 0 := congrArg Fin.val h0
      simp [hv0] at hb_b
    have hMbb : M b b = fpMul (c b) (T b b b) := by
      dsimp [M]
      apply fsum_eq_single p hp0 A b _ hnd hbA
      intro a ha hne
      rw [hdiag_z a ha b hbA b hbA (fun h => hne h.1), fpMul_zero hp0]
    rw [hMbb]
    intro h0
    rcases fpMul_eq_zero hp h0 with hc0 | hT0
    · exact hcb hc0
    · exact hdiag_nz b hbA hT0
  have hM_z : ∀ b ∈ S, ∀ d ∈ S, b ≠ d → M b d = fpZero p hp0 := by
    intro b hb d hd hne
    have hbA : b ∈ A := (List.mem_filter.mp hb).1
    have hdA : d ∈ A := (List.mem_filter.mp hd).1
    dsimp [M]
    rw [fsum_congr (fun a ha => by
      rw [hdiag_z a ha b hbA d hdA (fun h => hne h.2), fpMul_zero hp0])]
    exact fsum_zero p hp0 A
  -- Contracted mode-2 and mode-3 slices give an (r₂ + r₃)-term rank-1 decomposition of M
  let u : Fin (r₂ + r₃) → α → Fp p := fun idx b =>
    if h : idx.val < r₂ then f₂ ⟨idx.val, h⟩ b
    else fsum p hp0 A (fun a => fpMul (c a) (g₃ ⟨idx.val - r₂, by omega⟩ a b))
  let w : Fin (r₂ + r₃) → α → Fp p := fun idx d =>
    if h : idx.val < r₂ then fsum p hp0 A (fun a => fpMul (c a) (g₂ ⟨idx.val, h⟩ a d))
    else f₃ ⟨idx.val - r₂, by omega⟩ d
  -- Helper: split fsum over Fin (r₂ + r₃)
  have hsplit_fin : ∀ (F : Fin (r₂ + r₃) → Fp p),
      fsum p hp0 (List.finRange (r₂ + r₃)) F =
      fpAdd (fsum p hp0 (List.finRange r₂) (fun j => F ⟨j.val, by omega⟩))
            (fsum p hp0 (List.finRange r₃) (fun k => F ⟨r₂ + k.val, by omega⟩)) := by
    intro F
    have hmap_eq : List.finRange (r₂ + r₃) =
        (List.finRange r₂).map (fun j : Fin r₂ => (⟨j.val, by omega⟩ : Fin (r₂ + r₃))) ++
        (List.finRange r₃).map (fun k : Fin r₃ => (⟨r₂ + k.val, by omega⟩ : Fin (r₂ + r₃))) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        apply Fin.ext
        by_cases h : i < r₂
        · simp [List.getElem_append_left, h]
        · have hge : r₂ ≤ i := by omega
          simp [List.getElem_append_right, hge]
    rw [hmap_eq, fsum_append, fsum_map, fsum_map]
  have hM_decomp : ∀ b ∈ S, ∀ d ∈ S,
      M b d = fsum p hp0 (List.finRange (r₂ + r₃)) (fun t => fpMul (u t b) (w t d)) := by
    intro b hb d hd
    have hbA : b ∈ A := (List.mem_filter.mp hb).1
    have hdA : d ∈ A := (List.mem_filter.mp hd).1
    dsimp [M]
    rw [fsum_congr (fun a ha => by
      rw [hdecomp a ha b hbA d hdA, fpMul_add, fpMul_add])]
    rw [fsum_add, fsum_add]
    -- Term 1 vanishes because c ∈ ker(f₁)
    have ht1 : fsum p hp0 A (fun a => fpMul (c a)
        (fsum p hp0 (List.finRange r₁) (fun i => fpMul (f₁ i a) (g₁ i b d)))) = fpZero p hp0 := by
      rw [fsum_congr (fun a _ => fsum_mul_left p hp0 (c a) _ _)]
      rw [fsum_swap]
      rw [fsum_congr (fun i _ => by
        have hrew : fsum p hp0 A (fun a => fpMul (c a) (fpMul (f₁ i a) (g₁ i b d))) =
            fpMul (fsum p hp0 A (fun a => fpMul (c a) (f₁ i a))) (g₁ i b d) := by
          rw [fsum_mul_right]
          exact fsum_congr (fun a _ => (fpMul_assoc (c a) (f₁ i a) (g₁ i b d)).symm)
        rw [hrew, hker i, fpZero_mul hp0])]
      exact fsum_zero p hp0 (List.finRange r₁)
    -- Term 2 equals ∑_{j : Fin r₂} f₂ j b * (∑_a c a * g₂ j a d)
    have ht2 : fsum p hp0 A (fun a => fpMul (c a)
        (fsum p hp0 (List.finRange r₂) (fun j => fpMul (f₂ j b) (g₂ j a d)))) =
        fsum p hp0 (List.finRange r₂) (fun j =>
          fpMul (f₂ j b) (fsum p hp0 A (fun a => fpMul (c a) (g₂ j a d)))) := by
      rw [fsum_congr (fun a _ => fsum_mul_left p hp0 (c a) _ _)]
      rw [fsum_swap]
      apply fsum_congr
      intro j _
      rw [fsum_mul_left]
      exact fsum_congr (fun a _ => by
        rw [← fpMul_assoc, fpMul_comm (c a) (f₂ j b), fpMul_assoc])
    -- Term 3 equals ∑_{k : Fin r₃} (∑_a c a * g₃ k a b) * f₃ k d
    have ht3 : fsum p hp0 A (fun a => fpMul (c a)
        (fsum p hp0 (List.finRange r₃) (fun k => fpMul (f₃ k d) (g₃ k a b)))) =
        fsum p hp0 (List.finRange r₃) (fun k =>
          fpMul (fsum p hp0 A (fun a => fpMul (c a) (g₃ k a b))) (f₃ k d)) := by
      rw [fsum_congr (fun a _ => fsum_mul_left p hp0 (c a) _ _)]
      rw [fsum_swap]
      apply fsum_congr
      intro k _
      rw [fsum_mul_right]
      exact fsum_congr (fun a _ => by
        rw [fpMul_comm (f₃ k d) (g₃ k a b), ← fpMul_assoc])
    rw [ht1, fpZero_add hp0, ht2, ht3, hsplit_fin]
    congr 1
    · apply fsum_congr
      intro j _
      have hj : j.val < r₂ := j.isLt
      simp [u, w, hj]
    · apply fsum_congr
      intro k _
      have hnk : ¬(r₂ + k.val < r₂) := by omega
      have hsub : r₂ + k.val - r₂ = k.val := by omega
      simp [u, w, hnk, hsub]
  have hS_le : S.length ≤ r₂ + r₃ :=
    diag_matrix_rank_le hp S hSnd M hM_nz hM_z (r₂ + r₃) u w hM_decomp
  have hS_eq : S.length = (A.filter (fun a => (c a).val != 0)).length := rfl
  omega

end GradedSliceRank
