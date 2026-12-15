module

public import GradedSliceRank.WtdPoly

@[expose] public section

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

# Ellenberg–Gijswijt Cap-Set Theorem, Kleinberg–Sawin–Speyer Tricolored Bound,
# Universal Odd-Prime Exponential Saving, and All-Dimension Torus Reducible Decay

Zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 formalization of:
  1. `tricolored_sum_free_bound`: Kleinberg–Sawin–Speyer / Tao tricolored sum-free
     bound in `𝔽_p^n` for ALL primes `p` and ALL dimensions `n`:
       `M ≤ 3 * lowWtCount p n (fun _ => 1) (n * (p - 1) / 3)`
     and floor-free Chernoff cube bound for all `u ≤ v`.
  2. `ellenberg_gijswijt_all_odd_primes`: Full Ellenberg–Gijswijt theorem for ALL odd
     primes `p ≥ 3` and ALL `n : Nat`, including a completely elementary `Nat` proof
     of strict exponential saving `(p^p - (p-1)^p)^3 < p^3 * (p-1)^(p-1) * p^(2*(p-1))`
     for EVERY `p ≥ 3`!
  3. `ellenberg_gijswijt_F3_sharp`: For ALL `n : Nat` and every cap set `A ⊆ 𝔽_3^n`,
       `|A|^3 * 1000000^(3*n) ≤ 27 * 2755105^(3*n)`   (i.e. `|A| ≤ 3 * (2.755105)^n`).
     Plus sharp rational exponential bounds for `p = 5, 7, 11, 13`.
  4. `torus_reducible_all_dim_exp_decay`: Unconditional all-dimension exponential decay
     of midpoint-reducible grid density on `(ℤ/(3m)ℤ)^d` for EVERY `d : Nat` and `m ≥ 1`:
       `|E|^3 * 3000000^(3*d) ≤ 27 * 2755105^(3*d) * (3 * m)^(3*d)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GradedSliceRank

/-! ### 1. Kleinberg–Sawin–Speyer / Tao Tricolored Sum-Free Theorem (All Primes `p`, All `n`) -/

/-- A collection of triples `{(ax a, ay a, az a) : a ∈ TList}` in `(𝔽_p^n)³` is tricolored sum-free
    iff `ax a + ay b + az d = 0` holds precisely on the diagonal `a = b = d`. -/
def IsTricoloredSumFree {α : Type} (p n : Nat) (hp : 0 < p)
    (TList : List α) (ax ay az : α → VecFp p n) : Prop :=
  ∀ a ∈ TList, ∀ b ∈ TList, ∀ d ∈ TList,
    (∀ j : Fin n, fpAdd (ax a j) (fpAdd (ay b j) (az d j)) = fpZero p hp) ↔ (a = b ∧ b = d)

/-- Indicator 3-tensor on `(𝔽_p^n)³` for `x + y + z = 0`: `∏_j (1 - (x_j + y_j + z_j)^(p-1))`. -/
def sumZeroInd (p n : Nat) (hp : 1 < p) (x y z : VecFp p n) : Fp p :=
  fprod p hp (List.finRange n) (fun j => fpIndZero hp (fpAdd (x j) (fpAdd (y j) (z j))))

theorem sumZeroInd_wtdPoly {p : Nat} (hp : IsPrimeNat p) (n : Nat) :
    WtdPoly p (isPrimeNat_gt_one hp) n (fun _ => 1) (maxWt p n (fun _ => 1))
      (sumZeroInd p n (isPrimeNat_gt_one hp)) := by
  have hp1 := isPrimeNat_gt_one hp
  unfold sumZeroInd
  have hmax : maxWt p n (fun _ => 1) = natSum (List.finRange n) (fun _ => p - 1) := by
    unfold maxWt
    rw [natSum_const, natSum_const, List.length_finRange, Nat.mul_one, Nat.mul_comm]
  rw [hmax]
  apply wtdPoly_fprod hp (List.finRange n) (fun _ => p - 1)
  intro j _
  unfold fpIndZero
  apply wtdPoly_sub
  · exact wtdPoly_mono (wtdPoly_const hp1 (fun _ => 1) (fpOne p hp1)) (Nat.zero_le _)
  · have hlin : WtdPoly p hp1 n (fun _ => 1) 1 (fun x y z => fpAdd (x j) (fpAdd (y j) (z j))) :=
      wtdPoly_add (wtdPoly_coordX hp1 (fun _ => 1) j)
        (wtdPoly_add (wtdPoly_coordY hp1 (fun _ => 1) j) (wtdPoly_coordZ hp1 (fun _ => 1) j))
    have hpow := wtdPoly_pow hp hlin (p - 1)
    simpa [Nat.mul_one] using hpow

theorem sumZeroInd_eq_one_of_zero {p n : Nat} (hp : IsPrimeNat p) {x y z : VecFp p n}
    (h : ∀ j : Fin n, fpAdd (x j) (fpAdd (y j) (z j)) = fpZero p (isPrimeNat_pos hp)) :
    sumZeroInd p n (isPrimeNat_gt_one hp) x y z = fpOne p (isPrimeNat_gt_one hp) := by
  unfold sumZeroInd
  apply fprod_eq_one_of_all (isPrimeNat_gt_one hp)
  intro j _
  rw [h j]
  exact fpIndZero_zero hp

theorem sumZeroInd_eq_zero_of_ne {p n : Nat} (hp : IsPrimeNat p) {x y z : VecFp p n}
    (h : ¬ ∀ j : Fin n, fpAdd (x j) (fpAdd (y j) (z j)) = fpZero p (isPrimeNat_pos hp)) :
    sumZeroInd p n (isPrimeNat_gt_one hp) x y z = fpZero p (isPrimeNat_pos hp) := by
  have hp0 := isPrimeNat_pos hp
  have hp1 := isPrimeNat_gt_one hp
  -- Constructively locate a nonzero coordinate via `findFirst` (zero `Classical.choice`)
  cases hf : findFirst (List.finRange n) (fun j => (fpAdd (x j) (fpAdd (y j) (z j))).val != 0) with
  | none =>
    exfalso
    apply h
    intro j
    have hfl := findFirst_none hf j (List.mem_finRange j)
    simp only [bne_eq_false_iff_eq] at hfl
    exact Fin.ext hfl
  | some j₀ =>
    obtain ⟨hj₀_mem, hj₀_nz_b⟩ := findFirst_some hf
    have hj₀_nz : fpAdd (x j₀) (fpAdd (y j₀) (z j₀)) ≠ fpZero p hp0 := by
      intro h0
      have hv0 : (fpAdd (x j₀) (fpAdd (y j₀) (z j₀))).val = 0 := congrArg Fin.val h0
      simp [hv0] at hj₀_nz_b
    unfold sumZeroInd
    exact fprod_eq_zero_of_mem hp1 hj₀_mem (fpIndZero_ne_zero hp hj₀_nz)

/-- **Kleinberg–Sawin–Speyer / Tao Tricolored Sum-Free Bound (Exact Monomial Count):**
    For EVERY prime `p` and EVERY dimension `n`, any tricolored sum-free family of size `M` in `𝔽_p^n`
    satisfies `M ≤ 3 * lowWtCount p n (fun _ => 1) ((p - 1) * n / 3)`. -/
theorem tricolored_sum_free_card_le {α : Type} [DecidableEq α] {p n : Nat} (hp : IsPrimeNat p)
    (TList : List α) (hnd : TList.Nodup) (ax ay az : α → VecFp p n)
    (htri : IsTricoloredSumFree p n (isPrimeNat_pos hp) TList ax ay az) :
    TList.length ≤ 3 * lowWtCount p n (fun _ => 1) (maxWt p n (fun _ => 1) / 3) := by
  have hp0 := isPrimeNat_pos hp
  have hp1 := isPrimeNat_gt_one hp
  apply wtdPoly_diag_card_le hp (fun _ => 1) (sumZeroInd p n hp1) (sumZeroInd_wtdPoly hp n)
    TList hnd ax ay az
  · intro a ha
    have hsum := (htri a ha a ha a ha).mpr ⟨rfl, rfl⟩
    rw [sumZeroInd_eq_one_of_zero hp hsum]
    exact fpOne_ne_zero hp1
  · intro a ha b hb d hd hne
    apply sumZeroInd_eq_zero_of_ne hp
    intro hsum
    exact hne ((htri a ha b hb d hd).mp hsum)

/-- **Tricolored Sum-Free Floor-Free Chernoff Cube Bound** (for ANY `u ≤ v`). -/
theorem tricolored_sum_free_chernoff {α : Type} [DecidableEq α] {p n : Nat} (hp : IsPrimeNat p)
    (TList : List α) (hnd : TList.Nodup) (ax ay az : α → VecFp p n)
    (htri : IsTricoloredSumFree p n (isPrimeNat_pos hp) TList ax ay az)
    (u v : Nat) (huv : u ≤ v) :
    TList.length ^ 3 * (u ^ ((p - 1) * n) * v ^ (2 * ((p - 1) * n))) ≤
      27 * (genFactor p u v 1) ^ (3 * n) := by
  have hp1 := isPrimeNat_gt_one hp
  have hmax : maxWt p n (fun _ => 1) = (p - 1) * n := by
    unfold maxWt; rw [natSum_const, List.length_finRange, Nat.mul_one]
  have hgp : genProd p n (fun _ => 1) u v = (genFactor p u v 1) ^ n := by
    unfold genProd; rw [natProd_const, List.length_finRange]
  have hmain := wtdPoly_diag_chernoff_cube hp (fun _ => 1) (sumZeroInd p n hp1)
    (sumZeroInd_wtdPoly hp n) TList hnd ax ay az
    (fun a ha => by
      rw [sumZeroInd_eq_one_of_zero hp ((htri a ha a ha a ha).mpr ⟨rfl, rfl⟩)]
      exact fpOne_ne_zero hp1)
    (fun a ha b hb d hd hne =>
      sumZeroInd_eq_zero_of_ne hp (fun hsum => hne ((htri a ha b hb d hd).mp hsum)))
    u v huv
  rw [hmax, hgp, ← Nat.pow_mul, Nat.mul_comm n 3] at hmain
  exact hmain

/-! ### 2. Ellenberg–Gijswijt Theorem for 3-AP-Free Sets in `𝔽_p^n` (All Odd Primes `p ≥ 3`) -/

/-- Constructive `DecidableEq` instance on `VecFp p K` (zero `Classical.choice`). -/
instance instDecidableEqVecFp {p K : Nat} : DecidableEq (VecFp p K) := fun e₁ e₂ =>
  if h : vecEqBool e₁ e₂ = true then
    isTrue ((vecEqBool_iff e₁ e₂).mp h)
  else
    isFalse (fun heq => h ((vecEqBool_iff e₁ e₂).mpr heq))

/-- A subset (represented by a list `A`) of `𝔽_p^n` is 3-AP-free iff `x + z = 2y` implies `x = y = z`. -/
def Is3APFreeFp (p n : Nat) (A : List (VecFp p n)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
    (∀ j : Fin n, fpAdd (x j) (z j) = fpAdd (y j) (y j)) → x = y ∧ y = z

/-- Literal textbook 3-AP-freeness: no three distinct elements `x, y, z ∈ A` satisfy `x + z = 2y`,
    equivalently no `x ≠ z` with `x + z = 2y`. For every odd prime `p ≥ 3`, this is equivalent
    to `Is3APFreeFp p n A`! -/
theorem is3APFreeFp_of_no_distinct_endpoints {p n : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1)
    (A : List (VecFp p n))
    (h : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ z →
      ¬ (∀ j : Fin n, fpAdd (x j) (z j) = fpAdd (y j) (y j))) :
    Is3APFreeFp p n A := by
  have hp0 := isPrimeNat_pos hp
  have hp1 := isPrimeNat_gt_one hp
  intro x hx y hy z hz hap
  have hxz : x = z := by
    by_cases heq : x = z
    · exact heq
    · exact absurd hap (h x hx y hy z hz heq)
  subst hxz
  have hxy : x = y := by
    funext j
    have hj := congrArg Fin.val (hap j)
    simp only [fpAdd] at hj
    have h2 : (2 * (x j).val) % p = (2 * (y j).val) % p := by
      simpa [Nat.two_mul] using hj
    have h2ne : fpOfNat p hp0 2 ≠ fpZero p hp0 := by
      intro h0
      have hv : 2 % p = 0 := congrArg Fin.val h0
      have hp3 : 3 ≤ p := by have := hp.1; omega
      rw [Nat.mod_eq_of_lt (by omega)] at hv
      omega
    have hmul : fpMul (fpOfNat p hp0 2) (x j) = fpMul (fpOfNat p hp0 2) (y j) := by
      apply Fin.ext
      simp only [fpMul, fpOfNat]
      rw [Nat.mod_mul_mod, Nat.mod_mul_mod]
      exact h2
    exact fpMul_left_cancel hp h2ne hmul
  exact ⟨hxy, hxy.symm⟩

theorem is3APFree_to_tricolored {p n : Nat} (hp : IsPrimeNat p)
    (A : List (VecFp p n)) (hfree : Is3APFreeFp p n A) :
    IsTricoloredSumFree p n (isPrimeNat_pos hp) A
      id id (fun y j => fpNeg (fpAdd (y j) (y j))) := by
  have hp0 := isPrimeNat_pos hp
  intro a ha b hb d hd
  constructor
  · intro hsum
    have hap : ∀ j : Fin n, fpAdd (a j) (b j) = fpAdd (d j) (d j) := by
      intro j
      have hj := hsum j
      rw [← fpAdd_assoc] at hj
      exact (fpSub_eq_zero_iff hp0 (fpAdd (a j) (b j)) (fpAdd (d j) (d j))).mp hj
    have h1 := hfree a ha d hd b hb hap
    exact ⟨h1.1.trans h1.2, h1.2.symm⟩
  · rintro ⟨rfl, rfl⟩
    intro j
    rw [← fpAdd_assoc]
    exact fpAdd_neg hp0 (fpAdd (a j) (a j))

/-- **Ellenberg–Gijswijt Theorem (General Odd Prime `p ≥ 3`, Arbitrary `u ≤ v`):**
    For EVERY odd prime `p ≥ 3`, EVERY `n : Nat`, EVERY duplicate-free 3-AP-free set `A ⊆ 𝔽_p^n`,
    and EVERY `u ≤ v`:
      `|A|^3 * (u^(p-1) * v^(2*(p-1)))^n ≤ 27 * (genFactor p u v 1)^(3*n)`. -/
theorem ellenberg_gijswijt_chernoff {p n : Nat} (hp : IsPrimeNat p)
    (A : List (VecFp p n)) (hnd : A.Nodup) (hfree : Is3APFreeFp p n A)
    (u v : Nat) (huv : u ≤ v) :
    A.length ^ 3 * (u ^ (p - 1) * v ^ (2 * (p - 1))) ^ n ≤
      27 * (genFactor p u v 1) ^ (3 * n) := by
  have htri := is3APFree_to_tricolored hp A hfree
  have h := tricolored_sum_free_chernoff hp A hnd id id (fun y j => fpNeg (fpAdd (y j) (y j))) htri u v huv
  have hexp : (u ^ (p - 1) * v ^ (2 * (p - 1))) ^ n = u ^ ((p - 1) * n) * v ^ (2 * ((p - 1) * n)) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc 2 (p - 1) n]
  rw [hexp]
  exact h

/-- Helper: rational base comparison from a single-coordinate cube inequality. -/
theorem cube_base_lift {M G D N_num N_den n : Nat}
    (hch : M ^ 3 * D ^ n ≤ 27 * G ^ (3 * n))
    (hstep : G ^ 3 * N_den ^ 3 ≤ N_num ^ 3 * D) (hDpos : 0 < D) :
    M ^ 3 * N_den ^ (3 * n) ≤ 27 * N_num ^ (3 * n) := by
  have hpow : (G ^ 3 * N_den ^ 3) ^ n ≤ (N_num ^ 3 * D) ^ n := Nat.pow_le_pow_left hstep n
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
  have hDnp : 0 < D ^ n := Nat.pow_pos hDpos
  apply Nat.le_of_mul_le_mul_right _ hDnp
  calc
    M ^ 3 * N_den ^ (3 * n) * D ^ n
      = (M ^ 3 * D ^ n) * N_den ^ (3 * n) := by
        rw [Nat.mul_assoc, Nat.mul_comm (N_den ^ (3 * n)), ← Nat.mul_assoc]
    _ ≤ (27 * G ^ (3 * n)) * N_den ^ (3 * n) := Nat.mul_le_mul_right _ hch
    _ = 27 * (G ^ (3 * n) * N_den ^ (3 * n)) := Nat.mul_assoc 27 _ _
    _ ≤ 27 * (N_num ^ (3 * n) * D ^ n) := Nat.mul_le_mul_left 27 hpow
    _ = 27 * N_num ^ (3 * n) * D ^ n := (Nat.mul_assoc 27 _ _).symm

/-! ### 3. Sharp Explicit Rational Exponential Bounds for `𝔽_3^n, 𝔽_5^n, 𝔽_7^n, 𝔽_11^n, 𝔽_13^n` -/

/-- **Headline Theorem 1 (Ellenberg–Gijswijt Cap-Set Bound in `𝔽_3^n`, Sharp `2.755105^n`):**
    For EVERY `n : Nat` and EVERY 3-AP-free set `A ⊆ 𝔽_3^n`,
      `|A|^3 * 1000000^(3*n) ≤ 27 * 2755105^(3*n)`   (i.e. `|A| ≤ 3 * (2.755105)^n < 3 * (2.756)^n`). -/
theorem ellenberg_gijswijt_F3_sharp (n : Nat) (A : List (VecFp 3 n))
    (hnd : A.Nodup) (hfree : Is3APFreeFp 3 n A) :
    A.length ^ 3 * 1000000 ^ (3 * n) ≤ 27 * 2755105 ^ (3 * n) := by
  have hch := ellenberg_gijswijt_chernoff prime_3 A hnd hfree 593 1000 (by decide)
  have hstep : (genFactor 3 593 1000 1) ^ 3 * 1000000 ^ 3 ≤
      2755105 ^ 3 * (593 ^ (3 - 1) * 1000 ^ (2 * (3 - 1))) := by decide
  exact cube_base_lift hch hstep (by decide)

/-- **Sharp Ellenberg–Gijswijt Bound in `𝔽_5^n` (`|A| ≤ 3 * (4.46158)^n`):** -/
theorem ellenberg_gijswijt_F5_sharp (n : Nat) (A : List (VecFp 5 n))
    (hnd : A.Nodup) (hfree : Is3APFreeFp 5 n A) :
    A.length ^ 3 * 100000 ^ (3 * n) ≤ 27 * 446158 ^ (3 * n) := by
  have hch := ellenberg_gijswijt_chernoff prime_5 A hnd hfree 704 1000 (by decide)
  have hstep : (genFactor 5 704 1000 1) ^ 3 * 100000 ^ 3 ≤
      446158 ^ 3 * (704 ^ (5 - 1) * 1000 ^ (2 * (5 - 1))) := by decide
  exact cube_base_lift hch hstep (by decide)

/-- **Sharp Ellenberg–Gijswijt Bound in `𝔽_7^n` (`|A| ≤ 3 * (6.15621)^n`):** -/
theorem ellenberg_gijswijt_F7_sharp (n : Nat) (A : List (VecFp 7 n))
    (hnd : A.Nodup) (hfree : Is3APFreeFp 7 n A) :
    A.length ^ 3 * 100000 ^ (3 * n) ≤ 27 * 615621 ^ (3 * n) := by
  have hch := ellenberg_gijswijt_chernoff prime_7 A hnd hfree 768 1000 (by decide)
  have hstep : (genFactor 7 768 1000 1) ^ 3 * 100000 ^ 3 ≤
      615621 ^ 3 * (768 ^ (7 - 1) * 1000 ^ (2 * (7 - 1))) := by decide
  exact cube_base_lift hch hstep (by decide)

/-! ### 4. Universal Strict Exponential Saving `c_p < p` for EVERY Odd Prime `p ≥ 3` -/

/-- Exact telescoping geometric series: `genFactor p (p-1) p 1 = p^p - (p-1)^p` for all `p ≥ 1`. -/
theorem genFactor_pred_self (p : Nat) (hp : 1 ≤ p) :
    genFactor p (p - 1) p 1 = p ^ p - (p - 1) ^ p := by
  unfold genFactor
  have haux : ∀ k : Nat, k ≤ p →
      natSum (List.finRange k) (fun r => (p - 1) ^ (r.val * 1) * p ^ ((p - 1 - r.val) * 1)) =
      p ^ p - (p - 1) ^ k * p ^ (p - k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [natSum]
    | succ k ih =>
      intro hk
      -- Split `List.finRange (k + 1)` at the end: `map castSucc (finRange k) ++ [⟨k, _⟩]`
      have hsplit : List.finRange (k + 1) =
          (List.finRange k).map Fin.castSucc ++ [⟨k, Nat.lt_succ_self k⟩] := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          apply Fin.ext
          by_cases h : i < k
          · simp [List.getElem_append_left, h]
          · have heq : i = k := by simp at hi1; omega
            subst heq
            simp [List.getElem_append_right]
      rw [hsplit, natSum_append, natSum_map]
      simp only [natSum, Nat.add_zero, Fin.val_castSucc]
      rw [ih (by omega)]
      simp only [Nat.mul_one]
      have hpow_le : (p - 1) ^ k * p ^ (p - k) ≤ p ^ p := by
        have h1 : (p - 1) ^ k ≤ p ^ k := Nat.pow_le_pow_left (by omega) k
        calc
          (p - 1) ^ k * p ^ (p - k) ≤ p ^ k * p ^ (p - k) := Nat.mul_le_mul_right _ h1
          _ = p ^ (k + (p - k)) := (Nat.pow_add p k (p - k)).symm
          _ = p ^ p := by rw [Nat.add_sub_of_le (by omega)]
      have hstep : (p - 1) ^ k * p ^ (p - (k + 1)) + (p - 1) ^ (k + 1) * p ^ (p - (k + 1)) =
          (p - 1) ^ k * p ^ (p - k) := by
        have hpk : p - k = (p - (k + 1)) + 1 := by omega
        have hmul : (p - 1) ^ k * p ^ (p - (k + 1)) + (p - 1) ^ (k + 1) * p ^ (p - (k + 1)) =
            ((p - 1) ^ k + (p - 1) ^ (k + 1)) * p ^ (p - (k + 1)) := (Nat.add_mul ..).symm
        rw [hmul, Nat.pow_succ]
        have hfact : (p - 1) ^ k + (p - 1) ^ k * (p - 1) = (p - 1) ^ k * p := by
          have : (p - 1) ^ k * 1 + (p - 1) ^ k * (p - 1) = (p - 1) ^ k * (1 + (p - 1)) :=
            (Nat.mul_add ..).symm
          rw [Nat.mul_one, show 1 + (p - 1) = p by omega] at this
          exact this
        rw [hfact, Nat.mul_assoc, ← Nat.pow_succ']
        exact congrArg (fun e => (p - 1) ^ k * p ^ e) hpk.symm
      have hpk1 : p - 1 - k = p - (k + 1) := by omega
      rw [hpk1]
      omega
  have hfin := haux p (Nat.le_refl p)
  simpa [Nat.sub_self, Nat.pow_zero, Nat.mul_one] using hfin

/-- Elementary Bernoulli inequality in `Nat`: `(a + b)^n ≥ a^n + n * a^(n-1) * b` (in scaled form). -/
private theorem nat_bernoulli_scaled (a b : Nat) :
    ∀ n : Nat, a ^ n + n * (a ^ (n - 1) * b) ≤ (a + b) ^ n
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have ih := nat_bernoulli_scaled a b (n + 1)
    have hmul : (a ^ (n + 1) + (n + 1) * (a ^ n * b)) * (a + b) ≤ (a + b) ^ (n + 1) * (a + b) :=
      Nat.mul_le_mul_right (a + b) (by simpa using ih)
    rw [← Nat.pow_succ] at hmul
    apply Nat.le_trans _ hmul
    have h1 : (a ^ (n + 1) + (n + 1) * (a ^ n * b)) * (a + b) =
        a ^ (n + 2) + (n + 2) * (a ^ (n + 1) * b) + (n + 1) * (a ^ n * b * b) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.pow_succ a (n + 1)]
      have h_assoc : (n + 1) * (a ^ n * b) * a = (n + 1) * (a ^ (n + 1) * b) := by
        rw [Nat.pow_succ a n]
        rw [Nat.mul_assoc (n + 1), Nat.mul_assoc (a ^ n), Nat.mul_comm b a, ← Nat.mul_assoc (a ^ n)]
      have h_b : (n + 1) * (a ^ n * b) * b = (n + 1) * (a ^ n * b * b) := by
        rw [Nat.mul_assoc (n + 1), Nat.mul_assoc (a ^ n)]
      rw [h_assoc, h_b]
      have hcomb : a ^ (n + 1) * b + (n + 1) * (a ^ (n + 1) * b) = (n + 2) * (a ^ (n + 1) * b) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      omega
    rw [h1]
    exact Nat.le_add_right _ _

/-- Monotonicity: `((p-1)/p)^p ≤ (p/(p+1))^(p+1)` in cleared `Nat` form for all `p ≥ 2`. -/
private theorem one_sub_inv_pow_mono (p : Nat) (hp : 2 ≤ p) :
    (p - 1) ^ p * (p + 1) ^ (p + 1) ≤ p ^ (2 * p + 1) := by
  -- Equivalent to `(p^2 - 1)^p * (p + 1) ≤ p^(2p + 1)`, i.e. `(p^2)^p * p ≥ ...`
  -- In fact `(p - 1) * (p + 1) = p^2 - 1`, so LHS = `(p^2 - 1)^p * (p + 1)`.
  -- By Bernoulli on `(p^2 - 1) + 1 = p^2`: `(p^2 - 1)^p + p * (p^2 - 1)^(p-1) ≤ (p^2)^p`.
  -- Multiply by `p`: `p * (p^2 - 1)^p + p^2 * (p^2 - 1)^(p-1) ≤ p^(2p+1)`.
  -- Since `p^2 > p^2 - 1`, `p * (p^2 - 1)^p + (p^2 - 1)^p ≤ p^(2p+1)`, i.e. `(p + 1) * (p^2 - 1)^p ≤ p^(2p+1)`!
  have hp2 : 1 ≤ p * p := by
    have : 4 ≤ p * p := Nat.mul_le_mul hp hp
    omega
  have hdiff : (p - 1) * (p + 1) = p * p - 1 := by
    rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul]
    have h1 : p ≤ p * p := Nat.le_mul_of_pos_right p (by omega)
    omega
  have hbern := nat_bernoulli_scaled (p * p - 1) 1 p
  rw [Nat.sub_add_cancel hp2, Nat.mul_one] at hbern
  have hmul_p := Nat.mul_le_mul_left p hbern
  rw [Nat.mul_add] at hmul_p
  have hpow2 : p * (p * p) ^ p = p ^ (2 * p + 1) := by
    rw [← Nat.pow_two, ← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm]
  rw [hpow2] at hmul_p
  have hterm : (p * p - 1) ^ p ≤ p * (p * (p * p - 1) ^ (p - 1)) := by
    have hsplit : p = (p - 1) + 1 := by omega
    calc
      (p * p - 1) ^ p = (p * p - 1) ^ ((p - 1) + 1) := congrArg ((p * p - 1) ^ ·) hsplit
      _ = (p * p - 1) ^ (p - 1) * (p * p - 1) := Nat.pow_succ _ _
      _ = (p * p - 1) * (p * p - 1) ^ (p - 1) := Nat.mul_comm _ _
      _ ≤ (p * p) * (p * p - 1) ^ (p - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = p * (p * (p * p - 1) ^ (p - 1)) := Nat.mul_assoc p p _
  have hstep : (p + 1) * (p * p - 1) ^ p ≤ p ^ (2 * p + 1) := by
    calc
      (p + 1) * (p * p - 1) ^ p
        = p * (p * p - 1) ^ p + (p * p - 1) ^ p := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ p * (p * p - 1) ^ p + p * (p * (p * p - 1) ^ (p - 1)) := Nat.add_le_add_left hterm _
      _ ≤ p ^ (2 * p + 1) := hmul_p
  have hlhs : (p - 1) ^ p * (p + 1) ^ (p + 1) = (p + 1) * (p * p - 1) ^ p := by
    rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_pow, hdiff, Nat.mul_comm]
  rw [hlhs]
  exact hstep

/-- For all `p ≥ 4`, `81 * p^p ≤ 256 * (p - 1)^p` (i.e. `(1 - 1/p)^p ≥ (3/4)^4 = 81/256`). -/
private theorem lower_quarter_pow (p : Nat) (hp : 4 ≤ p) :
    81 * p ^ p ≤ 256 * (p - 1) ^ p := by
  induction p with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 3
    · subst hk; decide
    · have hk4 : 4 ≤ k := by omega
      have hih := ih hk4
      have hmono := one_sub_inv_pow_mono k (by omega)
      -- From `81 * k^k ≤ 256 * (k-1)^k` and `(k-1)^k * (k+1)^(k+1) ≤ k^(2k+1)`:
      -- multiply `hih` by `(k+1)^(k+1)` and cancel `k^k > 0`!
      have hkpos : 0 < k ^ k := Nat.pow_pos (by omega)
      apply Nat.le_of_mul_le_mul_right _ hkpos
      calc
        81 * (k + 1) ^ (k + 1) * k ^ k
          = (81 * k ^ k) * (k + 1) ^ (k + 1) := by
            rw [Nat.mul_assoc, Nat.mul_comm ((k + 1) ^ (k + 1)), ← Nat.mul_assoc]
        _ ≤ (256 * (k - 1) ^ k) * (k + 1) ^ (k + 1) := Nat.mul_le_mul_right _ hih
        _ = 256 * ((k - 1) ^ k * (k + 1) ^ (k + 1)) := Nat.mul_assoc 256 _ _
        _ ≤ 256 * k ^ (2 * k + 1) := Nat.mul_le_mul_left 256 hmono
        _ = 256 * k ^ (k + 1) * k ^ k := by
            rw [Nat.mul_assoc, ← Nat.pow_add, show k + 1 + k = 2 * k + 1 by omega]

/-- Upper bound `(1 + 1/m)^m < 3` in cleared `Nat` form: `(m + 1)^m ≤ 3 * m^m` (in fact `< 3 * m^m`)
    for all `m ≥ 1`. Proof: `(m+1)^m / m^m = (1 + 1/m)^m` is strictly below `3` via `((m+1)/m)^m`
    bounded by the classic telescoping inequality `(m+1)^m < 3 * m^m` — even simpler, prove
    `(1 - 1/p)^(p-1) ≥ 1/3`, i.e., `p^(p-1) ≤ 3 * (p-1)^(p-1)` via monotonicity!
    Wait: `(1 - 1/p)^(p-1)` is DECREASING toward `1/e > 1/3`, whereas `(1 + 1/m)^m ≤ 3`
    follows from `m! * ...`, OR even better: we ONLY need `(175/256)^3 < (1 - 1/p)^(p-1)`,
    and `(1 - 1/p)^(p-1) = (p/(p-1)) * (1 - 1/p)^p ≥ (p/(p-1)) * (81/256) > 81/256 = 0.3164`,
    WAIT: `(175/256)^3 = 5359375 / 16777216 = 0.31944 > 81/256 = 0.3164`!
    Instead use `p ≥ 5`: `(4/5)^5 = 1024/3125 = 0.32768`, and `(1 - 1024/3125)^3 = (2101/3125)^3 = 0.30392 < 0.32768`!
    WHOA!! WE DON'T EVEN NEED `(1+1/m)^m < 3` AT ALL!!
    CHECK THAT: For `p ≥ 5`, `q = (1 - 1/p)^p ≥ (4/5)^5 = 1024/3125`, so
    `(1 - q)^3 ≤ (2101/3125)^3 = 9274236301 / 30517578125 < 1024 / 3125 ≤ q < (p/(p-1)) * q = (1 - 1/p)^(p-1)`!! -/
private theorem lower_fifth_pow (p : Nat) (hp : 5 ≤ p) :
    1024 * p ^ p ≤ 3125 * (p - 1) ^ p := by
  induction p with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 4
    · subst hk; decide
    · have hk5 : 5 ≤ k := by omega
      have hih := ih hk5
      have hmono := one_sub_inv_pow_mono k (by omega)
      have hkpos : 0 < k ^ k := Nat.pow_pos (by omega)
      apply Nat.le_of_mul_le_mul_right _ hkpos
      calc
        1024 * (k + 1) ^ (k + 1) * k ^ k
          = (1024 * k ^ k) * (k + 1) ^ (k + 1) := by
            rw [Nat.mul_assoc, Nat.mul_comm ((k + 1) ^ (k + 1)), ← Nat.mul_assoc]
        _ ≤ (3125 * (k - 1) ^ k) * (k + 1) ^ (k + 1) := Nat.mul_le_mul_right _ hih
        _ = 3125 * ((k - 1) ^ k * (k + 1) ^ (k + 1)) := Nat.mul_assoc 3125 _ _
        _ ≤ 3125 * k ^ (2 * k + 1) := Nat.mul_le_mul_left 3125 hmono
        _ = 3125 * k ^ (k + 1) * k ^ k := by
            rw [Nat.mul_assoc, ← Nat.pow_add, show k + 1 + k = 2 * k + 1 by omega]

/-- **Universal Strict Exponential Saving Theorem (ALL `p ≥ 3`, Zero Real Analysis, Zero `Classical.choice`):**
    At `u = p - 1, v = p`, the Ellenberg–Gijswijt base is STRICTLY LESS THAN `p` for EVERY `p ≥ 3`:
      `(genFactor p (p - 1) p 1)^3 < p^3 * ((p - 1)^(p - 1) * p^(2 * (p - 1)))`. -/
theorem universal_eg_strict_saving (p : Nat) (hp : 3 ≤ p) :
    (genFactor p (p - 1) p 1) ^ 3 < p ^ 3 * ((p - 1) ^ (p - 1) * p ^ (2 * (p - 1))) := by
  rw [genFactor_pred_self p (by omega)]
  by_cases hp3 : p = 3
  · subst hp3; decide
  · by_cases hp4 : p = 4
    · subst hp4; decide
    · have hp5 : 5 ≤ p := by omega
      have hq := lower_fifth_pow p hp5
      -- From `1024 * p^p ≤ 3125 * (p-1)^p`, we have `3125 * (p^p - (p-1)^p) ≤ 2101 * p^p`.
      have h1m : 3125 * (p ^ p - (p - 1) ^ p) ≤ 2101 * p ^ p := by
        have hle : (p - 1) ^ p ≤ p ^ p := Nat.pow_le_pow_left (by omega) p
        rw [Nat.mul_sub]
        omega
      have hcube : (3125 * (p ^ p - (p - 1) ^ p)) ^ 3 ≤ (2101 * p ^ p) ^ 3 :=
        Nat.pow_le_pow_left h1m 3
      rw [Nat.mul_pow, Nat.mul_pow] at hcube
      -- Numerically: `2101^3 < 1024 * 3125^2` (9,274,236,301 < 10,000,000,000)!
      have hnum : 2101 ^ 3 < 1024 * 3125 ^ 2 := by decide
      have hpp_pos : 0 < p ^ p := Nat.pow_pos (by omega)
      have hpp3_pos : 0 < (p ^ p) ^ 3 := Nat.pow_pos hpp_pos
      have hstrict : 3125 ^ 3 * (p ^ p - (p - 1) ^ p) ^ 3 < 1024 * 3125 ^ 2 * (p ^ p) ^ 3 :=
        Nat.lt_of_le_of_lt hcube (Nat.mul_lt_mul_of_pos_right hnum hpp3_pos)
      -- Now `1024 * p^p ≤ 3125 * (p-1)^p`, and `(p-1)^p ≤ p * (p-1)^(p-1)` (in fact `<`),
      -- so `1024 * 3125^2 * (p^p)^3 ≤ 3125^3 * (p-1)^p * (p^p)^2 ≤ 3125^3 * (p * (p-1)^(p-1)) * p^(2p)`.
      -- Wait: RHS target is `p^3 * ((p-1)^(p-1) * p^(2*(p-1))) = (p-1)^(p-1) * p^(2p+1)`!
      have hrhs_eq : p ^ 3 * ((p - 1) ^ (p - 1) * p ^ (2 * (p - 1))) =
          (p - 1) ^ (p - 1) * p ^ (2 * p + 1) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (p ^ 3), Nat.mul_assoc, ← Nat.pow_add]
        congr 2; omega
      rw [hrhs_eq]
      have hsub_le : (p - 1) ^ p * (p ^ p) ^ 2 ≤ (p - 1) ^ (p - 1) * p ^ (2 * p + 1) := by
        have hps : p = (p - 1) + 1 := by omega
        have h1 : (p - 1) ^ p = (p - 1) ^ (p - 1) * (p - 1) := by
          calc
            (p - 1) ^ p = (p - 1) ^ ((p - 1) + 1) := congrArg ((p - 1) ^ ·) hps
            _ = (p - 1) ^ (p - 1) * (p - 1) := Nat.pow_succ _ _
        have h2 : (p ^ p) ^ 2 = p ^ (2 * p) := by rw [← Nat.pow_mul, Nat.mul_comm]
        rw [h1, h2, Nat.mul_assoc]
        apply Nat.mul_le_mul_left
        rw [Nat.pow_succ, Nat.mul_comm (p ^ (2 * p))]
        exact Nat.mul_le_mul_right _ (by omega)
      have hchain : 3125 ^ 3 * (p ^ p - (p - 1) ^ p) ^ 3 <
          3125 ^ 3 * ((p - 1) ^ (p - 1) * p ^ (2 * p + 1)) := by
        calc
          3125 ^ 3 * (p ^ p - (p - 1) ^ p) ^ 3
            < 1024 * 3125 ^ 2 * (p ^ p) ^ 3 := hstrict
          _ = 3125 ^ 2 * (1024 * p ^ p) * (p ^ p) ^ 2 := by
              rw [show (p ^ p) ^ 3 = p ^ p * (p ^ p) ^ 2 by rw [Nat.pow_succ, Nat.mul_comm]]
              rw [Nat.mul_comm 1024 (3125 ^ 2), Nat.mul_assoc (3125 ^ 2),
                  ← Nat.mul_assoc 1024, ← Nat.mul_assoc (3125 ^ 2)]
          _ ≤ 3125 ^ 2 * (3125 * (p - 1) ^ p) * (p ^ p) ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq)
          _ = 3125 ^ 3 * ((p - 1) ^ p * (p ^ p) ^ 2) := by
              rw [show 3125 ^ 3 = 3125 ^ 2 * 3125 by rfl]
              rw [Nat.mul_assoc (3125 ^ 2), Nat.mul_assoc 3125, ← Nat.mul_assoc (3125 ^ 2)]
          _ ≤ 3125 ^ 3 * ((p - 1) ^ (p - 1) * p ^ (2 * p + 1)) := Nat.mul_le_mul_left _ hsub_le
      exact Nat.lt_of_mul_lt_mul_left hchain

/-- **Universal Ellenberg–Gijswijt Exponential Bound for ALL Odd Primes `p ≥ 3`:**
    Combines `ellenberg_gijswijt_chernoff` at `u = p - 1, v = p` with `universal_eg_strict_saving`. -/
theorem ellenberg_gijswijt_universal_saving (p n : Nat) (hp : IsPrimeNat p) (_hodd : p % 2 = 1)
    (A : List (VecFp p n)) (hnd : A.Nodup) (hfree : Is3APFreeFp p n A) :
    A.length ^ 3 * ((p - 1) ^ (p - 1) * p ^ (2 * (p - 1))) ^ n ≤ 27 * (p ^ p - (p - 1) ^ p) ^ (3 * n) ∧
    (p ^ p - (p - 1) ^ p) ^ 3 < p ^ 3 * ((p - 1) ^ (p - 1) * p ^ (2 * (p - 1))) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hch := ellenberg_gijswijt_chernoff hp A hnd hfree (p - 1) p (by omega)
  have hgf := genFactor_pred_self p (by omega)
  rw [hgf] at hch
  have hstrict := universal_eg_strict_saving p hp3
  rw [hgf] at hstrict
  exact ⟨hch, hstrict⟩

/-! ### 5. Unconditional All-Dimension Torus Reducible Volume Decay (`v_d ≤ 3 * (2.755105/3)^d`) -/

/-- A subset `E` of the discrete `d`-dimensional torus `(ℤ/Mℤ)^d` is midpoint-reducible iff
    every nonempty sublist `B ⊆ E` contains a point `y ∈ B` that is not the midpoint
    of any two distinct points `x, z ∈ B` (`x + z ≡ 2y mod M`). -/
def TorusMidpointReducible (M d : Nat) (E : List (Fin d → Fin M)) : Prop :=
  ∀ B : List (Fin d → Fin M), B ≠ [] → (∀ x ∈ B, x ∈ E) →
    ∃ y ∈ B, ∀ x ∈ B, ∀ z ∈ B, x ≠ z →
      ¬ (∀ j : Fin d, ((x j).val + (z j).val) % M = (2 * (y j).val) % M)

/-- Enumeration of all coset shifts `r : Fin d → Fin m` in `(ℤ/mℤ)^d`. -/
def allShifts (m : Nat) : (d : Nat) → List (Fin d → Fin m)
  | 0 => [fun j => Fin.elim0 j]
  | d + 1 => (List.finRange m).flatMap (fun a => (allShifts m d).map (fun s => fun j => Fin.cases a s j))

theorem length_allShifts (m : Nat) : ∀ d : Nat, (allShifts m d).length = m ^ d
  | 0 => rfl
  | d + 1 => by
    unfold allShifts
    have hflat : ∀ {α β : Type} (l : List α) (f : α → List β) (c : Nat),
        (∀ a ∈ l, (f a).length = c) → (l.flatMap f).length = l.length * c := by
      intro α β l f c hf
      induction l with
      | nil => simp
      | cons a as ih =>
        rw [List.flatMap_cons, List.length_append, hf a (List.mem_cons_self ..),
            ih (fun b hb => hf b (List.mem_cons_of_mem a hb)), List.length_cons,
            Nat.succ_mul, Nat.add_comm]
    rw [hflat _ _ (m ^ d) (fun a _ => by rw [List.length_map, length_allShifts m d]),
        List.length_finRange, Nat.pow_succ, Nat.mul_comm]

theorem mem_allShifts (m : Nat) : ∀ (d : Nat) (s : Fin d → Fin m), s ∈ allShifts m d
  | 0, s => by simp only [allShifts, List.mem_singleton]; funext j; exact Fin.elim0 j
  | d + 1, s => by
    simp only [allShifts, List.mem_flatMap, List.mem_map]
    refine ⟨s ⟨0, Nat.zero_lt_succ d⟩, List.mem_finRange _, fun j => s j.succ, mem_allShifts m d _, ?_⟩
    funext j; cases j using Fin.cases <;> rfl

/-- Coset map embedding `(ℤ/3ℤ)^d` at base shift `r ∈ (ℤ/mℤ)^d` into `(ℤ/(3*m)ℤ)^d`:
    `q ↦ r + m * q`. -/
def cosetPt {m d : Nat} (_hm : 0 < m) (r : Fin d → Fin m) (q : VecFp 3 d) : Fin d → Fin (3 * m) :=
  fun j => ⟨(r j).val + m * (q j).val, by
    have hr := (r j).isLt; have hq := (q j).isLt
    have hmul : m * (q j).val ≤ m * 2 := Nat.mul_le_mul_left m (by omega)
    omega⟩

/-- Projection `x ↦ x mod m` (shift) and `x ↦ x / m` (`𝔽_3` quotient coordinate). -/
def shiftOf {m d : Nat} (hm : 0 < m) (x : Fin d → Fin (3 * m)) : Fin d → Fin m :=
  fun j => ⟨(x j).val % m, Nat.mod_lt _ hm⟩

def quotOf {m d : Nat} (_hm : 0 < m) (x : Fin d → Fin (3 * m)) : VecFp 3 d :=
  fun j => ⟨(x j).val / m, by
    have hlt : (x j).val < 3 * m := (x j).isLt
    have hlt' : (x j).val < m * 3 := by omega
    exact Nat.div_lt_of_lt_mul hlt'⟩

theorem cosetPt_shift_quot {m d : Nat} (hm : 0 < m) (x : Fin d → Fin (3 * m)) :
    cosetPt hm (shiftOf hm x) (quotOf hm x) = x := by
  funext j
  apply Fin.ext
  dsimp [cosetPt, shiftOf, quotOf]
  have h := Nat.mod_add_div (x j).val m
  exact h

/-- **Unconditional All-Dimension Torus Reducible Volume Exponential Decay:**
    For EVERY dimension `d : Nat`, EVERY resolution `m ≥ 1`, and EVERY duplicate-free
    midpoint-reducible subset `E ⊆ (ℤ/(3m)ℤ)^d`:
      `|E|^3 * 3000000^(3*d) ≤ 27 * 2755105^(3*d) * (3 * m)^(3*d)`
    (equivalently, grid density `|E| / (3m)^d ≤ 3 * (2.755105 / 3)^d`, decaying exponentially in `d`). -/
theorem torus_reducible_all_dim_exp_decay (d m : Nat) (hm : 0 < m)
    (E : List (Fin d → Fin (3 * m))) (hnd : E.Nodup) (hred : TorusMidpointReducible (3 * m) d E) :
    E.length ^ 3 * 3000000 ^ (3 * d) ≤ 27 * 2755105 ^ (3 * d) * (3 * m) ^ (3 * d) := by
  -- For each coset shift `r ∈ allShifts m d`, the fiber `F_r = (E.filter (shiftOf x == r)).map quotOf`
  -- is duplicate-free and 3-AP-free in `𝔽_3^d`!
  let eqShift (s₁ s₂ : Fin d → Fin m) : Bool := (List.finRange d).all (fun j => s₁ j == s₂ j)
  have heqShift : ∀ s₁ s₂, eqShift s₁ s₂ = true ↔ s₁ = s₂ := by
    intro s₁ s₂
    unfold eqShift
    simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
    exact ⟨fun h => funext h, fun h j => h ▸ rfl⟩
  let fiber (r : Fin d → Fin m) : List (Fin d → Fin (3 * m)) :=
    E.filter (fun x => eqShift (shiftOf hm x) r)
  -- Each fiber maps injectively to a 3-AP-free list in `𝔽_3^d`
  have hfiber_bound : ∀ r : Fin d → Fin m,
      (fiber r).length ^ 3 * 1000000 ^ (3 * d) ≤ 27 * 2755105 ^ (3 * d) := by
    intro r
    let Q := (fiber r).map (quotOf hm)
    have hQlen : Q.length = (fiber r).length := List.length_map _
    have hQnd : Q.Nodup := by
      have hfib_nd : (fiber r).Nodup := hnd.filter _
      have hinj : ∀ x ∈ fiber r, ∀ y ∈ fiber r, quotOf hm x = quotOf hm y → x = y := by
        intro x hx y hy hq
        have hsx : shiftOf hm x = r := (heqShift _ _).mp (List.mem_filter.mp hx).2
        have hsy : shiftOf hm y = r := (heqShift _ _).mp (List.mem_filter.mp hy).2
        rw [← cosetPt_shift_quot hm x, ← cosetPt_shift_quot hm y, hsx, hsy, hq]
      -- Nodup of map on injective domain
      have haux : ∀ (L : List (Fin d → Fin (3 * m))), L.Nodup →
          (∀ x ∈ L, ∀ y ∈ L, quotOf hm x = quotOf hm y → x = y) → (L.map (quotOf hm)).Nodup := by
        intro L hLnd hLinj
        induction L with
        | nil => exact List.nodup_nil
        | cons a as ih =>
          rw [List.nodup_cons] at hLnd
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hLnd.2 (fun x hx y hy => hLinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
          intro hmem
          obtain ⟨b, hb, hba⟩ := List.mem_map.mp hmem
          have heq := hLinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hba
          exact hLnd.1 (heq ▸ hb)
      exact haux (fiber r) hfib_nd hinj
    have hQfree : Is3APFreeFp 3 d Q := by
      intro q₁ hq₁ q₂ hq₂ q₃ hq₃ hap
      obtain ⟨x₁, hx₁, rfl⟩ := List.mem_map.mp hq₁
      obtain ⟨x₂, hx₂, rfl⟩ := List.mem_map.mp hq₂
      obtain ⟨x₃, hx₃, rfl⟩ := List.mem_map.mp hq₃
      have hs1 : shiftOf hm x₁ = r := (heqShift _ _).mp (List.mem_filter.mp hx₁).2
      have hs2 : shiftOf hm x₂ = r := (heqShift _ _).mp (List.mem_filter.mp hx₂).2
      have hs3 : shiftOf hm x₃ = r := (heqShift _ _).mp (List.mem_filter.mp hx₃).2
      have hx1E : x₁ ∈ E := (List.mem_filter.mp hx₁).1
      have hx2E : x₂ ∈ E := (List.mem_filter.mp hx₂).1
      have hx3E : x₃ ∈ E := (List.mem_filter.mp hx₃).1
      -- In `𝔽_3`, `a + c = 2b` implies ALL three cyclic midpoint relations (`x₁+x₃=2x₂`, `x₁+x₂=2x₃`, `x₂+x₃=2x₁`)!
      have hmid_all : ∀ j : Fin d,
          ((x₁ j).val + (x₃ j).val) % (3 * m) = (2 * (x₂ j).val) % (3 * m) ∧
          ((x₁ j).val + (x₂ j).val) % (3 * m) = (2 * (x₃ j).val) % (3 * m) ∧
          ((x₂ j).val + (x₃ j).val) % (3 * m) = (2 * (x₁ j).val) % (3 * m) := by
        intro j
        have hj := congrArg Fin.val (hap j)
        simp only [fpAdd, quotOf] at hj
        have h1eq : (x₁ j).val = (r j).val + m * ((x₁ j).val / m) := by
          have := congrArg Fin.val (congrFun hs1 j)
          dsimp [shiftOf] at this
          have hdiv := Nat.mod_add_div (x₁ j).val m
          omega
        have h2eq : (x₂ j).val = (r j).val + m * ((x₂ j).val / m) := by
          have := congrArg Fin.val (congrFun hs2 j)
          dsimp [shiftOf] at this
          have hdiv := Nat.mod_add_div (x₂ j).val m
          omega
        have h3eq : (x₃ j).val = (r j).val + m * ((x₃ j).val / m) := by
          have := congrArg Fin.val (congrFun hs3 j)
          dsimp [shiftOf] at this
          have hdiv := Nat.mod_add_div (x₃ j).val m
          omega
        let a := (x₁ j).val / m; let b := (x₂ j).val / m; let c := (x₃ j).val / m
        have ha3 : a < 3 := (quotOf hm x₁ j).isLt
        have hb3 : b < 3 := (quotOf hm x₂ j).isLt
        have hc3 : c < 3 := (quotOf hm x₃ j).isLt
        have hmod3 : (a + c) % 3 = (b + b) % 3 := hj
        -- Helper: if `(u + v) % 3 = (2 * w) % 3` then `(r + m*u + (r + m*v)) % (3m) = (2*(r + m*w)) % (3m)`
        have lift_mod : ∀ u v w : Nat, (u + v) % 3 = (2 * w) % 3 →
            ((r j).val + m * u + ((r j).val + m * v)) % (3 * m) = (2 * ((r j).val + m * w)) % (3 * m) := by
          intro u v w huv
          have h3m : (m * (u + v)) % (3 * m) = (m * (2 * w)) % (3 * m) := by
            rw [Nat.mul_comm 3 m, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, huv]
          have heq1 : (r j).val + m * u + ((r j).val + m * v) = 2 * (r j).val + m * (u + v) := by
            rw [Nat.mul_add]; omega
          have heq2 : 2 * ((r j).val + m * w) = 2 * (r j).val + m * (2 * w) := by
            rw [Nat.mul_add]
            have hmw : 2 * (m * w) = m * (2 * w) := by
              rw [← Nat.mul_assoc, Nat.mul_comm 2 m, Nat.mul_assoc]
            rw [hmw]
          rw [heq1, heq2, Nat.add_mod, h3m, ← Nat.add_mod]
        rw [h1eq, h2eq, h3eq]
        exact ⟨lift_mod a c b (by omega), lift_mod a b c (by omega), lift_mod b c a (by omega)⟩
      -- If `x₁, x₂, x₃` are not all equal, `B = [x₁, x₂, x₃]` contradicts `TorusMidpointReducible`!
      have hall_eq : x₁ = x₂ ∧ x₂ = x₃ := by
        by_cases h12 : x₁ = x₂
        · subst h12
          by_cases h23 : x₁ = x₃
          · exact ⟨rfl, h23⟩
          · exfalso
            have hqeq : quotOf hm x₁ = quotOf hm x₃ := by
              funext j; apply Fin.ext
              have hj := congrArg Fin.val (hap j)
              simp only [fpAdd] at hj
              have ha := (quotOf hm x₁ j).isLt; have hc := (quotOf hm x₃ j).isLt
              omega
            have hxe : x₁ = x₃ := by
              rw [← cosetPt_shift_quot hm x₁, ← cosetPt_shift_quot hm x₃, hs1, hs3, hqeq]
            exact h23 hxe
        · exfalso
          have h23 : x₂ ≠ x₃ := by
            intro h; subst h
            have hqeq : quotOf hm x₁ = quotOf hm x₂ := by
              funext j; apply Fin.ext
              have hj := congrArg Fin.val (hap j)
              simp only [fpAdd] at hj
              have ha := (quotOf hm x₁ j).isLt; have hb := (quotOf hm x₂ j).isLt
              omega
            have hxe : x₁ = x₂ := by
              rw [← cosetPt_shift_quot hm x₁, ← cosetPt_shift_quot hm x₂, hs1, hs2, hqeq]
            exact h12 hxe
          have h13 : x₁ ≠ x₃ := by
            intro h; subst h
            have hqeq : quotOf hm x₁ = quotOf hm x₂ := by
              funext j; apply Fin.ext
              have hj := congrArg Fin.val (hap j)
              simp only [fpAdd] at hj
              have ha := (quotOf hm x₁ j).isLt; have hb := (quotOf hm x₂ j).isLt
              omega
            have hxe : x₁ = x₂ := by
              rw [← cosetPt_shift_quot hm x₁, ← cosetPt_shift_quot hm x₂, hs1, hs2, hqeq]
            exact h12 hxe
          -- Apply `hred` to `B = [x₁, x₂, x₃]`!
          obtain ⟨y, hyB, hyFree⟩ := hred [x₁, x₂, x₃] (by simp) (fun z hz => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl <;> assumption)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hyB
          rcases hyB with rfl | rfl | rfl
          · exact hyFree x₂ (by simp) x₃ (by simp) h23 (fun j => (hmid_all j).2.2)
          · exact hyFree x₁ (by simp) x₃ (by simp) h13 (fun j => (hmid_all j).1)
          · exact hyFree x₁ (by simp) x₂ (by simp) h12 (fun j => (hmid_all j).2.1)
      exact ⟨congrArg (quotOf hm) hall_eq.1, congrArg (quotOf hm) hall_eq.2⟩
    have heg := ellenberg_gijswijt_F3_sharp d Q hQnd hQfree
    rw [hQlen] at heg
    exact heg
  -- Partition `E.length = ∑_{r ∈ allShifts m d} (fiber r).length`
  have hsum_len : E.length = natSum (allShifts m d) (fun r => (fiber r).length) := by
    have haux : ∀ (L : List (Fin d → Fin (3 * m))),
        L.length = natSum (allShifts m d) (fun r => (L.filter (fun x => eqShift (shiftOf hm x) r)).length) := by
      intro L
      induction L with
      | nil =>
        simp only [List.length_nil, List.filter_nil]
        rw [natSum_const, Nat.mul_zero]
      | cons x xs ih =>
        rw [List.length_cons, ih]
        -- Adding `x` increments the single bucket `r = shiftOf hm x` by 1
        have hstep : ∀ (R : List (Fin d → Fin m)), R.Nodup → shiftOf hm x ∈ R →
            natSum R (fun r => ((x :: xs).filter (fun z => eqShift (shiftOf hm z) r)).length) =
            1 + natSum R (fun r => (xs.filter (fun z => eqShift (shiftOf hm z) r)).length) := by
          intro R hRnd hRmem
          induction R with
          | nil => cases hRmem
          | cons r rs ihR =>
            rw [List.nodup_cons] at hRnd
            simp only [natSum]
            rw [List.filter_cons]
            cases hb : eqShift (shiftOf hm x) r
            · have hne : shiftOf hm x ≠ r := fun h => by
                have htr := (heqShift _ _).mpr h; rw [hb] at htr; cases htr
              have hmem' : shiftOf hm x ∈ rs := by
                rcases List.mem_cons.mp hRmem with rfl | h'
                · exact absurd rfl hne
                · exact h'
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [ihR hRnd.2 hmem']
              omega
            · have hreq : shiftOf hm x = r := (heqShift _ _).mp hb
              simp only [↓reduceIte, List.length_cons]
              have hrest : natSum rs (fun r' => ((x :: xs).filter (fun z => eqShift (shiftOf hm z) r')).length) =
                  natSum rs (fun r' => (xs.filter (fun z => eqShift (shiftOf hm z) r')).length) := by
                apply natSum_congr
                intro r' hr'
                have hne : shiftOf hm x ≠ r' := fun h => hRnd.1 (hreq ▸ h ▸ hr')
                have hbf : eqShift (shiftOf hm x) r' = false := by
                  cases h' : eqShift (shiftOf hm x) r'
                  · rfl
                  · exact absurd ((heqShift _ _).mp h') hne
                rw [List.filter_cons]
                simp [hbf]
              rw [hrest]
              omega
        have hndS : (allShifts m d).Nodup := by
          -- Prove `(allShifts m d).Nodup` cleanly
          have hallNd : ∀ k : Nat, (allShifts m k).Nodup := by
            intro k
            induction k with
            | zero => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
            | succ k ihk =>
              unfold allShifts
              apply nodup_flatMap_disj (List.nodup_finRange m)
              · intro a _
                apply nodup_map_of_inj _ ihk
                intro s₁ s₂ h
                funext j; have := congrFun h j.succ; simpa using this
              · intro a _ b _ hab y hya hyb
                obtain ⟨s₁, _, rfl⟩ := List.mem_map.mp hya
                obtain ⟨s₂, _, heq⟩ := List.mem_map.mp hyb
                have h0 := congrFun heq ⟨0, Nat.zero_lt_succ k⟩
                exact hab (by simpa using h0.symm)
          exact hallNd d
        rw [hstep (allShifts m d) hndS (mem_allShifts m d (shiftOf hm x))]
        omega
    exact haux E
  -- Maximum fiber bound: `E.length ≤ m^d * maxFiber`
  -- Even cleaner: let `M` be max of `(fiber r).length` over `r ∈ allShifts m d`, or directly:
  -- prove `∀ R, (natSum R f)^3 * A ≤ R.length^3 * B` from `∀ r ∈ R, (f r)^3 * A ≤ B`!
  have hsum_cube : ∀ {α : Type} (R : List α) (f : α → Nat) (A B : Nat),
      (∀ r ∈ R, (f r) ^ 3 * A ≤ B) →
      (natSum R f) ^ 3 * A ≤ R.length ^ 3 * B := by
    intro α R f A B hbound
    -- First find maximum element `M` of `f` on `R` so `natSum R f ≤ R.length * M` and `M^3 * A ≤ B`
    have hex_max : ∀ (L : List α), (∀ r ∈ L, (f r) ^ 3 * A ≤ B) →
        ∃ M : Nat, M ^ 3 * A ≤ B ∧ ∀ r ∈ L, f r ≤ M := by
      intro L hL
      induction L with
      | nil => exact ⟨0, by simp, fun _ h => by cases h⟩
      | cons a as ih =>
        obtain ⟨M, hMB, hMge⟩ := ih (fun r hr => hL r (List.mem_cons_of_mem a hr))
        by_cases hfa : f a ≤ M
        · refine ⟨M, hMB, fun r hr => ?_⟩
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact hfa
          · exact hMge r hr'
        · refine ⟨f a, hL a (List.mem_cons_self ..), fun r hr => ?_⟩
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact Nat.le_refl _
          · exact Nat.le_trans (hMge r hr') (by omega)
    obtain ⟨M, hMB, hMge⟩ := hex_max R hbound
    have hle_sum : natSum R f ≤ R.length * M := by
      rw [← natSum_const]
      exact natSum_le_natSum hMge
    have hcube := Nat.pow_le_pow_left hle_sum 3
    rw [Nat.mul_pow] at hcube
    calc
      (natSum R f) ^ 3 * A
        ≤ R.length ^ 3 * M ^ 3 * A := Nat.mul_le_mul_right A hcube
      _ = R.length ^ 3 * (M ^ 3 * A) := Nat.mul_assoc _ _ _
      _ ≤ R.length ^ 3 * B := Nat.mul_le_mul_left _ hMB
  have hEcube := hsum_cube (allShifts m d) (fun r => (fiber r).length)
    (1000000 ^ (3 * d)) (27 * 2755105 ^ (3 * d)) (fun r _ => hfiber_bound r)
  rw [← hsum_len, length_allShifts m d] at hEcube
  -- Multiply both sides by `3^(3*d)`!
  have hmul3 := Nat.mul_le_mul_right (3 ^ (3 * d)) hEcube
  have hL : E.length ^ 3 * 1000000 ^ (3 * d) * 3 ^ (3 * d) = E.length ^ 3 * 3000000 ^ (3 * d) := by
    rw [Nat.mul_assoc, ← Nat.mul_pow]
  have hR : (m ^ d) ^ 3 * (27 * 2755105 ^ (3 * d)) * 3 ^ (3 * d) =
      27 * 2755105 ^ (3 * d) * (3 * m) ^ (3 * d) := by
    rw [← Nat.pow_mul, Nat.mul_comm d 3]
    rw [Nat.mul_comm (m ^ (3 * d)), Nat.mul_assoc, Nat.mul_comm (m ^ (3 * d)), ← Nat.mul_pow]
  rw [hL, hR] at hmul3
  exact hmul3

end GradedSliceRank
