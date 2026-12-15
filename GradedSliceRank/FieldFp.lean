module

@[expose] public section

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

# Constructive Prime Finite Field `𝔽_p` and Fermat's Little Theorem (Zero Mathlib)

Zero-Mathlib, zero-`Classical.choice` foundation for finite fields `𝔽_p = Fin p`
where `IsPrimeNat p`:
  - Field operations (`fpZero`, `fpOne`, `fpAdd`, `fpNeg`, `fpSub`, `fpMul`, `fpInv`, `fpPow`)
  - Complete ring and field axioms (`fpMul_inv_cancel`, `fpMul_eq_zero`, etc.)
  - Constructive Fermat's Little Theorem:
      `a ≠ 0 → fpPow p a (p - 1) = fpOne`
      `∀ a, fpPow p a p = a`
  - Finite list sums `fsum` and products `fprod` with full algebraic laws.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GradedSliceRank

/-- Elementary primality predicate on `Nat` (no Mathlib required). -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem isPrimeNat_pos {p : Nat} (hp : IsPrimeNat p) : 0 < p := by
  have := hp.1; omega

theorem isPrimeNat_gt_one {p : Nat} (hp : IsPrimeNat p) : 1 < p := by
  have := hp.1; omega

theorem prime_coprime_of_lt {p a : Nat} (hp : IsPrimeNat p) (ha0 : 0 < a) (hap : a < p) :
    Nat.gcd a p = 1 := by
  have hd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  rcases hp.2 _ hd with h1 | hp_eq
  · exact h1
  · have hda : Nat.gcd a p ∣ a := Nat.gcd_dvd_left a p
    rw [hp_eq] at hda
    have hle : p ≤ a := Nat.le_of_dvd ha0 hda
    omega

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hgcd : Nat.gcd p a = 1 := by
      have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      rcases hp.2 _ hd with h1 | hp_eq
      · exact h1
      · exfalso
        have hda : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
        rw [hp_eq] at hda
        exact ha hda
    exact (Nat.Coprime.dvd_of_dvd_mul_left hgcd) h

/-- Elements of `𝔽_p` represented as `Fin p`. -/
abbrev Fp (p : Nat) := Fin p

def fpZero (p : Nat) (hp : 0 < p) : Fp p := ⟨0, hp⟩
def fpOne (p : Nat) (hp : 1 < p) : Fp p := ⟨1, hp⟩

def fpAdd {p : Nat} (a b : Fp p) : Fp p :=
  ⟨(a.val + b.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def fpNeg {p : Nat} (a : Fp p) : Fp p :=
  ⟨(p - a.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def fpSub {p : Nat} (a b : Fp p) : Fp p := fpAdd a (fpNeg b)

def fpMul {p : Nat} (a b : Fp p) : Fp p :=
  ⟨(a.val * b.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def fpOfNat (p : Nat) (hp : 0 < p) (n : Nat) : Fp p :=
  ⟨n % p, Nat.mod_lt n hp⟩

def fpPow (p : Nat) (hp : 1 < p) (a : Fp p) : Nat → Fp p
  | 0 => fpOne p hp
  | k + 1 => fpMul a (fpPow p hp a k)

/-! ### Basic Ring Laws on `Fp p` -/

theorem fpAdd_comm {p : Nat} (a b : Fp p) : fpAdd a b = fpAdd b a := by
  apply Fin.ext; simp [fpAdd, Nat.add_comm]

theorem fpAdd_assoc {p : Nat} (a b c : Fp p) :
    fpAdd (fpAdd a b) c = fpAdd a (fpAdd b c) := by
  apply Fin.ext; simp [fpAdd, Nat.add_assoc]

theorem fpZero_add {p : Nat} (hp : 0 < p) (a : Fp p) : fpAdd (fpZero p hp) a = a := by
  apply Fin.ext; simp [fpAdd, fpZero, Nat.mod_eq_of_lt a.isLt]

theorem fpAdd_zero {p : Nat} (hp : 0 < p) (a : Fp p) : fpAdd a (fpZero p hp) = a := by
  rw [fpAdd_comm]; exact fpZero_add hp a

theorem fpAdd_neg {p : Nat} (hp : 0 < p) (a : Fp p) : fpAdd a (fpNeg a) = fpZero p hp := by
  apply Fin.ext
  simp only [fpAdd, fpNeg, fpZero]
  have ha : a.val < p := a.isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_of_le (Nat.le_of_lt ha), Nat.mod_self]

theorem fpNeg_add {p : Nat} (hp : 0 < p) (a : Fp p) : fpAdd (fpNeg a) a = fpZero p hp := by
  rw [fpAdd_comm]; exact fpAdd_neg hp a

theorem fpSub_self {p : Nat} (hp : 0 < p) (a : Fp p) : fpSub a a = fpZero p hp :=
  fpAdd_neg hp a

theorem fpSub_eq_zero_iff {p : Nat} (hp : 0 < p) (a b : Fp p) :
    fpSub a b = fpZero p hp ↔ a = b := by
  constructor
  · intro h
    have h1 : fpAdd (fpSub a b) b = fpAdd (fpZero p hp) b := congrArg (fun x => fpAdd x b) h
    rw [fpZero_add hp, fpSub, fpAdd_assoc, fpNeg_add hp, fpAdd_zero hp] at h1
    exact h1
  · intro h; subst h; exact fpSub_self hp a

theorem fpMul_comm {p : Nat} (a b : Fp p) : fpMul a b = fpMul b a := by
  apply Fin.ext; simp [fpMul, Nat.mul_comm]

theorem fpMul_assoc {p : Nat} (a b c : Fp p) :
    fpMul (fpMul a b) c = fpMul a (fpMul b c) := by
  apply Fin.ext
  simp only [fpMul]
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem fpOne_mul {p : Nat} (hp : 1 < p) (a : Fp p) : fpMul (fpOne p hp) a = a := by
  apply Fin.ext; simp [fpMul, fpOne, Nat.mod_eq_of_lt a.isLt]

theorem fpMul_one {p : Nat} (hp : 1 < p) (a : Fp p) : fpMul a (fpOne p hp) = a := by
  rw [fpMul_comm]; exact fpOne_mul hp a

theorem fpZero_mul {p : Nat} (hp : 0 < p) (a : Fp p) : fpMul (fpZero p hp) a = fpZero p hp := by
  apply Fin.ext; simp [fpMul, fpZero]

theorem fpMul_zero {p : Nat} (hp : 0 < p) (a : Fp p) : fpMul a (fpZero p hp) = fpZero p hp := by
  rw [fpMul_comm]; exact fpZero_mul hp a

theorem fpMul_add {p : Nat} (a b c : Fp p) :
    fpMul a (fpAdd b c) = fpAdd (fpMul a b) (fpMul a c) := by
  apply Fin.ext
  simp only [fpMul, fpAdd]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod]

theorem fpAdd_mul {p : Nat} (a b c : Fp p) :
    fpMul (fpAdd a b) c = fpAdd (fpMul a c) (fpMul b c) := by
  rw [fpMul_comm, fpMul_add, fpMul_comm c a, fpMul_comm c b]

theorem fpNeg_mul {p : Nat} (hp : 0 < p) (a b : Fp p) :
    fpMul (fpNeg a) b = fpNeg (fpMul a b) := by
  have h : fpAdd (fpMul a b) (fpMul (fpNeg a) b) = fpZero p hp := by
    rw [← fpAdd_mul, fpAdd_neg hp, fpZero_mul hp]
  have h2 : fpAdd (fpNeg (fpMul a b)) (fpAdd (fpMul a b) (fpMul (fpNeg a) b)) =
      fpAdd (fpNeg (fpMul a b)) (fpZero p hp) := congrArg (fpAdd (fpNeg (fpMul a b))) h
  rw [← fpAdd_assoc, fpNeg_add hp, fpZero_add hp, fpAdd_zero hp] at h2
  exact h2

theorem fpMul_neg {p : Nat} (hp : 0 < p) (a b : Fp p) :
    fpMul a (fpNeg b) = fpNeg (fpMul a b) := by
  rw [fpMul_comm, fpNeg_mul hp, fpMul_comm]

theorem fpOne_ne_zero {p : Nat} (hp : 1 < p) : fpOne p hp ≠ fpZero p (by omega) := by
  intro h
  have := congrArg Fin.val h
  simp [fpOne, fpZero] at this

theorem fpPow_add {p : Nat} (hp : 1 < p) (a : Fp p) (m n : Nat) :
    fpPow p hp a (m + n) = fpMul (fpPow p hp a m) (fpPow p hp a n) := by
  induction m with
  | zero => simp [fpPow, fpOne_mul hp]
  | succ m ih =>
    rw [Nat.succ_add, fpPow, fpPow, ih, fpMul_assoc]

theorem fpPow_mul_base {p : Nat} (hp : 1 < p) (a b : Fp p) (n : Nat) :
    fpPow p hp (fpMul a b) n = fpMul (fpPow p hp a n) (fpPow p hp b n) := by
  induction n with
  | zero => simp [fpPow, fpOne_mul hp]
  | succ n ih =>
    rw [fpPow, fpPow, fpPow, ih]
    rw [fpMul_assoc, ← fpMul_assoc b, fpMul_comm b (fpPow p hp a n), fpMul_assoc, ← fpMul_assoc]

theorem fpPow_zero_base {p : Nat} (hp : 1 < p) {n : Nat} (hn : 0 < n) :
    fpPow p hp (fpZero p (by omega)) n = fpZero p (by omega) := by
  cases n with
  | zero => omega
  | succ k => rw [fpPow, fpZero_mul (by omega)]

theorem fpPow_one_base {p : Nat} (hp : 1 < p) (n : Nat) :
    fpPow p hp (fpOne p hp) n = fpOne p hp := by
  induction n with
  | zero => rfl
  | succ k ih => rw [fpPow, ih, fpOne_mul hp]

/-! ### Constructive Multiplicative Inverse and Integral Domain Property -/

/-- Prime field is an integral domain: `a * b = 0 → a = 0 ∨ b = 0`. -/
theorem fpMul_eq_zero {p : Nat} (hp : IsPrimeNat p) {a b : Fp p}
    (h : fpMul a b = fpZero p (isPrimeNat_pos hp)) :
    a = fpZero p (isPrimeNat_pos hp) ∨ b = fpZero p (isPrimeNat_pos hp) := by
  have hv : (a.val * b.val) % p = 0 := congrArg Fin.val h
  have hd : p ∣ a.val * b.val := Nat.dvd_of_mod_eq_zero hv
  rcases prime_dvd_mul hp hd with hda | hdb
  · left
    apply Fin.ext
    have ha := a.isLt
    rcases Nat.eq_zero_or_pos a.val with h0 | hpos
    · exact h0
    · exfalso; have := Nat.le_of_dvd hpos hda; omega
  · right
    apply Fin.ext
    have hb := b.isLt
    rcases Nat.eq_zero_or_pos b.val with h0 | hpos
    · exact h0
    · exfalso; have := Nat.le_of_dvd hpos hdb; omega

theorem fpMul_left_cancel {p : Nat} (hp : IsPrimeNat p) {a b c : Fp p}
    (ha : a ≠ fpZero p (isPrimeNat_pos hp)) (h : fpMul a b = fpMul a c) : b = c := by
  have hp0 := isPrimeNat_pos hp
  have hsub : fpMul a (fpSub b c) = fpZero p hp0 := by
    rw [fpSub, fpMul_add, fpMul_neg hp0, h, fpAdd_neg hp0]
  rcases fpMul_eq_zero hp hsub with h0 | hbc
  · exact absurd h0 ha
  · exact (fpSub_eq_zero_iff hp0 b c).mp hbc

/-- Constructive search for a multiplicative inverse in `Fin p` (zero `Classical.choice`). -/
def fpInvSearch (p : Nat) (hp : 0 < p) (a : Fp p) : Nat → Fp p
  | 0 => fpZero p hp
  | k + 1 =>
    if hlt : k < p then
      let b : Fp p := ⟨k, hlt⟩
      if (a.val * k) % p == 1 then b else fpInvSearch p hp a k
    else fpInvSearch p hp a k

def fpInv (p : Nat) (hp : 0 < p) (a : Fp p) : Fp p := fpInvSearch p hp a p

theorem fpInvSearch_spec {p : Nat} (hp : 1 < p) (a : Fp p) (m : Nat)
    (hex : ∃ k : Nat, k < m ∧ k < p ∧ (a.val * k) % p = 1) :
    fpMul a (fpInvSearch p (by omega) a m) = fpOne p hp := by
  induction m with
  | zero =>
    obtain ⟨k, hlt, _, _⟩ := hex
    omega
  | succ m ih =>
    unfold fpInvSearch
    by_cases hlt : m < p
    · simp only [hlt, ↓reduceDIte]
      by_cases h1 : (a.val * m) % p = 1
      · simp only [h1, beq_self_eq_true, ↓reduceIte]
        apply Fin.ext
        simpa [fpMul, fpOne] using h1
      · have hbf : ((a.val * m) % p == 1) = false := beq_false_of_ne h1
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        apply ih
        obtain ⟨k, hkm, hkp, hk1⟩ := hex
        have hne : k ≠ m := fun heq => h1 (heq ▸ hk1)
        exact ⟨k, by omega, hkp, hk1⟩
    · simp only [hlt, ↓reduceDIte]
      apply ih
      obtain ⟨k, hkm, hkp, hk1⟩ := hex
      exact ⟨k, by omega, hkp, hk1⟩

/-! ### Finite List Sums and Products in `𝔽_p` -/

def fsum {α : Type} (p : Nat) (hp : 0 < p) (l : List α) (f : α → Fp p) : Fp p :=
  match l with
  | [] => fpZero p hp
  | x :: xs => fpAdd (f x) (fsum p hp xs f)

def fprod {α : Type} (p : Nat) (hp : 1 < p) (l : List α) (f : α → Fp p) : Fp p :=
  match l with
  | [] => fpOne p hp
  | x :: xs => fpMul (f x) (fprod p hp xs f)

theorem fsum_nil {α : Type} (p : Nat) (hp : 0 < p) (f : α → Fp p) :
    fsum p hp [] f = fpZero p hp := rfl

theorem fsum_cons {α : Type} (p : Nat) (hp : 0 < p) (x : α) (xs : List α) (f : α → Fp p) :
    fsum p hp (x :: xs) f = fpAdd (f x) (fsum p hp xs f) := rfl

theorem fsum_append {α : Type} (p : Nat) (hp : 0 < p) (l₁ l₂ : List α) (f : α → Fp p) :
    fsum p hp (l₁ ++ l₂) f = fpAdd (fsum p hp l₁ f) (fsum p hp l₂ f) := by
  induction l₁ with
  | nil => simp [fsum, fpZero_add hp]
  | cons x xs ih => simp [fsum, ih, fpAdd_assoc]

theorem fsum_congr {α : Type} {p : Nat} {hp : 0 < p} {l : List α} {f g : α → Fp p}
    (h : ∀ x ∈ l, f x = g x) : fsum p hp l f = fsum p hp l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [fsum]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem fsum_zero {α : Type} (p : Nat) (hp : 0 < p) (l : List α) :
    fsum p hp l (fun _ => fpZero p hp) = fpZero p hp := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [fsum, ih, fpZero_add hp]

theorem fsum_add {α : Type} (p : Nat) (hp : 0 < p) (l : List α) (f g : α → Fp p) :
    fsum p hp l (fun x => fpAdd (f x) (g x)) = fpAdd (fsum p hp l f) (fsum p hp l g) := by
  induction l with
  | nil => simp [fsum, fpZero_add hp]
  | cons x xs ih =>
    simp only [fsum, ih]
    rw [fpAdd_assoc, ← fpAdd_assoc (g x), fpAdd_comm (g x) (fsum p hp xs f),
        fpAdd_assoc (fsum p hp xs f), ← fpAdd_assoc]

theorem fsum_mul_left {α : Type} (p : Nat) (hp : 0 < p) (c : Fp p) (l : List α) (f : α → Fp p) :
    fpMul c (fsum p hp l f) = fsum p hp l (fun x => fpMul c (f x)) := by
  induction l with
  | nil => simp [fsum, fpMul_zero hp]
  | cons x xs ih => simp [fsum, fpMul_add, ih]

theorem fsum_mul_right {α : Type} (p : Nat) (hp : 0 < p) (c : Fp p) (l : List α) (f : α → Fp p) :
    fpMul (fsum p hp l f) c = fsum p hp l (fun x => fpMul (f x) c) := by
  rw [fpMul_comm, fsum_mul_left]
  exact fsum_congr (fun x _ => fpMul_comm c (f x))

theorem fsum_swap {α β : Type} (p : Nat) (hp : 0 < p) (la : List α) (lb : List β) (f : α → β → Fp p) :
    fsum p hp la (fun a => fsum p hp lb (fun b => f a b)) =
    fsum p hp lb (fun b => fsum p hp la (fun a => f a b)) := by
  induction la with
  | nil => simp [fsum, fsum_zero]
  | cons a as ih =>
    simp only [fsum, ih, fsum_add]

theorem fsum_map {α β : Type} (p : Nat) (hp : 0 < p) (l : List α) (g : α → β) (f : β → Fp p) :
    fsum p hp (l.map g) f = fsum p hp l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [fsum, ih]

theorem fsum_flatMap {α β : Type} (p : Nat) (hp : 0 < p) (l : List α) (g : α → List β) (f : β → Fp p) :
    fsum p hp (l.flatMap g) f = fsum p hp l (fun x => fsum p hp (g x) f) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, fsum_append, fsum, ih]

theorem fsum_eq_single {α : Type} [DecidableEq α] (p : Nat) (hp : 0 < p)
    (l : List α) (a : α) (f : α → Fp p) (hnd : l.Nodup) (hmem : a ∈ l)
    (hzero : ∀ x ∈ l, x ≠ a → f x = fpZero p hp) :
    fsum p hp l f = f a := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [fsum]
    by_cases hxa : x = a
    · subst hxa
      have hrest : fsum p hp xs f = fpZero p hp := by
        rw [fsum_congr (fun y hy => hzero y (List.mem_cons_of_mem x hy) (fun heq => hnd.1 (heq ▸ hy)))]
        exact fsum_zero p hp xs
      rw [hrest, fpAdd_zero hp]
    · have hmem' : a ∈ xs := by
        rcases List.mem_cons.mp hmem with rfl | h'
        · exact absurd rfl hxa
        · exact h'
      have hx0 : f x = fpZero p hp := hzero x (List.mem_cons_self ..) hxa
      rw [hx0, fpZero_add hp]
      exact ih hnd.2 hmem' (fun y hy hne => hzero y (List.mem_cons_of_mem x hy) hne)

theorem fprod_append {α : Type} (p : Nat) (hp : 1 < p) (l₁ l₂ : List α) (f : α → Fp p) :
    fprod p hp (l₁ ++ l₂) f = fpMul (fprod p hp l₁ f) (fprod p hp l₂ f) := by
  induction l₁ with
  | nil => simp [fprod, fpOne_mul hp]
  | cons x xs ih => simp [fprod, ih, fpMul_assoc]

theorem fprod_congr {α : Type} {p : Nat} {hp : 1 < p} {l : List α} {f g : α → Fp p}
    (h : ∀ x ∈ l, f x = g x) : fprod p hp l f = fprod p hp l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [fprod]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem fprod_mul {α : Type} (p : Nat) (hp : 1 < p) (l : List α) (f g : α → Fp p) :
    fprod p hp l (fun x => fpMul (f x) (g x)) = fpMul (fprod p hp l f) (fprod p hp l g) := by
  induction l with
  | nil => simp [fprod, fpOne_mul hp]
  | cons x xs ih =>
    simp only [fprod, ih]
    rw [fpMul_assoc, ← fpMul_assoc (g x), fpMul_comm (g x) (fprod p hp xs f),
        fpMul_assoc (fprod p hp xs f), ← fpMul_assoc]

theorem fprod_const {α : Type} (p : Nat) (hp : 1 < p) (l : List α) (c : Fp p) :
    fprod p hp l (fun _ => c) = fpPow p hp c l.length := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [fprod, fpPow, ih]

theorem fprod_map {α β : Type} (p : Nat) (hp : 1 < p) (l : List α) (g : α → β) (f : β → Fp p) :
    fprod p hp (l.map g) f = fprod p hp l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [fprod, ih]

theorem fprod_ne_zero {α : Type} {p : Nat} (hp : IsPrimeNat p) (l : List α) (f : α → Fp p)
    (h : ∀ x ∈ l, f x ≠ fpZero p (isPrimeNat_pos hp)) :
    fprod p (isPrimeNat_gt_one hp) l f ≠ fpZero p (isPrimeNat_pos hp) := by
  induction l with
  | nil => exact fpOne_ne_zero (isPrimeNat_gt_one hp)
  | cons x xs ih =>
    intro h0
    simp only [fprod] at h0
    rcases fpMul_eq_zero hp h0 with hx | hxs
    · exact h x (List.mem_cons_self ..) hx
    · exact ih (fun y hy => h y (List.mem_cons_of_mem x hy)) hxs

theorem fprod_eq_zero_of_mem {α : Type} {p : Nat} (hp : 1 < p) {l : List α} {f : α → Fp p}
    {x : α} (hx : x ∈ l) (h0 : f x = fpZero p (by omega)) :
    fprod p hp l f = fpZero p (by omega) := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [fprod]
    rcases List.mem_cons.mp hx with rfl | h'
    · rw [h0, fpZero_mul (by omega)]
    · rw [ih h', fpMul_zero (by omega)]

theorem fprod_eq_one_of_all {α : Type} {p : Nat} (hp : 1 < p) {l : List α} {f : α → Fp p}
    (h : ∀ x ∈ l, f x = fpOne p hp) :
    fprod p hp l f = fpOne p hp := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [fprod]
    rw [h y (List.mem_cons_self ..), fpOne_mul hp]
    exact ih (fun z hz => h z (List.mem_cons_of_mem y hz))

/-! ### Permutation Invariance of `fprod` and Fermat's Little Theorem -/

/-- Removing one occurrence of `a` from a list when `a ∈ l` splits `fprod`. -/
theorem fprod_erase {α : Type} [DecidableEq α] (p : Nat) (hp : 1 < p)
    (l : List α) (a : α) (ha : a ∈ l) (f : α → Fp p) :
    fprod p hp l f = fpMul (f a) (fprod p hp (l.erase a) f) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      simp [List.erase_cons_head, fprod]
    · have hmem' : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | h'
        · exact absurd rfl hxa
        · exact h'
      have hbeq : (x == a) = false := beq_false_of_ne hxa
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, fprod]
      rw [ih hmem', ← fpMul_assoc, fpMul_comm (f x) (f a), fpMul_assoc]

/-- Two duplicate-free lists with the same membership have equal `fprod`. -/
theorem fprod_eq_of_nodup_same_mem {α : Type} [DecidableEq α] (p : Nat) (hp : 1 < p)
    (l₁ l₂ : List α) (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (hsame : ∀ x, x ∈ l₁ ↔ x ∈ l₂) (f : α → Fp p) :
    fprod p hp l₁ f = fprod p hp l₂ f := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      exfalso
      have := (hsame y).mpr (List.mem_cons_self ..)
      cases this
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd₁
    have hx2 : x ∈ l₂ := (hsame x).mp (List.mem_cons_self ..)
    rw [fprod, fprod_erase p hp l₂ x hx2 f]
    congr 1
    apply ih (l₂.erase x) hnd₁.2 (hnd₂.erase x)
    intro y
    constructor
    · intro hy
      have hne : y ≠ x := fun heq => hnd₁.1 (heq ▸ hy)
      have hy2 : y ∈ l₂ := (hsame y).mp (List.mem_cons_of_mem x hy)
      exact (List.mem_erase_of_ne hne).mpr hy2
    · intro hy
      have hne : y ≠ x := fun heq => by
        subst heq
        exact List.Nodup.not_mem_erase hnd₂ hy
      have hy2 : y ∈ l₂ := List.mem_of_mem_erase hy
      have hy1 : y ∈ x :: xs := (hsame y).mpr hy2
      rcases List.mem_cons.mp hy1 with rfl | h'
      · exact absurd rfl hne
      · exact h'

/-- Elementary filter partition identity (zero Mathlib). -/
theorem length_filter_add_not {α : Type} (l : List α) (P : α → Bool) :
    (l.filter P).length + (l.filter (fun x => !P x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases h : P x <;> simp [h] <;> omega

/-- Injectivity preserves `List.Nodup` under `List.map` (zero Mathlib). -/
theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    exact hnd.1 (hinj y x hfy ▸ hy)

/-- Nonzero elements of `𝔽_p`: `[1, 2, ..., p - 1]`. -/
def nzList (p : Nat) : List (Fp p) :=
  (List.finRange p).filter (fun x => x.val != 0)

theorem mem_nzList {p : Nat} {x : Fp p} : x ∈ nzList p ↔ x.val ≠ 0 := by
  simp [nzList, List.mem_filter, List.mem_finRange]

theorem nodup_nzList (p : Nat) : (nzList p).Nodup :=
  (List.nodup_finRange p).filter _

theorem length_nzList {p : Nat} (hp : 0 < p) : (nzList p).length = p - 1 := by
  have hpart := length_filter_add_not (List.finRange p) (fun x : Fp p => x.val != 0)
  have hzero_list : (List.finRange p).filter (fun x : Fp p => !(x.val != 0)) = [⟨0, hp⟩] := by
    have hnd : ((List.finRange p).filter (fun x : Fp p => !(x.val != 0))).Nodup :=
      (List.nodup_finRange p).filter _
    have hmem : ∀ x : Fp p, x ∈ (List.finRange p).filter (fun x : Fp p => !(x.val != 0)) ↔ x = ⟨0, hp⟩ := by
      intro x
      simp only [List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true']
      constructor
      · intro hv
        have h0 : x.val = 0 := by
          cases hbeq : (x.val == 0)
          · exfalso; simp [bne, hbeq] at hv
          · exact beq_iff_eq.mp hbeq
        exact Fin.ext h0
      · intro hx; subst hx; rfl
    cases hl : (List.finRange p).filter (fun x : Fp p => !(x.val != 0)) with
    | nil =>
      have := (hmem ⟨0, hp⟩).mpr rfl
      rw [hl] at this; cases this
    | cons a as =>
      have ha : a = ⟨0, hp⟩ := (hmem a).mp (by rw [hl]; exact List.mem_cons_self ..)
      subst ha
      cases as with
      | nil => rfl
      | cons b bs =>
        have hb : b = ⟨0, hp⟩ := (hmem b).mp (by rw [hl]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
        subst hb
        rw [hl, List.nodup_cons] at hnd
        exact absurd (List.mem_cons_self ..) hnd.1
  rw [hzero_list, List.length_finRange] at hpart
  simp only [nzList, List.length_singleton] at *
  omega

/-- Constructive surjectivity of multiplication by `a ≠ 0` on `nzList p` (via pigeonhole on `Nodup`). -/
theorem mul_nz_surj {p : Nat} (hp : IsPrimeNat p) {a : Fp p}
    (ha : a ≠ fpZero p (isPrimeNat_pos hp)) (y : Fp p) (hy : y.val ≠ 0) :
    ∃ x ∈ nzList p, fpMul a x = y := by
  let L := (nzList p).map (fpMul a)
  have hnd : L.Nodup :=
    nodup_map_of_inj (fun x₁ x₂ h => fpMul_left_cancel hp ha h) (nodup_nzList p)
  have hsub : ∀ z ∈ L, z ∈ nzList p := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    rw [mem_nzList] at hx ⊢
    intro h0
    have hmul0 : fpMul a x = fpZero p (isPrimeNat_pos hp) := Fin.ext h0
    rcases fpMul_eq_zero hp hmul0 with ha0 | hx0
    · exact ha ha0
    · exact hx (congrArg Fin.val hx0)
  have hlen : L.length = (nzList p).length := List.length_map _
  have hmemL : y ∈ L := by
    by_cases h : y ∈ L
    · exact h
    · exfalso
      have hnd' : (y :: L).Nodup := List.nodup_cons.mpr ⟨h, hnd⟩
      have hsub' : ∀ z ∈ y :: L, z ∈ nzList p := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact mem_nzList.mpr hy
        · exact hsub z hz'
      have hle : (y :: L).length ≤ (nzList p).length :=
        List.Nodup.length_le_of_subset hnd' hsub'
      simp only [List.length_cons, hlen] at hle
      omega
  exact List.mem_map.mp hmemL

/-- Constructive existence and validity of `fpInv` in `𝔽_p`. -/
theorem fpMul_inv_cancel {p : Nat} (hp : IsPrimeNat p) {a : Fp p}
    (ha : a ≠ fpZero p (isPrimeNat_pos hp)) :
    fpMul a (fpInv p (isPrimeNat_pos hp) a) = fpOne p (isPrimeNat_gt_one hp) := by
  have hp1 := isPrimeNat_gt_one hp
  obtain ⟨x, _, hx⟩ := mul_nz_surj hp ha (fpOne p hp1) (by simp [fpOne])
  apply fpInvSearch_spec hp1 a p
  exact ⟨x.val, x.isLt, x.isLt, congrArg Fin.val hx⟩

theorem fpInv_mul_cancel {p : Nat} (hp : IsPrimeNat p) {a : Fp p}
    (ha : a ≠ fpZero p (isPrimeNat_pos hp)) :
    fpMul (fpInv p (isPrimeNat_pos hp) a) a = fpOne p (isPrimeNat_gt_one hp) := by
  rw [fpMul_comm]; exact fpMul_inv_cancel hp ha

/-- **Fermat's Little Theorem in `𝔽_p`** (constructive, zero Mathlib, zero `Classical.choice`). -/
theorem fpPow_pred_eq_one {p : Nat} (hp : IsPrimeNat p) {a : Fp p}
    (ha : a ≠ fpZero p (isPrimeNat_pos hp)) :
    fpPow p (isPrimeNat_gt_one hp) a (p - 1) = fpOne p (isPrimeNat_gt_one hp) := by
  have hp0 := isPrimeNat_pos hp
  have hp1 := isPrimeNat_gt_one hp
  let L := (nzList p).map (fpMul a)
  have hndL : L.Nodup :=
    nodup_map_of_inj (fun x₁ x₂ h => fpMul_left_cancel hp ha h) (nodup_nzList p)
  have hsame : ∀ z, z ∈ L ↔ z ∈ nzList p := by
    intro z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      rw [mem_nzList] at hx ⊢
      intro h0
      rcases fpMul_eq_zero hp (Fin.ext h0 : fpMul a x = fpZero p hp0) with ha0 | hx0
      · exact ha ha0
      · exact hx (congrArg Fin.val hx0)
    · intro hz
      obtain ⟨x, hx, hax⟩ := mul_nz_surj hp ha z (mem_nzList.mp hz)
      exact List.mem_map.mpr ⟨x, hx, hax⟩
  have hprod_eq : fprod p hp1 L id = fprod p hp1 (nzList p) id :=
    fprod_eq_of_nodup_same_mem p hp1 L (nzList p) hndL (nodup_nzList p) hsame id
  have hprod_L : fprod p hp1 L id =
      fpMul (fpPow p hp1 a (p - 1)) (fprod p hp1 (nzList p) id) := by
    dsimp [L]
    rw [fprod_map]
    change fprod p hp1 (nzList p) (fun x => fpMul a (id x)) = _
    rw [fprod_mul p hp1 (nzList p) (fun _ => a) id, fprod_const, length_nzList hp0]
  have hnz : fprod p hp1 (nzList p) id ≠ fpZero p hp0 := by
    apply fprod_ne_zero hp
    intro x hx h0
    exact (mem_nzList.mp hx) (congrArg Fin.val h0)
  have hcomb : fpMul (fprod p hp1 (nzList p) id) (fpPow p hp1 a (p - 1)) =
      fpMul (fprod p hp1 (nzList p) id) (fpOne p hp1) := by
    rw [fpMul_comm, ← hprod_L, hprod_eq, fpMul_one hp1]
  exact fpMul_left_cancel hp hnz hcomb

/-- Universal Frobenius/Fermat identity: `a^p = a` for EVERY `a ∈ 𝔽_p`. -/
theorem fpPow_prime_eq_self {p : Nat} (hp : IsPrimeNat p) (a : Fp p) :
    fpPow p (isPrimeNat_gt_one hp) a p = a := by
  have hp0 := isPrimeNat_pos hp
  have hp1 := isPrimeNat_gt_one hp
  by_cases ha : a = fpZero p hp0
  · subst ha
    exact fpPow_zero_base hp1 hp0
  · have hsplit : p = 1 + (p - 1) := by omega
    calc
      fpPow p hp1 a p = fpPow p hp1 a (1 + (p - 1)) := congrArg (fpPow p hp1 a) hsplit
      _ = fpMul (fpPow p hp1 a 1) (fpPow p hp1 a (p - 1)) := fpPow_add hp1 a 1 (p - 1)
      _ = fpMul (fpPow p hp1 a 1) (fpOne p hp1) := by rw [fpPow_pred_eq_one hp ha]
      _ = a := by simp [fpPow, fpMul_one hp1]

/-- Fermat exponent reduction for any `k ≥ p`: `a^k = a^(k - (p - 1))`! -/
theorem fpPow_reduce {p : Nat} (hp : IsPrimeNat p) (a : Fp p) {k : Nat} (hk : p ≤ k) :
    fpPow p (isPrimeNat_gt_one hp) a k = fpPow p (isPrimeNat_gt_one hp) a (k - (p - 1)) := by
  have hp0 := isPrimeNat_pos hp
  have hp1 := isPrimeNat_gt_one hp
  have heq : k = (p - 1) + (k - (p - 1)) := by omega
  have hpos : 0 < k - (p - 1) := by omega
  by_cases ha : a = fpZero p hp0
  · subst ha
    rw [fpPow_zero_base hp1 (by omega), fpPow_zero_base hp1 hpos]
  · calc
      fpPow p hp1 a k = fpPow p hp1 a ((p - 1) + (k - (p - 1))) := congrArg (fpPow p hp1 a) heq
      _ = fpMul (fpPow p hp1 a (p - 1)) (fpPow p hp1 a (k - (p - 1))) := fpPow_add hp1 a (p - 1) (k - (p - 1))
      _ = fpMul (fpOne p hp1) (fpPow p hp1 a (k - (p - 1))) := by rw [fpPow_pred_eq_one hp ha]
      _ = fpPow p hp1 a (k - (p - 1)) := fpOne_mul hp1 _

/-- Exact indicator polynomial on `𝔽_p`: `1 - a^(p-1)` equals `1` if `a = 0`, `0` if `a ≠ 0`. -/
def fpIndZero {p : Nat} (hp : 1 < p) (a : Fp p) : Fp p :=
  fpSub (fpOne p hp) (fpPow p hp a (p - 1))

theorem fpIndZero_zero {p : Nat} (hp : IsPrimeNat p) :
    fpIndZero (isPrimeNat_gt_one hp) (fpZero p (isPrimeNat_pos hp)) =
    fpOne p (isPrimeNat_gt_one hp) := by
  have hp1 := isPrimeNat_gt_one hp
  unfold fpIndZero
  rw [fpPow_zero_base hp1 (by omega)]
  apply Fin.ext
  simp [fpSub, fpAdd, fpNeg, fpZero, fpOne, Nat.mod_eq_of_lt hp1]

theorem fpIndZero_ne_zero {p : Nat} (hp : IsPrimeNat p) {a : Fp p}
    (ha : a ≠ fpZero p (isPrimeNat_pos hp)) :
    fpIndZero (isPrimeNat_gt_one hp) a = fpZero p (isPrimeNat_pos hp) := by
  unfold fpIndZero
  rw [fpPow_pred_eq_one hp ha, fpSub_self (isPrimeNat_pos hp)]

/-- Decidable small-prime checker: proves `IsPrimeNat p` from a boolean divisor scan. -/
def isPrimeBool (p : Nat) : Bool :=
  2 ≤ p && (List.range (p + 1)).all (fun d => d == 0 || p % d != 0 || d == 1 || d == p)

theorem isPrimeNat_of_bool {p : Nat} (h : isPrimeBool p = true) : IsPrimeNat p := by
  unfold isPrimeBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  refine ⟨h.1, fun d hd => ?_⟩
  have hp0 : 0 < p := by omega
  have hd_le : d ≤ p := Nat.le_of_dvd hp0 hd
  have hd_pos : d ≠ 0 := by
    intro h0; subst h0; rcases hd with ⟨k, hk⟩; simp at hk; omega
  have hmod : p % d = 0 := Nat.mod_eq_zero_of_dvd hd
  have hall := h.2 d (by omega)
  rcases hall with ((h0 | hne) | h1) | hp_eq
  · exact absurd h0 hd_pos
  · exact absurd hmod hne
  · exact Or.inl h1
  · exact Or.inr hp_eq

/-- Prime certificates for small odd primes. -/
theorem prime_3 : IsPrimeNat 3 := isPrimeNat_of_bool (by decide)
theorem prime_5 : IsPrimeNat 5 := isPrimeNat_of_bool (by decide)
theorem prime_7 : IsPrimeNat 7 := isPrimeNat_of_bool (by decide)
theorem prime_11 : IsPrimeNat 11 := isPrimeNat_of_bool (by decide)
theorem prime_13 : IsPrimeNat 13 := isPrimeNat_of_bool (by decide)

end GradedSliceRank
