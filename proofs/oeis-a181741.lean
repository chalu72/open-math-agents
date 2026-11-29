import OMAStatements.S_oeis_a181741
import Mathlib

/-!
# A181741: primes of the form 2^t - 2^k - 1 (k >= 1), proof of the corrected conjecture

Mathar's conjecture: the sequence is the set of primes in A081118 (the first n numbers with
exactly n binary ones, for each n), and the set of primes other than 2 in A089633 (numbers
with at most one binary zero).

Outline. Everything is read off the last binary digit: `ones (2q) = ones q`,
`ones (2q+1) = ones q + 1`, `zeros (2q) = zeros q + 1`, `zeros (2q+1) = zeros q`.
* `zeros m = 0` iff `m + 1 = 2^n`; `zeros m = 1` iff `m + 1 + 2^k = 2^T` with `k + 2 <= T`.
* A number below `2^(n+1)` has `n` binary ones iff it is `2^(n+1) - 1 - 2^i` with `i <= n`
  (`form_of_ones`, `ones_of_form`).
* A081118: if `m = 2^(n+1) - 1 - 2^k` with `1 <= k <= n`, the numbers below `m` with `n` ones
  are among the `n - k` numbers `2^(n+1) - 1 - 2^i`, `k < i <= n`, so there are fewer than `n`.
  Conversely, if fewer than `n` numbers below `m` have `n = ones m` ones, then `m` is at most
  `2^(n+1) - 3` (otherwise the `n` numbers `2^(n+1) - 1 - 2^i`, `1 <= i <= n`, are all below
  `m`), hence `m = 2^(n+1) - 1 - 2^i` with `1 <= i <= n`.
-/

namespace A181741Corrected

open OMA.S_oeis_a181741

/-! ### Binary digits, one digit at a time -/

theorem ones_zero : ones 0 = 0 := by simp [ones]
theorem zeros_zero : zeros 0 = 0 := by simp [zeros]

theorem ones_two_mul (q : ℕ) (hq : 0 < q) : ones (2 * q) = ones q := by
  unfold ones
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : 2 * q % 2 = 0 := by omega
  have h2 : 2 * q / 2 = q := by omega
  rw [h1, h2]; simp

theorem ones_two_mul_add_one (q : ℕ) : ones (2 * q + 1) = ones q + 1 := by
  unfold ones
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * q + 1) % 2 = 1 := by omega
  have h2 : (2 * q + 1) / 2 = q := by omega
  rw [h1, h2]; simp

theorem zeros_two_mul (q : ℕ) (hq : 0 < q) : zeros (2 * q) = zeros q + 1 := by
  unfold zeros
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : 2 * q % 2 = 0 := by omega
  have h2 : 2 * q / 2 = q := by omega
  rw [h1, h2]; simp

theorem zeros_two_mul_add_one (q : ℕ) : zeros (2 * q + 1) = zeros q := by
  unfold zeros
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * q + 1) % 2 = 1 := by omega
  have h2 : (2 * q + 1) / 2 = q := by omega
  rw [h1, h2]; simp

/-! ### Numbers without a binary zero, and with exactly one -/

theorem zeros_eq_zero_iff (m : ℕ) : zeros m = 0 ↔ ∃ n : ℕ, m + 1 = 2 ^ n := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp only [Nat.mul_zero]
        exact ⟨fun _ => ⟨0, by norm_num⟩, fun _ => zeros_zero⟩
      · rw [zeros_two_mul q hq]
        constructor
        · intro h; omega
        · rintro ⟨n, hn⟩
          exfalso
          cases n with
          | zero => rw [pow_zero] at hn; omega
          | succ n => rw [pow_succ] at hn; omega
    · rw [zeros_two_mul_add_one, ih q (by omega)]
      constructor
      · rintro ⟨n, hn⟩; exact ⟨n + 1, by rw [pow_succ]; omega⟩
      · rintro ⟨n, hn⟩
        cases n with
        | zero => rw [pow_zero] at hn; omega
        | succ n => exact ⟨n, by rw [pow_succ] at hn; omega⟩

theorem zeros_eq_one_iff (m : ℕ) :
    zeros m = 1 ↔ ∃ T k : ℕ, k + 2 ≤ T ∧ m + 1 + 2 ^ k = 2 ^ T := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp only [Nat.mul_zero, zeros_zero]
        constructor
        · intro h; omega
        · rintro ⟨T, k, hk, h⟩
          exfalso
          obtain ⟨d, rfl⟩ : ∃ d, T = k + 2 + d := ⟨T - (k + 2), by omega⟩
          have e : 2 ^ (k + 2 + d) = 4 * 2 ^ k * 2 ^ d := by ring
          have hd : 1 ≤ 2 ^ d := Nat.one_le_two_pow
          have hk' : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          nlinarith
      · rw [zeros_two_mul q hq]
        constructor
        · intro h
          have h0 : zeros q = 0 := by omega
          obtain ⟨n, hn⟩ := (zeros_eq_zero_iff q).mp h0
          cases n with
          | zero => rw [pow_zero] at hn; omega
          | succ n =>
            refine ⟨n + 1 + 1, 0, by omega, ?_⟩
            rw [pow_succ 2 (n + 1), pow_zero]; omega
        · rintro ⟨T, k, hk, h⟩
          obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
          rw [pow_succ 2 T'] at h
          cases k with
          | zero =>
            rw [pow_zero] at h
            have : zeros q = 0 := (zeros_eq_zero_iff q).mpr ⟨T', by omega⟩
            omega
          | succ k =>
            exfalso
            rw [pow_succ 2 k] at h
            omega
    · rw [zeros_two_mul_add_one, ih q (by omega)]
      constructor
      · rintro ⟨T, k, hk, h⟩
        exact ⟨T + 1, k + 1, by omega, by rw [pow_succ 2 T, pow_succ 2 k]; omega⟩
      · rintro ⟨T, k, hk, h⟩
        obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
        rw [pow_succ 2 T'] at h
        cases k with
        | zero => exfalso; rw [pow_zero] at h; omega
        | succ k =>
          refine ⟨T', k, by omega, ?_⟩
          rw [pow_succ 2 k] at h; omega

/-! ### Numbers with a given number of binary ones -/

theorem ones_lt_pow : ∀ n q : ℕ, q < 2 ^ n → ones q ≤ n ∧ (ones q = n → q + 1 = 2 ^ n) := by
  intro n
  induction n with
  | zero =>
    intro q hq
    have : q = 0 := by rw [pow_zero] at hq; omega
    subst this
    simp [ones_zero]
  | succ n ih =>
    intro q hq
    rw [pow_succ 2 n] at hq ⊢
    rcases Nat.even_or_odd' q with ⟨r, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp only [Nat.mul_zero, ones_zero]
        exact ⟨by omega, fun h => by omega⟩
      · rw [ones_two_mul r hr]
        obtain ⟨h1, _⟩ := ih r (by omega)
        exact ⟨by omega, fun h => by omega⟩
    · rw [ones_two_mul_add_one]
      obtain ⟨h1, h2⟩ := ih r (by omega)
      refine ⟨by omega, fun h => ?_⟩
      have := h2 (by omega)
      omega

theorem ones_of_succ_eq_pow : ∀ n q : ℕ, q + 1 = 2 ^ n → ones q = n := by
  intro n
  induction n with
  | zero =>
    intro q h
    have : q = 0 := by rw [pow_zero] at h; omega
    subst this
    exact ones_zero
  | succ n ih =>
    intro q h
    rw [pow_succ 2 n] at h
    obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r + 1 := ⟨(q - 1) / 2, by omega⟩
    rw [ones_two_mul_add_one, ih r (by omega)]

/-- A number below `2^(n+1)` with `n` binary ones is `2^(n+1) - 1 - 2^i` for some `i ≤ n`. -/
theorem form_of_ones : ∀ n j : ℕ, j < 2 ^ (n + 1) → ones j = n →
    ∃ i, i ≤ n ∧ j + 1 + 2 ^ i = 2 ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro j hj h
    have hj' : j < 2 := by simpa using hj
    interval_cases j
    · exact ⟨0, le_rfl, by norm_num⟩
    · exfalso
      have h1 : ones 1 = 1 := by simpa [ones_zero] using ones_two_mul_add_one 0
      omega
  | succ n ih =>
    intro j hj h
    rw [pow_succ 2 (n + 1)] at hj
    rcases Nat.even_or_odd' j with ⟨r, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp only [Nat.mul_zero, ones_zero] at h; omega
      · rw [ones_two_mul r hr] at h
        have hr' : r < 2 ^ (n + 1) := by omega
        have := (ones_lt_pow (n + 1) r hr').2 h
        exact ⟨0, by omega, by rw [pow_succ 2 (n + 1), pow_zero]; omega⟩
    · rw [ones_two_mul_add_one] at h
      obtain ⟨i, hi, he⟩ := ih r (by omega) (by omega)
      exact ⟨i + 1, by omega, by rw [pow_succ 2 (n + 1), pow_succ 2 i]; omega⟩

/-- Conversely `2^(n+1) - 1 - 2^i` with `i ≤ n` has `n` binary ones. -/
theorem ones_of_form : ∀ n i j : ℕ, i ≤ n → j + 1 + 2 ^ i = 2 ^ (n + 1) → ones j = n := by
  intro n
  induction n with
  | zero =>
    intro i j hi h
    have hi0 : i = 0 := by omega
    subst hi0
    have hj : j = 0 := by norm_num at h; omega
    subst hj
    exact ones_zero
  | succ n ih =>
    intro i j hi h
    rw [pow_succ 2 (n + 1)] at h
    cases i with
    | zero =>
      rw [pow_zero] at h
      obtain ⟨r, rfl⟩ : ∃ r, j = 2 * r := ⟨j / 2, by omega⟩
      have hr : r + 1 = 2 ^ (n + 1) := by omega
      have hpos : 0 < r := by
        have h2 : 2 ≤ 2 ^ (n + 1) := by
          rw [pow_succ 2 n]
          have := Nat.one_le_two_pow (n := n)
          omega
        omega
      rw [ones_two_mul r hpos, ones_of_succ_eq_pow (n + 1) r hr]
    | succ i =>
      rw [pow_succ 2 i] at h
      obtain ⟨r, rfl⟩ : ∃ r, j = 2 * r + 1 := ⟨(j - 1) / 2, by omega⟩
      rw [ones_two_mul_add_one, ih i r (by omega) (by omega)]

/-! ### A081118: the first `n` numbers with `n` binary ones -/

theorem isA081118_of_form (m t k : ℕ) (hk : 1 ≤ k) (hkt : k < t)
    (h : m + 2 ^ k + 1 = 2 ^ t) : IsA081118 m := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  have hon : ones m = n := ones_of_form n k m (by omega) (by omega)
  refine ⟨by omega, ?_⟩
  rw [hon]
  have hsub : (Finset.range m).filter (fun j => ones j = n) ⊆
      (Finset.Ioc k n).image (fun i => 2 ^ (n + 1) - 1 - 2 ^ i) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hjm, hj1⟩ := hj
    have hk0 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hjlt : j < 2 ^ (n + 1) := by omega
    obtain ⟨i, hi, he⟩ := form_of_ones n j hjlt hj1
    have hlt : 2 ^ k < 2 ^ i := by omega
    have hki : k < i := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt
    rw [Finset.mem_image]
    exact ⟨i, Finset.mem_Ioc.mpr ⟨hki, hi⟩, by omega⟩
  calc ((Finset.range m).filter (fun j => ones j = n)).card
      ≤ ((Finset.Ioc k n).image (fun i => 2 ^ (n + 1) - 1 - 2 ^ i)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Ioc k n).card := Finset.card_image_le
    _ = n - k := Nat.card_Ioc k n
    _ < n := by omega

theorem form_of_isA081118 (m : ℕ) (h : IsA081118 m) :
    ∃ t k : ℕ, 1 ≤ k ∧ k < t ∧ m + 2 ^ k + 1 = 2 ^ t := by
  obtain ⟨h1, h2⟩ := h
  generalize hn : ones m = n at h1 h2
  have hpn : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
  have hbound : m + 3 ≤ 2 ^ (n + 1) := by
    by_contra hcon
    have hcon' : 2 ^ (n + 1) < m + 3 := by omega
    have hinj : Set.InjOn (fun i => 2 ^ (n + 1) - 1 - 2 ^ i) ((Finset.Icc 1 n : Finset ℕ) : Set ℕ) := by
      intro a ha b hb hab
      have ha' := Finset.mem_Icc.mp (Finset.mem_coe.mp ha)
      have hb' := Finset.mem_Icc.mp (Finset.mem_coe.mp hb)
      have ha2 : 2 ^ a ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) ha'.2
      have hb2 : 2 ^ b ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hb'.2
      have h1n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hab' : 2 ^ (n + 1) - 1 - 2 ^ a = 2 ^ (n + 1) - 1 - 2 ^ b := hab
      have : 2 ^ a = 2 ^ b := by omega
      exact Nat.pow_right_injective (le_refl 2) this
    have hsub : (Finset.Icc 1 n).image (fun i => 2 ^ (n + 1) - 1 - 2 ^ i) ⊆
        (Finset.range m).filter (fun j => ones j = n) := by
      intro j hj
      rw [Finset.mem_image] at hj
      obtain ⟨i, hi, rfl⟩ := hj
      have hi' := Finset.mem_Icc.mp hi
      have hi2 : 2 ^ i ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hi'.2
      have hi1 : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi'.1
      rw [pow_one] at hi1
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      exact ones_of_form n i _ hi'.2 (by omega)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hcard
    omega
  obtain ⟨i, hi, he⟩ := form_of_ones n m (by omega) hn
  have hi1 : 1 ≤ i := by
    by_contra hi0
    have : i = 0 := by omega
    subst this
    rw [pow_zero] at he
    omega
  exact ⟨n + 1, i, hi1, by omega, by omega⟩


end A181741Corrected

open OMA.S_oeis_a181741 A181741Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a181741.main := by
  have key : ∀ p t k : ℕ, (p : ℤ) = 2 ^ t - 2 ^ k - 1 ↔ p + 2 ^ k + 1 = 2 ^ t := by
    intro p t k
    constructor
    · intro h
      have : ((p + 2 ^ k + 1 : ℕ) : ℤ) = ((2 ^ t : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    · intro h
      have : ((p + 2 ^ k + 1 : ℕ) : ℤ) = ((2 ^ t : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at this
      linarith
  constructor
  · ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨hp, t, k, hk, he⟩
      rw [key] at he
      have hlt : 2 ^ k < 2 ^ t := by omega
      have hkt : k < t := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt
      exact ⟨hp, isA081118_of_form p t k hk hkt he⟩
    · rintro ⟨hp, hA⟩
      obtain ⟨t, k, hk, _, he⟩ := form_of_isA081118 p hA
      exact ⟨hp, t, k, hk, (key p t k).mpr he⟩
  · ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨hp, t, k, hk, he⟩
      rw [key] at he
      have hlt : 2 ^ k < 2 ^ t := by omega
      have hkt : k < t := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have hk2 : 2 ^ (k' + 1) = 2 ^ k' * 2 := pow_succ 2 k'
      have ht2 : 2 ^ (t' + 1) = 2 ^ t' * 2 := pow_succ 2 t'
      refine ⟨⟨hp, by omega⟩, ?_⟩
      unfold IsA089633
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hkt) with heq | hlt2
      · -- t = k + 1: all digits are ones
        have ht3 : 2 ^ (t' + 1) = 2 ^ (k' + 1) * 2 := by
          rw [← heq]; exact pow_succ 2 (k' + 1)
        have : zeros p = 0 := (zeros_eq_zero_iff p).mpr ⟨k' + 1, by omega⟩
        omega
      · have : zeros p = 1 :=
          (zeros_eq_one_iff p).mpr ⟨t' + 1, k' + 1, by omega, by omega⟩
        omega
    · rintro ⟨⟨hp, hp2⟩, hz⟩
      unfold IsA089633 at hz
      have h2 := hp.two_le
      rcases Nat.eq_zero_or_pos (zeros p) with h0 | hpos
      · obtain ⟨n, hn⟩ := (zeros_eq_zero_iff p).mp h0
        have hn1 : 1 ≤ n := by
          by_contra hn0
          have : n = 0 := by omega
          subst this
          rw [pow_zero] at hn
          omega
        exact ⟨hp, n + 1, n, hn1, (key p (n + 1) n).mpr (by rw [pow_succ 2 n]; omega)⟩
      · have h1 : zeros p = 1 := by omega
        obtain ⟨T, k, hk, he⟩ := (zeros_eq_one_iff p).mp h1
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this
          obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
          rw [pow_zero, pow_succ 2 T'] at he
          rcases hp.eq_two_or_odd with h | h <;> omega
        exact ⟨hp, T, k, hk1, (key p T k).mpr (by omega)⟩
