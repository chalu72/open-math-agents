import OMAStatements.S_oeis_a264155

import Mathlib

/-!
# A264155: least exponent k with m ∣ σ(m)^k

Witnesses 2^n · 5733 (n ≥ 2) and 2^27 · 5; least elements exist by well-ordering.
-/

namespace OeisA264155Corrected
open OMA.S_oeis_a264155

theorem p111_key (n q O : ℕ) (hn : 0 < n) (hq : Odd q) (hO : Odd O)
    (hS : ∑ d ∈ (2 ^ n * q).divisors, d = 2 * O) (hqd : q ∣ (2 * O) ^ n) :
    IsLeast {k : ℕ | 0 < k ∧ 2 ^ n * q ∣ (∑ d ∈ (2 ^ n * q).divisors, d) ^ k} n := by
  rw [hS]
  refine ⟨⟨hn, ?_⟩, ?_⟩
  · have hc : Nat.Coprime (2 ^ n) q := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hq)
    refine hc.mul_dvd_of_dvd_of_dvd ?_ hqd
    rw [mul_pow]
    exact Dvd.dvd.mul_right (dvd_refl _) _
  · rintro k ⟨_, hk⟩
    have h1 : 2 ^ n ∣ 2 ^ k * O ^ k := by
      rw [← mul_pow]
      exact (Dvd.intro q rfl).trans hk
    have hc : Nat.Coprime (2 ^ n) (O ^ k) := Nat.Coprime.pow _ _ (Nat.coprime_two_left.mpr hO)
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp (hc.dvd_of_dvd_mul_right h1)

theorem p111_odd (n : ℕ) : Odd (∑ d ∈ (2 ^ n).divisors, d) := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction n with
  | zero => exact odd_one
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact Odd.add_even ih (Nat.even_pow.mpr ⟨even_two, n.succ_ne_zero⟩)

theorem p111_s5733 : ∑ d ∈ Nat.divisors 5733, d = 10374 := by
  have h : (5733 : ℕ) = 9 * (49 * 13) := by norm_num
  have h9 : ∑ d ∈ Nat.divisors 9, d = 13 := by decide
  have h49 : ∑ d ∈ Nat.divisors 49, d = 57 := by decide
  have h13 : ∑ d ∈ Nat.divisors 13, d = 14 := by decide
  rw [h, Nat.Coprime.sum_divisors_mul (by norm_num), Nat.Coprime.sum_divisors_mul (by norm_num),
    h9, h49, h13]

theorem p111_w1 (n : ℕ) (hn : 1 < n) : Qualifies n (2 ^ n * 5733) := by
  refine ⟨by positivity, ?_⟩
  have hS : ∑ d ∈ (2 ^ n * 5733).divisors, d = 2 * ((∑ d ∈ (2 ^ n).divisors, d) * 5187) := by
    rw [Nat.Coprime.sum_divisors_mul (Nat.Coprime.pow_left _ (by norm_num)), p111_s5733]
    ring
  refine p111_key n 5733 _ (by omega) (by decide) (Odd.mul (p111_odd n) (by decide)) hS ?_
  have h1 : (5733 : ℕ) ∣ 10374 ^ 2 := by norm_num
  have h2 : (10374 : ℕ) ∣ 2 * ((∑ d ∈ (2 ^ n).divisors, d) * 5187) :=
    ⟨∑ d ∈ (2 ^ n).divisors, d, by ring⟩
  exact h1.trans ((pow_dvd_pow_of_dvd h2 2).trans (pow_dvd_pow _ hn))

theorem p111_w5 (n : ℕ) (hn : 0 < n) (h5 : 5 ∣ ∑ i ∈ Finset.range (n + 1), 2 ^ i) :
    Qualifies n (2 ^ n * 5) := by
  refine ⟨by positivity, ?_⟩
  have h6 : ∑ d ∈ Nat.divisors 5, d = 6 := by decide
  have hS : ∑ d ∈ (2 ^ n * 5).divisors, d = 2 * ((∑ d ∈ (2 ^ n).divisors, d) * 3) := by
    rw [Nat.Coprime.sum_divisors_mul (Nat.Coprime.pow_left _ (by norm_num)), h6]
    ring
  refine p111_key n 5 _ hn (by decide) (Odd.mul (p111_odd n) (by decide)) hS ?_
  have h1 : (5 : ℕ) ∣ ∑ d ∈ (2 ^ n).divisors, d := by
    rw [Nat.sum_divisors_prime_pow Nat.prime_two]
    exact h5
  exact (h1.trans ⟨2 * 3, by ring⟩).trans (dvd_pow_self _ hn.ne')

theorem p111_five : 5 ∣ ∑ i ∈ Finset.range (27 + 1), 2 ^ i := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem p111_least (n m0 : ℕ) (h : Qualifies n m0) :
    ∃ a : ℕ, IsLeast {m : ℕ | Qualifies n m} a ∧ a ≤ m0 := by
  classical
  exact ⟨Nat.find ⟨m0, h⟩, ⟨Nat.find_spec ⟨m0, h⟩, fun m hm => Nat.find_min' _ hm⟩,
    Nat.find_min' _ h⟩

end OeisA264155Corrected

open OMA.S_oeis_a264155 OeisA264155Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a264155.main := by
  refine ⟨fun n hn => ?_, p111_least 27 _ (p111_w5 27 (by norm_num) p111_five)⟩
  obtain ⟨a, ha, -⟩ := p111_least n _ (p111_w1 n hn)
  exact ⟨a, ha⟩
