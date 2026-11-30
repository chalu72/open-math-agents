import OMAStatements.S_oeis_a301708
import Mathlib

/-!
# A301708: Barker's closed form for n ≥ 1, proved from the generating function

Let `c(0) = 1` and `c(n) = (22 n + s(n)) / 4` for `n ≥ 1`, where `s` has period 4 with values
`0, 2, 0, -2` (this is `i ((-i)^n - i^n) = 2 sin(n π / 2)`). The series `Σ c(n) x^n` multiplied by
the denominator `(x^2 + 1)(x - 1)^2 = 1 - 2x + 2x^2 - 2x^3 + x^4` is the numerator
`x^4 + 4x^3 + x^2 + 4x + 1` (`key`): the five lowest coefficients are checked directly, and for
`n ≥ 5` the linear part cancels and the periodic part cancels because `s(k + 2) = -s(k)`.
Hence `a(n) = c(n)` for every `n`, which is the closed form for `n ≥ 1`.
-/

namespace A301708Corrected

open OMA.S_oeis_a301708 PowerSeries

/-- The periodic part `2 sin(n π / 2)`: 0, 2, 0, -2. -/
def s (n : ℕ) : ℚ := if n % 4 = 1 then 2 else if n % 4 = 3 then -2 else 0

/-- The closed form, with the initial term 1. -/
def c (n : ℕ) : ℚ := if n = 0 then 1 else (22 * (n : ℚ) + s n) / 4

lemma lit (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k) := (map_ofNat C k).symm

lemma s_add_two (k : ℕ) : s (k + 2) = -s k := by
  unfold s
  have h : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases h with h | h | h | h
  · have h' : (k + 2) % 4 = 2 := by omega
    simp [h, h']
  · have h' : (k + 2) % 4 = 3 := by omega
    simp [h, h']
  · have h' : (k + 2) % 4 = 0 := by omega
    simp [h, h']
  · have h' : (k + 2) % 4 = 1 := by omega
    simp [h, h']

lemma c_pos (k : ℕ) : c (k + 1) = (22 * ((k + 1 : ℕ) : ℚ) + s (k + 1)) / 4 := by
  simp [c]

/-- The closed form satisfies the equation of the generating function. -/
lemma key : (mk c : ℚ⟦X⟧) * ((X ^ 2 + 1) * (X - 1) ^ 2) = X ^ 4 + 4 * X ^ 3 + X ^ 2 + 4 * X + 1 := by
  have hC2 : (C 2 : ℚ⟦X⟧) = 2 := (lit 2).symm
  have hC4 : (C 4 : ℚ⟦X⟧) = 4 := (lit 4).symm
  rw [show ((X ^ 2 + 1) * (X - 1) ^ 2 : ℚ⟦X⟧) = 1 - C 2 * X ^ 1 + C 2 * X ^ 2 - C 2 * X ^ 3 + X ^ 4 by
        rw [hC2]; ring,
      show (X ^ 4 + 4 * X ^ 3 + X ^ 2 + 4 * X + 1 : ℚ⟦X⟧) = X ^ 4 + C 4 * X ^ 3 + X ^ 2 + C 4 * X ^ 1 + 1 by
        rw [hC4]; ring,
      show (mk c : ℚ⟦X⟧) * (1 - C 2 * X ^ 1 + C 2 * X ^ 2 - C 2 * X ^ 3 + X ^ 4) =
        mk c - C 2 * (mk c * X ^ 1) + C 2 * (mk c * X ^ 2) - C 2 * (mk c * X ^ 3) + mk c * X ^ 4 by ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_one]
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n <;> simp [c, s] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have F1 : m + 5 - 1 = m + 4 := by omega
    have F2 : m + 5 - 2 = m + 3 := by omega
    have F3 : m + 5 - 3 = m + 2 := by omega
    have F4 : m + 5 - 4 = m + 1 := by omega
    have L1 : 1 ≤ m + 5 := by omega
    have L2 : 2 ≤ m + 5 := by omega
    have L3 : 3 ≤ m + 5 := by omega
    have L4 : 4 ≤ m + 5 := by omega
    have N0 : ¬ (m + 5 = 0) := by omega
    have N2 : ¬ (m + 5 = 2) := by omega
    have N4 : ¬ (m + 5 = 4) := by omega
    simp only [F1, F2, F3, F4, L1, L2, L3, L4, N0, N2, N4, if_true, if_false]
    simp only [coeff_C, show ¬ (m + 2 = 0) by omega, show ¬ (m + 4 = 0) by omega, if_false]
    have e3 : s (m + 3) = -s (m + 1) := s_add_two (m + 1)
    have e4 : s (m + 4) = -s (m + 2) := s_add_two (m + 2)
    have e5 : s (m + 5) = -s (m + 3) := s_add_two (m + 3)
    rw [c_pos (m + 4), c_pos (m + 3), c_pos (m + 2), c_pos (m + 1), c_pos m, e5, e4, e3]
    push_cast
    ring

lemma G_eq : (X ^ 4 + 4 * X ^ 3 + X ^ 2 + 4 * X + 1 : PowerSeries ℚ) * ((X ^ 2 + 1) * (X - 1) ^ 2)⁻¹
    = mk c := by
  rw [← key, mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), mul_one]

lemma a_eq (n : ℕ) : a n = c n := by
  unfold a
  rw [G_eq, coeff_mk]

lemma I_part (n : ℕ) :
    Complex.I * ((-Complex.I) ^ n - Complex.I ^ n) = ((s n : ℚ) : ℂ) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have h4' : (-Complex.I) ^ 4 = 1 := by
    rw [neg_pow, h4]; norm_num
  have hs : s (4 * q + r) = s r := by
    unfold s
    have : (4 * q + r) % 4 = r % 4 := by omega
    rw [this]
  rw [hs, pow_add, pow_add, pow_mul, pow_mul, h4, h4', one_pow, one_mul, one_mul]
  interval_cases r
  · simp [s]
  · simp [s]
    ring_nf
    simp [Complex.I_sq]
  · simp [s, Complex.I_sq]
  · simp [s]
    have h3 : Complex.I ^ 3 = -Complex.I := by
      rw [pow_succ, Complex.I_sq]; ring
    rw [neg_pow, h3]
    ring_nf
    simp [Complex.I_sq]


end A301708Corrected

open OMA.S_oeis_a301708 PowerSeries A301708Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a301708.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a_eq, c_pos, I_part]
  push_cast
  ring
