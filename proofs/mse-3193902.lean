import OMAStatements.S_mse_3193902

import Mathlib

/-!
# Math.StackExchange 3193902 with a > 1: false for b = 105

Disproof of the corrected statement. If a has d decimal digits then a^105 < 10^(105 d), so its digit sum is at most
945 d; together with 10^d ≤ 10 a this forces d ≤ 4 and a ≤ 3780. The values a = 2, ..., 3780 are checked by kernel
evaluation: a fuel-based digit sum is proved equal to the sum of `Nat.digits 10`, and a Boolean certificate (residues
mod 9 differ, or the digit sums differ) is evaluated in chunks of 200 values.
-/

namespace MSE3193902Corrected
open OMA.S_mse_3193902

-- Digit sum with explicit fuel (structural recursion, so the kernel can evaluate it).
def p51dsum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => n % 10 + p51dsum f (n / 10)

theorem p51dsum_eq : ∀ (f n : ℕ), n < 10 ^ f → p51dsum f n = (Nat.digits 10 n).sum
  | 0, n, h => by
    have h0 : n = 0 := by simpa using h
    subst h0
    simp [p51dsum]
  | f + 1, n, h => by
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      have h1 := p51dsum_eq f 0 (by positivity)
      simp [p51dsum, h1]
    · have h1 : n / 10 < 10 ^ f := by
        apply Nat.div_lt_of_lt_mul
        rw [pow_succ] at h
        omega
      rw [Nat.digits_def' (by norm_num) hn, List.sum_cons, p51dsum, p51dsum_eq f (n / 10) h1]

-- Boolean certificate for one value of a: a ^ 105 has at most 380 digits and either the residues mod 9 of
-- a ^ 105 and a differ, or the digit sum of a ^ 105 differs from a.
def p51ok (a : ℕ) : Bool :=
  decide (a ^ 105 < 10 ^ 380) &&
    (!((a ^ 105) % 9 == a % 9) || !(p51dsum 380 (a ^ 105) == a))

theorem p51ok_spec (a : ℕ) (h : p51ok a = true) : (Nat.digits 10 (a ^ 105)).sum ≠ a := by
  unfold p51ok at h
  rw [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨hlt, h2⟩ := h
  intro heq
  rcases h2 with h2 | h2
  · have h9 : a ^ 105 % 9 = (Nat.digits 10 (a ^ 105)).sum % 9 := Nat.modEq_nine_digits_sum (a ^ 105)
    rw [heq] at h9
    rw [Bool.not_eq_true', beq_eq_false_iff_ne] at h2
    exact h2 h9
  · rw [p51dsum_eq 380 _ hlt, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
    exact h2 heq

def p51all : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, n + 1 => p51ok lo && p51all (lo + 1) n

theorem p51all_spec : ∀ (n lo : ℕ), p51all lo n = true →
    ∀ a : ℕ, lo ≤ a → a < lo + n → (Nat.digits 10 (a ^ 105)).sum ≠ a
  | 0, lo, _, a, h1, h2 => by omega
  | n + 1, lo, h, a, h1, h2 => by
    rw [p51all, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3
      exact p51ok_spec _ h.1
    · exact p51all_spec n (lo + 1) h.2 a h3 (by omega)

-- Kernel evaluation of the certificate on 2..3780 in chunks of 200 values.
theorem p51c0 : p51all 2 200 = true := by decide +kernel
theorem p51c1 : p51all 202 200 = true := by decide +kernel
theorem p51c2 : p51all 402 200 = true := by decide +kernel
theorem p51c3 : p51all 602 200 = true := by decide +kernel
theorem p51c4 : p51all 802 200 = true := by decide +kernel
theorem p51c5 : p51all 1002 200 = true := by decide +kernel
theorem p51c6 : p51all 1202 200 = true := by decide +kernel
theorem p51c7 : p51all 1402 200 = true := by decide +kernel
theorem p51c8 : p51all 1602 200 = true := by decide +kernel
theorem p51c9 : p51all 1802 200 = true := by decide +kernel
theorem p51c10 : p51all 2002 200 = true := by decide +kernel
theorem p51c11 : p51all 2202 200 = true := by decide +kernel
theorem p51c12 : p51all 2402 200 = true := by decide +kernel
theorem p51c13 : p51all 2602 200 = true := by decide +kernel
theorem p51c14 : p51all 2802 200 = true := by decide +kernel
theorem p51c15 : p51all 3002 200 = true := by decide +kernel
theorem p51c16 : p51all 3202 200 = true := by decide +kernel
theorem p51c17 : p51all 3402 200 = true := by decide +kernel
theorem p51c18 : p51all 3602 200 = true := by decide +kernel

theorem p51fin (a : ℕ) (h1 : 1 < a) (h2 : a ≤ 3780) : (Nat.digits 10 (a ^ 105)).sum ≠ a := by
  rcases Nat.lt_or_ge a 202 with h | h
  · exact p51all_spec 200 2 p51c0 a (by omega) (by omega)
  clear h1
  have h1 := h
  clear h
  rcases Nat.lt_or_ge a 402 with h | h
  · exact p51all_spec 200 202 p51c1 a (by omega) (by omega)
  clear h1
  have h1 := h
  clear h
  rcases Nat.lt_or_ge a 602 with h | h
  · exact p51all_spec 200 402 p51c2 a (by omega) (by omega)
  clear h1
  have h1 := h
  clear h
  rcases Nat.lt_or_ge a 802 with h | h
  · exact p51all_spec 200 602 p51c3 a (by omega) (by omega)
  clear h1
  have h1 := h
  clear h
  rcases Nat.lt_or_ge a 1002 with h | h
  · exact p51all_spec 200 802 p51c4 a (by omega) (by omega)
  clear h1
  have h1 := h
  clear h
  rcases Nat.lt_or_ge a 1202 with h | h
  · exact p51all_spec 200 1002 p51c5 a (by omega) (by omega)
  clear h1
  have h1 := h
  clear h
  rcases Nat.lt_or_ge a 1402 with h | h
  · exact p51all_spec 200 1202 p51c6 a (by omega) (by omega)
  clear h1
  have h1 := h
  clear h
  rcases Nat.lt_or_ge a 1602 with h | h
  · exact p51all_spec 200 1402 p51c7 a (by omega) (by omega)
  clear h1
  have h1 := h
  clear h
  rcases Nat.lt_or_ge a 1802 with h | h
  · exact p51all_spec 200 1602 p51c8 a (by omega) (by omega)
  clear h1
  have h1 := h
  clear h
  rcases Nat.lt_or_ge a 2002 with h | h
  · exact p51all_spec 200 1802 p51c9 a (by omega) (by omega)
  clear h1
  have h1 := h
  clear h
  rcases Nat.lt_or_ge a 2202 with h | h
  · exact p51all_spec 200 2002 p51c10 a (by omega) (by omega)
  clear h1
  have h1 := h
  clear h
  rcases Nat.lt_or_ge a 2402 with h | h
  · exact p51all_spec 200 2202 p51c11 a (by omega) (by omega)
  clear h1
  have h1 := h
  clear h
  rcases Nat.lt_or_ge a 2602 with h | h
  · exact p51all_spec 200 2402 p51c12 a (by omega) (by omega)
  clear h1
  have h1 := h
  clear h
  rcases Nat.lt_or_ge a 2802 with h | h
  · exact p51all_spec 200 2602 p51c13 a (by omega) (by omega)
  clear h1
  have h1 := h
  clear h
  rcases Nat.lt_or_ge a 3002 with h | h
  · exact p51all_spec 200 2802 p51c14 a (by omega) (by omega)
  clear h1
  have h1 := h
  clear h
  rcases Nat.lt_or_ge a 3202 with h | h
  · exact p51all_spec 200 3002 p51c15 a (by omega) (by omega)
  clear h1
  have h1 := h
  clear h
  rcases Nat.lt_or_ge a 3402 with h | h
  · exact p51all_spec 200 3202 p51c16 a (by omega) (by omega)
  clear h1
  have h1 := h
  clear h
  rcases Nat.lt_or_ge a 3602 with h | h
  · exact p51all_spec 200 3402 p51c17 a (by omega) (by omega)
  clear h1
  have h1 := h
  clear h
  exact p51all_spec 200 3602 p51c18 a (by omega) (by omega)

theorem p51pow (d : ℕ) (h : 5 ≤ d) : 9450 * d < 10 ^ d := by
  induction d, h using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    rw [pow_succ]
    omega

-- A solution a > 1 has d digits with a at most 9 * 105 * d, which forces d at most 4.
theorem p51bound (a : ℕ) (h1 : 1 < a) (h : (Nat.digits 10 (a ^ 105)).sum = a) : a ≤ 3780 := by
  have h2 : a < 10 ^ (Nat.digits 10 a).length := Nat.lt_base_pow_length_digits (by norm_num)
  have h3 : 10 ^ (Nat.digits 10 a).length ≤ 10 * a :=
    Nat.base_pow_length_digits_le 10 a (by norm_num) (by omega)
  generalize (Nat.digits 10 a).length = d at h2 h3
  have h4 : a ^ 105 < 10 ^ (d * 105) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left h2 (by norm_num)
  have h5 : (Nat.digits 10 (a ^ 105)).length ≤ d * 105 :=
    (Nat.digits_length_le_iff (by norm_num) _).mpr h4
  have h6 : (Nat.digits 10 (a ^ 105)).sum ≤ (Nat.digits 10 (a ^ 105)).length • 9 :=
    List.sum_le_card_nsmul _ 9 (fun x hx => Nat.le_of_lt_succ (Nat.digits_lt_base (by norm_num) hx))
  rw [h, smul_eq_mul] at h6
  by_contra hc
  have h8 : 5 ≤ d := by omega
  have h9 := p51pow d h8
  omega

end MSE3193902Corrected

open OMA.S_mse_3193902 MSE3193902Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_3193902.main) := by
  intro h
  obtain ⟨a, ha1, ha2⟩ := h 105 (by norm_num)
  exact p51fin a ha1 (p51bound a ha1 ha2) ha2
