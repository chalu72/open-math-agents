import OMAStatements.S_oeis_a003477

import Mathlib

/-!
# OEIS A003477: a(n) = A077854(n) + 2 (a(n-3) + ... + a(0))

With `A = 1/((1-2x)(1+x^2)(1-x-2x^3))` and `B = 1/((1-2x)(1+x^2)(1-x))`, cancelling the common
factor gives `A (1 - x - 2x^3) = B (1 - x)`. Comparing coefficients: `a - b` agrees at 0, 1, 2 and
`(a - b)(m+3) = (a - b)(m+2) + 2 a(m)`, which sums to the identity.
-/

namespace A003477Corrected
open OMA.S_oeis_a003477 PowerSeries Finset


noncomputable def F : ℤ⟦X⟧ := (1 - C 2 * X) * (1 + X ^ 2) * (1 - X - C 2 * X ^ 3)
noncomputable def S : ℤ⟦X⟧ := (1 - C 2 * X) * (1 + X ^ 2) * (1 - X)

lemma a_def (n : ℕ) : a n = coeff n (invOfUnit F 1) := rfl
lemma b_def (n : ℕ) : b n = coeff n (invOfUnit S 1) := rfl

lemma hF : F * invOfUnit F 1 = 1 := mul_invOfUnit F 1 (by simp [F])
lemma hS : S * invOfUnit S 1 = 1 := mul_invOfUnit S 1 (by simp [S])

/-- `A (1 - x - 2x^3) = B (1 - x)` for the two generating functions. -/
lemma key : invOfUnit F 1 * (1 - X - C 2 * X ^ 3) = invOfUnit S 1 * (1 - X) := by
  have hc : ((1 - C 2 * X) * (1 + X ^ 2) : ℤ⟦X⟧) ≠ 0 := by
    intro h
    have h0 := congrArg constantCoeff h
    simp at h0
  apply mul_left_cancel₀ hc
  have e1 : (1 - C 2 * X) * (1 + X ^ 2) * (invOfUnit F 1 * (1 - X - C 2 * X ^ 3)) =
      F * invOfUnit F 1 := by
    generalize invOfUnit F 1 = A
    rw [F]
    ring
  have e2 : (1 - C 2 * X) * (1 + X ^ 2) * (invOfUnit S 1 * (1 - X)) = S * invOfUnit S 1 := by
    generalize invOfUnit S 1 = B
    rw [S]
    ring
  rw [e1, e2, hF, hS]

lemma key' : invOfUnit F 1 - invOfUnit F 1 * X - C 2 * (invOfUnit F 1 * X ^ 3) =
    invOfUnit S 1 - invOfUnit S 1 * X := by
  have h := key
  rw [mul_sub, mul_sub, mul_one, mul_sub, mul_one, mul_left_comm] at h
  exact h

lemma step (m : ℕ) : a (m + 3) - b (m + 3) = a (m + 2) - b (m + 2) + 2 * a m := by
  have h := congrArg (coeff (m + 3)) key'
  simp only [map_sub, coeff_succ_mul_X, coeff_C_mul, coeff_mul_X_pow'] at h
  rw [if_pos (by omega), Nat.add_sub_cancel] at h
  rw [a_def, a_def, a_def, b_def, b_def]
  linarith

lemma base : a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2 := by
  have h0 := congrArg (coeff 0) key'
  have h1 := congrArg (coeff (0 + 1)) key'
  have h2 := congrArg (coeff (1 + 1)) key'
  simp only [map_sub, coeff_succ_mul_X, coeff_zero_mul_X, coeff_C_mul, coeff_mul_X_pow'] at h0 h1 h2
  norm_num at h0 h1 h2
  rw [a_def, a_def, a_def, b_def, b_def, b_def]
  refine ⟨by simp, by linarith, by linarith⟩

lemma shifted (m : ℕ) : a (m + 2) = b (m + 2) + 2 * ∑ j ∈ range m, a j := by
  induction m with
  | zero => simpa using base.2.2
  | succ m ih =>
    have h := step m
    rw [Finset.sum_range_succ]
    have e : m + 1 + 2 = m + 3 := by ring
    rw [e]
    linarith

end A003477Corrected

open OMA.S_oeis_a003477 A003477Corrected PowerSeries Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a003477.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  exact shifted m

