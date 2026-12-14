import OMAStatements.S_mo_64404

import Mathlib

/-!
# MathOverflow 64404: the total defect of the Hilbert function of a hypersurface is (−1)ⁿ binom(d, n + 1)

The summands vanish for k ≥ d; for k < d the summand is (−1)ⁿ binom(d − k − 1, n); the hockey-stick identity sums them.
-/

namespace MO64404Corrected
open OMA.S_mo_64404

theorem p103_prod_nat (m n : ℕ) :
    ∏ i ∈ Finset.range n, ((m : ℚ) - i) = (m.descFactorial n : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
    rcases le_or_gt n m with h | h
    · push_cast [Nat.cast_sub h]
      ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]
      simp

theorem p103_bin_nat (m n : ℕ) : binPoly n (m : ℚ) = (m.choose n : ℚ) := by
  unfold binPoly
  rw [p103_prod_nat, Nat.descFactorial_eq_factorial_mul_choose]
  have h : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  push_cast
  field_simp

theorem p103_bin_neg (j n : ℕ) :
    binPoly n ((n : ℚ) - (j + 1)) = (-1) ^ n * (j.choose n : ℚ) := by
  unfold binPoly
  have h1 : ∏ i ∈ Finset.range n, ((n : ℚ) - (j + 1) - i) =
      ∏ i ∈ Finset.range n, (fun t : ℕ => -((j : ℚ) - (t : ℚ))) (n - 1 - i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    simp only
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h1, Finset.prod_range_reflect (fun t : ℕ => -((j : ℚ) - (t : ℚ))) n, Finset.prod_neg,
    Finset.card_range, p103_prod_nat, Nat.descFactorial_eq_factorial_mul_choose]
  have h : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  push_cast
  field_simp

theorem p103_hockey (n d : ℕ) :
    ∑ k ∈ Finset.range d, (k.choose n : ℚ) = (d.choose (n + 1) : ℚ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ' d n]
    push_cast
    ring

theorem p103_term (n d k : ℕ) (hn : 1 ≤ n) :
    HF n d k - P n d k = if k < d then (-1) ^ n * ((d - 1 - k).choose n : ℚ) else 0 := by
  unfold HF P
  have e1 : (n : ℚ) + k = ((n + k : ℕ) : ℚ) := by push_cast; ring
  split_ifs with hk
  · obtain ⟨j, rfl⟩ : ∃ j, d = k + j + 1 := ⟨d - 1 - k, by omega⟩
    rw [Nat.choose_eq_zero_of_lt (by omega : n + k - (k + j + 1) < n)]
    have e2 : (n : ℚ) + k - ((k + j + 1 : ℕ) : ℚ) = (n : ℚ) - (j + 1) := by push_cast; ring
    rw [e2, e1, p103_bin_nat, p103_bin_neg, show k + j + 1 - 1 - k = j by omega]
    push_cast
    ring
  · have e2 : (n : ℚ) + k - (d : ℚ) = ((n + k - d : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e2, e1, p103_bin_nat, p103_bin_nat]
    ring

end MO64404Corrected

open OMA.S_mo_64404 MO64404Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_64404.main := by
  intro n d hn hd N hN
  rw [Finset.sum_congr rfl (fun k _ => p103_term n d k (by omega))]
  obtain ⟨e, rfl⟩ : ∃ e, N = d + e := ⟨N - d, by omega⟩
  rw [Finset.sum_range_add]
  have h2 : ∑ x ∈ Finset.range e,
      (if d + x < d then (-1) ^ n * ((d - 1 - (d + x)).choose n : ℚ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg (by omega)]
  rw [h2, add_zero]
  have h1 : ∑ x ∈ Finset.range d,
      (if x < d then (-1) ^ n * ((d - 1 - x).choose n : ℚ) else 0) =
      ∑ x ∈ Finset.range d, (-1) ^ n * ((d - 1 - x).choose n : ℚ) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [if_pos (Finset.mem_range.mp hx)]
  rw [h1, ← Finset.mul_sum, Finset.sum_range_reflect (fun x : ℕ => (x.choose n : ℚ)) d,
    p103_hockey]
