import OMAStatements.S_oeis_a274139

import Mathlib

/-!
# OEIS A274139: a(n) = 2 * A082392(n-1)^2

Write `n = 2^k * (2j + 1)`; the decomposition is unique, so the double sum defining `b (n - 1)`
has the single nonzero term `2^j`, and `a n = 2^(2j+1) = 2 * (2^j)^2`.
-/

namespace A274139Corrected
open OMA.S_oeis_a274139


/-- The decomposition `N = 2^k * (2j + 1)` is unique. -/
lemma key (N k j : ℕ) (h : 2 ^ k * (2 * j + 1) = N) :
    k = N.factorization 2 ∧ 2 * j + 1 = N / 2 ^ (N.factorization 2) := by
  subst h
  have h1 : (2 ^ k * (2 * j + 1)).factorization 2 = k := by
    rw [Nat.factorization_mul (by positivity) (by omega),
      Nat.Prime.factorization_pow Nat.prime_two]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 2 * j + 1 by omega)]
  rw [h1]
  exact ⟨rfl, (Nat.mul_div_cancel_left _ (by positivity)).symm⟩

/-- `b m` is the single term `2^j` with `m + 1 = 2^k * (2j + 1)`. -/
lemma b_eq (m j0 : ℕ) (hj0 : oddPart (m + 1) = 2 * j0 + 1) : b m = 2 ^ j0 := by
  have hdec : 2 ^ ((m + 1).factorization 2) * oddPart (m + 1) = m + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (m + 1) 2
  have hv_mem : (m + 1).factorization 2 ∈ Finset.range (m + 2) := by
    rw [Finset.mem_range]
    have h2 : 2 ^ ((m + 1).factorization 2) ≤ m + 1 := Nat.le_of_dvd (by omega) (Dvd.intro _ hdec)
    have h3 : (m + 1).factorization 2 < 2 ^ ((m + 1).factorization 2) := Nat.lt_two_pow_self
    omega
  have hj_mem : j0 ∈ Finset.range (m + 2) := by
    rw [Finset.mem_range]
    have h2 : oddPart (m + 1) ≤ m + 1 := Nat.div_le_self _ _
    omega
  have inner : ∀ k ∈ Finset.range (m + 2), k ≠ (m + 1).factorization 2 →
      (∑ j ∈ Finset.range (m + 2), if 2 ^ k * (2 * j + 1) = m + 1 then 2 ^ j else 0) = 0 := by
    intro k _ hk
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro he
    exact hk (key (m + 1) k j he).1
  have inner2 : ∀ j ∈ Finset.range (m + 2), j ≠ j0 →
      (if 2 ^ ((m + 1).factorization 2) * (2 * j + 1) = m + 1 then 2 ^ j else 0) = 0 := by
    intro j _ hj
    rw [if_neg]
    intro he
    have h2 := (key (m + 1) _ j he).2
    have e : (m + 1) / 2 ^ (m + 1).factorization 2 = 2 * j0 + 1 := hj0
    apply hj
    omega
  unfold b
  rw [Finset.sum_eq_single_of_mem _ hv_mem inner, Finset.sum_eq_single_of_mem j0 hj_mem inner2,
    if_pos (by rw [← hj0]; exact hdec)]

end A274139Corrected

open OMA.S_oeis_a274139 A274139Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a274139.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hodd : ¬ 2 ∣ oddPart (m + 1) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  obtain ⟨j0, hj0⟩ : ∃ j0, oddPart (m + 1) = 2 * j0 + 1 := ⟨oddPart (m + 1) / 2, by omega⟩
  rw [Nat.add_sub_cancel, b_eq m j0 hj0]
  unfold a
  rw [hj0]
  ring

