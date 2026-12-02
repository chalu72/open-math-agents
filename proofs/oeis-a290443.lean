import OMAStatements.S_oeis_a290443

import Mathlib

/-!
# OEIS A290443: Mathar's recurrence with the sign of the middle term corrected

a(n) = C(n) M(n-1); the recurrence is a linear combination of the Catalan and Motzkin recurrences.
-/

namespace A290443Corrected
open OMA.S_oeis_a290443


/-- `(n + 2) C(n+1) = 2 (2n + 1) C(n)` in the natural numbers. -/
lemma a290443_cat_nat (n : ℕ) : (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  have h1 : (n + 1 + 1) * catalan (n + 1) = (n + 1).centralBinom := succ_mul_catalan_eq_centralBinom (n + 1)
  have h2 : (n + 1) * catalan n = n.centralBinom := succ_mul_catalan_eq_centralBinom n
  have h3 : (n + 1) * (n + 1).centralBinom = 2 * (2 * n + 1) * n.centralBinom :=
    Nat.succ_mul_centralBinom_succ n
  have h4 : (n + 1) * ((n + 2) * catalan (n + 1)) = (n + 1) * (2 * (2 * n + 1) * catalan n) := by
    calc (n + 1) * ((n + 2) * catalan (n + 1)) = (n + 1) * (n + 1).centralBinom := by rw [← h1]
      _ = 2 * (2 * n + 1) * n.centralBinom := h3
      _ = (n + 1) * (2 * (2 * n + 1) * catalan n) := by rw [← h2]; ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h4

lemma a290443_cat (n : ℕ) :
    ((n : ℚ) + 2) * (catalan (n + 1) : ℚ) = 2 * (2 * (n : ℚ) + 1) * (catalan n : ℚ) := by
  exact_mod_cast a290443_cat_nat n

lemma a290443_mot (k : ℕ) :
    ((k : ℚ) + 4) * motzkin (k + 2) = (2 * (k : ℚ) + 5) * motzkin (k + 1) + 3 * ((k : ℚ) + 1) * motzkin k := by
  have h : motzkin (k + 2) =
      ((2 * (k : ℚ) + 5) * motzkin (k + 1) + 3 * ((k : ℚ) + 1) * motzkin k) / ((k : ℚ) + 4) := by
    rw [motzkin]
  have hk : ((k : ℚ) + 4) ≠ 0 := by positivity
  rw [h]
  field_simp

end A290443Corrected

open OMA.S_oeis_a290443 A290443Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a290443.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have e3 : a (k + 3) = (catalan (k + 3) : ℚ) * motzkin (k + 2) := rfl
  have e2 : a (k + 3 - 1) = (catalan (k + 2) : ℚ) * motzkin (k + 1) := rfl
  have e1 : a (k + 3 - 2) = (catalan (k + 1) : ℚ) * motzkin k := rfl
  have h1 : ((k : ℚ) + 4) * (catalan (k + 3) : ℚ) = 2 * (2 * (k : ℚ) + 5) * (catalan (k + 2) : ℚ) := by
    have h := a290443_cat (k + 2)
    push_cast at h
    linear_combination h
  have h2 : ((k : ℚ) + 3) * (catalan (k + 2) : ℚ) = 2 * (2 * (k : ℚ) + 3) * (catalan (k + 1) : ℚ) := by
    have h := a290443_cat (k + 1)
    push_cast at h
    linear_combination h
  have h3 := a290443_mot k
  rw [e3, e2, e1]
  push_cast
  linear_combination ((k : ℚ) + 3) * ((k : ℚ) + 4) * motzkin (k + 2) * h1
    + 2 * (2 * (k : ℚ) + 5) * ((k : ℚ) + 3) * (catalan (k + 2) : ℚ) * h3
    + 6 * (2 * (k : ℚ) + 5) * ((k : ℚ) + 1) * motzkin k * h2

