import OMAStatements.S_oeis_a059837

import Mathlib

/-!
# OEIS A059837: (n+1) a(n) - 2n a(n-1) - 4n(n-1)^2 a(n-2) = 0 for a(n) = n! * C(n, floor(n/2))

Split by the parity of the index and use `(k+1) C(2k+1,k) = (2k+1) C(2k,k)`,
`C(2k+2,k+1) = 2 C(2k+1,k)` and `(k+2) C(2k+3,k+1) = (2k+3) C(2k+2,k+1)`.
-/

namespace A059837Corrected
open OMA.S_oeis_a059837


lemma h1 (k : ℕ) : (k + 1) * (2 * k + 1).choose k = (2 * k + 1) * (2 * k).choose k := by
  have h := Nat.add_one_mul_choose_eq (2 * k) k
  rw [Nat.choose_symm_half] at h
  linarith

lemma h2 (k : ℕ) : (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1).choose k := by
  have e : 2 * k + 2 = (2 * k + 1) + 1 := by ring
  rw [e, Nat.choose_succ_succ, Nat.choose_symm_half]
  ring

lemma h3 (k : ℕ) : (k + 2) * (2 * k + 3).choose (k + 1) = (2 * k + 3) * (2 * k + 2).choose (k + 1) := by
  have h := Nat.add_one_mul_choose_eq (2 * (k + 1)) (k + 1)
  rw [Nat.choose_symm_half] at h
  have e1 : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
  have e2 : 2 * (k + 1) = 2 * k + 2 := by ring
  rw [e1, e2] at h
  linarith

lemma d0 (k : ℕ) : diagonal (2 * k) = ((2 * k).factorial : ℤ) * ((2 * k).choose k : ℤ) := by
  unfold diagonal
  rw [show 2 * k / 2 = k by omega]

lemma d1 (k : ℕ) :
    diagonal (2 * k + 1) = ((2 * k + 1) : ℤ) * (2 * k).factorial * ((2 * k + 1).choose k : ℤ) := by
  unfold diagonal
  rw [show (2 * k + 1) / 2 = k by omega, Nat.factorial_succ]
  push_cast
  ring

lemma d2 (k : ℕ) : diagonal (2 * k + 2) =
    ((2 * k + 2) : ℤ) * (2 * k + 1) * (2 * k).factorial * (2 * ((2 * k + 1).choose k : ℤ)) := by
  unfold diagonal
  rw [show (2 * k + 2) / 2 = k + 1 by omega, h2, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  ring

lemma d3 (k : ℕ) : diagonal (2 * k + 3) =
    ((2 * k + 3) : ℤ) * (2 * k + 2) * (2 * k + 1) * (2 * k).factorial *
      ((2 * k + 3).choose (k + 1) : ℤ) := by
  unfold diagonal
  rw [show (2 * k + 3) / 2 = k + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
    Nat.factorial_succ]
  push_cast
  ring

end A059837Corrected

open OMA.S_oeis_a059837 A059837Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a059837.main := by
  intro t
  show ((t : ℤ) + 2 + 1) * diagonal (t + 2) - 2 * ((t : ℤ) + 2) * diagonal (t + 1) -
    4 * ((t : ℤ) + 2) * ((t : ℤ) + 2 - 1) ^ 2 * diagonal t = 0
  rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
  · have e1 : ((k + 1 : ℕ) : ℤ) * ((2 * k + 1).choose k : ℤ) =
        ((2 * k + 1 : ℕ) : ℤ) * ((2 * k).choose k : ℤ) := by exact_mod_cast h1 k
    rw [d0, d1, d2]
    push_cast at e1 ⊢
    linear_combination (4 * (2 * (k : ℤ) + 2) * (2 * k + 1) * ((2 * k).factorial : ℤ)) * e1
  · have e3 : ((k + 2 : ℕ) : ℤ) * ((2 * k + 3).choose (k + 1) : ℤ) =
        ((2 * k + 3 : ℕ) : ℤ) * ((2 * k + 2).choose (k + 1) : ℤ) := by exact_mod_cast h3 k
    have e2 : ((2 * k + 2).choose (k + 1) : ℤ) = 2 * ((2 * k + 1).choose k : ℤ) := by
      exact_mod_cast h2 k
    rw [e2] at e3
    have i2 : 2 * k + 1 + 2 = 2 * k + 3 := by ring
    have i1 : 2 * k + 1 + 1 = 2 * k + 2 := by ring
    rw [i2, i1, d1, d2, d3]
    push_cast at e3 ⊢
    linear_combination (2 * (2 * (k : ℤ) + 3) * (2 * k + 2) * (2 * k + 1) *
      ((2 * k).factorial : ℤ)) * e3

