import OMAStatements.S_oeis_a005319

import Mathlib

/-!
# OEIS A005319: (-1)^(n+1) = A090390(n+1) + A001542(n+1) + A046729(n) - A005319(n+1)

All four sequences and (-1)^n satisfy the order-3 recurrence `u(n+3) = 5u(n+2) + 5u(n+1) - u(n)`
(characteristic polynomial `(x + 1)(x^2 - 6x + 1)`), so the defect `E` of the identity does too;
`E 0 = E 1 = E 2 = 0`, hence `E = 0`.
-/

namespace A005319Corrected
open OMA.S_oeis_a005319


lemma a_rec3 (n : ℕ) : a (n + 3) = 5 * a (n + 2) + 5 * a (n + 1) - a n := by
  have h1 : a (n + 3) = 6 * a (n + 2) - a (n + 1) := rfl
  have h2 : a (n + 2) = 6 * a (n + 1) - a n := rfl
  linear_combination h1 + h2

lemma a001542_rec3 (n : ℕ) :
    a001542 (n + 3) = 5 * a001542 (n + 2) + 5 * a001542 (n + 1) - a001542 n := by
  have h1 : a001542 (n + 3) = 6 * a001542 (n + 2) - a001542 (n + 1) := rfl
  have h2 : a001542 (n + 2) = 6 * a001542 (n + 1) - a001542 n := rfl
  linear_combination h1 + h2

/-- The defect of the identity; it satisfies the common order-3 recurrence. -/
def E (n : ℕ) : ℤ :=
  a090390 (n + 1) + a001542 (n + 1) + a046729 n - a (n + 1) - (-1) ^ (n + 1)

lemma E_rec (n : ℕ) : E (n + 3) = 5 * E (n + 2) + 5 * E (n + 1) - E n := by
  have r1 : a090390 (n + 4) = 5 * a090390 (n + 3) + 5 * a090390 (n + 2) - a090390 (n + 1) := rfl
  have r2 : a001542 (n + 4) = 5 * a001542 (n + 3) + 5 * a001542 (n + 2) - a001542 (n + 1) :=
    a001542_rec3 (n + 1)
  have r3 : a046729 (n + 3) = 5 * a046729 (n + 2) + 5 * a046729 (n + 1) - a046729 n := rfl
  have r4 : a (n + 4) = 5 * a (n + 3) + 5 * a (n + 2) - a (n + 1) := a_rec3 (n + 1)
  show a090390 (n + 4) + a001542 (n + 4) + a046729 (n + 3) - a (n + 4) - (-1) ^ (n + 4) =
    5 * (a090390 (n + 3) + a001542 (n + 3) + a046729 (n + 2) - a (n + 3) - (-1) ^ (n + 3)) +
    5 * (a090390 (n + 2) + a001542 (n + 2) + a046729 (n + 1) - a (n + 2) - (-1) ^ (n + 2)) -
    (a090390 (n + 1) + a001542 (n + 1) + a046729 n - a (n + 1) - (-1) ^ (n + 1))
  rw [r1, r2, r3, r4]
  ring

lemma E_zero : ∀ n : ℕ, E n = 0 ∧ E (n + 1) = 0 ∧ E (n + 2) = 0 := by
  intro n
  induction n with
  | zero => exact ⟨by decide, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨h1, h2, ?_⟩
    have h := E_rec n
    rw [h0, h1, h2] at h
    simpa using h

end A005319Corrected

open OMA.S_oeis_a005319 A005319Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a005319.main := by
  intro n
  have h := (E_zero n).1
  unfold E at h
  linarith

