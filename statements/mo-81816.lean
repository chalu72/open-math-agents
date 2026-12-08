import Mathlib

/-!
# Divisibility of products of odd prime powers.

Source: https://mathoverflow.net/questions/81816
The exponent in the source is nonnegative.

Corrected statement (the result is flagged in content/open_review.json): the exponents are positive (`0 < a i`), as the
asker's edit implies. With positive exponents `main` is false: there is no solution for m = 3.
-/

namespace OMA.S_mo_81816

open Finset

def valid {m : ℕ} (p a : Fin m → ℕ) : Prop :=
  Monotone p ∧ (∀ i, Nat.Prime (p i) ∧ Odd (p i)) ∧ (∀ i, 0 < a i) ∧
    (∏ i, (p i ^ a i - 1)) ∣ (∏ i, p i ^ a i) - 1

theorem main : ∀ m : ℕ, 2 ≤ m → ∃ p a : Fin m → ℕ, valid p a := by
  sorry

end OMA.S_mo_81816
