import Mathlib

/-! # How big may the maximum set of entire function be?
https://mathoverflow.net/questions/290345

Can the entire distinguished boundary be the maximum set, simultaneously at every radius, for a
function that is not a monomial?

Corrected statement, following issue 233814: the source sets the monomials c·z^n aside, and for a monomial
c·z_1^{k_1}⋯z_n^{k_n} the whole skeleton is trivially the maximum set. One conjunct is added to `main`: f is not
such a monomial. With it the statement is false; see the proof file.
-/
namespace OMA.S_mo_290345

def skeleton (n : ℕ) (r : ℝ) : Set (Fin n → ℂ) := {z | ∀ i, ‖z i‖ = r}

def maximumSet {n : ℕ} (f : (Fin n → ℂ) → ℂ) (r : ℝ) : Set (Fin n → ℂ) :=
  {z | z ∈ skeleton n r ∧ ∀ w, (∀ i, ‖w i‖ ≤ r) → ‖f w‖ ≤ ‖f z‖}

theorem main : ∀ n : ℕ, 0 < n → ∃ f : (Fin n → ℂ) → ℂ,
    Differentiable ℂ f ∧ (∃ a b, f a ≠ f b) ∧
    (¬ ∃ (c : ℂ) (k : Fin n → ℕ), ∀ z, f z = c * ∏ i, z i ^ k i) ∧
    ∀ r : ℝ, 0 ≤ r → maximumSet f r = skeleton n r := by sorry

end OMA.S_mo_290345
