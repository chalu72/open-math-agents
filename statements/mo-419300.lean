import Mathlib

/-! # Gradient bounds on a solution of a linear elliptic problem
https://mathoverflow.net/questions/419300

Radial test of the proposed estimate on balls centered at the origin. For
φ(x)=u(|x|), the radial Hessian eigenvalue is w=u'', the N-1 tangential
eigenvalues are v/r (v=u'), and the gradient length is |v|. Thus the
following is necessary for the proposed estimate. We impose continuity
through the center and classical regularity off it, where the PDE is defined.

Corrected statement, following issue 201869: the derivative `v` is in addition required to be continuous up to the
centre (`ContinuousOn v (Set.Ico 0 R)`), which excludes the solutions singular at the origin (such as u = 1 − √r)
that the text above admits by imposing only continuity of `u` through the centre. Nothing else is changed. In this
form the radial estimate holds, with C = R/(N + γ); see the proof file.
-/
namespace OMA.S_mo_419300

theorem main : ∀ (N : ℕ), 2 ≤ N → ∀ R : ℝ, 0 < R → ∀ γ : ℝ, 0 < 1 + γ →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u v w f : ℝ → ℝ, ContinuousOn u (Set.Icc 0 R) → u R = 0 →
    ContinuousOn v (Set.Ico 0 R) →
    ContinuousOn w (Set.Ioo 0 R) →
    (∀ r ∈ Set.Ioo 0 R, HasDerivAt u (v r) r ∧ HasDerivAt v (w r) r ∧
      (1 + γ) * w r + ((N : ℝ) - 1) * v r / r = f r) →
    ∀ M : ℝ, 0 ≤ M → (∀ r ∈ Set.Icc 0 R, |f r| ≤ M) →
    ∀ r ∈ Set.Ioo 0 R, |v r| ≤ C * M := by sorry
end OMA.S_mo_419300
