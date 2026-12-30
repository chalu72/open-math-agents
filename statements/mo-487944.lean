import Mathlib

/-!
# Derivative of the exponential of a differentiable family of bounded operators

Source: https://mathoverflow.net/questions/487944
Credit: @t1c1

The asker has bounded operators A(t) on a Banach space T depending differentiably on a real t,
sets C(t) = exp(A(t)), and asks whether dC/dt = integral over s in [0,1] of
exp((1-s)A(t)) A'(t) exp(sA(t)) ds holds in infinite dimensions, and likewise the series formula
dC/dt = (sum over k ≥ 0 of ad_{A(t)}^k(A'(t))/(k+1)!) exp(A(t)) with ad_X(Y) = XY - YX. main states the
first formula and, as its second part, the series formula (the series as a `tsum` in E →L[ℝ] E; it is
summable) for a real Banach space E: A maps the reals to
E →L[ℝ] E and is differentiable in the operator norm, exp is the power series exponential, and
the integral is the Bochner interval integral in E →L[ℝ] E.

Supplemented statement: the earlier docstring said that the second, series formula of the question is not stated.
`main` keeps the integral formula and adds the series formula.
-/

namespace OMA.S_mo_487944

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : ℝ → (E →L[ℝ] E)), Differentiable ℝ A → ∀ t : ℝ,
      HasDerivAt (fun u => NormedSpace.exp (A u))
        (∫ s in (0:ℝ)..1,
          NormedSpace.exp ((1 - s) • A t) * deriv A t * NormedSpace.exp (s • A t)) t) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : ℝ → (E →L[ℝ] E)), Differentiable ℝ A → ∀ t : ℝ,
      HasDerivAt (fun u => NormedSpace.exp (A u))
        ((∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ •
            ((fun X : E →L[ℝ] E => A t * X - X * A t)^[k] (deriv A t))) *
          NormedSpace.exp (A t)) t) := by
  sorry

end OMA.S_mo_487944
