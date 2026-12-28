import Mathlib

/-!
# Fractional contact order of smooth curves gives the integer jet

Source: https://mathoverflow.net/questions/225259
Credit: @kent234535

A smooth curve is written in local coordinates at its base point, with the
curve parameter zero at that point. We compare the little-o relation of the
post for an order r in [m,m+1) with equality of all derivatives through m
in the chart. This is the usual m-jet relation, so the fractional-order
classes give the same fibers.

`main` has two parts with the same conclusion: for curves that are `ContDiff ℝ ⊤` (in current Mathlib
this means analytic), and for curves that are `ContDiff ℝ ∞` (infinitely differentiable), which is the
smoothness of the question.

Corrected statement, following issue 345906: the hypothesis `ContDiff ℝ ⊤` means analytic in current Mathlib,
while the question is about smooth curves. `main` keeps the analytic part and adds the same statement for
infinitely differentiable curves.
-/

open Filter Asymptotics
open scoped Topology

namespace OMA.S_mo_225259

theorem main : (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : ℝ → E) (m : ℕ) (r : ℝ),
    ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ g → (m : ℝ) ≤ r → r < (m : ℝ) + 1 →
    (((fun t => f t - g t) =o[𝓝 0] (fun t : ℝ => |t| ^ r)) ↔
      ∀ j ≤ m, iteratedDeriv j f 0 = iteratedDeriv j g 0)) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : ℝ → E) (m : ℕ) (r : ℝ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → (m : ℝ) ≤ r → r < (m : ℝ) + 1 →
    (((fun t => f t - g t) =o[𝓝 0] (fun t : ℝ => |t| ^ r)) ↔
      ∀ j ≤ m, iteratedDeriv j f 0 = iteratedDeriv j g 0)) := by
  sorry

end OMA.S_mo_225259
