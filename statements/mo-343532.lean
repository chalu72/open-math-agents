import Mathlib

/-!
# Monotone coupling between two-sided Gumbel distributions

Source: https://mathoverflow.net/questions/343532
Credit: @zarnab222-dev

For alpha_1 > alpha_2 and b < a the source defines
f_12(x) = exp(alpha_2 (a-x) + alpha_1 (x-b) - e^(a-x) - e^(x-b)) and
f_21(x) = exp(alpha_1 (a-x) + alpha_2 (x-b) - e^(a-x) - e^(x-b)), asks for densities p_x(y) >= 0
with integral over y < x of p_x(y) equal to 1 and integral over x > y of f_12(x) p_x(y) equal to
f_21(y), and states: When alpha_1 - alpha_2 = 1, one such family is given by
p_x(y) = exp(a - y - e^(a-y) + e^(a-x)) 1_{y <= x}. The question then asks for a generalization that works for all alpha_1 > alpha_2. This states it: for all real
alpha_1 > alpha_2 and b < a, the kernel p below (for alpha_1 - alpha_2 = 1 it is the one above) is nonnegative, integrates to 1
over (-infinity, x] for every x, and the integral over (y, infinity) of f_12(x) p_x(y) dx is
f_21(y) for every y.

Corrected statement, following issue 243908: the hypothesis alpha_1 - alpha_2 = 1 is removed and the kernel `p`
gets the gap delta = alpha_1 - alpha_2 as a parameter,
p_x(y) = e^(a-y) (e^(a-y) - e^(a-x))^(delta-1) exp(-e^(a-y) + e^(a-x)) / Gamma(delta) for y <= x
(the kernel given in a comment of that issue; for delta = 1 it is the original one). `f12` and `f21` are unchanged.
The corrected statement is true; see the proof file.
-/

namespace OMA.S_mo_343532

/-- The (non-normalized) density `f₁₂`. -/
noncomputable def f12 (α₁ α₂ a b x : ℝ) : ℝ :=
  Real.exp (α₂ * (a - x) + α₁ * (x - b) - Real.exp (a - x) - Real.exp (x - b))

/-- The (non-normalized) density `f₂₁`. -/
noncomputable def f21 (α₁ α₂ a b x : ℝ) : ℝ :=
  Real.exp (α₁ * (a - x) + α₂ * (x - b) - Real.exp (a - x) - Real.exp (x - b))

/-- The proposed coupling kernel `p_x(y)` for the gap `δ = α₁ - α₂`. -/
noncomputable def p (δ a x y : ℝ) : ℝ :=
  if y ≤ x then
    Real.exp (a - y) * (Real.exp (a - y) - Real.exp (a - x)) ^ (δ - 1) *
      Real.exp (-Real.exp (a - y) + Real.exp (a - x)) / Real.Gamma δ
  else 0

theorem main : ∀ α₁ α₂ a b : ℝ, α₂ < α₁ → b < a →
    (∀ x y : ℝ, 0 ≤ p (α₁ - α₂) a x y) ∧
    (∀ x : ℝ, ∫ y in Set.Iic x, p (α₁ - α₂) a x y = 1) ∧
    (∀ y : ℝ, ∫ x in Set.Ioi y, f12 α₁ α₂ a b x * p (α₁ - α₂) a x y = f21 α₁ α₂ a b y) := by
  sorry

end OMA.S_mo_343532
