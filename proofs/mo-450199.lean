import OMAStatements.S_mo_450199

import Mathlib

/-!
# MathOverflow 450199: (-Δ - μ) v ≤ μ on [s₁, s₂] for the comparison function v

v is a quadratic with v'' = -μ(1+ν), so the claim is ν ≤ v(s), i.e. 0 ≤ δ² - (s - s₁ - δ)² on [s₁, s₂].
-/

namespace MO450199Corrected
open OMA.S_mo_450199

-- First derivative of the quadratic comparison function.
theorem p95_v_deriv (μ ν s₁ s₂ : ℝ) :
    deriv (v μ ν s₁ s₂) = fun s => -(μ * (1 + ν)) * (s - s₁ - (s₂ - s₁) / 2) := by
  funext s
  have h1 : HasDerivAt (fun x : ℝ => x - s₁ - (s₂ - s₁) / 2) 1 s :=
    ((hasDerivAt_id s).sub_const s₁).sub_const ((s₂ - s₁) / 2)
  have h2 := HasDerivAt.const_sub (((s₂ - s₁) / 2) ^ 2) (h1.pow 2)
  have h3 := (h2.const_mul (1 / 2 * μ * (1 + ν))).add_const ν
  have h : HasDerivAt (v μ ν s₁ s₂) (-(μ * (1 + ν)) * (s - s₁ - (s₂ - s₁) / 2)) s :=
    h3.congr_deriv (by norm_num; ring)
  exact h.deriv

-- Second derivative: the constant -μ(1+ν).
theorem p95_v_deriv2 (μ ν s₁ s₂ s : ℝ) :
    deriv (deriv (v μ ν s₁ s₂)) s = -(μ * (1 + ν)) := by
  rw [p95_v_deriv]
  have h1 : HasDerivAt (fun x : ℝ => x - s₁ - (s₂ - s₁) / 2) 1 s :=
    ((hasDerivAt_id s).sub_const s₁).sub_const ((s₂ - s₁) / 2)
  have h2 : HasDerivAt (fun x => -(μ * (1 + ν)) * (x - s₁ - (s₂ - s₁) / 2)) (-(μ * (1 + ν))) s :=
    (h1.const_mul (-(μ * (1 + ν)))).congr_deriv (by ring)
  exact h2.deriv

end MO450199Corrected

open OMA.S_mo_450199 MO450199Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_450199.main := by
  intro μ ν s₁ s₂ hμ hν _ s hs
  rw [p95_v_deriv2]
  obtain ⟨h1, h2⟩ := hs
  have hq : 0 ≤ ((s₂ - s₁) / 2) ^ 2 - (s - s₁ - (s₂ - s₁) / 2) ^ 2 := by
    nlinarith
  have hp : 0 ≤ μ * (1 + ν) * (((s₂ - s₁) / 2) ^ 2 - (s - s₁ - (s₂ - s₁) / 2) ^ 2) := by
    apply mul_nonneg _ hq
    nlinarith
  unfold v
  nlinarith
