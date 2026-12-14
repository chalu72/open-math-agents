import OMAStatements.S_mo_261256

import Mathlib

/-!
# MathOverflow 261256: the pairing on the circle is 2πi times an integer

With h(u) = ∫₀ᵘ g⁻¹g′ the function g·exp(−h) is constant, so exp(h(1)) = g(1)/g(0) = 1.
-/

namespace MO261256Corrected
open OMA.S_mo_261256
open scoped ContDiff

theorem p103_alg (G D E : ℂ) (h : G ≠ 0) : D * E + G * (E * -(G⁻¹ * D)) = 0 := by
  have hx : G * G⁻¹ = 1 := mul_inv_cancel₀ h
  linear_combination (-(E * D)) * hx

end MO261256Corrected

open scoped ContDiff in
open OMA.S_mo_261256 MO261256Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_261256.main := by
  intro g hg hper hne
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have hcd : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have hφ : Continuous (fun x => (g x)⁻¹ * deriv g x) :=
    (hd.continuous.inv₀ hne).mul hcd
  have hH : ∀ x : ℝ, HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..u, (g t)⁻¹ * deriv g t)
      ((g x)⁻¹ * deriv g x) x := fun x => (hφ.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hF : ∀ x : ℝ, HasDerivAt
      (fun u : ℝ => g u * Complex.exp (-(∫ t in (0 : ℝ)..u, (g t)⁻¹ * deriv g t))) 0 x := by
    intro x
    have h1 := (hd x).hasDerivAt.mul ((hH x).neg.cexp)
    exact h1.congr_deriv (p103_alg _ _ _ (hne x))
  have hconst := is_const_of_deriv_eq_zero (fun x => (hF x).differentiableAt)
    (fun x => (hF x).deriv) 1 0
  simp only [intervalIntegral.integral_same, neg_zero, Complex.exp_zero, mul_one] at hconst
  have hg1 : g 1 = g 0 := by simpa using hper 0
  rw [hg1] at hconst
  have hexp : Complex.exp (-oddPairing g) = 1 := by
    have h0 := hne 0
    unfold oddPairing
    calc Complex.exp (-(∫ t in (0 : ℝ)..1, (g t)⁻¹ * deriv g t))
        = (g 0)⁻¹ * (g 0 * Complex.exp (-(∫ t in (0 : ℝ)..1, (g t)⁻¹ * deriv g t))) := by
          field_simp
      _ = 1 := by rw [hconst]; field_simp
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  refine ⟨-n, ?_⟩
  have : oddPairing g = -((n : ℂ) * (2 * Real.pi * Complex.I)) := by rw [← hn]; ring
  rw [this]
  push_cast
  ring
