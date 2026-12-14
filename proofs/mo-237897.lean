import OMAStatements.S_mo_237897

import Mathlib

/-!
# MathOverflow 237897: the explicit solution of v = v₀ + ∫(a - b e^{αv}) + σw, with exponent 2/α

The function e^{-αy}, y = v₀ - b∫e^{αv}, has derivative αb·e^{α(at + σw)}; integrate and take powers.
-/

namespace MO237897Corrected
open OMA.S_mo_237897



end MO237897Corrected

open OMA.S_mo_237897 MO237897Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_237897.main := by
  intro a b σ α v₀ hb hσ hα w v hw hw0 hv hsol t ht
  have hEc : Continuous (fun s => Real.exp (α * v s)) := by fun_prop
  have hGc : Continuous (fun s => Real.exp (α * (a * s + σ * w s))) := by fun_prop
  set J : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, Real.exp (α * v s) with hJdef
  set I : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, Real.exp (α * (a * s + σ * w s)) with hIdef
  have hJ : ∀ x, HasDerivAt J (Real.exp (α * v x)) x := fun x =>
    (hEc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hI : ∀ x, HasDerivAt I (Real.exp (α * (a * x + σ * w x))) x := fun x =>
    (hGc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hvJ : ∀ x, 0 ≤ x → v x = v₀ + a * x - b * J x + σ * w x := by
    intro x hx
    rw [hsol x hx, intervalIntegral.integral_sub intervalIntegrable_const
      ((hEc.const_mul b).intervalIntegrable 0 x), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, smul_eq_mul, sub_zero]
    ring
  set F : ℝ → ℝ := fun u => Real.exp (-α * (v₀ - b * J u)) - α * b * I u with hFdef
  have hd : ∀ x, HasDerivAt F (Real.exp (-α * (v₀ - b * J x)) * (-α * -(b * Real.exp (α * v x)))
      - α * b * Real.exp (α * (a * x + σ * w x))) x := by
    intro x
    exact ((((hJ x).const_mul b).const_sub v₀).const_mul (-α)).exp.sub ((hI x).const_mul (α * b))
  have hd0 : ∀ x ∈ Set.uIcc 0 t, HasDerivAt F 0 x := by
    intro x hx
    rw [Set.uIcc_of_le ht] at hx
    have h0 : Real.exp (-α * (v₀ - b * J x)) * (-α * -(b * Real.exp (α * v x)))
        - α * b * Real.exp (α * (a * x + σ * w x)) = 0 := by
      have : Real.exp (-α * (v₀ - b * J x)) * Real.exp (α * v x)
          = Real.exp (α * (a * x + σ * w x)) := by
        rw [← Real.exp_add, hvJ x hx.1]
        congr 1
        ring
      linear_combination (α * b) * this
    exact h0 ▸ hd x
  have hFt : F t - F 0 = 0 := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd0 intervalIntegrable_const,
      intervalIntegral.integral_zero]
  have hJ0 : J 0 = 0 := intervalIntegral.integral_same
  have hI0 : I 0 = 0 := intervalIntegral.integral_same
  have hkey : α * b * I t = Real.exp (-α * (v₀ - b * J t)) - Real.exp (-α * v₀) := by
    simp only [hFdef, hJ0, hI0, mul_zero, sub_zero] at hFt
    linarith
  have hA : Real.exp (α * v₀) * Real.exp (-α * (v₀ - b * J t)) = Real.exp (α * (b * J t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hB : Real.exp (α * v₀) * Real.exp (-α * v₀) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]
    congr 1
    ring
  have hbr : 1 + α * b * Real.exp (2 * v₀) ^ (α / 2) * I t = Real.exp (α * (b * J t)) := by
    rw [← Real.exp_mul, show 2 * v₀ * (α / 2) = α * v₀ by ring]
    linear_combination Real.exp (α * v₀) * hkey + hA - hB
  change Real.exp (2 * v t) = Real.exp (2 * v₀) * Real.exp (2 * a * t + 2 * σ * w t) /
    (1 + α * b * Real.exp (2 * v₀) ^ (α / 2) * I t) ^ (2 / α)
  rw [hbr, ← Real.exp_mul, show α * (b * J t) * (2 / α) = 2 * (b * J t) by field_simp,
    eq_div_iff (Real.exp_pos _).ne', ← Real.exp_add, ← Real.exp_add, hvJ t ht]
  congr 1
  ring
