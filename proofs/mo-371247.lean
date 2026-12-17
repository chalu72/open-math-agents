import OMAStatements.S_mo_371247

import Mathlib

/-!
# MathOverflow 371247: the Green kernel on the circle as a pure dy form

The kernel -(x - y - π)^2 / (4π) dy represents the Green operator on exact eigenforms (two integrations by parts).
-/

namespace MO371247Corrected
open OMA.S_mo_371247

theorem p120_per (g : ℝ → ℝ) (c : ℝ) (h : Function.Periodic g c) :
    Function.Periodic (deriv g) c := by
  intro x
  have h' : (fun z => g (z + c)) = g := funext h
  rw [← deriv_comp_add_const, h']

theorem p120_hasDerivG (y x : ℝ) :
    HasDerivAt (fun x => (x - y - Real.pi) ^ 2 / (4 * Real.pi))
      ((x - y - Real.pi) / (2 * Real.pi)) x := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : HasDerivAt (fun x => x - y - Real.pi) 1 x :=
    ((hasDerivAt_id' x).sub_const y).sub_const Real.pi
  have h2 : HasDerivAt (fun x => (x - y - Real.pi) ^ 2)
      (((2 : ℕ) : ℝ) * (x - y - Real.pi) ^ (2 - 1) * 1) x := h1.fun_pow 2
  have h : HasDerivAt (fun x => (x - y - Real.pi) ^ 2 / (4 * Real.pi))
      (((2 : ℕ) : ℝ) * (x - y - Real.pi) ^ (2 - 1) * 1 / (4 * Real.pi)) x := h2.div_const _
  convert h using 1
  rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, mul_one, Nat.cast_ofNat]
  field_simp
  ring

theorem p120_hasDerivG1 (y x : ℝ) :
    HasDerivAt (fun x => (x - y - Real.pi) / (2 * Real.pi)) (1 / (2 * Real.pi)) x :=
  (((hasDerivAt_id' x).sub_const y).sub_const Real.pi).div_const (2 * Real.pi)

theorem p120_green (f : ℝ → ℝ) (lam : ℝ) (hf : ContDiff ℝ ⊤ f)
    (hper : Function.Periodic f (2 * Real.pi)) (hlam : 0 < lam)
    (heig : ∀ x, -deriv (deriv (deriv f)) x = lam * deriv f x) (y : ℝ) :
    ∫ x in y..y + 2 * Real.pi, -(-((x - y - Real.pi) ^ 2) / (4 * Real.pi)) * deriv f x
      = lam⁻¹ * deriv f y := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hinf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := hf.of_le le_top
  obtain ⟨hd0, hc1⟩ := contDiff_infty_iff_deriv.mp hinf
  obtain ⟨hd1, hc2⟩ := contDiff_infty_iff_deriv.mp hc1
  obtain ⟨hd2, hc3⟩ := contDiff_infty_iff_deriv.mp hc2
  have hp1 := p120_per f _ hper
  have hp2 := p120_per _ _ hp1
  have hftc : ∫ x in y..y + 2 * Real.pi, deriv f x = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hd0 x) (hc1.continuous.intervalIntegrable _ _),
      hper y, sub_self]
  have hibp2 : ∫ x in y..y + 2 * Real.pi, (x - y - Real.pi) / (2 * Real.pi) * deriv (deriv f) x
      = (y + 2 * Real.pi - y - Real.pi) / (2 * Real.pi) * deriv f (y + 2 * Real.pi)
        - (y - y - Real.pi) / (2 * Real.pi) * deriv f y
        - ∫ x in y..y + 2 * Real.pi, 1 / (2 * Real.pi) * deriv f x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x => (x - y - Real.pi) / (2 * Real.pi)) (u' := fun _ => 1 / (2 * Real.pi))
      (v := deriv f) (v' := deriv (deriv f))
      (fun x _ => p120_hasDerivG1 y x) (fun x _ => (hd1 x).hasDerivAt)
      (continuous_const.intervalIntegrable _ _) (hc2.continuous.intervalIntegrable _ _)
  have hG1c : Continuous fun x : ℝ => (x - y - Real.pi) / (2 * Real.pi) := by fun_prop
  have hibp1 : ∫ x in y..y + 2 * Real.pi,
        (x - y - Real.pi) ^ 2 / (4 * Real.pi) * deriv (deriv (deriv f)) x
      = (y + 2 * Real.pi - y - Real.pi) ^ 2 / (4 * Real.pi) * deriv (deriv f) (y + 2 * Real.pi)
        - (y - y - Real.pi) ^ 2 / (4 * Real.pi) * deriv (deriv f) y
        - ∫ x in y..y + 2 * Real.pi, (x - y - Real.pi) / (2 * Real.pi) * deriv (deriv f) x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x => (x - y - Real.pi) ^ 2 / (4 * Real.pi))
      (u' := fun x => (x - y - Real.pi) / (2 * Real.pi))
      (v := deriv (deriv f)) (v' := deriv (deriv (deriv f)))
      (fun x _ => p120_hasDerivG y x) (fun x _ => (hd2 x).hasDerivAt)
      (hG1c.intervalIntegrable _ _) (hc3.continuous.intervalIntegrable _ _)
  have hconst : ∫ x in y..y + 2 * Real.pi, 1 / (2 * Real.pi) * deriv f x = 0 := by
    rw [intervalIntegral.integral_const_mul, hftc, mul_zero]
  have hGw : ∫ x in y..y + 2 * Real.pi,
        (x - y - Real.pi) ^ 2 / (4 * Real.pi) * deriv (deriv (deriv f)) x = -deriv f y := by
    rw [hibp1, hibp2, hconst, hp1 y, hp2 y]
    field_simp
    ring
  have key : ∀ x, -(-((x - y - Real.pi) ^ 2) / (4 * Real.pi)) * deriv f x
      = -lam⁻¹ * ((x - y - Real.pi) ^ 2 / (4 * Real.pi) * deriv (deriv (deriv f)) x) := by
    intro x
    have hx := heig x
    have hl : lam ≠ 0 := hlam.ne'
    have hdx : deriv f x = -lam⁻¹ * deriv (deriv (deriv f)) x := by
      field_simp
      linarith
    rw [hdx]
    ring
  rw [intervalIntegral.integral_congr
    (g := fun x => -lam⁻¹ * ((x - y - Real.pi) ^ 2 / (4 * Real.pi) * deriv (deriv (deriv f)) x))
    (by intro x _; exact key x), intervalIntegral.integral_const_mul, hGw]
  ring

end MO371247Corrected

open OMA.S_mo_371247 MO371247Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_371247.main := by
  refine ⟨fun x y => (0, -((x - y - Real.pi) ^ 2) / (4 * Real.pi)), fun y x _ => rfl, ?_⟩
  intro f eigenvalue hf hper hpos heig y
  have hle : y ≤ y + 2 * Real.pi := by linarith [Real.pi_pos]
  show ∫ x in Set.Ioo y (y + 2 * Real.pi),
      -(-((x - y - Real.pi) ^ 2) / (4 * Real.pi)) * deriv f x = eigenvalue⁻¹ * deriv f y
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  exact p120_green f eigenvalue hf hper hpos (fun x => heig x) y
