import OMAStatements.S_mo_296971

import Mathlib

/-!
# MathOverflow 296971: derivative of the tubular volume density on the unit circle

The density is |1 + z|, with derivative 1 at z = 0; the derivative of the unit tangent paired with the outward
normal is -1.
-/

namespace MO296971Corrected
open OMA.S_mo_296971

theorem p139_tube_dt (t z : ℝ) :
    deriv (fun s => tube s z) t = (-((1+z) * Real.sin t), (1+z) * Real.cos t) := by
  have h1 : HasDerivAt (fun s => (1+z) * Real.cos s) ((1+z) * -Real.sin t) t :=
    (Real.hasDerivAt_cos t).const_mul (1+z)
  have h2 : HasDerivAt (fun s => (1+z) * Real.sin s) ((1+z) * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul (1+z)
  have h3 := h1.prodMk h2
  rw [show (fun s => tube s z) = fun s => ((1+z) * Real.cos s, (1+z) * Real.sin s) from rfl,
    h3.deriv]
  ext <;> simp only [mul_neg]

theorem p139_tube_dz (t z : ℝ) :
    deriv (tube t) z = (Real.cos t, Real.sin t) := by
  have h1 : HasDerivAt (fun y : ℝ => (1+y) * Real.cos t) (1 * Real.cos t) z :=
    ((hasDerivAt_id z).const_add 1).mul_const (Real.cos t)
  have h2 : HasDerivAt (fun y : ℝ => (1+y) * Real.sin t) (1 * Real.sin t) z :=
    ((hasDerivAt_id z).const_add 1).mul_const (Real.sin t)
  have h3 := h1.prodMk h2
  rw [show tube t = fun y => ((1+y) * Real.cos t, (1+y) * Real.sin t) from rfl, h3.deriv]
  ext <;> simp only [one_mul]

theorem p139_density (t : ℝ) : density t = fun z => |1 + z| := by
  funext z
  change |(deriv (fun s => tube s z) t).1 * (deriv (tube t) z).2
    - (deriv (fun s => tube s z) t).2 * (deriv (tube t) z).1| = |1 + z|
  rw [p139_tube_dt, p139_tube_dz]
  show |(-((1+z) * Real.sin t)) * Real.sin t - ((1+z) * Real.cos t) * Real.cos t| = |1 + z|
  have hs := Real.sin_sq_add_cos_sq t
  rw [show (-((1+z) * Real.sin t)) * Real.sin t - ((1+z) * Real.cos t) * Real.cos t
      = -(1+z) by linear_combination (-(1+z)) * hs, abs_neg]

theorem p139_tangent (t : ℝ) : deriv tangent t = (-Real.cos t, -Real.sin t) := by
  have h1 : HasDerivAt (fun s => -Real.sin s) (-Real.cos t) t := (Real.hasDerivAt_sin t).neg
  have h3 := h1.prodMk (Real.hasDerivAt_cos t)
  exact h3.deriv

end MO296971Corrected

open OMA.S_mo_296971 MO296971Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_296971.main := by
  intro t
  rw [p139_density, p139_tangent]
  have ha : HasDerivAt (fun z : ℝ => |1 + z|) (1 * 1) 0 :=
    (hasDerivAt_abs_pos (show (0:ℝ) < 1 + 0 by norm_num)).comp (0:ℝ)
      ((hasDerivAt_id (0:ℝ)).const_add 1)
  rw [ha.deriv]
  show (1:ℝ) * 1 = -1 * ((-Real.cos t) * Real.cos t + (-Real.sin t) * Real.sin t)
  linear_combination (-1:ℝ) * Real.sin_sq_add_cos_sq t
