import OMAStatements.S_mo_433049

import Mathlib

/-!
# MathOverflow 433049: no smooth cutoffs of width 1/P with all derivative L1 norms bounded by C_n P^T

All derivatives vanish at a - 1/P; iterating the fundamental theorem of calculus on [a - 1/P, a] gives
1 <= P^(-m) * (L1 norm of the (m+1)-st derivative), which contradicts the bound for m > T and large P.
-/

namespace MO433049Corrected
open OMA.S_mo_433049 Filter MeasureTheory

-- If w vanishes left of c, all derivatives of w vanish at c (by continuity).
theorem mo433049_vanish {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) {c : ℝ}
    (h0 : ∀ x < c, w x = 0) (k : ℕ) : iteratedDeriv k w c = 0 := by
  have hcont : Continuous (iteratedDeriv k w) :=
    hw.continuous_iteratedDeriv k (by exact_mod_cast le_top)
  have hz : ∀ x ∈ Set.Iio c, iteratedDeriv k w x = 0 := by
    intro x hx
    have he : w =ᶠ[nhds x] (fun _ => (0:ℝ)) := by
      filter_upwards [Iio_mem_nhds hx] with y hy using h0 y hy
    rw [he.iteratedDeriv_eq k]
    simp
  have hcl : closure (Set.Iio c) ⊆ {x | iteratedDeriv k w x = 0} :=
    closure_minimal hz (isClosed_eq hcont continuous_const)
  apply hcl
  rw [closure_Iio]
  exact Set.mem_Iic.mpr le_rfl

-- Fundamental theorem of calculus from c: pointwise bound by the next derivative.
theorem mo433049_ptwise {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) {c h : ℝ} (hh : 0 < h)
    (h0 : ∀ x < c, w x = 0) (k : ℕ) (x : ℝ) (hx : x ∈ Set.Icc c (c + h)) :
    |iteratedDeriv k w x| ≤ ∫ y in c..(c + h), |iteratedDeriv (k + 1) w y| := by
  have hc1 : Continuous (iteratedDeriv (k + 1) w) :=
    hw.continuous_iteratedDeriv (k + 1) (by exact_mod_cast le_top)
  have hd : ∀ y, HasDerivAt (iteratedDeriv k w) (iteratedDeriv (k + 1) w y) y := by
    intro y
    rw [iteratedDeriv_succ]
    exact ((hw.differentiable_iteratedDeriv k
      (by exact_mod_cast WithTop.coe_lt_top _)) y).hasDerivAt
  have hftc : ∫ y in c..x, iteratedDeriv (k + 1) w y = iteratedDeriv k w x - iteratedDeriv k w c :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      (hc1.intervalIntegrable _ _)
  rw [mo433049_vanish hw h0 k, sub_zero] at hftc
  rw [← hftc]
  calc |∫ y in c..x, iteratedDeriv (k + 1) w y|
      ≤ ∫ y in c..x, |iteratedDeriv (k + 1) w y| :=
        intervalIntegral.abs_integral_le_integral_abs hx.1
    _ ≤ ∫ y in c..(c + h), |iteratedDeriv (k + 1) w y| :=
        intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
          (Eventually.of_forall fun y => abs_nonneg _) (hc1.abs.intervalIntegrable _ _)

-- Integrating the pointwise bound over [c, c + h] gains a factor h.
theorem mo433049_step {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) {c h : ℝ} (hh : 0 < h)
    (h0 : ∀ x < c, w x = 0) (k : ℕ) :
    ∫ y in c..(c + h), |iteratedDeriv k w y| ≤
      h * ∫ y in c..(c + h), |iteratedDeriv (k + 1) w y| := by
  have hc0 : Continuous (iteratedDeriv k w) :=
    hw.continuous_iteratedDeriv k (by exact_mod_cast le_top)
  have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith : c ≤ c + h)
    (hc0.abs.intervalIntegrable _ _) intervalIntegrable_const
    (fun x hx => mo433049_ptwise hw hh h0 k x hx)
  simpa using this

-- Iterating: |w (c + h)| is at most h ^ m times the L1 norm of the (m+1)-st derivative on [c, c + h].
theorem mo433049_chain {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) {c h : ℝ} (hh : 0 < h)
    (h0 : ∀ x < c, w x = 0) (m : ℕ) :
    |w (c + h)| ≤ h ^ m * ∫ y in c..(c + h), |iteratedDeriv (m + 1) w y| := by
  induction m with
  | zero =>
    have := mo433049_ptwise hw hh h0 0 (c + h) ⟨by linarith, le_rfl⟩
    simpa using this
  | succ m ih =>
    have := mo433049_step hw hh h0 (m + 1)
    calc |w (c + h)| ≤ h ^ m * ∫ y in c..(c + h), |iteratedDeriv (m + 1) w y| := ih
      _ ≤ h ^ m * (h * ∫ y in c..(c + h), |iteratedDeriv (m + 1 + 1) w y|) :=
          mul_le_mul_of_nonneg_left this (pow_nonneg hh.le _)
      _ = h ^ (m + 1) * ∫ y in c..(c + h), |iteratedDeriv (m + 1 + 1) w y| := by ring

end MO433049Corrected

open OMA.S_mo_433049 MO433049Corrected Filter MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_433049.main := by
  rintro a b hab ⟨T, C, hT, hC, hev⟩
  set m : ℕ := ⌈T⌉₊ + 1 with hm
  obtain ⟨P0, hP0⟩ := Filter.eventually_atTop.mp hev
  set P : ℝ := max P0 (max 1 (C (m + 1) + 1)) with hPdef
  have hP1 : 1 ≤ P := le_trans (le_max_left _ _) (le_max_right _ _)
  have hPC : C (m + 1) < P :=
    lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hPpos : 0 < P := by linarith
  obtain ⟨w, hw, hsupp, hge, hint⟩ := hP0 P (le_max_left _ _)
  have h0 : ∀ x < a - 1 / P, w x = 0 := by
    intro x hx
    by_contra hne
    have := hsupp (Function.mem_support.mpr hne)
    exact absurd this.1 (not_le.mpr hx)
  have hh : (0 : ℝ) < 1 / P := by positivity
  have hch := mo433049_chain hw hh h0 m
  have ha : a - 1 / P + 1 / P = a := by ring
  rw [ha] at hch
  have hwa : 1 ≤ |w a| := le_trans (hge a ⟨le_rfl, hab⟩) (le_abs_self _)
  have hle : ∫ y in (a - 1 / P)..a, |iteratedDeriv (m + 1) w y| ≤
      ∫ y, |iteratedDeriv (m + 1) w y| := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact MeasureTheory.setIntegral_le_integral (hint (m + 1)).1
      (Eventually.of_forall fun y => abs_nonneg _)
  have hbound := (hint (m + 1)).2
  have key : 1 ≤ (1 / P) ^ m * (C (m + 1) * P ^ T) := by
    calc (1 : ℝ) ≤ |w a| := hwa
      _ ≤ (1 / P) ^ m * ∫ y in (a - 1 / P)..a, |iteratedDeriv (m + 1) w y| := hch
      _ ≤ (1 / P) ^ m * (C (m + 1) * P ^ T) :=
          mul_le_mul_of_nonneg_left (hle.trans hbound) (by positivity)
  have hPm : P ^ T * P ≤ P ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_add_one hPpos.ne']
    apply Real.rpow_le_rpow_of_exponent_le hP1
    have := Nat.le_ceil T
    rw [hm]; push_cast; linarith
  have hPT : 0 < P ^ T := Real.rpow_pos_of_pos hPpos T
  have hpm : 0 < P ^ m := by positivity
  have e : (1 / P) ^ m * P ^ m = 1 := by
    rw [← mul_pow]; simp [hPpos.ne']
  have key2 : P ^ m ≤ C (m + 1) * P ^ T := by
    calc P ^ m = P ^ m * 1 := by ring
      _ ≤ P ^ m * ((1 / P) ^ m * (C (m + 1) * P ^ T)) :=
          mul_le_mul_of_nonneg_left key hpm.le
      _ = ((1 / P) ^ m * P ^ m) * (C (m + 1) * P ^ T) := by ring
      _ = C (m + 1) * P ^ T := by rw [e, one_mul]
  have : C (m + 1) * P ^ T < P ^ T * P := by nlinarith
  linarith
