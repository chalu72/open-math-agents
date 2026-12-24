import OMAStatements.S_mo_293429

import Mathlib

/-!
# MathOverflow 293429 with the minus sign: the Type I kernel is square integrable iff α < 1/2

After the reflection u = −s the claim is about g(u) = ((t + u)^α − (max u 0)^α)² on (−t, ∞).
For −1/2 < α < 1/2 (α ≠ 0): on (−t, 0] g = (t + u)^(2α) with 2α > −1; on (0, 1] g ≤ 2(t + u)^(2α) + 2u^(2α); on (1, ∞) a
Bernoulli-type bound gives g ≤ (αt)²·u^(2α−2) with 2α − 2 < −1. For α = 0 the kernel is identically 0 (x^0 = 1 also at 0).
For α ≥ 1/2 and u ≥ 1: 1/u ≤ 4(t + 1)/t²·g(u), and 1/u is not integrable at infinity.
-/

namespace Mo293429Corrected
open OMA.S_mo_293429

/-- Bernoulli type bound: `|(1 + x) ^ a - 1| ≤ |a| * x` for `-1 ≤ a ≤ 1`, `0 ≤ x`. -/
theorem mvn_bern (a x : ℝ) (ha1 : -1 ≤ a) (ha2 : a ≤ 1) (hx : 0 ≤ x) :
    |(1 + x) ^ a - 1| ≤ |a| * x := by
  have h1x : (1 : ℝ) ≤ 1 + x := by linarith
  have h0x : (0 : ℝ) < 1 + x := by linarith
  rcases le_or_gt 0 a with h | h
  · have hb := _root_.rpow_one_add_le_one_add_mul_self (s := x) (by linarith) h ha2
    have hc : (1 : ℝ) ≤ (1 + x) ^ a := Real.one_le_rpow h1x h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg h]
    linarith
  · have hb := _root_.rpow_one_add_le_one_add_mul_self (s := x) (by linarith) (p := -a)
      (by linarith) (by linarith)
    have hc : (1 : ℝ) ≤ (1 + x) ^ (-a) := Real.one_le_rpow h1x (by linarith)
    have hmul : (1 + x) ^ a * (1 + x) ^ (-a) = 1 := by
      rw [← Real.rpow_add h0x, add_neg_cancel, Real.rpow_zero]
    have hapos : 0 < (1 + x) ^ a := Real.rpow_pos_of_pos h0x _
    have hle : (1 + x) ^ a ≤ 1 := by nlinarith
    rw [abs_of_nonpos (by linarith), abs_of_neg h]
    have e1 : 1 - (1 + x) ^ a = (1 + x) ^ a * ((1 + x) ^ (-a) - 1) := by
      linear_combination (-1 : ℝ) * hmul
    have e2 : (1 + x) ^ a * ((1 + x) ^ (-a) - 1) ≤ 1 * (-a * x) :=
      mul_le_mul hle (by linarith) (by linarith) zero_le_one
    linarith

/-- Tail bound: `((t + u) ^ α - u ^ α) ^ 2 ≤ (α * t) ^ 2 * u ^ (2 * α - 2)`. -/
theorem mvn_tail (α t u : ℝ) (h1 : -1 ≤ α) (h2 : α ≤ 1) (ht : 0 < t) (hu : 0 < u) :
    ((t + u) ^ α - u ^ α) ^ 2 ≤ (α * t) ^ 2 * u ^ (2 * α - 2) := by
  have hx : 0 ≤ t / u := by positivity
  have hb := mvn_bern α (t / u) h1 h2 hx
  have hsplit : t + u = u * (1 + t / u) := by
    rw [mul_add, mul_one, mul_div_assoc', mul_div_cancel_left₀ t hu.ne', add_comm]
  have hrw : (t + u) ^ α - u ^ α = u ^ α * ((1 + t / u) ^ α - 1) := by
    rw [hsplit, Real.mul_rpow hu.le (by positivity)]
    ring
  have hpow : u ^ (2 * α - 2) = (u ^ α) ^ 2 / u ^ 2 := by
    rw [Real.rpow_sub hu, Real.rpow_two, mul_comm 2 α, Real.rpow_mul hu.le, Real.rpow_two]
  have hB : ((1 + t / u) ^ α - 1) ^ 2 ≤ (α * t) ^ 2 / u ^ 2 := by
    have h3 : ((1 + t / u) ^ α - 1) ^ 2 ≤ (|α| * (t / u)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have h4 : (|α| * (t / u)) ^ 2 = (α * t) ^ 2 / u ^ 2 := by
      rw [mul_pow, sq_abs, div_pow]
      ring
    linarith
  rw [hrw, hpow, mul_pow]
  have h5 : (u ^ α) ^ 2 * ((1 + t / u) ^ α - 1) ^ 2 ≤ (u ^ α) ^ 2 * ((α * t) ^ 2 / u ^ 2) :=
    mul_le_mul_of_nonneg_left hB (sq_nonneg _)
  have h6 : (u ^ α) ^ 2 * ((α * t) ^ 2 / u ^ 2) = (α * t) ^ 2 * ((u ^ α) ^ 2 / u ^ 2) := by
    ring
  linarith

/-- Lower bound on the tail for `1 / 2 ≤ α`. -/
theorem mvn_lower (α t u : ℝ) (hα : 1 / 2 ≤ α) (ht : 0 < t) (hu : 1 ≤ u) :
    u ^ (-1 : ℝ) ≤ 4 * (t + 1) / t ^ 2 * ((t + u) ^ α - u ^ α) ^ 2 := by
  have hu0 : 0 < u := by linarith
  have htu : 0 < t + u := by linarith
  have hAA : (t + u) ^ (1 / 2 : ℝ) * (t + u) ^ (1 / 2 : ℝ) = t + u := by
    rw [← Real.rpow_add htu]
    norm_num
  have hBB : u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) = u := by
    rw [← Real.rpow_add hu0]
    norm_num
  have hApos : 0 < (t + u) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos htu _
  have hBpos : 0 < u ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hu0 _
  have hAB : u ^ (1 / 2 : ℝ) ≤ (t + u) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hu0.le (by linarith) (by norm_num)
  have hQ1 : 1 ≤ u ^ (α - 1 / 2) := Real.one_le_rpow hu (by linarith)
  have hPQ : u ^ (α - 1 / 2) ≤ (t + u) ^ (α - 1 / 2) :=
    Real.rpow_le_rpow hu0.le (by linarith) (by linarith)
  have e1 : (t + u) ^ α = (t + u) ^ (1 / 2 : ℝ) * (t + u) ^ (α - 1 / 2) := by
    rw [← Real.rpow_add htu]
    congr 1
    ring
  have e2 : u ^ α = u ^ (1 / 2 : ℝ) * u ^ (α - 1 / 2) := by
    rw [← Real.rpow_add hu0]
    congr 1
    ring
  generalize (t + u) ^ (1 / 2 : ℝ) = A at *
  generalize u ^ (1 / 2 : ℝ) = B at *
  generalize (t + u) ^ (α - 1 / 2) = P at *
  generalize u ^ (α - 1 / 2) = Q at *
  have hd : A - B ≤ (t + u) ^ α - u ^ α := by
    rw [e1, e2]
    nlinarith [mul_nonneg hApos.le (sub_nonneg.mpr hPQ),
      mul_nonneg (sub_nonneg.mpr hAB) (sub_nonneg.mpr hQ1)]
  have hd0 : 0 ≤ A - B := by linarith
  have hsq : (A - B) ^ 2 ≤ ((t + u) ^ α - u ^ α) ^ 2 := pow_le_pow_left₀ hd0 hd 2
  have h1 : (A - B) * (A + B) = t := by linear_combination hAA - hBB
  have h2 : (A + B) ^ 2 ≤ 4 * (t + 1) * u := by
    nlinarith [sq_nonneg (A - B), mul_nonneg ht.le (sub_nonneg.mpr hu)]
  have h3 : t ^ 2 ≤ 4 * (t + 1) * u * (A - B) ^ 2 := by
    have h30 : t ^ 2 = (A - B) ^ 2 * (A + B) ^ 2 := by
      rw [← h1]
      ring
    have h31 : (A - B) ^ 2 * (A + B) ^ 2 ≤ (A - B) ^ 2 * (4 * (t + 1) * u) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    linarith
  have h4 : 4 * (t + 1) * u * (A - B) ^ 2 ≤ 4 * (t + 1) * u * ((t + u) ^ α - u ^ α) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  rw [Real.rpow_neg_one, inv_eq_one_div, div_mul_eq_mul_div, div_le_div_iff₀ hu0 (by positivity)]
  linarith

theorem mvn_meas (α t : ℝ) :
    Measurable (fun u : ℝ => ((t + u) ^ α - (max u 0) ^ α) ^ (2 : ℕ)) :=
  (((measurable_const.add measurable_id).pow_const α).sub
    ((measurable_id.max measurable_const).pow_const α)).pow_const 2

/-- The reflected kernel is integrable on `Ioi (-t)` for `-1/2 < α < 1/2`. -/
theorem mvn_int (α t : ℝ) (h1 : -(1 / 2 : ℝ) < α) (h2 : α < 1 / 2) (ht : 0 < t) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ => ((t + u) ^ α - (max u 0) ^ α) ^ (2 : ℕ)) (Set.Ioi (-t)) := by
  by_cases h0 : α = 0
  · have hz : (fun u : ℝ => ((t + u) ^ α - (max u 0) ^ α) ^ (2 : ℕ)) = fun _ => (0 : ℝ) := by
      funext u
      rw [h0, Real.rpow_zero, Real.rpow_zero, sub_self]
      norm_num
    rw [hz]
    exact MeasureTheory.integrableOn_zero
  have hm := mvn_meas α t
  have hr : (-1 : ℝ) < 2 * α := by linarith
  have hsh : ∀ a b : ℝ, a ≤ b →
      MeasureTheory.IntegrableOn (fun u : ℝ => (t + u) ^ (2 * α)) (Set.Ioc a b) := by
    intro a b hab
    have h3 := (intervalIntegral.intervalIntegrable_rpow' (a := t + a) (b := t + b) hr).comp_add_left t
    rw [add_sub_cancel_left, add_sub_cancel_left] at h3
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp h3
  have hpw : ∀ a b : ℝ, a ≤ b →
      MeasureTheory.IntegrableOn (fun u : ℝ => u ^ (2 * α)) (Set.Ioc a b) := fun a b hab =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (intervalIntegral.intervalIntegrable_rpow' hr)
  have sq : ∀ x : ℝ, 0 ≤ x → (x ^ α) ^ 2 = x ^ (2 * α) := by
    intro x hx
    rw [mul_comm 2 α, Real.rpow_mul hx, Real.rpow_two]
  have p1 : MeasureTheory.IntegrableOn
      (fun u : ℝ => ((t + u) ^ α - (max u 0) ^ α) ^ (2 : ℕ)) (Set.Ioc (-t) 0) := by
    refine (hsh (-t) 0 (by linarith)).congr_fun ?_ measurableSet_Ioc
    intro u hu
    have hu' : max u 0 = 0 := max_eq_right hu.2
    have h3 : 0 ≤ t + u := by linarith [hu.1]
    simp only [hu', Real.zero_rpow h0, sub_zero]
    exact (sq _ h3).symm
  have p2 : MeasureTheory.IntegrableOn
      (fun u : ℝ => ((t + u) ^ α - (max u 0) ^ α) ^ (2 : ℕ)) (Set.Ioc 0 1) := by
    refine MeasureTheory.Integrable.mono'
      (((hsh 0 1 zero_le_one).const_mul 2).add ((hpw 0 1 zero_le_one).const_mul 2))
      hm.aestronglyMeasurable ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall ?_)
    intro u hu
    have hu' : max u 0 = u := max_eq_left hu.1.le
    have e1 := sq (t + u) (by linarith [hu.1])
    have e2 := sq u hu.1.le
    rw [Real.norm_of_nonneg (sq_nonneg _), hu']
    simp only [Pi.add_apply]
    rw [← e1, ← e2]
    nlinarith [sq_nonneg ((t + u) ^ α + u ^ α)]
  have p3 : MeasureTheory.IntegrableOn
      (fun u : ℝ => ((t + u) ^ α - (max u 0) ^ α) ^ (2 : ℕ)) (Set.Ioi 1) := by
    refine MeasureTheory.Integrable.mono'
      ((integrableOn_Ioi_rpow_of_lt (a := 2 * α - 2) (by linarith) zero_lt_one).const_mul
        ((α * t) ^ 2))
      hm.aestronglyMeasurable ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall ?_)
    intro u hu
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    rw [Real.norm_of_nonneg (sq_nonneg _), max_eq_left hu0.le]
    exact mvn_tail α t u (by linarith) (by linarith) ht hu0
  have h4 := (p1.union p2).union p3
  rwa [Set.Ioc_union_Ioc_eq_Ioc (by linarith) zero_le_one,
    Set.Ioc_union_Ioi_eq_Ioi (by linarith)] at h4

/-- The reflected kernel is not integrable on `Ioi (-t)` for `1/2 ≤ α`. -/
theorem mvn_not (α t : ℝ) (h2 : 1 / 2 ≤ α) (ht : 0 < t) :
    ¬ MeasureTheory.IntegrableOn
      (fun u : ℝ => ((t + u) ^ α - (max u 0) ^ α) ^ (2 : ℕ)) (Set.Ioi (-t)) := by
  intro h
  have h1 : MeasureTheory.IntegrableOn
      (fun u : ℝ => ((t + u) ^ α - (max u 0) ^ α) ^ (2 : ℕ)) (Set.Ioi 1) :=
    h.mono_set (Set.Ioi_subset_Ioi (by linarith))
  have h3 : MeasureTheory.IntegrableOn (fun u : ℝ => u ^ (-1 : ℝ)) (Set.Ioi 1) := by
    refine MeasureTheory.Integrable.mono' (h1.const_mul (4 * (t + 1) / t ^ 2))
      (measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall ?_)
    intro u hu
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    have h4 := mvn_lower α t u h2 ht hu.le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
    rwa [max_eq_left hu0.le]
  exact absurd ((integrableOn_Ioi_rpow_iff zero_lt_one).mp h3) (by norm_num)

end Mo293429Corrected

open OMA.S_mo_293429 Mo293429Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_293429.main := by
  intro α t hα ht
  have key : MeasureTheory.IntegrableOn
      (fun s : ℝ => ((t - s) ^ α - (max (-s) 0) ^ α) ^ (2 : ℕ)) (Set.Iio t) ↔
      MeasureTheory.IntegrableOn
        (fun u : ℝ => ((t + u) ^ α - (max u 0) ^ α) ^ (2 : ℕ)) (Set.Ioi (-t)) := by
    constructor
    · intro h
      have h' : MeasureTheory.IntegrableOn
          (fun s : ℝ => ((t - s) ^ α - (max (-s) 0) ^ α) ^ (2 : ℕ)) (Set.Iio (- -t)) := by
        rwa [neg_neg]
      have h3 := h'.comp_neg_Ioi
      simpa only [sub_neg_eq_add, neg_neg] using h3
    · intro h
      have h3 := h.comp_neg_Iio
      simpa only [sub_eq_add_neg] using h3
  rw [key]
  constructor
  · intro h
    by_contra hc
    exact mvn_not α t (by linarith) ht h
  · intro h
    exact mvn_int α t hα h ht
