import OMAStatements.S_mo_185800

import Mathlib

/-!
# MathOverflow 185800: d_L(δ_0, F) ≤ β_r(F)^(1/(r+1))

For h > 0 with β_r ≤ h^(r+1), Markov's inequality gives μ{|x| ≥ h} ≤ β_r / h^r ≤ h, which is exactly what the
Lévy condition against the point mass at 0 requires; take h = β_r^(1/(r+1)) (and every h > 0 when β_r = 0).
-/

namespace MO185800Corrected
open OMA.S_mo_185800 MeasureTheory ProbabilityTheory

-- The distribution function of the point mass at 0.
theorem p88_cdf_dirac (y : ℝ) :
    ProbabilityTheory.cdf (MeasureTheory.Measure.dirac (0 : ℝ)) y = if 0 ≤ y then 1 else 0 := by
  rw [ProbabilityTheory.cdf_eq_real]
  split_ifs with hy
  · simp [MeasureTheory.measureReal_def, MeasureTheory.Measure.dirac_apply', hy]
  · simp [MeasureTheory.measureReal_def, MeasureTheory.Measure.dirac_apply', hy]

-- Markov: the mass of {|y| ≥ h} is at most h as soon as the r-th absolute moment is at most h^(r+1).
theorem p88_markov (r : ℝ) (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ]
    (hint : MeasureTheory.Integrable (fun x => |x| ^ r) μ) (h : ℝ) (hh : 0 < h)
    (hβ : absMoment r μ ≤ h ^ (r + 1)) :
    μ.real {y : ℝ | h ^ r ≤ |y| ^ r} ≤ h := by
  have hm := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun y => Real.rpow_nonneg (abs_nonneg y) r)) hint (h ^ r)
  have hpow : h ^ (r + 1) = h ^ r * h := by rw [Real.rpow_add hh, Real.rpow_one]
  have hpos : 0 < h ^ r := Real.rpow_pos_of_pos hh r
  unfold absMoment at hβ
  rw [hpow] at hβ
  exact le_of_mul_le_mul_left (hm.trans hβ) hpos

theorem p88_mem (r : ℝ) (hr : 0 < r) (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ]
    (hint : MeasureTheory.Integrable (fun x => |x| ^ r) μ) (h : ℝ) (hh : 0 < h)
    (hβ : absMoment r μ ≤ h ^ (r + 1)) :
    h ∈ {h : ℝ | 0 < h ∧ ∀ x : ℝ,
      ProbabilityTheory.cdf (MeasureTheory.Measure.dirac 0) (x - h) - h
          ≤ ProbabilityTheory.cdf μ x ∧
        ProbabilityTheory.cdf μ x
          ≤ ProbabilityTheory.cdf (MeasureTheory.Measure.dirac 0) (x + h) + h} := by
  have hM := p88_markov r μ hint h hh hβ
  have hsub : ∀ y : ℝ, h ≤ |y| → y ∈ {y : ℝ | h ^ r ≤ |y| ^ r} := fun y hy =>
    Real.rpow_le_rpow hh.le hy hr.le
  refine ⟨hh, fun x => ⟨?_, ?_⟩⟩
  · rw [p88_cdf_dirac]
    split_ifs with hx
    · have hc : μ.real (Set.Iic x)ᶜ = 1 - μ.real (Set.Iic x) := by
        rw [MeasureTheory.measureReal_compl measurableSet_Iic, MeasureTheory.probReal_univ]
      have hle : μ.real (Set.Iic x)ᶜ ≤ μ.real {y : ℝ | h ^ r ≤ |y| ^ r} := by
        refine MeasureTheory.measureReal_mono ?_ (MeasureTheory.measure_ne_top μ _)
        intro y hy
        simp only [Set.mem_compl_iff, Set.mem_Iic, not_le] at hy
        exact hsub y (by rw [abs_of_pos (by linarith)]; linarith)
      rw [ProbabilityTheory.cdf_eq_real]
      linarith
    · have := ProbabilityTheory.cdf_nonneg μ x
      linarith
  · rw [p88_cdf_dirac]
    split_ifs with hx
    · have := ProbabilityTheory.cdf_le_one μ x
      linarith
    · have hle : μ.real (Set.Iic x) ≤ μ.real {y : ℝ | h ^ r ≤ |y| ^ r} := by
        refine MeasureTheory.measureReal_mono ?_ (MeasureTheory.measure_ne_top μ _)
        intro y hy
        simp only [Set.mem_Iic] at hy
        exact hsub y (by rw [abs_of_neg (by linarith)]; linarith)
      rw [ProbabilityTheory.cdf_eq_real]
      linarith

end MO185800Corrected

open OMA.S_mo_185800 MO185800Corrected MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_185800.main := by
  intro r hr μ hμ hint
  have hβ0 : 0 ≤ absMoment r μ :=
    MeasureTheory.integral_nonneg (fun y => Real.rpow_nonneg (abs_nonneg y) r)
  have hbdd : BddBelow {h : ℝ | 0 < h ∧ ∀ x : ℝ,
      ProbabilityTheory.cdf (MeasureTheory.Measure.dirac 0) (x - h) - h
          ≤ ProbabilityTheory.cdf μ x ∧
        ProbabilityTheory.cdf μ x
          ≤ ProbabilityTheory.cdf (MeasureTheory.Measure.dirac 0) (x + h) + h} :=
    ⟨0, fun h hh => hh.1.le⟩
  have hr1 : (0 : ℝ) < r + 1 := by linarith
  rcases hβ0.lt_or_eq with hpos | hzero
  · have hh : 0 < absMoment r μ ^ (1 / (r + 1)) := Real.rpow_pos_of_pos hpos _
    have hpow : (absMoment r μ ^ (1 / (r + 1))) ^ (r + 1) = absMoment r μ := by
      rw [← Real.rpow_mul hβ0, one_div_mul_cancel hr1.ne', Real.rpow_one]
    unfold levyDist
    exact csInf_le hbdd (p88_mem r hr μ hint _ hh hpow.ge)
  · rw [← hzero, Real.zero_rpow (one_div_pos.mpr hr1).ne']
    unfold levyDist
    by_contra hc
    rw [not_le] at hc
    have hmem := p88_mem r hr μ hint _ (half_pos hc)
      (by rw [← hzero]; exact Real.rpow_nonneg (half_pos hc).le _)
    have := csInf_le hbdd hmem
    linarith
