import OMAStatements.S_arxiv_2309_13663

import Mathlib

/-!
# arXiv 2309.13663, Example 2: the supremum in (4.5) without the stray factor 1/3

With c = δT(T + δ)/2 and z₀ = c^(1/3) in (δ, T): 2c/z + z² − 3z₀² = (z − z₀)²(z + 2z₀)/z ≥ 0 for z > 0, so the maximum
of f on (δ, T) is at z₀ and equals (T² + Tδ + δ²)/3 − z₀².
-/

namespace Arxiv230913663Corrected
open OMA.S_arxiv_2309_13663



end Arxiv230913663Corrected

open OMA.S_arxiv_2309_13663 Arxiv230913663Corrected in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_13663.main := by
  intro δ T hδ hT
  have hT0 : 0 < T := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = δ * T * (T + δ) / 2 := ⟨_, rfl⟩
  rw [← hc]
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨z0, hz0⟩ : ∃ z0 : ℝ, z0 = c ^ ((1 : ℝ) / 3) := ⟨_, rfl⟩
  have hz0pos : 0 < z0 := by rw [hz0]; exact Real.rpow_pos_of_pos hc0 _
  have hz3 : z0 ^ 3 = c := by
    rw [hz0, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
    norm_num
  have h23 : c ^ ((2 : ℝ) / 3) = z0 ^ 2 := by
    rw [hz0, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
    norm_num
  have hlo : δ ^ 3 < c := by
    rw [hc]
    nlinarith [mul_pos (mul_pos hδ (sub_pos.mpr hT)) (by linarith : (0 : ℝ) < T + 2 * δ)]
  have hhi : c < T ^ 3 := by
    rw [hc]
    nlinarith [mul_pos (mul_pos hT0 (sub_pos.mpr hT)) (by linarith : (0 : ℝ) < 2 * T + δ)]
  have hδz : δ < z0 := by
    by_contra h
    have := pow_le_pow_left₀ hz0pos.le (not_lt.mp h) 3
    linarith
  have hzT : z0 < T := by
    by_contra h
    have := pow_le_pow_left₀ hT0.le (not_lt.mp h) 3
    linarith
  have hnum : δ * T * (δ + T) = 2 * z0 ^ 3 := by rw [hz3, hc]; ring
  rw [h23]
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨z0, ⟨hδz, hzT⟩, ?_⟩
    simp only
    rw [hnum]
    field_simp
    ring
  · rintro y ⟨z, ⟨hz1, hz2⟩, rfl⟩
    have hz : 0 < z := by linarith
    simp only
    rw [hnum]
    have key : 2 * z0 ^ 3 / z + z ^ 2 - 3 * z0 ^ 2 = (z - z0) ^ 2 * (z + 2 * z0) / z := by
      field_simp
      ring
    have hnn : 0 ≤ (z - z0) ^ 2 * (z + 2 * z0) / z :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hz.le
    linarith
