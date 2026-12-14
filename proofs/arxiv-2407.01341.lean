import OMAStatements.S_arxiv_2407_01341

import Mathlib

/-!
# arXiv 2407.01341: 2 tan((b - a)/2) ≤ tan b - tan a on (-π/2, π/2), with equality only for a + b = 0

With m = (a + b)/2 and h = (b - a)/2: (tan b - tan a - 2 tan h) cos a cos b cos h = 2 sin h sin² m, and cos a, cos b,
cos h, sin h are positive.
-/

namespace Arxiv240701341Corrected
open OMA.S_arxiv_2407_01341

-- Write a = m - h, b = m + h. Then
-- (tan b - tan a - 2 tan h) * cos a * cos b * cos h = 2 sin h * sin m ^ 2,
-- and all three cosines and sin h are positive.
theorem p74_key (m h : ℝ) (h1 : Real.cos (m - h) ≠ 0) (h2 : Real.cos (m + h) ≠ 0)
    (h3 : Real.cos h ≠ 0) :
    (Real.tan (m + h) - Real.tan (m - h) - 2 * Real.tan h) *
      (Real.cos (m - h) * Real.cos (m + h) * Real.cos h) =
      2 * Real.sin h * Real.sin m ^ 2 := by
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  field_simp
  rw [Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub]
  linear_combination (2 * Real.sin h * Real.sin m ^ 2) * Real.sin_sq_add_cos_sq h

theorem p74_diff (a b : ℝ) (ha : -(Real.pi / 2) < a) (hab : a < b) (hb : b < Real.pi / 2) :
    0 < Real.cos a * Real.cos b * Real.cos ((b - a) / 2) ∧ 0 < Real.sin ((b - a) / 2) ∧
    (Real.tan b - Real.tan a - 2 * Real.tan ((b - a) / 2)) *
      (Real.cos a * Real.cos b * Real.cos ((b - a) / 2)) =
      2 * Real.sin ((b - a) / 2) * Real.sin ((a + b) / 2) ^ 2 := by
  have ca : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨ha, by linarith⟩
  have cb : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith, hb⟩
  have ch : 0 < Real.cos ((b - a) / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have sh : 0 < Real.sin ((b - a) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨by positivity, sh, ?_⟩
  have key := p74_key ((a + b) / 2) ((b - a) / 2)
  have e1 : (a + b) / 2 - (b - a) / 2 = a := by ring
  have e2 : (a + b) / 2 + (b - a) / 2 = b := by ring
  rw [e1, e2] at key
  exact key ca.ne' cb.ne' ch.ne'

theorem p74_strict : ∀ a b : ℝ, -(Real.pi / 2) < a → a < b → b < Real.pi / 2 → a + b ≠ 0 →
    2 * Real.tan ((b - a) / 2) < Real.tan b - Real.tan a := by
  intro a b ha hab hb hs
  obtain ⟨hp, sh, hk⟩ := p74_diff a b ha hab hb
  have sm : Real.sin ((a + b) / 2) ≠ 0 := by
    rcases lt_or_gt_of_ne hs with h | h
    · have := Real.sin_pos_of_pos_of_lt_pi (x := -((a + b) / 2)) (by linarith) (by linarith)
      rw [Real.sin_neg] at this
      linarith
    · have := Real.sin_pos_of_pos_of_lt_pi (x := (a + b) / 2) (by linarith) (by linarith)
      exact this.ne'
  have hr : 0 < 2 * Real.sin ((b - a) / 2) * Real.sin ((a + b) / 2) ^ 2 := by positivity
  rw [← hk] at hr
  have := pos_of_mul_pos_left hr hp.le
  linarith

end Arxiv240701341Corrected

open OMA.S_arxiv_2407_01341 Arxiv240701341Corrected in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_01341.main := by
  intro a b ha hab hb
  obtain ⟨hp, sh, hk⟩ := p74_diff a b ha hab hb
  have hr : 0 ≤ 2 * Real.sin ((b - a) / 2) * Real.sin ((a + b) / 2) ^ 2 := by positivity
  rw [← hk] at hr
  have := nonneg_of_mul_nonneg_left hr hp
  linarith
