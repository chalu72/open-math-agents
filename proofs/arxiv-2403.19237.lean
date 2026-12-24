import OMAStatements.S_arxiv_2403_19237

import Mathlib

/-!
# arXiv:2403.19237, first conjecture alone: the nearest-neighbour rule can be worse than chance

P = (3/5)δ_0 + (1/5)δ_2 + (1/5)δ_5 and Q = (3/5)δ_0 + (1/5)δ_3 + (1/5)δ_7 (`p309M 2 5`, `p309M 3 7`) are
different probability measures (`p309_prob`, `p309_ne`). Expectations against them are finite sums
(`p309_expected`), so the accuracy is computed exactly from the 45 values of `nearest`:
the first summand is 133/250 (`p309_out1`), the second 23/50 (`p309_out2`), and the accuracy is
62/125 < 1/2 (`p309_acc`).
-/

namespace Arxiv240319237Corrected
open OMA.S_arxiv_2403_19237

/-- The measure (3/5) δ_0 + (1/5) δ_b + (1/5) δ_c. -/
noncomputable def p309M (b c : ℝ) : MeasureTheory.Measure ℝ :=
  ENNReal.ofReal (3/5) • MeasureTheory.Measure.dirac (0:ℝ)
    + ENNReal.ofReal (1/5) • MeasureTheory.Measure.dirac b
    + ENNReal.ofReal (1/5) • MeasureTheory.Measure.dirac c

theorem p309_prob (b c : ℝ) : MeasureTheory.IsProbabilityMeasure (p309M b c) := by
  have k3 : (0:ℝ) ≤ 3/5 := by norm_num
  have k1 : (0:ℝ) ≤ 1/5 := by norm_num
  have e : (3/5:ℝ) + 1/5 + 1/5 = 1 := by norm_num
  have h : ENNReal.ofReal (3/5) + ENNReal.ofReal (1/5) + ENNReal.ofReal (1/5) = 1 := by
    rw [← ENNReal.ofReal_add k3 k1, ← ENNReal.ofReal_add (add_nonneg k3 k1) k1, e,
      ENNReal.ofReal_one]
  have d : ∀ a : ℝ, MeasureTheory.Measure.dirac a (Set.univ : Set ℝ) = 1 :=
    fun a => MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ a)
  refine ⟨?_⟩
  unfold p309M
  simp only [MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply, d, smul_eq_mul,
    mul_one, h]

/-- The expectation of a function that is nonnegative at the three atoms. -/
theorem p309_expected (b c : ℝ) (f : ℝ → ℝ) (h0 : 0 ≤ f 0) (hb : 0 ≤ f b) (hc : 0 ≤ f c) :
    expected (p309M b c) f = 3/5 * f 0 + 1/5 * f b + 1/5 * f c := by
  have k3 : (0:ℝ) ≤ 3/5 := by norm_num
  have k1 : (0:ℝ) ≤ 1/5 := by norm_num
  have a0 : (0:ℝ) ≤ 3/5 * f 0 := mul_nonneg k3 h0
  have a1 : (0:ℝ) ≤ 1/5 * f b := mul_nonneg k1 hb
  have a2 : (0:ℝ) ≤ 1/5 * f c := mul_nonneg k1 hc
  have e : MeasureTheory.lintegral (p309M b c) (fun x => ENNReal.ofReal (f x))
      = ENNReal.ofReal (3/5 * f 0 + 1/5 * f b + 1/5 * f c) := by
    rw [ENNReal.ofReal_add (add_nonneg a0 a1) a2, ENNReal.ofReal_add a0 a1,
      ENNReal.ofReal_mul k3, ENNReal.ofReal_mul k1, ENNReal.ofReal_mul k1]
    unfold p309M
    simp only [MeasureTheory.lintegral_add_measure, MeasureTheory.lintegral_smul_measure,
      MeasureTheory.lintegral_dirac, smul_eq_mul]
  unfold expected
  rw [e, ENNReal.toReal_ofReal (add_nonneg (add_nonneg a0 a1) a2)]

theorem p309_ne : p309M 2 5 ≠ p309M 3 7 := by
  intro h
  have h1 : expected (p309M 2 5) (fun x => if x = 2 then (1:ℝ) else 0) = 1/5 := by
    rw [p309_expected 2 5 (fun x => if x = 2 then (1:ℝ) else 0) (by norm_num) (by norm_num)
      (by norm_num)]
    norm_num
  have h2 : expected (p309M 3 7) (fun x => if x = 2 then (1:ℝ) else 0) = 0 := by
    rw [p309_expected 3 7 (fun x => if x = 2 then (1:ℝ) else 0) (by norm_num) (by norm_num)
      (by norm_num)]
    norm_num
  rw [h, h2] at h1
  norm_num at h1

theorem p309_near_lt (x y z : ℝ) (h : |x - y| < |z - y|) : nearest (x, y, z) = 1 := by
  show (if |x-y| < |z-y| then (1:ℝ) else if |z-y| < |x-y| then 0 else 1/2) = 1
  rw [if_pos h]

theorem p309_near_gt (x y z : ℝ) (h : |z - y| < |x - y|) : nearest (x, y, z) = 0 := by
  show (if |x-y| < |z-y| then (1:ℝ) else if |z-y| < |x-y| then 0 else 1/2) = 0
  rw [if_neg (not_lt.mpr h.le), if_pos h]

theorem p309_near_eq (x y z : ℝ) (h : |x - y| = |z - y|) : nearest (x, y, z) = 1/2 := by
  show (if |x-y| < |z-y| then (1:ℝ) else if |z-y| < |x-y| then 0 else 1/2) = 1/2
  rw [if_neg (not_lt.mpr h.ge), if_neg (not_lt.mpr h.le)]

theorem p309_nearest_nonneg (t : ℝ × ℝ × ℝ) : 0 ≤ nearest t := by
  obtain ⟨x, y, z⟩ := t
  show 0 ≤ (if |x-y| < |z-y| then (1:ℝ) else if |z-y| < |x-y| then 0 else 1/2)
  split_ifs <;> norm_num

theorem p309_nearest_le_one (t : ℝ × ℝ × ℝ) : nearest t ≤ 1 := by
  obtain ⟨x, y, z⟩ := t
  show (if |x-y| < |z-y| then (1:ℝ) else if |z-y| < |x-y| then 0 else 1/2) ≤ 1
  split_ifs <;> norm_num

/-- Inner expectation over z ~ Q of the rule (first summand of the accuracy). -/
noncomputable def p309g1 (x y : ℝ) : ℝ :=
  3/5 * nearest (x, y, 0) + 1/5 * nearest (x, y, 3) + 1/5 * nearest (x, y, 7)

/-- Inner expectation over z ~ Q of one minus the rule (second summand). -/
noncomputable def p309g2 (x y : ℝ) : ℝ :=
  3/5 * (1 - nearest (x, y, 0)) + 1/5 * (1 - nearest (x, y, 3)) + 1/5 * (1 - nearest (x, y, 7))

/-- Middle expectation over y ~ P (first summand). -/
noncomputable def p309m1 (x : ℝ) : ℝ := 3/5 * p309g1 x 0 + 1/5 * p309g1 x 2 + 1/5 * p309g1 x 5

/-- Middle expectation over y ~ Q (second summand). -/
noncomputable def p309m2 (x : ℝ) : ℝ := 3/5 * p309g2 x 0 + 1/5 * p309g2 x 3 + 1/5 * p309g2 x 7

theorem p309_g1_nonneg (x y : ℝ) : 0 ≤ p309g1 x y := by
  have h0 := p309_nearest_nonneg (x, y, 0)
  have h1 := p309_nearest_nonneg (x, y, 3)
  have h2 := p309_nearest_nonneg (x, y, 7)
  unfold p309g1
  linarith

theorem p309_g2_nonneg (x y : ℝ) : 0 ≤ p309g2 x y := by
  have h0 := p309_nearest_le_one (x, y, 0)
  have h1 := p309_nearest_le_one (x, y, 3)
  have h2 := p309_nearest_le_one (x, y, 7)
  unfold p309g2
  linarith

theorem p309_m1_nonneg (x : ℝ) : 0 ≤ p309m1 x := by
  have h0 := p309_g1_nonneg x 0
  have h1 := p309_g1_nonneg x 2
  have h2 := p309_g1_nonneg x 5
  unfold p309m1
  linarith

theorem p309_m2_nonneg (x : ℝ) : 0 ≤ p309m2 x := by
  have h0 := p309_g2_nonneg x 0
  have h1 := p309_g2_nonneg x 3
  have h2 := p309_g2_nonneg x 7
  unfold p309m2
  linarith

theorem p309_in1 (x y : ℝ) :
    expected (p309M 3 7) (fun z => nearest (x, y, z)) = p309g1 x y :=
  p309_expected 3 7 (fun z => nearest (x, y, z)) (p309_nearest_nonneg (x, y, 0))
    (p309_nearest_nonneg (x, y, 3)) (p309_nearest_nonneg (x, y, 7))

theorem p309_in2 (x y : ℝ) :
    expected (p309M 3 7) (fun z => 1 - nearest (x, y, z)) = p309g2 x y :=
  p309_expected 3 7 (fun z => 1 - nearest (x, y, z))
    (sub_nonneg.mpr (p309_nearest_le_one (x, y, 0)))
    (sub_nonneg.mpr (p309_nearest_le_one (x, y, 3)))
    (sub_nonneg.mpr (p309_nearest_le_one (x, y, 7)))

theorem p309_mid1 (x : ℝ) :
    expected (p309M 2 5) (fun y => expected (p309M 3 7) (fun z => nearest (x, y, z)))
      = p309m1 x := by
  have e : (fun y : ℝ => expected (p309M 3 7) (fun z => nearest (x, y, z))) = p309g1 x :=
    funext (fun y => p309_in1 x y)
  rw [e]
  exact p309_expected 2 5 (p309g1 x) (p309_g1_nonneg x 0) (p309_g1_nonneg x 2)
    (p309_g1_nonneg x 5)

theorem p309_mid2 (x : ℝ) :
    expected (p309M 3 7) (fun y => expected (p309M 3 7) (fun z => 1 - nearest (x, y, z)))
      = p309m2 x := by
  have e : (fun y : ℝ => expected (p309M 3 7) (fun z => 1 - nearest (x, y, z))) = p309g2 x :=
    funext (fun y => p309_in2 x y)
  rw [e]
  exact p309_expected 3 7 (p309g2 x) (p309_g2_nonneg x 0) (p309_g2_nonneg x 3)
    (p309_g2_nonneg x 7)

theorem p309_n_0_0_0 : nearest (0, 0, 0) = 1/2 :=
  p309_near_eq 0 0 0 (by norm_num)

theorem p309_n_0_0_3 : nearest (0, 0, 3) = 1 :=
  p309_near_lt 0 0 3 (by norm_num)

theorem p309_n_0_0_7 : nearest (0, 0, 7) = 1 :=
  p309_near_lt 0 0 7 (by norm_num)

theorem p309_n_0_2_0 : nearest (0, 2, 0) = 1/2 :=
  p309_near_eq 0 2 0 (by norm_num)

theorem p309_n_0_2_3 : nearest (0, 2, 3) = 0 :=
  p309_near_gt 0 2 3 (by norm_num)

theorem p309_n_0_2_7 : nearest (0, 2, 7) = 1 :=
  p309_near_lt 0 2 7 (by norm_num)

theorem p309_n_0_3_0 : nearest (0, 3, 0) = 1/2 :=
  p309_near_eq 0 3 0 (by norm_num)

theorem p309_n_0_3_3 : nearest (0, 3, 3) = 0 :=
  p309_near_gt 0 3 3 (by norm_num)

theorem p309_n_0_3_7 : nearest (0, 3, 7) = 1 :=
  p309_near_lt 0 3 7 (by norm_num)

theorem p309_n_0_5_0 : nearest (0, 5, 0) = 1/2 :=
  p309_near_eq 0 5 0 (by norm_num)

theorem p309_n_0_5_3 : nearest (0, 5, 3) = 0 :=
  p309_near_gt 0 5 3 (by norm_num)

theorem p309_n_0_5_7 : nearest (0, 5, 7) = 0 :=
  p309_near_gt 0 5 7 (by norm_num)

theorem p309_n_0_7_0 : nearest (0, 7, 0) = 1/2 :=
  p309_near_eq 0 7 0 (by norm_num)

theorem p309_n_0_7_3 : nearest (0, 7, 3) = 0 :=
  p309_near_gt 0 7 3 (by norm_num)

theorem p309_n_0_7_7 : nearest (0, 7, 7) = 0 :=
  p309_near_gt 0 7 7 (by norm_num)

theorem p309_n_2_0_0 : nearest (2, 0, 0) = 0 :=
  p309_near_gt 2 0 0 (by norm_num)

theorem p309_n_2_0_3 : nearest (2, 0, 3) = 1 :=
  p309_near_lt 2 0 3 (by norm_num)

theorem p309_n_2_0_7 : nearest (2, 0, 7) = 1 :=
  p309_near_lt 2 0 7 (by norm_num)

theorem p309_n_2_2_0 : nearest (2, 2, 0) = 1 :=
  p309_near_lt 2 2 0 (by norm_num)

theorem p309_n_2_2_3 : nearest (2, 2, 3) = 1 :=
  p309_near_lt 2 2 3 (by norm_num)

theorem p309_n_2_2_7 : nearest (2, 2, 7) = 1 :=
  p309_near_lt 2 2 7 (by norm_num)

theorem p309_n_2_3_0 : nearest (2, 3, 0) = 1 :=
  p309_near_lt 2 3 0 (by norm_num)

theorem p309_n_2_3_3 : nearest (2, 3, 3) = 0 :=
  p309_near_gt 2 3 3 (by norm_num)

theorem p309_n_2_3_7 : nearest (2, 3, 7) = 1 :=
  p309_near_lt 2 3 7 (by norm_num)

theorem p309_n_2_5_0 : nearest (2, 5, 0) = 1 :=
  p309_near_lt 2 5 0 (by norm_num)

theorem p309_n_2_5_3 : nearest (2, 5, 3) = 0 :=
  p309_near_gt 2 5 3 (by norm_num)

theorem p309_n_2_5_7 : nearest (2, 5, 7) = 0 :=
  p309_near_gt 2 5 7 (by norm_num)

theorem p309_n_2_7_0 : nearest (2, 7, 0) = 1 :=
  p309_near_lt 2 7 0 (by norm_num)

theorem p309_n_2_7_3 : nearest (2, 7, 3) = 0 :=
  p309_near_gt 2 7 3 (by norm_num)

theorem p309_n_2_7_7 : nearest (2, 7, 7) = 0 :=
  p309_near_gt 2 7 7 (by norm_num)

theorem p309_n_5_0_0 : nearest (5, 0, 0) = 0 :=
  p309_near_gt 5 0 0 (by norm_num)

theorem p309_n_5_0_3 : nearest (5, 0, 3) = 0 :=
  p309_near_gt 5 0 3 (by norm_num)

theorem p309_n_5_0_7 : nearest (5, 0, 7) = 1 :=
  p309_near_lt 5 0 7 (by norm_num)

theorem p309_n_5_2_0 : nearest (5, 2, 0) = 0 :=
  p309_near_gt 5 2 0 (by norm_num)

theorem p309_n_5_2_3 : nearest (5, 2, 3) = 0 :=
  p309_near_gt 5 2 3 (by norm_num)

theorem p309_n_5_2_7 : nearest (5, 2, 7) = 1 :=
  p309_near_lt 5 2 7 (by norm_num)

theorem p309_n_5_3_0 : nearest (5, 3, 0) = 1 :=
  p309_near_lt 5 3 0 (by norm_num)

theorem p309_n_5_3_3 : nearest (5, 3, 3) = 0 :=
  p309_near_gt 5 3 3 (by norm_num)

theorem p309_n_5_3_7 : nearest (5, 3, 7) = 1 :=
  p309_near_lt 5 3 7 (by norm_num)

theorem p309_n_5_5_0 : nearest (5, 5, 0) = 1 :=
  p309_near_lt 5 5 0 (by norm_num)

theorem p309_n_5_5_3 : nearest (5, 5, 3) = 1 :=
  p309_near_lt 5 5 3 (by norm_num)

theorem p309_n_5_5_7 : nearest (5, 5, 7) = 1 :=
  p309_near_lt 5 5 7 (by norm_num)

theorem p309_n_5_7_0 : nearest (5, 7, 0) = 1 :=
  p309_near_lt 5 7 0 (by norm_num)

theorem p309_n_5_7_3 : nearest (5, 7, 3) = 1 :=
  p309_near_lt 5 7 3 (by norm_num)

theorem p309_n_5_7_7 : nearest (5, 7, 7) = 0 :=
  p309_near_gt 5 7 7 (by norm_num)

theorem p309_g1_0_0 : p309g1 0 0 = 7/10 := by
  unfold p309g1
  rw [p309_n_0_0_0, p309_n_0_0_3, p309_n_0_0_7]
  norm_num

theorem p309_g1_0_2 : p309g1 0 2 = 1/2 := by
  unfold p309g1
  rw [p309_n_0_2_0, p309_n_0_2_3, p309_n_0_2_7]
  norm_num

theorem p309_g1_0_5 : p309g1 0 5 = 3/10 := by
  unfold p309g1
  rw [p309_n_0_5_0, p309_n_0_5_3, p309_n_0_5_7]
  norm_num

theorem p309_g1_2_0 : p309g1 2 0 = 2/5 := by
  unfold p309g1
  rw [p309_n_2_0_0, p309_n_2_0_3, p309_n_2_0_7]
  norm_num

theorem p309_g1_2_2 : p309g1 2 2 = 1 := by
  unfold p309g1
  rw [p309_n_2_2_0, p309_n_2_2_3, p309_n_2_2_7]
  norm_num

theorem p309_g1_2_5 : p309g1 2 5 = 3/5 := by
  unfold p309g1
  rw [p309_n_2_5_0, p309_n_2_5_3, p309_n_2_5_7]
  norm_num

theorem p309_g1_5_0 : p309g1 5 0 = 1/5 := by
  unfold p309g1
  rw [p309_n_5_0_0, p309_n_5_0_3, p309_n_5_0_7]
  norm_num

theorem p309_g1_5_2 : p309g1 5 2 = 1/5 := by
  unfold p309g1
  rw [p309_n_5_2_0, p309_n_5_2_3, p309_n_5_2_7]
  norm_num

theorem p309_g1_5_5 : p309g1 5 5 = 1 := by
  unfold p309g1
  rw [p309_n_5_5_0, p309_n_5_5_3, p309_n_5_5_7]
  norm_num

theorem p309_g2_0_0 : p309g2 0 0 = 3/10 := by
  unfold p309g2
  rw [p309_n_0_0_0, p309_n_0_0_3, p309_n_0_0_7]
  norm_num

theorem p309_g2_0_3 : p309g2 0 3 = 1/2 := by
  unfold p309g2
  rw [p309_n_0_3_0, p309_n_0_3_3, p309_n_0_3_7]
  norm_num

theorem p309_g2_0_7 : p309g2 0 7 = 7/10 := by
  unfold p309g2
  rw [p309_n_0_7_0, p309_n_0_7_3, p309_n_0_7_7]
  norm_num

theorem p309_g2_2_0 : p309g2 2 0 = 3/5 := by
  unfold p309g2
  rw [p309_n_2_0_0, p309_n_2_0_3, p309_n_2_0_7]
  norm_num

theorem p309_g2_2_3 : p309g2 2 3 = 1/5 := by
  unfold p309g2
  rw [p309_n_2_3_0, p309_n_2_3_3, p309_n_2_3_7]
  norm_num

theorem p309_g2_2_7 : p309g2 2 7 = 2/5 := by
  unfold p309g2
  rw [p309_n_2_7_0, p309_n_2_7_3, p309_n_2_7_7]
  norm_num

theorem p309_g2_5_0 : p309g2 5 0 = 4/5 := by
  unfold p309g2
  rw [p309_n_5_0_0, p309_n_5_0_3, p309_n_5_0_7]
  norm_num

theorem p309_g2_5_3 : p309g2 5 3 = 1/5 := by
  unfold p309g2
  rw [p309_n_5_3_0, p309_n_5_3_3, p309_n_5_3_7]
  norm_num

theorem p309_g2_5_7 : p309g2 5 7 = 1/5 := by
  unfold p309g2
  rw [p309_n_5_7_0, p309_n_5_7_3, p309_n_5_7_7]
  norm_num

theorem p309_m1_0 : p309m1 0 = 29/50 := by
  unfold p309m1
  rw [p309_g1_0_0, p309_g1_0_2, p309_g1_0_5]
  norm_num

theorem p309_m1_2 : p309m1 2 = 14/25 := by
  unfold p309m1
  rw [p309_g1_2_0, p309_g1_2_2, p309_g1_2_5]
  norm_num

theorem p309_m1_5 : p309m1 5 = 9/25 := by
  unfold p309m1
  rw [p309_g1_5_0, p309_g1_5_2, p309_g1_5_5]
  norm_num

theorem p309_m2_0 : p309m2 0 = 21/50 := by
  unfold p309m2
  rw [p309_g2_0_0, p309_g2_0_3, p309_g2_0_7]
  norm_num

theorem p309_m2_2 : p309m2 2 = 12/25 := by
  unfold p309m2
  rw [p309_g2_2_0, p309_g2_2_3, p309_g2_2_7]
  norm_num

theorem p309_m2_5 : p309m2 5 = 14/25 := by
  unfold p309m2
  rw [p309_g2_5_0, p309_g2_5_3, p309_g2_5_7]
  norm_num

theorem p309_out1 :
    expected (p309M 2 5) (fun x => expected (p309M 2 5) (fun y =>
      expected (p309M 3 7) (fun z => nearest (x, y, z)))) = 133/250 := by
  have e : (fun x : ℝ => expected (p309M 2 5) (fun y =>
      expected (p309M 3 7) (fun z => nearest (x, y, z)))) = p309m1 :=
    funext (fun x => p309_mid1 x)
  rw [e, p309_expected 2 5 p309m1 (p309_m1_nonneg 0) (p309_m1_nonneg 2) (p309_m1_nonneg 5),
    p309_m1_0, p309_m1_2, p309_m1_5]
  norm_num

theorem p309_out2 :
    expected (p309M 2 5) (fun x => expected (p309M 3 7) (fun y =>
      expected (p309M 3 7) (fun z => 1 - nearest (x, y, z)))) = 23/50 := by
  have e : (fun x : ℝ => expected (p309M 3 7) (fun y =>
      expected (p309M 3 7) (fun z => 1 - nearest (x, y, z)))) = p309m2 :=
    funext (fun x => p309_mid2 x)
  rw [e, p309_expected 2 5 p309m2 (p309_m2_nonneg 0) (p309_m2_nonneg 2) (p309_m2_nonneg 5),
    p309_m2_0, p309_m2_2, p309_m2_5]
  norm_num

theorem p309_acc : accuracy (p309M 2 5) (p309M 3 7) nearest = 62/125 := by
  have e := congrArg₂ (fun a b : ℝ => (a + b) / 2) p309_out1 p309_out2
  have e2 : accuracy (p309M 2 5) (p309M 3 7) nearest = (133/250 + 23/50) / 2 := e
  rw [e2]
  norm_num

end Arxiv240319237Corrected

open OMA.S_arxiv_2403_19237 Arxiv240319237Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_19237.main) := by
  intro h
  have h1 := h (p309M 2 5) (p309M 3 7) (p309_prob 2 5) (p309_prob 3 7) p309_ne
  rw [p309_acc] at h1
  norm_num at h1
