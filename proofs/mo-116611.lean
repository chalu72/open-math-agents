import OMAStatements.S_mo_116611

import Mathlib

/-!
# MathOverflow 116611 with minimizers that differ on the period: two C¹ minimizers agree on (0, 1)

Let s, t be minimizers of loss(u) = ∫_{(0,1)} (u − r₁)² + (u′ − r₂)² and m = (s + t)/2, which is C¹ with
m′ = (s′ + t′)/2 (`p320_mid_contDiff`, `p320_mid_deriv`). Writing A(u) for the integrand of the loss, pointwise
(s − t)² + (s′ − t′)² = 2·A(s) + 2·A(t) − 4·A(m). Each A(u) is integrable on (0, 1): u and u′ are continuous,
hence square integrable there, and r₁, r₂ are square integrable by hypothesis (`p320_memLp_of_continuous`,
`p320_integrable`). So the integrals split, and loss s ≤ loss m, loss t ≤ loss m give
∫_{(0,1)} (s − t)² + (s′ − t′)² ≤ 0 (`p320_key`). The integrand is continuous and nonnegative, so s = t almost
everywhere on (0, 1) and, by continuity, at every point of (0, 1) (`p320_eqOn`).
Only the two L² hypotheses, the two minimizers and the point where they differ are used.
-/

namespace Mo116611Corrected
open OMA.S_mo_116611

/-- A continuous function is square integrable on the unit interval. -/
theorem p320_memLp_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  rw [MeasureTheory.memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  have h : MeasureTheory.IntegrableOn (fun x => f x ^ 2) (Set.Icc (0 : ℝ) 1)
      MeasureTheory.volume := (hf.pow 2).integrableOn_Icc
  exact h.mono_set Set.Ioo_subset_Icc_self

/-- The integrand of the loss of a `C¹` function is integrable on the unit interval
(this is what allows the integrals to be split below). -/
theorem p320_integrable {r₁ r₂ u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (h1 : MeasureTheory.MemLp r₁ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (h2 : MeasureTheory.MemLp r₂ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    MeasureTheory.Integrable (fun x => (u x - r₁ x) ^ 2 + (deriv u x - r₂ x) ^ 2)
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have a : MeasureTheory.Integrable (fun x => (u x - r₁ x) ^ 2)
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ((p320_memLp_of_continuous hu.continuous).sub h1).integrable_sq
  have b : MeasureTheory.Integrable (fun x => (deriv u x - r₂ x) ^ 2)
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ((p320_memLp_of_continuous hu.continuous_deriv_one).sub h2).integrable_sq
  exact a.add b

/-- The midpoint of two `C¹` functions is `C¹`. -/
theorem p320_mid_contDiff {s t : ℝ → ℝ} (hs : ContDiff ℝ 1 s) (ht : ContDiff ℝ 1 t) :
    ContDiff ℝ 1 (fun x => (s x + t x) / 2) :=
  (hs.add ht).div_const 2

/-- The derivative of the midpoint is the midpoint of the derivatives. -/
theorem p320_mid_deriv {s t : ℝ → ℝ} (hs : ContDiff ℝ 1 s) (ht : ContDiff ℝ 1 t) (x : ℝ) :
    deriv (fun y => (s y + t y) / 2) x = (deriv s x + deriv t x) / 2 := by
  have h1 : HasDerivAt s (deriv s x) x :=
    ((hs.differentiable _root_.one_ne_zero) x).hasDerivAt
  have h2 : HasDerivAt t (deriv t x) x :=
    ((ht.differentiable _root_.one_ne_zero) x).hasDerivAt
  exact ((h1.add h2).div_const 2).deriv

/-- Parallelogram identity plus minimality: the squared distance of two minimizers
has a nonpositive integral over the unit interval. -/
theorem p320_key {r₁ r₂ s t : ℝ → ℝ}
    (h1 : MeasureTheory.MemLp r₁ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (h2 : MeasureTheory.MemLp r₂ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hs : OMA.S_mo_116611.IsMinimizer r₁ r₂ s) (ht : OMA.S_mo_116611.IsMinimizer r₁ r₂ t) :
    ∫ x in Set.Ioo (0 : ℝ) 1, ((s x - t x) ^ 2 + (deriv s x - deriv t x) ^ 2) ≤ 0 := by
  have hm : ContDiff ℝ 1 (fun x => (s x + t x) / 2) := p320_mid_contDiff hs.1 ht.1
  have ls : ∫ x in Set.Ioo (0 : ℝ) 1, ((s x - r₁ x) ^ 2 + (deriv s x - r₂ x) ^ 2) ≤
      ∫ x in Set.Ioo (0 : ℝ) 1,
        (((s x + t x) / 2 - r₁ x) ^ 2 + ((deriv s x + deriv t x) / 2 - r₂ x) ^ 2) := by
    have h := hs.2 _ hm
    unfold OMA.S_mo_116611.loss at h
    simpa only [p320_mid_deriv hs.1 ht.1] using h
  have lt : ∫ x in Set.Ioo (0 : ℝ) 1, ((t x - r₁ x) ^ 2 + (deriv t x - r₂ x) ^ 2) ≤
      ∫ x in Set.Ioo (0 : ℝ) 1,
        (((s x + t x) / 2 - r₁ x) ^ 2 + ((deriv s x + deriv t x) / 2 - r₂ x) ^ 2) := by
    have h := ht.2 _ hm
    unfold OMA.S_mo_116611.loss at h
    simpa only [p320_mid_deriv hs.1 ht.1] using h
  have is : MeasureTheory.Integrable (fun x => (s x - r₁ x) ^ 2 + (deriv s x - r₂ x) ^ 2)
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := p320_integrable hs.1 h1 h2
  have it : MeasureTheory.Integrable (fun x => (t x - r₁ x) ^ 2 + (deriv t x - r₂ x) ^ 2)
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := p320_integrable ht.1 h1 h2
  have im : MeasureTheory.Integrable
      (fun x => ((s x + t x) / 2 - r₁ x) ^ 2 + ((deriv s x + deriv t x) / 2 - r₂ x) ^ 2)
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have h := p320_integrable hm h1 h2
    simpa only [p320_mid_deriv hs.1 ht.1] using h
  have i2 : MeasureTheory.Integrable
      (fun x => 2 * ((s x - r₁ x) ^ 2 + (deriv s x - r₂ x) ^ 2) +
        2 * ((t x - r₁ x) ^ 2 + (deriv t x - r₂ x) ^ 2))
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (is.const_mul 2).add (it.const_mul 2)
  have e : ∫ x in Set.Ioo (0 : ℝ) 1, ((s x - t x) ^ 2 + (deriv s x - deriv t x) ^ 2) =
      2 * (∫ x in Set.Ioo (0 : ℝ) 1, ((s x - r₁ x) ^ 2 + (deriv s x - r₂ x) ^ 2)) +
      2 * (∫ x in Set.Ioo (0 : ℝ) 1, ((t x - r₁ x) ^ 2 + (deriv t x - r₂ x) ^ 2)) -
      4 * (∫ x in Set.Ioo (0 : ℝ) 1,
        (((s x + t x) / 2 - r₁ x) ^ 2 + ((deriv s x + deriv t x) / 2 - r₂ x) ^ 2)) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add (is.const_mul 2) (it.const_mul 2),
      ← MeasureTheory.integral_sub i2 (im.const_mul 4)]
    congr 1
    funext x
    ring
  rw [e]
  linarith

/-- Two minimizers agree on the open unit interval. -/
theorem p320_eqOn {r₁ r₂ s t : ℝ → ℝ}
    (h1 : MeasureTheory.MemLp r₁ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (h2 : MeasureTheory.MemLp r₂ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hs : OMA.S_mo_116611.IsMinimizer r₁ r₂ s) (ht : OMA.S_mo_116611.IsMinimizer r₁ r₂ t) :
    Set.EqOn s t (Set.Ioo (0 : ℝ) 1) := by
  have hD : Continuous (fun x => (s x - t x) ^ 2 + (deriv s x - deriv t x) ^ 2) :=
    ((hs.1.continuous.sub ht.1.continuous).pow 2).add
      ((hs.1.continuous_deriv_one.sub ht.1.continuous_deriv_one).pow 2)
  have iD : MeasureTheory.Integrable
      (fun x => (s x - t x) ^ 2 + (deriv s x - deriv t x) ^ 2)
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have h : MeasureTheory.IntegrableOn
        (fun x => (s x - t x) ^ 2 + (deriv s x - deriv t x) ^ 2) (Set.Icc (0 : ℝ) 1)
        MeasureTheory.volume := hD.integrableOn_Icc
    exact h.mono_set Set.Ioo_subset_Icc_self
  have nn : (0 : ℝ → ℝ) ≤ fun x => (s x - t x) ^ 2 + (deriv s x - deriv t x) ^ 2 :=
    fun x => _root_.add_nonneg (_root_.sq_nonneg _) (_root_.sq_nonneg _)
  have h0 : ∫ x in Set.Ioo (0 : ℝ) 1, ((s x - t x) ^ 2 + (deriv s x - deriv t x) ^ 2) = 0 :=
    _root_.le_antisymm (p320_key h1 h2 hs ht) (MeasureTheory.integral_nonneg nn)
  have hae : (fun x => (s x - t x) ^ 2 + (deriv s x - deriv t x) ^ 2)
      =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg nn iD).1 h0
  have hst : s =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] t := by
    filter_upwards [hae] with x hx
    have hx' : (s x - t x) ^ 2 + (deriv s x - deriv t x) ^ 2 = 0 := hx
    have hsq : (s x - t x) ^ 2 = 0 :=
      _root_.le_antisymm (by linarith [_root_.sq_nonneg (deriv s x - deriv t x)])
        (_root_.sq_nonneg _)
    exact _root_.sub_eq_zero.1 (_root_.pow_eq_zero_iff _root_.two_ne_zero |>.1 hsq)
  exact MeasureTheory.Measure.eqOn_Ioo_of_ae_eq MeasureTheory.volume hst
    hs.1.continuous.continuousOn ht.1.continuous.continuousOn

end Mo116611Corrected

open OMA.S_mo_116611 Mo116611Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116611.main) := by
  rintro ⟨r₁, r₂, -, -, h1, h2, s, t, ⟨x, hx, hne⟩, hs, ht, -, -⟩
  exact hne (p320_eqOn h1 h2 hs ht hx)
