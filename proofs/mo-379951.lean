import OMAStatements.S_mo_379951

import Mathlib

/-!
# MathOverflow 379951: the Heisenberg uncertainty inequality in dimension one

∫ u² = −2 ∫ x u u′ (the derivative of x u² integrates to 0), then the Cauchy–Schwarz inequality; C = 2.
-/

namespace MO379951Corrected
open OMA.S_mo_379951 MeasureTheory

lemma heis_sq_cs (a : ℝ → ℝ) (hca : HasCompactSupport a) :
    HasCompactSupport (fun x => a x ^ 2) := by
  have h : HasCompactSupport (fun x => a x * a x) := hca.mul_right
  simpa only [pow_two] using h

lemma heis_sq_int (a : ℝ → ℝ) (ha : Continuous a) (hca : HasCompactSupport a) :
    Integrable (fun x => a x ^ 2) := by
  have h : HasCompactSupport (fun x => a x * a x) := hca.mul_right
  have h2 : Integrable (fun x => a x * a x) := (ha.mul ha).integrable_of_hasCompactSupport h
  simpa only [pow_two] using h2

lemma heis_cs (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b) :
    |∫ x : ℝ, a x * b x| ≤
      Real.sqrt (∫ x : ℝ, (a x) ^ 2) * Real.sqrt (∫ x : ℝ, (b x) ^ 2) := by
  have iaa : Integrable (fun x => (a x) ^ 2) := heis_sq_int a ha hca
  have ibb : Integrable (fun x => (b x) ^ 2) := heis_sq_int b hb hcb
  have hab : HasCompactSupport (fun x => a x * b x) := hca.mul_right
  have iab : Integrable (fun x => a x * b x) := (ha.mul hb).integrable_of_hasCompactSupport hab
  have hP : 0 ≤ ∫ x : ℝ, (a x) ^ 2 := integral_nonneg (fun x => sq_nonneg _)
  have key : ∀ s : ℝ, 0 ≤ (∫ x : ℝ, (a x) ^ 2) * (s * s) + (2 * ∫ x : ℝ, a x * b x) * s
      + ∫ x : ℝ, (b x) ^ 2 := by
    intro s
    have e : ∫ x : ℝ, (s * a x + b x) ^ 2 = (∫ x : ℝ, (a x) ^ 2) * (s * s)
        + (2 * ∫ x : ℝ, a x * b x) * s + ∫ x : ℝ, (b x) ^ 2 := by
      have e1 : (fun x => (s * a x + b x) ^ 2) =
          fun x => ((s * s) * (a x) ^ 2 + (2 * s) * (a x * b x)) + (b x) ^ 2 := by
        funext x; ring
      have i1 : Integrable (fun x => (s * s) * (a x) ^ 2) := iaa.const_mul _
      have i2 : Integrable (fun x => (2 * s) * (a x * b x)) := iab.const_mul _
      have i12 : Integrable (fun x => (s * s) * (a x) ^ 2 + (2 * s) * (a x * b x)) := i1.add i2
      rw [e1, integral_add i12 ibb, integral_add i1 i2, integral_const_mul,
        integral_const_mul]
      ring
    rw [← e]
    exact integral_nonneg (fun x => sq_nonneg _)
  have hd := discrim_le_zero key
  unfold discrim at hd
  rw [← Real.sqrt_mul hP]
  apply Real.abs_le_sqrt
  nlinarith

lemma heis_ibp (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hcs : HasCompactSupport u) :
    ∫ x : ℝ, (u x) ^ 2 = -2 * ∫ x : ℝ, (x * u x) * deriv u x := by
  have h1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hdiff : Differentiable ℝ u := (hu.of_le h1).differentiable one_ne_zero
  have hcont : Continuous u := hu.continuous
  have hdc : Continuous (deriv u) := hu.continuous_deriv h1
  have iuu : Integrable (fun x => (u x) ^ 2) := heis_sq_int u hcont hcs
  have hcxu : HasCompactSupport (fun x : ℝ => x * u x) := hcs.mul_left
  have hcxd : HasCompactSupport (fun x : ℝ => (x * u x) * deriv u x) := hcxu.mul_right
  have ixd : Integrable (fun x : ℝ => (x * u x) * deriv u x) :=
    ((continuous_id.mul hcont).mul hdc).integrable_of_hasCompactSupport hcxd
  have hcg : HasCompactSupport (fun x : ℝ => x * (u x) ^ 2) := (heis_sq_cs u hcs).mul_left
  have ig : Integrable (fun x : ℝ => x * (u x) ^ 2) :=
    (continuous_id.mul (hcont.pow 2)).integrable_of_hasCompactSupport hcg
  have hder : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x * (u x) ^ 2)
      ((u x) ^ 2 + 2 * ((x * u x) * deriv u x)) x := by
    intro x
    have hu' : HasDerivAt u (deriv u x) x := (hdiff x).hasDerivAt
    have h := (hasDerivAt_id' x).mul (hu'.mul hu')
    have e : (fun y : ℝ => y * u y ^ 2) = fun y => y * (u y * u y) := by funext y; ring
    rw [e]
    exact h.congr_deriv (by simp only [Pi.mul_apply]; ring)
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hder (iuu.add (ixd.const_mul 2)) ig
  rw [integral_add iuu (ixd.const_mul 2), integral_const_mul] at h0
  linarith

end MO379951Corrected

open OMA.S_mo_379951 MO379951Corrected MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_379951.main := by
  refine ⟨2, fun u hu hcs => ?_⟩
  have h1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hcs' : HasCompactSupport (fun x : ℝ => x * u x) := hcs.mul_left
  have hcsI := heis_cs (fun x => x * u x) (deriv u) (continuous_id.mul hu.continuous)
    (hu.continuous_deriv h1) hcs' hcs.deriv
  rw [heis_ibp u hu hcs]
  have := neg_abs_le (∫ x : ℝ, (x * u x) * deriv u x)
  nlinarith
