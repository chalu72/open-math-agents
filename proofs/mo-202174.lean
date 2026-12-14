import OMAStatements.S_mo_202174

import Mathlib

/-!
# MathOverflow 202174: (1/(2π)) ∫_0^{2π} e^{z cos θ} dθ = e^{-z} M(1/2, 1, 2z)

cos θ = 2 cos²(θ/2) - 1, so e^{z cos θ} = e^{-z} e^{2z cos²(θ/2)}; expand the exponential series, integrate term by term
(dominated convergence) and use the Wallis integrals ∫_0^π cos^{2n} = π ∏_{i<n} (2i+1)/(2i+2) = π (1/2)_n / n!.
-/

namespace MO202174Corrected
open OMA.S_mo_202174 Real

theorem p75_wcos (n : ℕ) : ∫ x in (0 : ℝ)..π, cos x ^ (2 * n) =
    π * ∏ i ∈ Finset.range n, ((2 * i + 1 : ℝ) / (2 * i + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, integral_cos_pow, ih, Finset.prod_range_succ]
    simp
    push_cast
    field_simp

theorem p75_poch1 (n : ℕ) : (ascPochhammer ℝ n).eval 1 = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast; ring

theorem p75_pochh (n : ℕ) : (ascPochhammer ℝ n).eval (1 / 2) =
    (n.factorial : ℝ) * ∏ i ∈ Finset.range n, ((2 * i + 1 : ℝ) / (2 * i + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Finset.prod_range_succ]
    push_cast
    field_simp
    ring

theorem p75_half (n : ℕ) : ∫ x in (0 : ℝ)..(2 * π), cos (x / 2) ^ (2 * n) =
    2 * ∫ x in (0 : ℝ)..π, cos x ^ (2 * n) := by
  have h := intervalIntegral.integral_comp_div (a := 0) (b := 2 * π)
    (fun x => cos x ^ (2 * n)) (two_ne_zero' ℝ)
  rw [h, smul_eq_mul, zero_div, mul_div_cancel_left₀ π (two_ne_zero' ℝ)]

theorem p75_series (z : ℝ) : HasSum
    (fun n : ℕ => ∫ t in (0 : ℝ)..(2 * π), (2 * z) ^ n / (n.factorial : ℝ) * cos (t / 2) ^ (2 * n))
    (∫ t in (0 : ℝ)..(2 * π), exp (2 * z * cos (t / 2) ^ 2)) := by
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n _ => |2 * z| ^ n / (n.factorial : ℝ))
  · intro n
    exact (Continuous.aestronglyMeasurable (by fun_prop))
  · intro n
    refine Filter.Eventually.of_forall (fun t _ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_pow, Nat.abs_cast]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _))
  · exact Filter.Eventually.of_forall (fun t _ => Real.summable_pow_div_factorial _)
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall (fun t _ => ?_)
    have h := NormedSpace.expSeries_div_hasSum_exp (2 * z * cos (t / 2) ^ 2)
    rw [← congrFun Real.exp_eq_exp_ℝ] at h
    have e : (fun n : ℕ => (2 * z) ^ n / (n.factorial : ℝ) * cos (t / 2) ^ (2 * n)) =
        fun n : ℕ => (2 * z * cos (t / 2) ^ 2) ^ n / (n.factorial : ℝ) := by
      funext n
      rw [pow_mul]
      ring
    rw [e]; exact h

end MO202174Corrected

open OMA.S_mo_202174 MO202174Corrected Real in
theorem OMA.solution : type_of% @OMA.S_mo_202174.main := by
  intro z
  have hpt : ∀ θ : ℝ, exp (z * cos θ) = exp (-z) * exp (2 * z * cos (θ / 2) ^ 2) := by
    intro θ
    rw [← exp_add, cos_sq (θ / 2), show 2 * (θ / 2) = θ by ring]
    congr 1
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul]
  have hs := p75_series z
  have hterm : ∀ n : ℕ,
      (∫ t in (0 : ℝ)..(2 * π), (2 * z) ^ n / (n.factorial : ℝ) * cos (t / 2) ^ (2 * n)) =
        (2 * π) * ((ascPochhammer ℝ n).eval (1 / 2) * (2 * z) ^ n /
          ((ascPochhammer ℝ n).eval 1 * (n.factorial : ℝ))) := by
    intro n
    rw [intervalIntegral.integral_const_mul, p75_half, p75_wcos, p75_pochh, p75_poch1]
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    try ring
  simp_rw [hterm] at hs
  rw [← hs.tsum_eq, tsum_mul_left]
  have hpi : π ≠ 0 := pi_pos.ne'
  field_simp
