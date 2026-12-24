import OMAStatements.S_mo_1658

import Mathlib

/-!
# MathOverflow 1658 with positivity of the inner function as a hypothesis: √(1 + x) is not a signomial series

f(x) = x^(1/2) and g(x) = 1 + x are signomials and g is positive on the positive axis. Suppose h(x) = Σ a_n x^(p_n) equals
√(1 + x) for all x > 0. Convergence at x = e is absolute, so F(s) = Σ a_n exp(p_n s) is holomorphic on the half-plane
Re s < 1 (the terms are bounded there by |a_n| e^(p_n)). On the real axis F(t) = h(exp t), so F² = 1 + exp there, and by the
identity theorem on the whole half-plane. At s = πi this gives F(πi)² = 0, so F(πi) = 0; differentiating F² = 1 + exp at πi
gives 0 = exp(πi) = −1, a contradiction.
-/

namespace Mo1658Changed
open OMA.S_mo_1658 OMA.S_mo_1658

theorem sqrtSignomial : IsSignomial (fun x => x ^ (1 / 2 : ℝ)) := by
  refine ⟨fun n => if n = 0 then 1 else 0, fun _ => 1 / 2, fun _ => by norm_num, ?_⟩
  intro x _
  have h := hasSum_single (f := fun n : ℕ => (if n = 0 then (1 : ℝ) else 0) * x ^ (1 / 2 : ℝ)) 0
    (fun n hn => by simp only [if_neg hn, zero_mul])
  simpa only [if_true, one_mul] using h

theorem onePlusSignomial : IsSignomial (fun x => 1 + x) := by
  refine ⟨fun n => if n < 2 then 1 else 0, fun n => (n : ℝ), fun n => Nat.cast_nonneg n, ?_⟩
  intro x _
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
    (f := fun n : ℕ => (if n < 2 then (1 : ℝ) else 0) * x ^ (n : ℝ)) (s := Finset.range 2)
    (fun n hn => by
      have hn' : ¬ n < 2 := fun h => hn (Finset.mem_range.mpr h)
      simp only [if_neg hn', zero_mul])
  simpa [Finset.sum_range_succ] using h

/-- The entire-type series attached to signomial data is holomorphic on `re s < 1`. -/
theorem expSeriesDiff (a p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n)
    (hs : Summable (fun n => a n * (Real.exp 1) ^ p n)) :
    DifferentiableOn ℂ (fun s : ℂ => ∑' n, (a n : ℂ) * Complex.exp ((p n : ℂ) * s))
      {s : ℂ | s.re < 1} := by
  refine Complex.differentiableOn_tsum_of_summable_norm hs.abs (fun n => ?_)
    (isOpen_lt Complex.continuous_re continuous_const) (fun n w hw => ?_)
  · exact (((differentiable_id.const_mul (p n : ℂ)).cexp).const_mul (a n : ℂ)).differentiableOn
  · have hw' : w.re < 1 := hw
    rw [norm_mul, Complex.norm_real, Complex.norm_exp, Complex.re_ofReal_mul, abs_mul,
      Real.norm_eq_abs, ← Real.exp_mul, one_mul, abs_of_pos (Real.exp_pos (p n))]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    nlinarith [hp n]

/-- On the real axis the series is the signomial at `exp t`. -/
theorem expSeriesReal (a p : ℕ → ℝ) (y t : ℝ)
    (hs : HasSum (fun n => a n * (Real.exp t) ^ p n) y) :
    (∑' n, (a n : ℂ) * Complex.exp ((p n : ℂ) * (t : ℂ))) = (y : ℂ) := by
  have h := (Complex.hasSum_ofReal (L := SummationFilter.unconditional ℕ)).mpr hs
  rw [← h.tsum_eq]
  refine tsum_congr (fun n => ?_)
  rw [← Real.exp_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul,
    mul_comm (p n : ℂ)]

/-- No holomorphic function on `re s < 1` squares to `1 + exp s` on the real points. -/
theorem noHolomorphicRoot (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F {s : ℂ | s.re < 1})
    (hr : ∀ t : ℝ, F (t : ℂ) ^ 2 = 1 + Complex.exp (t : ℂ)) : False := by
  have hU : IsOpen {s : ℂ | s.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  have hG : DifferentiableOn ℂ (fun s => F s ^ 2 - (1 + Complex.exp s)) {s : ℂ | s.re < 1} :=
    (hF.pow 2).sub ((Complex.differentiable_exp.const_add 1).differentiableOn)
  have h0 : (0 : ℂ) ∈ {s : ℂ | s.re < 1} := by
    show (0 : ℂ).re < 1
    rw [Complex.zero_re]; exact one_pos
  have hpi : (Real.pi * Complex.I : ℂ) ∈ {s : ℂ | s.re < 1} := by
    show (Real.pi * Complex.I : ℂ).re < 1
    simp
  have ht : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := Complex.continuous_ofReal.tendsto 0
      rw [Complex.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact fun h => ht (Complex.ofReal_eq_zero.mp h)
  have hfr : ∃ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, F z ^ 2 - (1 + Complex.exp z) = 0 :=
    ht.frequently (Filter.Eventually.frequently
      (Filter.Eventually.of_forall (fun t => sub_eq_zero.mpr (hr t))))
  have hz := (hG.analyticOnNhd hU).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_re_lt 1).isPreconnected h0 hfr
  have hFp : F (Real.pi * Complex.I) = 0 := by
    have h1 : F (Real.pi * Complex.I) ^ 2 - (1 + Complex.exp (Real.pi * Complex.I)) = 0 := hz hpi
    rw [Complex.exp_pi_mul_I] at h1
    have h2 : F (Real.pi * Complex.I) ^ 2 = 0 := by linear_combination h1
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h2
  have hd := (hF.differentiableAt (hU.mem_nhds hpi)).hasDerivAt
  have hd1 := (hd.pow 2).sub ((Complex.hasDerivAt_exp (Real.pi * Complex.I)).const_add 1)
  have hd2 : HasDerivAt (fun _ : ℂ => (0 : ℂ)) 0 (Real.pi * Complex.I : ℂ) := hasDerivAt_const _ _
  have hd3 := hd2.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hpi) hz)
  have he := hd1.unique hd3
  rw [hFp, Complex.exp_pi_mul_I] at he
  norm_num at he

end Mo1658Changed

open OMA.S_mo_1658 Mo1658Changed OMA.S_mo_1658 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_1658.main) := by
  intro H
  obtain ⟨h, ⟨a, p, hp, hs⟩, hh⟩ := H _ _ sqrtSignomial onePlusSignomial
    (fun x hx => add_pos one_pos hx)
  refine noHolomorphicRoot _ (expSeriesDiff a p hp (hs _ (Real.exp_pos 1)).summable) (fun t => ?_)
  have hpos : (0 : ℝ) ≤ 1 + Real.exp t := (add_pos one_pos (Real.exp_pos t)).le
  have hsq : h (Real.exp t) ^ 2 = 1 + Real.exp t := by
    rw [hh _ (Real.exp_pos t)]
    show ((1 + Real.exp t) ^ (1 / 2 : ℝ)) ^ 2 = 1 + Real.exp t
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hpos]
  show (∑' n, (a n : ℂ) * Complex.exp ((p n : ℂ) * (t : ℂ))) ^ 2 = _
  rw [expSeriesReal a p _ t (hs _ (Real.exp_pos t)), ← Complex.ofReal_pow, hsq,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_exp]
