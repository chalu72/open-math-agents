import OMAStatements.S_mo_78925

import Mathlib

/-!
# MathOverflow 78925 with the start at time 0 included

Let S(t) = ∫_0^L kernel(t,x,y) dy, a = x/(2L) and τ = πt/L². Integrating the sine series termwise gives
S(t) = 1 − 2∫_a^{a+1/2} cosKernel(b,τ) db with the Jacobi theta kernel of Mathlib; its functional equation and a uniform
Gaussian bound on [a, a+1/2] ⊂ (0,1) give S(t) → 1 as t → 0+. The exit density
g(t) = (π/L²)(sinKernel(a,τ) − sinKernel(a+1/2,τ)) is continuous, bounded and zero for t ≤ 0, and S(t) = 1 − ∫_0^t g. The
renewal equation f = g + g∗f is solved by a Picard series with n-th term at most M(Mt)^n/n!. Fubini gives
f∗S = ∫(f − g∗f) = ∫_0^t g = 1 − S, which is the corrected identity.
-/

namespace Mo78925Corrected
open OMA.S_mo_78925 Real
open scoped Interval

/-- Termwise integration of a series of continuous functions with a summable constant bound. -/
theorem mo78925_termwise {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {c d : ℝ} {B : ℕ → ℝ}
    (hF : ∀ n, Continuous (F n)) (hB : ∀ n, ∀ t ∈ Set.uIcc c d, |F n t| ≤ B n)
    (hs : Summable B) (hl : ∀ t ∈ Set.uIcc c d, HasSum (fun n ↦ F n t) (f t)) :
    HasSum (fun n ↦ ∫ t in c..d, F n t) (∫ t in c..d, f t) := by
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ ↦ B n)
    (fun n ↦ (hF n).aestronglyMeasurable) (fun n ↦ ?_) ?_ ?_ ?_
  · exact MeasureTheory.ae_of_all _ fun t ht ↦ hB n t (Set.uIoc_subset_uIcc ht)
  · exact MeasureTheory.ae_of_all _ fun t _ ↦ hs
  · exact intervalIntegrable_const
  · exact MeasureTheory.ae_of_all _ fun t ht ↦ hl t (Set.uIoc_subset_uIcc ht)

/-- Picard iterates of the renewal equation, frozen for negative times. -/
noncomputable def mo78925_iter (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t ↦ g (max t 0)
  | n + 1 => fun t ↦ ∫ s in (0 : ℝ)..(max t 0), g (max t 0 - s) * mo78925_iter g n s

theorem mo78925_iter_cont (g : ℝ → ℝ) (hg : Continuous g) (n : ℕ) :
    Continuous (mo78925_iter g n) := by
  induction n with
  | zero => exact hg.comp (by fun_prop)
  | succ n ih =>
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun t s ↦ g (max t 0 - s) * mo78925_iter g n s) ?_ (by fun_prop)
    simp only [Function.uncurry_def]
    exact (hg.comp (by fun_prop)).mul (ih.comp continuous_snd)

theorem mo78925_iter_bound (g : ℝ → ℝ) (M : ℝ) (hM : ∀ t, |g t| ≤ M) (n : ℕ) :
    ∀ t, |mo78925_iter g n t| ≤ M * ((M * max t 0) ^ n / n.factorial) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  induction n with
  | zero => intro t; simpa [mo78925_iter] using hM (max t 0)
  | succ n ih =>
    intro t
    have hT : 0 ≤ max t 0 := le_max_right _ _
    simp only [mo78925_iter]
    generalize max t 0 = T at hT
    have h1 : ‖∫ s in (0 : ℝ)..T, g (T - s) * mo78925_iter g n s‖ ≤
        ∫ s in (0 : ℝ)..T, M * (M * M ^ n / n.factorial) * s ^ n := by
      refine intervalIntegral.norm_integral_le_of_norm_le hT
        (MeasureTheory.ae_of_all _ fun s hs ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
      have h2 := ih s
      rw [max_eq_left hs.1.le] at h2
      rw [Real.norm_eq_abs, abs_mul]
      calc |g (T - s)| * |mo78925_iter g n s|
          ≤ M * (M * ((M * s) ^ n / n.factorial)) :=
            mul_le_mul (hM _) h2 (abs_nonneg _) hM0
        _ = _ := by rw [mul_pow]; ring
    rw [Real.norm_eq_abs] at h1
    refine h1.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- Solution of the Volterra equation `f = g + g * f` for a bounded continuous `g`. -/
theorem mo78925_volterra (g : ℝ → ℝ) (hg : Continuous g) (M : ℝ) (hM : ∀ t, |g t| ≤ M) :
    ∃ f : ℝ → ℝ, Continuous f ∧
      ∀ t, 0 ≤ t → f t = g t + ∫ s in (0 : ℝ)..t, g (t - s) * f s := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hsum : ∀ T : ℝ, Summable fun n : ℕ ↦ M * ((M * T) ^ n / n.factorial) := fun T ↦
    (Real.summable_pow_div_factorial (M * T)).mul_left M
  have hle : ∀ T, 0 ≤ T → ∀ n : ℕ, ∀ t ≤ T,
      |mo78925_iter g n t| ≤ M * ((M * T) ^ n / n.factorial) := by
    intro T hT n t ht
    refine (mo78925_iter_bound g M hM n t).trans ?_
    have h0 : 0 ≤ max t 0 := le_max_right _ _
    have h1 : max t 0 ≤ T := max_le ht hT
    gcongr
  have hS : ∀ t, Summable fun n ↦ mo78925_iter g n t := fun t ↦
    Summable.of_norm_bounded (hsum (max t 0))
      fun n ↦ hle _ (le_max_right _ _) n t (le_max_left _ _)
  refine ⟨fun t ↦ ∑' n, mo78925_iter g n t, ?_, fun t ht ↦ ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t
    have h : ContinuousOn (fun t ↦ ∑' n, mo78925_iter g n t) (Set.Iic (|t| + 1)) :=
      continuousOn_tsum (fun n ↦ (mo78925_iter_cont g hg n).continuousOn) (hsum (|t| + 1))
        fun n s hs ↦ hle _ (by positivity) n s hs
    exact h.continuousAt (Iic_mem_nhds (by linarith [le_abs_self t]))
  · have h1 : HasSum (fun n ↦ ∫ s in (0 : ℝ)..t, g (t - s) * mo78925_iter g n s)
        (∫ s in (0 : ℝ)..t, g (t - s) * ∑' n, mo78925_iter g n s) := by
      refine mo78925_termwise (B := fun n ↦ M * (M * ((M * t) ^ n / n.factorial)))
        (fun n ↦ (hg.comp (by fun_prop)).mul (mo78925_iter_cont g hg n)) (fun n s hs ↦ ?_)
        ((hsum t).mul_left M) (fun s _ ↦ (hS s).hasSum.mul_left _)
      rw [Set.uIcc_of_le ht] at hs
      rw [abs_mul]
      exact mul_le_mul (hM _) (hle t ht n s hs.2) (abs_nonneg _) hM0
    have h2 : ∀ n, (∫ s in (0 : ℝ)..t, g (t - s) * mo78925_iter g n s) =
        mo78925_iter g (n + 1) t := by
      intro n
      simp only [mo78925_iter, max_eq_left ht]
    simp only [h2] at h1
    change ∑' n, mo78925_iter g n t = _
    rw [← h1.tsum_eq, (hS t).tsum_eq_zero_add]
    simp only [mo78925_iter, max_eq_left ht]

/-- The renewal argument: if `S = 1 - ∫ g`, the solution of `f = g + g * f` satisfies
`S + f * S = 1`. -/
theorem mo78925_renewal (g S : ℝ → ℝ) (hg : Continuous g) (h0 : ∀ t ≤ 0, g t = 0)
    (M : ℝ) (hM : ∀ t, |g t| ≤ M) (hS : ∀ t, 0 < t → S t = 1 - ∫ r in (0 : ℝ)..t, g r) :
    ∃ f : ℝ → ℝ, ∀ t, 0 < t → S t + (∫ s in (0 : ℝ)..t, f s * S (t - s)) = 1 := by
  obtain ⟨f, hf, hfe⟩ := mo78925_volterra g hg M hM
  refine ⟨f, fun t ht ↦ ?_⟩
  have hii : ∀ a b, IntervalIntegrable g MeasureTheory.volume a b :=
    fun a b ↦ hg.intervalIntegrable a b
  have hz : ∀ a b, a ≤ 0 → b ≤ 0 → (∫ r in a..b, g r) = 0 := by
    intro a b ha hb
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)), intervalIntegral.integral_zero]
    intro r hr
    exact h0 r (hr.2.trans (max_le ha hb))
  have e1 : (∫ s in (0 : ℝ)..t, f s * S (t - s)) =
      ∫ s in (0 : ℝ)..t, (f s - ∫ r in (0 : ℝ)..t, f s * g (r - s)) := by
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [hS _ (sub_pos.2 hs.2), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun r ↦ g r) s,
      ← intervalIntegral.integral_add_adjacent_intervals (hii (0 - s) 0) (hii 0 (t - s)),
      hz (0 - s) 0 (by linarith [hs.1]) le_rfl]
    ring
  have hc2 : Continuous (Function.uncurry fun s r : ℝ ↦ f s * g (r - s)) := by
    simp only [Function.uncurry_def]
    exact (hf.comp continuous_fst).mul (hg.comp (by fun_prop))
  have e2 : (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..t, f s * g (r - s)) =
      ∫ r in (0 : ℝ)..t, (f r - g r) := by
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap]
    · refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le ht.le] at hr
      have hc : Continuous fun s ↦ f s * g (r - s) := hf.mul (hg.comp (by fun_prop))
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 r)
        (hc.intervalIntegrable r t)]
      have h3 : (∫ s in r..t, f s * g (r - s)) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)),
          intervalIntegral.integral_zero]
        intro s hs
        rw [Set.uIcc_of_le hr.2] at hs
        simp only
        rw [h0 _ (sub_nonpos.2 hs.1), mul_zero]
      rw [h3, hfe r hr.1, add_zero, add_sub_cancel_left]
      exact intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _
    · exact (hc2.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hc3 : Continuous fun s ↦ ∫ r in (0 : ℝ)..t, f s * g (r - s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc2 0 t
  rw [e1, intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hc3.intervalIntegrable _ _),
    e2, intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hii _ _), hS t ht]
  ring

/-- The sine kernel is continuous on the whole line (it vanishes to infinite order at `0+`). -/
theorem mo78925_sinKernel_cont (a : UnitAddCircle) : Continuous (HurwitzZeta.sinKernel a) := by
  have hlim : Filter.Tendsto (HurwitzZeta.sinKernel a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    obtain ⟨p, hp, hO⟩ := HurwitzZeta.isBigO_atTop_oddKernel a
    have h1 : Filter.Tendsto (fun u : ℝ ↦ u ^ (3 / 2 : ℝ) * HurwitzZeta.oddKernel a u)
        Filter.atTop (nhds 0) := by
      refine ((Asymptotics.isBigO_refl (fun u : ℝ ↦ u ^ (3 / 2 : ℝ)) Filter.atTop).mul
        hO).trans_tendsto ?_
      exact tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ hp
    refine (h1.comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t⁻¹ := inv_pos.2 ht
    simp only [Function.comp_apply]
    rw [HurwitzZeta.oddKernel_functional_equation, one_div, one_div, inv_inv, ← mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos ht' _).ne', one_mul]
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | ht | ht
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact (HurwitzZeta.sinKernel_undef a (le_of_lt hs)).symm
  · subst ht
    rw [continuousAt_iff_continuous_left'_right']
    have h00 : HurwitzZeta.sinKernel a 0 = 0 := HurwitzZeta.sinKernel_undef a le_rfl
    constructor
    · unfold ContinuousWithinAt
      rw [h00]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (HurwitzZeta.sinKernel_undef a (le_of_lt hs)).symm
    · unfold ContinuousWithinAt
      rw [h00]
      exact hlim
  · exact (HurwitzZeta.continuousOn_sinKernel a).continuousAt (Ioi_mem_nhds ht)

theorem mo78925_sinKernel_bdd (a : UnitAddCircle) :
    ∃ M, ∀ t, |HurwitzZeta.sinKernel a t| ≤ M := by
  obtain ⟨p, hp, hO⟩ := HurwitzZeta.isBigO_atTop_sinKernel a
  have h1 : Filter.Tendsto (HurwitzZeta.sinKernel a) Filter.atTop (nhds 0) := by
    refine hO.trans_tendsto ?_
    have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 p hp
    simpa only [Real.rpow_zero, one_mul] using this
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1
    ((tendsto_order.1 (tendsto_zero_iff_norm_tendsto_zero.1 h1)).2 1 one_pos)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    (mo78925_sinKernel_cont a).continuousOn
  refine ⟨max C 1, fun t ↦ ?_⟩
  rcases le_total t 0 with ht | ht
  · rw [HurwitzZeta.sinKernel_undef a ht, abs_zero]
    exact zero_le_one.trans (le_max_right _ _)
  · rcases le_total t R with h | h
    · exact (hC t ⟨ht, h⟩).trans (le_max_left _ _)
    · exact (hR t h).le.trans (le_max_right _ _)

theorem mo78925_cosKernel_cont {τ : ℝ} (hτ : 0 < τ) :
    Continuous fun b : ℝ ↦ HurwitzZeta.cosKernel (b : UnitAddCircle) τ := by
  have h : Continuous fun b : ℝ ↦ jacobiTheta₂ (b : ℂ) (Complex.I * τ) := by
    rw [continuous_iff_continuousAt]
    intro b
    exact (continuousAt_jacobiTheta₂ (b : ℂ) (by simpa using hτ)).comp
      (f := fun u : ℝ ↦ ((u : ℂ), Complex.I * (τ : ℂ))) (by fun_prop)
  have h2 := Complex.continuous_re.comp h
  refine h2.congr fun b ↦ ?_
  simp only [Function.comp_apply]
  rw [← HurwitzZeta.cosKernel_def, Complex.ofReal_re]

/-- Uniform decay of the even kernel away from the integers. -/
theorem mo78925_evenKernel_le {δ b u : ℝ} (hδ : 0 < δ) (h1 : δ ≤ b) (h2 : b ≤ 1 - δ)
    (hu : 1 ≤ u) :
    |HurwitzZeta.evenKernel (b : UnitAddCircle) u| ≤
      Real.exp (-(Real.pi * δ ^ 2) * (u - 1)) * HurwitzZeta.evenKernel (b : UnitAddCircle) 1 := by
  have hs := HurwitzZeta.hasSum_int_evenKernel b (zero_lt_one.trans_le hu)
  have hs1 := (HurwitzZeta.hasSum_int_evenKernel b zero_lt_one).mul_left
    (Real.exp (-(Real.pi * δ ^ 2) * (u - 1)))
  rw [abs_of_nonneg (hs.nonneg fun n ↦ (Real.exp_pos _).le)]
  refine hasSum_le (fun n ↦ ?_) hs hs1
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hn : δ ^ 2 ≤ ((n : ℝ) + b) ^ 2 := by
    rcases le_or_gt 0 n with h | h
    · have : (0 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_of_lt h)
      nlinarith
  have h3 : 0 ≤ Real.pi * (u - 1) := mul_nonneg Real.pi_pos.le (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hn h3]

/-- The integral of the cosine kernel over `[a, a + 1/2]` tends to zero at `0+`. -/
theorem mo78925_cos_int_lim {a : ℝ} (h0 : 0 < a) (h1 : a < 1 / 2) :
    Filter.Tendsto (fun τ : ℝ ↦ ∫ b in a..(a + 1 / 2),
      HurwitzZeta.cosKernel (b : UnitAddCircle) τ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ a ∧ a + 1 / 2 ≤ 1 - δ :=
    ⟨min a (1 / 2 - a), lt_min h0 (by linarith), min_le_left _ _,
      by linarith [min_le_right a (1 / 2 - a)]⟩
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := a) (b := a + 1 / 2)).exists_bound_of_continuousOn
    (mo78925_cosKernel_cont zero_lt_one).continuousOn
  have hp : 0 < Real.pi * δ ^ 2 := by positivity
  have hlim : Filter.Tendsto (fun τ : ℝ ↦ (Real.exp (Real.pi * δ ^ 2) * K) *
      ((τ⁻¹) ^ (1 / 2 : ℝ) * Real.exp (-(Real.pi * δ ^ 2) * τ⁻¹)) * |a + 1 / 2 - a|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have := (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) _ hp).comp
      tendsto_inv_nhdsGT_zero).const_mul (Real.exp (Real.pi * δ ^ 2) * K)).mul_const
        |a + 1 / 2 - a|
    simpa only [Function.comp_def, mul_zero, zero_mul] using this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with τ hτ
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun b hb ↦ ?_
  rw [Set.uIoc_of_le (by linarith)] at hb
  have hτi : 0 < τ⁻¹ := inv_pos.2 hτ.1
  have hr : 0 < (τ⁻¹) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hτi _
  have e1 : HurwitzZeta.cosKernel (b : UnitAddCircle) τ =
      (τ⁻¹) ^ (1 / 2 : ℝ) * HurwitzZeta.evenKernel (b : UnitAddCircle) τ⁻¹ := by
    rw [HurwitzZeta.evenKernel_functional_equation, ← mul_assoc, mul_one_div_cancel hr.ne',
      one_mul, one_div, inv_inv]
  have e2 : HurwitzZeta.evenKernel (b : UnitAddCircle) 1 =
      HurwitzZeta.cosKernel (b : UnitAddCircle) 1 := by
    rw [HurwitzZeta.evenKernel_functional_equation, Real.one_rpow, div_one, one_mul]
  have h3 := mo78925_evenKernel_le hδ (hδ1.trans hb.1.le) (hb.2.trans hδ2)
    ((one_le_inv₀ hτ.1).2 hτ.2)
  have h4 := (le_abs_self _).trans (hK b ⟨hb.1.le, hb.2⟩)
  rw [e2] at h3
  rw [e1, Real.norm_eq_abs, abs_mul, abs_of_pos hr]
  calc (τ⁻¹) ^ (1 / 2 : ℝ) * |HurwitzZeta.evenKernel (b : UnitAddCircle) τ⁻¹|
      ≤ (τ⁻¹) ^ (1 / 2 : ℝ) * (Real.exp (-(Real.pi * δ ^ 2) * (τ⁻¹ - 1)) * K) :=
        mul_le_mul_of_nonneg_left
          (h3.trans (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le)) hr.le
    _ = _ := by
        rw [show -(Real.pi * δ ^ 2) * (τ⁻¹ - 1) =
          Real.pi * δ ^ 2 + -(Real.pi * δ ^ 2) * τ⁻¹ by ring, Real.exp_add]
        ring

theorem mo78925_summable (k : ℕ) {r : ℝ} (hr : 0 < r) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * r) := by
  have h := (summable_nat_add_iff 1).2
    (Real.summable_pow_mul_exp_neg_nat_mul k (mul_pos Real.pi_pos hr))
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) h
  push_cast
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (mul_pos Real.pi_pos hr).le]

/-- Coefficients of the survival series. -/
noncomputable def mo78925_coef (a : ℝ) (n : ℕ) : ℝ :=
  2 * Real.sin (2 * Real.pi * a * ((n : ℝ) + 1)) * (1 - Real.cos (Real.pi * ((n : ℝ) + 1))) /
    (Real.pi * ((n : ℝ) + 1))

/-- The survival function as a series. -/
theorem mo78925_hasSum_surv {L x t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ mo78925_coef (x / (2 * L)) n *
      Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (Real.pi * t / L ^ 2)))
      (∫ y in (0 : ℝ)..L, kernel L t x y) := by
  have hr : 0 < Real.pi * t / L ^ 2 := by positivity
  have hexp : ∀ n : ℕ, Real.exp (-((((n : ℝ) + 1) * (Real.pi / L)) ^ 2) * t) =
      Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (Real.pi * t / L ^ 2)) := by
    intro n
    congr 1
    field_simp
  have hsum : Summable fun n : ℕ ↦
      Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (Real.pi * t / L ^ 2)) := by
    simpa only [pow_zero, one_mul] using mo78925_summable 0 hr
  have hb : ∀ (n : ℕ) (y : ℝ),
      |Real.exp (-((((n : ℝ) + 1) * (Real.pi / L)) ^ 2) * t) *
        Real.sin (((n : ℝ) + 1) * (Real.pi / L) * x) *
        Real.sin (((n : ℝ) + 1) * (Real.pi / L) * y)| ≤
      Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (Real.pi * t / L ^ 2)) := by
    intro n y
    rw [hexp, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
    refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
    exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
  have h1 : HasSum (fun n : ℕ ↦ ∫ y in (0 : ℝ)..L,
      Real.exp (-((((n : ℝ) + 1) * (Real.pi / L)) ^ 2) * t) *
        Real.sin (((n : ℝ) + 1) * (Real.pi / L) * x) *
        Real.sin (((n : ℝ) + 1) * (Real.pi / L) * y))
      (∫ y in (0 : ℝ)..L, ∑' n : ℕ,
      Real.exp (-((((n : ℝ) + 1) * (Real.pi / L)) ^ 2) * t) *
        Real.sin (((n : ℝ) + 1) * (Real.pi / L) * x) *
        Real.sin (((n : ℝ) + 1) * (Real.pi / L) * y)) :=
    mo78925_termwise (fun n ↦ by fun_prop) (fun n y _ ↦ hb n y) hsum
      fun y _ ↦ (Summable.of_norm_bounded hsum fun n ↦ hb n y).hasSum
  have h2 := h1.mul_left (2 / L)
  have h3 : (∫ y in (0 : ℝ)..L, kernel L t x y) = 2 / L * ∫ y in (0 : ℝ)..L, ∑' n : ℕ,
      Real.exp (-((((n : ℝ) + 1) * (Real.pi / L)) ^ 2) * t) *
        Real.sin (((n : ℝ) + 1) * (Real.pi / L) * x) *
        Real.sin (((n : ℝ) + 1) * (Real.pi / L) * y) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ if_pos ht
  rw [h3]
  refine h2.congr_fun fun n ↦ ?_
  have hN : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hc : ((n : ℝ) + 1) * (Real.pi / L) ≠ 0 := by positivity
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun y ↦ Real.sin y) hc, integral_sin, mul_zero,
    Real.cos_zero, hexp, smul_eq_mul, mo78925_coef,
    show ((n : ℝ) + 1) * (Real.pi / L) * L = Real.pi * ((n : ℝ) + 1) by field_simp,
    show ((n : ℝ) + 1) * (Real.pi / L) * x = 2 * Real.pi * (x / (2 * L)) * ((n : ℝ) + 1) by
      field_simp]
  field_simp

/-- The exit density. -/
noncomputable def mo78925_dens (L a t : ℝ) : ℝ :=
  Real.pi / L ^ 2 * (HurwitzZeta.sinKernel (a : UnitAddCircle) (Real.pi * t / L ^ 2) -
    HurwitzZeta.sinKernel ((a + 1 / 2 : ℝ) : UnitAddCircle) (Real.pi * t / L ^ 2))

theorem mo78925_hasSum_sin (b : ℝ) {r : ℝ} (hr : 0 < r) :
    HasSum (fun n : ℕ ↦ 2 * ((n : ℝ) + 1) * Real.sin (2 * Real.pi * b * ((n : ℝ) + 1)) *
      Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * r)) (HurwitzZeta.sinKernel (b : UnitAddCircle) r) := by
  have h := (hasSum_nat_add_iff' 1).2 (HurwitzZeta.hasSum_nat_sinKernel b hr)
  simpa only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_mul, sub_zero, Nat.cast_add,
    Nat.cast_one] using h

theorem mo78925_sin_half (a : ℝ) (n : ℕ) :
    Real.sin (2 * Real.pi * (a + 1 / 2) * ((n : ℝ) + 1)) =
      Real.sin (2 * Real.pi * a * ((n : ℝ) + 1)) * Real.cos (Real.pi * ((n : ℝ) + 1)) := by
  have h0 : Real.sin (Real.pi * ((n : ℝ) + 1)) = 0 := by
    have := Real.sin_nat_mul_pi (n + 1)
    push_cast at this
    rwa [mul_comm]
  rw [show 2 * Real.pi * (a + 1 / 2) * ((n : ℝ) + 1) =
    2 * Real.pi * a * ((n : ℝ) + 1) + Real.pi * ((n : ℝ) + 1) by ring, Real.sin_add, h0,
    mul_zero, add_zero]

/-- The density integrates to the decrease of the survival function. -/
theorem mo78925_dens_int {L x t₁ t₂ : ℝ} (hL : 0 < L) (h1 : 0 < t₁) (h2 : t₁ ≤ t₂) :
    (∫ t in t₁..t₂, mo78925_dens L (x / (2 * L)) t) =
      (∫ y in (0 : ℝ)..L, kernel L t₁ x y) - ∫ y in (0 : ℝ)..L, kernel L t₂ x y := by
  have hs := (mo78925_hasSum_surv (x := x) hL h1).sub
    (mo78925_hasSum_surv (x := x) hL (h1.trans_le h2))
  generalize x / (2 * L) = a at hs ⊢
  have hC : 0 < Real.pi / L ^ 2 := by positivity
  have hd : HasSum (fun n : ℕ ↦ ∫ t in t₁..t₂, Real.pi / L ^ 2 *
      (2 * ((n : ℝ) + 1) * Real.sin (2 * Real.pi * a * ((n : ℝ) + 1)) *
          Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (Real.pi * t / L ^ 2)) -
        2 * ((n : ℝ) + 1) * Real.sin (2 * Real.pi * (a + 1 / 2) * ((n : ℝ) + 1)) *
          Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (Real.pi * t / L ^ 2))))
      (∫ t in t₁..t₂, mo78925_dens L a t) := by
    refine mo78925_termwise (B := fun n : ℕ ↦ Real.pi / L ^ 2 * (4 * (((n : ℝ) + 1) ^ 1 *
      Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (Real.pi * t₁ / L ^ 2)))))
      (fun n ↦ by fun_prop) (fun n t ht ↦ ?_)
      (((mo78925_summable 1 (by positivity)).mul_left 4).mul_left _) (fun t ht ↦ ?_)
    · rw [Set.uIcc_of_le h2] at ht
      rw [abs_mul, abs_of_pos hC]
      refine mul_le_mul_of_nonneg_left ?_ hC.le
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (show (0 : ℝ) < 2 * ((n : ℝ) + 1) by positivity)]
      have e1 : |Real.sin (2 * Real.pi * a * ((n : ℝ) + 1)) -
          Real.sin (2 * Real.pi * (a + 1 / 2) * ((n : ℝ) + 1))| ≤ 2 := by
        refine (abs_sub _ _).trans ?_
        linarith [Real.abs_sin_le_one (2 * Real.pi * a * ((n : ℝ) + 1)),
          Real.abs_sin_le_one (2 * Real.pi * (a + 1 / 2) * ((n : ℝ) + 1))]
      have e2 : Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (Real.pi * t / L ^ 2)) ≤
          Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (Real.pi * t₁ / L ^ 2)) := by
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left ?_ ?_)
        · have := ht.1
          have := Real.pi_pos
          gcongr
        · have : 0 < Real.pi * ((n : ℝ) + 1) ^ 2 := by positivity
          linarith
      calc 2 * ((n : ℝ) + 1) * |Real.sin (2 * Real.pi * a * ((n : ℝ) + 1)) -
          Real.sin (2 * Real.pi * (a + 1 / 2) * ((n : ℝ) + 1))| *
          Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (Real.pi * t / L ^ 2))
          ≤ 2 * ((n : ℝ) + 1) * 2 *
          Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (Real.pi * t₁ / L ^ 2)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left e1 (by positivity)) e2
              (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    · rw [Set.uIcc_of_le h2] at ht
      have hr : 0 < Real.pi * t / L ^ 2 := by
        have := h1.trans_le ht.1
        positivity
      exact ((mo78925_hasSum_sin a hr).sub (mo78925_hasSum_sin (a + 1 / 2) hr)).mul_left _
  refine hd.unique (hs.congr_fun fun n ↦ ?_)
  have hN : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hder : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt (fun t ↦ -(mo78925_coef a n *
      Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (Real.pi * t / L ^ 2))))
      (Real.pi / L ^ 2 *
      (2 * ((n : ℝ) + 1) * Real.sin (2 * Real.pi * a * ((n : ℝ) + 1)) *
          Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (Real.pi * t / L ^ 2)) -
        2 * ((n : ℝ) + 1) * Real.sin (2 * Real.pi * (a + 1 / 2) * ((n : ℝ) + 1)) *
          Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (Real.pi * t / L ^ 2)))) t := by
    intro t _
    have h := (((((hasDerivAt_id t).const_mul Real.pi).div_const (L ^ 2)).const_mul
      (-Real.pi * ((n : ℝ) + 1) ^ 2)).exp.const_mul (mo78925_coef a n)).neg
    refine h.congr_deriv ?_
    rw [mo78925_sin_half, mo78925_coef]
    simp only [id]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- The survival function through the cosine kernel. -/
theorem mo78925_surv_eq {L x t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    (∫ y in (0 : ℝ)..L, kernel L t x y) = 1 - 2 * ∫ b in (x / (2 * L))..(x / (2 * L) + 1 / 2),
      HurwitzZeta.cosKernel (b : UnitAddCircle) (Real.pi * t / L ^ 2) := by
  have hs := mo78925_hasSum_surv (x := x) hL ht
  generalize x / (2 * L) = a at hs ⊢
  have hr : 0 < Real.pi * t / L ^ 2 := by positivity
  generalize Real.pi * t / L ^ 2 = r at hs hr ⊢
  have hsum : Summable fun n : ℕ ↦ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * r) := by
    simpa only [pow_zero, one_mul] using (mo78925_summable 0 hr).mul_left 2
  have hc : HasSum (fun n : ℕ ↦ ∫ b in a..(a + 1 / 2),
      2 * Real.cos (2 * Real.pi * b * ((n : ℝ) + 1)) * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * r))
      (∫ b in a..(a + 1 / 2), (HurwitzZeta.cosKernel (b : UnitAddCircle) r - 1)) := by
    refine mo78925_termwise (fun n ↦ by fun_prop) (fun n b _ ↦ ?_) hsum
      fun b _ ↦ HurwitzZeta.hasSum_nat_cosKernel₀ b hr
    rw [abs_mul, abs_mul, abs_two, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    linarith [Real.abs_cos_le_one (2 * Real.pi * b * ((n : ℝ) + 1))]
  have h := hs.unique ((hc.mul_left (-2)).congr_fun fun n ↦ ?_)
  · rw [h, intervalIntegral.integral_sub
      ((mo78925_cosKernel_cont hr).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  · have hN : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hder : ∀ b ∈ Set.uIcc a (a + 1 / 2), HasDerivAt (fun b ↦
        Real.sin (2 * Real.pi * b * ((n : ℝ) + 1)) / (Real.pi * ((n : ℝ) + 1)) *
          Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * r))
        (2 * Real.cos (2 * Real.pi * b * ((n : ℝ) + 1)) *
          Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * r)) b := by
      intro b _
      have h := (((((hasDerivAt_id b).const_mul (2 * Real.pi)).mul_const
        ((n : ℝ) + 1)).sin).div_const (Real.pi * ((n : ℝ) + 1))).mul_const
          (Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * r))
      refine h.congr_deriv ?_
      simp only [id]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (Continuous.intervalIntegrable (by fun_prop) _ _), mo78925_sin_half, mo78925_coef]
    ring

theorem mo78925_surv_lim {L x : ℝ} (hx : 0 < x) (hxL : x < L) :
    Filter.Tendsto (fun t : ℝ ↦ ∫ y in (0 : ℝ)..L, kernel L t x y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hL : 0 < L := hx.trans hxL
  have ha1 : x / (2 * L) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  have hlim := mo78925_cos_int_lim (a := x / (2 * L)) (by positivity) ha1
  have hsc : Filter.Tendsto (fun t : ℝ ↦ Real.pi * t / L ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun t : ℝ ↦ Real.pi * t / L ^ 2 := by fun_prop
      have h := this.tendsto 0
      simp only [mul_zero, zero_div] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have : (0 : ℝ) < t := ht
      exact Set.mem_Ioi.2 (by positivity)
  have h := ((hlim.comp hsc).const_mul 2).const_sub 1
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (mo78925_surv_eq hL ht).symm

theorem mo78925_dens_cont (L a : ℝ) : Continuous (mo78925_dens L a) :=
  continuous_const.mul (((mo78925_sinKernel_cont _).comp (by fun_prop)).sub
    ((mo78925_sinKernel_cont _).comp (by fun_prop)))

theorem mo78925_surv_dens {L x t : ℝ} (hx : 0 < x) (hxL : x < L) (ht : 0 < t) :
    (∫ y in (0 : ℝ)..L, kernel L t x y) =
      1 - ∫ r in (0 : ℝ)..t, mo78925_dens L (x / (2 * L)) r := by
  have hc := mo78925_dens_cont L (x / (2 * L))
  have hii : ∀ a b, IntervalIntegrable (mo78925_dens L (x / (2 * L))) MeasureTheory.volume a b :=
    fun a b ↦ hc.intervalIntegrable a b
  have h1 : Filter.Tendsto (fun s : ℝ ↦ (∫ y in (0 : ℝ)..L, kernel L t x y) +
      ((∫ r in (0 : ℝ)..t, mo78925_dens L (x / (2 * L)) r) -
        ∫ r in (0 : ℝ)..s, mo78925_dens L (x / (2 * L)) r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((∫ y in (0 : ℝ)..L, kernel L t x y) +
        ((∫ r in (0 : ℝ)..t, mo78925_dens L (x / (2 * L)) r) - 0))) := by
    have h := (intervalIntegral.continuous_primitive hii 0).tendsto 0
    rw [intervalIntegral.integral_same] at h
    exact ((h.mono_left nhdsWithin_le_nhds).const_sub _).const_add _
  have h2 := tendsto_nhds_unique h1 ((mo78925_surv_lim hx hxL).congr' ?_)
  · linarith
  · filter_upwards [Ioc_mem_nhdsGT ht] with s hs
    have e1 := mo78925_dens_int (x := x) (hx.trans hxL) hs.1 hs.2
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hii 0 s) (hii s t)
    linarith

end Mo78925Corrected

open scoped Interval in
open OMA.S_mo_78925 Mo78925Corrected Real in
theorem OMA.solution : type_of% @OMA.S_mo_78925.main := by
  intro L hL x hx hxL
  obtain ⟨M₁, h₁⟩ := mo78925_sinKernel_bdd ((x / (2 * L) : ℝ) : UnitAddCircle)
  obtain ⟨M₂, h₂⟩ := mo78925_sinKernel_bdd ((x / (2 * L) + 1 / 2 : ℝ) : UnitAddCircle)
  have hC : 0 < Real.pi / L ^ 2 := by positivity
  obtain ⟨f, hf⟩ := mo78925_renewal (mo78925_dens L (x / (2 * L)))
    (fun t ↦ ∫ y in (0 : ℝ)..L, kernel L t x y) (mo78925_dens_cont _ _)
    (fun t ht ↦ by
      have h0 : Real.pi * t / L ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le ht) (sq_nonneg L)
      rw [mo78925_dens, HurwitzZeta.sinKernel_undef _ h0, HurwitzZeta.sinKernel_undef _ h0,
        sub_zero, mul_zero])
    (Real.pi / L ^ 2 * (M₁ + M₂))
    (fun t ↦ by
      rw [mo78925_dens, abs_mul, abs_of_pos hC]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (h₁ _) (h₂ _))) hC.le)
    (fun t ht ↦ mo78925_surv_dens hx hxL ht)
  refine ⟨f, fun t ht ↦ ?_⟩
  simp only [intervalIntegral.integral_const_mul]
  exact hf t ht
