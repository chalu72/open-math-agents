import OMAStatements.S_mo_466716

import Mathlib

/-!
# MathOverflow 466716, scalar case with a locally integrable kernel: local existence

Let M = ∫₀¹ ‖k‖ and T = 1/(2(M + 1)). On the Banach space of bounded continuous functions ℝ → ℂ consider
Φ(φ)(t) = z − i·∫₀^{c(t)} g_φ(τ) dτ, where g_φ(τ) = ∫₀^τ k(s)·φ(τ − s) ds and c(t) = max 0 (min t T).
For a bounded continuous φ the function g_φ is continuous (dominated convergence with the bound ‖k(s)‖·‖φ‖) and
‖g_φ(τ)‖ ≤ M·‖φ‖ for 0 ≤ τ ≤ 1. Hence Φ maps the space to itself and is a contraction with constant M·T ≤ 1/2.
Its fixed point ψ satisfies ψ(0) = z and, for t in (0, T), ψ(u) = z − i·∫₀^u g_ψ near t; the fundamental theorem
of calculus gives ψ′(t) = −i·g_ψ(t), that is i·ψ′(t) = ∫₀^t k(s)·ψ(t − s) ds.
-/

namespace Mo466716Corrected
open OMA.S_mo_466716

-- A locally integrable kernel is interval integrable on every interval.
theorem mo466716_ii {k : ℝ → ℂ}
    (hk : MeasureTheory.LocallyIntegrable k MeasureTheory.volume) (a b : ℝ) :
    IntervalIntegrable k MeasureTheory.volume a b :=
  intervalIntegrable_iff.mpr
    ((hk.integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc)

-- The memory term g_φ(τ) = ∫₀^τ k(s) φ(τ - s) ds.
noncomputable def mo466716_g (k φ : ℝ → ℂ) (τ : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..τ, k s * φ (τ - s)

-- Integrability of the integrand of the memory term (kernel times a continuous function).
theorem mo466716_g_ii {k φ : ℝ → ℂ}
    (hk : MeasureTheory.LocallyIntegrable k MeasureTheory.volume) (hφ : Continuous φ)
    (τ a b : ℝ) :
    IntervalIntegrable (fun s => k s * φ (τ - s)) MeasureTheory.volume a b :=
  (mo466716_ii hk a b).mul_continuousOn
    (hφ.comp (continuous_const.sub continuous_id)).continuousOn

-- The memory term of a bounded continuous function is continuous (dominated convergence).
theorem mo466716_g_cont {k φ : ℝ → ℂ}
    (hk : MeasureTheory.LocallyIntegrable k MeasureTheory.volume) (hφ : Continuous φ)
    {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) : Continuous (mo466716_g k φ) := by
  rw [continuous_iff_continuousAt]
  intro τ₀
  have h := intervalIntegral.continuousAt_parametric_primitive_of_dominated
    (μ := MeasureTheory.volume) (F := fun (τ : ℝ) (s : ℝ) => k s * φ (τ - s))
    (fun s => ‖k s‖ * C) (-(|τ₀| + 1)) (|τ₀| + 1) (a₀ := 0) (b₀ := τ₀) (x₀ := τ₀)
    (fun τ => (hk.aestronglyMeasurable.restrict).mul
      ((hφ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable))
    (Filter.Eventually.of_forall fun τ => MeasureTheory.ae_of_all _ fun s => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
    ((mo466716_ii hk _ _).norm.mul_const C)
    (MeasureTheory.ae_of_all _ fun s =>
      (continuous_const.mul (hφ.comp (continuous_id.sub continuous_const))).continuousAt)
    ⟨by linarith [abs_nonneg τ₀], by linarith [abs_nonneg τ₀]⟩
    ⟨by linarith [neg_abs_le τ₀], by linarith [le_abs_self τ₀]⟩
    Real.volume_singleton
  exact h.comp (f := fun τ : ℝ => (τ, τ)) (continuous_id.prodMk continuous_id).continuousAt

-- Bound of the memory term on [0, 1].
theorem mo466716_g_bound {k φ : ℝ → ℂ}
    (hk : MeasureTheory.LocallyIntegrable k MeasureTheory.volume)
    {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    ‖mo466716_g k φ τ‖ ≤ (∫ s in (0 : ℝ)..1, ‖k s‖) * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  unfold mo466716_g
  calc ‖∫ s in (0 : ℝ)..τ, k s * φ (τ - s)‖ ≤ ∫ s in (0 : ℝ)..τ, ‖k s‖ * C :=
        intervalIntegral.norm_integral_le_of_norm_le h0
          (MeasureTheory.ae_of_all _ fun s _ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
          ((mo466716_ii hk _ _).norm.mul_const C)
    _ = (∫ s in (0 : ℝ)..τ, ‖k s‖) * C := intervalIntegral.integral_mul_const C _
    _ ≤ (∫ s in (0 : ℝ)..1, ‖k s‖) * C :=
        mul_le_mul_of_nonneg_right
          (intervalIntegral.integral_mono_interval le_rfl h0 h1
            (MeasureTheory.ae_of_all _ fun s => norm_nonneg (k s)) (mo466716_ii hk _ _).norm) hC0

-- The memory term is additive in φ.
theorem mo466716_g_sub {k φ₁ φ₂ : ℝ → ℂ}
    (hk : MeasureTheory.LocallyIntegrable k MeasureTheory.volume)
    (h1 : Continuous φ₁) (h2 : Continuous φ₂) (τ : ℝ) :
    mo466716_g k φ₁ τ - mo466716_g k φ₂ τ = mo466716_g k (fun x => φ₁ x - φ₂ x) τ := by
  unfold mo466716_g
  rw [← intervalIntegral.integral_sub (mo466716_g_ii hk h1 τ 0 τ) (mo466716_g_ii hk h2 τ 0 τ)]
  simp only [mul_sub]

-- The integrated memory term with the time clamped to [0, T].
noncomputable def mo466716_L (k φ : ℝ → ℂ) (T t : ℝ) : ℂ :=
  ∫ τ in (0 : ℝ)..(max 0 (min t T)), mo466716_g k φ τ

theorem mo466716_L_cont {k φ : ℝ → ℂ}
    (hk : MeasureTheory.LocallyIntegrable k MeasureTheory.volume) (hφ : Continuous φ)
    {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) (T : ℝ) : Continuous (mo466716_L k φ T) := by
  have hg := mo466716_g_cont hk hφ hC
  have hp : Continuous (fun u : ℝ => ∫ τ in (0 : ℝ)..u, mo466716_g k φ τ) :=
    intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable a b) 0
  exact hp.comp (continuous_const.max (continuous_id.min continuous_const))

theorem mo466716_L_bound {k φ : ℝ → ℂ}
    (hk : MeasureTheory.LocallyIntegrable k MeasureTheory.volume)
    {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (t : ℝ) :
    ‖mo466716_L k φ T t‖ ≤ (∫ s in (0 : ℝ)..1, ‖k s‖) * C * T := by
  unfold mo466716_L
  have hc0 : 0 ≤ max 0 (min t T) := le_max_left _ _
  have hcT : max 0 (min t T) ≤ T := max_le hT0 (min_le_right _ _)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := max 0 (min t T))
    (f := mo466716_g k φ) (C := (∫ s in (0 : ℝ)..1, ‖k s‖) * C) (fun τ hτ => by
      rw [Set.uIoc_of_le hc0] at hτ
      exact mo466716_g_bound hk hC hτ.1.le (hτ.2.trans (hcT.trans hT1)))
  rw [sub_zero, abs_of_nonneg hc0] at h
  refine h.trans (mul_le_mul_of_nonneg_left hcT ?_)
  exact mul_nonneg (intervalIntegral.integral_nonneg zero_le_one fun s _ => norm_nonneg _)
    ((norm_nonneg _).trans (hC 0))

-- The fixed-point operator Φ(φ)(t) = z - i ∫₀^{c(t)} g_φ on bounded continuous functions.
noncomputable def mo466716_Phi (k : ℝ → ℂ)
    (hk : MeasureTheory.LocallyIntegrable k MeasureTheory.volume) (z : ℂ) (T : ℝ)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (φ : BoundedContinuousFunction ℝ ℂ) :
    BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => z - Complex.I * mo466716_L k φ T t)
    (continuous_const.sub (continuous_const.mul
      (mo466716_L_cont hk φ.continuous (fun x => φ.norm_coe_le_norm x) T)))
    (‖z‖ + (∫ s in (0 : ℝ)..1, ‖k s‖) * ‖φ‖ * T)
    (fun t => by
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, Complex.norm_I, one_mul]
      exact mo466716_L_bound hk (fun x => φ.norm_coe_le_norm x) hT0 hT1 t)

theorem mo466716_Phi_apply (k : ℝ → ℂ)
    (hk : MeasureTheory.LocallyIntegrable k MeasureTheory.volume) (z : ℂ) (T : ℝ)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (φ : BoundedContinuousFunction ℝ ℂ) (t : ℝ) :
    mo466716_Phi k hk z T hT0 hT1 φ t = z - Complex.I * mo466716_L k φ T t := rfl

-- Φ is Lipschitz with constant M * T, M = ∫₀¹ ‖k‖.
theorem mo466716_Phi_dist (k : ℝ → ℂ)
    (hk : MeasureTheory.LocallyIntegrable k MeasureTheory.volume) (z : ℂ) (T : ℝ)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (φ₁ φ₂ : BoundedContinuousFunction ℝ ℂ) :
    dist (mo466716_Phi k hk z T hT0 hT1 φ₁) (mo466716_Phi k hk z T hT0 hT1 φ₂)
      ≤ ((∫ s in (0 : ℝ)..1, ‖k s‖) * T) * dist φ₁ φ₂ := by
  have hM : 0 ≤ ∫ s in (0 : ℝ)..1, ‖k s‖ :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ => norm_nonneg _
  rw [BoundedContinuousFunction.dist_le (mul_nonneg (mul_nonneg hM hT0) dist_nonneg)]
  intro t
  rw [dist_eq_norm, mo466716_Phi_apply, mo466716_Phi_apply]
  have hd : ∀ x, ‖(fun x => φ₁ x - φ₂ x) x‖ ≤ dist φ₁ φ₂ := fun x => by
    rw [← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist x
  have hL : mo466716_L k φ₁ T t - mo466716_L k φ₂ T t
      = mo466716_L k (fun x => φ₁ x - φ₂ x) T t := by
    unfold mo466716_L
    rw [← intervalIntegral.integral_sub
      ((mo466716_g_cont hk φ₁.continuous (fun x => φ₁.norm_coe_le_norm x)).intervalIntegrable _ _)
      ((mo466716_g_cont hk φ₂.continuous (fun x => φ₂.norm_coe_le_norm x)).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun τ _ =>
      mo466716_g_sub hk φ₁.continuous φ₂.continuous τ
  have he : z - Complex.I * mo466716_L k φ₁ T t - (z - Complex.I * mo466716_L k φ₂ T t)
      = -(Complex.I * mo466716_L k (fun x => φ₁ x - φ₂ x) T t) := by
    rw [← hL]
    ring
  rw [he, norm_neg, norm_mul, Complex.norm_I, one_mul]
  have hb := mo466716_L_bound hk hd hT0 hT1 t
  calc ‖mo466716_L k (fun x => φ₁ x - φ₂ x) T t‖
      ≤ (∫ s in (0 : ℝ)..1, ‖k s‖) * dist φ₁ φ₂ * T := hb
    _ = (∫ s in (0 : ℝ)..1, ‖k s‖) * T * dist φ₁ φ₂ := by ring

-- Local existence: the fixed point of Φ solves the memory equation on (0, T).
theorem mo466716_exists (k : ℝ → ℂ) (z : ℂ)
    (hk : MeasureTheory.LocallyIntegrable k MeasureTheory.volume) :
    ∃ (T : ℝ) (ψ : ℝ → ℂ), 0 < T ∧ ψ 0 = z ∧ Continuous ψ ∧
      ∀ t ∈ Set.Ioo 0 T,
        IntervalIntegrable (fun s => k s * ψ (t - s)) MeasureTheory.volume 0 t ∧
        HasDerivAt ψ (-(Complex.I * mo466716_g k ψ t)) t := by
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ∫ s in (0 : ℝ)..1, ‖k s‖ := ⟨_, rfl⟩
  have hM : 0 ≤ M := by
    rw [hMdef]
    exact intervalIntegral.integral_nonneg zero_le_one fun s _ => norm_nonneg _
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 1 / (2 * (M + 1)) := ⟨_, rfl⟩
  have hpos : (0 : ℝ) < 2 * (M + 1) := by linarith
  have hT0 : 0 < T := by
    rw [hTdef]
    exact one_div_pos.mpr hpos
  have hT1 : T ≤ 1 := by
    rw [hTdef, div_le_one hpos]
    linarith
  have hMT : M * T ≤ 1 / 2 := by
    rw [hTdef, mul_one_div, div_le_iff₀ hpos]
    linarith
  have hcontr : ContractingWith (1 / 2 : NNReal) (mo466716_Phi k hk z T hT0.le hT1) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun φ₁ φ₂ => ?_⟩
    refine (mo466716_Phi_dist k hk z T hT0.le hT1 φ₁ φ₂).trans ?_
    have h2 : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    rw [h2, ← hMdef]
    exact mul_le_mul_of_nonneg_right hMT dist_nonneg
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : BoundedContinuousFunction ℝ ℂ,
      ψ = ContractingWith.fixedPoint (mo466716_Phi k hk z T hT0.le hT1) hcontr := ⟨_, rfl⟩
  have hfix : mo466716_Phi k hk z T hT0.le hT1 ψ = ψ := by
    rw [hψdef]
    exact hcontr.fixedPoint_isFixedPt
  have hψ : ∀ t, ψ t = z - Complex.I * mo466716_L k ψ T t := fun t => by
    rw [← mo466716_Phi_apply k hk z T hT0.le hT1 ψ t, hfix]
  have hgc : Continuous (mo466716_g k ψ) :=
    mo466716_g_cont hk ψ.continuous (fun x => ψ.norm_coe_le_norm x)
  refine ⟨T, ψ, hT0, ?_, ψ.continuous, ?_⟩
  · rw [hψ 0]
    unfold mo466716_L
    rw [min_eq_left hT0.le, max_self, intervalIntegral.integral_same, mul_zero, sub_zero]
  · intro t ht
    refine ⟨mo466716_g_ii hk ψ.continuous t 0 t, ?_⟩
    have hd : HasDerivAt (fun u => z - Complex.I * ∫ τ in (0 : ℝ)..u, mo466716_g k ψ τ)
        (-(Complex.I * mo466716_g k ψ t)) t :=
      HasDerivAt.const_sub z
        (HasDerivAt.const_mul Complex.I (hgc.integral_hasStrictDerivAt 0 t).hasDerivAt)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    rw [hψ u]
    unfold mo466716_L
    rw [min_eq_left hu.2.le, max_eq_right hu.1.le]

end Mo466716Corrected

open OMA.S_mo_466716 Mo466716Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_466716.main := by
  intro k z hk
  obtain ⟨T, ψ, hT, h0, hc, h⟩ := mo466716_exists k z hk
  refine ⟨T, ψ, hT, h0, hc.continuousOn, fun t ht => ⟨(h t ht).1, _, (h t ht).2, ?_⟩⟩
  have hI : Complex.I * -(Complex.I * mo466716_g k ψ t)
      = -(Complex.I * Complex.I) * mo466716_g k ψ t := by ring
  rw [hI, Complex.I_mul_I, neg_neg, one_mul]
  rfl
