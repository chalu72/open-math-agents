import OMAStatements.S_mo_221404

import Mathlib

/-!
# MathOverflow 221404 with smooth test functions

For 1 < p < 2 the conjugate exponent is q > 2. Morrey's inequality |φ(x) − φ(y)| ≤ C_q |x − y|^(1 − 2/q) for ‖∇φ‖_q ≤ 1 is
proved directly: with r = |x − y|, average |φ(x + rw) − φ(x)| and |φ(x + rw) − φ(y)| over w in the unit disc, use the
fundamental theorem of calculus along the segments, Tonelli, Hölder and scaling; the factor (tr)^(−2/q) is integrable on
(0,1) because q > 2. Test functions vanish outside the bounded set U, so they are uniformly bounded and equicontinuous and
`TestClosure U q` is compact (Arzelà–Ascoli). The pairings ψ ↦ ∫ f ψ over closure U are bounded and uniformly Lipschitz for
f in B, so a second Arzelà–Ascoli for each U and Tychonoff over all U give the compact closure.
-/

namespace Mo221404Corrected
open OMA.S_mo_221404 MeasureTheory Set BoundedContinuousFunction
open scoped ENNReal

/-- Hoelder and scaling on the unit ball. -/
lemma p157_scale {E : Type*} [NormedAddCommGroup E] (q : ℝ) (hq : 2 < q)
    (g : Plane → E) (hg : Continuous g) (a : Plane) (s : ℝ) (hs : 0 < s)
    (h1 : eLpNorm g (ENNReal.ofReal q) volume ≤ 1) :
    ∫⁻ w in Metric.ball (0 : Plane) 1, ‖g (a + s • w)‖ₑ ≤
      ENNReal.ofReal (s ^ (-(2 / q))) *
        (volume (Metric.ball (0 : Plane) 1)) ^ (1 - 1 / q) := by
  have hq0 : 0 < q := by linarith
  have hcont : Continuous (fun w : Plane => g (a + s • w)) := by fun_prop
  have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have H := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1)
    (μ := volume.restrict (Metric.ball (0 : Plane) 1)) hle hcont.aestronglyMeasurable
  rw [MeasureTheory.eLpNorm_one_eq_lintegral_enorm, MeasureTheory.Measure.restrict_apply_univ,
    ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_one, div_one] at H
  refine H.trans ?_
  gcongr
  refine (MeasureTheory.eLpNorm_mono_measure _ MeasureTheory.Measure.restrict_le_self).trans ?_
  have hcont2 : Continuous (fun u : Plane => g (a + u)) := by fun_prop
  have e1 : eLpNorm (fun w : Plane => g (a + s • w)) (ENNReal.ofReal q) volume =
      eLpNorm (fun u : Plane => g (a + u)) (ENNReal.ofReal q)
        (Measure.map (s • ·) (volume : Measure Plane)) :=
    (MeasureTheory.eLpNorm_map_measure (g := fun u : Plane => g (a + u)) (f := (s • ·))
      hcont2.aestronglyMeasurable (by fun_prop)).symm
  have e2 : eLpNorm (fun u : Plane => g (a + u)) (ENNReal.ofReal q) volume =
      eLpNorm g (ENNReal.ofReal q) volume :=
    MeasureTheory.eLpNorm_comp_measurePreserving hg.aestronglyMeasurable
      (MeasureTheory.measurePreserving_add_left volume a)
  rw [e1, MeasureTheory.Measure.map_addHaar_smul _ hs.ne', finrank_euclideanSpace_fin,
    MeasureTheory.eLpNorm_smul_measure_of_ne_top ENNReal.ofReal_ne_top, e2, smul_eq_mul]
  have e3 : ENNReal.ofReal |(s ^ 2)⁻¹| ^ (1 / ENNReal.ofReal q).toReal =
      ENNReal.ofReal (s ^ (-(2 / q))) := by
    rw [abs_of_pos (by positivity), one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq0.le,
      ENNReal.ofReal_rpow_of_pos (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_neg hs.le, ← Real.rpow_mul hs.le]
    congr 1
    push_cast
    ring
  rw [e3]
  calc _ ≤ ENNReal.ofReal (s ^ (-(2 / q))) * 1 := by gcongr
    _ = _ := mul_one _

lemma p157_J (q : ℝ) (hq : 2 < q) :
    ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(2 / q))) < ⊤ := by
  have h : -1 < -(2 / q) := by
    have : 2 / q < 1 := by rw [div_lt_one (by linarith)]; exact hq
    linarith
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) h)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at hi
  refine lt_of_le_of_lt (MeasureTheory.lintegral_mono fun t => ?_) hi.2
  exact Real.ofReal_le_enorm _

/-- Averages over the disc `z + r w`, seen from a point `x` at distance at most `r` of `z`. -/
lemma p157_avg (q : ℝ) (hq : 2 < q) (φ : Plane → ℝ) (hφ : ContDiff ℝ 1 φ)
    (h1 : eLpNorm (fderiv ℝ φ) (ENNReal.ofReal q) volume ≤ 1)
    (x z : Plane) (r : ℝ) (hr : 0 < r) (hz : ‖z - x‖ ≤ r) :
    ∫⁻ w in Metric.ball (0 : Plane) 1, ‖φ (z + r • w) - φ x‖ₑ ≤
      ENNReal.ofReal (2 * r) * (ENNReal.ofReal (r ^ (-(2 / q))) *
        ((volume (Metric.ball (0 : Plane) 1)) ^ (1 - 1 / q) *
        ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(2 / q))))) := by
  have hD : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have step1 : ∀ w ∈ Metric.ball (0 : Plane) 1, ‖φ (z + r • w) - φ x‖ₑ ≤
      ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (2 * r) *
        ‖fderiv ℝ φ ((x + t • (z - x)) + (t * r) • w)‖ₑ := by
    intro w hw
    have hγ : ContDiff ℝ 1 (fun t : ℝ => φ (x + t • (z - x + r • w))) := by fun_prop
    have H := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc
      (f := fun t : ℝ => φ (x + t • (z - x + r • w))) (a := 0) (b := 1)
      hγ.contDiffOn zero_le_one
    have e0 : x + (1 : ℝ) • (z - x + r • w) = z + r • w := by rw [one_smul]; abel
    have e1 : x + (0 : ℝ) • (z - x + r • w) = x := by rw [zero_smul, add_zero]
    simp only [e0, e1] at H
    refine H.trans (MeasureTheory.lintegral_mono fun t => ?_)
    have hd : HasDerivAt (fun t : ℝ => x + t • (z - x + r • w)) (z - x + r • w) t := by
      simpa using ((hasDerivAt_id t).smul_const (z - x + r • w)).const_add x
    have hd2 := ((hφ.differentiable one_ne_zero
      (x + t • (z - x + r • w))).hasFDerivAt).comp_hasDerivAt t hd
    have e2 : (x + t • (z - x)) + (t * r) • w = x + t • (z - x + r • w) := by
      rw [smul_add, smul_smul]; abel
    have hd3 : deriv (fun t : ℝ => φ (x + t • (z - x + r • w))) t =
      fderiv ℝ φ (x + t • (z - x + r • w)) (z - x + r • w) := hd2.deriv
    simp only []
    rw [hd3, e2, mul_comm]
    refine (ContinuousLinearMap.le_opENorm _ _).trans ?_
    gcongr
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have hw' : ‖w‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 hw).le
    calc ‖z - x + r • w‖ ≤ ‖z - x‖ + ‖r • w‖ := norm_add_le _ _
      _ = ‖z - x‖ + r * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
      _ ≤ r + r * 1 := by gcongr
      _ = 2 * r := by ring
  refine (MeasureTheory.setLIntegral_mono' measurableSet_ball step1).trans ?_
  have hcont : Continuous (fun p : Plane × ℝ =>
      ENNReal.ofReal (2 * r) * ‖fderiv ℝ φ ((x + p.2 • (z - x)) + (p.2 * r) • p.1)‖ₑ) := by
    refine ENNReal.continuous_const_mul ENNReal.ofReal_ne_top |>.comp ?_
    exact (hD.comp (by fun_prop)).enorm
  rw [MeasureTheory.lintegral_lintegral_swap hcont.measurable.aemeasurable]
  rw [← MeasureTheory.restrict_Ioc_eq_restrict_Icc]
  have hmeas : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (-(2 / q)))) := by fun_prop
  rw [← MeasureTheory.lintegral_const_mul _ hmeas, ← MeasureTheory.lintegral_const_mul _ (by fun_prop),
    ← MeasureTheory.lintegral_const_mul _ (by fun_prop)]
  refine MeasureTheory.setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
  rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  refine (p157_scale q hq _ hD (x + t • (z - x)) (t * r) (mul_pos ht.1 hr) h1).trans ?_
  rw [Real.mul_rpow ht.1.le hr.le, ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
  apply le_of_eq
  ring

lemma p157_morrey (q : ℝ) (hq : 2 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ →
      eLpNorm (fderiv ℝ φ) (ENNReal.ofReal q) volume ≤ 1 →
      ∀ x y : Plane, |φ x - φ y| ≤ C * dist x y ^ (1 - 2 / q) := by
  have hq0 : 0 < q := by linarith
  have hexp : 0 < 1 - 2 / q := by
    have : 2 / q < 1 := by rw [div_lt_one (by linarith)]; exact hq
    linarith
  have hc0 : volume (Metric.ball (0 : Plane) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume _ one_pos).ne'
  have hct : volume (Metric.ball (0 : Plane) 1) ≠ ⊤ := MeasureTheory.measure_ball_lt_top.ne
  set c := volume (Metric.ball (0 : Plane) 1) with hc
  set J := ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(2 / q))) with hJ
  have hJt : J ≠ ⊤ := (p157_J q hq).ne
  set A : ℝ≥0∞ := c ^ (1 - 1 / q) * J with hA
  have hAt : A ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ?_ hct) hJt
    have : 1 / q ≤ 1 := by rw [div_le_one hq0]; linarith
    linarith
  refine ⟨4 * A.toReal / c.toReal, by positivity, fun φ hφ h1 x y => ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · rw [sub_self, abs_zero, dist_self, Real.zero_rpow hexp.ne', mul_zero]
  have hr : 0 < dist x y := dist_pos.2 hxy
  set r := dist x y with hrdef
  have a1 := p157_avg q hq φ hφ h1 x x r hr (by rw [sub_self, norm_zero]; exact hr.le)
  have a2 := p157_avg q hq φ hφ h1 y x r hr (by rw [hrdef, dist_eq_norm])
  have key : c * ‖φ x - φ y‖ₑ ≤
      2 * (ENNReal.ofReal (2 * r) * (ENNReal.ofReal (r ^ (-(2 / q))) * A)) := by
    rw [two_mul]
    refine le_trans ?_ (add_le_add a1 a2)
    have hm : Measurable (fun w : Plane => ‖φ (x + r • w) - φ x‖ₑ) := by
      have : Continuous (fun w : Plane => φ (x + r • w) - φ x) := by
        have := hφ.continuous
        fun_prop
      exact this.enorm.measurable
    rw [← MeasureTheory.lintegral_add_left hm]
    calc c * ‖φ x - φ y‖ₑ = ∫⁻ _ in Metric.ball (0 : Plane) 1, ‖φ x - φ y‖ₑ := by
          rw [MeasureTheory.setLIntegral_const, mul_comm]
      _ ≤ _ := by
          refine MeasureTheory.lintegral_mono fun w => ?_
          have e : φ x - φ y = (φ (x + r • w) - φ y) - (φ (x + r • w) - φ x) := by ring
          rw [e]
          exact enorm_sub_le.trans (add_comm _ _).le
  have key2 := ENNReal.toReal_mono (by finiteness) key
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    toReal_enorm, Real.norm_eq_abs, ENNReal.toReal_ofNat] at key2
  have hcpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hct
  have hrr : r ^ (1 - 2 / q) = r * r ^ (-(2 / q)) := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]
  rw [hrr, div_mul_eq_mul_div, le_div_iff₀ hcpos]
  calc _ = c.toReal * |φ x - φ y| := mul_comm _ _
    _ ≤ _ := key2
    _ = _ := by ring

lemma p157_testClosure_compact {Ω : Set Plane} (U : Subdomain Ω) (q : ℝ) (hq : 2 < q) :
    IsCompact (TestClosure U q) := by
  obtain ⟨C, hC, hM⟩ := p157_morrey q hq
  have hexp : 0 < 1 - 2 / q := by
    have : 2 / q < 1 := by rw [div_lt_one (by linarith)]; exact hq
    linarith
  have hcomp : IsCompact (closure U.val) := U.property.2.1
  obtain ⟨R, hR⟩ := (hcomp.isBounded).subset_closedBall (0 : Plane)
  -- a point outside
  obtain ⟨y, hy⟩ : ∃ y : Plane, ‖y‖ = |R| + 1 := by
    exact _root_.exists_norm_eq Plane (by positivity)
  have hyU : y ∉ U.val := by
    intro h
    have := hR (subset_closure h)
    rw [mem_closedBall_zero_iff, hy] at this
    linarith [le_abs_self R]
  have hmod : ∀ (φ : Test U.val q) (a b : Plane),
      |φ.val a - φ.val b| ≤ C * dist a b ^ (1 - 2 / q) := fun φ a b =>
    hM φ.val (φ.property.1.of_le (by exact_mod_cast le_top)) φ.property.2.2.2.2 a b
  apply BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : ℝ) (C * (2 * |R| + 1) ^ (1 - 2 / q))) (isCompact_closedBall _ _)
  · rintro f x ⟨φ, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    have h0 : φ.val y = 0 := image_eq_zero_of_notMem_tsupport
      fun h => hyU (φ.property.2.2.1 h)
    have h := hmod φ x.val y
    rw [h0, sub_zero] at h
    refine h.trans ?_
    gcongr
    have hx := hR x.property
    rw [mem_closedBall_zero_iff] at hx
    calc dist x.val y ≤ ‖x.val‖ + ‖y‖ := dist_le_norm_add_norm _ _
      _ ≤ |R| + (|R| + 1) := by rw [hy]; linarith [le_abs_self R]
      _ = _ := by ring
  · refine Metric.equicontinuous_of_continuity_modulus
      (fun d => C * d ^ (1 - 2 / q)) ?_ _ ?_
    · have : ContinuousAt (fun d : ℝ => C * d ^ (1 - 2 / q)) 0 :=
        (Real.continuousAt_rpow_const 0 _ (Or.inr hexp.le)).const_mul C
      have h2 := this.tendsto
      simpa only [Real.zero_rpow hexp.ne', mul_zero] using h2
    · rintro a b ⟨f, φ, rfl⟩
      exact hmod φ a.val b.val

/-- The pairing with a bounded continuous function on the region. -/
noncomputable def p157_pair {Ω : Set Plane} (U : Subdomain Ω) (f : Plane → ℝ)
    (ψ : (Region U : Set Plane) →ᵇ ℝ) : ℝ :=
  ∫ x : (Region U : Set Plane), f x.val * ψ x ∂(Measure.comap Subtype.val volume)

lemma p157_pair_int {Ω : Set Plane} (U : Subdomain Ω) (f : Plane → ℝ)
    (hf : IntegrableOn f (Region U) volume) (ψ : (Region U : Set Plane) →ᵇ ℝ) :
    Integrable (fun x : (Region U : Set Plane) => f x.val * ψ x)
      (Measure.comap Subtype.val volume) := by
  have h1 := (MeasureTheory.integrableOn_iff_comap_subtypeVal
    (isClosed_closure (s := U.val)).measurableSet).1 hf
  exact h1.mul_bdd (c := ‖ψ‖) ψ.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ψ.norm_coe_le_norm x)

lemma p157_pair_dist {Ω : Set Plane} (U : Subdomain Ω) (f : Plane → ℝ)
    (hf : IntegrableOn f (Region U) volume) (M : ℝ) (hM : (∫ x in Region U, ‖f x‖) ≤ M)
    (ψ χ : (Region U : Set Plane) →ᵇ ℝ) :
    dist (p157_pair U f ψ) (p157_pair U f χ) ≤ |M| * dist ψ χ := by
  have hms : MeasurableSet (Region U : Set Plane) := isClosed_closure.measurableSet
  have h1 := (MeasureTheory.integrableOn_iff_comap_subtypeVal hms).1 hf
  rw [Real.dist_eq, p157_pair, p157_pair,
    ← MeasureTheory.integral_sub (p157_pair_int U f hf ψ) (p157_pair_int U f hf χ),
    ← Real.norm_eq_abs]
  calc _ ≤ ∫ x : (Region U : Set Plane), ‖f x.val‖ * dist ψ χ
          ∂(Measure.comap Subtype.val volume) := by
        refine MeasureTheory.norm_integral_le_of_norm_le (h1.norm.mul_const _)
          (Filter.Eventually.of_forall fun x => ?_)
        rw [← mul_sub, norm_mul]
        gcongr
        rw [← dist_eq_norm]
        exact BoundedContinuousFunction.dist_coe_le_dist x
    _ = (∫ x in Region U, ‖f x‖) * dist ψ χ := by
        rw [MeasureTheory.integral_mul_const,
          MeasureTheory.integral_subtype_comap hms (fun x => ‖f x‖)]
    _ ≤ |M| * dist ψ χ := by
        gcongr
        exact hM.trans (le_abs_self M)

end Mo221404Corrected

open scoped ENNReal in
open OMA.S_mo_221404 Mo221404Corrected MeasureTheory Set BoundedContinuousFunction in
theorem OMA.solution : type_of% @OMA.S_mo_221404.main := by
  intro Ω hΩ hbounded p q hp hp₂ hpq B hB hM
  have hq : 2 < q := by
    have h1 := hpq.inv_add_inv_eq_one
    have hp0 : 0 < p := by linarith
    have hq0 : 0 < q := hpq.symm.pos
    have h2 : (2 : ℝ)⁻¹ < p⁻¹ := inv_strictAnti₀ hp0 hp₂
    have h3 : q⁻¹ < (2 : ℝ)⁻¹ := by linarith
    exact (inv_lt_inv₀ hq0 two_pos).1 h3
  have hcs : ∀ U : Subdomain Ω, CompactSpace (TestClosure U q) := fun U =>
    isCompact_iff_compactSpace.mp (p157_testClosure_compact U q hq)
  choose M hMM using fun U : Subdomain Ω => hM (closure U.val) U.property.2.2 U.property.2.1
  have hint : ∀ (f : B) (U : Subdomain Ω), IntegrableOn f.val (Region U) volume :=
    fun f U => hB f.val f.property _ U.property.2.2 U.property.2.1
  have hdist : ∀ (f : B) (U : Subdomain Ω) (ψ χ : (Region U : Set Plane) →ᵇ ℝ),
      dist (p157_pair U f.val ψ) (p157_pair U f.val χ) ≤ |M U| * dist ψ χ :=
    fun f U => p157_pair_dist U f.val (hint f U) (M U) (hMM U f.val f.property)
  have hcont : ∀ (f : B) (U : Subdomain Ω),
      Continuous (fun ψ : TestClosure U q => p157_pair U f.val ψ.val) := fun f U =>
    (LipschitzWith.of_dist_le_mul (K := ⟨|M U|, abs_nonneg _⟩) (hdist f U)).continuous.comp
      continuous_subtype_val
  let F : B → (∀ U : Subdomain Ω, TestClosure U q →ᵇ ℝ) := fun f U =>
    BoundedContinuousFunction.mkOfCompact ⟨_, hcont f U⟩
  have hF : ∀ f U ψ, F f U ψ = p157_pair U f.val ψ.val := fun f U ψ => rfl
  refine ⟨F, ?_, ?_⟩
  · intro f U φ
    rw [hF]
    exact MeasureTheory.integral_subtype_comap (isClosed_closure (s := U.val)).measurableSet
      (fun x => f.val x * φ.val x)
  · have hU : ∀ U : Subdomain Ω, IsCompact (closure (range fun f : B => F f U)) := by
      intro U
      obtain ⟨S, hS⟩ := (p157_testClosure_compact U q hq).isBounded.exists_norm_le
      apply BoundedContinuousFunction.arzela_ascoli
        (Metric.closedBall (0 : ℝ) (|M U| * S)) (isCompact_closedBall _ _)
      · rintro _ ψ ⟨f, rfl⟩
        have h := hdist f U ψ.val 0
        have h0 : p157_pair U f.val 0 = 0 := by
          simp only [p157_pair, BoundedContinuousFunction.coe_zero, Pi.zero_apply, mul_zero,
            MeasureTheory.integral_zero]
        rw [h0, dist_zero_right] at h
        rw [mem_closedBall_zero_iff]
        change ‖p157_pair U f.val ψ.val‖ ≤ _
        refine h.trans ?_
        gcongr
        exact hS _ ψ.property
      · refine Metric.equicontinuous_of_continuity_modulus (fun d => |M U| * d) ?_ _ ?_
        · have : Continuous (fun d : ℝ => |M U| * d) := by fun_prop
          simpa only [mul_zero] using this.tendsto 0
        · rintro ψ χ ⟨_, f, rfl⟩
          exact hdist f U ψ.val χ.val
    refine (isCompact_univ_pi hU).of_isClosed_subset isClosed_closure ?_
    refine closure_minimal ?_ (isClosed_set_pi fun U _ => isClosed_closure)
    rintro _ ⟨f, rfl⟩ U -
    exact subset_closure ⟨f, rfl⟩
