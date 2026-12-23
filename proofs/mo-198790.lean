import OMAStatements.S_mo_198790

import Mathlib

/-!
# MathOverflow 198790 with the uniform law on the interval

First part: the image f(K) is compact and carries all the mass of the pushforward; if the pushforward were standard
Gaussian, the open complement of f(K) would be Lebesgue-null, hence empty, and the real line would be compact. Second part,
one block: the uniform law has mean 0 and second moment 1, the characteristic function of one normalised sum is the n-th
power of that of the uniform law at t/√n and converges to exp(−t²/2); Lévy's theorem gives weak convergence. For d blocks,
currying the coordinates shows that the law of the block-sum vector is the d-fold product of the law of one normalised sum,
and finite products of probability measures are weakly continuous.
-/

namespace Mo198790Corrected
open OMA.S_mo_198790 MeasureTheory ProbabilityTheory Set Filter

open MeasureTheory ProbabilityTheory Set Filter

lemma mo198790_volume_Icc :
    volume (Icc (-Real.sqrt 3) (Real.sqrt 3)) = ENNReal.ofReal (2 * Real.sqrt 3) := by
  rw [Real.volume_Icc]
  congr 1
  ring

lemma mo198790_sqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

instance mo198790_isProb : IsProbabilityMeasure uniformCoordinate := by
  refine ⟨?_⟩
  have h := mo198790_sqrt_pos
  unfold uniformCoordinate
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, mo198790_volume_Icc]
  refine ENNReal.inv_mul_cancel ?_ ENNReal.ofReal_ne_top
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  positivity

lemma mo198790_integral (g : ℝ → ℝ) :
    ∫ x, g x ∂uniformCoordinate =
      (2 * Real.sqrt 3)⁻¹ * ∫ x in (-Real.sqrt 3)..(Real.sqrt 3), g x := by
  have h := mo198790_sqrt_pos
  unfold uniformCoordinate
  rw [integral_smul_measure, mo198790_volume_Icc, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

lemma mo198790_mean : ∫ x, (id : ℝ → ℝ) x ∂uniformCoordinate = 0 := by
  rw [mo198790_integral]
  simp only [id_eq, integral_id]
  ring

lemma mo198790_second : ∫ x, ((id : ℝ → ℝ) ^ 2) x ∂uniformCoordinate = 1 := by
  have h := mo198790_sqrt_pos
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [mo198790_integral]
  simp only [Pi.pow_apply, id_eq, integral_pow]
  rw [inv_mul_eq_iff_eq_mul₀ (by positivity)]
  push_cast
  linear_combination (2 / 3 * Real.sqrt 3) * h3

noncomputable def mo198790_one (n : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin n => uniformCoordinate)).map
    (fun x => (∑ j : Fin n, x j) / Real.sqrt (n : ℝ))

lemma mo198790_meas (n : ℕ) :
    Measurable (fun x : Fin n → ℝ => (∑ j : Fin n, x j) / Real.sqrt (n : ℝ)) := by
  fun_prop

instance mo198790_one_isProb (n : ℕ) : IsProbabilityMeasure (mo198790_one n) :=
  Measure.isProbabilityMeasure_map (mo198790_meas n).aemeasurable

lemma mo198790_charFun (n : ℕ) (t : ℝ) :
    charFun (mo198790_one n) t =
      (charFun (uniformCoordinate.map id) ((Real.sqrt (n : ℝ))⁻¹ * t)) ^ n := by
  have e : (fun x : Fin n → ℝ => (∑ j : Fin n, x j) / Real.sqrt (n : ℝ)) =
      fun x => (Real.sqrt (n : ℝ))⁻¹ * ∑ j : Fin n, x j := by
    funext x
    rw [div_eq_inv_mul]
  unfold mo198790_one
  rw [e, charFun_map_mul_comp (by fun_prop),
    charFun_map_sum_pi_eq_prod (fun _ : Fin n => uniformCoordinate), Measure.map_id,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Pi.pow_apply]

noncomputable def mo198790_onePM (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨mo198790_one n, mo198790_one_isProb n⟩

noncomputable def mo198790_gaussPM : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 1, instIsProbabilityMeasureGaussianReal 0 1⟩

lemma mo198790_clt : Tendsto mo198790_onePM atTop (nhds mo198790_gaussPM) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  have h := tendsto_charFun_inv_sqrt_mul_pow (P := uniformCoordinate) (X := id)
    aemeasurable_id mo198790_mean mo198790_second t
  have e : charFun (gaussianReal 0 1) t = Complex.exp (- (t : ℂ) ^ 2 / 2) := by
    rw [charFun_gaussianReal]
    congr 1
    push_cast
    ring
  change Tendsto (fun n => charFun (mo198790_one n) t) atTop (nhds (charFun (gaussianReal 0 1) t))
  rw [e]
  exact h.congr fun n => (mo198790_charFun n t).symm

lemma mo198790_curry (d n : ℕ) :
    (cubeLaw d n).map (MeasurableEquiv.curry (Fin d) (Fin n) ℝ) =
      Measure.pi (fun _ : Fin d => Measure.pi (fun _ : Fin n => uniformCoordinate)) := by
  have h := Measure.infinitePi_map_curry
    (fun (_ : Fin d) (_ : Fin n) => uniformCoordinate)
  simp only [Measure.infinitePi_eq_pi] at h
  exact h

lemma mo198790_blocks (d n : ℕ) :
    (cubeLaw d n).map (blockSums d n) = Measure.pi (fun _ : Fin d => mo198790_one n) := by
  have hc : blockSums d n =
      (fun (y : Fin d → Fin n → ℝ) (i : Fin d) => (∑ j : Fin n, y i j) / Real.sqrt (n : ℝ)) ∘
        (MeasurableEquiv.curry (Fin d) (Fin n) ℝ) := rfl
  rw [hc, ← Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _), mo198790_curry]
  have : ∀ _ : Fin d, SigmaFinite ((Measure.pi (fun _ : Fin n => uniformCoordinate)).map
      (fun x => (∑ j : Fin n, x j) / Real.sqrt (n : ℝ))) := fun _ =>
    have := mo198790_one_isProb n
    inferInstanceAs (SigmaFinite (mo198790_one n))
  exact Measure.pi_map_pi
    (μ := fun _ : Fin d => Measure.pi (fun _ : Fin n => uniformCoordinate))
    (f := fun _ x => (∑ j : Fin n, x j) / Real.sqrt (n : ℝ))
    (fun _ => (mo198790_meas n).aemeasurable)

lemma mo198790_first (m : ℕ) (K : Set (Fin m → ℝ)) (μ : Measure (Fin m → ℝ))
    (f : (Fin m → ℝ) → ℝ) (hK : IsCompact K) (hμ : μ Kᶜ = 0) (hf : Continuous f) :
    Measure.map f μ ≠ gaussianReal 0 1 := by
  intro h
  have hc : IsCompact (f '' K) := hK.image hf
  have h0 : gaussianReal 0 1 (f '' K)ᶜ = 0 := by
    rw [← h, Measure.map_apply hf.measurable hc.measurableSet.compl]
    exact measure_mono_null (fun x hx hxK => hx (mem_image_of_mem f hxK)) hμ
  have hv : volume (f '' K)ᶜ = 0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
  have he : (f '' K)ᶜ = ∅ := (hc.isClosed.isOpen_compl.measure_eq_zero_iff volume).mp hv
  rw [compl_empty_iff] at he
  exact noncompact_univ ℝ (he ▸ hc)

lemma mo198790_second_part (d : ℕ) (f : BoundedContinuousFunction (Fin d → ℝ) ℝ) :
    Tendsto (fun n : ℕ => ∫ x, f (blockSums d n x) ∂cubeLaw d n)
      atTop (nhds (∫ x, f x ∂gaussianVector d)) := by
  have h1 := (ProbabilityMeasure.continuous_pi (ι := Fin d) (α := fun _ => ℝ)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun _ : Fin d => mo198790_clt)
  have h2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h1) f
  refine Tendsto.congr (fun n => ?_) h2
  have hb : Measurable (blockSums d n) := by
    unfold blockSums
    fun_prop
  change ∫ x, f x ∂(Measure.pi (fun _ : Fin d => mo198790_one n)) = _
  rw [← mo198790_blocks, integral_map hb.aemeasurable f.continuous.aestronglyMeasurable]

end Mo198790Corrected

open OMA.S_mo_198790 Mo198790Corrected MeasureTheory ProbabilityTheory Set Filter in
theorem OMA.solution : type_of% @OMA.S_mo_198790.main := by
  exact ⟨mo198790_first, mo198790_second_part⟩
