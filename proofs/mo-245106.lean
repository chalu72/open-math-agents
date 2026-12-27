import OMAStatements.S_mo_245106

import Mathlib

/-!
# The expected radius grows sublinearly

r = radius, c the step bound (made nonnegative), C = 2 * max R 0 * c + c² for the R belonging to ε.

* |r y - r x| ≤ stepDist x y. From a point x with almost surely bounded step: ∫ r dK x ≤ r x + c and, for t > 0,
  ∫ r² dK x ≤ (1 + ε/t) r x² + ε t + C (from r y² ≤ r x² + 2 r x (r y - r x) + c², drift ≤ c everywhere,
  drift ≤ ε beyond R, and 2 ε r ≤ (ε/t) r² + ε t).
* `lawAt` is additive in the initial measure and keeps the total mass; split μ into the part with r < M and
  the part with M ≤ r.
* Bounded part: by induction ∫ r² d(lawAt n) ≤ (A + 2 ε n)² with A = M + C/(2ε), hence ∫ r ≤ A + 2 ε n.
* Tail part: ∫ r d(lawAt n) ≤ ∫ r dμ + n c μ{M ≤ r}, and c μ{M ≤ r} is small by Markov's inequality.
* Divide by n, let n → ∞, then ε → 0.
-/

namespace Mo245106Corrected
open OMA.S_mo_245106 Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

theorem p420_radius_nonneg {d : ℕ} (x : OMA.S_mo_245106.State d) : 0 ≤ OMA.S_mo_245106.radius x := Real.sqrt_nonneg _

theorem p420_radius_sub_le {d : ℕ} (x y : OMA.S_mo_245106.State d) : |OMA.S_mo_245106.radius y - OMA.S_mo_245106.radius x| ≤ OMA.S_mo_245106.stepDist x y := by
  have hx : OMA.S_mo_245106.radius x = ‖(WithLp.toLp 2 (fun i => (x i : ℝ)) : EuclideanSpace ℝ (Fin d))‖ := by
    rw [EuclideanSpace.norm_eq]
    unfold OMA.S_mo_245106.radius
    simp only [Real.norm_eq_abs, sq_abs]
  have hy : OMA.S_mo_245106.radius y = ‖(WithLp.toLp 2 (fun i => (y i : ℝ)) : EuclideanSpace ℝ (Fin d))‖ := by
    rw [EuclideanSpace.norm_eq]
    unfold OMA.S_mo_245106.radius
    simp only [Real.norm_eq_abs, sq_abs]
  have hxy : OMA.S_mo_245106.stepDist x y = ‖(WithLp.toLp 2 (fun i => (y i : ℝ)) : EuclideanSpace ℝ (Fin d)) -
      WithLp.toLp 2 (fun i => (x i : ℝ))‖ := by
    rw [EuclideanSpace.norm_eq]
    unfold OMA.S_mo_245106.stepDist
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [hx, hy, hxy]
  exact abs_norm_sub_norm_le _ _

theorem p420_meas_radius {d : ℕ} : Measurable (fun x : OMA.S_mo_245106.State d => OMA.S_mo_245106.radius x) := by
  show Measurable (fun x : OMA.S_mo_245106.State d => Real.sqrt (∑ i, (x i : ℝ) ^ 2))
  exact (Finset.measurable_sum _
    (fun i _ => ((measurable_pi_apply i).coe_nnreal_real).pow_const 2)).sqrt

theorem p420_meas_or {d : ℕ} : Measurable (fun x : OMA.S_mo_245106.State d => ENNReal.ofReal (OMA.S_mo_245106.radius x)) :=
  p420_meas_radius.ennreal_ofReal

theorem p420_meas_or2 {d : ℕ} : Measurable (fun x : OMA.S_mo_245106.State d => ENNReal.ofReal (OMA.S_mo_245106.radius x ^ 2)) :=
  (p420_meas_radius.pow_const 2).ennreal_ofReal

theorem p420_step_lin {d : ℕ} (ρ : MeasureTheory.Measure (OMA.S_mo_245106.State d))
    [MeasureTheory.IsProbabilityMeasure ρ] (x : OMA.S_mo_245106.State d) (c : ℝ) (hc : 0 ≤ c)
    (hstep : ∀ᵐ y ∂ρ, OMA.S_mo_245106.stepDist x y ≤ c) :
    ∫⁻ y, ENNReal.ofReal (OMA.S_mo_245106.radius y) ∂ρ ≤ ENNReal.ofReal (OMA.S_mo_245106.radius x) + ENNReal.ofReal c := by
  calc ∫⁻ y, ENNReal.ofReal (OMA.S_mo_245106.radius y) ∂ρ
      ≤ ∫⁻ _y, ENNReal.ofReal (OMA.S_mo_245106.radius x + c) ∂ρ :=
        MeasureTheory.lintegral_mono_ae (Filter.Eventually.mono hstep (fun y hy =>
          ENNReal.ofReal_le_ofReal (by
            have h := abs_le.1 ((p420_radius_sub_le x y).trans hy)
            linarith [h.2])))
    _ = ENNReal.ofReal (OMA.S_mo_245106.radius x + c) := by
        rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
    _ = ENNReal.ofReal (OMA.S_mo_245106.radius x) + ENNReal.ofReal c :=
        ENNReal.ofReal_add (p420_radius_nonneg x) hc

theorem p420_step_sq {d : ℕ} (ρ : MeasureTheory.Measure (OMA.S_mo_245106.State d))
    [MeasureTheory.IsProbabilityMeasure ρ] (x : OMA.S_mo_245106.State d) (c ε R t D : ℝ)
    (hc : 0 ≤ c) (hε : 0 ≤ ε) (ht : 0 < t)
    (hstep : ∀ᵐ y ∂ρ, OMA.S_mo_245106.stepDist x y ≤ c)
    (hD : ∫ y, OMA.S_mo_245106.radius y - OMA.S_mo_245106.radius x ∂ρ = D)
    (hDε : R ≤ OMA.S_mo_245106.radius x → D ≤ ε) :
    ∫⁻ y, ENNReal.ofReal (OMA.S_mo_245106.radius y ^ 2) ∂ρ ≤
      ENNReal.ofReal ((1 + ε / t) * OMA.S_mo_245106.radius x ^ 2 + (ε * t + (2 * max R 0 * c + c ^ 2))) := by
  have hx0 := p420_radius_nonneg x
  have hΔ : ∀ᵐ y ∂ρ, |OMA.S_mo_245106.radius y - OMA.S_mo_245106.radius x| ≤ c :=
    Filter.Eventually.mono hstep (fun y hy => (p420_radius_sub_le x y).trans hy)
  have hint : MeasureTheory.Integrable (fun y => OMA.S_mo_245106.radius y - OMA.S_mo_245106.radius x) ρ :=
    MeasureTheory.Integrable.of_bound
      (p420_meas_radius.sub measurable_const).aestronglyMeasurable c
      (Filter.Eventually.mono hΔ (fun y hy => by rw [Real.norm_eq_abs]; exact hy))
  have hsq : MeasureTheory.Integrable (fun y => OMA.S_mo_245106.radius y ^ 2) ρ :=
    MeasureTheory.Integrable.of_bound
      (p420_meas_radius.pow_const 2).aestronglyMeasurable ((OMA.S_mo_245106.radius x + c) ^ 2)
      (Filter.Eventually.mono hΔ (fun y hy => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h := abs_le.1 hy
        exact pow_le_pow_left₀ (p420_radius_nonneg y) (by linarith [h.2]) 2))
  have hDc : D ≤ c := by
    rw [← hD]
    calc ∫ y, OMA.S_mo_245106.radius y - OMA.S_mo_245106.radius x ∂ρ ≤ ∫ _y, c ∂ρ :=
          MeasureTheory.integral_mono_ae hint (MeasureTheory.integrable_const c)
            (Filter.Eventually.mono hΔ (fun y hy => (le_abs_self _).trans hy))
      _ = c := by rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  have hg : ∫ y, (2 * OMA.S_mo_245106.radius x * (OMA.S_mo_245106.radius y - OMA.S_mo_245106.radius x) + (OMA.S_mo_245106.radius x ^ 2 + c ^ 2)) ∂ρ =
      2 * OMA.S_mo_245106.radius x * D + (OMA.S_mo_245106.radius x ^ 2 + c ^ 2) := by
    rw [MeasureTheory.integral_add (hint.const_mul (2 * OMA.S_mo_245106.radius x))
        (MeasureTheory.integrable_const (OMA.S_mo_245106.radius x ^ 2 + c ^ 2)),
      MeasureTheory.integral_const_mul, hD, MeasureTheory.integral_const,
      MeasureTheory.probReal_univ, one_smul]
  have key : ∫ y, OMA.S_mo_245106.radius y ^ 2 ∂ρ ≤ 2 * OMA.S_mo_245106.radius x * D + (OMA.S_mo_245106.radius x ^ 2 + c ^ 2) := by
    rw [← hg]
    exact MeasureTheory.integral_mono_ae hsq
      ((hint.const_mul (2 * OMA.S_mo_245106.radius x)).add (MeasureTheory.integrable_const (OMA.S_mo_245106.radius x ^ 2 + c ^ 2)))
      (Filter.Eventually.mono hΔ (fun y hy => by
        have h := abs_le.1 hy
        show OMA.S_mo_245106.radius y ^ 2 ≤ 2 * OMA.S_mo_245106.radius x * (OMA.S_mo_245106.radius y - OMA.S_mo_245106.radius x) + (OMA.S_mo_245106.radius x ^ 2 + c ^ 2)
        nlinarith [mul_nonneg (sub_nonneg.2 h.2)
          (show 0 ≤ c + (OMA.S_mo_245106.radius y - OMA.S_mo_245106.radius x) by linarith [h.1])]))
  have h1 : OMA.S_mo_245106.radius x * D ≤ ε * OMA.S_mo_245106.radius x + max R 0 * c := by
    have hm : 0 ≤ max R 0 * c := mul_nonneg (le_max_right R 0) hc
    rcases le_or_gt R (OMA.S_mo_245106.radius x) with h | h
    · have h2 := mul_le_mul_of_nonneg_left (hDε h) hx0
      linarith
    · have h2 := mul_le_mul_of_nonneg_left hDc hx0
      have h3 := mul_le_mul_of_nonneg_right (h.le.trans (le_max_left R 0)) hc
      have h4 := mul_nonneg hε hx0
      linarith
  have h2 : 2 * ε * OMA.S_mo_245106.radius x ≤ ε / t * OMA.S_mo_245106.radius x ^ 2 + ε * t := by
    have hw : ε / t * t = ε := div_mul_cancel₀ ε ht.ne'
    have key2 : 0 ≤ ε / t * (OMA.S_mo_245106.radius x - t) ^ 2 :=
      mul_nonneg (div_nonneg hε ht.le) (sq_nonneg _)
    linear_combination key2 - (2 * OMA.S_mo_245106.radius x - t) * hw
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hsq
    (MeasureTheory.ae_of_all _ (fun y => sq_nonneg (OMA.S_mo_245106.radius y)))]
  apply ENNReal.ofReal_le_ofReal
  have e2 : (1 + ε / t) * OMA.S_mo_245106.radius x ^ 2 = OMA.S_mo_245106.radius x ^ 2 + ε / t * OMA.S_mo_245106.radius x ^ 2 := by ring
  linarith

theorem p420_lint_bind {d : ℕ} (K : ProbabilityTheory.Kernel (OMA.S_mo_245106.State d) (OMA.S_mo_245106.State d))
    (ν : MeasureTheory.Measure (OMA.S_mo_245106.State d)) (f : OMA.S_mo_245106.State d → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, f y ∂(ν.bind K) = ∫⁻ x, ∫⁻ y, f y ∂(K x) ∂ν :=
  MeasureTheory.Measure.lintegral_bind K.aemeasurable hf.aemeasurable

theorem p420_bind_add {d : ℕ} (K : ProbabilityTheory.Kernel (OMA.S_mo_245106.State d) (OMA.S_mo_245106.State d))
    (ν₁ ν₂ : MeasureTheory.Measure (OMA.S_mo_245106.State d)) :
    (ν₁ + ν₂).bind K = ν₁.bind K + ν₂.bind K := by
  ext s hs
  rw [MeasureTheory.Measure.bind_apply hs K.aemeasurable, MeasureTheory.Measure.add_apply,
    MeasureTheory.Measure.bind_apply hs K.aemeasurable,
    MeasureTheory.Measure.bind_apply hs K.aemeasurable, MeasureTheory.lintegral_add_measure]

theorem p420_lawAt_add {d : ℕ} (K : ProbabilityTheory.Kernel (OMA.S_mo_245106.State d) (OMA.S_mo_245106.State d))
    (ν₁ ν₂ : MeasureTheory.Measure (OMA.S_mo_245106.State d)) (n : ℕ) :
    OMA.S_mo_245106.lawAt K (ν₁ + ν₂) n = OMA.S_mo_245106.lawAt K ν₁ n + OMA.S_mo_245106.lawAt K ν₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (OMA.S_mo_245106.lawAt K (ν₁ + ν₂) n).bind K = (OMA.S_mo_245106.lawAt K ν₁ n).bind K + (OMA.S_mo_245106.lawAt K ν₂ n).bind K
    rw [ih, p420_bind_add]

theorem p420_mass {d : ℕ} (K : ProbabilityTheory.Kernel (OMA.S_mo_245106.State d) (OMA.S_mo_245106.State d))
    [ProbabilityTheory.IsMarkovKernel K] (ν : MeasureTheory.Measure (OMA.S_mo_245106.State d)) (n : ℕ) :
    OMA.S_mo_245106.lawAt K ν n Set.univ = ν Set.univ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (OMA.S_mo_245106.lawAt K ν n).bind K Set.univ = ν Set.univ
    rw [MeasureTheory.Measure.bind_apply MeasurableSet.univ K.aemeasurable]
    simp only [MeasureTheory.measure_univ, MeasureTheory.lintegral_one]
    exact ih

theorem p420_tail {d : ℕ} (K : ProbabilityTheory.Kernel (OMA.S_mo_245106.State d) (OMA.S_mo_245106.State d))
    [ProbabilityTheory.IsMarkovKernel K] (ν : MeasureTheory.Measure (OMA.S_mo_245106.State d)) (c : ℝ)
    (hc : 0 ≤ c)
    (hG : ∀ n, ∀ᵐ x ∂OMA.S_mo_245106.lawAt K ν n, ∀ᵐ y ∂K x, OMA.S_mo_245106.stepDist x y ≤ c) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal (OMA.S_mo_245106.radius x) ∂OMA.S_mo_245106.lawAt K ν n ≤
      ∫⁻ x, ENNReal.ofReal (OMA.S_mo_245106.radius x) ∂ν + (n : ℝ≥0∞) * (ENNReal.ofReal c * ν Set.univ) := by
  induction n with
  | zero => exact le_self_add
  | succ n ih =>
    show ∫⁻ x, ENNReal.ofReal (OMA.S_mo_245106.radius x) ∂((OMA.S_mo_245106.lawAt K ν n).bind K) ≤ _
    rw [p420_lint_bind K _ _ p420_meas_or]
    calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (OMA.S_mo_245106.radius y) ∂(K x) ∂OMA.S_mo_245106.lawAt K ν n
        ≤ ∫⁻ x, (ENNReal.ofReal (OMA.S_mo_245106.radius x) + ENNReal.ofReal c) ∂OMA.S_mo_245106.lawAt K ν n :=
          MeasureTheory.lintegral_mono_ae (Filter.Eventually.mono (hG n)
            (fun x hx => p420_step_lin (K x) x c hc hx))
      _ = ∫⁻ x, ENNReal.ofReal (OMA.S_mo_245106.radius x) ∂OMA.S_mo_245106.lawAt K ν n + ENNReal.ofReal c * ν Set.univ := by
          rw [MeasureTheory.lintegral_add_left p420_meas_or, MeasureTheory.lintegral_const,
            p420_mass]
      _ ≤ (∫⁻ x, ENNReal.ofReal (OMA.S_mo_245106.radius x) ∂ν + (n : ℝ≥0∞) * (ENNReal.ofReal c * ν Set.univ)) +
            ENNReal.ofReal c * ν Set.univ := add_le_add ih le_rfl
      _ = ∫⁻ x, ENNReal.ofReal (OMA.S_mo_245106.radius x) ∂ν +
            ((n + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal c * ν Set.univ) := by
          rw [Nat.cast_succ, add_mul, one_mul, add_assoc]

theorem p420_sq {d : ℕ} (K : ProbabilityTheory.Kernel (OMA.S_mo_245106.State d) (OMA.S_mo_245106.State d))
    [ProbabilityTheory.IsMarkovKernel K] (ν : MeasureTheory.Measure (OMA.S_mo_245106.State d))
    (hν : ν Set.univ ≤ 1) (c ε R A : ℝ) (hc : 0 ≤ c) (hε : 0 < ε) (hA : 0 < A)
    (hCA : 2 * max R 0 * c + c ^ 2 ≤ 2 * ε * A)
    (hR : ∀ x, R ≤ OMA.S_mo_245106.radius x → OMA.S_mo_245106.drift K x ≤ ε)
    (hG : ∀ n, ∀ᵐ x ∂OMA.S_mo_245106.lawAt K ν n, ∀ᵐ y ∂K x, OMA.S_mo_245106.stepDist x y ≤ c)
    (h0 : ∫⁻ x, ENNReal.ofReal (OMA.S_mo_245106.radius x ^ 2) ∂ν ≤ ENNReal.ofReal (A ^ 2)) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal (OMA.S_mo_245106.radius x ^ 2) ∂OMA.S_mo_245106.lawAt K ν n ≤
      ENNReal.ofReal ((A + 2 * ε * (n : ℝ)) ^ 2) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, mul_zero, add_zero]
    exact h0
  | succ n ih =>
    obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = A + 2 * ε * (n : ℝ) := ⟨_, rfl⟩
    rw [← ht_def] at ih
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have htA : A ≤ t := by
      rw [ht_def]
      linarith [mul_nonneg (mul_nonneg zero_le_two hε.le) hn0]
    have ht : 0 < t := lt_of_lt_of_le hA htA
    have h1 : 0 ≤ 1 + ε / t := add_nonneg zero_le_one (div_nonneg hε.le ht.le)
    have hC0 : 0 ≤ 2 * max R 0 * c + c ^ 2 :=
      add_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_max_right R 0)) hc) (sq_nonneg c)
    have hC1 : 0 ≤ ε * t + (2 * max R 0 * c + c ^ 2) :=
      add_nonneg (mul_nonneg hε.le ht.le) hC0
    show ∫⁻ x, ENNReal.ofReal (OMA.S_mo_245106.radius x ^ 2) ∂((OMA.S_mo_245106.lawAt K ν n).bind K) ≤ _
    rw [p420_lint_bind K _ _ p420_meas_or2]
    calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (OMA.S_mo_245106.radius y ^ 2) ∂(K x) ∂OMA.S_mo_245106.lawAt K ν n
        ≤ ∫⁻ x, ENNReal.ofReal ((1 + ε / t) * OMA.S_mo_245106.radius x ^ 2 +
            (ε * t + (2 * max R 0 * c + c ^ 2))) ∂OMA.S_mo_245106.lawAt K ν n :=
          MeasureTheory.lintegral_mono_ae (Filter.Eventually.mono (hG n) (fun x hx =>
            p420_step_sq (K x) x c ε R t (OMA.S_mo_245106.drift K x) hc hε.le ht hx rfl (hR x)))
      _ = ∫⁻ x, (ENNReal.ofReal (1 + ε / t) * ENNReal.ofReal (OMA.S_mo_245106.radius x ^ 2) +
            ENNReal.ofReal (ε * t + (2 * max R 0 * c + c ^ 2))) ∂OMA.S_mo_245106.lawAt K ν n :=
          MeasureTheory.lintegral_congr (fun x => by
            rw [ENNReal.ofReal_add (mul_nonneg h1 (sq_nonneg _)) hC1, ENNReal.ofReal_mul h1])
      _ = ENNReal.ofReal (1 + ε / t) * ∫⁻ x, ENNReal.ofReal (OMA.S_mo_245106.radius x ^ 2) ∂OMA.S_mo_245106.lawAt K ν n +
            ENNReal.ofReal (ε * t + (2 * max R 0 * c + c ^ 2)) * ν Set.univ := by
          rw [MeasureTheory.lintegral_add_left (p420_meas_or2.const_mul _),
            MeasureTheory.lintegral_const_mul _ p420_meas_or2, MeasureTheory.lintegral_const,
            p420_mass]
      _ ≤ ENNReal.ofReal (1 + ε / t) * ENNReal.ofReal (t ^ 2) +
            ENNReal.ofReal (ε * t + (2 * max R 0 * c + c ^ 2)) * 1 :=
          add_le_add (mul_le_mul' le_rfl ih) (mul_le_mul' le_rfl hν)
      _ = ENNReal.ofReal ((1 + ε / t) * t ^ 2 + (ε * t + (2 * max R 0 * c + c ^ 2))) := by
          rw [mul_one, ← ENNReal.ofReal_mul h1,
            ← ENNReal.ofReal_add (mul_nonneg h1 (sq_nonneg t)) hC1]
      _ ≤ ENNReal.ofReal ((A + 2 * ε * ((n + 1 : ℕ) : ℝ)) ^ 2) :=
          ENNReal.ofReal_le_ofReal (by
            have hw : ε / t * t = ε := div_mul_cancel₀ ε ht.ne'
            have e1 : (1 + ε / t) * t ^ 2 = t ^ 2 + ε * t := by linear_combination t * hw
            have e2 : A + 2 * ε * ((n + 1 : ℕ) : ℝ) = t + 2 * ε := by
              rw [ht_def]
              push_cast
              ring
            rw [e1, e2]
            nlinarith [mul_le_mul_of_nonneg_left htA hε.le, sq_nonneg ε])

theorem p420_first_le {d : ℕ} (L : MeasureTheory.Measure (OMA.S_mo_245106.State d)) (hL : L Set.univ ≤ 1)
    (t : ℝ) (ht : 0 < t)
    (hB : ∫⁻ x, ENNReal.ofReal (OMA.S_mo_245106.radius x ^ 2) ∂L ≤ ENNReal.ofReal (t ^ 2)) :
    ∫⁻ x, ENNReal.ofReal (OMA.S_mo_245106.radius x) ∂L ≤ ENNReal.ofReal t := by
  have h2t : (2 * t) ≠ 0 := (mul_pos zero_lt_two ht).ne'
  have h1 : 0 ≤ 1 / (2 * t) := div_nonneg zero_le_one (mul_pos zero_lt_two ht).le
  have h2 : 0 ≤ t / 2 := div_nonneg ht.le zero_le_two
  have hi : 1 / (2 * t) * (2 * t) = 1 := one_div_mul_cancel h2t
  calc ∫⁻ x, ENNReal.ofReal (OMA.S_mo_245106.radius x) ∂L
      ≤ ∫⁻ x, (ENNReal.ofReal (1 / (2 * t)) * ENNReal.ofReal (OMA.S_mo_245106.radius x ^ 2) +
          ENNReal.ofReal (t / 2)) ∂L :=
        MeasureTheory.lintegral_mono_ae (MeasureTheory.ae_of_all _ (fun x => by
          show ENNReal.ofReal (OMA.S_mo_245106.radius x) ≤ ENNReal.ofReal (1 / (2 * t)) *
            ENNReal.ofReal (OMA.S_mo_245106.radius x ^ 2) + ENNReal.ofReal (t / 2)
          rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_add (mul_nonneg h1 (sq_nonneg _)) h2]
          apply ENNReal.ofReal_le_ofReal
          have key := mul_nonneg h1 (sq_nonneg (OMA.S_mo_245106.radius x - t))
          linear_combination key - (OMA.S_mo_245106.radius x - t / 2) * hi))
    _ = ENNReal.ofReal (1 / (2 * t)) * ∫⁻ x, ENNReal.ofReal (OMA.S_mo_245106.radius x ^ 2) ∂L +
          ENNReal.ofReal (t / 2) * L Set.univ := by
        rw [MeasureTheory.lintegral_add_left (p420_meas_or2.const_mul _),
          MeasureTheory.lintegral_const_mul _ p420_meas_or2, MeasureTheory.lintegral_const]
    _ ≤ ENNReal.ofReal (1 / (2 * t)) * ENNReal.ofReal (t ^ 2) + ENNReal.ofReal (t / 2) * 1 :=
        add_le_add (mul_le_mul' le_rfl hB) (mul_le_mul' le_rfl hL)
    _ = ENNReal.ofReal t := by
        rw [mul_one, ← ENNReal.ofReal_mul h1,
          ← ENNReal.ofReal_add (mul_nonneg h1 (sq_nonneg t)) h2]
        congr 1
        linear_combination (t / 2) * hi

theorem p420_bound {d : ℕ} (K : ProbabilityTheory.Kernel (OMA.S_mo_245106.State d) (OMA.S_mo_245106.State d))
    [ProbabilityTheory.IsMarkovKernel K] (μ : MeasureTheory.Measure (OMA.S_mo_245106.State d))
    [MeasureTheory.IsProbabilityMeasure μ] (c ε R M0 : ℝ) (hc : 0 ≤ c) (hε : 0 < ε)
    (hM0 : 0 < M0)
    (hR : ∀ x, R ≤ OMA.S_mo_245106.radius x → OMA.S_mo_245106.drift K x ≤ ε)
    (hG : ∀ n, ∀ᵐ x ∂OMA.S_mo_245106.lawAt K μ n, ∀ᵐ y ∂K x, OMA.S_mo_245106.stepDist x y ≤ c) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, OMA.S_mo_245106.meanRadius (OMA.S_mo_245106.lawAt K μ n) ≤
      ENNReal.ofReal (A + 2 * ε * (n : ℝ)) +
        (OMA.S_mo_245106.meanRadius μ + (n : ℝ≥0∞) * (ENNReal.ofReal c * μ {x : OMA.S_mo_245106.State d | M0 ≤ OMA.S_mo_245106.radius x})) := by
  have hS : MeasurableSet {x : OMA.S_mo_245106.State d | M0 ≤ OMA.S_mo_245106.radius x} :=
    measurableSet_le measurable_const p420_meas_radius
  have hC0 : 0 ≤ 2 * max R 0 * c + c ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_max_right R 0)) hc) (sq_nonneg c)
  have hsplit : μ.restrict {x : OMA.S_mo_245106.State d | M0 ≤ OMA.S_mo_245106.radius x}ᶜ +
      μ.restrict {x : OMA.S_mo_245106.State d | M0 ≤ OMA.S_mo_245106.radius x} = μ := by
    rw [add_comm]
    exact MeasureTheory.Measure.restrict_add_restrict_compl hS
  have hlaw : ∀ n, OMA.S_mo_245106.lawAt K μ n = OMA.S_mo_245106.lawAt K (μ.restrict {x : OMA.S_mo_245106.State d | M0 ≤ OMA.S_mo_245106.radius x}ᶜ) n +
      OMA.S_mo_245106.lawAt K (μ.restrict {x : OMA.S_mo_245106.State d | M0 ≤ OMA.S_mo_245106.radius x}) n := fun n => by
    rw [← p420_lawAt_add, hsplit]
  have hG1 : ∀ n, ∀ᵐ x ∂OMA.S_mo_245106.lawAt K (μ.restrict {x : OMA.S_mo_245106.State d | M0 ≤ OMA.S_mo_245106.radius x}ᶜ) n,
      ∀ᵐ y ∂K x, OMA.S_mo_245106.stepDist x y ≤ c := fun n => by
    have h := hG n
    rw [hlaw n, MeasureTheory.ae_add_measure_iff] at h
    exact h.1
  have hG2 : ∀ n, ∀ᵐ x ∂OMA.S_mo_245106.lawAt K (μ.restrict {x : OMA.S_mo_245106.State d | M0 ≤ OMA.S_mo_245106.radius x}) n,
      ∀ᵐ y ∂K x, OMA.S_mo_245106.stepDist x y ≤ c := fun n => by
    have h := hG n
    rw [hlaw n, MeasureTheory.ae_add_measure_iff] at h
    exact h.2
  have hm1 : (μ.restrict {x : OMA.S_mo_245106.State d | M0 ≤ OMA.S_mo_245106.radius x}ᶜ) Set.univ ≤ 1 := by
    rw [MeasureTheory.Measure.restrict_apply_univ]
    exact MeasureTheory.prob_le_one
  have h2ε : (2 * ε) ≠ 0 := (mul_pos zero_lt_two hε).ne'
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ, A = M0 + (2 * max R 0 * c + c ^ 2) / (2 * ε) := ⟨_, rfl⟩
  have hq : 0 ≤ (2 * max R 0 * c + c ^ 2) / (2 * ε) :=
    div_nonneg hC0 (mul_pos zero_lt_two hε).le
  have hAM : M0 ≤ A := by rw [hA_def]; linarith
  have hA : 0 < A := lt_of_lt_of_le hM0 hAM
  have hCA : 2 * max R 0 * c + c ^ 2 ≤ 2 * ε * A := by
    have h := div_mul_cancel₀ (2 * max R 0 * c + c ^ 2) h2ε
    have h3 := mul_pos hε hM0
    rw [hA_def]
    linarith
  have hB0 : ∫⁻ x, ENNReal.ofReal (OMA.S_mo_245106.radius x ^ 2) ∂(μ.restrict {x : OMA.S_mo_245106.State d | M0 ≤ OMA.S_mo_245106.radius x}ᶜ) ≤
      ENNReal.ofReal (A ^ 2) := by
    calc ∫⁻ x, ENNReal.ofReal (OMA.S_mo_245106.radius x ^ 2) ∂(μ.restrict {x : OMA.S_mo_245106.State d | M0 ≤ OMA.S_mo_245106.radius x}ᶜ)
        ≤ ∫⁻ _x, ENNReal.ofReal (A ^ 2) ∂(μ.restrict {x : OMA.S_mo_245106.State d | M0 ≤ OMA.S_mo_245106.radius x}ᶜ) :=
          MeasureTheory.lintegral_mono_ae (Filter.Eventually.mono
            (MeasureTheory.ae_restrict_mem hS.compl) (fun x hx => by
              have hx' : ¬ M0 ≤ OMA.S_mo_245106.radius x := hx
              exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (p420_radius_nonneg x)
                ((not_le.1 hx').le.trans hAM) 2)))
      _ = ENNReal.ofReal (A ^ 2) * (μ.restrict {x : OMA.S_mo_245106.State d | M0 ≤ OMA.S_mo_245106.radius x}ᶜ) Set.univ :=
          MeasureTheory.lintegral_const _
      _ ≤ ENNReal.ofReal (A ^ 2) * 1 := mul_le_mul' le_rfl hm1
      _ = ENNReal.ofReal (A ^ 2) := mul_one _
  refine ⟨A, hA, fun n => ?_⟩
  show ∫⁻ x, ENNReal.ofReal (OMA.S_mo_245106.radius x) ∂(OMA.S_mo_245106.lawAt K μ n) ≤ _
  rw [hlaw n, MeasureTheory.lintegral_add_measure]
  refine add_le_add ?_ ?_
  · exact p420_first_le _ (by rw [p420_mass]; exact hm1) _
      (add_pos_of_pos_of_nonneg hA
        (mul_nonneg (mul_nonneg zero_le_two hε.le) (Nat.cast_nonneg n)))
      (p420_sq K _ hm1 c ε R A hc hε hA hCA hR hG1 hB0 n)
  · refine (p420_tail K _ c hc hG2 n).trans (add_le_add ?_ ?_)
    · exact MeasureTheory.lintegral_mono' MeasureTheory.Measure.restrict_le_self le_rfl
    · exact le_of_eq (by rw [MeasureTheory.Measure.restrict_apply_univ])

theorem p420_final {d : ℕ} (K : ProbabilityTheory.Kernel (OMA.S_mo_245106.State d) (OMA.S_mo_245106.State d))
    [ProbabilityTheory.IsMarkovKernel K] (μ : MeasureTheory.Measure (OMA.S_mo_245106.State d))
    [MeasureTheory.IsProbabilityMeasure μ] (c : ℝ) (hc : 0 ≤ c)
    (hfin : OMA.S_mo_245106.meanRadius μ ≠ ⊤)
    (hG : ∀ n, ∀ᵐ x ∂OMA.S_mo_245106.lawAt K μ n, ∀ᵐ y ∂K x, OMA.S_mo_245106.stepDist x y ≤ c)
    (hdrift : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x, R ≤ OMA.S_mo_245106.radius x → OMA.S_mo_245106.drift K x ≤ ε) :
    Filter.Tendsto (fun n : ℕ => OMA.S_mo_245106.meanRadius (OMA.S_mo_245106.lawAt K μ n) / (n : ℝ≥0∞)) Filter.atTop (nhds 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨δ', hδ', hδle⟩ : ∃ δ' : ℝ, 0 < δ' ∧ ENNReal.ofReal δ' ≤ δ := by
    by_cases h : δ = ⊤
    · exact ⟨1, one_pos, by rw [h]; exact le_top⟩
    · exact ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' h, (ENNReal.ofReal_toReal h).le⟩
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = (OMA.S_mo_245106.meanRadius μ).toReal := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm_def]; exact ENNReal.toReal_nonneg
  have hm : OMA.S_mo_245106.meanRadius μ = ENNReal.ofReal m := by
    rw [hm_def]
    exact (ENNReal.ofReal_toReal hfin).symm
  have hε : 0 < δ' / 8 := div_pos hδ' (by norm_num)
  obtain ⟨R, hR⟩ := hdrift (δ' / 8) hε
  obtain ⟨M0, hM0_def⟩ : ∃ M0 : ℝ, M0 = 4 * c * m / δ' + 1 := ⟨_, rfl⟩
  have hM0 : 0 < M0 := by
    rw [hM0_def]
    exact add_pos_of_nonneg_of_pos
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc) hm0) hδ'.le) one_pos
  have hp : μ {x : OMA.S_mo_245106.State d | M0 ≤ OMA.S_mo_245106.radius x} ≤ ENNReal.ofReal (m / M0) := by
    rw [ENNReal.ofReal_div_of_pos hM0,
      ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hM0).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm, ← hm]
    calc ENNReal.ofReal M0 * μ {x : OMA.S_mo_245106.State d | M0 ≤ OMA.S_mo_245106.radius x}
        ≤ ENNReal.ofReal M0 *
            μ {x : OMA.S_mo_245106.State d | ENNReal.ofReal M0 ≤ ENNReal.ofReal (OMA.S_mo_245106.radius x)} :=
          mul_le_mul' le_rfl (MeasureTheory.measure_mono (fun x hx =>
            show ENNReal.ofReal M0 ≤ ENNReal.ofReal (OMA.S_mo_245106.radius x) from
              ENNReal.ofReal_le_ofReal (show M0 ≤ OMA.S_mo_245106.radius x from hx)))
      _ ≤ ∫⁻ x, ENNReal.ofReal (OMA.S_mo_245106.radius x) ∂μ :=
          MeasureTheory.mul_meas_ge_le_lintegral p420_meas_or _
  obtain ⟨A, hA, hbound⟩ := p420_bound K μ c (δ' / 8) R M0 hc hε hM0 hR hG
  have hcm : c * (m / M0) ≤ δ' / 4 := by
    have h := div_mul_cancel₀ (4 * c * m) hδ'.ne'
    rw [← mul_div_assoc, div_le_iff₀ hM0, hM0_def]
    linarith
  have hcm0 : 0 ≤ c * (m / M0) := mul_nonneg hc (div_nonneg hm0 hM0.le)
  filter_upwards [Filter.eventually_ge_atTop (⌈2 * (A + m) / δ'⌉₊ + 1)] with n hn
  have hn1 : 2 * (A + m) / δ' ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 ((Nat.le_succ _).trans hn))
  have hn2 : 2 * (A + m) ≤ (n : ℝ) * δ' := (div_le_iff₀ hδ').1 hn1
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hA2 : 0 ≤ A + 2 * (δ' / 8) * (n : ℝ) :=
    add_nonneg hA.le (mul_nonneg (mul_nonneg zero_le_two hε.le) hn0)
  apply ENNReal.div_le_of_le_mul
  calc OMA.S_mo_245106.meanRadius (OMA.S_mo_245106.lawAt K μ n)
      ≤ ENNReal.ofReal (A + 2 * (δ' / 8) * (n : ℝ)) +
          (OMA.S_mo_245106.meanRadius μ + (n : ℝ≥0∞) * (ENNReal.ofReal c * μ {x : OMA.S_mo_245106.State d | M0 ≤ OMA.S_mo_245106.radius x})) :=
        hbound n
    _ ≤ ENNReal.ofReal (A + 2 * (δ' / 8) * (n : ℝ)) +
          (ENNReal.ofReal m + ENNReal.ofReal (n : ℝ) *
            (ENNReal.ofReal c * ENNReal.ofReal (m / M0))) := by
        rw [hm, ENNReal.ofReal_natCast]
        exact add_le_add le_rfl (add_le_add le_rfl
          (mul_le_mul' le_rfl (mul_le_mul' le_rfl hp)))
    _ = ENNReal.ofReal (A + 2 * (δ' / 8) * (n : ℝ) + (m + (n : ℝ) * (c * (m / M0)))) := by
        rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hn0,
          ← ENNReal.ofReal_add hm0 (mul_nonneg hn0 hcm0),
          ← ENNReal.ofReal_add hA2 (add_nonneg hm0 (mul_nonneg hn0 hcm0))]
    _ ≤ ENNReal.ofReal (δ' * (n : ℝ)) := ENNReal.ofReal_le_ofReal (by
        have h := mul_le_mul_of_nonneg_left hcm hn0
        linarith)
    _ = ENNReal.ofReal δ' * (n : ℝ≥0∞) := by
        rw [ENNReal.ofReal_mul hδ'.le, ENNReal.ofReal_natCast]
    _ ≤ δ * (n : ℝ≥0∞) := mul_le_mul' hδle le_rfl

end Mo245106Corrected

open scoped ENNReal NNReal Topology in
open OMA.S_mo_245106 Mo245106Corrected Filter MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_245106.main := by
  intro d K μ hK hμ hfin _ hstep _ hdrift
  obtain ⟨c0, hc0⟩ := hstep
  have hG : ∀ n, ∀ᵐ x ∂lawAt K μ n, ∀ᵐ y ∂K x, stepDist x y ≤ max c0 0 := fun n =>
    Filter.Eventually.mono (hc0 n) (fun x hx =>
      Filter.Eventually.mono hx (fun y hy => hy.trans (le_max_left c0 0)))
  exact p420_final K μ (max c0 0) (le_max_right c0 0) hfin hG hdrift
