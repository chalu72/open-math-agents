import OMAStatements.S_mo_414620

import Mathlib

/-!
# With invertible affine maps the equivalence with k = 0 fails: the Gaussian family

The counterexample is the Gaussian family named in issue 367318 (by Cameron-Lyons), here in dimension one:
k = 1, n = 2, μ = the standard Gaussian on `Fin 1 → ℝ` (`p348_mu`), statistics y and y² (`p348_phi`),
parameter set {x | −1/2 < x 1} (`p348_U`, open, convex, contains 0).
- Every tilt is the image of a measure on ℝ with Lebesgue density q(y) = p(y)·C·exp(−(x₀y + x₁y²)), p the
  standard Gaussian density (`p348_tilt_eq`).
- A linear equivalence of `Fin 1 → ℝ` is multiplication by some a ≠ 0 (`p348_affine_fin_one`).
- Pointwise q(y) = |a|·q'(a·y + b), where q' has the parameters x₁' = (x₁ + 1/2)/a² − 1/2 > −1/2,
  x₀' = x₀/a − 2b(x₁ + 1/2)/a², C' = C·|a|⁻¹·exp(x₀b/a − (x₁ + 1/2)b²/a²) > 0 (`p348_pointwise`); with the
  change of variables for Lebesgue measure (`p348_map_withDensity_affine`) the image of a member is a member
  (`p348_closed`).
So the left side of the equivalence holds for k = 1, and the statement would give 1 = 0. No integral is
evaluated.
-/

namespace Mo414620Corrected
open OMA.S_mo_414620 MeasureTheory

/-- (A) Change of variables for a density under a measurable map. -/
theorem p348_withDensity_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (m : MeasureTheory.Measure α) (S : α → β) (hS : Measurable S) (f : β → ENNReal)
    (hf : Measurable f) :
    (MeasureTheory.Measure.map S m).withDensity f
      = MeasureTheory.Measure.map S (m.withDensity (fun a => f (S a))) := by
  ext s hs
  rw [MeasureTheory.withDensity_apply _ hs, MeasureTheory.Measure.map_apply hS hs,
    MeasureTheory.withDensity_apply _ (hS hs), MeasureTheory.setLIntegral_map hs hf hS]

/-- (C) Lebesgue measure under an invertible affine map of the line. -/
theorem p348_map_volume (a b : ℝ) (ha : a ≠ 0) :
    MeasureTheory.Measure.map (fun y : ℝ => a * y + b) (MeasureTheory.volume : MeasureTheory.Measure ℝ)
      = ENNReal.ofReal |a⁻¹| • (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  have h1 : (fun y : ℝ => a * y + b) = (fun y : ℝ => y + b) ∘ (fun y : ℝ => a * y) := rfl
  rw [h1, ← MeasureTheory.Measure.map_map (measurable_add_const b) (measurable_const_mul a),
    Real.map_volume_mul_left ha, MeasureTheory.Measure.map_smul,
    MeasureTheory.map_add_right_eq_self]

/-- (D) Image of a measure with a Lebesgue density under an invertible affine map. -/
theorem p348_map_withDensity_affine (a b : ℝ) (ha : a ≠ 0) (h : ℝ → ENNReal) (hh : Measurable h) :
    MeasureTheory.Measure.map (fun y : ℝ => a * y + b)
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).withDensity
          (fun y => ENNReal.ofReal |a| * h (a * y + b)))
      = (MeasureTheory.volume : MeasureTheory.Measure ℝ).withDensity h := by
  have hS : Measurable (fun y : ℝ => a * y + b) := (measurable_id.const_mul a).add_const b
  have hA := p348_withDensity_map (MeasureTheory.volume : MeasureTheory.Measure ℝ)
    (fun y : ℝ => a * y + b) hS (fun z => ENNReal.ofReal |a| * h z) (hh.const_mul _)
  rw [← hA, p348_map_volume a b ha, MeasureTheory.withDensity_smul_measure,
    ← MeasureTheory.withDensity_smul _ (hh.const_mul _)]
  congr 1
  funext z
  have h1 : |a⁻¹| * |a| = 1 := by
    rw [abs_inv, inv_mul_cancel₀ (abs_ne_zero.mpr ha)]
  rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), h1,
    ENNReal.ofReal_one, one_mul]

/-- The standard Gaussian density, unfolded. -/
theorem p348_pdf (y : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 1 y = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) := by
  unfold ProbabilityTheory.gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]

theorem p348_alg (k C e1 e2 e3 e4 e5 r : ℝ) (hr : r ≠ 0) (hE : e1 * e2 = e3 * (e4 * e5)) :
    k * e1 * (C * e2) = r * (k * e3 * (C * r⁻¹ * e4 * e5)) := by
  have h3 : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
  linear_combination (k * C) * hE - (k * C * e3 * e4 * e5) * h3

/-- New normalising constant. -/
noncomputable def p348_C (a b C x0 x1 : ℝ) : ℝ :=
  C * |a|⁻¹ * Real.exp (x0 * b / a - (x1 + 1 / 2) * b ^ 2 / a ^ 2)

/-- New first parameter. -/
noncomputable def p348_x0 (a b x0 x1 : ℝ) : ℝ := x0 / a - 2 * b * (x1 + 1 / 2) / a ^ 2

/-- New second parameter. -/
noncomputable def p348_x1 (a x1 : ℝ) : ℝ := (x1 + 1 / 2) / a ^ 2 - 1 / 2

/-- (E) The pointwise identity of the Lebesgue densities, real form. -/
theorem p348_real_identity (a b C x0 x1 y : ℝ) (ha : a ≠ 0) :
    ProbabilityTheory.gaussianPDFReal 0 1 y * (C * Real.exp (-(x0 * y + x1 * y ^ 2)))
      = |a| * (ProbabilityTheory.gaussianPDFReal 0 1 (a * y + b) *
          (p348_C a b C x0 x1 * Real.exp (-(p348_x0 a b x0 x1 * (a * y + b)
              + p348_x1 a x1 * (a * y + b) ^ 2)))) := by
  have hE : Real.exp (-y ^ 2 / 2) * Real.exp (-(x0 * y + x1 * y ^ 2))
      = Real.exp (-(a * y + b) ^ 2 / 2) *
          (Real.exp (x0 * b / a - (x1 + 1 / 2) * b ^ 2 / a ^ 2) *
            Real.exp (-((x0 / a - 2 * b * (x1 + 1 / 2) / a ^ 2) * (a * y + b)
              + ((x1 + 1 / 2) / a ^ 2 - 1 / 2) * (a * y + b) ^ 2))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [p348_pdf, p348_pdf]
  unfold p348_C p348_x0 p348_x1
  exact p348_alg _ _ _ _ _ _ _ _ (abs_ne_zero.mpr ha) hE

/-- Lebesgue density of a member of the family (pulled back to the line). -/
noncomputable def p348_q (C x0 x1 : ℝ) (y : ℝ) : ENNReal :=
  ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 y)
    * ENNReal.ofReal (C * Real.exp (-(x0 * y + x1 * y ^ 2)))

theorem p348_q_meas (C x0 x1 : ℝ) : Measurable (p348_q C x0 x1) := by
  have h1 : Continuous (fun y : ℝ => C * Real.exp (-(x0 * y + x1 * y ^ 2))) := by fun_prop
  exact (ENNReal.measurable_ofReal.comp (ProbabilityTheory.measurable_gaussianPDFReal 0 1)).mul
    (ENNReal.measurable_ofReal.comp h1.measurable)

/-- (E) The pointwise identity of the Lebesgue densities. -/
theorem p348_pointwise (a b C x0 x1 y : ℝ) (ha : a ≠ 0) :
    p348_q C x0 x1 y
      = ENNReal.ofReal |a|
          * p348_q (p348_C a b C x0 x1) (p348_x0 a b x0 x1) (p348_x1 a x1) (a * y + b) := by
  unfold p348_q
  rw [← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (abs_nonneg _), p348_real_identity a b C x0 x1 y ha]

/-- The embedding of the line into `Fin 1 → ℝ`. -/
def p348_e : ℝ → (Fin 1 → ℝ) := fun y _ => y

theorem p348_e_meas : Measurable p348_e := measurable_pi_lambda _ (fun _ => measurable_id)

/-- The base measure: the standard Gaussian on `Fin 1 → ℝ`. -/
noncomputable def p348_mu : MeasureTheory.Measure (Fin 1 → ℝ) :=
  MeasureTheory.Measure.map p348_e (ProbabilityTheory.gaussianReal 0 1)

theorem p348_mu_prob : MeasureTheory.IsProbabilityMeasure p348_mu :=
  MeasureTheory.Measure.isProbabilityMeasure_map p348_e_meas.aemeasurable

/-- The statistics `y` and `y ^ 2`. -/
noncomputable def p348_phi : Fin 2 → (Fin 1 → ℝ) → ℝ := fun i ω => ω 0 ^ ((i : ℕ) + 1)

theorem p348_phi_meas (i : Fin 2) : Measurable (p348_phi i) :=
  (measurable_pi_apply 0).pow_const _

/-- The parameter set. -/
def p348_U : Set (Fin 2 → ℝ) := {x | -1 / 2 < x 1}

theorem p348_U_open : IsOpen p348_U := isOpen_lt continuous_const (continuous_apply 1)

theorem p348_U_convex : Convex ℝ p348_U :=
  convex_halfSpace_gt (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).isLinear (-1 / 2)

theorem p348_U_zero : (0 : Fin 2 → ℝ) ∈ p348_U := by
  show -1 / 2 < (0 : ℝ)
  norm_num

/-- (B) Every tilt of the base measure is the image of a measure on the line with an explicit
Lebesgue density. -/
theorem p348_tilt_eq (C : ℝ) (x : Fin 2 → ℝ) :
    OMA.S_mo_414620.exponentialTilt p348_mu p348_phi C x
      = MeasureTheory.Measure.map p348_e
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).withDensity (p348_q C (x 0) (x 1))) := by
  have hF : Measurable (fun ω : Fin 1 → ℝ =>
      ENNReal.ofReal (C * Real.exp (-∑ i, x i * p348_phi i ω))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
      (Finset.measurable_fun_sum _ (fun i _ => measurable_const.mul (p348_phi_meas i))).neg))
  have hG : Measurable (fun a : ℝ =>
      ENNReal.ofReal (C * Real.exp (-∑ i, x i * p348_phi i (p348_e a)))) := hF.comp p348_e_meas
  unfold OMA.S_mo_414620.exponentialTilt p348_mu
  rw [p348_withDensity_map _ p348_e p348_e_meas _ hF,
    ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← MeasureTheory.withDensity_mul _ (ProbabilityTheory.measurable_gaussianPDF 0 1) hG]
  congr 2
  funext y
  simp only [Pi.mul_apply, Fin.sum_univ_two, p348_phi, p348_e, Fin.val_zero,
    Fin.val_one, zero_add, pow_one, one_add_one_eq_two, p348_q, ProbabilityTheory.gaussianPDF]

/-- New parameter vector. -/
noncomputable def p348_x (a b : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then p348_x0 a b (x 0) (x 1) else p348_x1 a (x 1)

theorem p348_T_meas (a b : ℝ) : Measurable (fun ω : Fin 1 → ℝ => p348_e (a * ω 0 + b)) := by
  have h0 : Measurable (fun ω : Fin 1 → ℝ => ω 0) := measurable_pi_apply 0
  exact p348_e_meas.comp ((h0.const_mul a).add_const b)

/-- Image of a tilt under the affine map `ω ↦ e (a * ω 0 + b)`, `a ≠ 0`. -/
theorem p348_map_tilt (C : ℝ) (x : Fin 2 → ℝ) (a b : ℝ) (ha : a ≠ 0) :
    MeasureTheory.Measure.map (fun ω : Fin 1 → ℝ => p348_e (a * ω 0 + b))
        (OMA.S_mo_414620.exponentialTilt p348_mu p348_phi C x)
      = OMA.S_mo_414620.exponentialTilt p348_mu p348_phi (p348_C a b C (x 0) (x 1))
          (p348_x a b x) := by
  have hS : Measurable (fun y : ℝ => a * y + b) := (measurable_const_mul a).add_const b
  have hT : Measurable (fun ω : Fin 1 → ℝ => p348_e (a * ω 0 + b)) := p348_T_meas a b
  have hc : (fun ω : Fin 1 → ℝ => p348_e (a * ω 0 + b)) ∘ p348_e
      = p348_e ∘ (fun y : ℝ => a * y + b) := rfl
  have hx0 : p348_x a b x 0 = p348_x0 a b (x 0) (x 1) := if_pos rfl
  have hx1 : p348_x a b x 1 = p348_x1 a (x 1) := if_neg one_ne_zero
  have hq : p348_q C (x 0) (x 1) = fun y => ENNReal.ofReal |a|
      * p348_q (p348_C a b C (x 0) (x 1)) (p348_x0 a b (x 0) (x 1)) (p348_x1 a (x 1))
          (a * y + b) :=
    funext (fun y => p348_pointwise a b C (x 0) (x 1) y ha)
  rw [p348_tilt_eq, p348_tilt_eq, MeasureTheory.Measure.map_map hT p348_e_meas, hc,
    ← MeasureTheory.Measure.map_map p348_e_meas hS, hx0, hx1, hq,
    p348_map_withDensity_affine a b ha _ (p348_q_meas _ _ _)]

/-- (F) An invertible affine map of `Fin 1 → ℝ` in coordinates. -/
theorem p348_affine_fin_one (A : (Fin 1 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℝ)) (b : Fin 1 → ℝ) :
    A (fun _ => 1) 0 ≠ 0 ∧
      (fun x : Fin 1 → ℝ => A x + b) = fun x => p348_e (A (fun _ => 1) 0 * x 0 + b 0) := by
  constructor
  · intro h0
    have h1 : A (fun _ => (1 : ℝ)) = 0 := by
      funext i
      rw [Subsingleton.elim i 0]
      exact h0
    have h2 : (fun _ : Fin 1 => (1 : ℝ)) = 0 := A.map_eq_zero_iff.mp h1
    have h3 : (1 : ℝ) = 0 := congrFun h2 0
    exact one_ne_zero h3
  · funext x i
    have hx : x = x 0 • (fun _ : Fin 1 => (1 : ℝ)) := by
      funext j
      rw [Subsingleton.elim j 0, Pi.smul_apply, smul_eq_mul, mul_one]
    have hAx : A x = x 0 • A (fun _ => 1) :=
      (congrArg (fun v => A v) hx).trans (map_smul A _ _)
    rw [Subsingleton.elim i 0, Pi.add_apply, hAx, Pi.smul_apply, smul_eq_mul]
    show x 0 * A (fun _ => 1) 0 + b 0 = A (fun _ => 1) 0 * x 0 + b 0
    ring

/-- (G) The Gaussian family is closed under all invertible affine maps. -/
theorem p348_closed (ν : MeasureTheory.Measure (Fin 1 → ℝ))
    (hν : OMA.S_mo_414620.InFamily p348_mu p348_phi p348_U ν)
    (A : (Fin 1 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℝ)) (b : Fin 1 → ℝ) :
    OMA.S_mo_414620.InFamily p348_mu p348_phi p348_U (ν.map (fun x => A x + b)) := by
  obtain ⟨hprob, C, hC, x, hx, rfl⟩ := hν
  obtain ⟨ha, hT⟩ := p348_affine_fin_one A b
  have hTm : Measurable (fun ω : Fin 1 → ℝ => p348_e (A (fun _ => 1) 0 * ω 0 + b 0)) :=
    p348_T_meas _ _
  have hx' : (-1 / 2 : ℝ) < x 1 := hx
  rw [hT]
  refine ⟨MeasureTheory.Measure.isProbabilityMeasure_map hTm.aemeasurable,
    p348_C (A (fun _ => 1) 0) (b 0) C (x 0) (x 1), ?_, p348_x (A (fun _ => 1) 0) (b 0) x, ?_,
    p348_map_tilt C x _ _ ha⟩
  · unfold p348_C
    have h1 : 0 < |A (fun _ => 1) 0| := abs_pos.mpr ha
    positivity
  · show (-1 / 2 : ℝ) < p348_x (A (fun _ => 1) 0) (b 0) x 1
    have h1 : p348_x (A (fun _ => 1) 0) (b 0) x 1 = p348_x1 (A (fun _ => 1) 0) (x 1) :=
      if_neg one_ne_zero
    have h2 : 0 < (x 1 + 1 / 2) / A (fun _ => 1) 0 ^ 2 :=
      div_pos (by linarith) (by positivity)
    rw [h1]
    unfold p348_x1
    linarith

end Mo414620Corrected

open OMA.S_mo_414620 Mo414620Corrected MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414620.main) := by
  intro h
  have : MeasureTheory.IsProbabilityMeasure p348_mu := p348_mu_prob
  have h1 : (1 : ℕ) = 0 :=
    (h 1 2 p348_mu p348_phi p348_phi_meas p348_U p348_U_open p348_U_convex p348_U_zero).mp
      p348_closed
  exact one_ne_zero h1
