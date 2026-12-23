import OMAStatements.S_mo_332533

import Mathlib

/-!
# MathOverflow 332533 with genuine weak derivatives: the statement is false

Take one spatial coordinate (n = 0) and period T = 2π. For a proposed δ put ε = δ/2 and a = ε/π, and let u = 1 + cos x,
v = −2 sin x cos x + a sin x, with u' = −sin x and v' = 2 − 4cos²x + a cos x. These are smooth and 2π-periodic, and their
classical derivatives are weak derivatives by integration by parts. The constraint integral ∫ v'(u − 1) equals aπ = ε, and
the energy equals π/2 − π/√2 < 0 for every ε, so no δ works. With one coordinate the two energies coincide, so both
disjuncts fail.
-/

namespace Mo332533Corrected
open OMA.S_mo_332533 Set MeasureTheory Finset

theorem p164_locallyL2 {f : Space 0 → ℝ} (hf : Continuous f) : locallyL2 f :=
  ⟨hf.aestronglyMeasurable, (hf.pow 2).locallyIntegrable⟩

/-- A function of the single coordinate with a classical continuous derivative is `sobolev`. -/
theorem p164_sobolev {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g') :
    sobolev (n := 0) (fun x => g (x 0)) (fun x _ => g' (x 0)) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have c1 : Continuous (fun x : Space 0 => g (x 0)) := hgc.comp (continuous_apply 0)
  have c2 : Continuous (fun x : Space 0 => g' (x 0)) := hg'.comp (continuous_apply 0)
  refine ⟨p164_locallyL2 c1, fun i => ⟨p164_locallyL2 c2, fun φ hφ hs => ?_⟩⟩
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  have hF : ∀ x : Space 0, HasFDerivAt (fun x : Space 0 => g (x 0))
      (g' (x 0) • (ContinuousLinearMap.proj 0 : Space 0 →L[ℝ] ℝ)) x := fun x =>
    (hg (x 0)).comp_hasFDerivAt x (ContinuousLinearMap.proj 0 : Space 0 →L[ℝ] ℝ).hasFDerivAt
  have hv : ∀ x : Space 0, fderiv ℝ (fun x : Space 0 => g (x 0)) x (Pi.single 0 1) = g' (x 0) := by
    intro x
    rw [(hF x).fderiv]
    simp
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hc : Continuous (fun x => fderiv ℝ φ x (Pi.single 0 1)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs' : HasCompactSupport (fun x => fderiv ℝ φ x (Pi.single 0 1)) :=
    hs.fderiv_apply (𝕜 := ℝ) _
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Space 0))) (𝕜 := ℝ)
    (f := fun x : Space 0 => g (x 0)) (g := φ) (v := Pi.single 0 1)
    (by
      simp only [hv]
      exact (c2.mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left)
    ((c1.mul hc).integrable_of_hasCompactSupport hs'.mul_left)
    ((c1.mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left)
    (fun x _ => (hF x).differentiableAt) (fun x _ => hd x)
  simp only [hv] at key
  exact key

/-- Integral over the box in one coordinate, by the fundamental theorem of calculus. -/
theorem p164_integral {T : ℝ} (hT : 0 ≤ T) {F f : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (f t) t)
    (hf : Continuous f) :
    ∫ x in Icc (0 : Space 0) (fun _ => T), f (x 0) = F T - F 0 := by
  have h1 := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) f (Icc 0 T)
  have h2 : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' (Icc 0 T)
      = Icc (0 : Space 0) (fun _ => T) := by
    ext x
    simp [Pi.le_def, MeasurableEquiv.funUnique]
  rw [h2] at h1
  refine Eq.trans h1 ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) (hf.intervalIntegrable _ _)

theorem p164_du (t : ℝ) : HasDerivAt (fun t => 1 + Real.cos t) (-Real.sin t) t :=
  (Real.hasDerivAt_cos t).const_add 1

theorem p164_dv (a t : ℝ) : HasDerivAt (fun t => -2 * (Real.sin t * Real.cos t) + a * Real.sin t)
    (2 - 4 * Real.cos t ^ 2 + a * Real.cos t) t := by
  have h := (((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).const_mul (-2)).add
    ((Real.hasDerivAt_sin t).const_mul a)
  refine h.congr_deriv ?_
  linear_combination 2 * Real.sin_sq_add_cos_sq t

theorem p164_constraint (a t : ℝ) : HasDerivAt
    (fun t => 2 * Real.sin t - 4 * (Real.sin t - Real.sin t ^ 3 / 3)
      + a * ((t + Real.sin t * Real.cos t) / 2))
    ((2 - 4 * Real.cos t ^ 2 + a * Real.cos t) * (1 + Real.cos t - 1)) t := by
  have s := Real.hasDerivAt_sin t
  have c := Real.hasDerivAt_cos t
  have h := ((s.const_mul 2).sub ((s.sub ((s.pow 3).div_const 3)).const_mul 4)).add
    ((((hasDerivAt_id t).add (s.mul c)).div_const 2).const_mul a)
  refine h.congr_deriv ?_
  have e : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := Real.sin_sq t
  push_cast
  linear_combination (4 * Real.cos t - a / 2) * e

theorem p164_energy (a r t : ℝ) : HasDerivAt
    (fun t => (t - Real.sin t * Real.cos t) / 4
      + (2 * ((t + Real.sin t * Real.cos t) / 2)
        - 4 * (3 / 8 * t + 3 / 8 * (Real.sin t * Real.cos t) + Real.sin t * Real.cos t ^ 3 / 4)
        + a * (Real.sin t - Real.sin t ^ 3 / 3)) / r)
    ((-Real.sin t) ^ 2 / 2
      + (2 - 4 * Real.cos t ^ 2 + a * Real.cos t) / r * (1 + Real.cos t - 1) ^ 2) t := by
  have s := Real.hasDerivAt_sin t
  have c := Real.hasDerivAt_cos t
  have i := hasDerivAt_id t
  have h := ((i.sub (s.mul c)).div_const 4).add
    (((((i.add (s.mul c)).div_const 2).const_mul 2).sub
      ((((i.const_mul (3 / 8)).add ((s.mul c).const_mul (3 / 8))).add
        ((s.mul (c.pow 3)).div_const 4)).const_mul 4)).add
      ((s.sub ((s.pow 3).div_const 3)).const_mul a) |>.div_const r)
  refine h.congr_deriv ?_
  have e : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := Real.sin_sq t
  push_cast
  simp only [div_eq_mul_inv, Pi.pow_apply]
  linear_combination (-1 / 4 + (1 / 2 + 3 * Real.cos t ^ 2 - a * Real.cos t) * r⁻¹) * e

theorem p164_not_positive (full : Bool) : ¬ positiveForSmall full := by
  intro H
  obtain ⟨δ, hδ, h⟩ := H 0 (2 * Real.pi) Real.two_pi_pos
  have hpi := Real.pi_pos
  have hT : (0 : ℝ) ≤ 2 * Real.pi := Real.two_pi_pos.le
  have hE := h (δ / 2) (by linarith) (by linarith)
    (fun x => 1 + Real.cos (x 0))
    (fun x => -2 * (Real.sin (x 0) * Real.cos (x 0)) + δ / 2 / Real.pi * Real.sin (x 0))
    (fun x _ => -Real.sin (x 0))
    (fun x _ => 2 - 4 * Real.cos (x 0) ^ 2 + δ / 2 / Real.pi * Real.cos (x 0))
    (fun x => by simp only [Real.cos_add_two_pi])
    (fun x => by simp only [Real.cos_add_two_pi, Real.sin_add_two_pi])
    (p164_sobolev p164_du (by fun_prop))
    (p164_sobolev (p164_dv _) (by fun_prop))
    (by
      unfold constraint
      refine (p164_integral hT (p164_constraint (δ / 2 / Real.pi)) (by fun_prop)).trans ?_
      simp only [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]
      field_simp
      ring)
  have hval : energy full (2 * Real.pi) (fun x : Space 0 => 1 + Real.cos (x 0))
      (fun x _ => -Real.sin (x 0))
      (fun x _ => 2 - 4 * Real.cos (x 0) ^ 2 + δ / 2 / Real.pi * Real.cos (x 0))
      = Real.pi / 2 - Real.pi / Real.sqrt 2 := by
    have hsum : ∀ y : ℝ, (if full = true then ∑ _i : Fin (0 + 1), y else y) = y := by
      intro y
      cases full <;> simp
    unfold energy
    simp only [hsum]
    refine (p164_integral hT (p164_energy (δ / 2 / Real.pi) (Real.sqrt 2))
      (by fun_prop)).trans ?_
    simp only [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]
    ring
  rw [hval] at hE
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have : Real.pi / 2 < Real.pi / Real.sqrt 2 := div_lt_div_of_pos_left hpi hs0 hs2
  linarith

end Mo332533Corrected

open OMA.S_mo_332533 Mo332533Corrected Set MeasureTheory Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332533.main) := by
  rintro (h | h)
  · exact p164_not_positive false h
  · exact p164_not_positive true h
