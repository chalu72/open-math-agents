import OMAStatements.S_mo_344197

import Mathlib

/-!
# The planar system is solvable under the Neumann compatibility condition

The argument is the one indicated in issue 367013 (by Cameron-Lyons): with the boundary condition the
tangential derivative of a primitive vanishes on the circle, so a constant can be subtracted.
- The vector-valued 1-form v ↦ v 0 • (−B x) + v 1 • A x is closed on the closed unit disk: the antisymmetric
  part of its derivative is (u 0 v 1 − u 1 v 0)(D 0 A + D 1 B)(x), and the divergence identity extends from the
  open to the closed disk by continuity (`p349_dom_symm`).
- Mathlib's Poincaré lemma on a convex set gives a primitive f₀ on the closed disk; in the open disk
  D 1 f₀ = A and −D 0 f₀ = B.
- Along θ ↦ (cos θ, sin θ) the derivative of f₀ is x 0 • A x + x 1 • B x = 0, so f₀ is a constant w on the
  circle; f = f₀ − w vanishes there, hence ⟪f x, x⟫ = 0.
Only continuous differentiability of A and B is used.
-/

namespace Mo344197Corrected
open OMA.S_mo_344197

/-- The vector-valued 1-form `ω_x(v) = v 0 • (-B x) + v 1 • A x`. -/
noncomputable def p349_om (A B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.proj (0 : Fin 2)) (-B x) +
    ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.proj (1 : Fin 2)) (A x)

theorem p349_om_apply (A B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x v : EuclideanSpace ℝ (Fin 2)) :
    p349_om A B x v = v 0 • (-B x) + v 1 • A x := by
  simp only [p349_om, Fin.isValue, ContinuousLinearMap.smulRightL_apply_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, smul_neg]

/-- The derivative of `p349_om`. -/
noncomputable def p349_dom (A B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.proj (0 : Fin 2))).comp (-(fderiv ℝ B x)) +
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.proj (1 : Fin 2))).comp (fderiv ℝ A x)

theorem p349_dom_apply (A B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x u v : EuclideanSpace ℝ (Fin 2)) :
    p349_dom A B x u v = v 0 • (-(fderiv ℝ B x u)) + v 1 • fderiv ℝ A x u := by
  simp only [p349_dom, Fin.isValue, ContinuousLinearMap.comp_neg, add_apply, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, smul_neg]

theorem p349_hasFDerivAt_om (A B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hA : Differentiable ℝ A) (hB : Differentiable ℝ B) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (p349_om A B) (p349_dom A B x) x := by
  have h0 := (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.proj (0 : Fin 2))).hasFDerivAt.comp x (hB x).hasFDerivAt.neg
  have h1 := (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.proj (1 : Fin 2))).hasFDerivAt.comp x (hA x).hasFDerivAt
  exact h0.add h1

theorem p349_clm_decomp (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) :
    L v = v 0 • L (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      v 1 • L (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  have hv : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same,
        smul_eq_mul, mul_one, ne_eq, zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne, mul_zero,
        add_zero]
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, ne_eq, one_ne_zero,
        not_false_eq_true, PiLp.single_eq_of_ne, smul_eq_mul, mul_zero, PiLp.single_eq_same, mul_one,
        zero_add]
  have h := congrArg L hv
  rw [map_add, map_smul, map_smul] at h
  exact h

theorem p349_dom_symm (A B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2))
    (h : fderiv ℝ A x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      fderiv ℝ B x (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    p349_dom A B x u v = p349_dom A B x v u := by
  have h' : fderiv ℝ A x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      -fderiv ℝ B x (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := eq_neg_of_add_eq_zero_left h
  rw [p349_dom_apply, p349_dom_apply, p349_clm_decomp (fderiv ℝ A x) u,
    p349_clm_decomp (fderiv ℝ A x) v, p349_clm_decomp (fderiv ℝ B x) u,
    p349_clm_decomp (fderiv ℝ B x) v, h']
  module

theorem p349_closed_closedBall (A B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (h : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      fderiv ℝ A x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        fderiv ℝ B x (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0) :
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      fderiv ℝ A x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        fderiv ℝ B x (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 := by
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin 2) =>
      fderiv ℝ A x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        fderiv ℝ B x (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
    ((hA.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
      ((hB.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hcl : IsClosed {x : EuclideanSpace ℝ (Fin 2) |
      fderiv ℝ A x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        fderiv ℝ B x (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0} :=
    isClosed_eq hc continuous_const
  intro x hx
  have hx' : x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    exact hx
  exact closure_minimal (fun y hy => h y hy) hcl hx'

theorem p349_primitive (A B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (h : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      fderiv ℝ A x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        fderiv ℝ B x (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        HasFDerivWithinAt f (p349_om A B x) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) x := by
  have hcl := p349_closed_closedBall A B hA hB h
  have hom : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      HasFDerivWithinAt (p349_om A B) (p349_dom A B x)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) x :=
    fun x _ => (p349_hasFDerivAt_om A B (hA.differentiable one_ne_zero)
      (hB.differentiable one_ne_zero) x).hasFDerivWithinAt
  exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    1).exists_forall_hasFDerivWithinAt_of_hasFDerivWithinAt_symmetric hom
    (fun a ha u _ v _ => p349_dom_symm A B a (hcl a ha) u v)

/-- The unit circle `θ ↦ (cos θ, sin θ)`. -/
noncomputable def p349_c (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.cos θ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    Real.sin θ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

theorem p349_c_apply0 (θ : ℝ) : p349_c θ 0 = Real.cos θ := by
  simp only [Fin.isValue, p349_c, PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul,
    mul_one, ne_eq, zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne, mul_zero, add_zero]

theorem p349_c_apply1 (θ : ℝ) : p349_c θ 1 = Real.sin θ := by
  simp only [Fin.isValue, p349_c, PiLp.add_apply, PiLp.smul_apply, ne_eq, one_ne_zero,
    not_false_eq_true, PiLp.single_eq_of_ne, smul_eq_mul, mul_zero, PiLp.single_eq_same, mul_one,
    zero_add]

theorem p349_c_norm (θ : ℝ) : ‖p349_c θ‖ = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (p349_c θ)
  rw [Fin.sum_univ_two, p349_c_apply0, p349_c_apply1, Real.cos_sq_add_sin_sq] at h
  have h0 : (0 : ℝ) ≤ ‖p349_c θ‖ := norm_nonneg _
  nlinarith

theorem p349_c_hasDerivAt (θ : ℝ) :
    HasDerivAt p349_c ((-Real.sin θ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      Real.cos θ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) θ :=
  ((Real.hasDerivAt_cos θ).smul_const _).add ((Real.hasDerivAt_sin θ).smul_const _)

theorem p349_sphere_param (x : EuclideanSpace ℝ (Fin 2))
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ∃ θ : ℝ, x = p349_c θ := by
  have hn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq x
    rw [hn, Fin.sum_univ_two] at h
    linarith
  have hz : ‖(⟨x 0, x 1⟩ : ℂ)‖ = 1 := by
    have h2 : ‖(⟨x 0, x 1⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      linarith
    have h0 : (0 : ℝ) ≤ ‖(⟨x 0, x 1⟩ : ℂ)‖ := norm_nonneg _
    nlinarith
  have hz0 : (⟨x 0, x 1⟩ : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    exact zero_ne_one hz
  refine ⟨Complex.arg (⟨x 0, x 1⟩ : ℂ), ?_⟩
  refine PiLp.ext fun i => ?_
  fin_cases i
  · show x 0 = p349_c _ 0
    rw [p349_c_apply0, Complex.cos_arg hz0, hz, div_one]
  · show x 1 = p349_c _ 1
    rw [p349_c_apply1, Complex.sin_arg, hz, div_one]

theorem p349_const_on_circle (A B f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hf : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      HasFDerivWithinAt f (p349_om A B x) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) x)
    (hbd : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, x 0 • A x + x 1 • B x = 0)
    (θ : ℝ) : f (p349_c θ) = f (p349_c 0) := by
  have hmem : ∀ t : ℝ, p349_c t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro t
    rw [mem_closedBall_zero_iff, p349_c_norm]
  have hd : ∀ t : ℝ, HasDerivAt (f ∘ p349_c) 0 t := by
    intro t
    have h1 := (hf (p349_c t) (hmem t)).comp_hasDerivAt t (p349_c_hasDerivAt t)
      (Filter.Eventually.of_forall hmem)
    have hs : p349_c t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      mem_sphere_zero_iff_norm.mpr (p349_c_norm t)
    have h2 := hbd (p349_c t) hs
    rw [p349_c_apply0, p349_c_apply1] at h2
    have h3 : p349_om A B (p349_c t) ((-Real.sin t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        Real.cos t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 := by
      rw [p349_om_apply]
      have e0 : ((-Real.sin t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          Real.cos t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = -Real.sin t := by
        simp only [Fin.isValue, neg_smul, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
          PiLp.single_eq_same, smul_eq_mul, mul_one, ne_eq, zero_ne_one, not_false_eq_true,
          PiLp.single_eq_of_ne, mul_zero, add_zero]
      have e1 : ((-Real.sin t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          Real.cos t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = Real.cos t := by
        simp only [Fin.isValue, neg_smul, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, ne_eq,
          one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne, smul_eq_mul, mul_zero, neg_zero,
          PiLp.single_eq_same, mul_one, zero_add]
      rw [e0, e1, ← h2]
      module
    rw [h3] at h1
    exact h1
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) θ 0

theorem p349_assemble (A B f0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hf : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      HasFDerivWithinAt f0 (p349_om A B x) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) x)
    (hbd : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, x 0 • A x + x 1 • B x = 0) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContinuousOn f (Metric.closedBall 0 1) ∧ DifferentiableOn ℝ f (Metric.ball 0 1) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        fderiv ℝ f x (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = A x ∧
        -fderiv ℝ f x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = B x) ∧
      ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f x = 0 := by
  have hat : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      HasFDerivAt (fun y => f0 y - f0 (p349_c 0)) (p349_om A B x) x := by
    intro x hx
    exact ((hf x (Metric.ball_subset_closedBall hx)).hasFDerivAt
      (Metric.closedBall_mem_nhds_of_mem hx)).sub_const _
  refine ⟨fun y => f0 y - f0 (p349_c 0), ?_, ?_, ?_, ?_⟩
  · exact ContinuousOn.sub (fun x hx => (hf x hx).continuousWithinAt) continuousOn_const
  · exact fun x hx => (hat x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hat x hx).fderiv, p349_om_apply, p349_om_apply]
    constructor
    · simp only [Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne, smul_neg,
        zero_smul, neg_zero, PiLp.single_eq_same, one_smul, zero_add]
    · simp only [Fin.isValue, PiLp.single_eq_same, smul_neg, one_smul, ne_eq, one_ne_zero,
        not_false_eq_true, PiLp.single_eq_of_ne, zero_smul, add_zero, neg_neg]
  · intro x hx
    obtain ⟨θ, rfl⟩ := p349_sphere_param x hx
    show f0 (p349_c θ) - f0 (p349_c 0) = 0
    rw [p349_const_on_circle A B f0 hf hbd θ, sub_self]

end Mo344197Corrected

open OMA.S_mo_344197 Mo344197Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_344197.main := by
  intro A B hA hB hdiv hbd
  have hA1 : ContDiff ℝ 1 A := hA.of_le (by exact_mod_cast le_top)
  have hB1 : ContDiff ℝ 1 B := hB.of_le (by exact_mod_cast le_top)
  obtain ⟨f0, hf0⟩ := p349_primitive A B hA1 hB1 hdiv
  obtain ⟨f, h1, h2, h3, h4⟩ := p349_assemble A B f0 hf0 hbd
  refine ⟨f, h1, h2, h3, ?_⟩
  intro x hx
  rw [h4 x hx, inner_zero_left]
