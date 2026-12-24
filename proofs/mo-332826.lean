import OMAStatements.S_mo_332826

import Mathlib

/-!
# MathOverflow 332826 with f harmonic and g non-constant: false at f = x₀² + x₁² − 2x₂²

f(x) = x₀² + x₁² − 2x₂² is smooth and harmonic, and ∇f(x) = A x with A = diag(2, 2, −4) (`p230A`, written as
2 − 6·e₂e₂ᵀ), a self-adjoint injective map. Let g be differentiable with ⟪∇f, ∇g⟫ = 0 and [∇f, ∇g] = 0 everywhere;
then ∇g = 0 at every point x (`p230_grad_zero`):

* if ∇g is not differentiable at x, the bracket is −A(∇g x), so ∇g x = 0;
* if it is, H = D(∇g)(x) is symmetric (`second_derivative_symmetric`), differentiating ⟪A y, ∇g y⟫ = 0 gives
  ⟪A x, H v⟫ + ⟪A v, ∇g x⟫ = 0 for all v, and the bracket gives H(A x) = A(∇g x); with v = A(∇g x) this yields
  2‖A(∇g x)‖² = 0.

So Dg = 0 and g is constant (`is_const_of_fderiv_eq_zero`), which contradicts ∃ x y, g x ≠ g y.
-/

namespace Mo332826Corrected
open OMA.S_mo_332826
open scoped Gradient Laplacian ContDiff

/-- The unit vector `e₂`. -/
noncomputable def p230e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

/-- The inner product as a real bilinear continuous map. -/
noncomputable def p230T :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ

/-- `A = diag(2, 2, -4) = 2 - 6 e₂ e₂ᵀ`. -/
noncomputable def p230A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
    (6 : ℝ) • (p230T p230e).smulRight p230e

/-- The counterexample `f = x₀² + x₁² - 2 x₂²`. -/
noncomputable def p230f : EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun x => x 0 ^ 2 + x 1 ^ 2 - 2 * x 2 ^ 2

theorem p230T_apply (u v : EuclideanSpace ℝ (Fin 3)) : p230T u v = inner ℝ u v := rfl

theorem p230A_apply (v : EuclideanSpace ℝ (Fin 3)) :
    p230A v = (2 : ℝ) • v - (6 : ℝ) • (inner ℝ p230e v • p230e) := rfl

theorem p230e_inner (v : EuclideanSpace ℝ (Fin 3)) : inner ℝ p230e v = v 2 := by
  unfold p230e
  rw [EuclideanSpace.inner_single_left]
  simp only [conj_trivial, one_mul]

theorem p230e_self : inner ℝ p230e p230e = 1 := by
  rw [p230e_inner]
  simp only [p230e, PiLp.single_eq_same]

theorem p230A_inner (v w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (p230A v) w = 2 * inner ℝ v w - 6 * (inner ℝ p230e v * inner ℝ p230e w) := by
  rw [p230A_apply, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left]

theorem p230A_symm (v w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (p230A v) w = inner ℝ (p230A w) v := by
  rw [p230A_inner, p230A_inner, real_inner_comm v w]
  ring

theorem p230A_inj (u : EuclideanSpace ℝ (Fin 3)) (h : p230A u = 0) : u = 0 := by
  have h1 : inner ℝ (p230A u) p230e = 0 := by rw [h, inner_zero_left]
  rw [p230A_inner, p230e_self, real_inner_comm p230e u] at h1
  have h2 : inner ℝ p230e u = 0 := by linarith
  rw [p230A_apply, h2, zero_smul, smul_zero, sub_zero] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

theorem p230f_eq (x : EuclideanSpace ℝ (Fin 3)) :
    p230f x = inner ℝ x x - 3 * (inner ℝ p230e x) ^ 2 := by
  rw [p230e_inner]
  unfold p230f
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

theorem p230f_hasFDerivAt (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt p230f (p230T (p230A x)) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => inner ℝ y y) _ x :=
    (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => 3 * (p230T p230e y) ^ 2) _ x :=
    (((p230T p230e).hasFDerivAt (x := x)).pow 2).const_mul 3
  have h3 := h1.sub h2
  have h4 : p230f = fun y : EuclideanSpace ℝ (Fin 3) => inner ℝ y y - 3 * (p230T p230e y) ^ 2 :=
    funext p230f_eq
  rw [h4]
  refine h3.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    FunLike.coe_smul, Pi.smul_apply, p230T_apply, p230A_inner, smul_eq_mul,
    real_inner_comm v x, id_eq]
  ring

theorem p230f_contDiff : ContDiff ℝ ∞ p230f := by
  unfold p230f
  fun_prop

theorem p230f_grad (x : EuclideanSpace ℝ (Fin 3)) : ∇ p230f x = p230A x :=
  HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (p230f_hasFDerivAt x))

theorem p230f_grad' : ∇ p230f = fun x => p230A x := funext p230f_grad

theorem p230f_fderiv2 (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fderiv ℝ p230f) x = p230T.comp p230A := by
  have h : fderiv ℝ p230f = fun y => (p230T.comp p230A) y :=
    funext fun y => (p230f_hasFDerivAt y).fderiv
  rw [h]
  exact (p230T.comp p230A).hasFDerivAt.fderiv

theorem p230f_harmonic (x : EuclideanSpace ℝ (Fin 3)) : Δ p230f x = 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis p230f
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [iteratedFDeriv_two_apply, p230f_fderiv2, Matrix.cons_val_zero, Matrix.cons_val_one,
    ContinuousLinearMap.comp_apply, p230T_apply, p230A_inner, p230e_inner, Fin.sum_univ_three,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  simp only [conj_trivial, PiLp.single_eq_same, mul_one, ne_eq, show (2 : Fin 3) ≠ 0 by decide,
    not_false_eq_true, PiLp.single_eq_of_ne, mul_zero, sub_zero, show (2 : Fin 3) ≠ 1 by decide]
  norm_num

/-- If `g` is differentiable, `⟪A y, ∇ g y⟫ = 0` and `D(∇ g)(y) (A y) - A (∇ g y) = 0` for all `y`,
then `∇ g` vanishes identically. -/
theorem p230_grad_zero (g : EuclideanSpace ℝ (Fin 3) → ℝ) (hg : Differentiable ℝ g)
    (h1 : ∀ y, inner ℝ (p230A y) (∇ g y) = 0)
    (h2 : ∀ y, fderiv ℝ (∇ g) y (p230A y) - p230A (∇ g y) = 0)
    (x : EuclideanSpace ℝ (Fin 3)) : ∇ g x = 0 := by
  apply p230A_inj
  by_cases hd : DifferentiableAt ℝ (∇ g) x
  · have hH : HasFDerivAt (∇ g) (fderiv ℝ (∇ g) x) x := hd.hasFDerivAt
    -- symmetry of the second derivative of `g` at `x`
    have hsym : ∀ v w, inner ℝ (fderiv ℝ (∇ g) x v) w = inner ℝ (fderiv ℝ (∇ g) x w) v := by
      intro v w
      have hf : ∀ y, HasFDerivAt g (p230T (∇ g y)) y := fun y => by
        have h := (hg y).hasFDerivAt
        rw [← toDual_gradient] at h
        exact h
      have hx : HasFDerivAt (fun y => p230T (∇ g y)) (p230T.comp (fderiv ℝ (∇ g) x)) x :=
        p230T.hasFDerivAt.comp x hH
      exact second_derivative_symmetric hf hx v w
    -- derivative of the identity `⟪A y, ∇ g y⟫ = 0` at `x`
    have hφ := (p230A.hasFDerivAt (x := x)).inner ℝ hH
    have h0 : (fun y => inner ℝ (p230A y) (∇ g y)) = fun _ => (0 : ℝ) := funext h1
    rw [h0] at hφ
    have hz := hφ.unique (hasFDerivAt_const (0 : ℝ) x)
    have key : ∀ v, inner ℝ (p230A x) (fderiv ℝ (∇ g) x v) + inner ℝ (p230A v) (∇ g x) = 0 := by
      intro v
      have h := DFunLike.congr_fun hz v
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, _root_.zero_apply] using h
    have h3 : inner ℝ (p230A (∇ g x)) (p230A (∇ g x)) = 0 := by
      have k := key (p230A (∇ g x))
      rw [real_inner_comm, hsym, sub_eq_zero.mp (h2 x), p230A_symm (p230A (∇ g x)) (∇ g x)] at k
      linarith
    exact inner_self_eq_zero.mp h3
  · have h := h2 x
    rw [fderiv_zero_of_not_differentiableAt hd, _root_.zero_apply, zero_sub,
      neg_eq_zero] at h
    exact h

end Mo332826Corrected

open scoped Gradient Laplacian ContDiff in
open OMA.S_mo_332826 Mo332826Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332826.main) := by
  intro H
  obtain ⟨g, -, hg, ⟨a, b, hab⟩, h⟩ := H p230f p230f_contDiff p230f_harmonic
  apply hab
  refine is_const_of_fderiv_eq_zero hg (fun x => ?_) a b
  have h1 : ∀ y, inner ℝ (p230A y) (∇ g y) = 0 := fun y => by
    have h' := (h y).1
    rw [p230f_grad] at h'
    exact h'
  have h2 : ∀ y, fderiv ℝ (∇ g) y (p230A y) - p230A (∇ g y) = 0 := fun y => by
    have h' := (h y).2
    rw [VectorField.lieBracket_eq, p230f_grad'] at h'
    have h'' : fderiv ℝ (fun x => p230A x) y = p230A := p230A.hasFDerivAt.fderiv
    simp only [h''] at h'
    exact h'
  rw [← toDual_gradient, p230_grad_zero g hg h1 h2 x, map_zero]
