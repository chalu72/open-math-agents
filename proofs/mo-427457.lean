import OMAStatements.S_mo_427457

import Mathlib

/-!
# MathOverflow 427457 in dimension greater than 2: the reduction to a fixed Hamiltonian fails on ℝ⁴

M = ℝ⁴ with the standard bracket B₀ f g = ∂₀f ∂₁g − ∂₁f ∂₀g + ∂₂f ∂₃g − ∂₃f ∂₂g (a Poisson bracket: the Jacobi
identity follows from the symmetry of second derivatives) and H(x, t) = x₀ + t x₁ + t² x₂ + t³ x₃.
Suppose H₀ and Poisson brackets B t satisfy B₀ H_t f = B t H₀ f for all t and f. Taking f = H₀, antisymmetry of
B t gives B₀ H_t H₀ = 0, that is ∂₁H₀ − t ∂₀H₀ + t² ∂₃H₀ − t³ ∂₂H₀ = 0 pointwise for every t; the values
t = 0, 1, −1, 2 force all four partial derivatives of H₀ to vanish, so H₀ is constant. The Leibniz rule gives
B t 1 f = 0, hence B t H₀ f = 0 for every f. But B₀ H_0 x₁ = B₀ x₀ x₁ = 1. Contradiction. The smoothness of the
family B t in t is not used.
-/

namespace Mo427457Changed
open OMA.S_mo_427457
open scoped ContDiff Manifold

/-- The manifold of the counterexample: the model space of dimension 4 itself. -/
abbrev p266E : Type := EuclideanSpace ℝ (Fin 4)

/-- Smooth real functions on it. -/
abbrev p266S : Type := SmoothFun 4 p266E

theorem p266_contDiff (f : p266S) : ContDiff ℝ ∞ (f : p266E → ℝ) :=
  contMDiff_iff_contDiff.mp f.contMDiff

theorem p266_diff (f : p266S) : Differentiable ℝ (f : p266E → ℝ) :=
  (p266_contDiff f).differentiable
    (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])

theorem p266_contDiff_partial (f : p266S) (v : p266E) :
    ContDiff ℝ ∞ (fun x : p266E => fderiv ℝ (f : p266E → ℝ) x v) :=
  ((p266_contDiff f).fderiv_right (m := ∞)
    (by simp only [ENat.coe_top_add_one, Std.le_refl])).clm_apply contDiff_const

/-- The partial derivative in the direction of the `i`-th basis vector, as a linear map on
smooth functions. -/
noncomputable def p266D (i : Fin 4) : p266S →ₗ[ℝ] p266S where
  toFun f := ⟨fun x => fderiv ℝ (f : p266E → ℝ) x (EuclideanSpace.single i (1 : ℝ)),
    contMDiff_iff_contDiff.mpr (p266_contDiff_partial f _)⟩
  map_add' f g := by
    ext x
    show fderiv ℝ ((f + g : p266S) : p266E → ℝ) x _
      = fderiv ℝ (f : p266E → ℝ) x _ + fderiv ℝ (g : p266E → ℝ) x _
    rw [ContMDiffMap.coe_add, fderiv_add (p266_diff f x) (p266_diff g x)]
    rfl
  map_smul' c f := by
    ext x
    show fderiv ℝ ((c • f : p266S) : p266E → ℝ) x _ = c * fderiv ℝ (f : p266E → ℝ) x _
    rw [ContMDiffMap.coe_smul, fderiv_const_smul (p266_diff f x)]
    rfl

theorem p266D_apply (i : Fin 4) (f : p266S) (x : p266E) :
    p266D i f x = fderiv ℝ (f : p266E → ℝ) x (EuclideanSpace.single i (1 : ℝ)) := rfl

/-- Product rule. -/
theorem p266D_mul (i : Fin 4) (f g : p266S) :
    p266D i (f * g) = p266D i f * g + f * p266D i g := by
  ext x
  rw [p266D_apply, ContMDiffMap.coe_mul, fderiv_mul (p266_diff f x) (p266_diff g x)]
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply, p266D_apply,
    _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

theorem p266_fderiv_partial (f : p266S) (v w : p266E) (x : p266E) :
    fderiv ℝ (fun y : p266E => fderiv ℝ (f : p266E → ℝ) y v) x w
      = fderiv ℝ (fderiv ℝ (f : p266E → ℝ)) x w v := by
  have hc : DifferentiableAt ℝ (fderiv ℝ (f : p266E → ℝ)) x :=
    (((p266_contDiff f).fderiv_right (m := ∞)
      (by simp only [ENat.coe_top_add_one, Std.le_refl])).differentiable
      (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])) x
  rw [fderiv_clm_apply hc (differentiableAt_const v)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]

/-- Partial derivatives commute (symmetry of the second derivative). -/
theorem p266D_comm (i j : Fin 4) (f : p266S) :
    p266D i (p266D j f) = p266D j (p266D i f) := by
  ext x
  have h1 : p266D i (p266D j f) x
      = fderiv ℝ (fun y : p266E => fderiv ℝ (f : p266E → ℝ) y (EuclideanSpace.single j (1 : ℝ))) x
          (EuclideanSpace.single i (1 : ℝ)) := rfl
  have h2 : p266D j (p266D i f) x
      = fderiv ℝ (fun y : p266E => fderiv ℝ (f : p266E → ℝ) y (EuclideanSpace.single i (1 : ℝ))) x
          (EuclideanSpace.single j (1 : ℝ)) := rfl
  rw [h1, h2, p266_fderiv_partial, p266_fderiv_partial]
  have hs : IsSymmSndFDerivAt ℝ (f : p266E → ℝ) x :=
    ((p266_contDiff f).contDiffAt).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
  exact hs _ _

/-- The standard symplectic bracket on `ℝ⁴`:
`{f, g} = ∂₀f ∂₁g - ∂₁f ∂₀g + ∂₂f ∂₃g - ∂₃f ∂₂g`. -/
noncomputable def p266B : p266S →ₗ[ℝ] p266S →ₗ[ℝ] p266S :=
  LinearMap.mk₂ ℝ
    (fun f g => p266D 0 f * p266D 1 g - p266D 1 f * p266D 0 g
      + p266D 2 f * p266D 3 g - p266D 3 f * p266D 2 g)
    (by intro f f' g; simp only [map_add]; ring)
    (by intro c f g; simp only [map_smul, smul_mul_assoc, smul_sub, smul_add])
    (by intro f g g'; simp only [map_add]; ring)
    (by intro c f g; simp only [map_smul, mul_smul_comm, smul_sub, smul_add])

theorem p266B_apply (f g : p266S) :
    p266B f g = p266D 0 f * p266D 1 g - p266D 1 f * p266D 0 g
      + p266D 2 f * p266D 3 g - p266D 3 f * p266D 2 g := rfl

theorem p266B_poisson : IsPoissonBracket 4 p266E p266B where
  antisymm f g := by
    simp only [p266B_apply]
    ring
  leibniz f g h := by
    simp only [p266B_apply, p266D_mul]
    ring
  jacobi f g h := by
    simp only [p266B_apply]
    simp only [map_add, map_sub, p266D_mul]
    simp only [p266D_comm 1 0, p266D_comm 2 0, p266D_comm 3 0, p266D_comm 2 1, p266D_comm 3 1,
      p266D_comm 3 2]
    ring

/-- The `i`-th coordinate as a continuous linear functional. -/
noncomputable def p266proj (i : Fin 4) : p266E →L[ℝ] ℝ := EuclideanSpace.proj i

theorem p266proj_apply (i : Fin 4) (x : p266E) : p266proj i x = x i := rfl

/-- The `i`-th coordinate function as a smooth function. -/
noncomputable def p266z (i : Fin 4) : p266S :=
  ⟨fun x : p266E => p266proj i x, contMDiff_iff_contDiff.mpr (p266proj i).contDiff⟩

theorem p266z_apply (i : Fin 4) (x : p266E) : p266z i x = x i := rfl

theorem p266D_z (i j : Fin 4) : p266D j (p266z i) = if i = j then 1 else 0 := by
  ext x
  have h : p266D j (p266z i) x
      = fderiv ℝ (fun y : p266E => p266proj i y) x (EuclideanSpace.single j (1 : ℝ)) := rfl
  rw [h, ContinuousLinearMap.fderiv, p266proj_apply]
  by_cases hij : i = j
  · subst hij
    simp only [PiLp.single_eq_same, ↓reduceIte, ContMDiffMap.coe_one, Pi.one_apply]
  · simp only [ne_eq, hij, not_false_eq_true, PiLp.single_eq_of_ne, ↓reduceIte,
      ContMDiffMap.coe_zero, Pi.zero_apply]

theorem p266B_z0 (f : p266S) : p266B (p266z 0) f = p266D 1 f := by
  simp only [Fin.isValue, p266B_apply, p266D_z, ↓reduceIte, one_mul, zero_ne_one, zero_mul,
    sub_zero, Fin.reduceEq, add_zero]

theorem p266B_z1 (f : p266S) : p266B (p266z 1) f = - p266D 0 f := by
  simp only [Fin.isValue, p266B_apply, p266D_z, one_ne_zero, ↓reduceIte, zero_mul, one_mul,
    zero_sub, Fin.reduceEq, add_zero, sub_zero]

theorem p266B_z2 (f : p266S) : p266B (p266z 2) f = p266D 3 f := by
  simp only [Fin.isValue, p266B_apply, p266D_z, Fin.reduceEq, ↓reduceIte, zero_mul, sub_self,
    one_mul, zero_add, sub_zero]

theorem p266B_z3 (f : p266S) : p266B (p266z 3) f = - p266D 2 f := by
  simp only [Fin.isValue, p266B_apply, p266D_z, Fin.reduceEq, ↓reduceIte, zero_mul, sub_self,
    add_zero, one_mul, zero_sub]

/-- The time-dependent Hamiltonian `H(x, t) = x₀ + t x₁ + t² x₂ + t³ x₃` is smooth. -/
theorem p266_H_smooth :
    ContMDiff ((𝓡 4).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun p : p266E × ℝ => p.1 0 + p.2 * p.1 1 + p.2 ^ 2 * p.1 2 + p.2 ^ 3 * p.1 3) := by
  have hz : ∀ i : Fin 4, ContMDiff ((𝓡 4).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : p266E × ℝ => p.1 i) :=
    fun i => (ContinuousLinearMap.contMDiff (p266proj i)).comp contMDiff_fst
  have ht : ContMDiff ((𝓡 4).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : p266E × ℝ => p.2) := contMDiff_snd
  exact (((hz 0).add (ht.mul (hz 1))).add ((ht.pow 2).mul (hz 2))).add ((ht.pow 3).mul (hz 3))

/-- Every Poisson bracket kills the constant function 1 in the second slot (Leibniz). -/
theorem p266_bracket_one {B : p266S →ₗ[ℝ] p266S →ₗ[ℝ] p266S} (hB : IsPoissonBracket 4 p266E B)
    (f : p266S) : B f 1 = 0 := by
  have h := hB.leibniz f 1 1
  rw [mul_one, mul_one, one_mul] at h
  have h2 : B f 1 + 0 = B f 1 + B f 1 := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

/-- Antisymmetry gives `{f, f} = 0`. -/
theorem p266_bracket_self {B : p266S →ₗ[ℝ] p266S →ₗ[ℝ] p266S} (hB : IsPoissonBracket 4 p266E B)
    (f : p266S) : B f f = 0 := by
  have h := hB.antisymm f f
  ext x
  have hx : B f f x = - B f f x := by
    conv_lhs => rw [h]
    rfl
  show B f f x = 0
  linarith

/-- A smooth function all of whose four partial derivatives vanish is constant. -/
theorem p266_const (f : p266S) (h : ∀ i : Fin 4, p266D i f = 0) (x : p266E) : f x = f 0 := by
  refine is_const_of_fderiv_eq_zero (p266_diff f) (fun y => ?_) x 0
  refine ContinuousLinearMap.coe_injective ?_
  refine (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext (fun i => ?_)
  have hi : fderiv ℝ (f : p266E → ℝ) y (EuclideanSpace.single i (1 : ℝ)) = 0 := by
    have := congrArg (fun g : p266S => g y) (h i)
    exact this
  simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.toLinearMap_zero, LinearMap.zero_apply]
    using hi

/-- The core: no fixed `H₀` and family of Poisson brackets `B t` reproduce the Hamiltonian
vector fields of `H(·, t)` for the standard bracket. -/
theorem p266_contra (H₀ : p266S) (B : ℝ → p266S →ₗ[ℝ] p266S →ₗ[ℝ] p266S)
    (hB : ∀ t, IsPoissonBracket 4 p266E (B t))
    (h3 : ∀ (t : ℝ) (Ht : p266S),
      (∀ x : p266E, Ht x = x 0 + t * x 1 + t ^ 2 * x 2 + t ^ 3 * x 3) →
        ∀ f : p266S, p266B Ht f = B t H₀ f) : False := by
  have key : ∀ (t : ℝ) (x : p266E),
      p266D 1 H₀ x - t * p266D 0 H₀ x + t ^ 2 * p266D 3 H₀ x - t ^ 3 * p266D 2 H₀ x = 0 := by
    intro t x
    have h := h3 t (p266z 0 + t • p266z 1 + t ^ 2 • p266z 2 + t ^ 3 • p266z 3) (fun y => by
      simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
        p266z_apply, smul_eq_mul]) H₀
    rw [p266_bracket_self (hB t)] at h
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, p266B_z0, p266B_z1,
      p266B_z2, p266B_z3] at h
    have hx := congrArg (fun g : p266S => g x) h
    simp only [smul_neg, ContMDiffMap.coe_add, ContMDiffMap.coe_neg, ContMDiffMap.coe_smul,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ContMDiffMap.coe_zero,
      Pi.zero_apply] at hx
    linarith
  have hall : ∀ x : p266E, p266D 0 H₀ x = 0 ∧ p266D 1 H₀ x = 0 ∧ p266D 2 H₀ x = 0
      ∧ p266D 3 H₀ x = 0 := by
    intro x
    have k0 := key 0 x
    have k1 := key 1 x
    have k2 := key (-1) x
    have k3 := key 2 x
    norm_num at k0 k1 k2 k3
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hD : ∀ i : Fin 4, p266D i H₀ = 0 := by
    intro i
    ext x
    fin_cases i
    · exact (hall x).1
    · exact (hall x).2.1
    · exact (hall x).2.2.1
    · exact (hall x).2.2.2
  have hconst := p266_const H₀ hD
  obtain ⟨c, hc⟩ : ∃ c : ℝ, H₀ = c • (1 : p266S) := by
    refine ⟨H₀ 0, ?_⟩
    ext x
    rw [hconst x]
    simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_one, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one]
  have h0 := h3 0 (p266z 0) (fun y => by rw [p266z_apply]; ring) (p266z 1)
  rw [p266B_z0, p266D_z, if_pos rfl, hc, map_smul, LinearMap.smul_apply, (hB 0).antisymm,
    p266_bracket_one (hB 0), neg_zero, smul_zero] at h0
  have h1 := congrArg (fun g : p266S => g 0) h0
  simp only [ContMDiffMap.coe_one, Pi.one_apply, ContMDiffMap.coe_zero, Pi.zero_apply,
    one_ne_zero] at h1

end Mo427457Changed

open scoped ContDiff Manifold in
open OMA.S_mo_427457 Mo427457Changed in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427457.main) := by
  intro hmain
  obtain ⟨H₀, B, hB, -, h3⟩ := hmain 4 (by norm_num) p266E p266B p266B_poisson
    (fun p : p266E × ℝ => p.1 0 + p.2 * p.1 1 + p.2 ^ 2 * p.1 2 + p.2 ^ 3 * p.1 3) p266_H_smooth
  exact p266_contra H₀ B hB h3
