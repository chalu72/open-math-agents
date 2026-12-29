import OMAStatements.S_mo_92098

import Mathlib

/-!
# mo-92098: Hessian determinant of a radial function, and the size-two radial part of det(∂/∂x_ij)

First part: the Hessian of f(|y|²) is 4f''(r)·x xᵀ + 2f'(r)·I, and det(a·x xᵀ + c·I) = c^(n-1)(a|x|² + c).
Second part: F is constant along the rotation orbit θ ↦ R(θ)·diag(x₁, x₂)·R(θ)ᵀ; differentiating twice at θ = 0
gives (x₁ - x₂)²·F_zz - 2(x₁ - x₂)·F_a + 2(x₁ - x₂)·F_b = 0, i.e. (1/4)·F_zz = (f₁ - f₂)/(2(x₁ - x₂)).
-/

namespace Mo92098Corrected
open OMA.S_mo_92098

theorem p528_det (n : ℕ) (hn : 1 ≤ n) (x : Fin n → ℝ) (a c : ℝ) :
    Matrix.det (Matrix.of fun i j : Fin n =>
        a * (x i * x j) + c * (1 : Matrix (Fin n) (Fin n) ℝ) i j) =
      c ^ (n - 1) * (a * ∑ i, x i ^ 2 + c) := by
  by_cases hc : c = 0
  · subst hc
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · obtain rfl : n = 1 := by omega
      rw [Matrix.det_unique, Matrix.of_apply]
      simp only [Fin.default_eq_zero, Fin.sum_univ_one, Nat.sub_self, pow_zero]
      ring
    · have hnt : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr h2
      have e : (Matrix.of fun i j : Fin n =>
          a * (x i * x j) + 0 * (1 : Matrix (Fin n) (Fin n) ℝ) i j) = a • Matrix.vecMulVec x x := by
        refine Matrix.ext fun i j => ?_
        simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
        ring
      rw [e, Matrix.det_smul, Matrix.det_vecMulVec, zero_pow (by omega), mul_zero, zero_mul]
  · have e : (Matrix.of fun i j : Fin n =>
        a * (x i * x j) + c * (1 : Matrix (Fin n) (Fin n) ℝ) i j) =
        c • ((1 : Matrix (Fin n) (Fin n) ℝ) +
          Matrix.replicateCol Unit ((a / c) • x) * Matrix.replicateRow Unit x) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Finset.univ_unique,
        Finset.sum_singleton, Matrix.replicateCol_apply, Matrix.replicateRow_apply, Pi.smul_apply,
        smul_eq_mul]
      field_simp
      ring
    have hp : c ^ n = c ^ (n - 1) * c := by
      rw [← pow_succ]
      congr 1
      omega
    have hs : ∑ i, x i * (a / c * x i) = a / c * ∑ i, x i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [e, Matrix.det_smul, Fintype.card_fin, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [hs, hp]
    field_simp
    ring

theorem p528_sq (n : ℕ) (y : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ => ∑ i, y i ^ 2)
      (∑ i, (2 * y i) • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) y := by
  apply HasFDerivAt.fun_sum
  intro i _
  show HasFDerivAt (fun y : Fin n → ℝ => y i ^ 2)
    ((2 * y i) • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) y
  have h := (hasFDerivAt_apply (𝕜 := ℝ) i y).mul (hasFDerivAt_apply (𝕜 := ℝ) i y)
  have e : (fun y : Fin n → ℝ => y i ^ 2) = fun y => y i * y i := funext fun y => pow_two (y i)
  rw [e, two_mul, add_smul]
  exact h

theorem p528_sq_single (n : ℕ) (y : Fin n → ℝ) (i : Fin n) :
    (∑ k, (2 * y k) • (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)) (Pi.single i 1) =
      2 * y i := by
  have hadd : ∀ (g h : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ), (g + h) v = g v + h v :=
    fun _ _ _ => rfl
  have hsmul : ∀ (c : ℝ) (g : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ), (c • g) v = c * g v :=
    fun _ _ _ => rfl
  have key : ∀ s : Finset (Fin n),
      (∑ k ∈ s, (2 * y k) • (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)) (Pi.single i 1) =
        ∑ k ∈ s, (2 * y k) * (Pi.single i (1 : ℝ) : Fin n → ℝ) k := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, hsmul, ih,
        ContinuousLinearMap.proj_apply]
  rw [key, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, mul_one]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem p528_hess (n : ℕ) (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (x : Fin n → ℝ) :
    hessian (fun y => f (∑ i, y i ^ 2)) x = fun i j =>
      4 * deriv (deriv f) (∑ i, x i ^ 2) * (x i * x j) +
        2 * deriv f (∑ i, x i ^ 2) * (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  have hadd : ∀ (g h : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ), (g + h) v = g v + h v :=
    fun _ _ _ => rfl
  have hsmul : ∀ (c : ℝ) (g : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ), (c • g) v = c * g v :=
    fun _ _ _ => rfl
  funext i j
  have h1 : (fun y : Fin n → ℝ => fderiv ℝ (fun y : Fin n → ℝ => f (∑ i, y i ^ 2)) y
      (Pi.single j 1)) = fun y => deriv f (∑ i, y i ^ 2) * (2 * y j) := by
    funext y
    have e : fderiv ℝ (fun y : Fin n → ℝ => f (∑ i, y i ^ 2)) y =
        deriv f (∑ i, y i ^ 2) • ∑ i, (2 * y i) • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) :=
      ((hf _).hasDerivAt.comp_hasFDerivAt y (p528_sq n y)).fderiv
    rw [e, hsmul, p528_sq_single]
  have h2 : HasFDerivAt (fun y : Fin n → ℝ => deriv f (∑ i, y i ^ 2) * (2 * y j))
      (deriv f (∑ i, x i ^ 2) • ((2 : ℝ) • (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)) +
        (2 * x j) • (deriv (deriv f) (∑ i, x i ^ 2) •
          ∑ i, (2 * x i) • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) x :=
    ((hf' _).hasDerivAt.comp_hasFDerivAt x (p528_sq n x)).mul
      ((hasFDerivAt_apply (𝕜 := ℝ) j x).const_mul 2)
  show fderiv ℝ (fun y : Fin n → ℝ => fderiv ℝ (fun y : Fin n → ℝ => f (∑ i, y i ^ 2)) y
      (Pi.single j 1)) x (Pi.single i 1) = _
  rw [h1, h2.fderiv, hadd, hsmul, hsmul, hsmul, hsmul, p528_sq_single,
    ContinuousLinearMap.proj_apply]
  by_cases hij : i = j
  · subst hij
    rw [Pi.single_eq_same, Matrix.one_apply_eq]
    ring
  · rw [Pi.single_eq_of_ne (Ne.symm hij), Matrix.one_apply_ne hij]
    ring

theorem p528_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : E → ℝ)
    (hG : Differentiable ℝ G) (p : E) (hG2 : DifferentiableAt ℝ (fderiv ℝ G) p)
    (γ γ' : ℝ → E) (γ'' : E) (h1 : ∀ θ, HasDerivAt γ (γ' θ) θ) (h2 : HasDerivAt γ' γ'' 0)
    (h0 : γ 0 = p) (hc : ∀ θ, G (γ θ) = G p) :
    fderiv ℝ (fderiv ℝ G) p (γ' 0) (γ' 0) + fderiv ℝ G p γ'' = 0 := by
  have hz : ∀ θ, fderiv ℝ G (γ θ) (γ' θ) = 0 := by
    intro θ
    have a := (hG (γ θ)).hasFDerivAt.comp_hasDerivAt θ (h1 θ)
    have b : HasDerivAt (G ∘ γ) 0 θ := by
      have e : G ∘ γ = fun _ => G p := funext hc
      rw [e]
      exact hasDerivAt_const θ (G p)
    exact a.unique b
  have hG2' : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) p) (γ 0) := by
    rw [h0]
    exact hG2.hasFDerivAt
  have hc1 : HasDerivAt (fun θ => fderiv ℝ G (γ θ)) (fderiv ℝ (fderiv ℝ G) p (γ' 0)) 0 :=
    hG2'.comp_hasDerivAt 0 (h1 0)
  have hc2 : HasDerivAt (fun θ => fderiv ℝ G (γ θ) (γ' θ))
      (fderiv ℝ (fderiv ℝ G) p (γ' 0) (γ' 0) + fderiv ℝ G (γ 0) γ'') 0 := hc1.clm_apply h2
  have hc3 : HasDerivAt (fun θ => fderiv ℝ G (γ θ) (γ' θ)) 0 0 := by
    rw [funext hz]
    exact hasDerivAt_const 0 0
  have h := hc2.unique hc3
  rw [h0] at h
  exact h

theorem p528_line1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : E → ℝ) (p v : E)
    (hG : DifferentiableAt ℝ G p) (l : ℝ → E) (t0 : ℝ) (hl : HasDerivAt l v t0) (h0 : l t0 = p) :
    deriv (fun t => G (l t)) t0 = fderiv ℝ G p v := by
  have h : HasFDerivAt G (fderiv ℝ G p) (l t0) := by
    rw [h0]
    exact hG.hasFDerivAt
  exact (h.comp_hasDerivAt t0 hl).deriv

theorem p528_line2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : E → ℝ)
    (hG : Differentiable ℝ G) (p v : E) (hG2 : DifferentiableAt ℝ (fderiv ℝ G) p) (l : ℝ → E)
    (t0 : ℝ) (hl : ∀ t, HasDerivAt l v t) (h0 : l t0 = p) :
    deriv (deriv (fun t => G (l t))) t0 = fderiv ℝ (fderiv ℝ G) p v v := by
  have e : deriv (fun t => G (l t)) = fun t => fderiv ℝ G (l t) v :=
    funext fun t => ((hG (l t)).hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  have h : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) p) (l t0) := by
    rw [h0]
    exact hG2.hasFDerivAt
  have h3 : HasDerivAt (fun t => fderiv ℝ G (l t) v)
      (fderiv ℝ (fderiv ℝ G) p v v + fderiv ℝ G (l t0) 0) t0 :=
    (h.comp_hasDerivAt t0 (hl t0)).clm_apply (hasDerivAt_const t0 v)
  rw [e, h3.deriv, map_zero, add_zero]

theorem p528_rot (F : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
    (hF : ∀ g M : Matrix (Fin 2) (Fin 2) ℝ, g * g.transpose = 1 → M.transpose = M →
      F (g * M * g.transpose) = F M) (x₁ x₂ θ : ℝ) :
    F !![x₁ * (Real.cos θ * Real.cos θ) + x₂ * (Real.sin θ * Real.sin θ),
          (x₁ - x₂) * (Real.sin θ * Real.cos θ);
        (x₁ - x₂) * (Real.sin θ * Real.cos θ),
          x₁ * (Real.sin θ * Real.sin θ) + x₂ * (Real.cos θ * Real.cos θ)] =
      F !![x₁, 0; 0, x₂] := by
  have key : ∀ a b c d a' b' c' d' : ℝ, a = a' → b = b' → c = c' → d = d' →
      !![a, b; c, d] = !![a', b'; c', d'] := by
    intro a b c d a' b' c' d' h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  have hT : ∀ a b c d : ℝ, Matrix.transpose !![a, b; c, d] = !![a, c; b, d] := by
    intro a b c d
    exact Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
  have hcs := Real.cos_sq_add_sin_sq θ
  have hO : !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] *
      Matrix.transpose !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] = 1 := by
    rw [hT, Matrix.mul_fin_two, Matrix.one_fin_two]
    exact key _ _ _ _ _ _ _ _ (by linear_combination hcs) (by ring) (by ring)
      (by linear_combination hcs)
  have hS : Matrix.transpose (!![x₁, 0; 0, x₂] : Matrix (Fin 2) (Fin 2) ℝ) = !![x₁, 0; 0, x₂] :=
    hT x₁ 0 0 x₂
  have h := hF _ _ hO hS
  rw [hT, Matrix.mul_fin_two, Matrix.mul_fin_two] at h
  rw [← h]
  congr 1
  exact key _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring)

theorem p528_gam1 (x₁ x₂ θ : ℝ) :
    HasDerivAt (fun θ : ℝ => (x₁ * (Real.cos θ * Real.cos θ) + x₂ * (Real.sin θ * Real.sin θ),
        x₁ * (Real.sin θ * Real.sin θ) + x₂ * (Real.cos θ * Real.cos θ),
        (x₁ - x₂) * (Real.sin θ * Real.cos θ)))
      ((x₂ - x₁) * (2 * (Real.sin θ * Real.cos θ)), (x₁ - x₂) * (2 * (Real.sin θ * Real.cos θ)),
        (x₁ - x₂) * (Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ)) θ := by
  have hc := Real.hasDerivAt_cos θ
  have hs := Real.hasDerivAt_sin θ
  have hcc : HasDerivAt (fun θ : ℝ => Real.cos θ * Real.cos θ)
      (-(2 * (Real.sin θ * Real.cos θ))) θ := (hc.mul hc).congr_deriv (by ring)
  have hss : HasDerivAt (fun θ : ℝ => Real.sin θ * Real.sin θ)
      (2 * (Real.sin θ * Real.cos θ)) θ := (hs.mul hs).congr_deriv (by ring)
  have hsc : HasDerivAt (fun θ : ℝ => Real.sin θ * Real.cos θ)
      (Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ) θ := (hs.mul hc).congr_deriv (by ring)
  exact (((hcc.const_mul x₁).add (hss.const_mul x₂)).congr_deriv (by ring)).prodMk
    ((((hss.const_mul x₁).add (hcc.const_mul x₂)).congr_deriv (by ring)).prodMk
      (hsc.const_mul (x₁ - x₂)))

theorem p528_gam2 (x₁ x₂ : ℝ) :
    HasDerivAt (fun θ : ℝ => ((x₂ - x₁) * (2 * (Real.sin θ * Real.cos θ)),
        (x₁ - x₂) * (2 * (Real.sin θ * Real.cos θ)),
        (x₁ - x₂) * (Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ)))
      (-(2 * (x₁ - x₂)), 2 * (x₁ - x₂), (0 : ℝ)) 0 := by
  have hc := Real.hasDerivAt_cos 0
  have hs := Real.hasDerivAt_sin 0
  have hcc : HasDerivAt (fun θ : ℝ => Real.cos θ * Real.cos θ) 0 0 :=
    (hc.mul hc).congr_deriv (by rw [Real.sin_zero, Real.cos_zero]; ring)
  have hss : HasDerivAt (fun θ : ℝ => Real.sin θ * Real.sin θ) 0 0 :=
    (hs.mul hs).congr_deriv (by rw [Real.sin_zero, Real.cos_zero]; ring)
  have hsc : HasDerivAt (fun θ : ℝ => Real.sin θ * Real.cos θ) 1 0 :=
    (hs.mul hc).congr_deriv (by rw [Real.sin_zero, Real.cos_zero]; ring)
  exact (((hsc.const_mul 2).const_mul (x₂ - x₁)).congr_deriv (by ring)).prodMk
    ((((hsc.const_mul 2).const_mul (x₁ - x₂)).congr_deriv (by ring)).prodMk
      (((hcc.sub hss).const_mul (x₁ - x₂)).congr_deriv (by ring)))

theorem p528_core (G : ℝ × ℝ × ℝ → ℝ) (hG : Differentiable ℝ G) (x₁ x₂ : ℝ)
    (hG2 : DifferentiableAt ℝ (fderiv ℝ G) (x₁, x₂, 0)) (hx : x₁ ≠ x₂)
    (hinv : ∀ θ : ℝ, G (x₁ * (Real.cos θ * Real.cos θ) + x₂ * (Real.sin θ * Real.sin θ),
        x₁ * (Real.sin θ * Real.sin θ) + x₂ * (Real.cos θ * Real.cos θ),
        (x₁ - x₂) * (Real.sin θ * Real.cos θ)) = G (x₁, x₂, 0)) :
    (1 / 4) * deriv (deriv (fun z => G (x₁, x₂, z))) 0 =
      (deriv (fun a => G (a, x₂, 0)) x₁ - deriv (fun b => G (x₁, b, 0)) x₂) / (2 * (x₁ - x₂)) := by
  have hγ0 : (fun θ : ℝ => (x₁ * (Real.cos θ * Real.cos θ) + x₂ * (Real.sin θ * Real.sin θ),
        x₁ * (Real.sin θ * Real.sin θ) + x₂ * (Real.cos θ * Real.cos θ),
        (x₁ - x₂) * (Real.sin θ * Real.cos θ))) 0 = (x₁, x₂, (0 : ℝ)) := by
    simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, zero_add]
  have k := p528_second G hG (x₁, x₂, 0) hG2 _ _ _ (p528_gam1 x₁ x₂) (p528_gam2 x₁ x₂) hγ0 hinv
  have e1 : ((x₂ - x₁) * (2 * (Real.sin 0 * Real.cos 0)),
        (x₁ - x₂) * (2 * (Real.sin 0 * Real.cos 0)),
        (x₁ - x₂) * (Real.cos 0 * Real.cos 0 - Real.sin 0 * Real.sin 0)) =
      (x₁ - x₂) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    simp only [Real.cos_zero, Real.sin_zero, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
      sub_zero]
  have e2 : (-(2 * (x₁ - x₂)), 2 * (x₁ - x₂), (0 : ℝ)) =
      (-(2 * (x₁ - x₂))) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        (2 * (x₁ - x₂)) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  have hsm : ∀ (c : ℝ) (g : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ × ℝ), (c • g) v = c * g v :=
    fun _ _ _ => rfl
  rw [e1, e2] at k
  simp only [map_smul, map_add, hsm, smul_eq_mul] at k
  have ha : deriv (fun a => G (a, x₂, 0)) x₁ =
      fderiv ℝ G (x₁, x₂, 0) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) :=
    p528_line1 G (x₁, x₂, 0) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) (hG _) (fun t => (t, x₂, (0 : ℝ))) x₁
      ((hasDerivAt_id' x₁).prodMk ((hasDerivAt_const x₁ x₂).prodMk (hasDerivAt_const x₁ (0 : ℝ))))
      rfl
  have hb : deriv (fun b => G (x₁, b, 0)) x₂ =
      fderiv ℝ G (x₁, x₂, 0) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) :=
    p528_line1 G (x₁, x₂, 0) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) (hG _) (fun t => (x₁, t, (0 : ℝ))) x₂
      ((hasDerivAt_const x₂ x₁).prodMk ((hasDerivAt_id' x₂).prodMk (hasDerivAt_const x₂ (0 : ℝ))))
      rfl
  have hz : deriv (deriv (fun z => G (x₁, x₂, z))) 0 =
      fderiv ℝ (fderiv ℝ G) (x₁, x₂, 0) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :=
    p528_line2 G hG (x₁, x₂, 0) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) hG2 (fun t => (x₁, x₂, t)) 0
      (fun t => (hasDerivAt_const t x₁).prodMk ((hasDerivAt_const t x₂).prodMk (hasDerivAt_id' t)))
      rfl
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  rw [ha, hb, hz, eq_div_iff (mul_ne_zero two_ne_zero hd)]
  apply mul_left_cancel₀ hd
  linear_combination (1 / 2) * k

end Mo92098Corrected

open OMA.S_mo_92098 Mo92098Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_92098.main := by
  refine ⟨?_, ?_⟩
  · intro n hn f hf hf' x
    rw [p528_hess n f hf hf' x]
    exact p528_det n hn x (4 * deriv (deriv f) (∑ i, x i ^ 2)) (2 * deriv f (∑ i, x i ^ 2))
  · intro F hF hG hG2 x₁ x₂ hx f
    have h : (1 / 4) * deriv (deriv (fun z => F !![x₁, z; z, x₂])) 0 =
        (deriv (fun a => F !![a, 0; 0, x₂]) x₁ - deriv (fun b => F !![x₁, 0; 0, b]) x₂) /
          (2 * (x₁ - x₂)) :=
      p528_core (fun p : ℝ × ℝ × ℝ => F !![p.1, p.2.2; p.2.2, p.2.1]) hG x₁ x₂ (hG2 _) hx
        (fun θ => p528_rot F hF x₁ x₂ θ)
    have g : deriv (fun a => deriv (fun b => F !![a, 0; 0, b]) x₂) x₁
            - (1 / 4) * deriv (deriv (fun z => F !![x₁, z; z, x₂])) 0 =
          deriv (fun a => deriv (fun b => F !![a, 0; 0, b]) x₂) x₁
            - (deriv (fun a => F !![a, 0; 0, x₂]) x₁ - deriv (fun b => F !![x₁, 0; 0, b]) x₂) /
              (2 * (x₁ - x₂)) := by
      rw [h]
    exact g
