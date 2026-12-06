import OMAStatements.S_mo_445970

import Mathlib

/-!
# MathOverflow 445970: one common unitary on the right

Polarisation gives A i * (A j)ᴴ = B i * (B j)ᴴ; the map Σ B iᴴ w i ↦ Σ A iᴴ w i is then a linear isometry on a
subspace, which extends to a unitary of ℂ^d.
-/

namespace MO445970Corrected
open OMA.S_mo_445970 Matrix

noncomputable def p16T {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*}
    [Fintype ι] (a : ι → E →ₗ[ℂ] E) : (ι → E) →ₗ[ℂ] E :=
  ∑ i, (a i).comp (LinearMap.proj i)

lemma p16T_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*}
    [Fintype ι] (a : ι → E →ₗ[ℂ] E) (w : ι → E) : p16T a w = ∑ i, a i (w i) := by
  simp [p16T]

lemma p16T_single {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a : ι → E →ₗ[ℂ] E) (i : ι) (v : E) :
    p16T a (Pi.single i v) = a i v := by
  rw [p16T_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

lemma p16T_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*}
    [Fintype ι] (a b : ι → E →ₗ[ℂ] E)
    (h : ∀ i j u v, inner ℂ (a i u) (a j v) = inner ℂ (b i u) (b j v)) (w w' : ι → E) :
    inner ℂ (p16T a w) (p16T a w') = inner ℂ (p16T b w) (p16T b w') := by
  simp only [p16T_apply, sum_inner, inner_sum, h]

lemma p16_exists {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {ι : Type*} [Fintype ι] (a b : ι → E →ₗ[ℂ] E)
    (h : ∀ i j u v, inner ℂ (a i u) (a j v) = inner ℂ (b i u) (b j v)) :
    ∃ L : E →ₗᵢ[ℂ] E, ∀ i v, L (b i v) = a i v := by
  classical
  have hker : LinearMap.ker (p16T b) ≤ LinearMap.ker (p16T a) := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    have h0 := p16T_inner a b h w w
    rw [hw, inner_zero_left] at h0
    exact inner_self_eq_zero.mp h0
  let f : LinearMap.range (p16T b) →ₗ[ℂ] E :=
    ((LinearMap.ker (p16T b)).liftQ (p16T a) hker).comp
      (p16T b).quotKerEquivRange.symm.toLinearMap
  have hf : ∀ w, f ⟨p16T b w, LinearMap.mem_range_self _ w⟩ = p16T a w := by
    intro w
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  let L0 : LinearMap.range (p16T b) →ₗᵢ[ℂ] E := f.isometryOfInner (by
    rintro ⟨x, w, rfl⟩ ⟨y, w', rfl⟩
    rw [hf, hf, p16T_inner a b h]
    rfl)
  refine ⟨L0.extend, fun i v => ?_⟩
  have h1 := L0.extend_apply ⟨p16T b (Pi.single i v), LinearMap.mem_range_self _ _⟩
  have h2 : L0 ⟨p16T b (Pi.single i v), LinearMap.mem_range_self _ _⟩
      = p16T a (Pi.single i v) := hf _
  rw [h2] at h1
  simpa only [p16T_single] using h1

lemma p16_gram {n d : ℕ} (A B : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ x : Fin n → ℂ, (∑ i, x i • A i) * (∑ i, x i • A i)ᴴ =
      (∑ i, x i • B i) * (∑ i, x i • B i)ᴴ) (i j : Fin n) :
    A i * (A j)ᴴ = B i * (B j)ᴴ := by
  have hs : ∀ c : ℂ, (A i + c • A j) * (A i + c • A j)ᴴ =
      (B i + c • B j) * (B i + c • B j)ᴴ := by
    intro c
    have h0 := h (Pi.single i 1 + Pi.single j c)
    simpa [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul] using h0
  have hd : ∀ k : Fin n, A k * (A k)ᴴ = B k * (B k)ᴴ := by
    intro k
    have h0 := h (Pi.single k 1)
    simpa [Pi.single_apply, ite_smul] using h0
  have h1 := hs 1
  have hI := hs Complex.I
  simp only [conjTranspose_add, conjTranspose_smul, mul_add, add_mul, Matrix.smul_mul,
    Matrix.mul_smul, one_smul, smul_smul, Complex.star_def, Complex.conj_I, hd] at h1 hI
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ext r s
  have e1 := congrFun (congrFun h1 r) s
  have eI := congrFun (congrFun hI r) s
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e1 eI
  linear_combination (1 / 2) * e1 + (Complex.I / 2) * eI +
    (((A i * (A j)ᴴ) r s - (B i * (B j)ᴴ) r s) - ((A j * (A i)ᴴ) r s - (B j * (B i)ᴴ) r s)) / 2 * hI2

end MO445970Corrected

open OMA.S_mo_445970 MO445970Corrected Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_445970.main := by
  intro n d A B h
  have hg := p16_gram A B h
  obtain ⟨L, hL⟩ := p16_exists (fun i => toEuclideanLin (A i)ᴴ) (fun i => toEuclideanLin (B i)ᴴ) (by
    intro i j u v
    simp only [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    simp only [← toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.comp_apply,
      ← toLpLin_mul_same, hg])
  obtain ⟨M, hM⟩ := (toEuclideanLin (𝕜 := ℂ) (m := Fin d) (n := Fin d)).surjective L.toLinearMap
  have hMB : ∀ i, M * (B i)ᴴ = (A i)ᴴ := by
    intro i
    apply (toEuclideanLin (𝕜 := ℂ) (m := Fin d) (n := Fin d)).injective
    rw [toLpLin_mul_same, hM]
    ext1 v
    exact hL i v
  have hU : Mᴴ * M = 1 := by
    apply (toEuclideanLin (𝕜 := ℂ) (m := Fin d) (n := Fin d)).injective
    rw [toLpLin_mul_same, toEuclideanLin_conjTranspose_eq_adjoint, hM, toLpLin_one]
    refine LinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    exact L.inner_map_map u v
  refine ⟨Mᴴ, ?_, fun i => ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact hU
  · have h2 := congrArg conjTranspose (hMB i)
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at h2
    exact h2.symm

