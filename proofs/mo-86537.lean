import OMAStatements.S_mo_86537

import Mathlib

/-!
# mo-86537: dual description of the closure

A matrix M of rank at most n₁ factors as M = Y·Bᵀ with B of size n₀ × n₁, and tr(Mᵀ v) = tr(Yᵀ (v B)).
If v is in the closure, v B = w B for some w in W, so M ⟂ W gives M ⟂ v. Conversely, if v B is not in W·B,
a linear functional separates them; every functional on n × n₁ matrices is a trace pairing with some Y, and
M = Y·Bᵀ has rank at most n₁, is orthogonal to W and not to v.
-/

namespace Mo86537Corrected
open OMA.S_mo_86537

-- MODULE 1: padding matrix with a right inverse
theorem p527_pad (K : Type*) [Field K] (r m : ℕ) (h : r ≤ m) :
    ∃ P : Matrix (Fin r) (Fin m) K, P * P.transpose = 1 := by
  refine ⟨Matrix.of (fun k l => if l = Fin.castLE h k then (1 : K) else 0), ?_⟩
  ext k k'
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hk : k = k'
  · rw [if_pos hk, if_pos (by rw [hk])]
  · rw [if_neg hk, if_neg (fun e => hk (Fin.castLE_inj.1 e))]

-- MODULE 2: rank factorisation
theorem p527_factor {K : Type*} [Field K] {n n₀ : ℕ} (n₁ : ℕ) (M : Matrix (Fin n) (Fin n₀) K)
    (h : M.rank ≤ n₁) :
    ∃ (Y : Matrix (Fin n) (Fin n₁) K) (B : Matrix (Fin n₀) (Fin n₁) K), M = Y * B.transpose := by
  have hr : M.rank = Module.finrank K (Submodule.span K (Set.range M.col)) := by
    unfold Matrix.rank
    rw [Matrix.range_mulVecLin]
  have hle : Module.finrank K (Submodule.span K (Set.range M.col)) ≤ n₁ := by
    rw [← hr]
    exact h
  obtain ⟨f, -, hf, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range M.col)
  have hc : ∀ j, ∃ c : Fin (Module.finrank K (Submodule.span K (Set.range M.col))) → K,
      ∑ k, c k • f k = M.col j := by
    intro j
    have hmem : M.col j ∈ Submodule.span K (Set.range f) := by
      rw [hf]
      exact Submodule.subset_span ⟨j, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun K).1 hmem
  choose c hc using hc
  obtain ⟨P, hP⟩ := p527_pad K _ n₁ hle
  refine ⟨Matrix.of (fun i k => f k i) * P, Matrix.of (fun j k => c j k) * P, ?_⟩
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P, hP, Matrix.one_mul]
  ext i j
  rw [Matrix.mul_apply]
  have h1 := congrFun (hc j) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : M.col j i = M i j := rfl
  rw [← h2, ← h1]
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

-- MODULE 3: every linear functional on matrices is a trace pairing
theorem p527_functional {K : Type*} [Field K] {n n₁ : ℕ} (φ : Matrix (Fin n) (Fin n₁) K →ₗ[K] K) :
    ∃ Y : Matrix (Fin n) (Fin n₁) K, ∀ Z, φ Z = (Y.transpose * Z).trace := by
  refine ⟨Matrix.of (fun i k => φ (Matrix.single i k 1)), fun Z => ?_⟩
  conv_lhs => rw [Matrix.matrix_eq_sum_single Z]
  simp only [map_sum]
  rw [Finset.sum_comm]
  unfold Matrix.trace
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have e : Matrix.single i k (Z i k) = Z i k • Matrix.single i k (1 : K) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [e, map_smul, smul_eq_mul, Matrix.transpose_apply, Matrix.of_apply, mul_comm]

-- MODULE 4: the two inclusions and the degenerate cases
theorem p527_tr {K : Type*} [Field K] {n n₀ n₁ : ℕ} (Y : Matrix (Fin n) (Fin n₁) K)
    (B : Matrix (Fin n₀) (Fin n₁) K) (x : Matrix (Fin n) (Fin n₀) K) :
    ((Y * B.transpose).transpose * x).trace = (Y.transpose * (x * B)).trace := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    Matrix.trace_mul_comm B (Y.transpose * x), Matrix.mul_assoc]

theorem p527_sub {K : Type*} [Field K] {n n₀ : ℕ} (n₁ : ℕ)
    (W : Submodule K (Matrix (Fin n) (Fin n₀) K)) (v : Matrix (Fin n) (Fin n₀) K)
    (hv : v ∈ OMA.S_mo_86537.closure n₁ W) (M : Matrix (Fin n) (Fin n₀) K) (hM : M.rank ≤ n₁)
    (hW : ∀ w ∈ W, (M.transpose * w).trace = 0) : (M.transpose * v).trace = 0 := by
  obtain ⟨Y, B, rfl⟩ := p527_factor n₁ M hM
  obtain ⟨w, hw, e⟩ := hv B
  rw [p527_tr, e, ← p527_tr]
  exact hW w hw

theorem p527_sup {K : Type*} [Field K] {n n₀ : ℕ} (n₁ : ℕ)
    (W : Submodule K (Matrix (Fin n) (Fin n₀) K)) (v : Matrix (Fin n) (Fin n₀) K)
    (hv : ∀ M : Matrix (Fin n) (Fin n₀) K, M.rank ≤ n₁ →
      (∀ w ∈ W, (M.transpose * w).trace = 0) → (M.transpose * v).trace = 0) :
    v ∈ OMA.S_mo_86537.closure n₁ W := by
  show ∀ B : Matrix (Fin n₀) (Fin n₁) K, ∃ w ∈ W, v * B = w * B
  intro B
  by_contra hne
  let g : Matrix (Fin n) (Fin n₀) K →ₗ[K] Matrix (Fin n) (Fin n₁) K :=
    { toFun := fun x => x * B
      map_add' := fun x y => Matrix.add_mul x y B
      map_smul' := fun c x => Matrix.smul_mul c x B }
  have hnot : g v ∉ Submodule.map g W := by
    intro hm
    obtain ⟨w, hw, e⟩ := Submodule.mem_map.1 hm
    exact hne ⟨w, hw, e.symm⟩
  obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
  obtain ⟨Y, hY⟩ := p527_functional φ
  apply hφ
  have hrk : (Y * B.transpose).rank ≤ n₁ :=
    (Matrix.rank_mul_le_left Y B.transpose).trans (Matrix.rank_le_width Y)
  have hperp : ∀ w ∈ W, ((Y * B.transpose).transpose * w).trace = 0 := by
    intro w hw
    rw [p527_tr, ← hY]
    exact LinearMap.mem_ker.1 (hker (Submodule.mem_map_of_mem hw))
  have h1 := hv (Y * B.transpose) hrk hperp
  rw [p527_tr, ← hY] at h1
  exact h1

theorem p527_c1 {K : Type*} [Field K] {n n₀ : ℕ} (n₁ : ℕ)
    (W : Submodule K (Matrix (Fin n) (Fin n₀) K)) (h : n₀ ≤ n₁) :
    OMA.S_mo_86537.closure n₁ W = (W : Set (Matrix (Fin n) (Fin n₀) K)) := by
  obtain ⟨P, hP⟩ := p527_pad K n₀ n₁ h
  ext v
  constructor
  · intro hv
    obtain ⟨w, hw, e⟩ := hv P
    have e2 : v * P * P.transpose = w * P * P.transpose := by rw [e]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hP, Matrix.mul_one, Matrix.mul_one] at e2
    rw [e2]
    exact hw
  · exact fun hv B => ⟨v, hv, rfl⟩

theorem p527_c2 {K : Type*} [Field K] {n n₀ : ℕ} (n₁ : ℕ)
    (W : Submodule K (Matrix (Fin n) (Fin n₀) K)) (h : n₁ = 0) :
    OMA.S_mo_86537.closure n₁ W = Set.univ := by
  subst h
  ext v
  refine ⟨fun _ => Set.mem_univ v, fun _ B => ⟨0, W.zero_mem, ?_⟩⟩
  ext i j
  exact j.elim0

end Mo86537Corrected

open OMA.S_mo_86537 Mo86537Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_86537.main := by
  intro K _ n n₀ n₁ W
  refine ⟨⟨fun h => p527_c1 n₁ W h, fun h => p527_c2 n₁ W h⟩, ?_⟩
  ext v
  exact ⟨fun hv M hM hW => p527_sub n₁ W v hv M hM hW, fun hv => p527_sup n₁ W v hv⟩
