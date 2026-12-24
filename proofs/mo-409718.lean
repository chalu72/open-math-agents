import OMAStatements.S_mo_409718

import Mathlib

/-!
# MO 409718 in the star model, with K compact and A_n(K) ⊆ W(X): no counterexample

For every K ⊆ starWasserstein the truncations to the first n coordinates are linear maps of finite rank, they map
starWasserstein into itself (coordinates stay nonnegative, the sum does not increase) and they converge to the
identity pointwise in ℓ¹. So the inner negation fails for every K, and the changed statement is false.
-/

namespace Mo409718Changed
open OMA.S_mo_409718 OMA.S_mo_409718

noncomputable def p207_trunc (n : ℕ) : StarFree →ₗ[ℝ] StarFree where
  toFun x := ∑ i ∈ Finset.range n, lp.single 1 i (x i)
  map_add' x y := by
    simp only [lp.coeFn_add, Pi.add_apply, lp.single_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_smul, Finset.smul_sum, RingHom.id_apply]

theorem p207_trunc_apply (n : ℕ) (x : StarFree) :
    p207_trunc n x = ∑ i ∈ Finset.range n, lp.single 1 i (x i) := rfl

theorem p207_trunc_coord (n : ℕ) (x : StarFree) (j : ℕ) :
    (p207_trunc n x) j = if j ∈ Finset.range n then x j else 0 := by
  rw [p207_trunc_apply, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.single_apply]
  exact Finset.sum_pi_single j (fun i => x i) (Finset.range n)

theorem p207_range_fd (n : ℕ) :
    FiniteDimensional ℝ (LinearMap.range (p207_trunc n)) := by
  have hle : LinearMap.range (p207_trunc n) ≤
      Submodule.span ℝ (Set.range fun i : Fin n => (lp.single 1 (i : ℕ) (1 : ℝ) : StarFree)) := by
    rintro _ ⟨x, rfl⟩
    rw [p207_trunc_apply]
    refine Submodule.sum_mem _ fun i hi => ?_
    have h : (lp.single 1 i (x i) : StarFree) = x i • lp.single 1 i (1 : ℝ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩)
  have hfin := FiniteDimensional.span_of_finite ℝ
    (Set.finite_range fun i : Fin n => (lp.single 1 (i : ℕ) (1 : ℝ) : StarFree))
  exact Submodule.finiteDimensional_of_le hle

theorem p207_summable (x : StarFree) (hx : ∀ i, 0 ≤ x i) : Summable fun i => x i := by
  have h := lp.memℓp x
  rw [memℓp_gen_iff (by rw [ENNReal.toReal_one]; exact one_pos)] at h
  refine h.congr fun i => ?_
  show ‖x i‖ ^ (1 : ENNReal).toReal = x i
  rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (hx i)]

theorem p207_maps (n : ℕ) (x : StarFree) (hx : x ∈ starWasserstein) :
    p207_trunc n x ∈ starWasserstein := by
  obtain ⟨h0, h1⟩ := hx
  refine ⟨fun i => ?_, ?_⟩
  · rw [p207_trunc_coord]
    split_ifs
    · exact h0 i
    · exact le_rfl
  · have hs : (∑' i, (p207_trunc n x) i) = ∑ i ∈ Finset.range n, x i := by
      rw [tsum_eq_sum (s := Finset.range n) (fun i hi => by rw [p207_trunc_coord, if_neg hi])]
      exact Finset.sum_congr rfl fun i hi => by rw [p207_trunc_coord, if_pos hi]
    rw [hs]
    exact le_trans ((p207_summable x h0).sum_le_tsum (Finset.range n) (fun i _ => h0 i)) h1

theorem p207_tendsto (x : StarFree) :
    Filter.Tendsto (fun n => p207_trunc n x) Filter.atTop (nhds x) :=
  (lp.hasSum_single ENNReal.one_ne_top x).tendsto_sum_nat

end Mo409718Changed

open OMA.S_mo_409718 Mo409718Changed OMA.S_mo_409718 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409718.main) := by
  rintro ⟨K, hK, -, -, hA⟩
  refine hA ⟨fun n => (p207_trunc n).toAffineMap, fun n => ?_, fun n x hx => ?_, fun x _ => ?_⟩
  · rw [LinearMap.toAffineMap_linear]
    exact p207_range_fd n
  · exact p207_maps n x (hK hx)
  · exact p207_tendsto x
