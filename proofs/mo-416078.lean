import OMAStatements.S_mo_416078

import Mathlib

/-!
# MathOverflow 416078: the dual of a finite-dimensional weight decomposition

The dual decomposition has components f ∘ π_(−k); finite dimension makes all but finitely many π_k vanish.
-/

namespace MO416078Corrected
open OMA.S_mo_416078

section P104

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The finitely many weights occurring in the components of a basis. -/
noncomputable def p104T (D : Weights V) : Finset ℤ :=
  Finset.univ.biUnion fun i : Fin (Module.finrank ℂ V) => (D.comp (Module.finBasis ℂ V i)).support

/-- The projection onto the weight-k component. -/
noncomputable def p104pi (D : Weights V) (k : ℤ) : V →ₗ[ℂ] V :=
  (Finsupp.lapply k).comp D.comp

theorem p104pi_apply (D : Weights V) (k : ℤ) (v : V) : p104pi D k v = D.comp v k := rfl

theorem p104_zero (D : Weights V) (k : ℤ) (hk : k ∉ p104T D) (v : V) : D.comp v k = 0 := by
  have h0 : p104pi D k = 0 := by
    refine (Module.finBasis ℂ V).ext fun i => ?_
    rw [p104pi_apply, LinearMap.zero_apply]
    by_contra h
    exact hk (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.mpr h⟩)
  rw [← p104pi_apply, h0, LinearMap.zero_apply]

theorem p104_supp (D : Weights V) (v : V) : (D.comp v).support ⊆ p104T D := by
  intro k hk
  by_contra h
  exact (Finsupp.mem_support_iff.mp hk) (p104_zero D k h v)

theorem p104_total (D : Weights V) (v : V) : ∑ j ∈ p104T D, D.comp v j = v := by
  conv_rhs => rw [← D.total v]
  rw [Finsupp.sum_of_support_subset _ (p104_supp D v) _ (fun _ _ => rfl)]

theorem p104_act (D : Weights V) (t : ℂˣ) (v : V) (m : ℤ) :
    D.comp (act D t v) m = ((t : ℂ) ^ m) • D.comp v m := by
  unfold act
  rw [Finsupp.sum_of_support_subset _ (p104_supp D v) _ (fun _ _ => smul_zero _), map_sum,
    Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.smul_apply, D.proj, smul_ite, smul_zero, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [p104_zero D m h v, smul_zero]

theorem p104_mem (D : Weights V) (f : V →ₗ[ℂ] ℂ) (k : ℤ)
    (hk : f.comp (p104pi D (-k)) ≠ 0) : k ∈ (p104T D).map (Equiv.neg ℤ).toEmbedding := by
  rw [Finset.mem_map_equiv]
  by_contra h
  apply hk
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, p104pi_apply, LinearMap.zero_apply]
  have h' : -k ∉ p104T D := by simpa using h
  rw [p104_zero D _ h' v, map_zero]

/-- The dual weight decomposition: the weight-k part of f is f composed with the projection
onto weight -k. -/
noncomputable def p104Ecomp (D : Weights V) : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℤ →₀ (V →ₗ[ℂ] ℂ)) where
  toFun f := Finsupp.onFinset ((p104T D).map (Equiv.neg ℤ).toEmbedding)
    (fun k => f.comp (p104pi D (-k))) (p104_mem D f)
  map_add' f g := by
    ext k v
    simp [Finsupp.onFinset_apply]
  map_smul' c f := by
    ext k v
    simp [Finsupp.onFinset_apply]

theorem p104Ecomp_apply (D : Weights V) (f : V →ₗ[ℂ] ℂ) (k : ℤ) :
    p104Ecomp D f k = f.comp (p104pi D (-k)) := rfl

theorem p104Ecomp_sum (D : Weights V) (f : V →ₗ[ℂ] ℂ) {N : Type} [AddCommMonoid N]
    (g : ℤ → (V →ₗ[ℂ] ℂ) → N) (hg : ∀ a, g a 0 = 0) :
    (p104Ecomp D f).sum g =
      ∑ k ∈ (p104T D).map (Equiv.neg ℤ).toEmbedding, g k (f.comp (p104pi D (-k))) :=
  Finsupp.onFinset_sum (p104_mem D f) hg

noncomputable def p104E (D : Weights V) : Weights (V →ₗ[ℂ] ℂ) where
  comp := p104Ecomp D
  total f := by
    rw [p104Ecomp_sum D f _ (fun _ => rfl), Finset.sum_map]
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply, p104pi_apply, Equiv.coe_toEmbedding, Equiv.neg_apply,
      neg_neg]
    rw [← map_sum, p104_total]
  proj f i j := by
    rw [p104Ecomp_apply, p104Ecomp_apply]
    split_ifs with h
    · subst h
      refine LinearMap.ext fun v => ?_
      simp only [LinearMap.comp_apply, p104pi_apply, D.proj, if_true]
    · have h' : ¬ (-i = -j) := fun e => h (neg_injective e).symm
      refine LinearMap.ext fun v => ?_
      simp only [LinearMap.comp_apply, p104pi_apply, D.proj, h', if_false, map_zero,
        LinearMap.zero_apply]

theorem p104_actE (D : Weights V) (t : ℂˣ) (f : V →ₗ[ℂ] ℂ) :
    act (p104E D) t f = ∑ k ∈ (p104T D).map (Equiv.neg ℤ).toEmbedding,
      ((t : ℂ) ^ k) • f.comp (p104pi D (-k)) :=
  p104Ecomp_sum D f _ (fun _ => smul_zero _)

end P104

end MO416078Corrected

open OMA.S_mo_416078 MO416078Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_416078.main := by
  intro V _ _ _ D
  refine ⟨p104E D, fun t f v => ?_⟩
  rw [p104_actE, Finset.sum_map, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, p104pi_apply, Equiv.coe_toEmbedding,
    Equiv.neg_apply, neg_neg, p104_act]
  have key : ∀ k : ℤ, ((t : ℂ) ^ (-k)) • f (((t : ℂ) ^ k) • D.comp v k) = f (D.comp v k) := by
    intro k
    rw [map_smul, smul_smul, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero k t.ne_zero), one_smul]
  rw [Finset.sum_congr rfl (fun k _ => key k), ← map_sum, p104_total]
