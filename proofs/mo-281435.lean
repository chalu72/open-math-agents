import OMAStatements.S_mo_281435

import Mathlib

/-!
# MathOverflow 281435: Jacobson radical of a tensor product of finite-dimensional commutative algebras

Over a perfect field the tensor product of the reduced quotients is reduced (formally unramified algebras).
-/

namespace MO281435Corrected
open OMA.S_mo_281435
open scoped TensorProduct

theorem p137_fu {k K : Type} [Field k] [PerfectField k] [CommRing K] [Algebra k K]
    [FiniteDimensional k K] [IsReduced K] : Algebra.FormallyUnramified k K := by
  have : IsArtinianRing K := IsArtinianRing.of_finite k K
  let (m : MaximalSpectrum K) : Field (K ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  have (m : MaximalSpectrum K) : Algebra.FormallyUnramified k (K ⧸ m.asIdeal) := by
    have : Algebra.IsSeparable k (K ⧸ m.asIdeal) := inferInstance
    exact Algebra.FormallyUnramified.of_isSeparable k _
  exact Algebra.FormallyUnramified.of_equiv ((IsArtinianRing.equivPi K).restrictScalars k).symm

theorem p137_red {k K L : Type} [Field k] [PerfectField k] [CommRing K] [CommRing L]
    [Algebra k K] [Algebra k L] [FiniteDimensional k K] [FiniteDimensional k L]
    [IsReduced K] [IsReduced L] : IsReduced (K ⊗[k] L) := by
  have := p137_fu (k := k) (K := K)
  have := p137_fu (k := k) (K := L)
  have : Algebra.FormallyUnramified K (K ⊗[k] L) := inferInstance
  have : Algebra.FormallyUnramified k (K ⊗[k] L) := Algebra.FormallyUnramified.comp k K (K ⊗[k] L)
  have : Algebra.EssFiniteType k (K ⊗[k] L) := inferInstance
  exact Algebra.FormallyUnramified.isReduced_of_field k (K ⊗[k] L)

theorem p137_nil {R : Type} [CommRing R] [IsArtinianRing R] {x : R}
    (hx : x ∈ (⊥ : Ideal R).jacobson) : IsNilpotent x := by
  rw [IsArtinianRing.jacobson_eq_radical] at hx
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, (Ideal.mem_bot).mp hn⟩

theorem p137_jac {R : Type} [CommRing R] {x : R} (hx : IsNilpotent x) :
    x ∈ (⊥ : Ideal R).jacobson := by
  apply Ideal.radical_le_jacobson
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, (Ideal.mem_bot).mpr hn⟩

theorem p137_quot {k A : Type} [Field k] [CommRing A] [Algebra k A] [FiniteDimensional k A] :
    IsReduced (A ⧸ (⊥ : Ideal A).jacobson) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  rw [← Ideal.isRadical_iff_quotient_reduced, IsArtinianRing.jacobson_eq_radical]
  exact Ideal.radical_isRadical _

end MO281435Corrected

open scoped TensorProduct in
open OMA.S_mo_281435 MO281435Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_281435.main := by
  intro k A B _ _ _ _ _ _ _ _ _ _
  have : IsArtinianRing (A ⊗[k] B) := IsArtinianRing.of_finite k (A ⊗[k] B)
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have : IsArtinianRing B := IsArtinianRing.of_finite k B
  have := p137_quot (k := k) (A := A)
  have := p137_quot (k := k) (A := B)
  have hR := p137_red (k := k) (K := A ⧸ (⊥ : Ideal A).jacobson)
    (L := B ⧸ (⊥ : Ideal B).jacobson)
  let f := Ideal.Quotient.mkₐ k (⊥ : Ideal A).jacobson
  let g := Ideal.Quotient.mkₐ k (⊥ : Ideal B).jacobson
  have hker := Algebra.TensorProduct.map_ker f g (Ideal.Quotient.mkₐ_surjective k _)
    (Ideal.Quotient.mkₐ_surjective k _)
  have hf : RingHom.ker f = (⊥ : Ideal A).jacobson := Ideal.Quotient.mkₐ_ker k _
  have hg : RingHom.ker g = (⊥ : Ideal B).jacobson := Ideal.Quotient.mkₐ_ker k _
  rw [hf, hg] at hker
  change _ = Ideal.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B)
      (⊥ : Ideal A).jacobson ⊔ Ideal.map (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B)
      (⊥ : Ideal B).jacobson
  rw [← hker]
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker]
    exact ((p137_nil hx).map (Algebra.TensorProduct.map f g)).eq_zero
  · rw [hker]
    apply sup_le
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      exact p137_jac ((p137_nil ha).map _)
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      exact p137_jac ((p137_nil ha).map _)
