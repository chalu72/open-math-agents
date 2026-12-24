import OMAStatements.S_mo_181188

import Mathlib

/-!
# MathOverflow 181188 on π₀ for Kan complexes: connectedness by edges passes to countable products

In a Kan complex, edges a → b and a → c give an edge b → c by filling the horn Λ[2,0] (`p317_fill`), and every
vertex has a degenerate edge to itself (`p317_refl`). Hence the relation `Edge` is already an equivalence
relation and a zigzag collapses to a single edge (`p317_edge`, induction on `Relation.EqvGen`). Choosing one
edge e n from a n to b n in every X n, the family (e n) is one edge of the degreewise product from a to b.
-/

namespace Mo181188Corrected
open OMA.S_mo_181188 CategoryTheory

/-- Filling a horn `Λ[2, 0]`: edges `a → b` and `a → c` in a Kan complex give an edge `b → c`. -/
theorem p317_fill (X : SSet.{0}) [SSet.KanComplex X]
    (a b c : X.obj (Opposite.op (SimplexCategory.mk 0)))
    (h₁ : Edge X a b) (h₂ : Edge X a c) : Edge X b c := by
  obtain ⟨e, he1, he0⟩ := h₁
  obtain ⟨f, hf1, hf0⟩ := h₂
  have hcompat : SSet.horn.IsCompatible (X := X) (n := 1) (i := (0 : Fin 3))
      (fun j _ => if j = 1 then SSet.yonedaEquiv.symm f else SSet.yonedaEquiv.symm e) := by
    rw [SSet.horn.isCompatible_iff]
    intro j k hj hk hjk
    obtain ⟨hj1, hk2⟩ : j = 1 ∧ k = 2 :=
      (by decide : ∀ j k : Fin 3, j ≠ 0 → k ≠ 0 → j < k → j = 1 ∧ k = 2) j k hj hk hjk
    subst hj1
    subst hk2
    rw [if_pos rfl, if_neg (by decide), SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg SSet.yonedaEquiv.symm (hf1.trans he1.symm)
  obtain ⟨φ, hφ⟩ := hcompat.exists_lift_of_kanComplex
  have h1 := hφ 1 (by decide)
  have h2 := hφ 2 (by decide)
  rw [if_pos rfl] at h1
  rw [if_neg (by decide)] at h2
  have d1 : CategoryTheory.SimplicialObject.δ X (1 : Fin 3) (SSet.yonedaEquiv φ) = f := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, h1, Equiv.apply_symm_apply]
  have d2 : CategoryTheory.SimplicialObject.δ X (2 : Fin 3) (SSet.yonedaEquiv φ) = e := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, h2, Equiv.apply_symm_apply]
  refine ⟨CategoryTheory.SimplicialObject.δ X (0 : Fin 3) (SSet.yonedaEquiv φ), ?_, ?_⟩
  · refine Eq.trans ?_ ((congrArg (CategoryTheory.SimplicialObject.δ X (0 : Fin 2)) d2).trans he0)
    exact (SSet.δ_comp_δ_apply (S := X) (n := 0) (i := 0) (j := 1) (by decide)
      (SSet.yonedaEquiv φ)).symm
  · refine Eq.trans ?_ ((congrArg (CategoryTheory.SimplicialObject.δ X (0 : Fin 2)) d1).trans hf0)
    exact SSet.δ_comp_δ_self_apply (S := X) (n := 0) (i := 0) (SSet.yonedaEquiv φ)

/-- The degenerate edge. -/
theorem p317_refl (X : SSet.{0}) (a : X.obj (Opposite.op (SimplexCategory.mk 0))) :
    Edge X a a :=
  ⟨CategoryTheory.SimplicialObject.σ X (0 : Fin 1) a,
    SSet.δ_comp_σ_succ_apply (S := X) (n := 0) 0 a,
    SSet.δ_comp_σ_self_apply (S := X) (n := 0) 0 a⟩

/-- In a Kan complex an edge zigzag can be replaced by one edge. -/
theorem p317_edge (X : SSet.{0}) [SSet.KanComplex X]
    (a b : X.obj (Opposite.op (SimplexCategory.mk 0)))
    (h : Relation.EqvGen (Edge X) a b) : Edge X a b := by
  induction h with
  | rel x y hxy => exact hxy
  | refl x => exact p317_refl X x
  | symm x y _ ih => exact p317_fill X x y x ih (p317_refl X x)
  | trans x y z _ _ ih₁ ih₂ =>
    exact p317_fill X y x z (p317_fill X x y x ih₁ (p317_refl X x)) ih₂

end Mo181188Corrected

open OMA.S_mo_181188 Mo181188Corrected CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_181188.main := by
  intro X _ a b h
  choose e he1 he0 using fun n => p317_edge (X n) (a n) (b n) (h n)
  exact Relation.EqvGen.rel a b ⟨e, funext he1, funext he0⟩
