import OMAStatements.S_mo_447468

import Mathlib

/-!
# A right adjoint whose left adjoint sends compact generators to compact objects preserves colimits

Conjunct 1. For a family `X : J → D` let c : ∐ R(X j) ⟶ R(∐ X) be the comparison map (`sigmaComparison R X`).
`p388_key`: for every object K of C, as additive maps on the direct sum of the groups Hom(K, R(X j)),
(postcomposition with c) ∘ `compactMap K (R ∘ X)` = (adjunction) ∘ `compactMap (L K) X` ∘ (adjunction on each
summand); both sides send a summand g at j to g ≫ R(ι j). `p388_bij`: if K and L K are compact, the right-hand side
is a composite of bijections and `compactMap K (R ∘ X)` is bijective, so postcomposition with c is bijective on
Hom(K, -). `p388_coprod`: taking K = G i for all i, the generating family makes c an isomorphism, and an
isomorphic comparison map gives preservation of the coproduct (`PreservesCoproduct.of_iso_comparison`).

Conjunct 2 (`p388_all`): a functor that preserves small coproducts and coequalizers preserves small colimits
(`preservesColimits_of_preservesCoequalizers_and_coproducts`).

Conjunct 3: a right adjoint preserves limits, hence finite limits; the stability hypothesis gives finite
colimits; then conjuncts 1 and 2.
-/

namespace Mo447468Corrected
open OMA.S_mo_447468 CategoryTheory CategoryTheory.Limits

theorem p388_key {C D : Type 1} [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]
    [HasColimitsOfSize.{0, 0} C] [HasColimitsOfSize.{0, 0} D]
    (L : C ⥤ D) (R : D ⥤ C) [L.Additive] [R.Additive] (adj : L ⊣ R) (K : C)
    {J : Type} [DecidableEq J] (X : J → D) :
    (CategoryTheory.Preadditive.rightComp K (CategoryTheory.Limits.sigmaComparison R X)).comp
        (OMA.S_mo_447468.compactMap K (fun j => R.obj (X j))) =
      ((adj.homAddEquiv K (∐ X)).toAddMonoidHom.comp (OMA.S_mo_447468.compactMap (L.obj K) X)).comp
        (DFinsupp.mapRange.addEquiv (fun j => (adj.homAddEquiv K (X j)).symm)).toAddMonoidHom := by
  refine DFinsupp.addHom_ext (fun j g => ?_)
  have h1 : (g ≫ Sigma.ι (fun j => R.obj (X j)) j) ≫ CategoryTheory.Limits.sigmaComparison R X =
      g ≫ R.map (Sigma.ι X j) := by
    rw [CategoryTheory.Category.assoc, CategoryTheory.Limits.ι_comp_sigmaComparison]
  simp only [OMA.S_mo_447468.compactMap, DFinsupp.liftAddHom_apply, AddMonoidHom.coe_comp,
    Function.comp_apply, DFinsupp.sumAddHom_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, DFinsupp.mapRange.addEquiv_apply,
    CategoryTheory.Adjunction.homAddEquiv_symm_apply, DFinsupp.mapRange_single,
    CategoryTheory.Adjunction.homAddEquiv_apply, CategoryTheory.Adjunction.homEquiv_naturality_right,
    Equiv.apply_symm_apply]
  exact h1

theorem p388_bij {C D : Type 1} [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]
    [HasColimitsOfSize.{0, 0} C] [HasColimitsOfSize.{0, 0} D]
    (L : C ⥤ D) (R : D ⥤ C) [L.Additive] [R.Additive] (adj : L ⊣ R) (K : C)
    (hK : OMA.S_mo_447468.IsCompactObj K) (hLK : OMA.S_mo_447468.IsCompactObj (L.obj K))
    {J : Type} (X : J → D) :
    Function.Bijective
      (fun f : K ⟶ ∐ (fun j => R.obj (X j)) => f ≫ CategoryTheory.Limits.sigmaComparison R X) := by
  classical
  have h1 := hK J (fun j => R.obj (X j))
  have h2 := hLK J X
  have h3 : Function.Bijective
      ((fun f : K ⟶ ∐ (fun j => R.obj (X j)) => f ≫ CategoryTheory.Limits.sigmaComparison R X) ∘
        ⇑(OMA.S_mo_447468.compactMap K (fun j => R.obj (X j)))) := by
    have h4 := DFunLike.congr_fun (p388_key L R adj K X)
    have h5 : ((fun f : K ⟶ ∐ (fun j => R.obj (X j)) =>
          f ≫ CategoryTheory.Limits.sigmaComparison R X) ∘
          ⇑(OMA.S_mo_447468.compactMap K (fun j => R.obj (X j)))) =
        (⇑(adj.homAddEquiv K (∐ X)) ∘ ⇑(OMA.S_mo_447468.compactMap (L.obj K) X)) ∘
          ⇑(DFinsupp.mapRange.addEquiv (fun j => (adj.homAddEquiv K (X j)).symm)) :=
      funext h4
    rw [h5]
    exact (Function.Bijective.comp (AddEquiv.bijective _) h2).comp (AddEquiv.bijective _)
  exact (Function.Bijective.of_comp_iff _ h1).mp h3

theorem p388_coprod {C D : Type 1} [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]
    [HasColimitsOfSize.{0, 0} C] [HasColimitsOfSize.{0, 0} D]
    (L : C ⥤ D) (R : D ⥤ C) [L.Additive] [R.Additive] (adj : L ⊣ R)
    {ι : Type} (G : ι → C)
    (hG : ∀ i : ι, OMA.S_mo_447468.IsCompactObj (G i)) (hgen : OMA.S_mo_447468.IsGeneratingFamily G)
    (hL : ∀ i : ι, OMA.S_mo_447468.IsCompactObj (L.obj (G i))) (J : Type) :
    PreservesColimitsOfShape (Discrete.{0} J) R := by
  constructor
  intro F
  have hiso : CategoryTheory.IsIso
      (CategoryTheory.Limits.sigmaComparison R (F.obj ∘ CategoryTheory.Discrete.mk)) :=
    hgen _ (fun i => p388_bij L R adj (G i) (hG i) (hL i) (F.obj ∘ CategoryTheory.Discrete.mk))
  have hp : PreservesColimit (CategoryTheory.Discrete.functor (F.obj ∘ CategoryTheory.Discrete.mk)) R :=
    CategoryTheory.Limits.PreservesCoproduct.of_iso_comparison R (F.obj ∘ CategoryTheory.Discrete.mk)
  exact CategoryTheory.Limits.preservesColimit_of_iso_diagram R
    (CategoryTheory.Discrete.natIsoFunctor (F := F)).symm

theorem p388_all {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [HasColimitsOfSize.{0, 0} C] [HasColimitsOfSize.{0, 0} D] (R : D ⥤ C)
    (h1 : ∀ J : Type, PreservesColimitsOfShape (Discrete.{0} J) R)
    (h2 : PreservesFiniteColimits R) : PreservesColimitsOfSize.{0, 0} R :=
  CategoryTheory.Limits.preservesColimits_of_preservesCoequalizers_and_coproducts R

end Mo447468Corrected

open OMA.S_mo_447468 Mo447468Corrected CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_447468.main := by
  intro C D _ _ _ _ _ _ L R _ _ adj ι G
  refine ⟨fun hG hgen hL J => p388_coprod L R adj G hG hgen hL J, fun h1 h2 => p388_all R h1 h2,
    fun hG hgen hL hst => ?_⟩
  have hlim : PreservesLimitsOfSize.{0, 0} R := adj.rightAdjoint_preservesLimits
  have hfl : PreservesFiniteLimits R :=
    CategoryTheory.Limits.PreservesLimitsOfSize.preservesFiniteLimits R
  exact p388_all R (fun J => p388_coprod L R adj G hG hgen hL J) (hst hfl)
