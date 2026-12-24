import OMAStatements.S_mo_235484

import Mathlib

/-!
# MathOverflow 235484 with f locally of finite type: X is irreducible

The structure morphism of Y is locally of finite type (an immersion into projective space over k), so Y is a Jacobson
space and locally Noetherian. Then f, flat and locally of finite type, is locally of finite presentation and hence an
open map. Y is nonempty and has a closed point, whose fibre is integral, so X is nonempty. Let U, V be nonempty open
subsets of X. Their images are nonempty open subsets of the irreducible space Y, so they meet, and the intersection
contains a closed point y. The preimage of y is the image of the fibre over y, which is irreducible; U and V both meet
it, so they meet each other. Hence X is irreducible, for every field k. The dimension d, properness of the fibres and
algebraic closedness of k are not used.
-/

namespace Mo235484Changed
open OMA.S_mo_235484 AlgebraicGeometry CategoryTheory

-- The structure morphism of the statement's projective space is locally of finite type:
-- Proj -> Spec (degree 0 part) is (the polynomial ring is of finite type over its degree 0
-- part), and k -> (degree 0 part) is surjective.
theorem p258_lft_proj.{u} (k : Type u) [_root_.Field k] (n : ℕ) :
    AlgebraicGeometry.LocallyOfFiniteType (projectiveSpaceOver k n).hom := by
  unfold projectiveSpaceOver
  let hga : _root_.GradedAlgebra (_root_.MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
    _root_.MvPolynomial.gradedAlgebra
  simp only [CategoryTheory.Over.mk_hom]
  have hst := _root_.IsScalarTower.of_algebraMap_eq (R := k)
      (S := ↥(_root_.MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0))
      (A := _root_.MvPolynomial (Fin (n + 1)) k) (fun _ => rfl)
  have hft : _root_.Algebra.FiniteType (_root_.MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0)
      (_root_.MvPolynomial (Fin (n + 1)) k) :=
    _root_.Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  refine @AlgebraicGeometry.locallyOfFiniteType_comp _ _ _ _ _ inferInstance ?_
  rw [AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.LocallyOfFiniteType)]
  apply _root_.RingHom.FiniteType.of_surjective
  rintro ⟨x, hx⟩
  refine ⟨_root_.MvPolynomial.coeff 0 x, _root_.Subtype.ext ?_⟩
  have h0 : x.totalDegree = 0 :=
    _root_.Nat.le_zero.mp ((_root_.MvPolynomial.mem_homogeneousSubmodule 0 x).mp hx).totalDegree_le
  exact (_root_.MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0).symm

-- Topological core: an open map to a preirreducible Jacobson space whose fibres over closed
-- points are preirreducible has a preirreducible source.
theorem p258_topo {X Y : Type*} [_root_.TopologicalSpace X] [_root_.TopologicalSpace Y]
    [_root_.PreirreducibleSpace Y] [_root_.JacobsonSpace Y] (f : X → Y) (hf : _root_.IsOpenMap f)
    (hfib : ∀ y : Y, _root_.IsClosed ({y} : Set Y) → _root_.IsPreirreducible (f ⁻¹' {y})) :
    _root_.PreirreducibleSpace X := by
  refine ⟨fun U V hU hV hUn hVn => ?_⟩
  rw [_root_.Set.univ_inter] at hUn hVn ⊢
  have hfU : _root_.IsOpen (f '' U) := hf U hU
  have hfV : _root_.IsOpen (f '' V) := hf V hV
  have hne : (f '' U ∩ f '' V).Nonempty :=
    _root_.nonempty_preirreducible_inter hfU hfV (hUn.image f) (hVn.image f)
  obtain ⟨y, ⟨⟨x, hxU, hxy⟩, ⟨x', hx'V, hx'y⟩⟩, hy⟩ :=
    _root_.nonempty_inter_closedPoints hne (hfU.inter hfV).isLocallyClosed
  obtain ⟨z, -, hz⟩ :=
    hfib y (_root_.mem_closedPoints_iff.mp hy) U V hU hV ⟨x, hxy, hxU⟩ ⟨x', hx'y, hx'V⟩
  exact ⟨z, hz⟩

-- Flat and locally of finite type over a quasi-projective variety, integral fibres over the
-- closed points: the source is irreducible.
theorem p258_irr.{u} (k : Type u) [_root_.Field k] {Y X : AlgebraicGeometry.Scheme.{u}}
    (p : Y ⟶ AlgebraicGeometry.Spec (_root_.CommRingCat.of k)) (f : X ⟶ Y)
    (hY : AlgebraicGeometry.IsIntegral Y) (hqp : QuasiProjectiveOverField p)
    (hflat : AlgebraicGeometry.Flat f) (hlft : AlgebraicGeometry.LocallyOfFiniteType f)
    (hfib : ∀ y : Y, _root_.IsClosed ({y} : Set Y) → AlgebraicGeometry.IsIntegral (f.fiber y)) :
    _root_.IrreducibleSpace X := by
  obtain ⟨n, i, hi, hp⟩ := hqp
  have hproj := p258_lft_proj k n
  have hpl : AlgebraicGeometry.LocallyOfFiniteType p := by
    rw [← hp]
    infer_instance
  have hJ : _root_.JacobsonSpace Y := AlgebraicGeometry.LocallyOfFiniteType.jacobsonSpace p
  have hN : AlgebraicGeometry.IsLocallyNoetherian Y :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian p
  have hfp : AlgebraicGeometry.LocallyOfFinitePresentation f :=
    AlgebraicGeometry.LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr hlft
  have hopen : _root_.IsOpenMap f :=
    AlgebraicGeometry.isOpenMap_of_generalizingMap f (AlgebraicGeometry.Flat.generalizingMap f)
  have hpre : _root_.PreirreducibleSpace X := p258_topo _ hopen (fun y hy => by
    have hint := hfib y hy
    rw [← AlgebraicGeometry.Scheme.Hom.range_fiberι, ← _root_.Set.image_univ]
    exact (_root_.PreirreducibleSpace.isPreirreducible_univ).image _
      (f.fiberι y).continuous.continuousOn)
  obtain ⟨y, -, hy⟩ := _root_.nonempty_inter_closedPoints (X := Y) _root_.Set.univ_nonempty
    _root_.isOpen_univ.isLocallyClosed
  have hint := hfib y (_root_.mem_closedPoints_iff.mp hy)
  obtain ⟨z⟩ : _root_.Nonempty (f.fiber y) := inferInstance
  have hne : _root_.Nonempty X := ⟨f.fiberι y z⟩
  exact ⟨inferInstance⟩

end Mo235484Changed

open OMA.S_mo_235484 Mo235484Changed AlgebraicGeometry CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235484.main) := by
  intro h
  obtain ⟨d, Y, p, X, f, -, hY, hqp, hflat, hlft, hfib, hirr⟩ :=
    h (_root_.AlgebraicClosure (_root_.ULift ℚ))
  exact hirr (p258_irr _ p f hY hqp hflat hlft (fun y hy => (hfib y hy).2.1))
