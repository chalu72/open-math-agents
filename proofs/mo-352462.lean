import OMAStatements.S_mo_352462

import Mathlib

/-!
# MathOverflow 352462 with antisymmetry assumed for closed subgroups only

Stabilizers are closed because X is Hausdorff, and the normalizer of a closed K is an intersection of preimages of K,
hence closed and compact. The weak upper stratum ge(H) is the projection along the compact group G of the closed set of
pairs (g, x) with (g h g⁻¹) x = x for all h in H, so it is closed. The strict upper stratum gt(H) is the finite union of
ge(H') over the closed H' in S to which H is subconjugate but not conjugate; antisymmetry is used only to show that this
union misses eq(H), and there both subgroups are closed because H is then conjugate to a stabilizer. The quotient map by
the compact normalizer is closed, and eq(H) is invariant, which gives X_H \ Y_H = π '' eq(H).
-/

namespace Mo352462Corrected
open OMA.S_mo_352462

theorem p155_conj_sub {G : Type*} [Group G] {A B : Subgroup G} (h : IsConjSubgroup A B) :
    SubConjSubgroup A B := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, fun a ha => (hg a).1 ha⟩

theorem p155_conj_symm {G : Type*} [Group G] {A B : Subgroup G} (h : IsConjSubgroup A B) :
    IsConjSubgroup B A := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g⁻¹, fun a => ?_⟩
  rw [hg (g⁻¹ * a * g⁻¹⁻¹)]
  have : g * (g⁻¹ * a * g⁻¹⁻¹) * g⁻¹ = a := by group
  rw [this]

theorem p155_conj_trans {G : Type*} [Group G] {A B C : Subgroup G} (h : IsConjSubgroup A B)
    (h' : IsConjSubgroup B C) : IsConjSubgroup A C := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨k, hk⟩ := h'
  refine ⟨k * g, fun a => ?_⟩
  rw [hg a, hk (g * a * g⁻¹)]
  have : k * (g * a * g⁻¹) * k⁻¹ = k * g * a * (k * g)⁻¹ := by group
  rw [this]

theorem p155_sub_trans {G : Type*} [Group G] {A B C : Subgroup G} (h : SubConjSubgroup A B)
    (h' : SubConjSubgroup B C) : SubConjSubgroup A C := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨k, hk⟩ := h'
  refine ⟨k * g, fun a ha => ?_⟩
  have h1 := hk _ (hg a ha)
  have : k * (g * a * g⁻¹) * k⁻¹ = k * g * a * (k * g)⁻¹ := by group
  rwa [this] at h1

theorem p155_conj_closed {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A B : Subgroup G} (h : IsConjSubgroup A B) (hB : IsClosed (B : Set G)) :
    IsClosed (A : Set G) := by
  obtain ⟨g, hg⟩ := h
  have : (A : Set G) = (fun a : G => g * a * g⁻¹) ⁻¹' (B : Set G) := Set.ext fun a => hg a
  rw [this]
  exact hB.preimage (by fun_prop)

theorem p155_stab_closed {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] (x : X) :
    IsClosed (MulAction.stabilizer G x : Set G) := by
  have : (MulAction.stabilizer G x : Set G) = {g : G | g • x = x} := Set.ext fun a => Iff.rfl
  rw [this]
  exact isClosed_eq (by fun_prop) continuous_const

theorem p155_norm_closed {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup G) (hK : IsClosed (K : Set G)) :
    IsClosed (Subgroup.normalizer (K : Set G) : Set G) := by
  have : (Subgroup.normalizer (K : Set G) : Set G) =
      (⋂ k ∈ (K : Set G), (fun n : G => n * k * n⁻¹) ⁻¹' (K : Set G)) ∩
      (⋂ k ∈ (K : Set G), (fun n : G => n⁻¹ * k * n) ⁻¹' (K : Set G)) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro hn
      have hn' : ∀ h : G, h ∈ (K : Set G) ↔ n * h * n⁻¹ ∈ (K : Set G) := fun h => hn h
      refine ⟨fun k hk => (hn' k).1 hk, fun k hk => (hn' _).2 ?_⟩
      have : n * (n⁻¹ * k * n) * n⁻¹ = k := by group
      rwa [this]
    · rintro ⟨h1, h2⟩
      have hn' : ∀ h : G, h ∈ (K : Set G) ↔ n * h * n⁻¹ ∈ (K : Set G) := by
        refine fun h => ⟨h1 h, fun hh => ?_⟩
        have h3 := h2 _ hh
        have : n⁻¹ * (n * h * n⁻¹) * n = h := by group
        rwa [this] at h3
      exact fun h => hn' h
  rw [this]
  exact (isClosed_biInter fun k _ => hK.preimage (by fun_prop)).inter
    (isClosed_biInter fun k _ => hK.preimage (by fun_prop))

theorem p155_fixed_closed {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] (K : Subgroup G) :
    IsClosed (fixedSet (X := X) K) := by
  have : fixedSet (X := X) K = ⋂ k ∈ K, {x : X | k • x = x} := by
    ext x
    simp only [fixedSet, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [this]
  exact isClosed_biInter fun k _ => isClosed_eq (continuous_const_smul k) continuous_id

theorem p155_ge_closed {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    (K H : Subgroup G) : IsClosed (geStratum (X := X) K H) := by
  have : geStratum (X := X) K H = Prod.snd ''
      (⋂ h ∈ H, {p : G × fixedSet (X := X) K |
        (p.1 * h * p.1⁻¹) • (p.2 : X) = (p.2 : X)}) := by
    ext x
    simp only [Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨(g, x), fun h hh => MulAction.mem_stabilizer_iff.1 (hg h hh), rfl⟩
    · rintro ⟨⟨g, y⟩, hg, rfl⟩
      exact ⟨g, fun h hh => MulAction.mem_stabilizer_iff.2 (hg h hh)⟩
  rw [this]
  refine isClosedMap_snd_of_compactSpace _ (isClosed_biInter fun h _ => ?_)
  exact isClosed_eq (by fun_prop) (by fun_prop)

theorem p155_gt_closed {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    (K : Subgroup G) (S : Finset (Subgroup G))
    (hS : ∀ x : fixedSet (X := X) K,
      ∃ H' ∈ S, IsConjSubgroup H' (MulAction.stabilizer G (x : X)))
    (hanti : ∀ H₁ H₂ : Subgroup G, IsClosed (H₁ : Set G) → IsClosed (H₂ : Set G) →
      SubConjSubgroup H₁ H₂ → SubConjSubgroup H₂ H₁ → IsConjSubgroup H₁ H₂)
    (H : Subgroup G) : IsClosed (gtStratum (X := X) K H) := by
  have : gtStratum (X := X) K H =
      ⋃ H' ∈ {H' : Subgroup G | H' ∈ S ∧ IsClosed (H' : Set G) ∧ SubConjSubgroup H H' ∧
        ¬ IsConjSubgroup H H'}, geStratum (X := X) K H' := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨H', hH', hc⟩ := hS x
      exact ⟨H', ⟨hH', p155_conj_closed hc (p155_stab_closed (x : X)),
        p155_sub_trans h1 (p155_conj_sub (p155_conj_symm hc)),
        fun h => h2 (p155_conj_trans h hc)⟩, p155_conj_sub hc⟩
    · rintro ⟨H', ⟨_, hcl, hsub, hn⟩, hx⟩
      refine ⟨p155_sub_trans hsub hx, fun he => hn ?_⟩
      exact hanti H H' (p155_conj_closed he (p155_stab_closed (x : X))) hcl hsub
        (p155_sub_trans hx (p155_conj_sub (p155_conj_symm he)))
  rw [this]
  exact (S.finite_toSet.subset fun H' h => h.1).isClosed_biUnion
    fun H' _ => p155_ge_closed K H'

theorem p155_quot_closed {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (K : Subgroup G) (hK : IsClosed (K : Set G)) (C : Set (fixedSet (X := X) K))
    (hC : IsClosed C) :
    IsClosed ((Quotient.mk (MulAction.orbitRel (Subgroup.normalizer (K : Set G))
      (fixedSet (X := X) K))) '' C) := by
  have : CompactSpace (Subgroup.normalizer (K : Set G)) :=
    isCompact_iff_compactSpace.1 (p155_norm_closed K hK).isCompact
  have hcont : Continuous (fun p : (Subgroup.normalizer (K : Set G)) × fixedSet (X := X) K =>
      p.1 • p.2) := by
    refine Continuous.subtype_mk (f := fun p : (Subgroup.normalizer (K : Set G)) ×
      fixedSet (X := X) K => (p.1 : G) • (p.2 : X)) (by fun_prop) _
  refine isQuotientMap_quotient_mk'.isClosed_preimage.1 ?_
  have : (Quotient.mk (MulAction.orbitRel (Subgroup.normalizer (K : Set G))
      (fixedSet (X := X) K))) ⁻¹' ((Quotient.mk (MulAction.orbitRel
        (Subgroup.normalizer (K : Set G)) (fixedSet (X := X) K))) '' C) =
      Prod.snd '' ((fun p : (Subgroup.normalizer (K : Set G)) × fixedSet (X := X) K =>
        p.1 • p.2) ⁻¹' C) := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨n, hn⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hyx)
      refine ⟨(n, x), ?_, rfl⟩
      have hn' : n • x = y := hn
      show n • x ∈ C
      rwa [hn']
    · rintro ⟨⟨n, y⟩, hy, rfl⟩
      exact ⟨n • y, hy, Quotient.sound (MulAction.orbitRel_apply.2 ⟨n, rfl⟩)⟩
  exact this ▸ isClosedMap_snd_of_compactSpace _ (hC.preimage hcont)

theorem p155_eq_invariant {G X : Type*} [Group G] [MulAction G X] (K H : Subgroup G)
    (n : Subgroup.normalizer (K : Set G)) (x : fixedSet (X := X) K)
    (h : n • x ∈ eqStratum (X := X) K H) : x ∈ eqStratum (X := X) K H := by
  refine p155_conj_trans h ⟨(n : G)⁻¹, fun a => ?_⟩
  have h1 : ((n • x : fixedSet (X := X) K) : X) = (n : G) • (x : X) := rfl
  rw [h1, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, inv_inv, mul_smul,
    mul_smul, inv_smul_eq_iff]

end Mo352462Corrected

open OMA.S_mo_352462 Mo352462Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_352462.main := by
  intro G X _ _ _ _ _ _ _ _ _ K hK
  refine ⟨fun x => p155_stab_closed x, p155_norm_closed K hK, ?_⟩
  intro S hS hanti H π XH YH
  have hX : IsClosed XH := p155_quot_closed K hK _ (p155_ge_closed K H)
  have hY : IsClosed YH := p155_quot_closed K hK _ (p155_gt_closed K S hS hanti H)
  have : CompactSpace (fixedSet (X := X) K) :=
    isCompact_iff_compactSpace.1 (p155_fixed_closed K).isCompact
  refine ⟨hX, hX.isCompact, hY, hY.isCompact, Set.image_mono Set.sdiff_subset, ?_⟩
  ext q
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hq⟩
    exact ⟨x, Classical.by_contradiction fun hne => hq ⟨x, ⟨hx, hne⟩, rfl⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, p155_conj_sub hx, rfl⟩, ?_⟩
    rintro ⟨y, hy, hyx⟩
    obtain ⟨n, hn⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hyx.symm)
    have hn' : n • y = x := hn
    exact hy.2 (p155_eq_invariant K H n y (hn'.symm ▸ hx))
