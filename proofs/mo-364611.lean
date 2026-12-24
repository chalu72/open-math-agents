import OMAStatements.S_mo_364611

import Mathlib

/-!
# MathOverflow 364611 with a nonempty quotient: such a space is first countable at some point

Let q : X → Y be a quotient map, X second countable and locally compact, Y Hausdorff, Fréchet–Urysohn and nonempty. Take a
compact exhaustion C_n of X and put K_n = q(C_n). A subset of Y is closed as soon as all its traces on the K_n are closed, and
a convergent sequence cannot leave every K_n. If no K_n had an interior point, then for y in some K_n there would be points
a_j → y, a_j ≠ y, and points z_{j,k} → a_j outside K_{n+j}; by the Fréchet–Urysohn property a sequence of the z_{j,k} would
converge to y, and it would have to leave every K_N, a contradiction. So some K_n has an interior point y. At such a point
the sets int K_n \ q(C_n \ U), U a finite union of basic open sets of X, form a countable neighbourhood basis. Hence Y is
first countable at y, and no nonempty space with the required properties exists.
-/

namespace Mo364611Changed
open OMA.S_mo_364611 Topology

/-- A set whose traces on the images of a compact exhaustion are closed is closed. -/
theorem closed_of_traces {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {q : X → Y}
    (hq : Topology.IsQuotientMap q) (C : CompactExhaustion X) (A : Set Y)
    (hA : ∀ n, IsClosed (A ∩ q '' (C n))) : IsClosed A := by
  rw [← hq.isClosed_preimage]
  refine isClosed_of_closure_subset ?_
  intro x hx
  obtain ⟨n, hn⟩ := C.exists_mem_nhds x
  have h1 : x ∈ closure (q ⁻¹' (A ∩ q '' (C n))) := by
    rw [mem_closure_iff_nhds] at hx ⊢
    intro t ht
    obtain ⟨u, hu, huA⟩ := hx (t ∩ C n) (Filter.inter_mem ht hn)
    exact ⟨u, hu.1, huA, u, hu.2, rfl⟩
  rw [((hA n).preimage hq.continuous).closure_eq] at h1
  exact h1.1

/-- A convergent sequence cannot leave all the images of a compact exhaustion. -/
theorem no_escape {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {q : X → Y}
    (hq : Topology.IsQuotientMap q) (C : CompactExhaustion X) (w : ℕ → Y) (y : Y)
    (hw : Filter.Tendsto w Filter.atTop (𝓝 y))
    (hesc : ∀ n, ∃ m₀, ∀ m, m₀ ≤ m → w m ∉ q '' (C n)) : False := by
  obtain ⟨x, rfl⟩ := hq.surjective y
  obtain ⟨n₀, hn₀⟩ := C.exists_mem x
  obtain ⟨m₀, hm₀⟩ := hesc n₀
  have hcl : IsClosed (w '' Set.Ici m₀) := by
    refine closed_of_traces hq C _ ?_
    intro n
    obtain ⟨m₁, hm₁⟩ := hesc n
    refine Set.Finite.isClosed (((Set.finite_Iio m₁).image w).subset ?_)
    rintro _ ⟨⟨m, _, rfl⟩, h2⟩
    refine ⟨m, ?_, rfl⟩
    by_contra h
    exact hm₁ m (not_lt.mp h) h2
  have hmem : q x ∈ w '' Set.Ici m₀ := by
    refine hcl.mem_of_tendsto hw ?_
    filter_upwards [Filter.eventually_ge_atTop m₀] with m hm
    exact ⟨m, hm, rfl⟩
  obtain ⟨m, hm, h⟩ := hmem
  exact hm₀ m hm (h ▸ ⟨x, hn₀, rfl⟩)

/-- Some image of a member of the exhaustion has an interior point. -/
theorem exists_interior {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [FrechetUrysohnSpace Y] [Nonempty Y] {q : X → Y}
    (hq : Topology.IsQuotientMap q) (C : CompactExhaustion X) :
    ∃ n, (interior (q '' (C n))).Nonempty := by
  by_contra hcon
  have hint : ∀ n, interior (q '' (C n)) = ∅ := fun n =>
    Set.not_nonempty_iff_eq_empty.mp (fun h => hcon ⟨n, h⟩)
  have hdense : ∀ n, Dense (q '' (C n))ᶜ := fun n => interior_eq_empty_iff_dense_compl.mp (hint n)
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨x, hx⟩ := hq.surjective y
  obtain ⟨n₀, hn₀⟩ := C.exists_mem x
  have hy : ∀ j, y ∈ q '' (C (n₀ + j)) := fun j => ⟨x, C.subset (Nat.le_add_right n₀ j) hn₀, hx⟩
  have hiso : y ∈ closure ({y}ᶜ : Set Y) := by
    have h0 : interior ({y} : Set Y) = ∅ := by
      refine Set.subset_empty_iff.mp ?_
      rw [← hint (n₀ + 0)]
      exact interior_mono (Set.singleton_subset_iff.mpr (hy 0))
    exact interior_eq_empty_iff_dense_compl.mp h0 y
  obtain ⟨a, ha, hay⟩ := mem_closure_iff_seq_limit.mp hiso
  have hz : ∀ j, ∃ z : ℕ → Y, (∀ k, z k ∈ (q '' (C (n₀ + j)))ᶜ) ∧
      Filter.Tendsto z Filter.atTop (𝓝 (a j)) := fun j =>
    mem_closure_iff_seq_limit.mp (hdense (n₀ + j) (a j))
  choose z hzC hzl using hz
  have hyZ : y ∈ closure (⋃ j, Set.range (z j)) := by
    refine isClosed_closure.mem_of_tendsto hay (Filter.Eventually.of_forall fun j => ?_)
    refine mem_closure_of_tendsto (hzl j) (Filter.Eventually.of_forall fun k => ?_)
    exact Set.mem_iUnion.mpr ⟨j, k, rfl⟩
  obtain ⟨w, hwZ, hwy⟩ := mem_closure_iff_seq_limit.mp hyZ
  refine no_escape hq C w y hwy ?_
  intro N
  have hclosed : IsClosed (⋃ j ∈ Set.Iio N, insert (a j) (Set.range (z j))) :=
    (Set.finite_Iio N).isClosed_biUnion fun j _ => (hzl j).isCompact_insert_range.isClosed
  have hnot : y ∉ ⋃ j ∈ Set.Iio N, insert (a j) (Set.range (z j)) := by
    intro h
    obtain ⟨j, _, h⟩ := Set.mem_iUnion₂.mp h
    rcases h with h | ⟨k, h⟩
    · exact ha j h.symm
    · exact hzC j k (h ▸ hy j)
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hwy.eventually (hclosed.isOpen_compl.mem_nhds hnot))
  refine ⟨m₀, fun m hm hmem => ?_⟩
  obtain ⟨j, k, hjk⟩ := Set.mem_iUnion.mp (hwZ m)
  by_cases hj : j < N
  · exact hm₀ m hm (Set.mem_iUnion₂.mpr ⟨j, hj, Or.inr ⟨k, hjk⟩⟩)
  · have hsub : C N ⊆ C (n₀ + j) := C.subset (by omega)
    exact hzC j k (hjk ▸ Set.image_mono hsub hmem)

/-- At an interior point of the image of a compact set the neighbourhood filter is countably
generated. -/
theorem countable_at_interior {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology X] [T2Space Y] {q : X → Y} (hq : Continuous q) {C : Set X}
    (hC : IsCompact C) {y : Y} (hy : y ∈ interior (q '' C)) : (𝓝 y).IsCountablyGenerated := by
  have hb := TopologicalSpace.isBasis_countableBasis X
  let V : Set (Set X) → Set Y := fun s => interior (q '' C) \ q '' (C \ ⋃₀ s)
  let p : Set (Set X) → Prop := fun s =>
    (s.Finite ∧ s ⊆ TopologicalSpace.countableBasis X) ∧ y ∈ V s
  have hcount : (Set.ofPred p).Countable :=
    (Set.countable_ofPred_finite_subset (TopologicalSpace.countable_countableBasis X)).mono
      fun s hs => hs.1
  have hbasis : (𝓝 y).HasBasis p V := by
    refine ⟨fun W => ⟨fun hW => ?_, ?_⟩⟩
    · obtain ⟨W', hW'W, hW'o, hyW'⟩ := mem_nhds_iff.mp hW
      have hF : IsCompact (C ∩ q ⁻¹' {y}) := hC.inter_right (isClosed_singleton.preimage hq)
      have hFs : C ∩ q ⁻¹' {y} ⊆
          ⋃₀ {u | u ∈ TopologicalSpace.countableBasis X ∧ u ⊆ q ⁻¹' W'} := by
        rintro x ⟨_, hx⟩
        have hxW : x ∈ q ⁻¹' W' := by
          have hx' : q x = y := hx
          change q x ∈ W'
          rw [hx']
          exact hyW'
        obtain ⟨u, hu, hxu, huW⟩ := hb.exists_subset_of_mem_open hxW (hW'o.preimage hq)
        exact ⟨u, ⟨hu, huW⟩, hxu⟩
      rw [Set.sUnion_eq_biUnion] at hFs
      obtain ⟨t, hts, htf, hFt⟩ := hF.elim_finite_subcover_image
        (fun u hu => hb.isOpen hu.1) hFs
      rw [← Set.sUnion_eq_biUnion] at hFt
      refine ⟨t, ⟨⟨htf, fun u hu => (hts hu).1⟩, hy, ?_⟩, ?_⟩
      · rintro ⟨x, ⟨hxC, hxt⟩, hxy⟩
        exact hxt (hFt ⟨hxC, hxy⟩)
      · rintro v ⟨hv, hvt⟩
        obtain ⟨x, hxC, rfl⟩ := interior_subset hv
        have hxt : x ∈ ⋃₀ t := by
          by_contra h
          exact hvt ⟨x, ⟨hxC, h⟩, rfl⟩
        obtain ⟨u, hu, hxu⟩ := hxt
        exact hW'W ((hts hu).2 hxu)
    · rintro ⟨s, ⟨⟨_, hs⟩, hys⟩, hsW⟩
      have hU : IsOpen (⋃₀ s) := isOpen_sUnion fun u hu => hb.isOpen (hs hu)
      have hVo : IsOpen (V s) :=
        isOpen_interior.sdiff ((hC.diff hU).image hq).isClosed
      exact Filter.mem_of_superset (hVo.mem_nhds hys) hsW
  exact Filter.HasCountableBasis.isCountablyGenerated ⟨hbasis, hcount⟩

end Mo364611Changed

open OMA.S_mo_364611 Mo364611Changed Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364611.main) := by
  rintro ⟨X, Y, _, _, q, _, _, _, _, hq, _, _, h⟩
  obtain ⟨n, y, hy⟩ := exists_interior hq (CompactExhaustion.choice X)
  exact h y (countable_at_interior hq.continuous ((CompactExhaustion.choice X).isCompact n) hy)
