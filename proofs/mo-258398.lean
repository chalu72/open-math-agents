import OMAStatements.S_mo_258398

import Mathlib

/-!
# MathOverflow 258398: regularity via opens V, W with x ∈ V, V ∩ W = ∅, U ∪ W = X

Both directions from the closed-neighbourhood characterisation of regular spaces.
-/

namespace MO258398Corrected
open OMA.S_mo_258398



end MO258398Corrected

open OMA.S_mo_258398 MO258398Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_258398.main := by
  intro X _
  constructor
  · intro hreg x U hU hx
    obtain ⟨t, ht, htc, htU⟩ := _root_.exists_mem_nhds_isClosed_subset (hU.mem_nhds hx)
    refine ⟨interior t, tᶜ, isOpen_interior, htc.isOpen_compl,
      mem_interior_iff_mem_nhds.mpr ht, ?_, ?_⟩
    · ext y
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
        not_and, not_not]
      exact fun hy => interior_subset hy
    · ext y
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
      by_cases hy : y ∈ t
      · exact Or.inl (htU hy)
      · exact Or.inr hy
  · intro h
    refine RegularSpace.of_exists_mem_nhds_isClosed_subset ?_
    intro x s hs
    obtain ⟨V, W, hV, hW, hxV, hVW, hUW⟩ :=
      h x (interior s) isOpen_interior (mem_interior_iff_mem_nhds.mpr hs)
    refine ⟨Wᶜ, ?_, hW.isClosed_compl, ?_⟩
    · refine Filter.mem_of_superset (hV.mem_nhds hxV) ?_
      intro y hy hyW
      have : y ∈ V ∩ W := ⟨hy, hyW⟩
      rw [hVW] at this
      exact this
    · intro y hy
      have hu : y ∈ interior s ∪ W := by rw [hUW]; exact Set.mem_univ y
      rcases hu with hu | hu
      · exact interior_subset hu
      · exact absurd hu hy
