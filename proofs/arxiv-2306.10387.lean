import OMAStatements.S_arxiv_2306_10387

import Mathlib

/-!
# arXiv:2306.10387, Proposition 1.10 with the condition 2^n ≥ k − 1

Lower bound: if an externally saturated family F had fewer than k − 1 members, no family `insert X F` could contain a
k-antichain, so every set A ∪ T with T ⊆ Base would lie in F. These are 2^n distinct sets, so |F| ≥ 2^n ≥ k − 1.

Existence: N = n + 1 + (k − 1), A = {a} with a the element of index n. Take k − 1 distinct subsets T_i of Base and put
G_i = T_i ∪ {p_i}, where p_i is a private element of index n + 1 + i. The family F = {G_i} has k − 1 members, so it has no
k-antichain. Every set X of the tested face contains a and no p_i, so X is incomparable to every G_i, and the G_i are pairwise
incomparable; hence `insert X F` is a k-antichain. The traces G_i ∩ Base = T_i are distinct.
-/

namespace Arxiv230610387Corrected
open OMA.S_arxiv_2306_10387 OMA.S_arxiv_2306_10387

theorem p190_mem_base {n N : ℕ} (x : Fin N) : x ∈ Base n N ↔ x.val < n := by
  unfold Base
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ x, h⟩⟩

theorem p190_base_card {n N : ℕ} (h : n ≤ N) : (Base n N).card = n := by
  have e : Base n N = Finset.univ.map (Fin.castLEEmb h) := by
    ext x
    rw [p190_mem_base, Finset.mem_map]
    constructor
    · intro hx
      exact ⟨⟨x.val, hx⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · rintro ⟨y, -, rfl⟩
      exact y.isLt
  rw [e, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem p190_card_of_antichain {N k : ℕ} {F : Finset (Finset (Fin N))}
    (h : HasAntichain k F) : k ≤ F.card := by
  obtain ⟨H, hH, hc, -⟩ := h
  rw [← hc]
  exact Finset.card_le_card hH

theorem p190_lower {n k N : ℕ} (hk : k - 1 ≤ 2 ^ n) (hN : n ≤ N)
    (F : Finset (Finset (Fin N))) (hF : External n k F) : k - 1 ≤ F.card := by
  obtain ⟨A, hA, -, hsat, -⟩ := hF
  by_contra hlt
  have hall : (Base n N).powerset.image (fun T => A ∪ T) ⊆ F := by
    intro X hX
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hX
    rw [Finset.mem_powerset] at hT
    by_contra hXF
    have h1 := p190_card_of_antichain (hsat (A ∪ T) Finset.subset_union_left
      (Finset.union_subset_union (Finset.Subset.refl A) hT) hXF)
    have h2 := Finset.card_insert_le (A ∪ T) F
    omega
  have hcard := Finset.card_le_card hall
  rw [Finset.card_image_of_injOn, Finset.card_powerset, p190_base_card hN] at hcard
  · omega
  · intro S hS T hT hST
    have hS' := Finset.mem_powerset.mp (Finset.mem_coe.mp hS)
    have hT' := Finset.mem_powerset.mp (Finset.mem_coe.mp hT)
    have hST' : A ∪ S = A ∪ T := hST
    have key : ∀ U V : Finset (Fin N), U ⊆ Base n N → A ∪ U = A ∪ V → U ⊆ V := by
      intro U V hU hUV x hx
      have hx' : x ∈ A ∪ V := hUV ▸ Finset.mem_union_right A hx
      rcases Finset.mem_union.mp hx' with h | h
      · exact absurd (hU hx) (Finset.disjoint_left.mp hA h)
      · exact h
    exact Finset.Subset.antisymm (key S T hS' hST') (key T S hT' hST'.symm)

theorem p190_exists {n k : ℕ} (h2 : 2 ≤ k) (hk : k - 1 ≤ 2 ^ n) :
    ∃ N, n ≤ N ∧ ∃ F : Finset (Finset (Fin N)), External n k F ∧ F.card = k - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hk ⊢
  have hN : n ≤ n + 1 + m := by omega
  refine ⟨n + 1 + m, hN, ?_⟩
  have hc : m ≤ (Base n (n + 1 + m)).powerset.card := by
    rw [Finset.card_powerset, p190_base_card hN]
    exact hk
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hc
  let T : Fin m → Finset (Fin (n + 1 + m)) := fun i => ((S.equivFinOfCardEq hSc).symm i).val
  have hTinj : Function.Injective T := fun i j hij =>
    (S.equivFinOfCardEq hSc).symm.injective (Subtype.ext hij)
  have hT : ∀ i x, x ∈ T i → x.val < n := by
    intro i x hx
    have h := Finset.mem_powerset.mp (hS ((S.equivFinOfCardEq hSc).symm i).property)
    exact (p190_mem_base x).mp (h hx)
  let p : Fin m → Fin (n + 1 + m) := fun i => ⟨n + 1 + i.val, by have := i.isLt; omega⟩
  have hp : ∀ i, (p i).val = n + 1 + i.val := fun i => rfl
  let a : Fin (n + 1 + m) := ⟨n, by omega⟩
  have ha : a.val = n := rfl
  let G : Fin m → Finset (Fin (n + 1 + m)) := fun i => insert (p i) (T i)
  have hG : ∀ i x, x ∈ G i ↔ x = p i ∨ x ∈ T i := fun i x => Finset.mem_insert
  clear_value T p a G
  have hpG : ∀ i j, p i ∈ G j → i = j := by
    intro i j h
    rcases (hG j (p i)).mp h with h | h
    · have h' := congrArg Fin.val h
      rw [hp, hp] at h'
      exact Fin.ext (by omega)
    · have h' := hT j _ h
      rw [hp] at h'
      omega
  have hself : ∀ i, p i ∈ G i := fun i => (hG i _).mpr (Or.inl rfl)
  have haG : ∀ i, a ∉ G i := by
    intro i h
    rcases (hG i a).mp h with h | h
    · have h' := congrArg Fin.val h
      rw [hp, ha] at h'
      omega
    · have h' := hT i _ h
      omega
  have hGinj : Function.Injective G := fun i j hij => hpG i j (hij ▸ hself i)
  have htrace : ∀ i, G i ∩ Base n (n + 1 + m) = T i := by
    intro i
    ext x
    rw [Finset.mem_inter, hG, p190_mem_base]
    constructor
    · rintro ⟨rfl | h, hx⟩
      · rw [hp] at hx
        omega
      · exact h
    · intro h
      exact ⟨Or.inr h, hT i x h⟩
  have hFc : (Finset.univ.image G).card = m := by
    rw [Finset.card_image_of_injective _ hGinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨Finset.univ.image G, ⟨{a}, ?_, ?_, ?_, ?_⟩, hFc⟩
  · rw [Finset.disjoint_singleton_left, p190_mem_base, ha]
    exact Nat.lt_irrefl n
  · intro h
    have := p190_card_of_antichain h
    omega
  · intro X haX hX hXF
    have haX' : a ∈ X := haX (Finset.mem_singleton_self a)
    have hpX : ∀ i, p i ∉ X := by
      intro i h
      rcases Finset.mem_union.mp (hX h) with h | h
      · have h' := congrArg Fin.val (Finset.mem_singleton.mp h)
        rw [hp, ha] at h'
        omega
      · have h' := (p190_mem_base _).mp h
        rw [hp] at h'
        omega
    refine ⟨insert X (Finset.univ.image G), Finset.Subset.refl _, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hXF, hFc]
    · intro U hU V hV hne hUV
      rcases Finset.mem_insert.mp hU with rfl | hU
      · rcases Finset.mem_insert.mp hV with rfl | hV
        · exact hne rfl
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hV
          exact haG j (hUV haX')
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hU
        rcases Finset.mem_insert.mp hV with rfl | hV
        · exact hpX i (hUV (hself i))
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hV
          exact hne (congrArg G (hpG i j (hUV (hself i))))
  · intro X hX Y hY hXY
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hY
    rw [htrace, htrace] at hXY
    exact congrArg G (hTinj hXY)

end Arxiv230610387Corrected

open OMA.S_arxiv_2306_10387 Arxiv230610387Corrected OMA.S_arxiv_2306_10387 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_10387.main := by
  intro n k h2 hk
  exact ⟨p190_exists h2 hk, fun N hN F hF => p190_lower hk hN F hF⟩
