import OMAStatements.S_mo_306781

import Mathlib

/-!
# A Gray code of the k-subsets of an n-set for every n (revolving-door order)

On subsets of ℕ define G(n, 0) = [∅], G(0, k+1) = [] and
G(n+1, k+1) = G(n, k+1) ++ (G(n, k)).reverse.map (insert n).
By induction on n: the members of G(n, k) are exactly the k-subsets of {0, ..., n-1}, without repetition (the
first block avoids n, the second contains it); the first member is {0, ..., k-1} and the last member of
G(n+1, k+1) is {0, ..., k-1} ∪ {n}; consecutive members s, t satisfy |s \ t| = |t \ s| = 1 - inside the blocks
by induction (the relation is symmetric, so reversal is harmless), and at the junction {0, ..., j, m} against
{0, ..., j-1, m, m+1}, whose differences are {j} and {m+1}. The list is then transferred to Finset (Fin n).
-/

namespace Mo306781Corrected
open OMA.S_mo_306781

/-! ### The revolving-door list of the `k`-subsets of `{0, ..., n - 1}` -/

/-- The revolving-door list: `G n 0 = [∅]`, `G 0 (k + 1) = []` and
`G (n + 1) (k + 1) = G n (k + 1) ++ ((G n k).reverse.map (insert n))`. -/
def p376_G : ℕ → ℕ → List (Finset ℕ)
  | _, 0 => [∅]
  | 0, _ + 1 => []
  | n + 1, k + 1 => p376_G n (k + 1) ++ ((p376_G n k).reverse.map (insert n))

theorem p376_G_zero (n : ℕ) : p376_G n 0 = [∅] := by
  cases n <;> rfl

theorem p376_G_zero_succ (k : ℕ) : p376_G 0 (k + 1) = [] := rfl

theorem p376_G_succ (n k : ℕ) :
    p376_G (n + 1) (k + 1) = p376_G n (k + 1) ++ ((p376_G n k).reverse.map (insert n)) := rfl

theorem p376_notMem (n : ℕ) (s : Finset ℕ) (h : s ⊆ Finset.range n) : n ∉ s :=
  fun hn => Finset.notMem_range_self (h hn)

/-- The members of `G n k` are exactly the `k`-subsets of `{0, ..., n - 1}`. -/
theorem p376_mem (n : ℕ) :
    ∀ (k : ℕ) (s : Finset ℕ), s ∈ p376_G n k ↔ s ⊆ Finset.range n ∧ s.card = k := by
  induction n with
  | zero =>
    intro k s
    cases k with
    | zero =>
      rw [p376_G_zero, List.mem_singleton, Finset.range_zero, Finset.subset_empty,
        Finset.card_eq_zero, and_self]
    | succ k =>
      rw [p376_G_zero_succ, Finset.range_zero, Finset.subset_empty]
      constructor
      · intro h
        exact absurd h List.not_mem_nil
      · rintro ⟨rfl, h⟩
        rw [Finset.card_empty] at h
        omega
  | succ n ih =>
    intro k s
    cases k with
    | zero =>
      rw [p376_G_zero, List.mem_singleton, Finset.card_eq_zero]
      constructor
      · rintro rfl
        exact ⟨Finset.empty_subset _, rfl⟩
      · exact fun h => h.2
    | succ k =>
      rw [p376_G_succ, List.mem_append, List.mem_map, ih]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨t, ht, rfl⟩)
        · exact ⟨h1.trans (Finset.range_subset_range.mpr (Nat.le_succ n)), h2⟩
        · rw [List.mem_reverse, ih] at ht
          refine ⟨?_, ?_⟩
          · rw [Finset.range_add_one]
            exact Finset.insert_subset_insert n ht.1
          · rw [Finset.card_insert_of_notMem (p376_notMem n t ht.1), ht.2]
      · rintro ⟨h1, h2⟩
        by_cases hn : n ∈ s
        · right
          refine ⟨s.erase n, ?_, Finset.insert_erase hn⟩
          rw [List.mem_reverse, ih]
          refine ⟨?_, ?_⟩
          · intro x hx
            rw [Finset.mem_erase] at hx
            have := Finset.mem_range.mp (h1 hx.2)
            rw [Finset.mem_range]
            omega
          · rw [Finset.card_erase_of_mem hn, h2]
            rfl
        · left
          refine ⟨?_, h2⟩
          intro x hx
          have := Finset.mem_range.mp (h1 hx)
          have hx' : x ≠ n := fun e => hn (e ▸ hx)
          rw [Finset.mem_range]
          omega

/-- `G n k` has no repetitions. -/
theorem p376_nodup (n : ℕ) : ∀ k : ℕ, (p376_G n k).Nodup := by
  induction n with
  | zero =>
    intro k
    cases k with
    | zero =>
      rw [p376_G_zero]
      exact List.nodup_singleton _
    | succ k =>
      rw [p376_G_zero_succ]
      exact List.nodup_nil
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      rw [p376_G_zero]
      exact List.nodup_singleton _
    | succ k =>
      rw [p376_G_succ, List.nodup_append]
      refine ⟨ih (k + 1), ?_, ?_⟩
      · refine List.Nodup.map_on ?_ (List.nodup_reverse.mpr (ih k))
        intro x hx y hy hxy
        rw [List.mem_reverse, p376_mem] at hx hy
        rw [← Finset.erase_insert (p376_notMem n x hx.1), hxy,
          Finset.erase_insert (p376_notMem n y hy.1)]
      · intro a ha b hb e
        rw [List.mem_map] at hb
        obtain ⟨t, _, rfl⟩ := hb
        rw [p376_mem] at ha
        exact p376_notMem n a ha.1 (e ▸ Finset.mem_insert_self n t)

theorem p376_G_gt (n : ℕ) : ∀ k : ℕ, n < k → p376_G n k = [] := by
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      rw [p376_G_succ, ih (k + 1) (by omega), ih k (by omega)]
      rfl

theorem p376_G_self (n : ℕ) : p376_G n n = [Finset.range n] := by
  induction n with
  | zero => rw [p376_G_zero, Finset.range_zero]
  | succ n ih =>
    rw [p376_G_succ, p376_G_gt n (n + 1) (by omega), ih, Finset.range_add_one]
    rfl

/-- The first member of `G n k` is `{0, ..., k - 1}`. -/
theorem p376_head (n : ℕ) : ∀ k : ℕ, k ≤ n → ∃ l, p376_G n k = Finset.range k :: l := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    exact ⟨[], by rw [p376_G_zero, Finset.range_zero]⟩
  | succ n ih =>
    intro k hk
    cases k with
    | zero => exact ⟨[], by rw [p376_G_zero, Finset.range_zero]⟩
    | succ k =>
      rcases Nat.lt_or_ge k n with h | h
      · obtain ⟨l, hl⟩ := ih (k + 1) h
        exact ⟨l ++ (p376_G n k).reverse.map (insert n), by
          rw [p376_G_succ, hl, List.cons_append]⟩
      · obtain rfl : k = n := by omega
        exact ⟨[], p376_G_self (k + 1)⟩

/-- The last member of `G (n + 1) (k + 1)` is `{0, ..., k - 1} ∪ {n}`. -/
theorem p376_last (n k : ℕ) (hk : k ≤ n) :
    ∃ l, p376_G (n + 1) (k + 1) = l ++ [insert n (Finset.range k)] := by
  obtain ⟨l, hl⟩ := p376_head n k hk
  refine ⟨p376_G n (k + 1) ++ l.reverse.map (insert n), ?_⟩
  rw [p376_G_succ, hl, List.reverse_cons, List.map_append, List.append_assoc]
  rfl

/-! ### The chain property -/

/-- One swap between two subsets of `{0, ..., n - 1}` (a symmetric relation). -/
def p376_R (n : ℕ) (s t : Finset ℕ) : Prop :=
  s ⊆ Finset.range n ∧ t ⊆ Finset.range n ∧ (s \ t).card = 1 ∧ (t \ s).card = 1

theorem p376_R_mono (n : ℕ) (s t : Finset ℕ) (h : p376_R n s t) : p376_R (n + 1) s t :=
  ⟨h.1.trans (Finset.range_subset_range.mpr (Nat.le_succ n)),
    h.2.1.trans (Finset.range_subset_range.mpr (Nat.le_succ n)), h.2.2.1, h.2.2.2⟩

theorem p376_R_insert (n : ℕ) (s t : Finset ℕ) (h : p376_R n s t) :
    p376_R (n + 1) (insert n t) (insert n s) := by
  obtain ⟨hs, ht, h1, h2⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.range_add_one]
    exact Finset.insert_subset_insert n ht
  · rw [Finset.range_add_one]
    exact Finset.insert_subset_insert n hs
  · rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem (p376_notMem n t ht)]
    exact h2
  · rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem (p376_notMem n s hs)]
    exact h1

theorem p376_junction0 (m : ℕ) :
    p376_R (m + 1 + 1) (insert m (Finset.range 0)) (insert (m + 1) ∅) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_range] at hx ⊢
    omega
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_range, Finset.notMem_empty, or_false] at hx ⊢
    omega
  · rw [Finset.card_eq_one]
    refine ⟨m, ?_⟩
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_range, Finset.mem_singleton,
      Finset.notMem_empty, or_false]
    omega
  · rw [Finset.card_eq_one]
    refine ⟨m + 1, ?_⟩
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_range, Finset.mem_singleton,
      Finset.notMem_empty, or_false]
    omega

theorem p376_junction (m j : ℕ) (h : j < m) :
    p376_R (m + 1 + 1) (insert m (Finset.range (j + 1)))
      (insert (m + 1) (insert m (Finset.range j))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_range] at hx ⊢
    omega
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_range] at hx ⊢
    omega
  · rw [Finset.card_eq_one]
    refine ⟨j, ?_⟩
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_range, Finset.mem_singleton]
    omega
  · rw [Finset.card_eq_one]
    refine ⟨m + 1, ?_⟩
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_range, Finset.mem_singleton]
    omega

/-- Consecutive members of `G n k` differ by one swap. -/
theorem p376_chain (n : ℕ) : ∀ k : ℕ, k ≤ n → (p376_G n k).IsChain (p376_R n) := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    rw [p376_G_zero]
    exact List.isChain_singleton _
  | succ n ih =>
    intro k hk
    cases k with
    | zero =>
      rw [p376_G_zero]
      exact List.isChain_singleton _
    | succ k =>
      rcases Nat.lt_or_ge k n with h | h
      · have h1 : (p376_G n (k + 1)).IsChain (p376_R (n + 1)) :=
          (ih (k + 1) h).imp (fun s t hst => p376_R_mono n s t hst)
        have h2 : ((p376_G n k).reverse.map (insert n)).IsChain (p376_R (n + 1)) := by
          rw [List.isChain_map, List.isChain_reverse]
          exact (ih k (by omega)).imp (fun s t hst => p376_R_insert n s t hst)
        cases n with
        | zero => omega
        | succ m =>
          obtain ⟨l1, hl1⟩ := p376_last m k (by omega)
          rw [p376_G_succ]
          cases k with
          | zero =>
            rw [hl1] at h1
            rw [hl1, p376_G_zero, List.reverse_singleton, List.map_cons, List.map_nil,
              List.append_assoc, List.singleton_append, List.isChain_append_cons_cons]
            exact ⟨h1, p376_junction0 m, List.isChain_singleton _⟩
          | succ j =>
            obtain ⟨l2, hl2⟩ := p376_last m j (by omega)
            rw [hl1] at h1
            rw [hl2, List.reverse_append, List.reverse_singleton, List.singleton_append,
              List.map_cons] at h2
            rw [hl1, hl2, List.reverse_append, List.reverse_singleton, List.singleton_append,
              List.map_cons, List.append_assoc, List.singleton_append,
              List.isChain_append_cons_cons]
            exact ⟨h1, p376_junction m j (by omega), h2⟩
      · obtain rfl : k = n := by omega
        rw [p376_G_self]
        exact List.isChain_singleton _

/-! ### Transfer to subsets of `Fin n` -/

/-- The subset of `Fin n` with the same elements as `s`. -/
def p376_f (n : ℕ) (s : Finset ℕ) : Finset (Fin n) :=
  Finset.filter (fun i : Fin n => (i : ℕ) ∈ s) Finset.univ

theorem p376_map_f (n : ℕ) (s : Finset ℕ) (h : s ⊆ Finset.range n) :
    Finset.map Fin.valEmbedding (p376_f n s) = s := by
  ext x
  simp only [p376_f, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hx
    exact ⟨⟨x, Finset.mem_range.mp (h hx)⟩, hx, rfl⟩

theorem p376_main (n k : ℕ) (hk : k ≤ n) :
    ∃ l : List (Finset (Fin n)), OMA.S_mo_306781.IsGrayCode n k l := by
  have hmap : ((p376_G n k).map (p376_f n)).map (Finset.map Fin.valEmbedding) = p376_G n k := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (p376_G n k)]
    refine List.map_congr_left (fun s hs => ?_)
    exact p376_map_f n s ((p376_mem n k s).mp hs).1
  refine ⟨(p376_G n k).map (p376_f n), ?_, ?_, ?_⟩
  · refine List.Nodup.of_map (Finset.map Fin.valEmbedding) ?_
    rw [hmap]
    exact p376_nodup n k
  · intro s
    rw [← List.mem_map_of_injective (Finset.map_injective Fin.valEmbedding), hmap, p376_mem,
      Finset.card_map]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact Finset.mem_range.mpr i.isLt
  · have hc : (p376_G n k).IsChain (fun s t : Finset ℕ => (s \ t).card = 1) :=
      (p376_chain n k hk).imp (fun s t hst => hst.2.2.1)
    rw [← hmap, List.isChain_map] at hc
    refine hc.imp (fun s t hst => ?_)
    rw [← Finset.map_sdiff, Finset.card_map] at hst
    exact hst

end Mo306781Corrected

open OMA.S_mo_306781 Mo306781Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_306781.main := by
  intro n k hk
  exact p376_main n k hk
