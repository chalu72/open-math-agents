import OMAStatements.S_mo_309137

import Mathlib

/-!
# MathOverflow 309137: connected graphs with every edge in a vee and many private neighbours

Two cliques on n + 3 vertices joined by a perfect matching.
-/

namespace MO309137Corrected
open OMA.S_mo_309137 Finset

/-- Two cliques on `Fin m` (indexed by a Boolean) joined by the perfect matching `(i, false) ~ (i, true)`. -/
def p136G (m : ℕ) : SimpleGraph (Fin m × Bool) where
  Adj p q := (p.2 = q.2 ∧ p.1 ≠ q.1) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)
  symm := by
    refine ⟨fun p q h => ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, fun e => h2 e.symm⟩
    · exact Or.inr ⟨h1.symm, fun e => h2 e.symm⟩
  loopless := by
    refine ⟨fun p h => ?_⟩
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2 rfl
    · exact h2 rfl

theorem p136_adj {m : ℕ} (p q : Fin m × Bool) :
    (p136G m).Adj p q ↔ (p.2 = q.2 ∧ p.1 ≠ q.1) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2) := Iff.rfl

theorem p136_bool_ne {c d e : Bool} (h1 : d ≠ c) (h2 : e ≠ c) : e = d := by
  cases c <;> cases d <;> cases e <;> simp_all

theorem p136_other (n : ℕ) (i : Fin (n + 3)) : ∃ k : Fin (n + 3), k ≠ i := by
  by_cases h : i.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by rw [Fin.ext_iff] at e; simp at e; omega⟩
  · exact ⟨⟨0, by omega⟩, fun e => by rw [Fin.ext_iff] at e; simp at e; omega⟩

theorem p136_connected (n : ℕ) : (p136G (n + 3)).Connected := by
  have hreach : ∀ p q : Fin (n + 3) × Bool, (p136G (n + 3)).Reachable p q := by
    rintro ⟨i, c⟩ ⟨j, d⟩
    have step1 : (p136G (n + 3)).Reachable (i, c) (i, d) := by
      by_cases hcd : c = d
      · rw [hcd]
      · exact SimpleGraph.Adj.reachable (Or.inr ⟨rfl, hcd⟩)
    have step2 : (p136G (n + 3)).Reachable (i, d) (j, d) := by
      by_cases hij : i = j
      · rw [hij]
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hij⟩)
    exact step1.trans step2
  exact SimpleGraph.Connected.mk hreach

theorem p136_vees (n : ℕ) : AllEdgesInVees (p136G (n + 3)) := by
  rintro ⟨i, c⟩ ⟨j, d⟩ h
  rw [p136_adj] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- clique edge: z = (i, !c)
    simp only at h1 h2
    subst h1
    refine ⟨(i, !c), ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
    · intro e; simp only [Prod.mk.injEq] at e; cases c <;> simp at e
    · intro e; simp only [Prod.mk.injEq] at e; cases c <;> simp at e
    · rw [p136_adj]; right; refine ⟨rfl, ?_⟩; cases c <;> simp
    · rw [p136_adj]; simp only
      rintro (⟨e1, _⟩ | ⟨e1, _⟩)
      · cases c <;> simp at e1
      · exact h2 e1.symm
  · -- matching edge: z = (k, c) with k ≠ i
    simp only at h1 h2
    subst h1
    obtain ⟨k, hk⟩ := p136_other n i
    refine ⟨(k, c), ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
    · intro e; simp only [Prod.mk.injEq] at e; exact hk e.1
    · intro e; simp only [Prod.mk.injEq] at e; exact hk e.1
    · rw [p136_adj]; left; exact ⟨rfl, fun e => hk e.symm⟩
    · rw [p136_adj]; simp only
      rintro (⟨e1, _⟩ | ⟨e1, _⟩)
      · exact h2 e1.symm
      · exact hk e1.symm

theorem p136_mem_pn {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V) (x z : V) :
    z ∈ privateNeighbors G S x ↔ z ∉ S ∧ G.Adj z x ∧ ∀ y ∈ S, G.Adj z y → y = x := by
  classical
  show z ∈ Finset.filter _ Finset.univ ↔ _
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

theorem p136_private (n : ℕ) (S : Finset (Fin (n + 3) × Bool))
    (hS : Independent (p136G (n + 3)) S) (i j : Fin (n + 3)) (c d : Bool)
    (hp : (i, c) ∈ S) (hq : (j, d) ∈ S) (hij : i ≠ j) (hcd : c ≠ d) (k : Fin (n + 3))
    (hki : k ≠ i) (hkj : k ≠ j) : (k, c) ∈ privateNeighbors (p136G (n + 3)) S (i, c) := by
  rw [p136_mem_pn]
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    exact hS (k, c) hz (i, c) hp (Or.inl ⟨rfl, hki⟩)
  · exact Or.inl ⟨rfl, hki⟩
  · rintro ⟨l, e⟩ hy hadj
    rw [p136_adj] at hadj
    simp only at hadj
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1] at hy ⊢
      by_contra hne
      have hli : l ≠ i := by
        intro e'; apply hne; rw [e']
      exact hS (l, c) hy (i, c) hp (Or.inl ⟨rfl, hli⟩)
    · rw [← h1] at hy
      have hed : e = d := p136_bool_ne (fun x => hcd x.symm) (fun x => h2 x.symm)
      rw [hed] at hy
      exact (hS (k, d) hy (j, d) hq (Or.inl ⟨rfl, hkj⟩)).elim

theorem p136_main_part (n : ℕ) (S : Finset (Fin (n + 3) × Bool)) (h2 : 2 ≤ S.card)
    (hS : Independent (p136G (n + 3)) S) :
    ∃ a ∈ S, n < (privateNeighbors (p136G (n + 3)) S a).card := by
  obtain ⟨⟨i, c⟩, hp, ⟨j, d⟩, hq, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hna := hS (i, c) hp (j, d) hq
  rw [p136_adj] at hna
  simp only at hna
  have hij : i ≠ j := by
    intro e; subst e
    apply hna; right; refine ⟨rfl, ?_⟩
    intro e'; subst e'; exact hne rfl
  have hcd : c ≠ d := by
    intro e; subst e
    exact hna (Or.inl ⟨rfl, hij⟩)
  refine ⟨(i, c), hp, ?_⟩
  let T : Finset (Fin (n + 3)) := (Finset.univ.erase i).erase j
  have hT : T.card = n + 1 := by
    have h1 : (Finset.univ.erase i).card = n + 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
    have h2 : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨fun e => hij e.symm, Finset.mem_univ j⟩
    show ((Finset.univ.erase i).erase j).card = n + 1
    rw [Finset.card_erase_of_mem h2, h1]; omega
  let emb : Fin (n + 3) ↪ Fin (n + 3) × Bool := ⟨fun k => (k, c), fun a b h => by
    simp only [Prod.mk.injEq] at h; exact h.1⟩
  have hsub : T.map emb ⊆ privateNeighbors (p136G (n + 3)) S (i, c) := by
    intro z hz
    rw [Finset.mem_map] at hz
    obtain ⟨k, hk, rfl⟩ := hz
    have hk' : k ≠ j ∧ k ≠ i := by
      simp only [T, Finset.mem_erase, Finset.mem_univ, and_true] at hk
      exact hk
    exact p136_private n S hS i j c d hp hq hij hcd k hk'.2 hk'.1
  have := Finset.card_le_card hsub
  rw [Finset.card_map, hT] at this
  omega

theorem p136_exists_indep (n : ℕ) :
    ∃ S : Finset (Fin (n + 3) × Bool), 2 ≤ S.card ∧ Independent (p136G (n + 3)) S := by
  have h01 : (⟨0, by omega⟩ : Fin (n + 3)) ≠ ⟨1, by omega⟩ := by
    intro e; rw [Fin.ext_iff] at e; simp at e
  refine ⟨{(⟨0, by omega⟩, false), (⟨1, by omega⟩, true)}, ?_, ?_⟩
  · rw [Finset.card_pair]
    intro e; simp only [Prod.mk.injEq] at e; exact h01 e.1
  · intro x hx y hy hadj
    rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rw [p136_adj] at hadj
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

end MO309137Corrected

open OMA.S_mo_309137 MO309137Corrected Finset in
theorem OMA.solution : type_of% @OMA.S_mo_309137.main := by
  intro n _
  exact ⟨Fin (n + 3) × Bool, inferInstance, p136G (n + 3), p136_connected n, p136_vees n,
    p136_exists_indep n, fun S h2 hS => p136_main_part n S h2 hS⟩
