import OMAStatements.S_mo_106892

import Mathlib

/-!
# Conjunctions of comparisons that define a strict partial order on tuples

The classification is from a comment by siddsg7 in issue 216945.
Irreflexive iff E has a directed cycle: along a cycle x would decrease strictly; if E is acyclic, x_a := the
number of indices from which a is reachable satisfies x_i < x_j for every edge.
Transitive iff E ⊆ E ∘ E: with an intermediate index k one has x_i < y_k < z_j; conversely, for an edge (i, j)
that is not a composition, x = 2 at i and 0 elsewhere, y = 3 on the out-neighbours of i and 1 elsewhere,
z = 4 on the indices reachable from i in two steps and 2 elsewhere satisfy x ≺ y ≺ z but x_i = z_j.
-/

namespace Mo106892Corrected
open OMA.S_mo_106892

-- MODULE 1: the old statement; a cycle forbids rel E x x; an acyclic E has a tuple with rel E x x
theorem p455_old : ∀ a b c d : ℝ, a ≤ b → c ≤ d → (b < c ↔ a < c ∧ a < d ∧ b < c ∧ b < d) := by
  intro a b c d hab hcd
  constructor
  · intro h
    exact ⟨lt_of_le_of_lt hab h, lt_of_le_of_lt hab (lt_of_lt_of_le h hcd), h, lt_of_lt_of_le h hcd⟩
  · intro h
    exact h.2.2.1

theorem p455_chain {n : ℕ} (E : Finset (Fin n × Fin n)) (x : Fin n → ℕ) (h : rel E x x) (a b : Fin n)
    (hab : Relation.TransGen (fun a b => (a, b) ∈ E) a b) : x a < x b := by
  induction hab with
  | single h1 => exact h _ h1
  | tail _ h2 ih => exact lt_trans ih (h _ h2)

theorem p455_acyclic {n : ℕ} (E : Finset (Fin n × Fin n))
    (hno : ∀ i, ¬ Relation.TransGen (fun a b => (a, b) ∈ E) i i) : ∃ x : Fin n → ℕ, rel E x x := by
  classical
  refine ⟨fun a => (Finset.univ.filter (fun c => Relation.TransGen (fun a b => (a, b) ∈ E) c a)).card, ?_⟩
  intro p hp
  have hp' : (p.1, p.2) ∈ E := hp
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.TransGen.single hp'⟩,
      fun h => hno p.1 (Finset.mem_filter.mp h).2⟩
  · intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, Relation.TransGen.tail hc.2 hp'⟩

-- MODULE 2: E ⊆ E ∘ E gives transitivity; an edge without a two-edge path gives an explicit failure of transitivity
theorem p455_trans {n : ℕ} (E : Finset (Fin n × Fin n)) (hc : ∀ p ∈ E, ∃ k, (p.1, k) ∈ E ∧ (k, p.2) ∈ E)
    (x y z : Fin n → ℕ) (hxy : rel E x y) (hyz : rel E y z) : rel E x z := by
  intro p hp
  obtain ⟨k, h1, h2⟩ := hc p hp
  exact lt_trans (hxy (p.1, k) h1) (hyz (k, p.2) h2)

theorem p455_nec {n : ℕ} (E : Finset (Fin n × Fin n)) (ht : ∀ x y z, rel E x y → rel E y z → rel E x z) :
    ∀ p ∈ E, ∃ k, (p.1, k) ∈ E ∧ (k, p.2) ∈ E := by
  classical
  intro p hp
  by_contra hno
  have hno' : ¬ ∃ a, (p.1, a) ∈ E ∧ (a, p.2) ∈ E := hno
  have hxy : rel E (fun a => if a = p.1 then 2 else 0) (fun b => if (p.1, b) ∈ E then 3 else 1) := by
    intro q hq
    have hq' : (q.1, q.2) ∈ E := hq
    show (if q.1 = p.1 then 2 else 0) < (if (p.1, q.2) ∈ E then 3 else 1)
    by_cases h1 : q.1 = p.1
    · have h2 : (p.1, q.2) ∈ E := by
        rw [← h1]
        exact hq'
      rw [if_pos h1, if_pos h2]
      omega
    · rw [if_neg h1]
      split_ifs <;> omega
  have hyz : rel E (fun b => if (p.1, b) ∈ E then 3 else 1)
      (fun b => if ∃ a, (p.1, a) ∈ E ∧ (a, b) ∈ E then 4 else 2) := by
    intro q hq
    have hq' : (q.1, q.2) ∈ E := hq
    show (if (p.1, q.1) ∈ E then 3 else 1) < (if ∃ a, (p.1, a) ∈ E ∧ (a, q.2) ∈ E then 4 else 2)
    by_cases h1 : (p.1, q.1) ∈ E
    · rw [if_pos h1, if_pos ⟨q.1, h1, hq'⟩]
      omega
    · rw [if_neg h1]
      split_ifs <;> omega
  have h := ht _ _ _ hxy hyz p hp
  have h' : (if p.1 = p.1 then 2 else 0) < (if ∃ a, (p.1, a) ∈ E ∧ (a, p.2) ∈ E then 4 else 2) := h
  rw [if_pos rfl, if_neg hno'] at h'
  omega

end Mo106892Corrected

open OMA.S_mo_106892 Mo106892Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_106892.main := by
  refine ⟨p455_old, ?_⟩
  intro n E
  constructor
  · rintro ⟨hirr, htr⟩
    refine ⟨?_, p455_nec E htr⟩
    by_contra hno
    obtain ⟨x, hx⟩ := p455_acyclic E (fun i hi => hno ⟨i, hi⟩)
    exact hirr x hx
  · rintro ⟨⟨i, hi⟩, hc⟩
    exact ⟨fun x hx => lt_irrefl _ (p455_chain E x hx i i hi), p455_trans E hc⟩
