import OMAStatements.S_mo_160801

import Mathlib

/-!
# MathOverflow 160801 with odd girth at least 5: balanced blow-ups of the 5-cycle refute the claim

Take k = 5 and eps = 1/100. For m = N + 1 let G be the graph on Fin 5 × ZMod m in which (i, a) and (j, b) are
adjacent iff j = i + 1 or i = j + 1. It has n = 5m vertices and every degree is at least m, so n ≤ 500·deg.
Odd girth: along a walk the first coordinate changes by ±1 at each step, so a closed walk of odd length has a net
winding σ that is odd and divisible by 5, hence the length is at least |σ| ≥ 5.
Vertices: a set R with |R| ≤ n/100 < m misses a vertex in each of the five parts; these five vertices form a
5-cycle, which has no proper 2-colouring.
Edges: for a, b in ZMod m the vertices (0,a), (1,b), (2,a), (3,b), (4,a+b) form a 5-cycle, and each of its edges
determines (a, b); so the m² cycles are pairwise edge-disjoint, and a set F of edges meeting all of them has
|F| ≥ m² > n²/100.
-/

namespace Mo160801Changed
open OMA.S_mo_160801

-- Small facts about Fin 5 and Bool.
theorem mo160801_fin_ne : ∀ i : Fin 5, i ≠ i + 1 := by decide

theorem mo160801_fin_val : ∀ i j : Fin 5, j = i + 1 → (j : ℕ) = ((i : ℕ) + 1) % 5 := by decide

theorem mo160801_fin_two : ∀ j j' : Fin 5, j = j' + 1 → j + 1 = j' → False := by decide

-- A 5-cycle has no proper colouring with two colours.
theorem mo160801_bool : ∀ x0 x1 x2 x3 x4 : Bool,
    x0 ≠ x1 → x1 ≠ x2 → x2 ≠ x3 → x3 ≠ x4 → x4 ≠ x0 → False := by
  intro x0 x1 x2 x3 x4
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> decide

-- The balanced blow-up of the 5-cycle: vertices (i, a) with i in Fin 5 and a in ZMod m;
-- (i, a) and (j, b) are adjacent iff j = i + 1 or i = j + 1.
def mo160801_G (m : ℕ) : SimpleGraph (Fin 5 × ZMod m) where
  Adj u v := v.1 = u.1 + 1 ∨ u.1 = v.1 + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with h | h <;> exact mo160801_fin_ne u.1 h⟩

theorem mo160801_adj (m : ℕ) (i : Fin 5) (a b : ZMod m) :
    (mo160801_G m).Adj (i, a) (i + 1, b) := Or.inl rfl

-- Winding number of a walk: an integer congruent to the difference of the part indices mod 5,
-- bounded by the length and of the same parity as the length.
theorem mo160801_walk (m : ℕ) (u v : Fin 5 × ZMod m) (w : (mo160801_G m).Walk u v) :
    ∃ σ : ℤ, (5 : ℤ) ∣ σ - (((v.1 : ℕ) : ℤ) - ((u.1 : ℕ) : ℤ)) ∧ -(w.length : ℤ) ≤ σ ∧
      σ ≤ (w.length : ℤ) ∧ (2 : ℤ) ∣ σ - (w.length : ℤ) := by
  induction w with
  | nil =>
    rw [SimpleGraph.Walk.length_nil]
    exact ⟨0, by omega, by omega, by omega, by omega⟩
  | @cons x y z h p ih =>
    obtain ⟨σ, h1, h2, h3, h4⟩ := ih
    rw [SimpleGraph.Walk.length_cons]
    have hadj : y.1 = x.1 + 1 ∨ x.1 = y.1 + 1 := h
    rcases hadj with h' | h'
    · have e := mo160801_fin_val _ _ h'
      refine ⟨σ + 1, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> omega
    · have e := mo160801_fin_val _ _ h'
      refine ⟨σ - 1, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> omega

-- Odd girth at least 5.
theorem mo160801_girth (m : ℕ) : OddGirthAtLeast (mo160801_G m) 5 := by
  intro v w hodd
  obtain ⟨σ, h1, h2, h3, h4⟩ := mo160801_walk m v v w
  obtain ⟨t, ht⟩ := hodd
  omega

-- Every degree is at least m.
theorem mo160801_deg (m : ℕ) [NeZero m] [DecidableRel (mo160801_G m).Adj]
    (v : Fin 5 × ZMod m) : m ≤ (mo160801_G m).degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (ZMod m)))
    (t := (mo160801_G m).neighborFinset v) (fun a => (v.1 + 1, a))
    (fun a _ => Finset.mem_coe.2 ((SimpleGraph.mem_neighborFinset _ _ _).2 (Or.inl rfl)))
    (fun a _ b _ hab => (Prod.mk.inj hab).2)
  rwa [Finset.card_univ, ZMod.card] at h

-- A set of fewer than m vertices misses a vertex of every part.
theorem mo160801_part (m : ℕ) [NeZero m] (R : Finset (Fin 5 × ZMod m)) (hR : R.card < m)
    (i : Fin 5) : ∃ a : ZMod m, (i, a) ∉ R := by
  by_contra hcon
  have hall : ∀ a : ZMod m, (i, a) ∈ R := fun a => by
    by_contra ha
    exact hcon ⟨a, ha⟩
  have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (ZMod m))) (t := R)
    (fun a => (i, a)) (fun a _ => Finset.mem_coe.2 (hall a))
    (fun a _ b _ hab => (Prod.mk.inj hab).2)
  rw [Finset.card_univ, ZMod.card] at h
  omega

-- Vertex alternative: deleting fewer than m vertices leaves a 5-cycle.
theorem mo160801_vertex (m : ℕ) [NeZero m] (R : Finset (Fin 5 × ZMod m)) (hR : R.card < m) :
    ¬ BipartiteOff (mo160801_G m) R := by
  rintro ⟨c, hc⟩
  obtain ⟨a0, h0⟩ := mo160801_part m R hR 0
  obtain ⟨a1, h1⟩ := mo160801_part m R hR 1
  obtain ⟨a2, h2⟩ := mo160801_part m R hR 2
  obtain ⟨a3, h3⟩ := mo160801_part m R hR 3
  obtain ⟨a4, h4⟩ := mo160801_part m R hR 4
  exact mo160801_bool _ _ _ _ _ (hc _ _ h0 h1 (mo160801_adj m 0 a0 a1))
    (hc _ _ h1 h2 (mo160801_adj m 1 a1 a2)) (hc _ _ h2 h3 (mo160801_adj m 2 a2 a3))
    (hc _ _ h3 h4 (mo160801_adj m 3 a3 a4)) (hc _ _ h4 h0 (mo160801_adj m 4 a4 a0))

-- The 5-cycle C(a, b): (0, a), (1, b), (2, a), (3, b), (4, a + b).
def mo160801_P {m : ℕ} (a b : ZMod m) (j : Fin 5) : ZMod m :=
  if j = 0 then a else if j = 1 then b else if j = 2 then a else if j = 3 then b else a + b

-- Its j-th edge.
def mo160801_E {m : ℕ} (a b : ZMod m) (j : Fin 5) : Sym2 (Fin 5 × ZMod m) :=
  s((j, mo160801_P a b j), (j + 1, mo160801_P a b (j + 1)))

-- The cycles C(a, b) are pairwise edge-disjoint: an edge determines (a, b).
theorem mo160801_E_inj {m : ℕ} (a b a' b' : ZMod m) (j j' : Fin 5)
    (h : mo160801_E a b j = mo160801_E a' b' j') : a = a' ∧ b = b' := by
  unfold mo160801_E at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨hj, hx⟩ := Prod.mk.inj h1
    obtain ⟨-, hy⟩ := Prod.mk.inj h2
    subst hj
    fin_cases j
    · have hx' : a = a' := hx
      have hy' : b = b' := hy
      exact ⟨hx', hy'⟩
    · have hx' : b = b' := hx
      have hy' : a = a' := hy
      exact ⟨hy', hx'⟩
    · have hx' : a = a' := hx
      have hy' : b = b' := hy
      exact ⟨hx', hy'⟩
    · have hx' : b = b' := hx
      have hy' : a + b = a' + b' := hy
      subst hx'
      exact ⟨add_right_cancel hy', rfl⟩
    · have hx' : a + b = a' + b' := hx
      have hy' : a = a' := hy
      subst hy'
      exact ⟨rfl, add_left_cancel hx'⟩
  · exact (mo160801_fin_two j j' (Prod.mk.inj h1).1 (Prod.mk.inj h2).1).elim

-- If a colouring is proper off F, every cycle C(a, b) has an edge in F.
theorem mo160801_edge_in (m : ℕ) (F : Finset (Sym2 (Fin 5 × ZMod m)))
    (c : Fin 5 × ZMod m → Bool)
    (hc : ∀ u v : Fin 5 × ZMod m, (mo160801_G m).Adj u v → s(u, v) ∉ F → c u ≠ c v)
    (a b : ZMod m) : ∃ j : Fin 5, mo160801_E a b j ∈ F := by
  by_contra hcon
  have key : ∀ j : Fin 5,
      c (j, mo160801_P a b j) ≠ c (j + 1, mo160801_P a b (j + 1)) :=
    fun j => hc _ _ (mo160801_adj m j _ _) (fun hj => hcon ⟨j, hj⟩)
  exact mo160801_bool _ _ _ _ _ (key 0) (key 1) (key 2) (key 3) (key 4)

-- Edge alternative: fewer than m * m deleted edges cannot meet all m * m cycles.
theorem mo160801_edge (m : ℕ) [NeZero m] (F : Finset (Sym2 (Fin 5 × ZMod m)))
    (hF : F.card < m * m) : ¬ BipartiteOffEdges (mo160801_G m) F := by
  rintro ⟨c, hc⟩
  choose jf hjf using fun p : ZMod m × ZMod m => mo160801_edge_in m F c hc p.1 p.2
  have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (ZMod m × ZMod m)))
    (t := F) (fun p => mo160801_E p.1 p.2 (jf p)) (fun p _ => Finset.mem_coe.2 (hjf p))
    (fun p _ q _ hpq => Prod.ext (mo160801_E_inj _ _ _ _ _ _ hpq).1
      (mo160801_E_inj _ _ _ _ _ _ hpq).2)
  rw [Finset.card_univ, Fintype.card_prod, ZMod.card] at h
  exact absurd h (not_le.2 hF)

end Mo160801Changed

open OMA.S_mo_160801 Mo160801Changed in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160801.main) := by
  intro h
  obtain ⟨N, hN⟩ := h 5 le_rfl (1 / 100) (by norm_num)
  classical
  have hcard : Fintype.card (Fin 5 × ZMod (N + 1)) = 5 * (N + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have key := hN (Fin 5 × ZMod (N + 1)) (mo160801_G (N + 1)) (by rw [hcard]; omega)
    (mo160801_girth (N + 1))
    (fun v => by
      rw [hcard]
      have hd := mo160801_deg (N + 1) v
      omega)
  rcases key with ⟨R, hR, hb⟩ | ⟨F, hF, hb⟩
  · rw [hcard] at hR
    push_cast at hR
    have hlt : R.card < N + 1 := by
      have hr : (R.card : ℝ) < ((N + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hr
    exact mo160801_vertex (N + 1) R hlt hb
  · rw [hcard] at hF
    push_cast at hF
    have hlt : F.card < (N + 1) * (N + 1) := by
      have hr : (F.card : ℝ) < (((N + 1) * (N + 1) : ℕ) : ℝ) := by
        push_cast
        nlinarith
      exact_mod_cast hr
    exact mo160801_edge (N + 1) F hlt hb
