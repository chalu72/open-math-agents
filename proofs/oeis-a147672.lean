import OMAStatements.S_oeis_a147672

import Mathlib

/-!
# A147672 is the optimal time of the bridge puzzle with crossing times 2^i

Upper bound: an explicit schedule on the persons 0, ..., m - 1 by recursion m → m - 2: {0, 1} cross, 0 returns,
{m - 2, m - 1} cross, 1 returns (cost 2^(m-1) + 5), with the cases m = 1, 2, 3 done directly.

Lower bound for n ≥ 2: weights w = 4, 3, 5, 8, w(i + 4) = w(i + 2) + 2^(i + 3), and the potential
Φ = Σ_{i on the starting side} w(i) + (5 if the torch is on the far side). Every crossing costs at least the drop
of Φ, because w(i) ≤ 5 + 2^i, 5 ≤ w(i) + 2^i and w(i) + w(j) ≤ 5 + 2^j for i < j; these follow from
w(i) + w(i + 1) = 2^(i + 1) + 5 and 3 w(i) ≤ 2^(i + 1) + 9 for i ≥ 2. As Σ_{i < n} w(i) = a(n) + 5 and the torch
ends on the far side, every schedule takes at least a(n). The cases n = 0, 1 are direct.
-/

namespace OeisA147672Corrected
open OMA.S_oeis_a147672

/-- Weights of the persons in the potential used for the lower bound. -/
def p410_w : ℕ → ℕ
  | 0 => 4
  | 1 => 3
  | 2 => 5
  | 3 => 8
  | i + 4 => p410_w (i + 2) + 2 ^ (i + 3)

theorem p410_w_pair : ∀ i : ℕ, p410_w (i + 2) + p410_w (i + 3) = 2 ^ (i + 3) + 5
  | 0 => by decide
  | i + 1 => by
      show p410_w (i + 3) + p410_w (i + 4) = 2 ^ (i + 4) + 5
      have h := p410_w_pair i
      have e : p410_w (i + 4) = p410_w (i + 2) + 2 ^ (i + 3) := rfl
      have p : 2 ^ (i + 4) = 2 * 2 ^ (i + 3) := pow_succ' 2 (i + 3)
      omega

theorem p410_w_ub : ∀ i : ℕ, 3 * p410_w (i + 2) ≤ 2 ^ (i + 3) + 9
  | 0 => by decide
  | 1 => by decide
  | i + 2 => by
      show 3 * p410_w (i + 4) ≤ 2 ^ (i + 5) + 9
      have h := p410_w_ub i
      have e : p410_w (i + 4) = p410_w (i + 2) + 2 ^ (i + 3) := rfl
      have p : 2 ^ (i + 5) = 4 * 2 ^ (i + 3) := by
        rw [pow_succ' 2 (i + 4), pow_succ' 2 (i + 3)]
        omega
      omega

theorem p410_w3 (i : ℕ) (h : 2 ≤ i) : 3 * p410_w i ≤ 2 * 2 ^ i + 9 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  have h1 := p410_w_ub k
  have p : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := pow_succ' 2 (k + 2)
  omega

theorem p410_wp (i : ℕ) (h : 2 ≤ i) : p410_w i + p410_w (i + 1) = 2 * 2 ^ i + 5 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  have h1 := p410_w_pair k
  have p : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := pow_succ' 2 (k + 2)
  show p410_w (k + 2) + p410_w (k + 3) = 2 * 2 ^ (k + 2) + 5
  omega

theorem p410_small (i : ℕ) (h : i < 2) : p410_w i ≤ 4 := by
  interval_cases i <;> decide

theorem p410_A (i : ℕ) : p410_w i ≤ 5 + 2 ^ i := by
  rcases Nat.lt_or_ge i 2 with h | h
  · have h1 := p410_small i h
    have h2 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    omega
  · have h1 := p410_w3 i h
    have h2 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    omega

theorem p410_C (i : ℕ) : 5 ≤ p410_w i + 2 ^ i := by
  rcases Nat.lt_or_ge i 2 with h | h
  · interval_cases i <;> decide
  · have h1 := p410_wp i h
    have h2 := p410_w3 (i + 1) (by omega)
    have p : 2 ^ (i + 1) = 2 * 2 ^ i := pow_succ' 2 i
    have q : 2 ^ 2 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h
    omega

theorem p410_B (i j : ℕ) (hij : i < j) : p410_w i + p410_w j ≤ 5 + 2 ^ j := by
  rcases Nat.lt_or_ge i 2 with h | h
  · rcases Nat.lt_or_ge j 3 with hj | hj
    · interval_cases j <;> interval_cases i <;> decide
    · have h1 := p410_small i h
      have h2 := p410_w3 j (by omega)
      have q : 2 ^ 3 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
      omega
  · rcases Nat.lt_or_ge j (i + 2) with hj | hj
    · have e : j = i + 1 := by omega
      subst e
      have h1 := p410_wp i h
      have p : 2 ^ (i + 1) = 2 * 2 ^ i := pow_succ' 2 i
      omega
    · have h1 := p410_w3 i h
      have h2 := p410_w3 j (by omega)
      have q : 2 ^ (i + 2) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
      have p : 2 ^ (i + 2) = 4 * 2 ^ i := by
        rw [pow_succ' 2 (i + 1), pow_succ' 2 i]
        omega
      have q2 : 2 ^ 2 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h
      omega

theorem p410_sum : ∀ n : ℕ, Finset.sum (Finset.range (n + 2)) p410_w = a (n + 2) + 5
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
      show Finset.sum (Finset.range (n + 4)) p410_w = a (n + 4) + 5
      have e : a (n + 4) = a (n + 2) + 2 ^ (n + 3) + 5 := rfl
      rw [Finset.sum_range_succ, Finset.sum_range_succ, p410_sum n, e]
      have p := p410_w_pair n
      generalize 2 ^ (n + 3) = P at p ⊢
      omega

/-- The two inequalities for a group of one or two persons. -/
theorem p410_group (n : ℕ) (S : Finset (Fin n)) (hne : S.Nonempty) (hc : S.card ≤ 2) :
    Finset.sum S (fun i => p410_w i.val) ≤ 5 + S.sup (fun i => 2 ^ i.val) ∧
    5 ≤ Finset.sum S (fun i => p410_w i.val) + S.sup (fun i => 2 ^ i.val) := by
  have hpos : 0 < S.card := Finset.card_pos.mpr hne
  have h12 : S.card = 1 ∨ S.card = 2 := by omega
  rcases h12 with h1 | h2
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.sum_singleton, Finset.sup_singleton]
    exact ⟨p410_A x.val, p410_C x.val⟩
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
    rw [Finset.sum_pair hxy, Finset.sup_insert, Finset.sup_singleton]
    have hx : 2 ^ x.val ≤ 2 ^ x.val ⊔ 2 ^ y.val := le_sup_left
    have hy : 2 ^ y.val ≤ 2 ^ x.val ⊔ 2 ^ y.val := le_sup_right
    generalize 2 ^ x.val ⊔ 2 ^ y.val = M at hx hy ⊢
    have hC := p410_C y.val
    have hne' : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    rcases Nat.lt_or_ge x.val y.val with hlt | hge
    · have hB := p410_B x.val y.val hlt
      omega
    · have hB := p410_B y.val x.val (by omega)
      omega

/-- The potential. -/
def p410_phi (n : ℕ) (s : BridgeState n) : ℕ :=
  Finset.sum s.left (fun i => p410_w i.val) + (if s.torch = true then 0 else 5)

theorem p410_cross (n : ℕ) (s u : BridgeState n) (c : ℕ) (h : Crossing n s u c) :
    p410_phi n s ≤ p410_phi n u + c := by
  cases h with
  | forth L S hS hne hc =>
      have h1 := Finset.sum_sdiff (f := fun i : Fin n => p410_w i.val) hS
      have h2 := (p410_group n S hne hc).1
      show Finset.sum L (fun i => p410_w i.val) + 0 ≤
        Finset.sum (L \ S) (fun i => p410_w i.val) + 5 + S.sup (fun i => 2 ^ i.val)
      omega
  | back L S hS hne hc =>
      have h1 := Finset.sum_union (f := fun i : Fin n => p410_w i.val) hS.symm
      have h2 := (p410_group n S hne hc).2
      show Finset.sum L (fun i => p410_w i.val) + 5 ≤
        Finset.sum (L ∪ S) (fun i => p410_w i.val) + 0 + S.sup (fun i => 2 ^ i.val)
      omega

theorem p410_sched (n : ℕ) (s t : BridgeState n) (T : ℕ) (h : Schedule n s t T) :
    p410_phi n s ≤ p410_phi n t + T := by
  induction h with
  | done s => exact Nat.le_add_right _ _
  | next s u t c T hc _ ih =>
      have := p410_cross n s u c hc
      omega

theorem p410_cross_pos (n : ℕ) (s u : BridgeState n) (c : ℕ) (h : Crossing n s u c) :
    1 ≤ c := by
  cases h with
  | forth L S hS hne hc =>
      obtain ⟨x, hx⟩ := hne
      have h1 := Finset.le_sup (f := fun i : Fin n => 2 ^ i.val) hx
      have h2 : 1 ≤ 2 ^ x.val := Nat.one_le_two_pow
      exact le_trans h2 h1
  | back L S hS hne hc =>
      obtain ⟨x, hx⟩ := hne
      have h1 := Finset.le_sup (f := fun i : Fin n => 2 ^ i.val) hx
      have h2 : 1 ≤ 2 ^ x.val := Nat.one_le_two_pow
      exact le_trans h2 h1

theorem p410_sched_pos (n : ℕ) (s t : BridgeState n) (T : ℕ) (h : Schedule n s t T) :
    s = t ∨ 1 ≤ T := by
  cases h with
  | done s => exact Or.inl rfl
  | next s u t c T hc _ =>
      have := p410_cross_pos n s u c hc
      exact Or.inr (by omega)

theorem p410_lower (n : ℕ) (b : Bool) (T : ℕ)
    (h : Schedule n ⟨Finset.univ, true⟩ ⟨∅, b⟩ T) : a n ≤ T := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · exact Nat.zero_le _
    · rcases p410_sched_pos 1 _ _ T h with h1 | h1
      · have h2 := congrArg BridgeState.left h1
        have h3 : (0 : Fin 1) ∈ (Finset.univ : Finset (Fin 1)) := Finset.mem_univ _
        have h4 : (Finset.univ : Finset (Fin 1)) = ∅ := h2
        rw [h4] at h3
        exact absurd h3 (Finset.notMem_empty _)
      · exact h1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h1 := p410_sched (k + 2) _ _ T h
    have h2 : p410_phi (k + 2) ⟨Finset.univ, true⟩ = a (k + 2) + 5 := by
      show Finset.sum Finset.univ (fun i : Fin (k + 2) => p410_w i.val) + 0 = a (k + 2) + 5
      rw [Fin.sum_univ_eq_sum_range p410_w (k + 2), p410_sum k]
    have h3 : p410_phi (k + 2) ⟨∅, b⟩ ≤ 5 := by
      show Finset.sum ∅ (fun i : Fin (k + 2) => p410_w i.val) + (if b = true then 0 else 5) ≤ 5
      rw [Finset.sum_empty]
      split_ifs <;> omega
    omega

/-- The persons with numbers below `m`. -/
def p410_L (n m : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => i.val < m)

theorem p410_mem (n m : ℕ) (i : Fin n) : i ∈ p410_L n m ↔ i.val < m := by
  unfold p410_L
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem p410_fw (n : ℕ) (L S L' : Finset (Fin n)) (c T : ℕ) (t : BridgeState n)
    (hS : S ⊆ L) (hne : S.Nonempty) (hc : S.card ≤ 2) (hL : L \ S = L')
    (hcost : S.sup (fun i => 2 ^ i.val) = c) (h : Schedule n ⟨L', false⟩ t T) :
    Schedule n ⟨L, true⟩ t (c + T) := by
  subst hL
  subst hcost
  exact Schedule.next _ _ _ _ _ (Crossing.forth L S hS hne hc) h

theorem p410_bk (n : ℕ) (L S L' : Finset (Fin n)) (c T : ℕ) (t : BridgeState n)
    (hS : Disjoint S L) (hne : S.Nonempty) (hc : S.card ≤ 2) (hL : L ∪ S = L')
    (hcost : S.sup (fun i => 2 ^ i.val) = c) (h : Schedule n ⟨L', true⟩ t T) :
    Schedule n ⟨L, false⟩ t (c + T) := by
  subst hL
  subst hcost
  exact Schedule.next _ _ _ _ _ (Crossing.back L S hS hne hc) h

theorem p410_sup2 (n : ℕ) (x y : Fin n) (h : x.val ≤ y.val) :
    ({x, y} : Finset (Fin n)).sup (fun i => 2 ^ i.val) = 2 ^ y.val := by
  rw [Finset.sup_insert, Finset.sup_singleton]
  exact sup_eq_right.mpr (Nat.pow_le_pow_right (by omega) h)

theorem p410_sup1 (n : ℕ) (x : Fin n) :
    ({x} : Finset (Fin n)).sup (fun i => 2 ^ i.val) = 2 ^ x.val := Finset.sup_singleton

theorem p410_card1 (n : ℕ) (x : Fin n) : ({x} : Finset (Fin n)).card ≤ 2 := by
  rw [Finset.card_singleton]
  omega

theorem p410_cast (n : ℕ) (s t : BridgeState n) (T T' : ℕ) (h : Schedule n s t T)
    (e : T = T') : Schedule n s t T' := by
  subst e
  exact h

theorem p410_up (n : ℕ) : ∀ m : ℕ, m + 1 ≤ n →
    Schedule n ⟨p410_L n (m + 1), true⟩ ⟨∅, false⟩ (a (m + 1))
  | 0, hm => by
      refine p410_cast n _ _ (2 ^ 0 + 0) _
        (p410_fw n _ {⟨0, by omega⟩} ∅ (2 ^ 0) 0 _ ?_ (Finset.singleton_nonempty _)
          (p410_card1 n _) ?_ (p410_sup1 n _) (Schedule.done _)) rfl
      · intro i hi
        rw [Finset.mem_singleton] at hi
        rw [p410_mem, hi]
        exact Nat.zero_lt_one
      · ext i
        simp only [Finset.mem_sdiff, Finset.mem_singleton, p410_mem, Fin.ext_iff,
          Finset.notMem_empty, iff_false]
        omega
  | 1, hm => by
      refine p410_cast n _ _ (2 ^ 1 + 0) _
        (p410_fw n _ {⟨0, by omega⟩, ⟨1, by omega⟩} ∅ (2 ^ 1) 0 _ ?_
          (Finset.insert_nonempty _ _) Finset.card_le_two ?_
          (p410_sup2 n _ _ (Nat.zero_le _)) (Schedule.done _)) rfl
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi
        rw [p410_mem]
        omega
      · ext i
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, p410_mem,
          Fin.ext_iff, Finset.notMem_empty, iff_false]
        omega
  | 2, hm => by
      refine p410_cast n _ _ (2 ^ 1 + (2 ^ 0 + (2 ^ 2 + 0))) _
        (p410_fw n _ {⟨0, by omega⟩, ⟨1, by omega⟩} _ (2 ^ 1) _ _ ?_
          (Finset.insert_nonempty _ _) Finset.card_le_two rfl
          (p410_sup2 n _ _ (Nat.zero_le _))
        (p410_bk n _ {⟨0, by omega⟩} _ (2 ^ 0) _ _ ?_
          (Finset.singleton_nonempty _) (p410_card1 n _) rfl (p410_sup1 n _)
        (p410_fw n _ {⟨0, by omega⟩, ⟨2, by omega⟩} ∅ (2 ^ 2) 0 _ ?_
          (Finset.insert_nonempty _ _) Finset.card_le_two ?_
          (p410_sup2 n _ _ (Nat.zero_le _)) (Schedule.done _)))) rfl
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi
        rw [p410_mem]
        omega
      · rw [Finset.disjoint_left]
        intro i hi
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, p410_mem,
          Fin.ext_iff] at hi ⊢
        omega
      · intro i hi
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
          p410_mem, Fin.ext_iff] at hi ⊢
        omega
      · ext i
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
          p410_mem, Fin.ext_iff, Finset.notMem_empty, iff_false]
        omega
  | m + 3, hm => by
      have ih := p410_up n (m + 1) (by omega)
      have e : a (m + 4) = a (m + 2) + 2 ^ (m + 3) + 5 := rfl
      refine p410_cast n _ _ (2 ^ 1 + (2 ^ 0 + (2 ^ (m + 3) + (2 ^ 1 + a (m + 2))))) _
        (p410_fw n _ {⟨0, by omega⟩, ⟨1, by omega⟩} _ (2 ^ 1) _ _ ?_
          (Finset.insert_nonempty _ _) Finset.card_le_two rfl
          (p410_sup2 n _ _ (Nat.zero_le _))
        (p410_bk n _ {⟨0, by omega⟩} _ (2 ^ 0) _ _ ?_
          (Finset.singleton_nonempty _) (p410_card1 n _) rfl (p410_sup1 n _)
        (p410_fw n _ {⟨m + 2, by omega⟩, ⟨m + 3, by omega⟩} _ (2 ^ (m + 3)) _ _ ?_
          (Finset.insert_nonempty _ _) Finset.card_le_two rfl
          (p410_sup2 n _ _ (Nat.le_succ _))
        (p410_bk n _ {⟨1, by omega⟩} (p410_L n (m + 2)) (2 ^ 1) _ _ ?_
          (Finset.singleton_nonempty _) (p410_card1 n _) ?_ (p410_sup1 n _) ih)))) ?_
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi
        rw [p410_mem]
        omega
      · rw [Finset.disjoint_left]
        intro i hi
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, p410_mem,
          Fin.ext_iff] at hi ⊢
        omega
      · intro i hi
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
          p410_mem, Fin.ext_iff] at hi ⊢
        omega
      · rw [Finset.disjoint_left]
        intro i hi
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
          p410_mem, Fin.ext_iff] at hi ⊢
        omega
      · ext i
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
          p410_mem, Fin.ext_iff]
        omega
      · rw [e]
        omega

theorem p410_univ (n : ℕ) : (Finset.univ : Finset (Fin n)) = p410_L n n := by
  ext i
  rw [p410_mem]
  exact ⟨fun _ => i.isLt, fun _ => Finset.mem_univ _⟩

end OeisA147672Corrected

open OMA.S_oeis_a147672 OeisA147672Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a147672.main := by
  intro n
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      refine ⟨true, ?_⟩
      have e : (Finset.univ : Finset (Fin 0)) = ∅ := Finset.univ_eq_empty
      rw [e]
      exact Schedule.done _
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hpos
      refine ⟨false, ?_⟩
      rw [p410_univ (m + 1)]
      exact p410_up (m + 1) m (Nat.le_refl _)
  · rintro T ⟨b, h⟩
    exact p410_lower n b T h
