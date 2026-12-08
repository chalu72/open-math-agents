import OMAStatements.S_mo_509920

import Mathlib

/-!
# MathOverflow 509920: Fibonacci decompositions refine the Zeckendorf representation (n ≥ 1)

Key lemma: if all elements of S are at most F_j and the sum of S is at least F_j, some subset of S sums to F_j.
The theorem follows by strong induction on n, taking the largest Fibonacci number below n first.
-/

namespace MO509920Corrected
open OMA.S_mo_509920

theorem p24_bound (m : ℕ) : ∀ S : Finset ℕ, (∀ x ∈ S, ∃ k, 2 ≤ k ∧ k ≤ m ∧ x = Nat.fib k) →
    ∑ x ∈ S, x < Nat.fib (m + 2) := by
  induction m with
  | zero =>
    intro S hS
    have hE : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨k, h1, h2, _⟩ := hS x hx
      omega
    subst hE
    simp
  | succ m ih =>
    intro S hS
    have h1 : ∑ x ∈ S.erase (Nat.fib (m + 1)), x < Nat.fib (m + 2) := by
      apply ih
      intro x hx
      rw [Finset.mem_erase] at hx
      obtain ⟨k, hk1, hk2, hk3⟩ := hS x hx.2
      refine ⟨k, hk1, ?_, hk3⟩
      by_contra hc
      have hk : k = m + 1 := by omega
      subst hk
      exact hx.1 hk3
    have h2 : ∑ x ∈ S, x ≤ ∑ x ∈ S.erase (Nat.fib (m + 1)), x + Nat.fib (m + 1) := by
      by_cases hm : Nat.fib (m + 1) ∈ S
      · rw [Finset.sum_erase_add _ _ hm]
      · rw [Finset.erase_eq_of_notMem hm]
        omega
    have h3 : Nat.fib (m + 1 + 2) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
    omega

theorem p24_sub (j : ℕ) : ∀ S : Finset ℕ, (∀ x ∈ S, ∃ k, 2 ≤ k ∧ k ≤ j ∧ x = Nat.fib k) →
    Nat.fib j ≤ ∑ x ∈ S, x → ∃ P, P ⊆ S ∧ ∑ x ∈ P, x = Nat.fib j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro S hS hle
    by_cases hj : Nat.fib j ∈ S
    · exact ⟨{Nat.fib j}, Finset.singleton_subset_iff.mpr hj, Finset.sum_singleton _ _⟩
    · rcases j with _ | _ | m
      · exact ⟨∅, Finset.empty_subset _, by simp⟩
      · exfalso
        have hE : S = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          obtain ⟨k, h1, h2, _⟩ := hS x hx
          omega
        subst hE
        simp at hle
      · have hS1 : ∀ x ∈ S, ∃ k, 2 ≤ k ∧ k ≤ m + 1 ∧ x = Nat.fib k := by
          intro x hx
          obtain ⟨k, hk1, hk2, hk3⟩ := hS x hx
          refine ⟨k, hk1, ?_, hk3⟩
          by_contra hc
          have hk : k = m + 1 + 1 := by omega
          subst hk
          rw [hk3] at hx
          exact hj hx
        have hfib : Nat.fib (m + 1 + 1) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
        by_cases hm : Nat.fib (m + 1) ∈ S
        · have hS2 : ∀ x ∈ S.erase (Nat.fib (m + 1)), ∃ k, 2 ≤ k ∧ k ≤ m ∧ x = Nat.fib k := by
            intro x hx
            rw [Finset.mem_erase] at hx
            obtain ⟨k, hk1, hk2, hk3⟩ := hS1 x hx.2
            refine ⟨k, hk1, ?_, hk3⟩
            by_contra hc
            have hk : k = m + 1 := by omega
            subst hk
            exact hx.1 hk3
          have hsum : ∑ x ∈ S.erase (Nat.fib (m + 1)), x + Nat.fib (m + 1) = ∑ x ∈ S, x :=
            Finset.sum_erase_add S (fun x => x) hm
          obtain ⟨P, hP1, hP2⟩ := ih m (by omega) (S.erase (Nat.fib (m + 1))) hS2 (by omega)
          have hnot : Nat.fib (m + 1) ∉ P := fun h => (Finset.mem_erase.mp (hP1 h)).1 rfl
          refine ⟨insert (Nat.fib (m + 1)) P, ?_, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with h | h
            · rw [h]; exact hm
            · exact (Finset.mem_erase.mp (hP1 h)).2
          · rw [Finset.sum_insert hnot, hP2]
            omega
        · exfalso
          have hS2 : ∀ x ∈ S, ∃ k, 2 ≤ k ∧ k ≤ m ∧ x = Nat.fib k := by
            intro x hx
            obtain ⟨k, hk1, hk2, hk3⟩ := hS1 x hx
            refine ⟨k, hk1, ?_, hk3⟩
            by_contra hc
            have hk : k = m + 1 := by omega
            subst hk
            rw [hk3] at hx
            exact hm hx
          have hb : ∑ x ∈ S, x < Nat.fib (m + 1 + 1) := p24_bound m S hS2
          omega

theorem p24_cons (S P : Finset ℕ) (a : ℕ) (l : List ℕ) (hP : P ⊆ S)
    (hsum : ∑ x ∈ P, x = Nat.fib a)
    (h : ∃ g : ℕ → ℕ, (∀ x ∈ S \ P, g x < l.length) ∧
      ∀ i (hi : i < l.length), ∑ x ∈ (S \ P).filter (fun x => g x = i), x = Nat.fib (l[i])) :
    ∃ g : ℕ → ℕ, (∀ x ∈ S, g x < (a :: l).length) ∧
      ∀ i (hi : i < (a :: l).length),
        ∑ x ∈ S.filter (fun x => g x = i), x = Nat.fib ((a :: l)[i]) := by
  obtain ⟨g, hg1, hg2⟩ := h
  refine ⟨fun x => if x ∈ P then 0 else g x + 1, ?_, ?_⟩
  · intro x hx
    by_cases hxP : x ∈ P
    · simp only [if_pos hxP, List.length_cons]
      omega
    · have hlt := hg1 x (Finset.mem_sdiff.mpr ⟨hx, hxP⟩)
      simp only [if_neg hxP, List.length_cons]
      omega
  · intro i hi
    cases i with
    | zero =>
      have hf : S.filter (fun x => (if x ∈ P then 0 else g x + 1) = 0) = P := by
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨_, h⟩
          by_contra hc
          rw [if_neg hc] at h
          omega
        · intro hx
          exact ⟨hP hx, if_pos hx⟩
      rw [hf, hsum]
      rfl
    | succ i =>
      have hi' : i < l.length := by
        simp only [List.length_cons] at hi
        omega
      have hf : S.filter (fun x => (if x ∈ P then 0 else g x + 1) = i + 1)
          = (S \ P).filter (fun x => g x = i) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hx, h⟩
          by_cases hc : x ∈ P
          · rw [if_pos hc] at h
            omega
          · rw [if_neg hc] at h
            exact ⟨⟨hx, hc⟩, by omega⟩
        · rintro ⟨⟨hx, hc⟩, h⟩
          refine ⟨hx, ?_⟩
          rw [if_neg hc]
          omega
      rw [hf, hg2 i hi']
      rfl

theorem p24_Q (n : ℕ) : ∀ S : Finset ℕ, (∀ x ∈ S, ∃ k, 2 ≤ k ∧ x = Nat.fib k) →
    ∑ x ∈ S, x = n →
    ∃ g : ℕ → ℕ, (∀ x ∈ S, g x < (Nat.zeckendorf n).length) ∧
      ∀ i (hi : i < (Nat.zeckendorf n).length),
        ∑ x ∈ S.filter (fun x => g x = i), x = Nat.fib ((Nat.zeckendorf n)[i]) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS hsum
    have hle : ∀ x ∈ S, x ≤ n := by
      intro x hx
      have h2 : x ≤ ∑ y ∈ S, y :=
        Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
      omega
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have hE : S = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨k, hk, hxk⟩ := hS x hx
        have h1 : 0 < Nat.fib k := Nat.fib_pos.2 (by omega)
        have h2 := hle x hx
        omega
      subst hE
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro x hx
        simp at hx
      · intro i hi
        simp at hi
    · have hz : Nat.zeckendorf n
          = Nat.greatestFib n :: Nat.zeckendorf (n - Nat.fib (Nat.greatestFib n)) :=
        Nat.zeckendorf_of_pos hpos
      rw [hz]
      have hS' : ∀ x ∈ S, ∃ k, 2 ≤ k ∧ k ≤ Nat.greatestFib n ∧ x = Nat.fib k := by
        intro x hx
        obtain ⟨k, hk, hxk⟩ := hS x hx
        refine ⟨k, hk, ?_, hxk⟩
        rw [Nat.le_greatestFib, ← hxk]
        exact hle x hx
      have hge : Nat.fib (Nat.greatestFib n) ≤ ∑ x ∈ S, x := by
        rw [hsum]
        exact Nat.fib_greatestFib_le n
      obtain ⟨P, hPS, hPsum⟩ := p24_sub _ S hS' hge
      apply p24_cons S P _ _ hPS hPsum
      have hfpos : 0 < Nat.fib (Nat.greatestFib n) :=
        Nat.fib_pos.2 (Nat.greatestFib_pos.2 hpos)
      have hsd : ∑ x ∈ S \ P, x + ∑ x ∈ P, x = ∑ x ∈ S, x :=
        Finset.sum_sdiff (f := fun x => x) hPS
      apply ih (n - Nat.fib (Nat.greatestFib n)) (by omega)
      · intro x hx
        exact hS x (Finset.mem_sdiff.mp hx).1
      · omega

theorem p24_fin (S : Finset ℕ) (l : List ℕ) (hl : 0 < l.length)
    (h : ∃ g : ℕ → ℕ, (∀ x ∈ S, g x < l.length) ∧
      ∀ i (hi : i < l.length), ∑ x ∈ S.filter (fun x => g x = i), x = Nat.fib (l[i])) :
    ∃ g : ℕ → Fin l.length, ∀ i : Fin l.length,
      ∑ x ∈ S.filter (fun x => g x = i), x = Nat.fib (l.get i) := by
  obtain ⟨g, hg1, hg2⟩ := h
  refine ⟨fun x => if h : g x < l.length then ⟨g x, h⟩ else ⟨0, hl⟩, ?_⟩
  intro i
  have hf : S.filter (fun x => (if h : g x < l.length then (⟨g x, h⟩ : Fin l.length)
      else ⟨0, hl⟩) = i) = S.filter (fun x => g x = i.val) := by
    apply Finset.filter_congr
    intro x hx
    rw [dif_pos (hg1 x hx)]
    exact Fin.ext_iff
  rw [hf, hg2 i.val i.isLt]
  rfl

end MO509920Corrected

open OMA.S_mo_509920 MO509920Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_509920.main := by
  intro n S hn hS hsum
  apply p24_fin S (Nat.zeckendorf n)
  · rw [Nat.zeckendorf_of_pos hn]
    simp
  · exact p24_Q n S hS hsum
