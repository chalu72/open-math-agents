import OMAStatements.S_oeis_a078616

import Mathlib

/-!
# OEIS A078616: the signed count of distinct partitions containing 1, with the index corrected

Both sides are the coefficient of x^n in prod_{m=2..n+1}(1-x^m).
-/

namespace A078616Corrected
open OMA.S_oeis_a078616

def EE (S : Finset ℕ) (N : ℕ) : ℤ :=
  ∑ t ∈ S.powerset, if ∑ i ∈ t, i = N then (-1 : ℤ) ^ t.card else 0

theorem coeffE (S : Finset ℕ) : ∀ N : ℕ,
    (∏ m ∈ S, (1 - (Polynomial.X : Polynomial ℤ) ^ m)).coeff N = EE S N := by
  induction S using Finset.induction_on with
  | empty =>
    intro N
    simp only [EE, Finset.prod_empty, Finset.powerset_empty, Finset.sum_singleton, Finset.sum_empty,
      Finset.card_empty, pow_zero, Polynomial.coeff_one]
    split_ifs <;> first | rfl | omega
  | insert a S ha ih =>
    intro N
    have hins : EE (insert a S) N = EE S N + ∑ t ∈ S.powerset,
        (if a + ∑ i ∈ t, i = N then (-1 : ℤ) ^ (t.card + 1) else 0) := by
      unfold EE
      rw [Finset.sum_powerset_insert ha]
      congr 1
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
      rw [Finset.sum_insert hat, Finset.card_insert_of_notMem hat]
    rw [Finset.prod_insert ha, sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul',
      ih N, ih (N - a), hins]
    by_cases h : a ≤ N
    · rw [if_pos h, sub_eq_add_neg]
      congr 1
      unfold EE
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      by_cases h2 : ∑ i ∈ t, i = N - a
      · rw [if_pos h2, if_pos (show a + ∑ i ∈ t, i = N by omega), pow_succ]
        ring
      · rw [if_neg h2, if_neg (show ¬ (a + ∑ i ∈ t, i = N) by omega), neg_zero]
    · rw [if_neg h, sub_zero]
      have hz : ∑ t ∈ S.powerset, (if a + ∑ i ∈ t, i = N then (-1 : ℤ) ^ (t.card + 1) else 0) = 0 :=
        Finset.sum_eq_zero (fun t _ => if_neg (by omega))
      rw [hz, add_zero]

theorem stab (k : ℕ) : ∀ M : ℕ, k ≤ M →
    (∏ m ∈ Finset.range M, (1 - (Polynomial.X : Polynomial ℤ) ^ (m + 1))).coeff k =
    (∏ m ∈ Finset.range k, (1 - (Polynomial.X : Polynomial ℤ) ^ (m + 1))).coeff k := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => rfl
  | succ M hM ih =>
    rw [Finset.prod_range_succ, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow',
      if_neg (show ¬ (M + 1 ≤ k) by omega), sub_zero, ih]

theorem tele (p : Polynomial ℤ) : ∀ n : ℕ,
    ∑ k ∈ Finset.range (n + 1), (p * (1 - Polynomial.X)).coeff k = p.coeff n := by
  intro n
  induction n with
  | zero => simp [mul_sub]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X]
    ring

theorem a_eq (n : ℕ) : a n =
    (∏ m ∈ Finset.range n, (1 - (Polynomial.X : Polynomial ℤ) ^ (m + 2))).coeff n := by
  unfold a A010815
  have h1 : ∀ k ∈ Finset.range (n + 1),
      (∏ m ∈ Finset.range k, (1 - (Polynomial.X : Polynomial ℤ) ^ (m + 1))).coeff k =
      (∏ m ∈ Finset.range (n + 1), (1 - (Polynomial.X : Polynomial ℤ) ^ (m + 1))).coeff k :=
    fun k hk => (stab k (n + 1) (by have := Finset.mem_range.mp hk; omega)).symm
  rw [Finset.sum_congr rfl h1, Finset.prod_range_succ']
  simpa using tele (∏ m ∈ Finset.range n, (1 - (Polynomial.X : Polynomial ℤ) ^ (m + 2))) n

theorem R_eq (n : ℕ) : (∏ m ∈ Finset.range n, (1 - (Polynomial.X : Polynomial ℤ) ^ (m + 2))) =
    ∏ m ∈ (Finset.range n).image (fun m => m + 2), (1 - (Polynomial.X : Polynomial ℤ) ^ m) := by
  rw [Finset.prod_image (fun x _ y _ h => by simpa using h)]

theorem SN_eq (n : ℕ) : (Finset.range (n + 1)).image (fun m => m + 1) =
    insert 1 ((Finset.range n).image (fun m => m + 2)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases Nat.eq_zero_or_pos y with h | h
    · left; omega
    · right; exact ⟨y - 1, by omega, by omega⟩
  · rintro (h | ⟨y, hy, rfl⟩)
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨y + 1, by omega, by omega⟩

theorem one_notin (n : ℕ) : 1 ∉ (Finset.range n).image (fun m => m + 2) := by
  intro h
  obtain ⟨y, -, hy⟩ := Finset.mem_image.mp h
  have hy' : y + 2 = 1 := hy
  omega

theorem fsum (t : Finset ℕ) : ∑ i ∈ t, i = t.val.sum := by
  rw [Finset.sum_eq_multiset_sum, Multiset.map_id']

theorem ones_Odd (N : ℕ) :
    ((∑ p ∈ Finset.univ.filter (fun p : Nat.Partition N =>
      p.parts.Nodup ∧ Odd (Multiset.card p.parts)), p.parts.count 1 : ℕ) : ℤ) =
    ∑ t ∈ (((Finset.range N).image (fun m => m + 1)).powerset).filter (fun t => ∑ i ∈ t, i = N),
      (if Odd t.card ∧ 1 ∈ t then (1 : ℤ) else 0) := by
  have L : ((∑ p ∈ Finset.univ.filter (fun p : Nat.Partition N =>
      p.parts.Nodup ∧ Odd (Multiset.card p.parts)), p.parts.count 1 : ℕ) : ℤ) =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition N => p.parts.Nodup),
        (if Odd (Multiset.card p.parts) then ((p.parts.count 1 : ℕ) : ℤ) else 0) := by
    rw [Nat.cast_sum, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases h1 : p.parts.Nodup <;> by_cases h2 : Odd (Multiset.card p.parts) <;> simp [h1, h2]
  rw [L]
  refine Finset.sum_bij (fun p _ => p.parts.toFinset) ?_ ?_ ?_ ?_
  · intro p hp
    have hnd := (Finset.mem_filter.mp hp).2
    have hv : p.parts.toFinset.val = p.parts := by rw [Multiset.toFinset_val, hnd.dedup]
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [Multiset.mem_toFinset] at hi
      have h0 := p.parts_pos hi
      have hle : i ≤ N := by
        obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem hi
        have hs := p.parts_sum
        rw [hu, Multiset.sum_cons] at hs
        omega
      exact Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · rw [fsum, hv, p.parts_sum]
  · intro p hp q hq h
    have hnd := (Finset.mem_filter.mp hp).2
    have hnd' := (Finset.mem_filter.mp hq).2
    have hv : p.parts.toFinset.val = p.parts := by rw [Multiset.toFinset_val, hnd.dedup]
    have hv' : q.parts.toFinset.val = q.parts := by rw [Multiset.toFinset_val, hnd'.dedup]
    apply Nat.Partition.ext
    rw [← hv, ← hv', h]
  · intro t ht
    obtain ⟨hsub, hsum⟩ := Finset.mem_filter.mp ht
    rw [Finset.mem_powerset] at hsub
    refine ⟨⟨t.val, ?_, ?_⟩, ?_, ?_⟩
    · intro i hi
      obtain ⟨y, -, hy⟩ := Finset.mem_image.mp (hsub hi)
      have hy' : y + 1 = i := hy
      omega
    · rw [← fsum]; exact hsum
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.nodup⟩
    · exact Finset.val_toFinset t
  · intro p hp
    have hnd := (Finset.mem_filter.mp hp).2
    have hc : p.parts.toFinset.card = Multiset.card p.parts := by
      rw [Finset.card_def, Multiset.toFinset_val, hnd.dedup]
    rw [hc]
    by_cases h1 : 1 ∈ p.parts
    · have hcnt := Multiset.count_eq_one_of_mem hnd h1
      simp [hcnt, h1]
    · have hcnt := Multiset.count_eq_zero_of_notMem h1
      simp [hcnt, h1]

theorem ones_Even (N : ℕ) :
    ((∑ p ∈ Finset.univ.filter (fun p : Nat.Partition N =>
      p.parts.Nodup ∧ Even (Multiset.card p.parts)), p.parts.count 1 : ℕ) : ℤ) =
    ∑ t ∈ (((Finset.range N).image (fun m => m + 1)).powerset).filter (fun t => ∑ i ∈ t, i = N),
      (if Even t.card ∧ 1 ∈ t then (1 : ℤ) else 0) := by
  have L : ((∑ p ∈ Finset.univ.filter (fun p : Nat.Partition N =>
      p.parts.Nodup ∧ Even (Multiset.card p.parts)), p.parts.count 1 : ℕ) : ℤ) =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition N => p.parts.Nodup),
        (if Even (Multiset.card p.parts) then ((p.parts.count 1 : ℕ) : ℤ) else 0) := by
    rw [Nat.cast_sum, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases h1 : p.parts.Nodup <;> by_cases h2 : Even (Multiset.card p.parts) <;> simp [h1, h2]
  rw [L]
  refine Finset.sum_bij (fun p _ => p.parts.toFinset) ?_ ?_ ?_ ?_
  · intro p hp
    have hnd := (Finset.mem_filter.mp hp).2
    have hv : p.parts.toFinset.val = p.parts := by rw [Multiset.toFinset_val, hnd.dedup]
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [Multiset.mem_toFinset] at hi
      have h0 := p.parts_pos hi
      have hle : i ≤ N := by
        obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem hi
        have hs := p.parts_sum
        rw [hu, Multiset.sum_cons] at hs
        omega
      exact Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · rw [fsum, hv, p.parts_sum]
  · intro p hp q hq h
    have hnd := (Finset.mem_filter.mp hp).2
    have hnd' := (Finset.mem_filter.mp hq).2
    have hv : p.parts.toFinset.val = p.parts := by rw [Multiset.toFinset_val, hnd.dedup]
    have hv' : q.parts.toFinset.val = q.parts := by rw [Multiset.toFinset_val, hnd'.dedup]
    apply Nat.Partition.ext
    rw [← hv, ← hv', h]
  · intro t ht
    obtain ⟨hsub, hsum⟩ := Finset.mem_filter.mp ht
    rw [Finset.mem_powerset] at hsub
    refine ⟨⟨t.val, ?_, ?_⟩, ?_, ?_⟩
    · intro i hi
      obtain ⟨y, -, hy⟩ := Finset.mem_image.mp (hsub hi)
      have hy' : y + 1 = i := hy
      omega
    · rw [← fsum]; exact hsum
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.nodup⟩
    · exact Finset.val_toFinset t
  · intro p hp
    have hnd := (Finset.mem_filter.mp hp).2
    have hc : p.parts.toFinset.card = Multiset.card p.parts := by
      rw [Finset.card_def, Multiset.toFinset_val, hnd.dedup]
    rw [hc]
    by_cases h1 : 1 ∈ p.parts
    · have hcnt := Multiset.count_eq_one_of_mem hnd h1
      simp [hcnt, h1]
    · have hcnt := Multiset.count_eq_zero_of_notMem h1
      simp [hcnt, h1]

end A078616Corrected

open OMA.S_oeis_a078616 A078616Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a078616.main := by
  intro n
  have hO : (onesOdd (n + 1) : ℤ) = _ := ones_Odd (n + 1)
  have hE : (onesEven (n + 1) : ℤ) = _ := ones_Even (n + 1)
  have h1 : (onesOdd (n + 1) : ℤ) - onesEven (n + 1) =
      ∑ t ∈ ((Finset.range (n + 1)).image (fun m => m + 1)).powerset,
        (if ∑ i ∈ t, i = n + 1 then (if 1 ∈ t then -(-1 : ℤ) ^ t.card else 0) else 0) := by
    rw [hO, hE, ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    by_cases hs : ∑ i ∈ t, i = n + 1
    · rw [if_pos hs, if_pos hs]
      rcases Nat.even_or_odd t.card with h | h
      · have h' : ¬ Odd t.card := Nat.not_odd_iff_even.mpr h
        by_cases h1 : 1 ∈ t <;> simp [h, h', h1, Even.neg_one_pow h]
      · have h' : ¬ Even t.card := Nat.not_even_iff_odd.mpr h
        by_cases h1 : 1 ∈ t <;> simp [h, h', h1, Odd.neg_one_pow h]
    · rw [if_neg hs, if_neg hs]
  have hz : ∑ t ∈ ((Finset.range n).image (fun m => m + 2)).powerset,
      (if ∑ i ∈ t, i = n + 1 then (if 1 ∈ t then -(-1 : ℤ) ^ t.card else 0) else 0) = 0 := by
    refine Finset.sum_eq_zero (fun t ht => ?_)
    have h1t : 1 ∉ t := fun h => one_notin n (Finset.mem_powerset.mp ht h)
    rw [if_neg h1t, ite_self]
  rw [h1, SN_eq n, Finset.sum_powerset_insert (one_notin n), hz, zero_add, a_eq, R_eq, coeffE]
  unfold EE
  refine Finset.sum_congr rfl (fun t ht => ?_)
  have h1t : 1 ∉ t := fun h => one_notin n (Finset.mem_powerset.mp ht h)
  rw [Finset.sum_insert h1t, Finset.card_insert_of_notMem h1t, if_pos (Finset.mem_insert_self 1 t)]
  by_cases hs : ∑ i ∈ t, i = n
  · rw [if_pos hs, if_pos (show 1 + ∑ i ∈ t, i = n + 1 by omega), pow_succ]
    ring
  · rw [if_neg hs, if_neg (show ¬ (1 + ∑ i ∈ t, i = n + 1) by omega)]

