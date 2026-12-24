import OMAStatements.S_oeis_a206332

import Mathlib

/-!
# A206332: the complement of A092754 is the set of positions of the words of A076478 that start with 1

For 2^k ≤ n < 2^(k+1): A092754(n) + 1 = n + 2^k (induction on k from the recurrence). So the terms of A092754 are
the m ≥ 1 with m + 1 in [2·2^k, 3·2^k) for some k ≥ 0, and the complement in the positive integers is
m + 1 in [3·2^k, 4·2^k). For 2·2^k ≤ N < 4·2^k the second most significant binary digit of N is 1 exactly when
3·2^k ≤ N (induction on k, halving N); this digit is the head of `word m` for N = m + 1.
-/

namespace OeisA206332Corrected
open OMA.S_oeis_a206332

/-- Closed form on the dyadic block `[2^k, 2^(k+1))`: `A092754 n + 1 = n + 2^k`. -/
theorem p287_closed : ∀ k n : ℕ, 2 ^ k ≤ n → n < 2 ^ (k + 1) → A092754 n + 1 = n + 2 ^ k := by
  intro k
  induction k with
  | zero =>
    intro n h1 h2
    have hn : n = 1 := by
      rw [pow_zero] at h1
      rw [zero_add, pow_one] at h2
      omega
    subst hn
    have hA : A092754 1 = 1 := by rw [A092754]
    rw [hA, pow_zero]
  | succ k ih =>
    intro n h1 h2
    have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have e2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    have h3 := ih ((j + 2) / 2) (by omega) (by omega)
    rw [A092754]
    split_ifs with h <;> omega

/-- Every positive integer lies in a dyadic block. -/
theorem p287_ex (n : ℕ) (hn : 1 ≤ n) : ∃ j : ℕ, 2 ^ j ≤ n ∧ n < 2 ^ (j + 1) :=
  ⟨Nat.log 2 n, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) n⟩

/-- Appending one element to a list of length at least 2 does not change the second element. -/
theorem p287_tail_head (l : List ℕ) (a : ℕ) (h : 2 ≤ l.length) :
    (l ++ [a]).tail.head? = l.tail.head? := by
  rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp at h
  · simp at h
  · rfl

theorem p287_len (M : ℕ) (h : 2 ≤ M) : 2 ≤ ((Nat.digits 2 M).reverse).length := by
  rw [List.length_reverse, Nat.digits_def' (b := 2) (n := M) (by norm_num) (by omega),
    Nat.digits_def' (b := 2) (n := M / 2) (by norm_num) (by omega)]
  simp only [List.length_cons]
  omega

/-- For `N ≥ 4` the second most significant binary digit of `N` is that of `N / 2`. -/
theorem p287_step (N : ℕ) (h : 4 ≤ N) :
    ((Nat.digits 2 N).reverse).tail.head? = ((Nat.digits 2 (N / 2)).reverse).tail.head? := by
  rw [Nat.digits_def' (b := 2) (n := N) (by norm_num) (by omega), List.reverse_cons]
  exact p287_tail_head _ _ (p287_len (N / 2) (by omega))

/-- On the block `[2 * 2^k, 4 * 2^k)` the second most significant binary digit of `N` is `1`
exactly when `3 * 2^k ≤ N`. -/
theorem p287_head : ∀ k N : ℕ, 2 * 2 ^ k ≤ N → N < 4 * 2 ^ k →
    ((Nat.digits 2 N).reverse).tail.head? = some (if 3 * 2 ^ k ≤ N then 1 else 0) := by
  intro k
  induction k with
  | zero =>
    intro N h1 h2
    have hN : N = 2 ∨ N = 3 := by
      rw [pow_zero] at h1 h2
      omega
    rcases hN with rfl | rfl
    · have hd : Nat.digits 2 2 = [0, 1] := by norm_num
      rw [hd]
      rfl
    · have hd : Nat.digits 2 3 = [1, 1] := by norm_num
      rw [hd]
      rfl
  | succ k ih =>
    intro N h1 h2
    have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [p287_step N (by omega), ih (N / 2) (by omega) (by omega)]
    have hi : (3 * 2 ^ k ≤ N / 2) ↔ (3 * 2 ^ (k + 1) ≤ N) := by omega
    simp only [hi]

/-- The core equivalence for a positive position `m`. -/
theorem p287_core (m : ℕ) (hm : 0 < m) :
    (∀ n : ℕ, 1 ≤ n → A092754 n ≠ m) ↔ (word m).head? = some 1 := by
  obtain ⟨j, hj1, hj2⟩ := p287_ex (m + 1) (by omega)
  rcases j with _ | k
  · rw [zero_add, pow_one] at hj2
    omega
  have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have e2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
  have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hw : (word m).head? = some (if 3 * 2 ^ k ≤ m + 1 then 1 else 0) :=
    p287_head k (m + 1) (by omega) (by omega)
  rw [hw]
  by_cases hc : 3 * 2 ^ k ≤ m + 1
  · rw [if_pos hc]
    refine iff_of_true ?_ rfl
    intro n hn hA
    obtain ⟨i, hi1, hi2⟩ := p287_ex n hn
    have hcl := p287_closed i n hi1 hi2
    have ei : 2 ^ (i + 1) = 2 * 2 ^ i := pow_succ' 2 i
    rcases Nat.lt_or_ge k i with hki | hki
    · have hle : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hki
      omega
    · have hle : 2 ^ i ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hki
      omega
  · rw [if_neg hc]
    refine iff_of_false ?_ (by decide)
    intro h
    have hcl := p287_closed k (m + 1 - 2 ^ k) (by omega) (by omega)
    exact h (m + 1 - 2 ^ k) (by omega) (by omega)

end OeisA206332Corrected

open OMA.S_oeis_a206332 OeisA206332Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a206332.main := by
  refine Set.ext fun m => ?_
  show (0 < m ∧ ∀ n : ℕ, 1 ≤ n → A092754 n ≠ m) ↔ (0 < m ∧ (word m).head? = some 1)
  exact and_congr_right fun hm => p287_core m hm
