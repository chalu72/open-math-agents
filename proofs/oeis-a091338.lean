import OMAStatements.S_oeis_a091338

import Mathlib

/-!
# OEIS A091338: Kronecker symbol (3/n), last clause a(24n+16) = -a(12n+8)

Halving gives a(2j) = -a(j); for odd m quadratic reciprocity reduces (3/m) to (m/3). All eight
clauses follow.
-/

namespace A091338Corrected
open OMA.S_oeis_a091338


theorem p4_kron2_three : kron2 3 = -1 := by decide

theorem p4_even (j : ℕ) (hj : 1 ≤ j) : a (2 * j) = -a j := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * j = k + 1 := ⟨2 * j - 1, by omega⟩
  unfold a
  rw [hk, kronecker, if_pos (by omega), p4_kron2_three]
  have : (k + 1) / 2 = j := by omega
  rw [this]
  ring

theorem p4_odd (m : ℕ) (hm : m % 2 = 1) : a m = jacobiSym 3 m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  unfold a
  rw [kronecker, if_neg (by omega)]

theorem p4_jac_mod3 (m : ℕ) :
    jacobiSym (m : ℤ) 3 = if m % 3 = 0 then 0 else if m % 3 = 1 then 1 else -1 := by
  rw [jacobiSym.mod_left]
  have h3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases h3 with h | h | h
  · have : (m : ℤ) % ((3 : ℕ) : ℤ) = 0 := by omega
    rw [this, if_pos h]
    norm_num
  · have : (m : ℤ) % ((3 : ℕ) : ℤ) = 1 := by omega
    rw [this, if_neg (by omega), if_pos h]
    norm_num
  · have : (m : ℤ) % ((3 : ℕ) : ℤ) = 2 := by omega
    rw [this, if_neg (by omega), if_neg (by omega)]
    norm_num

theorem p4_jac (m : ℕ) (hm : m % 2 = 1) :
    jacobiSym 3 m =
      if m % 3 = 0 then 0 else if m % 12 = 1 ∨ m % 12 = 11 then 1 else -1 := by
  have h4 : m % 4 = 1 ∨ m % 4 = 3 := by omega
  have hc : jacobiSym 3 m = jacobiSym ((3 : ℕ) : ℤ) m := by norm_num
  rcases h4 with h | h
  · have e : jacobiSym ((3 : ℕ) : ℤ) m = jacobiSym (m : ℤ) 3 :=
      jacobiSym.quadratic_reciprocity_one_mod_four' (by decide) h
    rw [hc, e, p4_jac_mod3]
    have h3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases h3 with g | g | g
    · rw [if_pos g, if_pos g]
    · rw [if_neg (by omega), if_pos g, if_neg (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · have e : jacobiSym ((3 : ℕ) : ℤ) m = -jacobiSym (m : ℤ) 3 :=
      jacobiSym.quadratic_reciprocity_three_mod_four (by decide) h
    rw [hc, e, p4_jac_mod3]
    have h3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases h3 with g | g | g
    · rw [if_pos g, if_pos g]
      norm_num
    · rw [if_neg (by omega), if_pos g, if_neg (by omega), if_neg (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      norm_num

theorem p4_aodd (m : ℕ) (hm : m % 2 = 1) :
    a m = if m % 3 = 0 then 0 else if m % 12 = 1 ∨ m % 12 = 11 then 1 else -1 := by
  rw [p4_odd m hm, p4_jac m hm]

theorem p4_one (m : ℕ) (h : m % 12 = 1 ∨ m % 12 = 11) : a m = 1 := by
  rw [p4_aodd m (by omega), if_neg (by omega), if_pos h]

theorem p4_neg (m : ℕ) (h : m % 12 = 5 ∨ m % 12 = 7) : a m = -1 := by
  rw [p4_aodd m (by omega), if_neg (by omega), if_neg (by omega)]

theorem p4_four (j : ℕ) (hj : 1 ≤ j) : a (4 * j) = a j := by
  have e : 4 * j = 2 * (2 * j) := by ring
  rw [e, p4_even (2 * j) (by omega), p4_even j hj]
  ring

theorem p4_zero : ∀ n : ℕ, 1 ≤ n → (a n = 0 ↔ n % 3 = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j := ⟨n / 2, by omega⟩
      rw [p4_even j (by omega), neg_eq_zero, ih j (by omega) (by omega)]
      omega
    · rw [p4_aodd n h]
      by_cases g : n % 3 = 0
      · rw [if_pos g]
        simp [g]
      · rw [if_neg g]
        constructor
        · intro hh
          by_cases g2 : n % 12 = 1 ∨ n % 12 = 11
          · rw [if_pos g2] at hh
            exact absurd hh (by norm_num)
          · rw [if_neg g2] at hh
            exact absurd hh (by norm_num)
        · intro hh
          exact absurd hh g

end A091338Corrected

open OMA.S_oeis_a091338 A091338Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a091338.main := by
  refine ⟨p4_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n _ h
    rcases h with h | h | h | h
    · exact p4_one n (Or.inl h)
    · exact p4_one n (Or.inr h)
    · obtain ⟨j, rfl⟩ : ∃ j, n = 4 * j := ⟨n / 4, by omega⟩
      rw [p4_four j (by omega)]
      exact p4_one j (by omega)
    · obtain ⟨j, rfl⟩ : ∃ j, n = 4 * j := ⟨n / 4, by omega⟩
      rw [p4_four j (by omega)]
      exact p4_one j (by omega)
  · intro n _ h
    rcases h with h | h | h | h
    · exact p4_neg n (Or.inl h)
    · exact p4_neg n (Or.inr h)
    · obtain ⟨j, rfl⟩ : ∃ j, n = 4 * j := ⟨n / 4, by omega⟩
      rw [p4_four j (by omega)]
      exact p4_neg j (by omega)
    · obtain ⟨j, rfl⟩ : ∃ j, n = 4 * j := ⟨n / 4, by omega⟩
      rw [p4_four j (by omega)]
      exact p4_neg j (by omega)
  · have e : (2 : ℕ) = 2 * 1 := rfl
    rw [e, p4_even 1 (le_refl 1), p4_one 1 (by decide)]
  · intro n
    have e1 : 12 * n + 10 = 2 * (6 * n + 5) := by ring
    have e2 : 12 * n + 2 = 2 * (6 * n + 1) := by ring
    rw [e1, e2, p4_even _ (by omega), p4_even _ (by omega)]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [p4_neg (6 * n + 5) (by omega), p4_one (6 * n + 1) (by omega)]
    · rw [p4_one (6 * n + 5) (by omega), p4_neg (6 * n + 1) (by omega)]
      norm_num
  · intro n
    have e1 : 12 * n + 14 = 2 * (6 * n + 7) := by ring
    have e2 : 12 * n + 10 = 2 * (6 * n + 5) := by ring
    rw [e1, e2, p4_even _ (by omega), p4_even _ (by omega)]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [p4_neg (6 * n + 7) (by omega), p4_neg (6 * n + 5) (by omega)]
    · rw [p4_one (6 * n + 7) (by omega), p4_one (6 * n + 5) (by omega)]
  · intro n
    have e1 : 24 * n + 8 = 2 * (12 * n + 4) := by ring
    rw [e1, p4_even _ (by omega)]
  · intro n
    have e1 : 24 * n + 16 = 2 * (12 * n + 8) := by ring
    rw [e1, p4_even _ (by omega)]

