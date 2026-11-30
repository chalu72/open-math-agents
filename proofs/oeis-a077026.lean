import OMAStatements.S_oeis_a077026

import Mathlib

/-!
# OEIS A077026: a(n) = 1 + Sum_{k=1..n-1} (1 - f(n,k))

The term of `a n` at `j` is 1 exactly when `2 (n mod j) < j` (`term_eq`), and `1 - f(n, k)` is 1
exactly when `2 (n mod (n - k)) < n - k` (`f_eq`: with `d = n - k`, `n ≡ k (mod d)` and
`(n + k) mod d` equals `n mod d + k mod d` iff that sum is below `d`). The substitution
`j = n - k` matches the terms for `1 ≤ j ≤ n - 1`, and the term at `j = n` is 1.
-/

namespace A077026Corrected
open OMA.S_oeis_a077026


lemma floor_div (m d : ℕ) : ⌊(m : ℝ) / (d : ℝ)⌋ = ((m / d : ℕ) : ℤ) := by
  rw [← Int.natCast_floor_eq_floor (by positivity), Nat.floor_div_eq_div]

/-- The term of `a` at `j` is 1 exactly when the fractional part of `n / j` is below 1/2. -/
lemma term_eq (n j : ℕ) (hj : 1 ≤ j) :
    ⌊(n : ℝ) / j + 1⌋ - ⌊(n : ℝ) / j + 1 / 2⌋ = if 2 * (n % j) < j then 1 else 0 := by
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  have e2 : (n : ℝ) / j + 1 / 2 = ((2 * n + j : ℕ) : ℝ) / ((2 * j : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [Int.floor_add_one, floor_div, e2, floor_div]
  have hdm := Nat.div_add_mod n j
  have hr := Nat.mod_lt n (by omega : 0 < j)
  by_cases h : 2 * (n % j) < j
  · rw [if_pos h]
    have hq : (2 * n + j) / (2 * j) = n / j := by
      apply Nat.div_eq_of_lt_le
      · have : n / j * (2 * j) = 2 * (j * (n / j)) := by ring
        omega
      · have : (n / j + 1) * (2 * j) = 2 * (j * (n / j)) + 2 * j := by ring
        omega
    rw [hq]
    push_cast
    ring
  · rw [if_neg h]
    have hq : (2 * n + j) / (2 * j) = n / j + 1 := by
      apply Nat.div_eq_of_lt_le
      · have : (n / j + 1) * (2 * j) = 2 * (j * (n / j)) + 2 * j := by ring
        omega
      · have : (n / j + 1 + 1) * (2 * j) = 2 * (j * (n / j)) + 4 * j := by ring
        omega
    rw [hq]
    push_cast
    ring

/-- `1 - f(k + d, k)` is 1 exactly when `2 ((k + d) mod d) < d`. -/
lemma f_eq (k d : ℕ) (hd : 1 ≤ d) :
    1 - f ((k + d : ℕ) : ℤ) (k : ℤ) = if 2 * ((k + d) % d) < d then 1 else 0 := by
  have habs : |((k + d : ℕ) : ℤ) - (k : ℤ)| = (d : ℤ) := by
    push_cast
    rw [add_sub_cancel_left]
    exact abs_of_nonneg (by positivity)
  have hk : k % d = (k + d) % d := by rw [Nat.add_mod_right]
  have hsum : (k + d + k) % d = ((k + d) % d + k % d) % d := Nat.add_mod _ _ _
  have hr := Nat.mod_lt (k + d) (by omega : 0 < d)
  unfold f
  rw [habs]
  have c1 : (((k + d : ℕ) : ℤ) + (k : ℤ)) % (d : ℤ) = (((k + d + k) % d : ℕ) : ℤ) := by
    push_cast
    rfl
  have c2 : ((k + d : ℕ) : ℤ) % (d : ℤ) = (((k + d) % d : ℕ) : ℤ) := by
    push_cast
    rfl
  have c3 : (k : ℤ) % (d : ℤ) = ((k % d : ℕ) : ℤ) := by
    push_cast
    rfl
  rw [c1, c2, c3]
  by_cases h : 2 * ((k + d) % d) < d
  · rw [if_pos h]
    have e : (k + d + k) % d = (k + d) % d + k % d := by
      rw [hsum]
      exact Nat.mod_eq_of_lt (by omega)
    rw [e, if_neg (by push_cast; simp)]
    ring
  · rw [if_neg h]
    have hlt := Nat.mod_lt (k + d + k) (by omega : 0 < d)
    have hne : (((k + d + k) % d : ℕ) : ℤ) ≠ (((k + d) % d : ℕ) : ℤ) + ((k % d : ℕ) : ℤ) := by
      intro heq
      have : (k + d + k) % d = (k + d) % d + k % d := by exact_mod_cast heq
      omega
    rw [if_pos hne]
    ring

end A077026Corrected

open OMA.S_oeis_a077026 A077026Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a077026.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  unfold a
  rw [Finset.sum_Icc_succ_top (by omega), term_eq (m + 1) (m + 1) (by omega),
    Nat.mod_self, if_pos (by omega)]
  congr 1
  have hL : ∀ j ∈ Finset.Icc 1 m, (⌊((m + 1 : ℕ) : ℝ) / j + 1⌋ - ⌊((m + 1 : ℕ) : ℝ) / j + 1 / 2⌋) =
      (if 2 * ((m + 1) % j) < j then (1 : ℤ) else 0) := by
    intro j hj
    exact term_eq (m + 1) j (Finset.mem_Icc.mp hj).1
  have hR : ∀ k ∈ Finset.Icc 1 m, (1 - f ((m + 1 : ℕ) : ℤ) (k : ℤ)) =
      (if 2 * ((m + 1) % (m + 1 - k)) < m + 1 - k then (1 : ℤ) else 0) := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have e : m + 1 = k + (m + 1 - k) := by omega
    have h := f_eq k (m + 1 - k) (by omega)
    rw [← e] at h
    exact h
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
  symm
  refine Finset.sum_bij' (fun k _ => m + 1 - k) (fun j _ => m + 1 - j) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j hj
    have := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k hk
    have := Finset.mem_Icc.mp hk
    show m + 1 - (m + 1 - k) = k
    omega
  · intro j hj
    have := Finset.mem_Icc.mp hj
    show m + 1 - (m + 1 - j) = j
    omega
  · intro k hk
    rfl

