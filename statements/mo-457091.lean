import Mathlib

/-!
# Tweak the numerators in the alternating harmonic series so that the partial sums alternate

Source: https://mathoverflow.net/questions/457091
Credit: @zarnab222-dev

This states an observation of the source for all n >= 51. The source sets u_1 = 1
and, for n > 1, lets u_n be the least positive integer m such that
(-1)^(n-1) sum_{k=1}^{n-1} (-1)^(k-1) u_k / k + m / n >= 0. It observes that u_n, starting with
u_51, is comprised of two building blocks A: 2 1 1 2 2 2 1 1 2 1 and B: 1 2 1 1 2 2 2 1 1 2 X,
where X could be 1 or 2; A is always followed by B; if X = 1 then X is followed by B; if X = 2
then X is followed by A. Stated: for the sequence u so defined (given by its defining
property), for every N the word u_51 ... u_(50+N) is the beginning of a concatenation of blocks
A, B1 = B with X = 1, B2 = B with X = 2 (labels 0, 1, 2) obeying these succession rules.
Sums are computed in the rationals. The defining property determines a unique sequence (each
set of admissible m is nonempty), so the hypothesis on u is satisfiable.

Corrected statement, following issue 179176: the block pattern is stated for every window length N
(all n >= 51) instead of the window u_51 .. u_200 only. Definitions and hypotheses are unchanged.
The corrected statement is true; see the proof file.
-/

namespace OMA.S_mo_457091

/-- The signed partial sum sum_{k=1}^{n-1} (-1)^(k-1) u_k / k. -/
def S (u : ℕ → ℕ) (n : ℕ) : ℚ := ∑ k ∈ Finset.Ico 1 n, (-1) ^ (k - 1) * (u k : ℚ) / k

/-- The condition (-1)^(n-1) S + m / n >= 0 defining u_n. -/
def Cond (u : ℕ → ℕ) (n m : ℕ) : Prop := 0 ≤ (-1) ^ (n - 1) * S u n + (m : ℚ) / n

/-- Block A. -/
def A : List ℕ := [2, 1, 1, 2, 2, 2, 1, 1, 2, 1]

/-- Block B without its last entry X. -/
def B : List ℕ := [1, 2, 1, 1, 2, 2, 2, 1, 1, 2]

/-- The blocks: 0 is A, 1 is B with X = 1, 2 is B with X = 2. -/
def word (x : Fin 3) : List ℕ := if x = 0 then A else if x = 1 then B ++ [1] else B ++ [2]

/-- Succession rules: A is followed by B; B with X = 1 by B; B with X = 2 by A. -/
abbrev Next (x y : Fin 3) : Prop := (x = 0 → y ≠ 0) ∧ (x = 1 → y ≠ 0) ∧ (x = 2 → y = 0)

theorem main : ∀ u : ℕ → ℕ, u 1 = 1 →
    (∀ n ≥ 2, IsLeast {m : ℕ | 0 < m ∧ Cond u n m} (u n)) →
    ∀ N : ℕ, ∃ L : List (Fin 3), L.IsChain Next ∧
      (List.range' 51 N).map u = ((L.map word).flatten).take N := by
  sorry

end OMA.S_mo_457091
