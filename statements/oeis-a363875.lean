import Mathlib
/-! # A363875: Numbers k such that there is no odd number whose aliquot sequence contains k.
https://oeis.org/A363875

Corrected statement: the comment in the entry reads "iff k is in the sequence, there are infinitely many odd numbers
whose aliquot sequence contain k"; a member is reached by no odd number, so the word "not" was dropped. `main` now
states the remark with "not" restored, for every positive k except 5 (the entry says "Supersequence of A005114
(except 5)"): `¬ member k ↔ (starts k).Infinite`. The first conjunct `starts 5 = {5}` and all definitions are unchanged.
-/
namespace OMA.S_oeis_a363875

def aliquot (n : ℕ) : ℕ := n.properDivisors.sum id

def starts (k : ℕ) : Set ℕ := {n | Odd n ∧ ∃ t : ℕ, aliquot^[t] n = k}

def member (k : ℕ) : Prop := 0 < k ∧ starts k = ∅

def strongGoldbach : Prop := ∀ n : ℕ, 6 < n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p + q

/-- With the dropped "not" restored, the remark holds for every positive k except 5. -/
theorem main : strongGoldbach → starts 5 = {5} ∧
  (∀ k : ℕ, 0 < k → k ≠ 5 → (¬ member k ↔ (starts k).Infinite)) := by sorry
end OMA.S_oeis_a363875
