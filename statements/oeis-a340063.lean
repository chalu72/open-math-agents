import Mathlib

namespace OMA.S_oeis_a340063

/-- The decimal digit sum used between consecutive prime terms. -/
def digitSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

def Valid (a : ℕ → ℕ) : Prop :=
  (∀ n, 0 < a n) ∧ Function.Injective a ∧
  (∀ p : ℕ, p.Prime → ∃ n, a n = p) ∧
  (∀ i j, i < j → (a i).Prime → (a j).Prime → a i < a j) ∧
  ∀ i j, i < j → (a i).Prime → (a j).Prime →
    (∀ k, i < k → k < j → ¬ (a k).Prime) →
      ∑ k ∈ Finset.Ioo i j, digitSum (a k) = a j - a i

/-- Zero-based form of the sequence, which has offset 1 and begins 2, 1, 3. -/
def IsA340063 (a : ℕ → ℕ) : Prop :=
  Valid a ∧ a 0 = 2 ∧ a 1 = 1 ∧ a 2 = 3 ∧
  ∀ b, Valid b → b 0 = 2 → ∀ i, (∀ j < i, a j = b j) → a i ≤ b i

/-- The conjecture of the entry: the sequence is a permutation of the positive integers.

Corrected statement, following issue 201531: the value set is `Set.Ici 1` (all positive integers; the entry's
"integers > 1" contradicts its own second term 1), and in `IsA340063` the sequence is the lexicographically
earliest among the valid sequences that start with the first prime 2 (`b 0 = 2` is added; without it a valid
sequence starting with 1 makes the definition unsatisfiable). The corrected statement is true; see the proof file.
-/
theorem main :
    ∃ a : ℕ → ℕ, IsA340063 a ∧ Function.Injective a ∧ Set.range a = Set.Ici 1 := by
  sorry

end OMA.S_oeis_a340063
