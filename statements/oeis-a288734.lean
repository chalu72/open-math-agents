import Mathlib.Data.Real.Basic

/-!
# Positions of digit 0 in phase 1 of the two-pattern replacement

Source: Clark Kimberling, OEIS A288734 and A288733 (CC BY-SA 4.0).
Scan from left to right, replacing disjoint 00 and 10 pairs as specified
in the source. Each fourth iterate extends the preceding one of that phase.
The one-based occurrence relation gives the selected digit’s rank and its position.
The first conjunct expresses the proposed limit in epsilon form.
Credit: @jatin6

Corrected statement: the bounds in the second conjunct are not strict where equality occurs.
The n-th 0 of the word is at position p = 2n for n = 1, 6, 16, 36, ..., so `0 < 2 - p/n` fails not only at n = 1
(occurrence 6 12 is proved in the proof file); `0 ≤ 2 - p/n < 1` holds for all n.
-/

namespace OMA.S_oeis_a288734

def scan : List Bool → List Bool
  | [] => []
  | [b] => [b]
  | false :: false :: t => true :: false :: false :: false :: scan t
  | true :: false :: t => false :: true :: scan t
  | b :: true :: t => b :: scan (true :: t)

def word : ℕ → List Bool
  | 0 => [false,false]
  | k+1 => scan (word k)

def occurrence (n p : ℕ) : Prop :=
  ∃ (k : ℕ) (u v : List Bool), word (4*k + 1) = u ++ false :: v ∧
    n = u.count false + 1 ∧ p = u.length + 1

theorem main :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n p : ℕ, N ≤ n → occurrence n p →
      |(p:ℝ)/n - 2| < ε) ∧
    (∀ n p : ℕ, occurrence n p → 0 ≤ 2 - (p:ℝ)/n ∧ 2 - (p:ℝ)/n < 1) := by
  sorry

end OMA.S_oeis_a288734
