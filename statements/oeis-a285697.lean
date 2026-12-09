import Mathlib.Data.Real.Basic

/-!
# Positions of digit 1 in phase 3 of the two-pattern replacement

Source: Clark Kimberling, OEIS A285697 and A288741 (CC BY-SA 4.0).
Scan from left to right, replacing disjoint 00 and 10 pairs as specified
in the source. Each fourth iterate extends the preceding one of that phase.
The one-based occurrence relation gives the selected digit’s rank and its position.
The first conjunct expresses the proposed limit in epsilon form.
Credit: @jatin6

Corrected statement (the result is flagged in content/open_review.json): the bounds hold for n >= 5; as printed (all n)
the strict upper bound is an equality at n = 3 (p = 5) and the strict lower bound at n = 4 (p = 10). The limit is unchanged.
-/

namespace OMA.S_oeis_a285697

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
  ∃ (k : ℕ) (u v : List Bool), word (4*k + 3) = u ++ true :: v ∧
    n = u.count true + 1 ∧ p = u.length + 1

theorem main :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n p : ℕ, N ≤ n → occurrence n p →
      |(p:ℝ)/n - 2| < ε) ∧
    (∀ n p : ℕ, 5 ≤ n → occurrence n p → -(1/2) < 2 - (p:ℝ)/n ∧ 2 - (p:ℝ)/n < 1/3) := by
  sorry

end OMA.S_oeis_a285697
