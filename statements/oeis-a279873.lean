import Mathlib

/-!
# OEIS A279873

Binary representation of the x-axis, from the left edge to the origin, of the n-th stage of
growth of the two-dimensional cellular automaton defined by Rule 211, based on the 5-celled von
Neumann neighborhood.

Source: https://oeis.org/A279873
Conjectures: Colin Barker, Dec 22 2016.
Formalization: @longling12 (drafted with AI assistance)

Initially only the origin is ON. On the whole integer plane, bit c+2s of the rule gives the
next state, where c is the central bit and s counts the four orthogonal ON neighbors.
The central row runs from left edge to origin inclusive. Its first cell is the most significant
digit in base 10.
The sequence starts at n = 0. Generating functions are ordinary formal power series.

Corrected statement (the result is flagged in content/open_review.json): the recurrence is stated for n > 14, the range in which the g.f. of
the same conjecture implies it (numerator of degree 14). As printed ("for n>10") it fails at n = 12 and n = 14. The g.f. conjunct is
unchanged.
-/

namespace OMA.S_oeis_a279873

open PowerSeries

/-- Synchronous evolution on the integer plane from one ON cell. -/
def state (r : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t+1, x, y =>
    let s := state r t
    r.testBit ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat))

/-- Read the central row from left edge to origin, most significant digit first. -/
def digits (r n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), ((state r n ((i : ℤ) - n) 0).toNat : ℤ) * 10 ^ (n-i)

def a (n : ℕ) : ℤ := digits 211 n

theorem main :
    (∀ n : ℕ, 14 < n → a n = a (n - 2) + 10000 * a (n - 4) - 10000 * a (n - 6)) ∧
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2)) =
      1 + X + 100 * X ^ 2 + 110 * X ^ 3 - 101 * X ^ 4 + 100 * X ^ 6 + 990 * X ^ 7 - 99 * X ^ 8 + 10 * X
      ^ 9 - X ^ 10 - 10000 * X ^ 12 + 10000 * X ^ 14) := by
  sorry

end OMA.S_oeis_a279873
