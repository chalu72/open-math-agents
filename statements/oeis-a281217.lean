import Mathlib

/-!
# A281217: Decimal representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by Rule 342, based on the 5-celled von Neumann neighborhood.

Source: https://oeis.org/A281217 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Karl V. Keller, Jr., Sep 27 2021.
Formalization: @longling12 (drafted with AI assistance)

Stage zero has one ON cell at the origin. The rule updates the whole integer plane
using bit c + 2s, with s the sum of the four orthogonal neighbors and c the center.
The x-axis is read in base 2 with the origin most significant.
The sequence starts at index 0.

Corrected statement (the result is flagged in content/open_review.json): the term for n = 1 (mod 4)
is floor(52 * 16^k / 15) instead of 52 * floor(16^k / 15). The OEIS entry prints the latter, which
is 0 at n = 1 (a(1) = 3) and wrong at every n = 1 (mod 4); with the factor inside the floor the
formula holds for all n. The rest of the statement is unchanged.
-/

namespace OMA.S_oeis_a281217

open PowerSeries

def state : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | n + 1, x, y => Nat.testBit 342 ((state n x y).toNat + 2 *
      ((state n (x - 1) y).toNat + (state n (x + 1) y).toNat +
       (state n x (y - 1)).toNat + (state n x (y + 1)).toNat))

def a (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), ((state n (j : ℤ) 0).toNat : ℤ) * 2 ^ (n - j)

theorem main :
    (∀ n : ℕ,
      let k := (⌊(n : ℚ) / 4⌋).toNat
      a n = ⌊(16 : ℚ) ^ (k + 1) / 15⌋ * (((n + 1) % 2 : ℕ) : ℤ) +
        ⌊52 * (16 : ℚ) ^ k / 15⌋ * (0 : ℤ) ^ ((n + 3) % 4) +
        7 * ⌊(16 : ℚ) ^ (k + 1) / 15⌋ * (0 : ℤ) ^ ((n + 1) % 4)) := by
  sorry

end OMA.S_oeis_a281217
