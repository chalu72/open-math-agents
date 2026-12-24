import Mathlib

/-!
# OEIS A033212: the three further theorems on primes congruent to 1 or 19 (mod 30)

Source: https://oeis.org/A033212

A033212: Primes congruent to 1 or 19 (mod 30).

Comments in the entry:

  Three further theorems (these were originally stated as conjectures, but are now known to be
  theorems, thanks to the work of J. B. Tunnell - see link):
  1. The same as primes of the form x^2-xy+4y^2 (discriminant -15) and x^2-xy+19y^2
     (discriminant -75), both with x and y nonnegative. - T. D. Noe, Apr 29 2008
  2. The same as primes of the form x^2+xy+19y^2 (discriminant -75), with x and y nonnegative.
     - T. D. Noe, Apr 29 2008
  3. The same as primes of the form x^2+5xy-5y^2 (discriminant 45). - N. J. A. Sloane, Jun 01 2014

The statement is the conjunction of the three items, with item 2 corrected (see the note at the end of
this header). The same as primes of
the form F is read as: a prime `p` is congruent to 1 or 19 (mod 30) if and only if `p` is a value
of the form F.

Conventions.
* Item 1: `x` and `y` range over the natural numbers (nonnegative, as the entry says).
  The forms contain a subtraction, so the equation is stated in `ℤ` with `x`, `y`
  cast from `ℕ`.
* Item 2: `x` and `y` range over all integers (corrected; the entry says nonnegative).
* Item 3 has no sign condition in the entry: `x` and `y` range over all integers.

Corrected statement: in item 2 the nonnegativity of `x` and `y` is dropped (`x`, `y` range over `ℤ`). With
`x, y ≥ 0` item 2 is false at p = 919, whose only representations by x^2+xy+19y^2 have x and y of opposite signs
(see issue 199044). Items 1 and 3 are unchanged.
-/

namespace OMA.S_oeis_a033212

/-- The three further theorems of the entry, for every prime `p`:
item 1 (two forms, `x, y ≥ 0`), item 2 (`x, y` integers, corrected), item 3 (`x, y` integers). -/
theorem main : ∀ p : ℕ, p.Prime →
    ((p % 30 = 1 ∨ p % 30 = 19) ↔ ∃ x y : ℕ, (p : ℤ) = x ^ 2 - x * y + 4 * y ^ 2) ∧
    ((p % 30 = 1 ∨ p % 30 = 19) ↔ ∃ x y : ℕ, (p : ℤ) = x ^ 2 - x * y + 19 * y ^ 2) ∧
    ((p % 30 = 1 ∨ p % 30 = 19) ↔ ∃ x y : ℤ, (p : ℤ) = x ^ 2 + x * y + 19 * y ^ 2) ∧
    ((p % 30 = 1 ∨ p % 30 = 19) ↔ ∃ x y : ℤ, (p : ℤ) = x ^ 2 + 5 * x * y - 5 * y ^ 2) := by
  sorry

end OMA.S_oeis_a033212
