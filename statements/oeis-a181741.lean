import Mathlib

/-!
# A181741: Primes of the form 2^t-2^k-1, k>=1

Source: https://oeis.org/A181741
Author of the entry: Vladimir Shevelev, Nov 08 2010.

Conjecture (from the %F line of the entry): "Conjecture: equals the intersection of
A000040 and A081118 or the intersection of A000040 and A089633. [R. J. Mathar, Nov 18 2010]"

Formalization notes.
* `IsA181741 p` follows the name: p is prime and p = 2^t - 2^k - 1 for some naturals t, k
  with k >= 1. The arithmetic is done in the integers, so no truncated subtraction occurs.
* `ones m` and `zeros m` count the 1's and 0's of the binary representation of m, read off
  `Nat.digits 2 m` (for m = 0 this list is empty; 0 is in A089633 either way).
* A081118 is the triangle whose n-th row lists the first n numbers having exactly n 1's in
  binary. So m is a term iff, with n = ones m, we have n >= 1 and fewer than n numbers
  below m have exactly n 1's. `IsA081118` states exactly this.
* A089633: numbers having no more than one 0 in their binary representation.
* The two descriptions in the conjecture are read as alternative descriptions of the same
  set, so the statement is the conjunction of the two set equalities.
* Corrected version (review report 122232). A089633 also contains the numbers 2^t - 2^0 - 1 =
  2^t - 2, which are even; the only prime among them is 2 (binary 10, one 0). The prime 2 is
  not of the form 2^t - 2^k - 1 with k >= 1, because those numbers are odd. So the second
  description is stated for the primes other than 2. Without this exclusion the statement is
  refuted by p = 2 alone, which says nothing about the conjecture.
-/

namespace OMA.S_oeis_a181741

/-- Number of 1's in the binary representation of m. -/
def ones (m : ℕ) : ℕ := (Nat.digits 2 m).count 1

/-- Number of 0's in the binary representation of m. -/
def zeros (m : ℕ) : ℕ := (Nat.digits 2 m).count 0

/-- A181741: primes of the form 2^t - 2^k - 1 with k >= 1. -/
def IsA181741 (p : ℕ) : Prop :=
  p.Prime ∧ ∃ t k : ℕ, 1 ≤ k ∧ (p : ℤ) = 2 ^ t - 2 ^ k - 1

/-- A081118: m is among the first n numbers with exactly n 1's in binary, n = ones m. -/
def IsA081118 (m : ℕ) : Prop :=
  1 ≤ ones m ∧ ((Finset.range m).filter (fun j => ones j = ones m)).card < ones m

/-- A089633: numbers having no more than one 0 in their binary representation. -/
def IsA089633 (m : ℕ) : Prop := zeros m ≤ 1

theorem main :
    {p : ℕ | IsA181741 p} = {p : ℕ | p.Prime} ∩ {m : ℕ | IsA081118 m} ∧
    {p : ℕ | IsA181741 p} = {p : ℕ | p.Prime ∧ p ≠ 2} ∩ {m : ℕ | IsA089633 m} := by
  sorry

end OMA.S_oeis_a181741
