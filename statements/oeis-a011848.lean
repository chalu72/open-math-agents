import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Bounds.Defs

/-!
# The proposed maximum-index description of A011848 at n = 2

Peter Kagey's November 18, 2016 comment in A011848 specifies n = 2.
The compared sequence A123663 counts shared edges in a square spiral and
has offset 1. Its published integer-square-root formula is used below.
A000217 has offset 0 and gives the triangular numbers.

Sources: https://oeis.org/A011848, https://oeis.org/A123663,
https://oeis.org/A000217 (OEIS Foundation, CC BY-SA 4.0).
Credit: @yukimiyazaki

Corrected version (review report 115711). The comment reads "For n = 2", an evident slip for
"n > 2": at n = 2 the bound is triangular(0) = 0 and no k is admissible, so the single case
n = 2 says nothing. The statement below is the description for every n ≥ 3.
-/

namespace OMA.S_oeis_a011848

def a (n : ℕ) : ℕ := n.choose 2 / 2

def edges (k : ℕ) : ℕ := 2*k - 1 - (4*k - 1).sqrt

def triangular (m : ℕ) : ℕ := m*(m+1)/2

def candidates (n : ℕ) : Set ℕ := {k | 1 ≤ k ∧ edges k < triangular (n-2)}

theorem main : ∀ n : ℕ, 3 ≤ n → IsGreatest (candidates n) (a n) := by
  sorry

end OMA.S_oeis_a011848
