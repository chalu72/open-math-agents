import Mathlib

/-!
# A093652: identifying its denominator sequence with A082630
Sources: https://oeis.org/A093652 and https://oeis.org/A082630
Credit: @rgoldman73-dev (Codex).

The conjecture is b(n) = A082630(n) for every n >= 1. The auxiliary
sequence b has initial values 1, 2, 5, 8 and recurrence
b(n) = 4*b(n-2) - b(n-4) for n >= 5.

A082630 is specified as in the OEIS entry: S(0) = (1, 1) and S(n+1) = I(S(n)),
where I inserts x + y between any two adjacent terms x, y of the row with
7*y <= 11*x (all insertions of a round are decided on the old row), and the
sequence is the termwise limit of the rows. `main` says that for every n >= 1
the n-th term of S(m) equals b(n) for all sufficiently large m. Integer values
retain ordinary subtraction in the recurrence; index n-1 is used because the
source starts at n=1.

Corrected statement, following issue 258085: A082630 is no longer specified by the sequential (X, Y) algorithm
of a 2025 comment (`step`, `state`, `a082630` are removed) but by its definition in the OEIS entry, the limit
of the rows produced by simultaneous insertion (`ins`, `S`). `main` now includes the existence of the limit.
-/

namespace OMA.S_oeis_a093652

def ins : List ℤ → List ℤ
  | x :: y :: l => if 7 * y ≤ 11 * x then x :: (x + y) :: ins (y :: l) else x :: ins (y :: l)
  | l => l

def S : ℕ → List ℤ
  | 0 => [1, 1]
  | n + 1 => ins (S n)

def bZero : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | 2 => 5
  | 3 => 8
  | n + 4 => 4 * bZero (n + 2) - bZero n

def b (n : ℕ) : ℤ := bZero (n - 1)

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → (S m)[n - 1]? = some (b n) := by
  sorry

end OMA.S_oeis_a093652
