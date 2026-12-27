import Mathlib

/-!
# Inverse of a matrix with binomial coefficients

Let `a(n,k) = (-1)^k * binomial(2n-k, k)` for `0 <= k <= n` and `0` otherwise; the question
says the first column of the inverse of `(a(i,j))` is `1, 1, 2, 8, 56, 608, 9440, ...` (median
Genocchi numbers). For `b(n,k) = (-1)^k * binomial(2n+1-k, k)` (`0 <= k <= n`, else `0`) the
question lists the first terms of the first column of the inverse as
`1, 1/2, 1/3, 1/3, 8/15, 4/3, 512/105, 368/15` and states that multiplying the `n`-th term by
`n!` (terms numbered from `n = 1`, i.e. `(i+1)!` for the term of index `i`) gives
`1, 1, 2, 8, 64, 960, 24576, 989184`.

Both matrices are lower triangular with nonzero diagonal, so the first column `x` of the inverse
is the unique solution of `M x = e_0`. This formalizes the listed initial terms: the vectors
above (7 terms for `a`, 8 terms for `b`) solve `M x = e_0` for the corresponding top-left
`7 x 7` and `8 x 8` truncations (exact for lower triangular matrices), and the factorial
rescaling of the `b`-column gives the stated integers. The question about a general formula
for all terms is not formalized.

Source: https://mathoverflow.net/questions/49878

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Corrected statement, following issue 381861: a closed formula `c` in Bernoulli numbers is defined and `main` also
says, for every size, that `c` is the first column of the inverse of the matrix `b`, and gives the asker's formula
for the even-indexed terms and the even part of his generating-function identity. The first three conjuncts are
the previous `main`, unchanged.
-/

namespace OMA.S_mo_49878

/-- `a(n,k) = (-1)^k * binomial(2n-k, k)` for `k <= n`, else `0`, as an `N x N` rational matrix. -/
def Am (N : ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.of fun n k => if k.val ≤ n.val then (-1 : ℚ) ^ k.val * (Nat.choose (2 * n.val - k.val) k.val : ℚ) else 0

/-- `b(n,k) = (-1)^k * binomial(2n+1-k, k)` for `k <= n`, else `0`, as an `N x N` rational matrix. -/
def Bm (N : ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.of fun n k => if k.val ≤ n.val then (-1 : ℚ) ^ k.val * (Nat.choose (2 * n.val + 1 - k.val) k.val : ℚ) else 0

/-- The closed formula for the first column of the inverse of `(b(n,k))`, in Bernoulli numbers
(`bernoulli 1 = -1/2`). -/
def c (n : ℕ) : ℚ :=
  (-1) ^ n * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℚ) * (n + j + 1) * bernoulli (n + j)

theorem main :
    (Am 7).mulVec ![(1 : ℚ), 1, 2, 8, 56, 608, 9440] = Pi.single 0 1 ∧
    (Bm 8).mulVec ![(1 : ℚ), 1/2, 1/3, 1/3, 8/15, 4/3, 512/105, 368/15] = Pi.single 0 1 ∧
    (∀ i : Fin 8, (![(1 : ℚ), 1/2, 1/3, 1/3, 8/15, 4/3, 512/105, 368/15] i) * (((i : ℕ) + 1).factorial : ℚ)
      = ![(1 : ℚ), 1, 2, 8, 64, 960, 24576, 989184] i) ∧
    (∀ N : ℕ, (Bm (N + 1)).mulVec (fun i : Fin (N + 1) => c i) = Pi.single 0 1) ∧
    (∀ n : ℕ, c (2 * n + 2) = -∑ j ∈ Finset.range (n + 1),
      ((2 * n + 2).choose (2 * j + 1) : ℚ) * (2 * n + 2 * j + 5) * bernoulli (2 * n + 2 * j + 4)) ∧
    (∀ m : ℕ, ∑ n ∈ Finset.range (m + 1), (-1 : ℚ) ^ n * ((2 * m - n).choose n : ℚ) * c n
      = (2 * m + 1) * bernoulli (2 * m)) := by
  sorry

end OMA.S_mo_49878
