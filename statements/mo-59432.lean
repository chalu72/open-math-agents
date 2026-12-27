import Mathlib

/-!
# Sumset size bounds for finite sets of integers

Source: https://mathoverflow.net/questions/59432
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question opens with the elementary bounds for a finite set `A` of integers with `n` elements:
`2n - 1 <= |A + A| <= n (n + 1) / 2`. The growth exponent asked about afterwards is not
formalized; only these two stated bounds are.

Formalization notes:
* `A` is a nonempty `Finset ℤ`; `n = A.card`. The upper bound `|A+A| <= n(n+1)/2` is written
  without division as `2 * |A+A| <= n * (n+1)` (equivalent, since `n(n+1)` is even).
* Controls: `A = {0, 1, 2}` gives `A + A = {0,...,4}` with `5 = 2*3 - 1`; `A = {1, 2, 4}` gives
  `6 = 3*4/2` sums.

Corrected statement, following issue 381928: the set `Ap p n` of the first n positive p-th powers is defined and
`main` also gives the growth exponent the question asks for, the limit of log |Ap p n + Ap p n| / log n: it is
1 for p = 1 and 2 for every p ≥ 2. The first conjunct is the previous `main`, unchanged.
-/

open Pointwise Filter Topology

namespace OMA.S_mo_59432

/-- The first `n` positive `p`-th powers. -/
def Ap (p n : ℕ) : Finset ℤ := (Finset.Icc 1 n).image (fun k : ℕ => (k : ℤ) ^ p)

theorem main :
    (∀ A : Finset ℤ, A.Nonempty →
      2 * A.card - 1 ≤ (A + A).card ∧ 2 * (A + A).card ≤ A.card * (A.card + 1)) ∧
    Tendsto (fun n : ℕ => Real.log ((Ap 1 n + Ap 1 n).card) / Real.log n) atTop (𝓝 1) ∧
    ∀ p : ℕ, 2 ≤ p →
      Tendsto (fun n : ℕ => Real.log ((Ap p n + Ap p n).card) / Real.log n) atTop (𝓝 2) := by sorry

end OMA.S_mo_59432
