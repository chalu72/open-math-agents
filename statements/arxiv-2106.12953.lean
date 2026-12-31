import Mathlib

namespace OMA.S_arxiv_2106_12953

private noncomputable def poch (a q : ℂ) (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, (1 - a * q ^ j)

/-- The two series changed by the author's revision v2 of the paper (22 December 2026), at an odd
primitive n-th root, in the form of v2: `U_1(-q)` with the corrected denominator
`(-q^2; q^4)_{k+1}` (v2, (2.3) and Section 6; v1 and the earlier statement had the index `k`),
and the inverse series `U_1'(-q)` of Corollary 3 of v2. The numerator forces each series to
terminate; the last possible nonzero term is at k = (n - 1) / 2.

Corrected statement: the author's revision v2 changed the denominator of U_1 from (-q^2;q^4)_k to
(-q^2;q^4)_{k+1}. `main` states the nonvanishing for the corrected U_1 and its inverse series only.
-/
private noncomputable def correctedU1Values (n : ℕ) (q : ℂ) : List ℂ :=
  let short := Finset.range ((n + 1) / 2)
  [
    ∑ k ∈ short, (-q) ^ ((k + 1) ^ 2) * poch q (q ^ 2) k / poch (-(q ^ 2)) (q ^ 4) (k + 1),
    -∑ k ∈ short, q ^ (2*k + 1) * poch q (q ^ 2) k / poch (-(q ^ 2)) (q ^ 4) (k + 1)
  ]

/-- Conjecture 1 of https://arxiv.org/abs/2106.12953 (v1) for the corrected function `U_1` of v2
and its inverse series: both are nonzero at every primitive root of odd positive order.
(v2 proves this only for sufficiently large odd order and no longer states the conjecture.
The other 21 values of the earlier statement are unchanged by v2 and are not restated here.) -/
theorem main : ∀ n : ℕ, Odd n → ∀ q : ℂ, IsPrimitiveRoot q n → ∀ z ∈ correctedU1Values n q, z ≠ 0 := by
  sorry

end OMA.S_arxiv_2106_12953
