import Mathlib

/-!
# Analytically continuing Euler's partition function: the pentagonal identity as printed

Source: https://mathoverflow.net/questions/290501 (question body).
Credit: @yhay81

The question body quotes Euler's pentagonal theorem as follows: put `p(k) = 0` for integers
`k ≤ -1`, and let `g_i = (3i² - i)/2`; then `∑_{i=0}^∞ (-1)^i p(k - g_i) = 1_{k=0}`.
This file states that identity as printed, for every `k ≥ 0`, with `p(k)` the number of
partitions of `k` (`Fintype.card (Nat.Partition k)`) and `p(k) = 0` for `k < 0`.
Since `g_i ≥ i` for `i ≥ 1`, every term with `i > k` vanishes, so the series is the finite sum
over `i ∈ {0, …, k}`.

As printed, `i` runs over `i ≥ 0` only, i.e. over the pentagonal numbers `0, 1, 5, 12, …`
and not over the generalized ones `2, 7, 15, …` coming from negative `i`; the theorem itself
sums over all integers `i`.

Not stated here: the corrected identity over all integers `i`, and the question asked (an
analytic continuation of `p` compatible with this identity).

Corrected statement: `g` is defined for every integer `i` and `main` sums over all integers `i` with
`|i| ≤ k` (for `|i| > k` the term is zero, since `g i ≥ |i|`); the sign is `(-1) ^ |i|`.
-/

namespace OMA.S_mo_290501

/-- The partition function, extended by `0` to negative integers. -/
noncomputable def p (k : ℤ) : ℕ := if k < 0 then 0 else Fintype.card (Nat.Partition k.toNat)

/-- The pentagonal number `g_i = (3i² - i)/2`. -/
def g (i : ℤ) : ℤ := (3 * i ^ 2 - i) / 2

/-- The corrected identity: `∑_{i ∈ ℤ} (-1)^i p(k - g_i) = 1_{k=0}` for every `k ≥ 0` (terms with `|i| > k` vanish). -/
theorem main :
    ∀ k : ℕ, ∑ i ∈ Finset.Icc (-(k : ℤ)) k, (-1 : ℤ) ^ i.natAbs * (p ((k : ℤ) - g i) : ℤ) =
      if k = 0 then 1 else 0 := by
  sorry

end OMA.S_mo_290501
