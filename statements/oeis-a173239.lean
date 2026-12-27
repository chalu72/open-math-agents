import Mathlib

/-!
# A173239: row sums of the shifted-partition triangles count the parts `k`

Source: https://oeis.org/A173239

A173239 is the triangle `T(n, j) = A000041(n - 3*j)` for `0 ≤ j ≤ floor(n/3)` (column `j` is the
partition numbers shifted down `3*j` times). Its entry refers to the conjectures in A173238. The
first of them (Gary W. Adamson, 2010): for the triangle with columns shifted down `k` times,
`T_k(n, j) = A000041(n - k*j)`, `0 ≤ j ≤ floor(n/k)`, the row sums are the numbers of parts equal
to `k` in all partitions (A173238 is `k = 2` with row sums A024786; A173239 is `k = 3` with row
sums A024787, "starting with the first 1", i.e. row `n` corresponds to partitions of `n + k`).

`main` states this for every `k ≥ 1`: the sum of row `n` of the `k`-th triangle equals the total
number of parts equal to `k` over all partitions of `n + k`. The partition number `A000041(m)` is
`Fintype.card (Nat.Partition m)`.

Corrected statement, following issue 323792: of the three conjectures only the first was formalized. Added:
`ruler k m` (one plus the exponent of the highest power of k dividing m), `A k n` (the coefficients of the
Euler transform of the k-th ruler sequence, as a finite product) and a second part of `main`, the third
conjecture P(x) = A_k(x)/A_k(x^k) in coefficient form: Σ_{j ≤ n/k} p(n − kj) A k j = A k n for k ≥ 2.
-/

namespace OMA.S_oeis_a173239

/-- The partition number `p(m)` (OEIS A000041). -/
def p (m : ℕ) : ℕ := Fintype.card (Nat.Partition m)

/-- The triangle with columns shifted down `k` times: `T_k(n, j) = p(n - k*j)` (used for
`j ≤ n / k`); `k = 3` is A173239. -/
def T (k n j : ℕ) : ℕ := p (n - k * j)

/-- Row sum of row `n` of the `k`-th triangle. -/
def rowSum (k n : ℕ) : ℕ := ∑ j ∈ Finset.range (n / k + 1), T k n j

/-- The total number of parts equal to `k` over all partitions of `m` (A024786 for `k = 2`,
A024787 for `k = 3`). -/
def numParts (k m : ℕ) : ℕ := ∑ π : Nat.Partition m, π.parts.count k

def ruler (k m : ℕ) : ℕ := padicValNat k m + 1

noncomputable def A (k n : ℕ) : ℕ :=
  PowerSeries.coeff n
    (∏ m ∈ Finset.Icc 1 n, (PowerSeries.mk fun i => if m ∣ i then (1 : ℕ) else 0) ^ ruler k m)

/-- The first of the three A173238 conjectures referenced by A173239 (the second, on the
matrix-power limit, is not formalized here; the third, `P(x) = A_k(x)/A_k(x^k)` with Euler transforms
of ruler functions, is the second part below): for every `k ≥ 1` and `n ≥ 0`, the row sums of the `k`-shifted partition
triangle are the numbers of parts `k` in all partitions of `n + k`. -/
theorem main :
    (∀ k n : ℕ, 1 ≤ k → rowSum k n = numParts k (n + k)) ∧
    ∀ k n : ℕ, 2 ≤ k → ∑ j ∈ Finset.range (n / k + 1), T k n j * A k j = A k n := by
  sorry

end OMA.S_oeis_a173239
