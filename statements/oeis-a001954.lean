import Mathlib

/-!
# OEIS A001954: 2-Wythoff positions and tails of ζ(3)

Source: https://oeis.org/A001954
`a n = ⌊(n + 1/2)(2 + √2)⌋` (winning positions in the 2-Wythoff game). Let
`s(n) = ζ(3) - ∑_{k=1}^{n} 1/k³`. Conjecture: for `n ≥ 1`, `s(a(n)) < 1/n² < s(a(n) - 1)`.
(The entry's conjecture continues with a statement about the difference sequence of A049473,
which is not included here.)

-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

Corrected statement (review report #119617): the comment is cross-posted from A049473
("Nearest integer to n/sqrt(2)"), where it stands word for word, and its `a(n)` is A049473(n);
it names A001954 only as the positions of the 0's in the difference sequence of A049473. So `a`
is now `a n = ⌊n / √2 + 1/2⌋`, the nearest integer to `n / √2`. With A001954 itself the
inequality fails for every `n` for reasons of size (`s(k)` is about `1/(2k²)`).
-/

namespace OMA.S_oeis_a001954

open Real

/-- A049473: the nearest integer to `n / √2` (there are no ties, `n / √2` being irrational
for `n ≥ 1`). -/
noncomputable def a (n : ℕ) : ℕ := ⌊(n : ℝ) / √2 + 1 / 2⌋₊

/-- The tail `ζ(3) - ∑_{k ≤ n} 1/k³`. -/
noncomputable def s (n : ℕ) : ℝ :=
  (riemannZeta 3).re - ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ 3

theorem main :
    ∀ n : ℕ, 1 ≤ n → s (a n) < 1 / (n : ℝ) ^ 2 ∧ 1 / (n : ℝ) ^ 2 < s (a n - 1) := by
  sorry

end OMA.S_oeis_a001954
