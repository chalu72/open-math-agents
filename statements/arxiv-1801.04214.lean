import Mathlib

/-!
# Units of the form 1 + p^ρ (X + Y √m) in a real quadratic field

Source: https://arxiv.org/abs/1801.04214, the unnumbered Lemma in the subsection "Reciprocal
study" (label `reciprocal`) (Georges Gras, "Heuristics in direction of a p-adic Brauer-Siegel
theorem")

The lemma, for a prime `p`, `ρ ≥ 2`, a squarefree integer `m` and `X, Y ∈ ℤ`: the number
`η = 1 + p^ρ (X + Y √m)` is a unit of `ℚ(√m)` if and only if `X = p^ρ a` and
`a (2 + p^{2ρ} a) = m b^2` (if `p ≠ 2`), resp. `a (1 + 2^{2ρ-2} a) = m b^2` (if `p = 2`),
for some `a, b ∈ ℤ`.

Conventions. "Unit of `ℚ(√m)`" means a unit of its ring of integers. The number `η` lies in
`ℤ[√m]`, and an element of `ℤ[√m]` is a unit of the ring of integers exactly when its norm is
`±1`, that is when it is a unit of `ℤ[√m]`; so `η` is stated as an element of `ℤ√m`
(`Zsqrtd m`, the pair `⟨1 + p^ρ X, p^ρ Y⟩`), and the lemma's two cases are joined with
`if p = 2`. The variable `b` is unrelated to `Y` in the printed statement, as here (the proof
takes `b = Y`).

Credit: @yhay81

Not stated: the heuristics on the `p`-adic Brauer–Siegel constant `C_p(K)` and the
paper's conjectures.

Corrected statement (the result is flagged in content/open_review.json): two changes in one line of `main`.
(1) `b = Y` is required, as in the paper's proof; with `b` free the right side holds for X = 0, a = b = 0 and any Y,
while `1 + p^ρ Y √m` is not a unit for Y ≠ 0. (2) For `p = 2` the condition on X is `X = 2^(ρ-1) a`, which is what the
equation `a (1 + 2^{2ρ-2} a) = m b^2` corresponds to; with `X = 2^ρ a` the unit `9 + 4√5` (p = 2, ρ = 2, m = 5) is lost.
-/

namespace OMA.S_arxiv_1801_04214

theorem main : ∀ (p ρ : ℕ) (m X Y : ℤ), p.Prime → 2 ≤ ρ → Squarefree m →
    (IsUnit (⟨1 + (p : ℤ) ^ ρ * X, (p : ℤ) ^ ρ * Y⟩ : ℤ√m) ↔
      ∃ a b : ℤ, b = Y ∧ X = (if p = 2 then 2 ^ (ρ - 1) else (p : ℤ) ^ ρ) * a ∧
        (if p = 2 then a * (1 + 2 ^ (2 * ρ - 2) * a) = m * b ^ 2
          else a * (2 + (p : ℤ) ^ (2 * ρ) * a) = m * b ^ 2)) := by
  sorry

end OMA.S_arxiv_1801_04214
