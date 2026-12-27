import Mathlib

/-!
# A constant-ratio obstruction to the stated lemma

The question's preliminary lemma counts exponents n for all rational α,β.
As stated it cannot hold for any nonempty set Q: choose α to be any element
of Q and β = 1. Then every positive exponent gives the same element of Q.
The theorem gives arbitrarily many distinct positive exponents, so positive
density cannot repair the assertion without restricting β or the counting.

Source: https://mathoverflow.net/questions/147431
Formalization: AI-generated with Codex, submitted by @Genbox.

Corrected statement, following issue 201662: the question itself (can α βⁿ be replaced by α βⁿ + r, for a fixed
rational r, in the quoted lemma?) is added as a second conjunct, with the answer yes: for every rational r there
is a set Q of positive integers whose natural density exists and is positive such that for all rationals α, β
with β ≠ 1 and β ≠ -1 at most two exponents n ≥ 1 give α βⁿ + r ∈ Q. The first conjunct is the previous `main`,
unchanged.
-/

namespace OMA.S_mo_147431

theorem main :
    (∀ Q : Set ℕ, Q.Nonempty → ∀ N : ℕ, ∃ α β : ℚ, ∃ ns : Finset ℕ, N < ns.card ∧
      ∀ n ∈ ns, 0 < n ∧ ∃ k ∈ Q, α * β ^ n = (k : ℚ)) ∧
    ∀ r : ℚ, ∃ Q : Set ℕ, (∀ m ∈ Q, 0 < m) ∧
      (∃ δ : ℝ, 0 < δ ∧ Filter.Tendsto
        (fun X : ℕ => ((Set.ncard {m : ℕ | m ∈ Q ∧ m ≤ X} : ℕ) : ℝ) / X) Filter.atTop (nhds δ)) ∧
      ∀ α β : ℚ, β ≠ 1 → β ≠ -1 →
        {n : ℕ | 0 < n ∧ ∃ m ∈ Q, α * β ^ n + r = (m : ℚ)}.encard ≤ 2 := by sorry

end OMA.S_mo_147431