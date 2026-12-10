import Mathlib

/-!
# For every `b`, is there `a` with digit sum of `a^b` equal to `a`?

Source: https://math.stackexchange.com/questions/3193902
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

Conjecture (asker): given a positive integer `b`, there exists a positive integer `a` such that the
decimal digit sum of `a^b` equals `a` (e.g. `9² = 81`, `8³ = 512`, `46⁵ = 205962976`).

Corrected statement (the result is flagged in content/open_review.json): `a` is required to be greater than 1, the
version the question intends (a = 1 works for every `b` and makes the literal statement trivial). This version is false:
for b = 105 no a > 1 equals the decimal digit sum of a^105 (compare OEIS A133509).
-/

namespace OMA.S_mse_3193902

/-- For every `b ≥ 1` some `a > 1` equals the digit sum of `a^b`. -/
theorem main : ∀ b : ℕ, 1 ≤ b → ∃ a : ℕ, 1 < a ∧ (Nat.digits 10 (a ^ b)).sum = a := by
  sorry

end OMA.S_mse_3193902
