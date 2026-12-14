import Mathlib

/-! # A264155: least exponent for which a power of the divisor sum divides an integer
Source: https://oeis.org/A264155

Corrected statement: in `Qualifies` the divisibility is `m ∣ σ(m) ^ k` (as in the entry's program and data);
the literal `σ(m) ^ k ∣ m` is impossible for `m > 1`.
-/

namespace OMA.S_oeis_a264155

/-- The defining condition, with exponents restricted to positive integers. -/
def Qualifies (n m : ℕ) : Prop :=
  0 < m ∧ IsLeast {k : ℕ | 0 < k ∧ m ∣ (∑ d ∈ m.divisors, d) ^ k} n

/-- The conjectured sequence must exist at every index above one, and its
explicit proposed upper bound at index 27 is `2^27 * 5`. -/
theorem main :
    (∀ n : ℕ, 1 < n → ∃ a : ℕ, IsLeast {m : ℕ | Qualifies n m} a) ∧
    (∃ a : ℕ, IsLeast {m : ℕ | Qualifies 27 m} a ∧ a ≤ 2^27 * 5) := by
  sorry

end OMA.S_oeis_a264155
