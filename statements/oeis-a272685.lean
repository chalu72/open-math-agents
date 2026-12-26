import Mathlib

/-!
# A272685: every term of A272684 appears in A265432

Source: https://oeis.org/A272685

Credit: @max-otc

Claim: every term of A272684 occurs in A265432, i.e. for every such k there is an index m with A265432(m) = k, that is, concat(1,k) and concat(m,k) are both squares and no smaller positive k' has this property for the same m.
Conventions: A272671 is taken to be the positive k (no leading zeros) with concat(1,k) a square, which matches the listed data. A272684 consists of those k that are not 100^j * k' with j ≥ 1 and k' also in A272671.
concat(a,b) is a * 10^(number of decimal digits of b) + b, and 0 has one digit.
Not stated here: the sequence A272685 itself (the smallest such m).

Corrected statement, following issue 179581: k is the value A265432(m) at some index m (A265432(m) is the
smallest positive k with concat(1,k) and concat(m,k) both squares), not the index; the original had index and
value swapped and no minimality. Everything else is unchanged. The corrected statement is true; see the proof file.
-/

namespace OMA.S_oeis_a272685

/-- Number of decimal digits, with 0 having one digit. -/
def len (m : ℕ) : ℕ := if m = 0 then 1 else (Nat.digits 10 m).length

/-- Decimal concatenation of a and b. -/
def cat (a b : ℕ) : ℕ := a * 10 ^ len b + b

/-- Membership in A272671: k > 0 with concat(1,k) a square. -/
def InA272671 (k : ℕ) : Prop := 0 < k ∧ IsSquare (cat 1 k)

/-- Membership in A272684: in A272671 and not 100^j times a term of A272671, j ≥ 1. -/
def InA272684 (k : ℕ) : Prop :=
  InA272671 k ∧ ¬ ∃ j k' : ℕ, 1 ≤ j ∧ InA272671 k' ∧ k = 100 ^ j * k'

theorem main : ∀ k : ℕ, InA272684 k →
    ∃ m : ℕ, IsSquare (cat 1 k) ∧ IsSquare (cat m k) ∧
      ∀ k' : ℕ, 0 < k' → k' < k → ¬ (IsSquare (cat 1 k') ∧ IsSquare (cat m k')) := by
  sorry

end OMA.S_oeis_a272685
