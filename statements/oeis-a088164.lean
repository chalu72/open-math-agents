import Mathlib

/-!
# A088164: Mestrovic's power-sum characterization of Wolstenholme primes

Source: https://oeis.org/A088164
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Title: A088164: Wolstenholme primes: primes p such that binomial(2p-1,p-1) == 1 (mod p^4).

Statement:
Romeo Mestrovic conjectures that an integer n >= 2 is a Wolstenholme prime if and only if
S_{n-2}(n) == 0 (mod n^3), where S_k(i) denotes the sum of the k-th powers of the positive
integers up to and including (i-1) (Mestrovic, 2012, conjecture 2.10).

Corrected statement, following issue 158073: the conjecture of the source is about all integers n >= 2, not
only about primes (for primes the equivalence is proved in the source), and `main` is stated in the form that
issue proposes. The corrected statement is false (a composite n satisfies the congruence); see the proof file.
-/

namespace OMA.S_oeis_a088164

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ((Nat.Prime n ∧ Nat.choose (2 * n - 1) (n - 1) ≡ 1 [MOD n ^ 4]) ↔
        (∑ j ∈ Finset.Ico 1 n, j ^ (n - 2)) ≡ 0 [MOD n ^ 3]) := by
  sorry

end OMA.S_oeis_a088164
