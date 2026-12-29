import Mathlib

/-!
# The degree-one trace case

For the degree-one extension in the question, the trace is the identity.
Hence, for every positive exponent k, the elements with both trace(x)=0 and
trace(xᵏ)=0 are exactly {0}. We state this for the prime field ℤ/pℤ.

Added (second and third part of `main`), for finite fields `K ⊆ L` with `[L : K] = n` and `q = |K|`:
the number of `x ∈ L` with `Tr x = 0` and `Tr (x ^ k) = 0` is, for `n = 2` and every `k > 0`, equal to `1`
if the characteristic is odd and `k` is even, and to `q` otherwise; and for `k = 2`, odd characteristic and
every `n ≥ 2` it is `q^(n-2)` (`p ∤ n`, `n` even), `q^(n-2) + (q-1) q^((n-3)/2) χ((-1)^((n-1)/2) n)`
(`p ∤ n`, `n` odd), `q^(n-2)` (`p ∣ n`, `n` odd), `q^(n-2) - (q-1) q^((n-2)/2) χ((-1)^(n/2))` (`p ∣ n`, `n` even),
`χ` the quadratic character of `K`.

Source: https://mathoverflow.net/questions/158836
Formalization: AI-generated with Codex, submitted by @Genbox.

Supplemented statement, following issue 380972: the statement took the trace from a prime field to itself. `main`
keeps the earlier claim and adds, for an extension of finite fields, the count in degree 2 for every exponent and the
count for the exponent 2 in every degree (odd characteristic), the formulas given in note 242010 and a comment there.
-/

namespace OMA.S_mo_158836

theorem main :
    (∀ p k : ℕ, p.Prime → 0 < k → ∀ x : ZMod p,
      (Algebra.trace (ZMod p) (ZMod p) x = 0 ∧
        Algebra.trace (ZMod p) (ZMod p) (x ^ k) = 0) ↔ x = 0) ∧
    (∀ (K L : Type) [Field K] [Field L] [Fintype K] [Fintype L] [Algebra K L],
      Module.finrank K L = 2 → ∀ k : ℕ, 0 < k →
        Nat.card {x : L // Algebra.trace K L x = 0 ∧ Algebra.trace K L (x ^ k) = 0} =
          if ringChar K ≠ 2 ∧ Even k then 1 else Fintype.card K) ∧
    (∀ (K L : Type) [Field K] [Field L] [Fintype K] [DecidableEq K] [Fintype L] [Algebra K L],
      ringChar K ≠ 2 → ∀ n : ℕ, 2 ≤ n → Module.finrank K L = n →
        (Nat.card {x : L // Algebra.trace K L x = 0 ∧ Algebra.trace K L (x ^ 2) = 0} : ℤ) =
          if (n : K) ≠ 0 then
            (if Even n then (Fintype.card K : ℤ) ^ (n - 2)
             else (Fintype.card K : ℤ) ^ (n - 2) + ((Fintype.card K : ℤ) - 1) *
               (Fintype.card K : ℤ) ^ ((n - 3) / 2) * quadraticChar K ((-1) ^ ((n - 1) / 2) * (n : K)))
          else
            (if Even n then (Fintype.card K : ℤ) ^ (n - 2) - ((Fintype.card K : ℤ) - 1) *
               (Fintype.card K : ℤ) ^ ((n - 2) / 2) * quadraticChar K ((-1) ^ (n / 2))
             else (Fintype.card K : ℤ) ^ (n - 2))) := by sorry

end OMA.S_mo_158836