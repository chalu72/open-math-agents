import Mathlib

/-!
# Number of elements in $\mathrm{GL}(n,p)$ with maximal order

Source: https://mathoverflow.net/questions/359821/number-of-elements-in-mathrmgln-p-with-maximal-order
Credit: @xor2k

The question (MathOverflow 359821) reads:
  I learned reading this question that $\mathrm{GL}(n,p)$ elements have at most a
  multiplicative order of $p^n -1$.
  I would like to know how many matrices have an order of exactly $p^n -1$. Do they represent a
  majority of matrices in $\mathrm{GL}(n,p)$?

What is stated: both questions, answered. (1) The count, in the form given by Geoff Robinson in a
comment under the question, `#{g | orderOf g = p^n - 1} = φ(p^n - 1) * |GL(n,p)| / (n * (p^n - 1))`,
written without division: `n * (p^n - 1) * # = φ(p^n - 1) * |GL(n,p)|`, for every prime `p` and
every `n ≥ 1`. (2) The answer to the yes-or-no question is no: for every prime `p` and every
`n ≥ 2` these elements are not a majority, `2 * # ≤ |GL(n,p)|`. (The earlier form of this file read
the second question as the claim of a strict majority for all `p` and `n ≥ 1`; that claim is false,
already for `p = n = 2`.) The premise that orders are at most `p^n - 1` is not stated.

Conventions and reading choices:
* `GL(n,p)` is `GL (Fin n) (ZMod p)`, the invertible `n × n` matrices over the field with `p`
  elements; the order of an element is `orderOf` in this group.
* A majority means strictly more than half: `|GL(n,p)| < 2 * #{g | orderOf g = p^n - 1}`; part (2)
  is its negation.
* The question names no particular `n` or `p`, so both parts are for all primes `p`; the count for all
  `n ≥ 1` (`n = 0` is excluded: `GL(0,p)` is trivial and `p^0 - 1 = 0`), the second part for `n ≥ 2`
  (for `n = 1` the elements of order `p - 1` are a majority exactly when `p = 2`).

Corrected statement, following issue 169225: the stated majority claim is false; `main` now states the count
quoted there (Geoff Robinson's comment under the question) and that the elements are never a majority for n ≥ 2.
-/

namespace OMA.S_mo_359821

/-- For every prime `p` and `n ≥ 1`, the number of elements of `GL(n, p)` of order exactly `p^n - 1`
is `φ(p^n - 1) * |GL(n, p)| / (n * (p^n - 1))`; for `n ≥ 2` they are at most half of `GL(n, p)`. -/
theorem main :
    (∀ p : ℕ, p.Prime → ∀ n : ℕ, 1 ≤ n →
      n * (p ^ n - 1) * Nat.card {g : GL (Fin n) (ZMod p) // orderOf g = p ^ n - 1} =
        Nat.totient (p ^ n - 1) * Nat.card (GL (Fin n) (ZMod p))) ∧
    (∀ p : ℕ, p.Prime → ∀ n : ℕ, 2 ≤ n →
      2 * Nat.card {g : GL (Fin n) (ZMod p) // orderOf g = p ^ n - 1} ≤
        Nat.card (GL (Fin n) (ZMod p))) := by
  sorry

end OMA.S_mo_359821
