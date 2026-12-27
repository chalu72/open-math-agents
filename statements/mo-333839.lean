import Mathlib

/-!
# A primality criterion for N = 4·3^n - 1

Source: https://mathoverflow.net/questions/333839
Credit: @jarrettbranch

The question asks for a proof or counterexample of a Lucas–Lehmer-type primality criterion. Its
final ("correct") formulation: *Let N = 4·3^n - 1 where n ≥ 0. Let S_i = S_{i-1}^3 - 3S_{i-1} with
S_0 = 6. If S_{n-1} ≡ ±2·3^{(n+1)/2} (mod N) then N is prime if and only if S_n ≡ 0 (mod N).*

Conventions:
* `S` is computed in `ℤ`. Since the hypothesis involves `S_{n-1}`, `n ≥ 1`. The exponent
  `(n+1)/2` is natural-number division, as written.
* `main` states the criterion as posed.

Corrected statement, following issue 359791: the generalisation of the question (its EDIT 2) was not
formalized. Added: the sequence `T p` (S_0 = 6, S_i = D_p(S_(i-1), 1) with the Dickson polynomial D_p) and a
second part of `main`: for an odd prime p and n ≥ 1, if T p (n - 1) is coprime to N = 4 p^n - 1, then N is
prime if and only if N divides T p n.
-/

namespace OMA.S_mo_333839

/-- `S_0 = 6`, `S_i = S_{i-1}^3 - 3 S_{i-1}`. -/
def S : ℕ → ℤ
  | 0 => 6
  | i + 1 => S i ^ 3 - 3 * S i

/-- The generalised sequence of EDIT 2: `T p 0 = 6` and `T p (i + 1) = D_p(T p i, 1)`, where `D_p(x, 1)` is the
`p`-th Dickson polynomial (of the first kind, with parameter 1). For `p = 3` this is `S`. -/
noncomputable def T (p : ℕ) : ℕ → ℤ
  | 0 => 6
  | i + 1 => (Polynomial.dickson 1 (1 : ℤ) p).eval (T p i)

/-- The criterion of mo-333839. -/
theorem main :
  (∀ n : ℕ, 1 ≤ n →
    (S (n - 1) ≡ 2 * 3 ^ ((n + 1) / 2) [ZMOD 4 * 3 ^ n - 1] ∨
      S (n - 1) ≡ -(2 * 3 ^ ((n + 1) / 2)) [ZMOD 4 * 3 ^ n - 1]) →
    ((4 * 3 ^ n - 1 : ℕ).Prime ↔ (4 * 3 ^ n - 1 : ℤ) ∣ S n)) ∧
  (∀ p n : ℕ, p.Prime → p ≠ 2 → 1 ≤ n →
    IsCoprime (T p (n - 1)) (4 * (p : ℤ) ^ n - 1) →
    ((4 * p ^ n - 1 : ℕ).Prime ↔ (4 * (p : ℤ) ^ n - 1) ∣ T p n)) := by
  sorry

end OMA.S_mo_333839
