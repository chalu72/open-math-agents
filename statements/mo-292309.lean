import Mathlib

/-!
# Trace bounds `tr (AB)^k ≤ tr f_k(A) + tr f_k(B)` for `k = 1, 2`
The question asks for a bound `tr (AB)^k ≤ tr f_k(A) + tr f_k(B)` for Hermitian matrices `A, B`,
and states two cases: for `k = 1` the bound with `f_1(x) = x^2/2`, and for `k = 2` the bound with
`f_2(x) = x^4/2` (obtained from `tr [A,B]^2 ≤ 0`). The original file formalized exactly these two stated
cases for complex Hermitian `n × n` matrices (traces of products of Hermitian matrices are real, so
the real part is compared):
`Re tr (AB) ≤ (1/2) Re tr A^2 + (1/2) Re tr B^2` and
`Re tr (AB)^2 ≤ (1/2) Re tr A^4 + (1/2) Re tr B^4`.
It did not address `k ≥ 3` (the conjecture `f_k(x) = x^{2k}/2`).

Source: https://mathoverflow.net/questions/292309

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Changed statement: `main` now states the conjectured bound with `f_k(x) = x^{2k}/2` for every `k`:
`Re tr (AB)^k ≤ (1/2) Re tr A^{2k} + (1/2) Re tr B^{2k}` (see issue 137132). The cases `k = 1, 2` of the original file are
instances.
-/

namespace OMA.S_mo_292309

theorem main : ∀ (n k : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), A.IsHermitian → B.IsHermitian →
    ((A * B) ^ k).trace.re ≤ (1 / 2) * (A ^ (2 * k)).trace.re + (1 / 2) * (B ^ (2 * k)).trace.re := by sorry

end OMA.S_mo_292309
