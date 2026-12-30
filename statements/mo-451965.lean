import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.RelClasses

/-!
# Limit-ordinal test sequence for an order on the natural numbers

Source: https://mathoverflow.net/questions/451965 (comment 0 on the question).
Credit: @yhay81

Given a strict linear order `lt` on `ℕ` (in particular, any well-order on `ℕ`), define a partial
sequence `a : ℕ → Option ℕ` by `a 0 = some 0` and, when `a n = some v`, taking `a (n + 1)` to be
`some m` for the least `m : ℕ` such that every `k ≤ v` has some `l < m` with `lt k l` (and `none`
if no such `m` exists). The comment claims that `A = {a_i : a_i is defined}` is infinite if and
only if the well-order is a limit ordinal (equivalently, `lt` has no maximum element).

Added as second part of `main`: the complement of `A` is always infinite (claimed in the same comment).

Not stated here: the Turing machine /
parameter-free $\alpha$-recursivity conjecture from the question.

Supplemented statement, following issue 278704 and the earlier docstring: the comment's second claim, that the
complement of `A` is always infinite, was not stated. `main` keeps the earlier equivalence and adds it.
-/

namespace OMA.S_mo_451965

noncomputable def nextVal (lt : ℕ → ℕ → Prop) (v : ℕ) : Option ℕ :=
  letI := Classical.propDecidable
  if h : ∃ m : ℕ, ∀ k ≤ v, ∃ l < m, lt k l then
    some (Nat.find h)
  else
    none

noncomputable def seq (lt : ℕ → ℕ → Prop) : ℕ → Option ℕ
  | 0 => some 0
  | n + 1 => (seq lt n).bind (nextVal lt)

theorem main :
    (∀ (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt],
      {v : ℕ | ∃ n : ℕ, seq lt n = some v}.Infinite ↔ ∀ x : ℕ, ∃ y : ℕ, lt x y) ∧
    (∀ (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt],
      {v : ℕ | ∃ n : ℕ, seq lt n = some v}ᶜ.Infinite) := by
  sorry

end OMA.S_mo_451965
