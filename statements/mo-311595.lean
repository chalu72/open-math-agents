import Mathlib

/-!
# The minimum of a semidefinite program (an SDP conjecture)

Source: https://mathoverflow.net/questions/311595
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question conjectures that for a Hurwitz `A ∈ ℝ^{n×n}` with `trace A = -1`, the minimum of
`trace (A X)` over `X ⪰ 0`, `A X + X Aᵀ ⪯ 0`, `X - I/2 ⪯ 0` equals `-1/2`. As a `2 × 2` example it
takes `A = [[-1, (√3+2)/2], [(√3-2)/2, 0]]` (trace `-1`, a double eigenvalue `-1/2`) and
`X = diag(1/2, -(√3-2)/(2(√3+2)))`, and says "it is easy to see that both constraints are satisfied
and `trace (A X) = -1/2`".

What is formalized: the conjecture itself, for every `n ≥ 2` and every real Hurwitz `A` (all roots of
the characteristic polynomial of the complexified matrix have negative real part) with `trace A = -1`:
`-1/2` is the least value of `trace (A X)` over the feasible `X` (it is attained, and no feasible `X`
gives less). The matrices `A` and `X` of the `2 × 2` example are still defined below, but `main` no longer
refers to them.

Corrected statement, following issue 381385: `main` is the conjecture of the question, quantified over n and A
(feasibility and attainment of -1/2, and the lower bound for every feasible X), instead of the check of the
single 2 × 2 example. The statement is true; see the proof file.
-/

namespace OMA.S_mo_311595

/-- The matrix `A` of the example. -/
noncomputable def A : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1, (Real.sqrt 3 + 2) / 2; (Real.sqrt 3 - 2) / 2, 0]

/-- The matrix `X` of the example. -/
noncomputable def X : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 2, 0; 0, -((Real.sqrt 3 - 2) / (2 * (Real.sqrt 3 + 2)))]

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), 2 ≤ n →
    (∀ μ : ℂ, (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re < 0) → A.trace = -1 →
    IsLeast {t : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef ∧
        (-(A * X + X * A.transpose)).PosSemidef ∧
        ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - X).PosSemidef ∧ (A * X).trace = t} (-1 / 2) := by
  sorry

end OMA.S_mo_311595
