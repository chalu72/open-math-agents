import Mathlib

/-!
# Interval precedence as four endpoint inequalities
The question describes interval precedence by four coordinate comparisons.
For intervals with ordered real endpoints, these four comparisons are
equivalent to the right endpoint of the first being strictly before the
left endpoint of the second.

Source: https://mathoverflow.net/questions/106892
Formalization: AI-generated with Codex, submitted by @Genbox.

Corrected statement, following issue 216945: besides the remark about intervals, `main` now answers the
question for conjunctions of comparisons. For a set E of index pairs let x ≺ y mean x_i < y_j for all (i, j)
in E (`rel`). This is a strict partial order on tuples (irreflexive and transitive) if and only if the digraph
E contains a directed cycle and every edge of E is the composition of two edges of E. The classification is
from a comment by siddsg7 in that issue. Other Boolean combinations of comparisons are not covered.
-/

namespace OMA.S_mo_106892

/-- For a set `E` of index pairs: `x i < y j` for every `(i, j)` in `E`. -/
def rel {n : ℕ} (E : Finset (Fin n × Fin n)) (x y : Fin n → ℕ) : Prop := ∀ p ∈ E, x p.1 < y p.2

theorem main : (∀ a b c d : ℝ, a ≤ b → c ≤ d →
    (b < c ↔ a < c ∧ a < d ∧ b < c ∧ b < d)) ∧
    ∀ (n : ℕ) (E : Finset (Fin n × Fin n)),
    ((∀ x, ¬ rel E x x) ∧ (∀ x y z, rel E x y → rel E y z → rel E x z)) ↔
    ((∃ i, Relation.TransGen (fun a b => (a, b) ∈ E) i i) ∧
      ∀ p ∈ E, ∃ k, (p.1, k) ∈ E ∧ (k, p.2) ∈ E) := by sorry

end OMA.S_mo_106892