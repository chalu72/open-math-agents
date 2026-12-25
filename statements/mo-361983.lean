import Mathlib

/-! # The Node Theorem - an argument from physics
Source: https://mathoverflow.net/questions/361983

We test the stated ordering by magnitude in the regular real Dirichlet problem on
`[0,1]`. The index is zero-based and only interior zeros are counted.

Corrected statement, following issue 186054: the eigenvalues below `E` are now counted in the usual order of
the real numbers (`a < E`, `F = a`) and not by absolute value (`a < |E|`, `|F| = a`), so the sentence above
about the ordering by magnitude no longer applies. Nothing else is changed. The corrected statement is Sturm's
oscillation theorem for this Dirichlet problem and is true; see the proof file. (The question of the source is
whether a physics argument for that theorem can be made rigorous; the statement, also in this form, is the
theorem itself.)
-/
namespace OMA.S_mo_361983

def Eigenfunction (c : ℝ) (V : ℝ → ℝ) (E : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ u 0 = 0 ∧ u 1 = 0 ∧
  (∃ x ∈ Set.Ioo (0 : ℝ) 1, u x ≠ 0) ∧
  ∀ x ∈ Set.Ioo (0 : ℝ) 1, -c * deriv (deriv u) x + V x * u x = E * u x

theorem main :
    ∀ (c : ℝ) (V : ℝ → ℝ), 0 < c → Continuous V →
    ∀ (E : ℝ) (u : ℝ → ℝ), Eigenfunction c V E u →
      let lower := {a : ℝ | a < E ∧ ∃ F v, Eigenfunction c V F v ∧ F = a}
      let nodes := {x ∈ Set.Ioo (0 : ℝ) 1 | u x = 0}
      lower.Finite → nodes.Finite ∧ nodes.ncard = lower.ncard := by sorry

end OMA.S_mo_361983
