import Mathlib

/-!
# MathOverflow 116611: minimizers of a least-squares loss with two operators on one period

Corrected statement, following issue 200208: the two minimizers are required to differ at a point of the
interval (0, 1) over which the loss integrates, `∃ x ∈ Ioo (0 : ℝ) 1, s x ≠ t x`, instead of `s ≠ t` as functions
on the whole line. The definitions and the rest of `main` are unchanged; this header is new. The corrected
statement is false: two minimizers agree on (0, 1); see the proof file.
-/

open Set MeasureTheory

namespace OMA.S_mo_116611

noncomputable def loss (r₁ r₂ s : ℝ → ℝ) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1, (s x - r₁ x)^2 + (deriv s x - r₂ x)^2

def IsMinimizer (r₁ r₂ s : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 s ∧ ∀ u : ℝ → ℝ, ContDiff ℝ 1 u → loss r₁ r₂ s ≤ loss r₁ r₂ u

-- Source https://mathoverflow.net/questions/116611.
-- Take the identity and first derivative as the two constant-coefficient
-- operators. Their common kernel is zero. The L² loss is over one period.
theorem main : ∃ r₁ r₂ : ℝ → ℝ, Function.Periodic r₁ 1 ∧ Function.Periodic r₂ 1 ∧
    MemLp r₁ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    MemLp r₂ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    ∃ s t : ℝ → ℝ, (∃ x ∈ Ioo (0 : ℝ) 1, s x ≠ t x) ∧ IsMinimizer r₁ r₂ s ∧ IsMinimizer r₁ r₂ t ∧
      (∀ T : ℝ, 0 < T → ¬ Function.Periodic s T) ∧
      (∀ u, IsMinimizer r₁ r₂ u → ¬ Function.Periodic u 1) := by sorry

end OMA.S_mo_116611
