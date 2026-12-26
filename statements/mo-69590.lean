import Mathlib

/-!
# A standard Borel probability with an atom

Source: https://mathoverflow.net/questions/69590
Credit: @marcusbuffett

Corrected statement, following issue 239024: the question asks for an isomorphism mod 0 onto ([0,1], B, λ) with λ
absolutely continuous, and the hypothesis that the measure has no atoms comes from the comments on the question.
The definition `ModZeroIso` and `main` below are the corrected statement that Andre-4949 posted in that issue
(without a proof); they replace the original `main`, which only said that a measure with an atom has no such
model. The title above refers to the original statement. The corrected statement is true; see the proof file.
-/

namespace OMA.S_mo_69590

open MeasureTheory unitInterval

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Isomorphism mod 0: measure preserving maps in both directions that are inverse to each other
almost everywhere. -/
def ModZeroIso (μ : Measure X) (ν : Measure Y) : Prop :=
  ∃ (f : X → Y) (g : Y → X), MeasurePreserving f μ ν ∧ MeasurePreserving g ν μ ∧
    (∀ᵐ x ∂μ, g (f x) = x) ∧ (∀ᵐ y ∂ν, f (g y) = y)

/-- Every σ-finite measure without atoms on an uncountable standard Borel space is isomorphic mod 0 to a
measure on the unit interval that is absolutely continuous with respect to Lebesgue measure. -/
theorem main :
    ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] [Uncountable X]
      (μ : Measure X) [SigmaFinite μ] [NullSingletonClass μ],
      ∃ ν : Measure I, ν ≪ (volume : Measure ℝ).comap Subtype.val ∧ ModZeroIso μ ν := by
  sorry

end OMA.S_mo_69590
