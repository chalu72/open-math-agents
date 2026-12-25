import Mathlib

/-!
# Exponential families closed under affine transformations

Source: https://mathoverflow.net/questions/414620
Credit: @marcusbuffett

Corrected statement, following issue 367318: the affine maps x ↦ A x + b are taken with A a linear
equivalence (`≃ₗ[ℝ]`) instead of an arbitrary linear map, so that the singular maps (A = 0 gives Dirac masses)
no longer decide the statement. Everything else is unchanged. The corrected statement is false: the Gaussian
family is closed under invertible affine maps; see the proof file.
-/

namespace OMA.S_mo_414620

open scoped BigOperators

open MeasureTheory

noncomputable def exponentialTilt {k n : ℕ} (μ : Measure (Fin k → ℝ))
    (φ : Fin n → (Fin k → ℝ) → ℝ) (C : ℝ) (x : Fin n → ℝ) :
    Measure (Fin k → ℝ) :=
  μ.withDensity fun ω => ENNReal.ofReal (C * Real.exp (-∑ i, x i * φ i ω))

def InFamily {k n : ℕ} (μ : Measure (Fin k → ℝ))
    (φ : Fin n → (Fin k → ℝ) → ℝ) (U : Set (Fin n → ℝ))
    (ν : Measure (Fin k → ℝ)) : Prop :=
  IsProbabilityMeasure ν ∧ ∃ C > 0, ∃ x ∈ U, ν = exponentialTilt μ φ C x

/-- The claim of the original statement with invertible affine maps: closure would occur
exactly in dimension zero. With invertible maps this is false; see the proof file. -/
theorem main : ∀ (k n : ℕ) (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (φ : Fin n → (Fin k → ℝ) → ℝ) (hφ : ∀ i, Measurable (φ i))
    (U : Set (Fin n → ℝ)) (_hopen : IsOpen U) (_hconv : Convex ℝ U) (hU : 0 ∈ U),
    (∀ (ν : Measure (Fin k → ℝ)), InFamily μ φ U ν →
      ∀ (A : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ)) (b : Fin k → ℝ),
        InFamily μ φ U (ν.map (fun x => A x + b))) ↔ k = 0 := by
  sorry

end OMA.S_mo_414620
