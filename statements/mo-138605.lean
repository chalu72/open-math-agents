import Mathlib

/-! Source: https://mathoverflow.net/questions/138605

Corrected statement, following issue 200907: A is measurable with respect to the σ-algebra of the stopping time S
(the asker's "A ∈ F_S"; for this the hypothesis on S becomes a named binder `hS`), and S and T are bounded by a
common N (bounded stopping times, as said in a comment on that issue; without it the claim is false even for
A = Ω). Nothing else is changed. The corrected statement is true; see the proof file.
-/

open MeasureTheory
open scoped MeasureTheory ProbabilityTheory Topology

namespace OMA.S_mo_138605

/-- Does the conditional optional-sampling inequality hold on an event
on which the two stopping times are ordered? -/
theorem main : ∀ {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m)
    (Y : ℕ → Ω → ℝ), Supermartingale Y F μ →
    ∀ (t : ℕ) (S T : Ω → WithTop ℕ) (A : Set Ω),
    0 < t → ∀ hS : IsStoppingTime F S, IsStoppingTime F T →
    (∀ ω, (t : WithTop ℕ) < S ω ∧ (t : WithTop ℕ) < T ω) →
    (∀ ω, S ω < ⊤ ∧ T ω < ⊤) →
    (∃ N : ℕ, ∀ ω, S ω ≤ (N : WithTop ℕ) ∧ T ω ≤ (N : WithTop ℕ)) →
    MeasurableSet[hS.measurableSpace] A → (∀ ω ∈ A, S ω < T ω) →
    Integrable (stoppedValue Y S) μ → Integrable (stoppedValue Y T) μ →
    μ[A.indicator (stoppedValue Y T) | F t] ≤ᵐ[μ]
      μ[A.indicator (stoppedValue Y S) | F t] := by sorry

end OMA.S_mo_138605
