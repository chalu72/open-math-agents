import OMAStatements.S_mo_438689

import Mathlib

/-!
# MathOverflow 438689: α ∫₀^∞ I + ψ ∫₀^∞ S = 1 for an admissible solution with R(0) = 0

Integrate R′ = αI + ψS over (0, ∞); R tends to 1.
-/

namespace MO438689Corrected
open OMA.S_mo_438689



end MO438689Corrected

open OMA.S_mo_438689 MO438689Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_438689.main := by
  intro α β ψ _ _ _ S I R hsol hR0
  obtain ⟨hder, _, _, hlim, hS, hI⟩ := hsol
  have hcont : ContinuousWithinAt R (Set.Ici 0) 0 :=
    (hder 0 le_rfl).2.2.continuousAt.continuousWithinAt
  have hderR : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt R (α * I t + ψ * S t) t :=
    fun t ht => (hder t (le_of_lt ht)).2.2
  have hIa : MeasureTheory.IntegrableOn (fun t => α * I t) (Set.Ioi 0) := hI.const_mul α
  have hSa : MeasureTheory.IntegrableOn (fun t => ψ * S t) (Set.Ioi 0) := hS.const_mul ψ
  have hint : MeasureTheory.IntegrableOn (fun t => α * I t + ψ * S t) (Set.Ioi 0) :=
    hIa.add hSa
  have hRlim : Filter.Tendsto R Filter.atTop (nhds 1) :=
    ((continuous_snd.comp continuous_snd).tendsto (((0 : ℝ), (0 : ℝ), (1 : ℝ)))).comp hlim
  have key := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderR hint hRlim
  rw [MeasureTheory.integral_add hIa hSa, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, hR0, sub_zero] at key
  exact key
