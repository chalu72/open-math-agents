import Mathlib

open scoped ENNReal Topology
open MeasureTheory

namespace OMA.S_mo_103733

/-- A compact subgroup admits arbitrarily small simultaneously invariant open
neighborhoods. A conjugation that decreases Haar measure by a factor (d) below
one obstructs relative overlap above (1-arepsilon) when (d<1-arepsilon).

Corrected statement, following issue 233157: the question asks which conditions guarantee, and which
obstruct, identity neighbourhoods V inside a given U with m(V ∩ gVg⁻¹) > (1 - ε) m(V). Added to `main`: this
holds for every ε > 0 and every U if and only if the modular factor of the conjugation by g is at least 1.
The criterion and the construction are from a comment by ckpxgfnksd-max in that issue.
-/
theorem main :
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (K : Subgroup G), IsCompact (K : Set G) →
      ∀ U : Set G, U ∈ 𝓝 (1 : G) →
        ∃ V : Set G, IsOpen V ∧ 1 ∈ V ∧ V ⊆ U ∧
          ∀ g ∈ K, (fun x => g * x * g⁻¹) '' V = V) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [Measure.IsHaarMeasure μ] [Measure.InnerRegular μ]
      (g : G) (ε : ℝ≥0∞) (V : Set G),
      MeasurableSet V → μ V ≠ 0 → μ V ≠ ∞ →
      (Measure.modularCharacterFun g : ℝ≥0∞) < 1 - ε →
      ¬ (1 - ε) * μ V < μ (V ∩ ((fun x => g * x * g⁻¹) '' V))) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [Measure.IsHaarMeasure μ] [Measure.InnerRegular μ] (g : G),
      (1 ≤ Measure.modularCharacterFun g ↔
        ∀ ε : ℝ≥0∞, 0 < ε → ∀ U : Set G, U ∈ 𝓝 (1 : G) →
          ∃ V : Set G, IsOpen V ∧ 1 ∈ V ∧ V ⊆ U ∧ μ V ≠ ∞ ∧
            (1 - ε) * μ V < μ (V ∩ ((fun x => g * x * g⁻¹) '' V)))) := by
  sorry

end OMA.S_mo_103733
