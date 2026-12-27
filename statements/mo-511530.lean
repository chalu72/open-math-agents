import Mathlib

/-!
# Equivalence of sets of invariant measures on homogenous spaces

Source: https://mathoverflow.net/questions/511530
Credit: @marcusbuffett

Corrected statement, following issue 233668: a Radon measure is now a `Measure.Regular` one (finite on compact
sets, outer regular, inner regular on open sets); the additional requirement `μ.InnerRegular` (inner regular
on all Borel sets) is removed. The statement remains false, by the affine group of the real line (comment by
ckpxgfnksd-max in that issue).
-/

namespace OMA.S_mo_511530

open scoped BigOperators

open MeasureTheory

def InvariantRadon (G : Type) [Group G] [TopologicalSpace G] (A B : Subgroup G) :=
  letI : MeasurableSpace (G ⧸ B) := borel (G ⧸ B)
  { μ : Measure (G ⧸ B) // μ.Regular ∧
    ∀ a ∈ A, ∀ s : Set (G ⧸ B), MeasurableSet s →
      μ ((fun x : G ⧸ B => a • x) ⁻¹' s) = μ s }

-- Inversion identifies the right action on A\G with the left action on G/A,
-- with each acting element replaced by its inverse.
theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] (A B : Subgroup G),
      IsClosed (A : Set G) → IsClosed (B : Set G) →
        Nonempty (InvariantRadon G A B ≃ InvariantRadon G B A) := by
  sorry

end OMA.S_mo_511530
