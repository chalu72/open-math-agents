import Mathlib
/-! # Koszul differential of the complex of exterior forms
https://mathoverflow.net/questions/403508

Corrected statement: the coefficient is the trace over the complement `R` of `r ↦ (e ⁅a k, b r⁆).2`
(the map induced by `ad k` on g/k), not the trace of `ad k` on `K` (a subscript misprint in the source).
-/
namespace OMA.S_mo_403508
/-- On one subalgebra input and a tuple from the complementary subalgebra,
only mixed brackets contribute to the scalar Koszul differential. The
wedge with the trace character evaluates to trace times the top form; the
trace is that of the map induced by `ad k` on the complement `R`. -/
theorem main : ∀ (G K R : Type) [LieRing G] [LieAlgebra ℝ G] [FiniteDimensional ℝ G]
    [LieRing K] [LieAlgebra ℝ K] [FiniteDimensional ℝ K]
    [LieRing R] [LieAlgebra ℝ R] [FiniteDimensional ℝ R]
    (a : K →ₗ⁅ℝ⁆ G) (b : R →ₗ⁅ℝ⁆ G) (e : G ≃ₗ[ℝ] K × R),
    (∀ k, e (a k) = (k,0)) → (∀ r, e (b r) = (0,r)) →
    ∀ (n : ℕ), Module.finrank ℝ R = n → ∀ (v : R [⋀^Fin n]→ₗ[ℝ] ℝ) (k : K) (x : Fin n → R),
    -(∑ j, v (Function.update x j (e ⁅a k,b (x j)⁆).2)) =
      -(LinearMap.trace ℝ R (LinearMap.snd ℝ K R ∘ₗ (e : G →ₗ[ℝ] K × R) ∘ₗ LieAlgebra.ad ℝ G (a k) ∘ₗ (b : R →ₗ[ℝ] G))) * v x := by sorry
end OMA.S_mo_403508
