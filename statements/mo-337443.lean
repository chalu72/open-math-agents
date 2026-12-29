import Mathlib

/-!
# Surjective maps between power series rings

Source: https://mathoverflow.net/questions/337443
Credit: @marcusbuffett

For a complete Noetherian local ring `A` and a surjective homomorphism of `A`-algebras
`f : A[[x_1..x_n]] → A[[t_1..t_m]]` there is an `A`-algebra automorphism `e` of `A[[x_1..x_n]]`
with `f (e x_i) = t_i` for `i < m` and `f (e x_i) = 0` otherwise. A comment under the question asks
"Homomorphism of what? of A-algebras?"; with `f` only a ring homomorphism the claim fails.

Corrected statement, following issue 264513: `f` is a homomorphism of A-algebras (`→ₐ[A]`), not a bare ring homomorphism.
-/

namespace OMA.S_mo_337443

open scoped BigOperators

/-- A new coordinate system is the image of the formal variables under an
automorphism over the coefficient ring. The given surjection is a homomorphism
of `A`-algebras (for a bare ring homomorphism the claim is false). -/
theorem main :
    ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
      [IsAdicComplete (IsLocalRing.maximalIdeal A) A] (n m : ℕ)
      (f : MvPowerSeries (Fin n) A →ₐ[A] MvPowerSeries (Fin m) A),
      Function.Surjective f →
      ∃ e : MvPowerSeries (Fin n) A ≃ₐ[A] MvPowerSeries (Fin n) A,
        ∀ i : Fin n, f (e (MvPowerSeries.X i)) =
          if h : i.val < m then MvPowerSeries.X ⟨i.val, h⟩ else 0 := by
  sorry

end OMA.S_mo_337443
