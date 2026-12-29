import Mathlib

/-!
# Approximating an infinite family of holomorphic functions by polynomials in relative error

Source: https://mathoverflow.net/questions/425001
Credit: @marcusbuffett

The proposed generalization replaces the linear dependence on the parameter
by joint holomorphy. Even for one complex parameter and a uniform upper bound
on the degrees, the two-sided relative estimate on the compact set can fail.

Added (second part of `main`): the theorem of the source for linear families `f(z, p) = ∑ p k * v k z` with
`v k` analytic on `V`: there are a degree bound `m`, constants `0 < c₁ ≤ c₂` and polynomials `Q p` of degree at
most `m` with `c₁ ‖Q p z‖ ≤ ‖f(z, p)‖ ≤ c₂ ‖Q p z‖` on `U` for all `p`.

Supplemented statement, following issue 399762: the theorem for linear families stated in the source was left out.
`main` keeps the negation for jointly analytic families and adds that theorem.
-/

namespace OMA.S_mo_425001

theorem main :
    (¬ ∀ (V U : Set ℂ) (e : ℕ), IsOpen V → Bornology.IsBounded V → IsConnected V →
      IsCompact U → U ⊆ V → 0 < e →
      ∀ f : ℂ × (Fin e → ℂ) → ℂ, AnalyticOnNhd ℂ f (V ×ˢ Set.univ) →
        ∃ (m : ℕ) (c₁ c₂ : ℝ) (Q : (Fin e → ℂ) → Polynomial ℂ),
          0 < c₁ ∧ c₁ ≤ c₂ ∧ (∀ p, (Q p).natDegree ≤ m) ∧
            ∀ z ∈ U, ∀ p,
              c₁ * ‖(Q p).eval z‖ ≤ ‖f (z, p)‖ ∧ ‖f (z, p)‖ ≤ c₂ * ‖(Q p).eval z‖) ∧
    (∀ (V U : Set ℂ) (e : ℕ), IsOpen V → Bornology.IsBounded V → IsConnected V →
      IsCompact U → U ⊆ V → 0 < e →
      ∀ v : Fin e → ℂ → ℂ, (∀ k, AnalyticOnNhd ℂ (v k) V) →
        ∃ (m : ℕ) (c₁ c₂ : ℝ) (Q : (Fin e → ℂ) → Polynomial ℂ),
          0 < c₁ ∧ c₁ ≤ c₂ ∧ (∀ p, (Q p).natDegree ≤ m) ∧
            ∀ z ∈ U, ∀ p,
              c₁ * ‖(Q p).eval z‖ ≤ ‖∑ k, p k * v k z‖ ∧ ‖∑ k, p k * v k z‖ ≤ c₂ * ‖(Q p).eval z‖) := by
  sorry

end OMA.S_mo_425001
