import Mathlib

/-!
# A 3 by 3 generalized Vandermonde matrix at distinct positive reals is invertible

Source: https://mathoverflow.net/questions/73260
Credit: @t1c1

The question asks when the generalized Vandermonde matrix with rows 1, x^(m_1), ..., x^(m_n)
is invertible, and states that over the reals it is invertible when the x_i are distinct and
positive (the Schur function is then positive, hence nonzero). `main` states this claim in the
3 by 3 case V_3 used in the question's examples: rows 1, x^(m_1), x^(m_2) with natural exponents
0 < m_1 < m_2. Convention: entry (i, j) is x_j raised to the exponent of row i.

Added (second and third part of `main`): the same determinant `D` at pairwise distinct real nodes of
arbitrary sign. If `m_2` is even: `D = 0` exactly when `m_1` is even and two nodes are opposite. If `m_2` is
odd: `D ≠ 0` when all nodes are negative; when one node is `0`, `D = 0` exactly when `m_1` is odd and the other
two nodes are opposite; and for two positive nodes `a < b` there is exactly one negative third node `t` with
`D = 0`, and it lies in `(-a, 0)` when `m_1` is even and below `-b` when `m_1` is odd.

Supplemented statement, following issue 238828: only the case of positive nodes was stated. `main` keeps it and adds
the real three-node test for nodes of arbitrary sign given in a comment there.
-/

namespace OMA.S_mo_73260

theorem main :
    (∀ (m₁ m₂ : ℕ), 0 < m₁ → m₁ < m₂ → ∀ x : Fin 3 → ℝ, (∀ i, 0 < x i) →
      Function.Injective x →
        (Matrix.of fun i j : Fin 3 => x j ^ (![0, m₁, m₂] i)).det ≠ 0) ∧
    (∀ (m₁ m₂ : ℕ), 0 < m₁ → m₁ < m₂ → ∀ x : Fin 3 → ℝ, Function.Injective x →
      (Even m₂ → ((Matrix.of fun i j : Fin 3 => x j ^ (![0, m₁, m₂] i)).det = 0 ↔
        Even m₁ ∧ ∃ i j, i ≠ j ∧ x i = - x j)) ∧
      (Odd m₂ → (∀ i, x i < 0) → (Matrix.of fun i j : Fin 3 => x j ^ (![0, m₁, m₂] i)).det ≠ 0) ∧
      (Odd m₂ → ∀ k, x k = 0 →
        ((Matrix.of fun i j : Fin 3 => x j ^ (![0, m₁, m₂] i)).det = 0 ↔
          Odd m₁ ∧ ∃ i j, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x i = - x j))) ∧
    (∀ (m₁ m₂ : ℕ), 0 < m₁ → m₁ < m₂ → Odd m₂ → ∀ a b : ℝ, 0 < a → a < b →
      (∃! t : ℝ, t < 0 ∧ (Matrix.of fun i j : Fin 3 => ![a, b, t] j ^ (![0, m₁, m₂] i)).det = 0) ∧
      ∀ t : ℝ, t < 0 → (Matrix.of fun i j : Fin 3 => ![a, b, t] j ^ (![0, m₁, m₂] i)).det = 0 →
        (Even m₁ → -a < t) ∧ (Odd m₁ → t < -b)) := by
  sorry

end OMA.S_mo_73260
