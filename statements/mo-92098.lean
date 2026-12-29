import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Monge-Ampère operator on radial functions

Source: https://mathoverflow.net/questions/92098, comment on the question by Macbeth: "by my
calculation the radial part of `det(∂_ij)` (aka the Monge-Ampère operator) is given by: the
operator sends `f(|·|²)` to `[2f'(|·|²)]^(n-1) [4f''(|·|²)|·|² + 2f'(|·|²)]`", with the proof that
the Hessian is `4f''(|·|²)|·|² Proj + 2f'(|·|²) I`. In a later comment Macbeth says this reads
the operator as the Monge-Ampère operator `det(∂²/∂x_i∂x_j)` on functions on `ℝⁿ`, while the
asker meant `det(∂/∂x_ij)` on symmetric matrices.

Conventions: points of `ℝⁿ` are `Fin n → ℝ`, `|x|² = ∑ i, x i ^ 2`; the Hessian matrix of `u`
at `x` has entries `∂_i ∂_j u (x)`, written with Fréchet derivatives along the coordinate
vectors `Pi.single i 1`; `f'` and `f''` are `deriv f` and `deriv (deriv f)`; `f` is assumed
differentiable with differentiable derivative (the comment assumes no regularity).

Stated here: for every `n ≥ 1`, every such `f` and every `x`, the determinant of the Hessian of
`u(y) = f(|y|²)` at `x` equals `(2 f'(r))^(n-1) (4 f''(r) r + 2 f'(r))` with `r = |x|²`.

Credit: @yhay81

Also stated (second part of `main`): the asker's operator `det(∂/∂x_ij)` on symmetric matrices in size two.
A symmetric `2 × 2` matrix is written `!![a, z; z, b]`; with the trace-form convention (`∂/∂a`, `∂/∂b`
on the diagonal and `(1/2) ∂/∂z` off the diagonal) the operator is `∂_a ∂_b - (1/4) ∂_z²`. For `F`
invariant under `M ↦ g M gᵀ` (`g` orthogonal) and twice differentiable in `(a, b, z)`, at a diagonal
matrix `diag(x₁, x₂)` with `x₁ ≠ x₂` its value is `f₁₂ - (f₁ - f₂) / (2 (x₁ - x₂))`, where
`f(y₁, y₂) = F(diag(y₁, y₂))`.

Not stated here: the asker's operator in size `n > 2`, and the general question on radial parts of
`O(n)`-invariant differential operators.

Supplemented statement, following issue 238713: the question's operator det(∂/∂x_ij) on symmetric matrices was
not stated. `main` keeps the earlier claim and adds the size-two radial part given in a comment there.
-/

namespace OMA.S_mo_92098

/-- The Hessian matrix `(∂_i ∂_j u (x))_{i j}` of `u : ℝⁿ → ℝ` at `x`. -/
noncomputable def hessian {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => fderiv ℝ (fun y => fderiv ℝ u y (Pi.single j 1)) x (Pi.single i 1)

theorem main :
    (∀ (n : ℕ), 1 ≤ n → ∀ f : ℝ → ℝ, Differentiable ℝ f →
    Differentiable ℝ (deriv f) → ∀ x : Fin n → ℝ,
      (hessian (fun y => f (∑ i, y i ^ 2)) x).det =
        (2 * deriv f (∑ i, x i ^ 2)) ^ (n - 1) *
          (4 * deriv (deriv f) (∑ i, x i ^ 2) * (∑ i, x i ^ 2) + 2 * deriv f (∑ i, x i ^ 2))) ∧
    (∀ F : Matrix (Fin 2) (Fin 2) ℝ → ℝ,
      (∀ g M : Matrix (Fin 2) (Fin 2) ℝ, g * g.transpose = 1 → M.transpose = M →
        F (g * M * g.transpose) = F M) →
      Differentiable ℝ (fun p : ℝ × ℝ × ℝ => F !![p.1, p.2.2; p.2.2, p.2.1]) →
      Differentiable ℝ (fderiv ℝ (fun p : ℝ × ℝ × ℝ => F !![p.1, p.2.2; p.2.2, p.2.1])) →
      ∀ x₁ x₂ : ℝ, x₁ ≠ x₂ →
        let f : ℝ → ℝ → ℝ := fun y₁ y₂ => F !![y₁, 0; 0, y₂]
        deriv (fun a => deriv (fun b => F !![a, 0; 0, b]) x₂) x₁
            - (1 / 4) * deriv (deriv (fun z => F !![x₁, z; z, x₂])) 0 =
          deriv (fun y₁ => deriv (fun y₂ => f y₁ y₂) x₂) x₁
            - (deriv (fun y₁ => f y₁ x₂) x₁ - deriv (fun y₂ => f x₁ y₂) x₂) / (2 * (x₁ - x₂))) := by
  sorry

end OMA.S_mo_92098
