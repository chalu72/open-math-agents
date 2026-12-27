import Mathlib

/-!
# The two-point covariance-matrix calculation

In the two-point case of the question, write r for the off-diagonal kernel
value. For 0 ≤ r < 1, the displayed matrix is a right inverse and the sum of
its four entries is 2/(1+r), hence at most 2. A positive RBF kernel value for
two distinct points satisfies these inequalities. The higher-dimensional
optimization is not addressed.

Source: https://mathoverflow.net/questions/402575
Formalization: AI-generated with Codex, submitted by @Genbox.

Corrected statement, following issue 381556: the Gaussian kernel matrix `gaussK` of n points in dimension d and
the sum `invSum` of the entries of the inverse are defined, and `main` also says that for every n, every
dimension d ≥ 1 and every σ > 0 the least upper bound of that sum over configurations of distinct points with
invertible kernel matrix is n. The first conjunct is the previous `main`, unchanged.
-/

open Matrix
namespace OMA.S_mo_402575

noncomputable def gaussK {d n : ℕ} (σ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => Real.exp (-‖x i - x j‖ ^ 2 / (2 * σ ^ 2))

noncomputable def invSum {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, K⁻¹ i j

theorem main :
    (∀ r : ℝ, 0 ≤ r → r < 1 →
      let K : Matrix (Fin 2) (Fin 2) ℝ := !![1,r; r,1]
      let J : Matrix (Fin 2) (Fin 2) ℝ := !![1/(1-r^2),-r/(1-r^2); -r/(1-r^2),1/(1-r^2)]
      K*J = 1 ∧ (∑ i, ∑ j, J i j) = 2/(1+r) ∧ (∑ i, ∑ j, J i j) ≤ 2) ∧
    ∀ d n : ℕ, 1 ≤ d → ∀ σ : ℝ, 0 < σ →
      IsLUB {s : ℝ | ∃ x : Fin n → EuclideanSpace ℝ (Fin d), Function.Injective x ∧
        IsUnit (gaussK σ x).det ∧ s = invSum (gaussK σ x)} (n : ℝ) := by sorry

end OMA.S_mo_402575