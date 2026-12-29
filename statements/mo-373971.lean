import Mathlib

/-!
# Uniform Frobenius bounds for the pseudoinverse

Source: https://mathoverflow.net/questions/373971
Credit: @marcusbuffett

The question asks for a bound on `‖A⁺ - B⁺‖_F` when `‖A - B‖_F ≤ δ`, with `A⁺ = Aᵀ (A Aᵀ)⁻¹`. Both Gram
matrices are required to be invertible, as needed for the displayed full-row-rank pseudoinverse formula.
`main` states three things. (1) No bound depending only on the dimensions and on δ exists (the earlier form
of this file claimed such a bound; it is false already for `1 × 2` matrices). (2) The bound
`‖A⁺ - B⁺‖_F ≤ ‖A⁺‖₂ ‖B⁺‖₂ ‖A - B‖_F`. (3) Wedin's form `‖A⁺ - B⁺‖_F ≤ √2 max(‖A⁺‖₂², ‖B⁺‖₂²) ‖A - B‖_F`.
Here `‖·‖₂` is the spectral norm (Mathlib's scoped `Matrix.Norms.L2Operator` norm) and `frob` the Frobenius norm.

Corrected statement, following issue 331540: the stated claim (a bound depending only on m, n, δ) is false;
`main` now states its negation and the two bounds named there (Wedin's estimate and its full-row-rank form).
-/

namespace OMA.S_mo_373971

noncomputable def frob {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (A i j)^2)

noncomputable def pinv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :=
  A.transpose * (A * A.transpose)⁻¹

open scoped Matrix.Norms.L2Operator in
theorem main :
  (¬ ∀ (m n : ℕ), m < n → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ,
      ∀ A B : Matrix (Fin m) (Fin n) ℝ,
        (A * A.transpose).det ≠ 0 → (B * B.transpose).det ≠ 0 →
        frob (A - B) ≤ δ → frob (pinv A - pinv B) ≤ C) ∧
  (∀ (m n : ℕ) (A B : Matrix (Fin m) (Fin n) ℝ),
      (A * A.transpose).det ≠ 0 → (B * B.transpose).det ≠ 0 →
      frob (pinv A - pinv B) ≤ ‖pinv A‖ * ‖pinv B‖ * frob (A - B)) ∧
  (∀ (m n : ℕ) (A B : Matrix (Fin m) (Fin n) ℝ),
      (A * A.transpose).det ≠ 0 → (B * B.transpose).det ≠ 0 →
      frob (pinv A - pinv B) ≤
        Real.sqrt 2 * max (‖pinv A‖ ^ 2) (‖pinv B‖ ^ 2) * frob (A - B)) := by sorry

end OMA.S_mo_373971
