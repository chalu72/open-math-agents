import Mathlib

/-! Source: https://mathoverflow.net/questions/296557/lower-l1-norm-estimates-of-null-average-trigonometric-polynomials-depending-o
The question asks for a method to approximate the optimal half-L¹ score.
Every normalized polynomial with a fixed number of frequencies has an arbitrarily
close representative with bounded frequencies, preserving its coefficients and
L² normalization. A second conclusion checks the two-frequency example against
the value proposed in the source. Lebesgue measure on one period is unnormalized.

Corrected statement, following issue 237569: two conjuncts are added to `main`. The third says that every
normalized polynomial with N frequencies has score at least sqrt(pi) / (2 sqrt(N)), so the optimal constant
C(N) is positive; the fourth gives, for every N > 0, a polynomial with exactly N frequencies and score at most
sqrt(6 pi N / (8 N^2 - 2)). Together they give the order N^(-1/2) of C(N). Both bounds are from a comment by
ckpxgfnksd-max in that issue. The exact value of C(N) is still not stated.
-/

open Finset MeasureTheory
open scoped Interval

namespace OMA.S_mo_296557

noncomputable def wave {N : ℕ} (n : Fin N → ℕ) (a b : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ i, (a i * Real.cos (n i*x) + b i * Real.sin (n i*x))

def valid {N : ℕ} (n : Fin N → ℕ) : Prop := Function.Injective n ∧ ∀ i, 0 < n i

noncomputable def score {N : ℕ} (n : Fin N → ℕ) (a b : Fin N → ℝ) : ℝ :=
  (∫ x in (0:ℝ)..2*Real.pi, |wave n a b x|)/2

theorem main :
    (∀ (N : ℕ) (ε : ℝ), 0 < ε → ∃ B : ℕ,
      ∀ (n : Fin N → ℕ) (a b : Fin N → ℝ), valid n →
        (∫ x in (0:ℝ)..2*Real.pi, (wave n a b x)^2)=1 →
        ∃ m : Fin N → ℕ, valid m ∧ (∀ i, m i ≤ B) ∧
          (∫ x in (0:ℝ)..2*Real.pi, (wave m a b x)^2)=1 ∧ |score n a b-score m a b| < ε) ∧
    (∃ (n : Fin 2 → ℕ) (a b : Fin 2 → ℝ), valid n ∧ (∀ i, a i ≠ 0 ∨ b i ≠ 0) ∧
      (∫ x in (0:ℝ)..2*Real.pi, (wave n a b x)^2)=1 ∧ score n a b < 2/Real.sqrt Real.pi) ∧
    (∀ (N : ℕ) (n : Fin N → ℕ) (a b : Fin N → ℝ), valid n →
      (∫ x in (0:ℝ)..2*Real.pi, (wave n a b x)^2) = 1 →
      Real.sqrt Real.pi / (2 * Real.sqrt N) ≤ score n a b) ∧
    (∀ N : ℕ, 0 < N → ∃ (n : Fin N → ℕ) (a b : Fin N → ℝ), valid n ∧ (∀ i, a i ≠ 0 ∨ b i ≠ 0) ∧
      (∫ x in (0:ℝ)..2*Real.pi, (wave n a b x)^2) = 1 ∧
      score n a b ≤ Real.sqrt (6 * Real.pi * N / (8 * (N:ℝ)^2 - 2))) := by sorry

end OMA.S_mo_296557
