import Mathlib

/-!
# Termwise formulas for the two hypergeometric series at k = 3

Source: https://math.stackexchange.com/questions/2084716
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify how the coefficients of A₃ and B₃ in the question give the two
displayed series. The recurrences are their successive term ratios at 4/27,
using the parameters shown in the question. The theorem concerns individual
terms starting at index zero.

Corrected statement, following issue 181951: only the individual terms of the k = 3 series were formalized,
not the identities of the question. Added: the polynomial `P k` = X^k − X + 1, the terms `aTermK k`, `bTermK k`
of the series A_k, B_k for general k (by their term ratios), and a second part of `main`: for every k ≥ 3
both series converge, both integrands are integrable on (1, ∞), and identities (1) and (2) of the question
hold: series = integral = sum over the roots of P k (with multiplicity; principal branch of the logarithm).
-/

namespace OMA.S_mse_2084716

def aTerm : ℕ → ℚ
  | 0 => 1
  | n+1 => aTerm n * (((n : ℚ)+1) * (n+1/2) / ((n+4/3)*(n+5/3))) * (4/27)

def bTerm : ℕ → ℚ
  | 0 => 1
  | n+1 => bTerm n * (((n : ℚ)+1) * (n+3/2) / ((n+4/3)*(n+5/3))) * (4/27)

open Polynomial in
noncomputable def P (k : ℕ) : ℂ[X] := X ^ k - X + 1

noncomputable def aTermK (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => aTermK k n *
      ((∏ j ∈ Finset.range (k - 1), ((n : ℝ) + ((k : ℝ) - 2 + j) / ((k : ℝ) - 1))) /
       (∏ j ∈ Finset.Icc 1 (k - 1), ((n : ℝ) + ((k : ℝ) + j) / (k : ℝ)))) *
      (((k : ℝ) - 1) ^ (k - 1) / (k : ℝ) ^ k)

noncomputable def bTermK (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => bTermK k n *
      ((∏ j ∈ Finset.range (k - 1), ((n : ℝ) + ((k : ℝ) - 1 + j) / ((k : ℝ) - 1))) /
       (∏ j ∈ Finset.Icc 1 (k - 1), ((n : ℝ) + ((k : ℝ) + j) / (k : ℝ)))) *
      (((k : ℝ) - 1) ^ (k - 1) / (k : ℝ) ^ k)

theorem main : (∀ n : ℕ,
    aTerm n = 2 * (n.factorial : ℚ) * ((2*n).factorial : ℚ) /
      ((3*n+2).factorial : ℚ) ∧
    bTerm n = 3 / (((n+1 : ℕ) : ℚ) * (Nat.choose (3*(n+1)) (n+1) : ℚ))) ∧
    (∀ k : ℕ, 3 ≤ k →
    Summable (aTermK k) ∧ Summable (bTermK k) ∧
    MeasureTheory.IntegrableOn (fun x : ℝ => (((k : ℝ) - 1) * x - k) / (x ^ k - x + 1)) (Set.Ioi 1) ∧
    MeasureTheory.IntegrableOn (fun x : ℝ => 1 / (x * (x ^ k - x + 1))) (Set.Ioi 1) ∧
    (∑' n, aTermK k n) / (((k : ℝ) - 1) * ((k : ℝ) - 2)) =
      ∫ x in Set.Ioi (1 : ℝ), (((k : ℝ) - 1) * x - k) / (x ^ k - x + 1) ∧
    ((∫ x in Set.Ioi (1 : ℝ), (((k : ℝ) - 1) * x - k) / (x ^ k - x + 1) : ℝ) : ℂ) =
      -((P k).roots.map (fun r => r * Complex.log (1 - r))).sum ∧
    (∑' n, bTermK k n) / (k : ℝ) = ∫ x in Set.Ioi (1 : ℝ), 1 / (x * (x ^ k - x + 1)) ∧
    ((∫ x in Set.Ioi (1 : ℝ), 1 / (x * (x ^ k - x + 1)) : ℝ) : ℂ) =
      -((P k).roots.map (fun r => Complex.log (1 - r) / (((k : ℂ) - 1) * r - k))).sum) := by
  sorry

end OMA.S_mse_2084716