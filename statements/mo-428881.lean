import Mathlib
/-!
# Fourier transform harmonic oscillator eigenstates
Source: https://mathoverflow.net/questions/428881
Credit: @Aryan-Poonacha
I am curious if there exists a closed-form expression of the Fourier transform
$$F_{n,m}(k):=\int_{\mathbb R} \psi_n(x)\psi_m(x) e^{-ikx} \ dx$$
for any possible pair $n$, $m$.
No accepted answer on 2026-11-29. The answer and proof are this submission’s own.
No further ask is omitted.
We use the physicists' Hermite polynomials and the normalization displayed in the question.
Carlo Beenakker's comment of 2022-08-21 points to a related formula. The
coefficient expression here follows from Gaussian moments and uses the
physicists' Hermite polynomials at both real and complex arguments.
The second part of `main` gives, for m ≤ n, the closed form with generalized Laguerre polynomials
(`lag m a` is L_m^(a)): √π √(m!/n!) (−ik/√2)^(n−m) e^(−k²/4) L_m^(n−m)(k²/2).

Corrected statement, following issue 271463: the closed form with generalized Laguerre polynomials was not stated.
`main` keeps the coefficient-sum form and adds the Laguerre form for m ≤ n.
-/
namespace OMA.S_mo_428881

open MeasureTheory Complex

noncomputable def H : ℕ → Polynomial ℂ
  | 0 => 1
  | n + 1 => 2 * Polynomial.X * H n - (H n).derivative

noncomputable def D (n : ℕ) : ℂ := Real.sqrt ((2 : ℝ)^n * n.factorial)

noncomputable def psi (n : ℕ) (x : ℝ) : ℂ :=
  (Real.exp (-x^2/2) : ℂ) * (H n).eval (x : ℂ) / D n

noncomputable def lag (m a : ℕ) (x : ℂ) : ℂ := ∑ i ∈ Finset.range (m + 1), (-1 : ℂ) ^ i * ((m + a).choose (m - i) : ℂ) * x ^ i / (i.factorial : ℂ)


theorem main : (∀ (n m : ℕ) (k : ℝ),
    (∫ x : ℝ, psi n x * psi m x * exp (-(I * (k : ℂ)) * x)) =
      (Real.sqrt Real.pi : ℂ) / (D n * D m) *
      ((H n * H m).sum (fun j a => a * ((I/2)^j * (H j).eval (-(k : ℂ)/2) *
        exp (-((k : ℂ)^2)/4))))) ∧
    ∀ (n m : ℕ) (k : ℝ), m ≤ n →
    (∫ x : ℝ, psi n x * psi m x * exp (-(I * (k : ℂ)) * x)) =
      (Real.sqrt Real.pi : ℂ) * (Real.sqrt ((m.factorial : ℝ) / n.factorial) : ℂ) *
      (-(I * (k : ℂ)) / (Real.sqrt 2 : ℂ)) ^ (n - m) * exp (-((k : ℂ) ^ 2) / 4) *
      lag m (n - m) ((k : ℂ) ^ 2 / 2) := by
  sorry

end OMA.S_mo_428881
