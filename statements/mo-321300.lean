import Mathlib

/-!
# Correction terms in the asymptotic expansion of hypergeometric function

Source: https://mathoverflow.net/questions/321300
Asker: user583893
Credit: @evnsnclr

For each positive real b and each real q < 1, give the first two correction
terms of the displayed forward function rho as r tends to positive infinity.

The question asks to expand rho for large r, then invert the series.
We use the real branch, since eventually r > b and the argument of the
displayed Gauss hypergeometric function lies in (0, 1). The given leading
equivalent r * sqrt(1 - (b/r)^(1-q)) is asymptotic to r. We order the
corrections after r as in the series in Zhou's answer.
https://mathoverflow.net/a/321750

The constant comes from the nonresonant summands in that answer. Lean's
division by zero gives the omitted summand value zero when
(1-q)*k = 1. Its logarithmic contribution is written using log(r/b),
as obtained by substituting z = (b/r)^(1-q) in the answer.
For q < 0 with q ≠ -1 the statement keeps the answer's displayed
truncation and its big-O remainder. At q = -1 and q = 1/3 the constant
vanishes, so the k = 2 power supplies the second nonzero correction.
This follows the request for the next two correction terms and the
asker's comment asking for the first three terms when q < 0.
The other cases use a little-o remainder at the scale of the second correction.

Added (second part of `main`): the inversion. For every function `R` tending to infinity with
`rho b q (R y) = y` for all large `y`, the expansion of `R y` in the same seven cases, to the same
number of correction terms.

Numerical controls used 80-digit evaluation of the original 2F1 formula
at b = 2 and r = 100, 10000, and 1000000, with the constant computed by
integrating the binomial series remainder after subtracting its first two
monomials. For q = -2 the normalized errors stayed bounded near -4.8.
For q = 0, 1/4, 3/5, 2/3, and 3/4 the
errors divided by the stated little-o scales decreased in magnitude.
At q = 1/2 the same ratio decreased from 0.0250 to 0.0122 to 0.00604
at r = 10^6, 10^12, and 10^24.
At q = -1 and q = 1/3, the same b and r values were checked at 80-digit
precision against the respective Euler integral evaluations
r * sqrt(1 - z) and r * (1 + 2*z) * sqrt(1 - z), with z = (b/r)^(1-q).
The normalized errors decreased in magnitude from 4.00e-4 to 4.00e-12
and from 6.04e-2 to 1.25e-4, respectively.

Supplemented statement, following issue 266157: the inversion r(rho) was omitted. `main` keeps the forward expansion
and adds the expansion of the inverse in the same seven cases, the formulas given in a comment there.
-/

namespace OMA.S_mo_321300

open Filter Asymptotics

noncomputable def rho (b q r : ℝ) : ℝ :=
  let z := (b / r) ^ (1 - q)
  (2 * b / (1 - q)) * Real.sqrt (1 - z) *
    ordinaryHypergeometric (1 / 2 : ℝ) (1 - 1 / (q - 1)) (3 / 2) (1 - z)

noncomputable def constantTerm (b q : ℝ) : ℝ :=
  b * ∑' k : ℕ,
    (ascPochhammer ℝ k).eval (1 / 2) /
      ((Nat.factorial k : ℝ) * ((1 - q) * (k : ℝ) - 1))

noncomputable def firstPowerTerm (b q r : ℝ) : ℝ :=
  b ^ (1 - q) / (2 * q) * r ^ q

theorem main : (∀ b q : ℝ, 0 < b → q < 1 →
    (q < 0 → q ≠ -1 →
      (fun r : ℝ => rho b q r - (r + constantTerm b q + firstPowerTerm b q r))
        =O[atTop] (fun r : ℝ => r ^ (2 * q - 1))) ∧
    (q = -1 →
      (fun r : ℝ => rho b q r - (r + firstPowerTerm b q r - (b ^ 4 / 8) * r ^ (-3 : ℝ)))
        =o[atTop] (fun r : ℝ => r ^ (-3 : ℝ))) ∧
    (q = 0 →
      (fun r : ℝ => rho b q r - (r + b / 2 * Real.log (r / b) + constantTerm b q))
        =o[atTop] (fun _ : ℝ => (1 : ℝ))) ∧
    (0 < q → q < 1 / 2 → q ≠ 1 / 3 →
      (fun r : ℝ => rho b q r - (r + firstPowerTerm b q r + constantTerm b q))
        =o[atTop] (fun _ : ℝ => (1 : ℝ))) ∧
    (q = 1 / 3 →
      (fun r : ℝ => rho b q r -
        (r + firstPowerTerm b q r - (9 * b ^ (4 / 3 : ℝ) / 8) * r ^ (-1 / 3 : ℝ)))
        =o[atTop] (fun r : ℝ => r ^ (-1 / 3 : ℝ))) ∧
    (q = 1 / 2 →
      (fun r : ℝ => rho b q r - (r + firstPowerTerm b q r + (3 * b / 8) * Real.log (r / b)))
        =o[atTop] (fun r : ℝ => Real.log (r / b))) ∧
    (1 / 2 < q →
      (fun r : ℝ => rho b q r -
        (r + firstPowerTerm b q r + (3 * b ^ (2 * (1 - q)) / (8 * (2 * q - 1))) *
          r ^ (2 * q - 1)))
        =o[atTop] (fun r : ℝ => r ^ (2 * q - 1)))) ∧
    (∀ b q : ℝ, 0 < b → q < 1 → ∀ R : ℝ → ℝ, Tendsto R atTop atTop →
      (∀ᶠ y in atTop, rho b q (R y) = y) →
      (q < 0 → q ≠ -1 →
        (fun y : ℝ => R y - (y - constantTerm b q - firstPowerTerm b q y))
          =o[atTop] (fun y : ℝ => y ^ q)) ∧
      (q = -1 →
        (fun y : ℝ => R y - (y - firstPowerTerm b q y - (b ^ 4 / 8) * y ^ (-3 : ℝ)))
          =o[atTop] (fun y : ℝ => y ^ (-3 : ℝ))) ∧
      (q = 0 →
        (fun y : ℝ => R y - (y - b / 2 * Real.log (y / b) - constantTerm b q))
          =o[atTop] (fun _ : ℝ => (1 : ℝ))) ∧
      (0 < q → q < 1 / 2 → q ≠ 1 / 3 →
        (fun y : ℝ => R y - (y - firstPowerTerm b q y - constantTerm b q))
          =o[atTop] (fun _ : ℝ => (1 : ℝ))) ∧
      (q = 1 / 3 →
        (fun y : ℝ => R y -
          (y - firstPowerTerm b q y + (15 * b ^ (4 / 3 : ℝ) / 8) * y ^ (-1 / 3 : ℝ)))
          =o[atTop] (fun y : ℝ => y ^ (-1 / 3 : ℝ))) ∧
      (q = 1 / 2 →
        (fun y : ℝ => R y - (y - firstPowerTerm b q y - (3 * b / 8) * Real.log (y / b)))
          =o[atTop] (fun y : ℝ => Real.log (y / b))) ∧
      (1 / 2 < q →
        (fun y : ℝ => R y -
          (y - firstPowerTerm b q y +
            ((q - 2) * b ^ (2 * (1 - q)) / (8 * q * (2 * q - 1))) * y ^ (2 * q - 1)))
          =o[atTop] (fun y : ℝ => y ^ (2 * q - 1)))) := by
  sorry

end OMA.S_mo_321300
