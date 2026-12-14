import Mathlib

/-!
# The global threshold with unnormalized section divisors

Source: https://mathoverflow.net/questions/416702

The displayed formula takes the infimum of the log canonical thresholds of
the sums of the section divisor and cD, without dividing the section divisor
by its degree m. This statement tests positivity as written on the polarized
smooth projective line with L = O(1) and D the point zero.

A section of O(m) is represented on the affine chart by a polynomial of
degree at most m. Its zero divisor has the root multiplicities on the chart
and multiplicity m minus the degree at infinity. On a smooth curve a scaled
effective divisor is log canonical precisely when each coefficient is at
most one.

Corrected statement: in `boundary` the section divisor is divided by its degree `m` (the usual normalisation of
the global log canonical threshold). With this normalisation the infimum is at least 1/(1+c).
-/

namespace OMA.S_mo_416702

abbrev ProjectiveLine := Option ℂ

noncomputable def sectionDivisor (m : ℕ) (s : Polynomial ℂ) : ProjectiveLine → ℕ
  | some z => s.rootMultiplicity z
  | none => m - s.natDegree

noncomputable def boundary (c : ℝ) (m : ℕ) (s : Polynomial ℂ)
    (z : ProjectiveLine) : ℝ :=
  (sectionDivisor m s z : ℝ) / (m : ℝ) + if z = some 0 then c else 0

noncomputable def threshold (b : ProjectiveLine → ℝ) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ ∀ z, t * b z ≤ 1}

def thresholds (c : ℝ) : Set ℝ :=
  {t | ∃ (m : ℕ) (s : Polynomial ℂ), 0 < m ∧ s ≠ 0 ∧
    s.natDegree ≤ m ∧ t = threshold (boundary c m s)}

theorem main : ∀ c : ℝ, 0 < c → c < 1 → 0 < sInf (thresholds c) := by
  sorry

end OMA.S_mo_416702
