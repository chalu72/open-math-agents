import Mathlib

/-!
# Decay of the exponential of a compact operator with negative spectral abscissa

Source: https://mathoverflow.net/questions/350643
Credit: @t1c1

For a compact operator A on a complex Banach space X with L = sup Re(spectrum A) < 0, the asker
proves that the norm of exp(tA) tends to 0 as t tends to infinity when X is finite dimensional
and asks whether this holds in general. `main` states the infinite-dimensional case. The spectrum
is Mathlib's `spectrum ℂ A` in the algebra `X →L[ℂ] X` of bounded operators, L is the real `sSup`
of the real parts, and exp(tA) is `NormedSpace.exp ((t : ℂ) • A)`.

Corrected statement, following issue 194702: the hypothesis `IsCompactOperator A` is removed, so that `A` is an
arbitrary bounded operator. With it the statement was vacuous: on an infinite-dimensional space a compact operator
has 0 in its spectrum, so the hypothesis L < 0 never holds. Nothing else is changed. In this form the statement is
true; see the proof file.
-/

namespace OMA.S_mo_350643

theorem main : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
    ¬ FiniteDimensional ℂ X → ∀ A : X →L[ℂ] X,
    sSup ((fun z : ℂ => z.re) '' spectrum ℂ A) < 0 →
    Filter.Tendsto (fun t : ℝ => ‖NormedSpace.exp ((t : ℂ) • A)‖) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_350643
