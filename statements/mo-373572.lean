import Mathlib

/-!
# Are one-parameter analytic families almost everywhere Morse?
Source: https://mathoverflow.net/questions/373572

QUESTION: Do Morse endpoint slices of an analytic family on a compact
real-analytic manifold force almost every slice to be Morse, even if all
slices are assumed nonconstant?
ANSWER: No. The circle family F(t, z) = (Re z - 2 t^2)^3, the cube of the
whole difference "real coordinate minus twice the squared parameter", has
nonconstant slices, Morse endpoints, and degenerate critical points on an
open interval of parameters.
HOW THE LEAN STATEMENT ENCODES IT: The unit circle is the compact analytic
manifold. In its angle parametrization, vanishing first derivative defines
a critical point and nonvanishing second derivative defines nondegeneracy.
The family is jointly analytic on the product, including across both
endpoints. Almost everywhere is with respect to Lebesgue measure restricted
to the parameter interval. The question about alternative assumptions is
answered in part, after issue 389460 (JavaStudentAlex): if at every critical point of every slice
the second angle derivative or the mixed parameter-angle derivative is nonzero (`RankCondition`,
the rank condition of that issue for the circle), then only finitely many parameters in the
interval give non-Morse slices; and exceptions do occur: for F(t, z) = (2 t - Re z) Im z the
condition holds and the non-Morse parameters are exactly -1/2 and 1/2.

Extended statement, following issue 389460: part 3 of the question (under which additional assumptions the
claim holds) was outside the statement. `main` keeps the counterexample and adds the sufficient condition of
that issue for the circle, with its example.
-/

namespace OMA.S_mo_373572

open scoped Manifold ContDiff
open MeasureTheory Set

def MorseOnCircle (g : Circle → ℝ) : Prop :=
  ∀ θ : ℝ, deriv (fun u => g (Circle.exp u)) θ = 0 →
    deriv (deriv (fun u => g (Circle.exp u))) θ ≠ 0

def RankCondition (F : ℝ × Circle → ℝ) : Prop :=
  ∀ t ∈ Icc (-1 : ℝ) 1, ∀ θ : ℝ,
    deriv (fun u => F (t, Circle.exp u)) θ = 0 →
      deriv (deriv (fun u => F (t, Circle.exp u))) θ ≠ 0 ∨
      deriv (fun s => deriv (fun u => F (s, Circle.exp u)) θ) t ≠ 0


theorem main :
    (∃ F : ℝ × Circle → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ω F ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, ∃ x y : Circle, F (t, x) ≠ F (t, y)) ∧
      MorseOnCircle (fun z => F (-1, z)) ∧
      MorseOnCircle (fun z => F (1, z)) ∧
      ¬ ∀ᵐ t ∂volume.restrict (Icc (-1 : ℝ) 1),
        MorseOnCircle (fun z => F (t, z))) ∧
    (∀ F : ℝ × Circle → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ω F →
      MorseOnCircle (fun z => F (-1, z)) →
      MorseOnCircle (fun z => F (1, z)) →
      RankCondition F →
      {t ∈ Icc (-1 : ℝ) 1 | ¬ MorseOnCircle (fun z => F (t, z))}.Finite) ∧
    (∃ F : ℝ × Circle → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ω F ∧
      MorseOnCircle (fun z => F (-1, z)) ∧
      MorseOnCircle (fun z => F (1, z)) ∧
      RankCondition F ∧
      {t ∈ Icc (-1 : ℝ) 1 | ¬ MorseOnCircle (fun z => F (t, z))} = ({-1 / 2, 1 / 2} : Set ℝ)) := by
  sorry

end OMA.S_mo_373572
