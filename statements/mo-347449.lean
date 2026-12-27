import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Linearization of a holomorphic vector field at a zero and differential of its flow

Source: https://mathoverflow.net/questions/347449
Credit: @yhay81

The question asks (in the context of Kosniowski's holomorphic Lefschetz formula):
(1) How a holomorphic vector field `A` vanishing at a point `P` (`A(P) = 0`) induces
    a well-defined linear endomorphism `L_P(A) : T_P X → T_P X` via the Lie bracket
    `[A, V]_P` independent of the choice of extending vector field `V` with `V(P) = v`.
(2) How the differential of the one-parameter flow `g_t = exp(t A)` at the fixed point
    `P` is given by `Φ(t) = exp(t · DA_P)`.

We formalize both parts in local coordinates on a complex Banach space `E`:
1. The Lie bracket `[A, V](x) = DV(x)(A(x)) - DA(x)(V(x))` at a zero `P` of `A`
   equals `-DA(P)(V(P))`, hence depends only on `V(P)` (independent of `V` away from `P`).
2. For `DA = fderiv ℂ A P : E →L[ℂ] E`, the linearized flow differential
   `Φ(t) = NormedSpace.exp (t • DA)` satisfies `Φ(0) = 1`, `Φ(s + t) = Φ(s) * Φ(t)`,
   `HasDerivAt Φ (DA * Φ t) t`, and `HasDerivAt Φ DA 0`.

Corrected statement, following issue 386717: part (2) above was only stated for the exponential itself; no
flow of `A` occurred. Added to `main`: if `A P = 0`, `A` is complex differentiable at `P`, and `g` is a flow of `A`
(g 0 x = x and d/ds g s x = A (g s x) for all x and all real s), then the differential of g t at P is
exp(t • DA_P), for every real t.
-/

namespace OMA.S_mo_347449

open NormedSpace

/-- At a zero `P` of a complex vector field `A` on a complex Banach space `E`, the Lie
bracket `[A, V]_P` equals `-(fderiv ℂ A P) (V P)` independently of the extension `V`,
and the linearized flow differential `Φ(t) = exp(t • DA_P)` forms a differentiable
one-parameter group with `Φ(0) = 1`, `Φ'(t) = DA_P * Φ(t)`, and `Φ'(0) = DA_P`. -/
theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (A : E → E) (P : E),
      A P = 0 →
      let lieBracket : (E → E) → (E → E) → E → E :=
        fun X Y x => fderiv ℂ Y x (X x) - fderiv ℂ X x (Y x)
      let DA : E →L[ℂ] E := fderiv ℂ A P
      let Φ : ℂ → (E →L[ℂ] E) := fun t => exp (t • DA)
      (∀ V : E → E, lieBracket A V P = -(DA (V P))) ∧
      (∀ V₁ V₂ : E → E, V₁ P = V₂ P → lieBracket A V₁ P = lieBracket A V₂ P) ∧
      Φ 0 = 1 ∧
      (∀ s t : ℂ, Φ (s + t) = Φ s * Φ t) ∧
      (∀ t : ℂ, HasDerivAt Φ (DA * Φ t) t) ∧
      HasDerivAt Φ DA 0) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (A : E → E) (P : E) (g : ℝ → E → E),
      A P = 0 → DifferentiableAt ℂ A P →
      (∀ x : E, g 0 x = x) →
      (∀ (x : E) (t : ℝ), HasDerivAt (fun s : ℝ => g s x) (A (g t x)) t) →
      ∀ t : ℝ, HasFDerivAt (g t) (exp ((t : ℂ) • fderiv ℂ A P)) P) := by
  sorry

end OMA.S_mo_347449
