import Mathlib

/-!
# C*-algebras whose nontrivial projections form a nonempty compact connected set

Source: https://mathoverflow.net/questions/378422

The first ask of the question, quoted: Apart from `M_2(ℂ)`, what is an example of a `C^*` algebra
`A` whose set of non trivial projections form a non empty compact connected set?

The claim stated here: such an example exists among unital C*-algebras. The theorem says there is
a unital C*-algebra, not isomorphic to `M_2(ℂ)`, whose non trivial projections form a non empty
compact connected set. It is false: `M_2(ℂ)` is the only one; see the proof file.

Left out: the two further asks, whether there is such an example with trivial center, and
whether there is one that is a simple C*-algebra.

Reading. A C*-algebra is a complex unital C*-algebra; this is Mathlib's `CStarAlgebra`. A
projection is a self-adjoint idempotent. It is non trivial when it is not zero and not the unit
of the algebra. Compact and connected are meant in the norm topology, as
the asker confirms in a comment. Apart from `M_2(ℂ)` is read as: not isomorphic to `M_2(ℂ)` as a
star algebra.

Note on the earlier form. The statement first allowed algebras without unit
(`NonUnitalCStarAlgebra`); then `ℂ × C₀`, with `C₀` the continuous complex functions on `[0, 1]`
that vanish at `0`, is an example: its only non trivial projection is `(1, 0)`, so the set is a
single point (issue 187735). A unital algebra cannot have exactly one non trivial projection,
since `1 - p` is another.

The question had no accepted answer when read (2026-11-29 UTC); it had no answer post. The
answer and the proof are not taken from the source.

Credit: @Aryan-Poonacha

Corrected statement, following issue 187735: `NonUnitalCStarAlgebra` is replaced by `CStarAlgebra` in `main`
(twice), so that the question is read in its unital setting, and the paragraphs of this header that describe the
reading and the example are adjusted accordingly. Nothing else is changed.
-/

namespace OMA.S_mo_378422

theorem main :
    ∃ (A : Type) (alg : CStarAlgebra A),
      letI : CStarAlgebra A := alg
      let P : Set A := {p | IsSelfAdjoint p ∧ p * p = p ∧ p ≠ 0 ∧
        ¬ (∀ a : A, p * a = a ∧ a * p = a)}
      (¬ ∃ f : NonUnitalStarAlgHom ℂ A (Matrix (Fin 2) (Fin 2) ℂ), Function.Bijective f) ∧
        P.Nonempty ∧ IsCompact P ∧ IsConnected P := by
  sorry

end OMA.S_mo_378422
