import Mathlib

/-!
# Inverse of the "codimension matrix" of a polytope
For a polytope P the question builds the matrix A indexed by all faces of P with
A(F1,F2) = t^m if F1 is a subface of F2 of codimension m and 0 otherwise, and observes
that A^{-1} seems to be A with the odd powers of t negated. (The question writes this as
"replace t^n by t^{-n} for odd n"; its own interval example, whose inverse has entries -t,
shows that negating odd powers, i.e. t^n -> (-t)^n, is meant, and that is what is
formalized.)

This file formalizes the question's claim for every finite abstract polytope in the sense of
McMullen and Schulte: a finite partially ordered set `α` of faces with (P1) a least and a greatest
face (`BoundedOrder`), (P2) all flags of the same length (`GradeMinOrder ℕ α`: `grade ℕ` is
strictly monotone, increases by one along covers and is 0 on the least face, so it is the rank plus
one), (P3) strong connectedness (`StronglyConnected`) and (P4) the diamond condition (`Diamond`).
The matrices are indexed by the faces other than the least one (the empty face is not included, as
in the question's interval example), a face F1 is a subface of F2 iff F1 ≤ F2 and the codimension
of F1 in F2 is the difference of the grades. The statement says that, for every commutative ring R
with element t, the matrix B obtained from A by negating the odd powers of t is a two-sided inverse
of A. The d-simplex of the previous version of this file (all subsets of its d+1 vertices ordered
by inclusion, a Boolean lattice) is one such polytope; this is not proved in the files.

Source: https://mathoverflow.net/questions/391406

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Corrected statement, following issue 136502: the claim is stated for every finite abstract polytope, which is
what the question asks about, instead of the simplices only. The Lean form of the hypotheses (`GradeMinOrder`,
`StronglyConnected`, `Diamond`) is ours; `codimMatrix`, `oddNegated` and `main` keep their shape, with `Face d`
replaced by the faces of `α`. The corrected statement is false (a polytope with 17 faces: two vertices and the
hemi-cube as the vertex figure); see the proof file. For the face lattices of convex polytopes the claim holds,
because they are Eulerian; that version is not formalized here.
-/

namespace OMA.S_mo_391406

/-- The faces of `α` other than the least (empty) face. -/
abbrev Face (α : Type) [PartialOrder α] [BoundedOrder α] : Type := {a : α // a ≠ ⊥}

/-- (P3) Strong connectedness: in every section `[a, b]` whose grades differ by at least 3, any two
elements of the open interval `Set.Ioo a b` are joined by a sequence of elements of `Set.Ioo a b`
in which consecutive elements are comparable. -/
def StronglyConnected (α : Type) [PartialOrder α] [BoundedOrder α] [GradeMinOrder ℕ α] : Prop :=
  ∀ a b : α, grade ℕ a + 3 ≤ grade ℕ b → ∀ x y : Set.Ioo a b,
    Relation.ReflTransGen (fun u v : Set.Ioo a b => (u : α) ≤ v ∨ (v : α) ≤ u) x y

/-- (P4) The diamond condition: if `a < b` and the grades differ by 2, then exactly two elements
lie strictly between `a` and `b`. -/
def Diamond (α : Type) [PartialOrder α] [BoundedOrder α] [GradeMinOrder ℕ α] : Prop :=
  ∀ a b : α, a < b → grade ℕ b = grade ℕ a + 2 →
    ∃ c d : α, c ≠ d ∧ ∀ e : α, a < e ∧ e < b ↔ e = c ∨ e = d

/-- The codimension matrix: entry `t ^ m` if `F1` is a subface of `F2` of codimension `m`. -/
def codimMatrix {R : Type} [CommRing R] (t : R) (α : Type) [PartialOrder α] [BoundedOrder α]
    [GradeMinOrder ℕ α] [DecidableLE α] : Matrix (Face α) (Face α) R :=
  fun F1 F2 => if F1.1 ≤ F2.1 then t ^ (grade ℕ F2.1 - grade ℕ F1.1) else 0

/-- The same matrix with the odd powers of `t` negated. -/
def oddNegated {R : Type} [CommRing R] (t : R) (α : Type) [PartialOrder α] [BoundedOrder α]
    [GradeMinOrder ℕ α] [DecidableLE α] : Matrix (Face α) (Face α) R :=
  fun F1 F2 =>
    if F1.1 ≤ F2.1 then
      (if Odd (grade ℕ F2.1 - grade ℕ F1.1) then -(t ^ (grade ℕ F2.1 - grade ℕ F1.1))
        else t ^ (grade ℕ F2.1 - grade ℕ F1.1))
    else 0

theorem main : ∀ (R : Type) [CommRing R] (t : R) (α : Type) [Fintype α] [DecidableEq α]
    [PartialOrder α] [DecidableLE α] [BoundedOrder α] [GradeMinOrder ℕ α],
    StronglyConnected α → Diamond α →
    codimMatrix t α * oddNegated t α = 1 ∧ oddNegated t α * codimMatrix t α = 1 := by sorry

end OMA.S_mo_391406
