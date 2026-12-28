import Mathlib

/-!
# A trace identity for a rank-one matrix, and the codimension of the set uᵀBᵏv = 0
The question writes uᵀBᵏv = tr(Bᵏvuᵀ). The first part of `main` is this identity for
matrices over ℚ and arbitrary dimension and exponent, with the scalar on the
left expressed as a finite double sum.

The question itself (K algebraically closed of characteristic 0, E = M_n(K) × K^n × K^n,
F = {(B,u,v) : uᵀBᵏv = 0 for k = 0, …, n-1}): does F have codimension n in E for every n?
The second part of `main` answers yes, in this form: the coordinate ring of F, i.e. the polynomial
ring in the n² + 2n coordinates of E modulo the ideal of the n equations, has Krull dimension
n² + n = dim E - n. (The quotient by the ideal and by its radical have the same dimension. Since F
is cut out by n equations, every component has codimension at most n, so this says that every
component has codimension exactly n.)

Source: https://mathoverflow.net/questions/260058
Formalization: AI-generated with Codex, submitted by @Genbox.

Corrected statement, following issue 196320: `main` was only the notational identity of the question.
`main` keeps it and adds the question: the set F has codimension n for every n.
-/

namespace OMA.S_mo_260058

/-- Coordinates of `E = M_n(K) × K^n × K^n`: the entries of `B`, then of `u`, then of `v`. -/
abbrev Coord (n : ℕ) : Type := (Fin n × Fin n) ⊕ (Fin n ⊕ Fin n)

/-- The polynomial `uᵀ Bᵏ v` in the coordinates of `E`. -/
noncomputable def eqn (K : Type) [Field K] (n k : ℕ) : MvPolynomial (Coord n) K :=
  ∑ i : Fin n, MvPolynomial.X (Sum.inr (Sum.inl i)) *
    (∑ j : Fin n,
      ((Matrix.of fun a b : Fin n =>
          (MvPolynomial.X (Sum.inl (a, b)) : MvPolynomial (Coord n) K)) ^ k) i j *
        MvPolynomial.X (Sum.inr (Sum.inr j)))

/-- The ideal of the equations `uᵀ Bᵏ v = 0`, `k = 0, …, n - 1`, which define `F`. -/
noncomputable def idealF (K : Type) [Field K] (n : ℕ) : Ideal (MvPolynomial (Coord n) K) :=
  Ideal.span (Set.range fun k : Fin n => eqn K n k)

theorem main :
    (∀ (n k : ℕ) (B : Matrix (Fin n) (Fin n) ℚ) (u v : Fin n → ℚ),
      Matrix.trace (B^k * Matrix.vecMulVec v u) =
        ∑ i : Fin n, u i * (∑ j : Fin n, (B^k) i j * v j)) ∧
    (∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (n : ℕ),
      ringKrullDim (MvPolynomial (Coord n) K ⧸ idealF K n) = ((n ^ 2 + n : ℕ) : WithBot ℕ∞)) := by sorry

end OMA.S_mo_260058