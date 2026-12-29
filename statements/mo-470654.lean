import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Resolvent of two-terminal graphs

Source: https://mathoverflow.net/questions/470654.

The two common endpoints are in the first block. For a theta graph the other
block is the direct sum of the three internal path adjacency matrices. The
formula uses only their resolvent and a two-by-two Schur complement. The
statement covers arbitrary Hermitian blocks with these two distinguished
vertices.

Added (second part of `main`): the theta graph itself. `thetaAdj a b c` is the adjacency matrix of two
vertices joined by three internally disjoint paths with `a`, `b`, `c ≥ 1` edges (two cycles of lengths
`ℓ`, `m` sharing `e` edges are the case `a = e`, `b = ℓ - e`, `c = m - e`). Its characteristic polynomial
is given by `det(z - A) = (∏ U_{L_i - 1}) * ((z - ∑ α_i)^2 - (∑ β_i)^2)` with `α_i = U_{L_i - 2} / U_{L_i - 1}`,
`β_i = 1 / U_{L_i - 1}`, `U_j = U_j(z / 2)` the Chebyshev polynomials of the second kind, `U_{-1} = 0`; here
with the denominators cleared and `U_j(z / 2)` written as `Polynomial.Chebyshev.S ℤ j`.

Supplemented statement, following issue 236273: no graph appeared in the statement. `main` keeps the earlier claim
and adds the characteristic polynomial of the theta graph, in the form given in a comment there.
-/

namespace OMA.S_mo_470654

open Matrix

noncomputable def pencil {I : Type} [Fintype I] [DecidableEq I] (z : ℂ) (D : Matrix I I ℂ) :
    Matrix I I ℂ :=
  Matrix.scalar I z - D

/-- Adjacency matrix of a path with `k` vertices `0, …, k - 1`. -/
def pathAdj (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  fun i j => if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0

/-- Edges from the endpoints `u = 0`, `v = 1` to the `k` interior vertices of one path:
`u` is joined to the first interior vertex and `v` to the last one. -/
def ends (k : ℕ) : Matrix (Fin 2) (Fin k) ℤ :=
  fun p j => if (p = 0 ∧ (j : ℕ) = 0) ∨ (p = 1 ∧ (j : ℕ) + 1 = k) then 1 else 0

/-- Adjacency matrix of the theta graph: the endpoints `u`, `v` (first block) joined by three
internally disjoint paths with `a`, `b`, `c ≥ 1` edges, i.e. with `a - 1`, `b - 1`, `c - 1` interior
vertices. A path with one edge is an edge `u v`; the `u v` entry counts these edges (the graph is
simple exactly when at most one of `a`, `b`, `c` equals `1`). -/
def thetaAdj (a b c : ℕ) :
    Matrix (Fin 2 ⊕ (Fin (a - 1) ⊕ (Fin (b - 1) ⊕ Fin (c - 1))))
      (Fin 2 ⊕ (Fin (a - 1) ⊕ (Fin (b - 1) ⊕ Fin (c - 1)))) ℤ :=
  Matrix.fromBlocks
    (fun p q => if p = q then 0 else
      (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) + (if c = 1 then 1 else 0))
    (Matrix.fromCols (ends (a - 1)) (Matrix.fromCols (ends (b - 1)) (ends (c - 1))))
    (Matrix.fromCols (ends (a - 1)) (Matrix.fromCols (ends (b - 1)) (ends (c - 1))))ᵀ
    (Matrix.fromBlocks (pathAdj (a - 1)) 0 0 (Matrix.fromBlocks (pathAdj (b - 1)) 0 0 (pathAdj (c - 1))))

theorem main :
    (∀ (I : Type) [Fintype I] [DecidableEq I]
      (D : Matrix I I ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ)
      (E : Matrix (Fin 2) I ℂ), D.IsHermitian → H.IsHermitian →
      ∀ z : ℂ, z.im ≠ 0 →
      let A := pencil z H
      let B := -E
      let C := -E.conjTranspose
      let K := pencil z D
      let P := Matrix.fromBlocks A B C K
      let S := A - B * K⁻¹ * C
      IsUnit K ∧ IsUnit S ∧
        P.det = K.det * S.det ∧
        P⁻¹ = Matrix.fromBlocks S⁻¹ (-(S⁻¹ * B * K⁻¹))
          (-(K⁻¹ * C * S⁻¹)) (K⁻¹ + K⁻¹ * C * S⁻¹ * B * K⁻¹)) ∧
    (∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c →
      let s : ℕ → Polynomial ℤ := fun k => Polynomial.Chebyshev.S ℤ ((k : ℤ) - 1)
      let t : ℕ → Polynomial ℤ := fun k => Polynomial.Chebyshev.S ℤ ((k : ℤ) - 2)
      (thetaAdj a b c).charpoly * (s a * s b * s c) =
        (Polynomial.X * (s a * s b * s c) - (t a * s b * s c + s a * t b * s c + s a * s b * t c)) ^ 2
          - (s b * s c + s a * s c + s a * s b) ^ 2) := by
  sorry

end OMA.S_mo_470654

