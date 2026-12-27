import Mathlib

/-!
# MathOverflow 162476: number cubes with consecutive line sums

Source: https://mathoverflow.net/questions/162476
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question asks for integers placed in an n x n x n array so that all 3 n^2 line sums
(sums along the axis-parallel lines) are consecutive integers. For n = 2 it gives the example
whose cell (i, j) holds the pair (a_ij0, a_ij1): (0,4) (0,6) / (1,4) (2,5).

Formalization notes:
* This formalizes only that n = 2 example, not the general problem: the 12 line sums of the array
  with entries `cube i j k` (i, j the row and column of the displayed 2 x 2 grid, k the position in
  the pair) are pairwise distinct and are exactly the integers 0, 1, ..., 11.
* A line is given by an axis `d` and the two fixed coordinates `u`, `v` (in increasing axis order
  of the remaining two axes); its sum runs over the free coordinate.

Corrected statement, following issue 164426: only the n = 2 example of the question was formalized. Added:
`lineSumN` (the line sums of an n × n × n array) and two more parts of `main`: for every n ≥ 2 there is an
integer array whose 3n² line sums are exactly 0, …, 3n² − 1, each once; for n = 1 the line sums are never distinct.
-/

namespace OMA.S_mo_162476

/-- The 2 x 2 x 2 example of the question. -/
def cube : Fin 2 → Fin 2 → Fin 2 → ℤ :=
  ![![![0, 4], ![0, 6]], ![![1, 4], ![2, 5]]]

/-- Sum of the entries along the line in direction `d` through the fixed coordinates `u v`. -/
def lineSum : Fin 3 × Fin 2 × Fin 2 → ℤ
  | (d, u, v) => ∑ t : Fin 2,
      if d = 0 then cube t u v else if d = 1 then cube u t v else cube u v t

def lineSumN (n : ℕ) (c : Fin n → Fin n → Fin n → ℤ) : Fin 3 × Fin n × Fin n → ℤ
  | (d, u, v) => ∑ t : Fin n, if d = 0 then c t u v else if d = 1 then c u t v else c u v t

theorem main :
    (Function.Injective lineSum ∧ Finset.univ.image lineSum = Finset.Icc (0 : ℤ) 11) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ c : Fin n → Fin n → Fin n → ℤ,
      Function.Injective (lineSumN n c) ∧
        Finset.univ.image (lineSumN n c) = Finset.Icc (0 : ℤ) (3 * (n : ℤ) ^ 2 - 1)) ∧
    ¬ ∃ c : Fin 1 → Fin 1 → Fin 1 → ℤ, Function.Injective (lineSumN 1 c) := by sorry

end OMA.S_mo_162476
