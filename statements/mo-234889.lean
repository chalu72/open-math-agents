import Mathlib

/-!
# The 2 by 2 case of the signed off-diagonal mass

Source: Jerry Jiannan Lu, MathOverflow 234889 (2016),
https://mathoverflow.net/questions/234889/closed-form-solution-of-a-linear-programming-question.
The source asks for sharp bounds on the signed off-diagonal mass of a probability
matrix with prescribed marginals.  Its explicit J = 2 calculation says that the
quantity is determined by the marginals.  This formalizes that finite proposition,
without asserting the open general-J closed form.

Corrected statement, following issue 265846: besides the J = 2 identity, `main` now gives the first case the
question actually asks about, J = 3: for all margins r (rows) and c (columns) the greatest value of the signed
off-diagonal mass `delta3` over nonnegative 3 by 3 tables with these margins is
min (c 0 - r 0 + min (r 2) (c 1), r 2 - c 2 + min (r 1) (c 0)), the formula the source reports from simulations.
The general-J closed form is still not stated.
-/
namespace OMA.S_mo_234889

abbrev Mat := Fin 2 → Fin 2 → ℝ

def IsProbabilityMatrix (P : Mat) : Prop :=
  (∀ i j, 0 ≤ P i j ∧ P i j ≤ 1) ∧
    P 0 0 + P 0 1 + P 1 0 + P 1 1 = 1

def delta (P : Mat) : ℝ := P 1 0 - P 0 1

def rowSum (P : Mat) (i : Fin 2) : ℝ := P i 0 + P i 1

def colSum (P : Mat) (j : Fin 2) : ℝ := P 0 j + P 1 j

/-- The signed off-diagonal mass of a 3 by 3 table: below the diagonal minus above the diagonal. -/
def delta3 (P : Fin 3 → Fin 3 → ℝ) : ℝ := (P 1 0 + P 2 0 + P 2 1) - (P 0 1 + P 0 2 + P 1 2)

/-- The explicit J = 2 identity stated in the source question, and the sharp upper bound for J = 3. -/
theorem main :
    (∀ P : Mat, IsProbabilityMatrix P →
      delta P = colSum P 0 - rowSum P 0 ∧ delta P = rowSum P 1 - colSum P 1 ∧
      delta P = min (colSum P 0 - rowSum P 0) (rowSum P 1 - colSum P 1)) ∧
    ∀ r c : Fin 3 → ℝ, (∀ i, 0 ≤ r i) → (∀ j, 0 ≤ c j) → ∑ i, r i = 1 → ∑ j, c j = 1 →
      IsGreatest {d : ℝ | ∃ P : Fin 3 → Fin 3 → ℝ, (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = r i) ∧
          (∀ j, ∑ i, P i j = c j) ∧ d = delta3 P}
        (min (c 0 - r 0 + min (r 2) (c 1)) (r 2 - c 2 + min (r 1) (c 0))) := by sorry

end OMA.S_mo_234889
