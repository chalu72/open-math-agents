import Mathlib

/-!
# A205494: Conjectured row or column n=4 of array A205497.

Source: https://oeis.org/A205494

Formalizes the listed initial terms only. The OEIS definition and conjecture text were not supplied, so this is a data fit, not the conjecture.

Conventions: offset 0.

Corrected statement, following issues 115165 and 101773: `main` compared the table of terms with itself, and
the array A205497 of the entry's conjecture did not appear. Added: `IsUpDown`, `bigReturns`, `T` (the array
A205497 as up-down permutations counted by big returns; the definitions are those of the statement file of
oeis-a205493) and three more parts of `main`: the generating function of the column n ↦ T (n + 6) 4 is the
entry's rational function (with the denominator cleared); the listed terms agree with the column for n < 20;
the 21st listed term (a mistyped copy of 164578100859837) does not.
-/

namespace OMA.S_oeis_a205494

/-- Listed initial terms of A205494, offset 0. -/
def terms : List ℕ :=
  [1, 26, 334, 2951, 20641, 123216, 656683, 3217526, 14786816, 64657546,
   271838823, 1107586989, 4399926007, 17122243560, 65514790830, 247212893755,
   922136438698, 3406871213836, 12486569116765, 45459575562313, 16457810085983]

/-- Term a(n), read from the listed terms. -/
def a (n : ℕ) : ℕ := terms.getD n 0

abbrev IsUpDown {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → (Even i.val → σ i < σ j) ∧ (Odd i.val → σ j < σ i)

def bigReturns {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n =>
    p.2.val = p.1.val + 1 ∧ (σ.symm p.2).val + 1 < (σ.symm p.1).val).card

def T (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => IsUpDown σ ∧ bigReturns σ = k).card

/-- The first 21 listed terms. -/
theorem main :
    ((List.range 21).map a = terms) ∧
    ((PowerSeries.mk fun n => (T (n + 6) 4 : ℤ)) *
        ((1 - PowerSeries.X) ^ 5 * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 4 *
          (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) ^ 3 *
          (1 - 2 * PowerSeries.X - 3 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4) ^ 2 *
          (1 - 3 * PowerSeries.X - 3 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4
            - PowerSeries.X ^ 5)) =
      1 + 4 * PowerSeries.X - 31 * PowerSeries.X ^ 2 - 67 * PowerSeries.X ^ 3 + 348 * PowerSeries.X ^ 4
        + 418 * PowerSeries.X ^ 5 - 1893 * PowerSeries.X ^ 6 - 1084 * PowerSeries.X ^ 7
        + 4326 * PowerSeries.X ^ 8 + 4295 * PowerSeries.X ^ 9 - 7680 * PowerSeries.X ^ 10
        - 9172 * PowerSeries.X ^ 11 + 9104 * PowerSeries.X ^ 12 + 11627 * PowerSeries.X ^ 13
        - 5483 * PowerSeries.X ^ 14 - 10773 * PowerSeries.X ^ 15 + 1108 * PowerSeries.X ^ 16
        + 7255 * PowerSeries.X ^ 17 + 315 * PowerSeries.X ^ 18 - 3085 * PowerSeries.X ^ 19
        - 228 * PowerSeries.X ^ 20 + 669 * PowerSeries.X ^ 21 + 102 * PowerSeries.X ^ 22
        - 23 * PowerSeries.X ^ 23 - 45 * PowerSeries.X ^ 24 - 16 * PowerSeries.X ^ 25
        + 11 * PowerSeries.X ^ 26 + 2 * PowerSeries.X ^ 27 - PowerSeries.X ^ 28) ∧
    (∀ n, n < 20 → a n = T (n + 6) 4) ∧ a 20 ≠ T 26 4 := by
  sorry

end OMA.S_oeis_a205494
