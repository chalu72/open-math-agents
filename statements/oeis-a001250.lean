import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The continued fraction recorded for A001250

Source: https://oeis.org/A001250
Continued fraction proposed by Sergei N. Gladkovskii, November 19, 2013.

We read the formula as an identity of ordinary formal power series over
the rationals. The entry does not separately specify the auxiliary tail Q;
it is read as the tail T of the continued fraction itself. Both displayed
rational identities are multiplied through by their denominators.
The zero- and one-letter permutations each count once, with the offset
zero specified by the entry.

Corrected statement: the continued fraction is the g.f. of a(1), a(2), a(3), ... (offset-1 slip of
the entry), so `generating` is the series of count (n + 1); Q is read as T, and the conjecture is
stated positively (the statement on main is its negation with offset 0 and an arbitrary Q).
-/

namespace OMA.S_oeis_a001250

open PowerSeries

abbrev Series := PowerSeries ℚ

def Alternating {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k : Fin n, j.val = i.val + 1 → k.val = j.val + 1 →
    (p i < p j ∧ p k < p j) ∨ (p j < p i ∧ p j < p k)

noncomputable def count (n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else Nat.card {p : Equiv.Perm (Fin n) // Alternating p}

noncomputable def generating : Series := PowerSeries.mk fun n => (count (n + 1) : ℚ)

noncomputable def numerator (k : ℕ) : Series :=
  X ^ 2 * C ((k + 1 : ℕ) : ℚ) * C ((k + 2 : ℕ) : ℚ)

noncomputable def denominator (Q : ℕ → Series) (k : ℕ) : Series :=
  numerator k * Q (k + 1) - 2 * (1 - X * C ((k + 1 : ℕ) : ℚ)) * (1 - X * C ((k + 2 : ℕ) : ℚ))

/-- The generating function conjecture, in denominator-cleared form. -/
theorem main :
    ∃ T : ℕ → Series,
      (∀ k, (T k - 1) * denominator T k = -(numerator k * T (k + 1))) ∧
      (generating + 1) * (1 - X) = 2 * T 0 := by
  sorry

end OMA.S_oeis_a001250
