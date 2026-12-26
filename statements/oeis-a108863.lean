import Mathlib

/-!
# Dyck paths containing exactly one UUUD

Sources: https://oeis.org/A108863, https://oeis.org/A001006 and https://oeis.org/A001651.

The sequence `a` is defined combinatorially: `a n` is the number of Dyck words of semilength n
(Mathlib's `DyckWord`) in which U, U, U, D occurs exactly once as four consecutive steps;
`occ` counts these occurrences. The sequence `short` is the Motzkin sequence A001006, given by
its recurrence; its generating function is the Motzkin series M.

The Motzkin transform in this conjecture substitutes t=x*M(x) in the
input generating function. The positive numbers not divisible by three
are 3j+1,3j+2 for j=0,1,..., so their series starting at power zero is
(1+t+t^2)/((1-t)^2*(1+t)). The three prefixed zeros contribute t^3.
The denominator has constant coefficient one, hence the displayed identity
is equivalent coefficient by coefficient to the full transform conjecture.

Corrected statement, following issue 236483: `a` is no longer given by a recurrence (the auxiliary
recurrence `forest` is removed) but by the combinatorial definition of the entry; `short`, `M`, `t`, `A` and
`main` are unchanged. The corrected statement is true; see the proof file.
-/

namespace OMA.S_oeis_a108863

def short : ℕ → ℤ
  | 0 => 1
  | n+1 => short n + ∑ i : Fin n, short i.val * short (n-1-i.val)
termination_by n => n
decreasing_by all_goals omega

open DyckStep in
/-- The number of occurrences of `UUUD` as four consecutive steps of the word `l`: the number of
suffixes of `l` that begin with `U, U, U, D`. -/
def occ (l : List DyckStep) : ℕ :=
  l.tails.countP (fun s => s.take 4 = [U, U, U, D])

/-- A108863: the number of Dyck paths of semilength `n` containing exactly one `UUUD`. -/
def a (n : ℕ) : ℤ :=
  (Fintype.card { p : { p : DyckWord // p.semilength = n } // occ p.1.toList = 1 } : ℤ)

noncomputable def M : PowerSeries ℤ := PowerSeries.mk short
noncomputable def t : PowerSeries ℤ := M * PowerSeries.X
noncomputable def A : PowerSeries ℤ := PowerSeries.mk a

theorem main : A * (1-t)^2 * (1+t) = t^3 * (1+t+t^2) := by
  sorry

end OMA.S_oeis_a108863
