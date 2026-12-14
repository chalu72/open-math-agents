import OMAStatements.S_oeis_a227369

import Mathlib

/-!
# OEIS A227369: a(n) = A227368(A227370(n))

`newPosition n` is either an element x of the list filtered by `leastCode (partitionSum x) == x`, or the default 0.
-/

namespace A227369Corrected
open OMA.S_oeis_a227369

theorem p104_leastCode_zero : leastCode (partitionSum 0) = 0 := by decide

end A227369Corrected

open OMA.S_oeis_a227369 A227369Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a227369.main := by
  intro n
  unfold newSum newPosition
  cases h : ((List.range (2 ^ n)).filter fun i => leastCode (partitionSum i) == i)[n]? with
  | none => exact p104_leastCode_zero.symm
  | some x =>
    have hx := List.mem_of_getElem? h
    rw [List.mem_filter] at hx
    simpa using (beq_iff_eq.mp hx.2).symm
