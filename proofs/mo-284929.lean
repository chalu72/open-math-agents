import OMAStatements.S_mo_284929

import Mathlib

/-!
# MathOverflow 284929: (1/2) d (d-2) (d-3) (d+3) = (1/2) d⁴ - d³ - (9/2) d² + 9 d

A polynomial identity over ℚ (`ring`).
-/

namespace MO284929Corrected
open OMA.S_mo_284929



end MO284929Corrected

open OMA.S_mo_284929 MO284929Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_284929.main := by
  intro d _
  ring
