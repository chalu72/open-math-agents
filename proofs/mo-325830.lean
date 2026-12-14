import OMAStatements.S_mo_325830

import Mathlib

/-!
# MathOverflow 325830: cos α = (e^{iα} + e^{−iα}) / 2

The definition of the complex cosine.
-/

namespace MO325830Corrected
open OMA.S_mo_325830



end MO325830Corrected

open OMA.S_mo_325830 MO325830Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_325830.main := by
  intro α
  rw [Complex.ofReal_cos, Complex.cos, neg_mul]
