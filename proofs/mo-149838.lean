import OMAStatements.S_mo_149838

import Mathlib

/-!
# MathOverflow 149838: the quintic with -5 X₀X₁X₂X₃X₄ has a singular point

The point (1, 1, 1, 1, 1): 5 - 5 = 0 and each partial derivative is 5 - 5 = 0.
-/

namespace MO149838Corrected
open OMA.S_mo_149838



end MO149838Corrected

open OMA.S_mo_149838 MO149838Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_149838.main := by
  refine ⟨fun _ => 1, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp at this
  · simp only [one_pow, Finset.prod_const_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  · intro i
    simp only [one_pow, Finset.prod_const_one]
    norm_num
