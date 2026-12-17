import OMAStatements.S_mo_144285

import Mathlib

/-!
# MathOverflow 144285: reflection of the normalised zeta quotient for the blow-up of P^2 over Z

The quotient is 1 / ((1 - p t)(1 - p^2 t)); multiplied by t it is invariant under t -> 1 / (p^3 t).
-/

namespace MO144285Corrected
open OMA.S_mo_144285

theorem p120_model_eq (p : ℕ) (t : ℚ) :
    modelDenominator p t
      = (1 - (p : ℚ) * t) * (1 - (p : ℚ) ^ 2 * t) * goodDenominator p t := by
  simp only [modelDenominator, goodDenominator, eulerDenominator, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_one]
  ring

theorem p120_quot (p : ℕ) (t : ℚ) (h : modelDenominator p t ≠ 0) :
    zetaQuotient p t = 1 / ((1 - (p : ℚ) * t) * (1 - (p : ℚ) ^ 2 * t)) := by
  rw [zetaQuotient, p120_model_eq] at *
  have hg : goodDenominator p t ≠ 0 := right_ne_zero_of_mul h
  have hab := left_ne_zero_of_mul h
  field_simp

end MO144285Corrected

open OMA.S_mo_144285 MO144285Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_144285.main := by
  intro p t hp ht h1 h2
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have ht0 : t ≠ 0 := ht.ne'
  rw [p120_quot p t h1, p120_quot p _ h2]
  rw [p120_model_eq] at h1 h2
  have ha := left_ne_zero_of_mul (left_ne_zero_of_mul h1)
  have hb := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
  have ha' := left_ne_zero_of_mul (left_ne_zero_of_mul h2)
  have hb' := right_ne_zero_of_mul (left_ne_zero_of_mul h2)
  rw [reflect] at *
  field_simp
  ring
