import OMAStatements.S_mo_438565

import Mathlib

/-!
# MathOverflow 438565: the two Euler products agree factor by factor

A/m is a finite extension of ZMod p, so its cardinality is p ^ finrank.
-/

namespace MO438565Corrected
open OMA.S_mo_438565

theorem p104_card_quot (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Algebra (ZMod p) A]
    [Algebra.FiniteType (ZMod p) A] (m : {I : Ideal A // I.IsMaximal}) :
    Nat.card (A ⧸ m.val) = p ^ Module.finrank (ZMod p) (A ⧸ m.val) := by
  haveI : m.val.IsMaximal := m.2
  letI : Field (A ⧸ m.val) := Ideal.Quotient.field m.val
  haveI : Module.Finite (ZMod p) (A ⧸ m.val) :=
    finite_of_finite_type_of_isJacobsonRing (ZMod p) (A ⧸ m.val)
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

end MO438565Corrected

open OMA.S_mo_438565 MO438565Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_438565.main := by
  intro p _ A _ _ _ s
  refine tprod_congr fun m => ?_
  rw [p104_card_quot p A m, Nat.cast_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]
