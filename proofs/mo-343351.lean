import OMAStatements.S_mo_343351

import Mathlib

/-!
# MathOverflow 343351: the presented group is not cyclic when r ≢ 1 (mod p)

The generators act on ZMod p by x ↦ x + 1 and x ↦ r⁻¹x; these permutations satisfy the relators and do not commute.
-/

namespace MO343351Corrected
open OMA.S_mo_343351

theorem p109_addRight_pow (p : ℕ) (n : ℕ) (x : ZMod p) :
    (Equiv.addRight (1 : ZMod p) ^ n) x = x + (n : ZMod p) := by
  induction n generalizing x with
  | zero => simp only [pow_zero, Equiv.Perm.one_apply, Nat.cast_zero, add_zero]
  | succ n ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, Equiv.coe_addRight, Nat.cast_succ, add_assoc,
      add_comm (1 : ZMod p)]

theorem p109_mulRight_pow (p : ℕ) (u : (ZMod p)ˣ) (n : ℕ) (x : ZMod p) :
    (Units.mulRight u ^ n) x = x * ((u ^ n : (ZMod p)ˣ) : ZMod p) := by
  induction n generalizing x with
  | zero => simp only [pow_zero, Equiv.Perm.one_apply, Units.val_one, mul_one]
  | succ n ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, Units.mulRight_apply, pow_succ, Units.val_mul,
      mul_assoc, mul_comm (u : ZMod p)]

end MO343351Corrected

open OMA.S_mo_343351 MO343351Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_343351.main := by
  intro p q m r hp hq _ hm hr1 hrq hcyc
  have hq0 : q ≠ 0 := hq.ne_zero
  have hpow : (r : ZMod p) ^ q = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff' (r ^ q) 1 p).mpr
      (by rw [hrq, Nat.mod_eq_of_lt hp.one_lt])
    simpa only [Nat.cast_pow, Nat.cast_one] using h
  set w : (ZMod p)ˣ := Units.ofPowEqOne (r : ZMod p) q hpow hq0 with hw
  have hwv : (w : ZMod p) = r := rfl
  set u : (ZMod p)ˣ := w⁻¹ with hu
  have hru : (r : ZMod p) * (u : ZMod p) = 1 := by
    rw [← hwv, hu, Units.mul_inv]
  have huq : u ^ q = 1 := by
    rw [hu, inv_pow, hw, Units.pow_ofPowEqOne, inv_one]
  have huqm : u ^ (q ^ m) = 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [pow_succ', pow_mul, huq, one_pow]
  let A : Equiv.Perm (ZMod p) := Equiv.addRight 1
  let B : Equiv.Perm (ZMod p) := Units.mulRight u
  let f : Fin 2 → Equiv.Perm (ZMod p) := ![A, B]
  have hf : ∀ g ∈ rels p q m r, FreeGroup.lift f g = 1 := by
    intro g hg
    simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · rw [map_pow, FreeGroup.lift_apply_of]
      ext x
      change (A ^ p) x = x
      rw [p109_addRight_pow, ZMod.natCast_self, add_zero]
    · rw [map_pow, FreeGroup.lift_apply_of]
      ext x
      change (B ^ (q ^ m)) x = x
      rw [p109_mulRight_pow, huqm, Units.val_one, mul_one]
    · rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow, FreeGroup.lift_apply_of,
        FreeGroup.lift_apply_of]
      change B⁻¹ * A * B * (A ^ r)⁻¹ = 1
      rw [mul_inv_eq_one, mul_assoc, inv_mul_eq_iff_eq_mul]
      ext x
      change x * (u : ZMod p) + 1 = (A ^ r) x * (u : ZMod p)
      rw [p109_addRight_pow, add_mul, hru]
  let φ := PresentedGroup.toGroup hf
  have hcomm : (PresentedGroup.of 0 : PresentedGroup (rels p q m r)) * PresentedGroup.of 1
      = PresentedGroup.of 1 * PresentedGroup.of 0 :=
    (IsCyclic.isMulCommutative).is_comm.comm _ _
  have hAB : A * B = B * A := by
    have h := congrArg φ hcomm
    simp only [φ, map_mul, PresentedGroup.toGroup.of] at h
    exact h
  have h0 := congrArg (fun e : Equiv.Perm (ZMod p) => e 0) hAB
  change (0 : ZMod p) * (u : ZMod p) + 1 = (0 + 1) * (u : ZMod p) at h0
  rw [zero_mul, zero_add, one_mul] at h0
  have hr : ((r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    rw [← h0, mul_one] at hru
    rw [hru, Nat.cast_one]
  apply hr1
  rw [(ZMod.natCast_eq_natCast_iff' r 1 p).mp hr, Nat.mod_eq_of_lt hp.one_lt]
