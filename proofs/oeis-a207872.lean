import OMAStatements.S_oeis_a207872

import Mathlib

/-!
# OEIS A207872 / A207873: the numerator of the Zeckendorf polynomial at 1/2 is the reversed binary word

For digits c_0, ..., c_k with c_k = 1 the value at 1/2 is (reversed binary word) / 2^k, and the word is odd.
-/

namespace OeisA207872Corrected
open OMA.S_oeis_a207872

theorem p122_fold (bs : List Bool) : ∀ acc : ℕ,
    bs.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) acc =
      acc * 2 ^ bs.length + bs.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) 0 := by
  induction bs with
  | nil => intro acc; simp only [List.foldl_nil, List.length_nil, pow_zero, mul_one, add_zero]
  | cons b bs ih =>
    intro acc
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (2 * acc + if b then 1 else 0), ih (2 * 0 + if b then 1 else 0)]
    rw [pow_succ]
    ring

theorem p122_cons (b : Bool) (bs : List Bool) :
    reversedBinary (b :: bs) = (if b then 1 else 0) * 2 ^ bs.length + reversedBinary bs := by
  unfold reversedBinary
  rw [List.foldl_cons, p122_fold]
  simp only [Nat.mul_zero, Nat.zero_add]

theorem p122_half (bs : List Bool) :
    atHalf bs * 2 ^ bs.length = 2 * (reversedBinary bs : ℚ) := by
  induction bs with
  | nil => simp only [atHalf, reversedBinary, List.foldl_nil, Nat.cast_zero, zero_mul, mul_zero]
  | cons b bs ih =>
    rw [p122_cons, atHalf, List.length_cons, pow_succ]
    push_cast
    linear_combination ih

theorem p122_odd (init : List Bool) :
    reversedBinary (init ++ [true]) = 2 * reversedBinary init + 1 := by
  unfold reversedBinary
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, if_true]

end OeisA207872Corrected

open OMA.S_oeis_a207872 OeisA207872Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a207872.main := by
  intro n _ bs hl _ _
  obtain ⟨init, rfl⟩ := List.getLast?_eq_some_iff.mp hl
  have hq : atHalf (init ++ [true]) =
      ((reversedBinary (init ++ [true]) : ℤ) : ℚ) / ((2 ^ init.length : ℤ) : ℚ) := by
    have h := p122_half (init ++ [true])
    rw [List.length_append, List.length_singleton, pow_succ] at h
    have hp : (0 : ℚ) < 2 ^ init.length := by positivity
    push_cast
    rw [eq_div_iff hp.ne']
    linear_combination h / 2
  rw [hq, Rat.num_div_eq_of_coprime (by positivity)]
  rw [Int.natAbs_natCast, Int.natAbs_pow]
  apply Nat.Coprime.pow_right
  rw [p122_odd]
  exact Nat.coprime_two_right.mpr ⟨reversedBinary init, rfl⟩
