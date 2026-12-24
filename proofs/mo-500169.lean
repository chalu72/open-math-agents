import OMAStatements.S_mo_500169

import Mathlib

/-!
# MathOverflow 500169: the reflection identity of the Deuring polynomial for every odd prime

Let p = 2m + 1. In ZMod p, C(m+i, i) = (−1)^i C(m, i) for i ≤ m (induction on i, using m + i + 1 = −(m − i)). Hence
C(m,i)² = (−1)^i C(m,i) C(m+i,m), so H_p is the reduction mod p of the shifted Legendre polynomial
P_m = Σ_k (−1)^k C(m,k) C(m+k,m) X^k, and the reflection is its symmetry P_m(x) = (−1)^m P_m(1 − x)
(`Polynomial.shiftedLegendre_eval_symm`).
-/

namespace Mo500169Corrected
open OMA.S_mo_500169 OMA.S_mo_500169

theorem p200_key (p m : ℕ) [Fact p.Prime] (hpm : p = 2 * m + 1) :
    ∀ i : ℕ, i ≤ m →
      (((m + i).choose i : ℕ) : ZMod p) = (-1) ^ i * ((m.choose i : ℕ) : ZMod p) := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
  | succ i ih =>
    intro hi
    have ih' := ih (by omega)
    have h1 : (((m + i + 1 : ℕ) : ZMod p)) * (((m + i).choose i : ℕ) : ZMod p)
        = (((m + i + 1).choose (i + 1) : ℕ) : ZMod p) * ((i + 1 : ℕ) : ZMod p) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.add_one_mul_choose_eq (m + i) i]
    have h2 : ((m.choose (i + 1) : ℕ) : ZMod p) * ((i + 1 : ℕ) : ZMod p)
        = ((m.choose i : ℕ) : ZMod p) * ((m - i : ℕ) : ZMod p) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_succ_right_eq m i]
    have hne : ((i + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have := Nat.le_of_dvd (by omega) h0
      omega
    have h3 : ((m + i + 1 : ℕ) : ZMod p) = -((m - i : ℕ) : ZMod p) := by
      rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      have h4 : m + i + 1 + (m - i) = p := by omega
      rw [h4]
    apply mul_right_cancel₀ hne
    rw [show m + (i + 1) = m + i + 1 from rfl, ← h1, h3, ih', mul_assoc ((-1) ^ (i + 1)), h2,
      pow_succ]
    ring

theorem p200_H_eq (p m : ℕ) [Fact p.Prime] (hpm : p = 2 * m + 1) (t : ZMod p) :
    H p t = Polynomial.aeval t (Polynomial.shiftedLegendre m) := by
  have hm : (p - 1) / 2 = m := by omega
  unfold H
  rw [hm, Polynomial.shiftedLegendre, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ m := by
    have := Finset.mem_range.mp hi
    omega
  have hk := p200_key p m hpm i hi'
  rw [← Nat.choose_symm_add] at hk
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, eq_intCast]
  rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
    Int.cast_natCast]
  rw [hk]
  have hsq : ((-1 : ZMod p) ^ i) * ((-1 : ZMod p) ^ i) = 1 := by
    rw [← mul_pow]
    simp only [mul_neg, mul_one, neg_neg, one_pow]
  linear_combination (-(((m.choose i : ℕ) : ZMod p) ^ 2 * t ^ i)) * hsq

end Mo500169Corrected

open OMA.S_mo_500169 Mo500169Corrected OMA.S_mo_500169 in
theorem OMA.solution : type_of% @OMA.S_mo_500169.main := by
  intro p hp hp2 t
  have hfact : Fact p.Prime := Fact.mk hp
  obtain ⟨m, hpm⟩ := (Nat.Prime.eq_two_or_odd' hp).resolve_left hp2
  have hm : (p - 1) / 2 = m := by omega
  rw [p200_H_eq p m hpm t, p200_H_eq p m hpm (1 - t), hm]
  exact Polynomial.shiftedLegendre_eval_symm m t
