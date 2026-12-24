import OMAStatements.S_oeis_a221701

import Mathlib

/-!
# OEIS A221701: Mathar's recurrence with the terms indexed from 0 holds for all n ≥ 3

For j ≥ 0 the entry's formula gives a(j + 2) = A(j)·C(2j+2, j+1) + 2^(2j+3) with
A(j) = (j+1) − 8(j+1)(2j+3)/((j+2)(j+3)(j+4)). With n = k + 3 the four terms of the recurrence are a(k+5), a(k+4),
a(k+3), a(k+2); by (m+1)·C(2m+2, m+1) = 2(2m+1)·C(2m, m) their binomial parts are rational multiples of the single
central binomial C(2k+2, k+1), and the multiplier of that binomial vanishes identically. The powers of two
contribute 2^(2k+3)·(64·P0 + 16·P1 + 4·P2 + P3), where P0, …, P3 are the four coefficient polynomials, and this
combination is identically zero.
-/

namespace OeisA221701Corrected
open OMA.S_oeis_a221701

theorem a221701_cb (m : ℕ) :
    ((m : ℚ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℚ)
      = 2 * (2 * (m : ℚ) + 1) * ((2 * m).choose m : ℚ) := by
  have h : (m + 1) * (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m :=
    Nat.succ_mul_centralBinom_succ m
  exact_mod_cast h

theorem a221701_choose (j : ℕ) :
    ((2 * (j + 2)).choose j : ℚ) * (((j : ℚ) + 3) * ((j : ℚ) + 4))
      = ((2 * (j + 1)).choose (j + 1) : ℚ) * (2 * (2 * (j : ℚ) + 3) * ((j : ℚ) + 1)) := by
  have h1 : (2 * (j + 2)).choose (j + 1) * (j + 1) = (2 * (j + 2)).choose j * (2 * (j + 2) - j) :=
    Nat.choose_succ_right_eq (2 * (j + 2)) j
  have h2 : (2 * (j + 2)).choose (j + 2) * (j + 2)
      = (2 * (j + 2)).choose (j + 1) * (2 * (j + 2) - (j + 1)) :=
    Nat.choose_succ_right_eq (2 * (j + 2)) (j + 1)
  have e1 : 2 * (j + 2) - j = j + 4 := by omega
  have e2 : 2 * (j + 2) - (j + 1) = j + 3 := by omega
  rw [e1] at h1
  rw [e2] at h2
  have h1' : ((2 * (j + 2)).choose (j + 1) : ℚ) * ((j : ℚ) + 1)
      = ((2 * (j + 2)).choose j : ℚ) * ((j : ℚ) + 4) := by exact_mod_cast h1
  have h2' : ((2 * (j + 2)).choose (j + 2) : ℚ) * ((j : ℚ) + 2)
      = ((2 * (j + 2)).choose (j + 1) : ℚ) * ((j : ℚ) + 3) := by exact_mod_cast h2
  have h3 : (j + 2) * (2 * (j + 2)).choose (j + 2)
      = 2 * (2 * (j + 1) + 1) * (2 * (j + 1)).choose (j + 1) :=
    Nat.succ_mul_centralBinom_succ (j + 1)
  have h3' : ((j : ℚ) + 2) * ((2 * (j + 2)).choose (j + 2) : ℚ)
      = 2 * (2 * ((j : ℚ) + 1) + 1) * ((2 * (j + 1)).choose (j + 1) : ℚ) := by exact_mod_cast h3
  linear_combination (-((j : ℚ) + 3)) * h1' - ((j : ℚ) + 1) * h2' + ((j : ℚ) + 1) * h3'

theorem a221701_closed (m j : ℕ) (hm : m = j + 2) :
    a m = ((j : ℚ) + 1 - 8 * ((j : ℚ) + 1) * (2 * (j : ℚ) + 3) / (((j : ℚ) + 2) * ((j : ℚ) + 3) * ((j : ℚ) + 4)))
        * ((2 * (j + 1)).choose (j + 1) : ℚ) + 2 ^ (2 * j + 3) := by
  subst hm
  have hX := a221701_choose j
  have hX' : ((2 * (j + 2)).choose j : ℚ)
      = ((2 * (j + 1)).choose (j + 1) : ℚ) * (2 * (2 * (j : ℚ) + 3) * ((j : ℚ) + 1))
        / (((j : ℚ) + 3) * ((j : ℚ) + 4)) := by
    rw [eq_div_iff (by positivity)]
    exact hX
  have e1 : 2 * (j + 2) - 2 = 2 * (j + 1) := by omega
  have e2 : j + 2 - 1 = j + 1 := by omega
  have e3 : j + 2 - 2 = j := by omega
  have e4 : 2 * (j + 2) - 1 = 2 * j + 3 := by omega
  unfold a f
  rw [e1, e2, e3, e4, hX']
  simp only [Nat.cast_add, Nat.cast_ofNat]
  field_simp
  ring

theorem a221701_alg (t x1 x2 x3 x4 p : ℚ) (ht : 0 ≤ t)
    (r1 : (t + 2) * x2 = 2 * (2 * t + 3) * x1)
    (r2 : (t + 3) * x3 = 2 * (2 * t + 5) * x2)
    (r3 : (t + 4) * x4 = 2 * (2 * t + 7) * x3) :
    ((t + 3) + 4) * (127 * (t + 3) ^ 2 - 82004 * (t + 3) + 181245)
        * (((t + 3) + 1 - 8 * ((t + 3) + 1) * (2 * (t + 3) + 3) / (((t + 3) + 2) * ((t + 3) + 3) * ((t + 3) + 4)))
          * x4 + 64 * p)
      + (127 * (t + 3) ^ 3 + 983454 * (t + 3) ^ 2 + 469493 * (t + 3) - 5725578)
        * (((t + 2) + 1 - 8 * ((t + 2) + 1) * (2 * (t + 2) + 3) / (((t + 2) + 2) * ((t + 2) + 3) * ((t + 2) + 4)))
          * x3 + 16 * p)
      + 2 * (-3556 * (t + 3) ^ 3 - 1976261 * (t + 3) ^ 2 + 1650923 * (t + 3) + 5023392)
        * (((t + 1) + 1 - 8 * ((t + 1) + 1) * (2 * (t + 1) + 3) / (((t + 1) + 2) * ((t + 1) + 3) * ((t + 1) + 4)))
          * x2 + 4 * p)
      + 8 * (2 * (t + 3) - 3) * (1143 * (t + 3) ^ 2 + 332375 * (t + 3) - 209308)
        * ((t + 1 - 8 * (t + 1) * (2 * t + 3) / ((t + 2) * (t + 3) * (t + 4)))
          * x1 + p)
      = 0 := by
  have h2 : t + 2 ≠ 0 := by positivity
  have h3 : t + 3 ≠ 0 := by positivity
  have h4 : t + 4 ≠ 0 := by positivity
  have e2 : x2 = 2 * (2 * t + 3) * x1 / (t + 2) := by
    rw [eq_div_iff h2]
    linear_combination r1
  have e3 : x3 = 2 * (2 * t + 5) * x2 / (t + 3) := by
    rw [eq_div_iff h3]
    linear_combination r2
  have e4 : x4 = 2 * (2 * t + 7) * x3 / (t + 4) := by
    rw [eq_div_iff h4]
    linear_combination r3
  rw [e4, e3, e2]
  field_simp
  ring

end OeisA221701Corrected

open OMA.S_oeis_a221701 OeisA221701Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a221701.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [a221701_closed (k + 3 + 2) (k + 1 + 1 + 1) (by omega),
    a221701_closed (k + 3 + 1) (k + 1 + 1) (by omega),
    a221701_closed (k + 3) (k + 1) (by omega),
    a221701_closed (k + 3 - 1) k (by omega)]
  have r1 := a221701_cb (k + 1)
  have r2 := a221701_cb (k + 1 + 1)
  have r3 := a221701_cb (k + 1 + 1 + 1)
  simp only [Nat.cast_add, Nat.cast_one] at r1 r2 r3
  have key := a221701_alg (k : ℚ) ((2 * (k + 1)).choose (k + 1) : ℚ)
    ((2 * (k + 1 + 1)).choose (k + 1 + 1) : ℚ)
    ((2 * (k + 1 + 1 + 1)).choose (k + 1 + 1 + 1) : ℚ)
    ((2 * (k + 1 + 1 + 1 + 1)).choose (k + 1 + 1 + 1 + 1) : ℚ)
    ((2 : ℚ) ^ (2 * k + 3)) (Nat.cast_nonneg k) (by linear_combination r1)
    (by linear_combination r2) (by linear_combination r3)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  linear_combination key
