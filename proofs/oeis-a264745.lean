import OMAStatements.S_oeis_a264745

import Mathlib

/-!
# OEIS A264745: the g.f. of row n, x*(F(2^(n-1)+1) - F(2^(n-1)-1) x)/(1 - L(2^n) x + x^2)

Consecutive entries of row n are Fibonacci numbers whose indices differ by `e = 2^n`.
* `shift1`, `shift2`: `F(m + e)` and `F(m + e + 1)` in terms of `F(m)`, `F(m + 1)` (`Nat.fib_add`).
* `cassini`: `F(d) F(d + 2) - F(d + 1)^2 = (-1)^(d + 1)`.
* `rec3`: for even `e`, `F(m + 2e) = (F(e - 1) + F(e + 1)) F(m + e) - F(m)`.
* `lucas`: `A001566 k = F(2^(k+1) - 1) + F(2^(k+1) + 1)`, by `L(2e) = L(e)^2 - 2` for even `e`.
* `row_rec`, `row_one`: the recurrence along a row and its second entry; the g.f. follows by
  comparing coefficients.
-/

namespace A264745Corrected
open OMA.S_oeis_a264745


lemma shift1 (m d : ℕ) :
    (Nat.fib (m + (d + 1)) : ℤ) = Nat.fib d * Nat.fib m + Nat.fib (d + 1) * Nat.fib (m + 1) := by
  have h := Nat.fib_add m d
  have e : m + (d + 1) = m + d + 1 := by ring
  rw [e, h]
  push_cast
  ring

lemma shift2 (m d : ℕ) :
    (Nat.fib (m + (d + 1) + 1) : ℤ) =
      Nat.fib (d + 1) * Nat.fib m + Nat.fib (d + 2) * Nat.fib (m + 1) := by
  have h := Nat.fib_add m (d + 1)
  rw [h]
  push_cast
  ring

lemma fib_step (d : ℕ) : (Nat.fib (d + 2) : ℤ) = Nat.fib d + Nat.fib (d + 1) := by
  rw [Nat.fib_add_two]
  push_cast
  rfl

/-- Cassini's identity. -/
lemma cassini (d : ℕ) :
    (Nat.fib d : ℤ) * Nat.fib (d + 2) - (Nat.fib (d + 1) : ℤ) ^ 2 = (-1) ^ (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : (Nat.fib (d + 1 + 2) : ℤ) = Nat.fib (d + 1) + Nat.fib (d + 2) := fib_step (d + 1)
    have h2 := fib_step d
    have hp : (-1 : ℤ) ^ (d + 1 + 1) = -(-1) ^ (d + 1) := by
      rw [pow_succ]
      ring
    have e : (Nat.fib (d + 1 + 1) : ℤ) = Nat.fib (d + 2) := rfl
    rw [hp, h1, e]
    linear_combination (-1 : ℤ) * ih - (Nat.fib (d + 2) : ℤ) * h2

lemma cassini_odd (d : ℕ) (hd : Odd d) :
    (Nat.fib d : ℤ) * Nat.fib (d + 2) - (Nat.fib (d + 1) : ℤ) ^ 2 = 1 := by
  have h := cassini d
  have hpow : (-1 : ℤ) ^ (d + 1) = 1 := by
    obtain ⟨t, rfl⟩ := hd
    exact Even.neg_one_pow ⟨t + 1, by ring⟩
  rw [hpow] at h
  exact h

/-- For even `e = d + 1`: `F(m + 2e) = L(e) F(m + e) - F(m)`, with `L(e) = F(e-1) + F(e+1)`. -/
lemma rec3 (m d : ℕ) (hd : Odd d) :
    (Nat.fib (m + (d + 1) + (d + 1)) : ℤ) =
      (Nat.fib d + Nat.fib (d + 2)) * Nat.fib (m + (d + 1)) - Nat.fib m := by
  have h1 := shift1 (m + (d + 1)) d
  have h2 := shift1 m d
  have h3 := shift2 m d
  have h4 := cassini_odd d hd
  linear_combination h1 + (Nat.fib (d + 1) : ℤ) * h3 - (Nat.fib (d + 2) : ℤ) * h2 -
    (Nat.fib m : ℤ) * h4

/-- `2^(k+1) = d + 1` with `d` odd. -/
lemma pow_pred (k : ℕ) : ∃ d, 2 ^ (k + 1) = d + 1 ∧ Odd d := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  exact ⟨2 ^ (k + 1) - 1, by omega, ⟨2 ^ k - 1, by omega⟩⟩

/-- `A001566 k` is the Lucas number `L(2^(k+1)) = F(2^(k+1) - 1) + F(2^(k+1) + 1)`. -/
lemma lucas (k : ℕ) : ∀ d, 2 ^ (k + 1) = d + 1 →
    A001566 k = (Nat.fib d : ℤ) + Nat.fib (d + 2) := by
  induction k with
  | zero =>
    intro d hd
    have : d = 1 := by simpa using hd.symm
    subst this
    show (3 : ℤ) = _
    norm_num [Nat.fib_add_two]
  | succ k ih =>
    intro d' hd'
    obtain ⟨d, hd, hodd⟩ := pow_pred k
    have h2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    have e : d' = d + (d + 1) := by omega
    subst e
    have s1 : (Nat.fib (d + (d + 1)) : ℤ) = Nat.fib d * Nat.fib d + Nat.fib (d + 1) * Nat.fib (d + 1) :=
      shift1 d d
    have s2 : (Nat.fib (d + (d + 1) + 2) : ℤ) =
        Nat.fib (d + 1) * Nat.fib (d + 1) + Nat.fib (d + 2) * Nat.fib (d + 2) := by
      have h := shift2 (d + 1) d
      have e : d + 1 + (d + 1) + 1 = d + (d + 1) + 2 := by ring
      rw [e] at h
      exact h
    have h4 := cassini_odd d hodd
    show A001566 k ^ 2 - 2 = _
    rw [ih d hd, s1, s2]
    linear_combination 2 * h4

/-- The recurrence along a row. -/
lemma row_rec (k j : ℕ) :
    (Nat.fib (2 ^ k * (2 * (j + 1 + 1) + 1) + 1) : ℤ) =
      A001566 k * Nat.fib (2 ^ k * (2 * (j + 1) + 1) + 1) - Nat.fib (2 ^ k * (2 * j + 1) + 1) := by
  obtain ⟨d, hd, hodd⟩ := pow_pred k
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have E : ∀ i, 2 ^ k * (2 * (i + 1) + 1) + 1 = (2 ^ k * (2 * i + 1) + 1) + (d + 1) := by
    intro i
    have e : 2 ^ k * (2 * (i + 1) + 1) = 2 ^ k * (2 * i + 1) + 2 * 2 ^ k := by ring
    omega
  rw [E (j + 1), E j, lucas k d hd]
  exact rec3 _ d hodd

/-- The second entry of a row. -/
lemma row_one (k : ℕ) :
    (Nat.fib (2 ^ k * 3 + 1) : ℤ) = A001566 k * Nat.fib (2 ^ k + 1) - Nat.fib (2 ^ k - 1) := by
  rcases k with _ | k
  · show ((Nat.fib 4 : ℕ) : ℤ) = 3 * (Nat.fib 2 : ℕ) - (Nat.fib 0 : ℕ)
    norm_num [Nat.fib_add_two]
  · obtain ⟨d0, hd0, hodd0⟩ := pow_pred k
    obtain ⟨d, hd, hodd⟩ := pow_pred (k + 1)
    have h2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    have ed : d = d0 + (d0 + 1) := by omega
    subst ed
    have i1 : 2 ^ (k + 1) * 3 + 1 = (d0 + 2) + (d0 + (d0 + 1) + 1) := by omega
    have i2 : 2 ^ (k + 1) + 1 = d0 + 2 := by omega
    have i3 : 2 ^ (k + 1) - 1 = d0 := by omega
    have g1 : (Nat.fib ((d0 + 2) + (d0 + (d0 + 1) + 1)) : ℤ) =
        Nat.fib (d0 + (d0 + 1)) * Nat.fib (d0 + 2) +
          Nat.fib (d0 + (d0 + 1) + 1) * Nat.fib (d0 + 3) := shift1 (d0 + 2) (d0 + (d0 + 1))
    have g3 : (Nat.fib (d0 + (d0 + 1) + 1) : ℤ) =
        Nat.fib d0 * Nat.fib (d0 + 1) + Nat.fib (d0 + 1) * Nat.fib (d0 + 2) := by
      have h := shift1 (d0 + 1) d0
      have e : d0 + 1 + (d0 + 1) = d0 + (d0 + 1) + 1 := by ring
      rw [e] at h
      exact h
    have g4 : (Nat.fib (d0 + 3) : ℤ) = Nat.fib (d0 + 1) + Nat.fib (d0 + 2) := fib_step (d0 + 1)
    have g5 := lucas (k + 1) (d0 + (d0 + 1)) hd
    have g6 : (Nat.fib (d0 + (d0 + 1) + 2) : ℤ) =
        Nat.fib (d0 + 1) * Nat.fib (d0 + 1) + Nat.fib (d0 + 2) * Nat.fib (d0 + 2) := by
      have h := shift2 (d0 + 1) d0
      have e : d0 + 1 + (d0 + 1) + 1 = d0 + (d0 + 1) + 2 := by ring
      rw [e] at h
      exact h
    have hc := fib_step d0
    have h4 := cassini_odd d0 hodd0
    rw [i1, i2, i3]
    linear_combination g1 - (Nat.fib (d0 + 2) : ℤ) * g5 + (Nat.fib (d0 + 3) : ℤ) * g3 +
      ((Nat.fib d0 : ℤ) * Nat.fib (d0 + 1) + (Nat.fib (d0 + 1) : ℤ) * Nat.fib (d0 + 2)) * g4 -
      (Nat.fib (d0 + 2) : ℤ) * g6 + (-(Nat.fib d0 : ℤ)) * h4 -
      (Nat.fib (d0 + 2) : ℤ) * ((Nat.fib (d0 + 2) : ℤ) + Nat.fib d0) * hc

lemma A_eq (k j : ℕ) : A (k + 1) (j + 1) = Nat.fib (2 ^ k * (2 * j + 1) + 1) := by
  unfold A
  rw [Nat.add_sub_cancel, show 2 * (j + 1) - 1 = 2 * j + 1 by omega]

end A264745Corrected

open OMA.S_oeis_a264745 A264745Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a264745.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, A_eq]
  rw [mul_assoc]
  congr 1
  rw [mul_add, mul_sub, mul_one, mul_left_comm]
  ext m
  rcases m with _ | _ | j
  · simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_mul_X, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_C,
      PowerSeries.coeff_X]
    simp
  · have h := row_one k
    have hq : ((Nat.fib (2 ^ k * 3 + 1) : ℕ) : ℚ) =
        (A001566 k : ℚ) * (Nat.fib (2 ^ k + 1) : ℕ) - (Nat.fib (2 ^ k - 1) : ℕ) := by
      exact_mod_cast h
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_C]
    simp
    linarith
  · have h := row_rec k j
    have hq : ((Nat.fib (2 ^ k * (2 * (j + 1 + 1) + 1) + 1) : ℕ) : ℚ) =
        (A001566 k : ℚ) * (Nat.fib (2 ^ k * (2 * (j + 1) + 1) + 1) : ℕ) -
          (Nat.fib (2 ^ k * (2 * j + 1) + 1) : ℕ) := by
      exact_mod_cast h
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_C]
    simp
    linarith

