import OMAStatements.S_oeis_a337390

import Mathlib

/-!
# A337390: Bala's conjecture and the formula for a(n)^2

Coefficient form: with U = X/(1−X)², F = (1−X)²(1+2U)(1+4U), and [X^n](1−X)^(2n) U^i = [X^n] X^i W with W = Σ (−1)^i C(2i,i) X^i;
so [X^n] F^n = [X^n] (1+2X)^n (1+4X)^n W, and the coefficients of (1+4X)^n W are explicit products, which gives a(n).
Double sum: expand (1+X²)^n (1+X)^(2n) (1−X)^(−2n) coefficientwise. Square: s(m) = Σ C(m,2k) C(2k,k) 2^(−k) satisfies a
three-term recurrence, so s² satisfies one of order 3; the alternating sum t(m) satisfies the same one (telescoping
certificate); equal initial values give s² = t, and a(n) = 2^n s(2n).
-/

namespace OeisA337390Corrected
open OMA.S_oeis_a337390 PowerSeries

-- MODULE 1: binomial relations over Q without case distinctions; recurrence of s
theorem p517_chooseQ (n J : ℕ) :
    (n.choose J : ℚ) * ((n : ℚ) + 1) = ((n + 1).choose J : ℚ) * ((n : ℚ) + 1 - J) := by
  rcases Nat.lt_or_ge (n + 1) J with h | h
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : n < J)]
    simp only [Nat.cast_zero, zero_mul]
  · have h1 := Nat.choose_mul_succ_eq n J
    have h2 : ((n + 1 - J : ℕ) : ℚ) = (n : ℚ) + 1 - J := by
      rw [Nat.cast_sub h]; push_cast; ring
    rw [← h2]
    exact_mod_cast h1

theorem p517_chooseUp (n J : ℕ) :
    ((n + 2).choose (J + 2) : ℚ) * ((J : ℚ) + 2) * ((J : ℚ) + 1) =
      ((n : ℚ) + 2) * ((n : ℚ) + 1) * (n.choose J : ℚ) := by
  have h1 : (n + 2) * (n + 1).choose (J + 1) = (n + 2).choose (J + 2) * (J + 2) :=
    Nat.add_one_mul_choose_eq (n + 1) (J + 1)
  have h2 : (n + 1) * n.choose J = (n + 1).choose (J + 1) * (J + 1) := Nat.add_one_mul_choose_eq n J
  have h1' : ((n : ℚ) + 2) * ((n + 1).choose (J + 1) : ℚ) = ((n + 2).choose (J + 2) : ℚ) * ((J : ℚ) + 2) := by
    exact_mod_cast h1
  have h2' : ((n : ℚ) + 1) * (n.choose J : ℚ) = ((n + 1).choose (J + 1) : ℚ) * ((J : ℚ) + 1) := by
    exact_mod_cast h2
  linear_combination (-((J : ℚ) + 1)) * h1' - ((n : ℚ) + 2) * h2'

theorem p517_central (k : ℕ) :
    ((2 * k + 2).choose (k + 1) : ℚ) * ((k : ℚ) + 1) = 2 * (2 * (k : ℚ) + 1) * ((2 * k).choose k : ℚ) := by
  have h := Nat.succ_mul_centralBinom_succ k
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  rw [show 2 * (k + 1) = 2 * k + 2 from by ring] at h
  have h' : ((k : ℚ) + 1) * ((2 * k + 2).choose (k + 1) : ℚ) = 2 * (2 * (k : ℚ) + 1) * ((2 * k).choose k : ℚ) := by
    exact_mod_cast h
  linear_combination h'

def p517_sterm (m k : ℕ) : ℚ := (m.choose (2 * k) : ℚ) * ((2 * k).choose k : ℚ) * (1 / 2) ^ k

def p517_s (m : ℕ) : ℚ := ∑ k ∈ Finset.range (m + 1), p517_sterm m k

theorem p517_sterm_zero (m k : ℕ) (h : m < 2 * k) : p517_sterm m k = 0 := by
  unfold p517_sterm
  rw [Nat.choose_eq_zero_of_lt h]
  simp only [Nat.cast_zero, zero_mul]

theorem p517_s_ext (m K : ℕ) (h : m + 1 ≤ K) : p517_s m = ∑ k ∈ Finset.range K, p517_sterm m k := by
  unfold p517_s
  refine Finset.sum_subset (Finset.range_subset_range.2 h) ?_
  intro x _ hx
  rw [Finset.mem_range] at hx
  exact p517_sterm_zero m x (by omega)

theorem p517_s_ext' (m K : ℕ) (h : m < 2 * K) (h' : K ≤ m + 1) :
    p517_s m = ∑ k ∈ Finset.range K, p517_sterm m k := by
  unfold p517_s
  refine (Finset.sum_subset (Finset.range_subset_range.2 h') ?_).symm
  intro x _ hx
  rw [Finset.mem_range] at hx
  exact p517_sterm_zero m x (by omega)

theorem p517_H_alg (m k A0 A1 A2 B c c' : ℚ) (hm1 : m + 1 ≠ 0) (hm2 : m + 2 ≠ 0) (hk : k + 1 ≠ 0)
    (hJ1 : 2 * k + 1 ≠ 0) (hJ2 : 2 * k + 2 ≠ 0)
    (h1 : A1 * (m + 2) = A2 * (m + 2 - 2 * k)) (h0 : A0 * (m + 1) = A1 * (m + 1 - 2 * k))
    (hB : B * (2 * k + 2) * (2 * k + 1) = (m + 2) * (m + 1) * A0) (hc : c' * (k + 1) = 2 * (2 * k + 1) * c) :
    ((m + 2) * A2 - (2 * m + 3) * A1 - (m + 1) * A0) * c =
      (-4 * (k + 1) ^ 2 * c' * (1 / 2) * B / (m + 2)) - (-4 * k ^ 2 * c * A2 / (m + 2)) := by
  have e1 : A1 = A2 * (m + 2 - 2 * k) / (m + 2) := eq_div_of_mul_eq hm2 h1
  have e0 : A0 = A1 * (m + 1 - 2 * k) / (m + 1) := eq_div_of_mul_eq hm1 h0
  have eB : B = (m + 2) * (m + 1) * A0 / ((2 * k + 2) * (2 * k + 1)) :=
    eq_div_of_mul_eq (mul_ne_zero hJ2 hJ1) (by rw [← mul_assoc]; exact hB)
  have ec : c' = 2 * (2 * k + 1) * c / (k + 1) := eq_div_of_mul_eq hk hc
  rw [eB, ec, e0, e1]
  field_simp
  ring

def p517_H (m k : ℕ) : ℚ :=
  -4 * (k : ℚ) ^ 2 * ((2 * k).choose k : ℚ) * ((m + 2).choose (2 * k) : ℚ) / ((m : ℚ) + 2) * (1 / 2) ^ k

theorem p517_H_step (m k : ℕ) :
    ((m : ℚ) + 2) * p517_sterm (m + 2) k - (2 * (m : ℚ) + 3) * p517_sterm (m + 1) k
      - ((m : ℚ) + 1) * p517_sterm m k = p517_H m (k + 1) - p517_H m k := by
  have h1 : ((m + 1).choose (2 * k) : ℚ) * ((m : ℚ) + 2) = ((m + 2).choose (2 * k) : ℚ) * ((m : ℚ) + 2 - 2 * k) := by
    have h := p517_chooseQ (m + 1) (2 * k)
    rw [show m + 1 + 1 = m + 2 from rfl] at h
    push_cast at h
    linear_combination h
  have h0 : (m.choose (2 * k) : ℚ) * ((m : ℚ) + 1) = ((m + 1).choose (2 * k) : ℚ) * ((m : ℚ) + 1 - 2 * k) := by
    have h := p517_chooseQ m (2 * k)
    push_cast at h
    linear_combination h
  have hB : ((m + 2).choose (2 * k + 2) : ℚ) * (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1) =
      ((m : ℚ) + 2) * ((m : ℚ) + 1) * (m.choose (2 * k) : ℚ) := by
    have h := p517_chooseUp m (2 * k)
    push_cast at h
    linear_combination h
  have hc := p517_central k
  have key := p517_H_alg (m : ℚ) (k : ℚ) (m.choose (2 * k) : ℚ) ((m + 1).choose (2 * k) : ℚ)
    ((m + 2).choose (2 * k) : ℚ) ((m + 2).choose (2 * k + 2) : ℚ) ((2 * k).choose k : ℚ)
    ((2 * k + 2).choose (k + 1) : ℚ) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) h1 h0 hB hc
  unfold p517_H p517_sterm
  rw [show 2 * (k + 1) = 2 * k + 2 from by ring, pow_succ]
  push_cast
  linear_combination ((1 : ℚ) / 2) ^ k * key

theorem p517_s_rec (m : ℕ) :
    ((m : ℚ) + 2) * p517_s (m + 2) = (2 * (m : ℚ) + 3) * p517_s (m + 1) + ((m : ℚ) + 1) * p517_s m := by
  have key : ((m : ℚ) + 2) * p517_s (m + 2) - (2 * (m : ℚ) + 3) * p517_s (m + 1) - ((m : ℚ) + 1) * p517_s m = 0 := by
    rw [p517_s_ext (m + 2) (m + 3) le_rfl, p517_s_ext (m + 1) (m + 3) (by omega),
      p517_s_ext m (m + 3) (by omega), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl (fun k _ => p517_H_step m k), Finset.sum_range_sub]
    unfold p517_H
    rw [Nat.choose_eq_zero_of_lt (by omega : m + 2 < 2 * (m + 3))]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
  linear_combination key

-- MODULE 2: recurrence of t (certificate G)
def p517_f (m k : ℕ) : ℚ :=
  (-1) ^ m * ((m + k).choose (2 * k) : ℚ) * ((2 * k).choose k : ℚ) ^ 2 * (-1 / 2) ^ k

def p517_t (m : ℕ) : ℚ := ∑ k ∈ Finset.range (m + 1), p517_f m k

theorem p517_f_zero (m k : ℕ) (h : m < k) : p517_f m k = 0 := by
  unfold p517_f
  rw [Nat.choose_eq_zero_of_lt (by omega : m + k < 2 * k)]
  simp only [Nat.cast_zero, mul_zero, zero_mul]

theorem p517_t_ext (m K : ℕ) (h : m + 1 ≤ K) : p517_t m = ∑ k ∈ Finset.range K, p517_f m k := by
  unfold p517_t
  refine Finset.sum_subset (Finset.range_subset_range.2 h) ?_
  intro x _ hx
  rw [Finset.mem_range] at hx
  exact p517_f_zero m x (by omega)

theorem p517_G_alg (m k A0 A1 A2 A3 B c c' : ℚ) (hn1 : m + k + 1 ≠ 0) (hn2 : m + k + 2 ≠ 0)
    (hn3 : m + k + 3 ≠ 0) (hn4 : m + k + 4 ≠ 0) (hk : k + 1 ≠ 0)
    (hJ1 : 2 * k + 1 ≠ 0) (hJ2 : 2 * k + 2 ≠ 0)
    (h2 : A2 * (m + k + 3) = A3 * (m + k + 3 - 2 * k)) (h1 : A1 * (m + k + 2) = A2 * (m + k + 2 - 2 * k))
    (h0 : A0 * (m + k + 1) = A1 * (m + k + 1 - 2 * k))
    (hB : B * (2 * k + 2) * (2 * k + 1) = (m + k + 4) * (m + k + 3) * A2)
    (hc : c' * (k + 1) = 2 * (2 * k + 1) * c) :
    (m + 3) ^ 2 * (2 * m + 3) * (-(A3 * c ^ 2)) + (-((2 * m + 5) * (5 * m ^ 2 + 20 * m + 19))) * (A2 * c ^ 2)
      + (-((2 * m + 3) * (5 * m ^ 2 + 20 * m + 19))) * (-(A1 * c ^ 2)) + (2 * m + 5) * (m + 1) ^ 2 * (A0 * c ^ 2) =
      (-1 / 2) * (4 * (m + 2) * (2 * m + 3) * (2 * m + 5) * (k + 1) ^ 3 * c' ^ 2 * B
          / ((m + k + 2) * (m + k + 3) * (m + k + 4)))
        - 4 * (m + 2) * (2 * m + 3) * (2 * m + 5) * k ^ 3 * c ^ 2 * A3 / ((m + k + 1) * (m + k + 2) * (m + k + 3)) := by
  have e2 : A2 = A3 * (m + k + 3 - 2 * k) / (m + k + 3) := eq_div_of_mul_eq hn3 h2
  have e1 : A1 = A2 * (m + k + 2 - 2 * k) / (m + k + 2) := eq_div_of_mul_eq hn2 h1
  have e0 : A0 = A1 * (m + k + 1 - 2 * k) / (m + k + 1) := eq_div_of_mul_eq hn1 h0
  have eB : B = (m + k + 4) * (m + k + 3) * A2 / ((2 * k + 2) * (2 * k + 1)) :=
    eq_div_of_mul_eq (mul_ne_zero hJ2 hJ1) (by rw [← mul_assoc]; exact hB)
  have ec : c' = 2 * (2 * k + 1) * c / (k + 1) := eq_div_of_mul_eq hk hc
  rw [eB, ec, e0, e1, e2]
  field_simp
  ring

def p517_G (m k : ℕ) : ℚ :=
  (-1) ^ m * (-1 / 2) ^ k * (4 * ((m : ℚ) + 2) * (2 * (m : ℚ) + 3) * (2 * (m : ℚ) + 5) * (k : ℚ) ^ 3
    * ((2 * k).choose k : ℚ) ^ 2 * ((m + k + 3).choose (2 * k) : ℚ)
    / (((m : ℚ) + k + 1) * ((m : ℚ) + k + 2) * ((m : ℚ) + k + 3)))

theorem p517_G_step (m k : ℕ) :
    ((m : ℚ) + 3) ^ 2 * (2 * (m : ℚ) + 3) * p517_f (m + 3) k
      + (-((2 * (m : ℚ) + 5) * (5 * (m : ℚ) ^ 2 + 20 * (m : ℚ) + 19))) * p517_f (m + 2) k
      + (-((2 * (m : ℚ) + 3) * (5 * (m : ℚ) ^ 2 + 20 * (m : ℚ) + 19))) * p517_f (m + 1) k
      + (2 * (m : ℚ) + 5) * ((m : ℚ) + 1) ^ 2 * p517_f m k = p517_G m (k + 1) - p517_G m k := by
  have h2 : ((m + k + 2).choose (2 * k) : ℚ) * ((m : ℚ) + k + 3)
      = ((m + k + 3).choose (2 * k) : ℚ) * ((m : ℚ) + k + 3 - 2 * k) := by
    have h := p517_chooseQ (m + k + 2) (2 * k)
    rw [show m + k + 2 + 1 = m + k + 3 from rfl] at h
    push_cast at h
    linear_combination h
  have h1 : ((m + k + 1).choose (2 * k) : ℚ) * ((m : ℚ) + k + 2)
      = ((m + k + 2).choose (2 * k) : ℚ) * ((m : ℚ) + k + 2 - 2 * k) := by
    have h := p517_chooseQ (m + k + 1) (2 * k)
    rw [show m + k + 1 + 1 = m + k + 2 from rfl] at h
    push_cast at h
    linear_combination h
  have h0 : ((m + k).choose (2 * k) : ℚ) * ((m : ℚ) + k + 1)
      = ((m + k + 1).choose (2 * k) : ℚ) * ((m : ℚ) + k + 1 - 2 * k) := by
    have h := p517_chooseQ (m + k) (2 * k)
    push_cast at h
    linear_combination h
  have hB : ((m + k + 4).choose (2 * k + 2) : ℚ) * (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1) =
      ((m : ℚ) + k + 4) * ((m : ℚ) + k + 3) * ((m + k + 2).choose (2 * k) : ℚ) := by
    have h := p517_chooseUp (m + k + 2) (2 * k)
    rw [show m + k + 2 + 2 = m + k + 4 from rfl] at h
    push_cast at h
    linear_combination h
  have hc := p517_central k
  have key := p517_G_alg (m : ℚ) (k : ℚ) ((m + k).choose (2 * k) : ℚ) ((m + k + 1).choose (2 * k) : ℚ)
    ((m + k + 2).choose (2 * k) : ℚ) ((m + k + 3).choose (2 * k) : ℚ) ((m + k + 4).choose (2 * k + 2) : ℚ)
    ((2 * k).choose k : ℚ) ((2 * k + 2).choose (k + 1) : ℚ) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) h2 h1 h0 hB hc
  unfold p517_G p517_f
  rw [show 2 * (k + 1) = 2 * k + 2 from by ring, show m + (k + 1) + 3 = m + k + 4 from by ring,
    show m + 3 + k = m + k + 3 from by ring, show m + 2 + k = m + k + 2 from by ring,
    show m + 1 + k = m + k + 1 from by ring, pow_succ (-1 / 2 : ℚ) k,
    pow_succ (-1 : ℚ) (m + 2), pow_succ (-1 : ℚ) (m + 1), pow_succ (-1 : ℚ) m]
  push_cast
  linear_combination (-1 : ℚ) ^ m * (-1 / 2 : ℚ) ^ k * key

theorem p517_t_rec (m : ℕ) :
    ((m : ℚ) + 3) ^ 2 * (2 * (m : ℚ) + 3) * p517_t (m + 3)
      + (-((2 * (m : ℚ) + 5) * (5 * (m : ℚ) ^ 2 + 20 * (m : ℚ) + 19))) * p517_t (m + 2)
      + (-((2 * (m : ℚ) + 3) * (5 * (m : ℚ) ^ 2 + 20 * (m : ℚ) + 19))) * p517_t (m + 1)
      + (2 * (m : ℚ) + 5) * ((m : ℚ) + 1) ^ 2 * p517_t m = 0 := by
  rw [p517_t_ext (m + 3) (m + 4) le_rfl, p517_t_ext (m + 2) (m + 4) (by omega),
    p517_t_ext (m + 1) (m + 4) (by omega), p517_t_ext m (m + 4) (by omega),
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl (fun k _ => p517_G_step m k), Finset.sum_range_sub]
  unfold p517_G
  rw [Nat.choose_eq_zero_of_lt (by omega : m + (m + 4) + 3 < 2 * (m + 4))]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]

-- MODULE 3: s^2 = t and the square formula
theorem p517_u_alg (m s0 s1 s2 s3 : ℚ) (hm1 : m + 1 ≠ 0) (hm3 : m + 3 ≠ 0)
    (r1 : (m + 2) * s2 = (2 * m + 3) * s1 + (m + 1) * s0)
    (r2 : (m + 3) * s3 = (2 * m + 5) * s2 + (m + 2) * s1) :
    (m + 3) ^ 2 * (2 * m + 3) * s3 ^ 2 + (-((2 * m + 5) * (5 * m ^ 2 + 20 * m + 19))) * s2 ^ 2
      + (-((2 * m + 3) * (5 * m ^ 2 + 20 * m + 19))) * s1 ^ 2 + (2 * m + 5) * (m + 1) ^ 2 * s0 ^ 2 = 0 := by
  have e0 : s0 = ((m + 2) * s2 - (2 * m + 3) * s1) / (m + 1) :=
    eq_div_of_mul_eq hm1 (by linear_combination -r1)
  have e3 : s3 = ((2 * m + 5) * s2 + (m + 2) * s1) / (m + 3) :=
    eq_div_of_mul_eq hm3 (by linear_combination r2)
  rw [e0, e3]
  field_simp
  ring

theorem p517_base : p517_s 0 ^ 2 = p517_t 0 ∧ p517_s 1 ^ 2 = p517_t 1 ∧ p517_s 2 ^ 2 = p517_t 2 := by
  unfold p517_s p517_t p517_sterm p517_f
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]

theorem p517_s_sq : ∀ m : ℕ, p517_s m ^ 2 = p517_t m
  | 0 => p517_base.1
  | 1 => p517_base.2.1
  | 2 => p517_base.2.2
  | (m + 3) => by
    have h0 := p517_s_sq m
    have h1 := p517_s_sq (m + 1)
    have h2 := p517_s_sq (m + 2)
    have r1 := p517_s_rec m
    have r2 : ((m : ℚ) + 3) * p517_s (m + 3) = (2 * (m : ℚ) + 5) * p517_s (m + 2) + ((m : ℚ) + 2) * p517_s (m + 1) := by
      have h := p517_s_rec (m + 1)
      rw [show m + 1 + 2 = m + 3 from rfl, show m + 1 + 1 = m + 2 from rfl] at h
      push_cast at h
      linear_combination h
    have hu := p517_u_alg (m : ℚ) (p517_s m) (p517_s (m + 1)) (p517_s (m + 2)) (p517_s (m + 3))
      (by positivity) (by positivity) r1 r2
    have ht := p517_t_rec m
    rw [h0, h1, h2] at hu
    have hz : ((m : ℚ) + 3) ^ 2 * (2 * (m : ℚ) + 3) * (p517_s (m + 3) ^ 2 - p517_t (m + 3)) = 0 := by
      linear_combination hu - ht
    have hp : ((m : ℚ) + 3) ^ 2 * (2 * (m : ℚ) + 3) ≠ 0 := by positivity
    exact sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_left hp)

theorem p517_a_s (n : ℕ) : (a n : ℚ) = 2 ^ n * p517_s (2 * n) := by
  rw [p517_s_ext' (2 * n) (n + 1) (by omega) (by omega), Finset.mul_sum]
  unfold OMA.S_oeis_a337390.a p517_sterm
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [Finset.mem_range] at hk
  have hp : (2 : ℚ) ^ (n - k) * 2 ^ k = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hq : ((1 : ℚ) / 2) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
  push_cast
  linear_combination (((2 * k).choose k : ℚ) * ((2 * n).choose (2 * k) : ℚ) * (1 / 2) ^ k) * hp
    - (((2 * k).choose k : ℚ) * ((2 * n).choose (2 * k) : ℚ) * 2 ^ (n - k)) * hq

theorem p517_sq (n : ℕ) : ((a n : ℤ)) ^ 2 = ∑ k ∈ Finset.range (2 * n + 1),
      (-1 : ℤ) ^ k * 2 ^ (2 * n - k) * ((2 * k).choose k : ℤ) ^ 2 * ((2 * n + k).choose (2 * k) : ℤ) := by
  have h : ((a n : ℚ)) ^ 2 = ∑ k ∈ Finset.range (2 * n + 1),
      (-1 : ℚ) ^ k * 2 ^ (2 * n - k) * ((2 * k).choose k : ℚ) ^ 2 * ((2 * n + k).choose (2 * k) : ℚ) := by
    rw [p517_a_s, mul_pow, p517_s_sq]
    unfold p517_t
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [Finset.mem_range] at hk
    unfold p517_f
    have hp : (2 : ℚ) ^ (2 * n - k) * 2 ^ k = (2 ^ n) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega), ← pow_mul, mul_comm]
    have hq : ((-1 : ℚ) / 2) ^ k * 2 ^ k = (-1) ^ k := by rw [← mul_pow]; norm_num
    have he : ((-1 : ℚ)) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
    rw [he]
    have h2 : ((2 : ℚ)) ^ k ≠ 0 := by positivity
    apply mul_right_cancel₀ h2
    linear_combination (((2 * n + k).choose (2 * k) : ℚ) * ((2 * k).choose k : ℚ) ^ 2) * ((2 ^ n) ^ 2 * hq - (-1) ^ k * hp)
  exact_mod_cast h

-- MODULE 4: a(n) = [X^n] (1+2X)^n (1+4X)^n W with W = sum (-1)^i C(2i,i) X^i
noncomputable def p517_W : PowerSeries ℚ := PowerSeries.mk fun i => (-1 : ℚ) ^ i * ((2 * i).choose i : ℚ)

noncomputable def p517_v (n i : ℕ) : ℚ :=
  2 ^ i * (∏ l ∈ Finset.range i, (2 * (n : ℚ) - 1 - 2 * (l : ℚ))) / (i.factorial : ℚ)

theorem p517_v_z (n : ℕ) : p517_v n 0 = 1 := by
  unfold p517_v
  rw [Finset.prod_range_zero, Nat.factorial_zero]
  norm_num

theorem p517_v_step (n i : ℕ) :
    p517_v n (i + 1) * ((i : ℚ) + 1) = p517_v n i * (2 * (2 * (n : ℚ) - 1 - 2 * (i : ℚ))) := by
  unfold p517_v
  rw [Finset.prod_range_succ, Nat.factorial_succ]
  have hf : (i.factorial : ℚ) ≠ 0 := by positivity
  have hi : (i : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem p517_v_pascal (n i : ℕ) : p517_v (n + 1) (i + 1) = p517_v n (i + 1) + 4 * p517_v n i := by
  unfold p517_v
  rw [Finset.prod_range_succ', Finset.prod_range_succ, Nat.factorial_succ]
  have hc : ∏ l ∈ Finset.range i, (2 * ((n + 1 : ℕ) : ℚ) - 1 - 2 * ((l + 1 : ℕ) : ℚ))
      = ∏ l ∈ Finset.range i, (2 * (n : ℚ) - 1 - 2 * (l : ℚ)) :=
    Finset.prod_congr rfl (fun l _ => by push_cast; ring)
  rw [hc]
  have hf : (i.factorial : ℚ) ≠ 0 := by positivity
  have hi : (i : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem p517_v_zero (i : ℕ) : p517_v 0 i = (-1 : ℚ) ^ i * ((2 * i).choose i : ℚ) := by
  induction i with
  | zero => rw [p517_v_z]; norm_num
  | succ i ih =>
    have st := p517_v_step 0 i
    have hc := p517_central i
    have hi : (i : ℚ) + 1 ≠ 0 := by positivity
    apply mul_right_cancel₀ hi
    rw [st, ih, show 2 * (i + 1) = 2 * i + 2 from by ring, pow_succ]
    push_cast
    linear_combination ((-1 : ℚ) ^ i) * hc

theorem p517_lin_coeff (c : ℚ) (n j : ℕ) :
    PowerSeries.coeff j ((1 + PowerSeries.C c * PowerSeries.X : PowerSeries ℚ) ^ n) = c ^ j * (n.choose j : ℚ) := by
  have h : (1 + PowerSeries.C c * PowerSeries.X : PowerSeries ℚ) ^ n
      = PowerSeries.rescale c (((1 + Polynomial.X : Polynomial ℚ) ^ n : Polynomial ℚ) : PowerSeries ℚ) := by
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, map_pow, map_add,
      map_one, PowerSeries.rescale_X]
  rw [h, PowerSeries.coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

theorem p517_v_coeff (n : ℕ) : ∀ i : ℕ,
    PowerSeries.coeff i ((1 + PowerSeries.C (4 : ℚ) * PowerSeries.X : PowerSeries ℚ) ^ n * p517_W) = p517_v n i := by
  induction n with
  | zero =>
    intro i
    rw [pow_zero, one_mul, p517_W, PowerSeries.coeff_mk, p517_v_zero]
  | succ n ih =>
    intro i
    have e : (1 + PowerSeries.C (4 : ℚ) * PowerSeries.X : PowerSeries ℚ) ^ (n + 1) * p517_W
        = (1 + PowerSeries.C (4 : ℚ) * PowerSeries.X : PowerSeries ℚ) ^ n * p517_W
          + PowerSeries.C (4 : ℚ) * (PowerSeries.X
            * ((1 + PowerSeries.C (4 : ℚ) * PowerSeries.X : PowerSeries ℚ) ^ n * p517_W)) := by
      rw [pow_succ]; ring
    rw [e, map_add, PowerSeries.coeff_C_mul]
    cases i with
    | zero => rw [PowerSeries.coeff_zero_X_mul, ih, p517_v_z, p517_v_z]; norm_num
    | succ i => rw [PowerSeries.coeff_succ_X_mul, ih, ih, p517_v_pascal]

theorem p517_v_choose (n : ℕ) : ∀ l : ℕ, l ≤ n →
    (n.choose l : ℚ) * p517_v n l = ((2 * n).choose (2 * l) : ℚ) * ((2 * l).choose l : ℚ) := by
  intro l
  induction l with
  | zero => intro _; rw [p517_v_z]; norm_num
  | succ l ih =>
    intro hl
    have ih' := ih (by omega)
    have hV := p517_v_step n l
    have hc := p517_central l
    have hA : (n.choose (l + 1) : ℚ) * ((l : ℚ) + 1) = (n.choose l : ℚ) * ((n : ℚ) - l) := by
      have h := Nat.choose_succ_right_eq n l
      have h2 : ((n - l : ℕ) : ℚ) = (n : ℚ) - l := by rw [Nat.cast_sub (by omega)]
      rw [← h2]
      exact_mod_cast h
    have hY1 : ((2 * n).choose (2 * l + 1) : ℚ) * (2 * (l : ℚ) + 1)
        = ((2 * n).choose (2 * l) : ℚ) * (2 * (n : ℚ) - 2 * l) := by
      have h := Nat.choose_succ_right_eq (2 * n) (2 * l)
      have h2 : ((2 * n - 2 * l : ℕ) : ℚ) = 2 * (n : ℚ) - 2 * l := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← h2]
      exact_mod_cast h
    have hY2 : ((2 * n).choose (2 * l + 2) : ℚ) * (2 * (l : ℚ) + 2)
        = ((2 * n).choose (2 * l + 1) : ℚ) * (2 * (n : ℚ) - 2 * l - 1) := by
      have h := Nat.choose_succ_right_eq (2 * n) (2 * l + 1)
      have h2 : ((2 * n - (2 * l + 1) : ℕ) : ℚ) = 2 * (n : ℚ) - 2 * l - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← h2]
      exact_mod_cast h
    have hi : ((l : ℚ) + 1) ^ 2 ≠ 0 := by positivity
    apply mul_right_cancel₀ hi
    rw [show 2 * (l + 1) = 2 * l + 2 from by ring]
    linear_combination (p517_v n (l + 1) * ((l : ℚ) + 1)) * hA + ((n.choose l : ℚ) * ((n : ℚ) - l)) * hV
      + (((n : ℚ) - l) * 2 * (2 * (n : ℚ) - 1 - 2 * l)) * ih'
      - (((2 * n).choose (2 * l + 2) : ℚ) * ((l : ℚ) + 1)) * hc
      - (((2 * l).choose l : ℚ) * (2 * (l : ℚ) + 1)) * hY2
      - (((2 * l).choose l : ℚ) * (2 * (n : ℚ) - 2 * l - 1)) * hY1

theorem p517_a_coeff (n : ℕ) : (a n : ℚ) = PowerSeries.coeff n
    ((1 + PowerSeries.C (2 : ℚ) * PowerSeries.X : PowerSeries ℚ) ^ n
      * ((1 + PowerSeries.C (4 : ℚ) * PowerSeries.X : PowerSeries ℚ) ^ n * p517_W)) := by
  rw [mul_comm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i ((1 + PowerSeries.C (4 : ℚ) * PowerSeries.X : PowerSeries ℚ) ^ n * p517_W)
        * PowerSeries.coeff j ((1 + PowerSeries.C (2 : ℚ) * PowerSeries.X : PowerSeries ℚ) ^ n))]
  unfold OMA.S_oeis_a337390.a
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [Finset.mem_range] at hk
  rw [p517_v_coeff, p517_lin_coeff, Nat.choose_symm (by omega)]
  have h := p517_v_choose n k (by omega)
  push_cast
  linear_combination (-(2 : ℚ) ^ (n - k)) * h

-- MODULE 5: [X^n] F^n = [X^n] (1+2X)^n (1+4X)^n W
theorem p517_hR : ((1 - PowerSeries.X : PowerSeries ℚ) ^ 2) * ((1 - PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  rw [map_pow, map_sub, map_one, PowerSeries.constantCoeff_X]
  norm_num

theorem p517_centralcoeff (m : ℕ) :
    PowerSeries.coeff m ((1 - PowerSeries.X : PowerSeries ℚ) ^ (2 * m)) = (-1 : ℚ) ^ m * ((2 * m).choose m : ℚ) := by
  have h : (1 - PowerSeries.X : PowerSeries ℚ) = 1 + PowerSeries.C (-1 : ℚ) * PowerSeries.X := by
    rw [map_neg, map_one]; ring
  rw [h, p517_lin_coeff]

theorem p517_key (n i : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X : PowerSeries ℚ) ^ (2 * n)
      * (PowerSeries.X * ((1 - PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹) ^ i)
    = PowerSeries.coeff n (PowerSeries.X ^ i * p517_W) := by
  rw [mul_pow, mul_left_comm, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · have e : (1 - PowerSeries.X : PowerSeries ℚ) ^ (2 * n) * (((1 - PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹) ^ i
        = (1 - PowerSeries.X : PowerSeries ℚ) ^ (2 * (n - i)) := by
      have h2 : 2 * n = 2 * (n - i) + 2 * i := by omega
      rw [h2, pow_add, pow_mul (1 - PowerSeries.X : PowerSeries ℚ) 2 i, mul_assoc, ← mul_pow, p517_hR,
        one_pow, mul_one]
    rw [e, p517_centralcoeff, p517_W, PowerSeries.coeff_mk]
  · rfl

theorem p517_expand {A : Type*} [CommRing A] (x y U : A) (n : ℕ) :
    (1 + x * U) ^ n * (1 + y * U) ^ n = ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
      ((x ^ j * (n.choose j : A)) * (y ^ l * (n.choose l : A))) * U ^ (j + l) := by
  rw [add_comm 1 (x * U), add_comm 1 (y * U), add_pow, add_pow, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => ?_))
  rw [one_pow, one_pow]
  ring

theorem p517_F_eq : OMA.S_oeis_a337390.F = (1 - PowerSeries.X : PowerSeries ℚ) ^ 2
    * ((1 + PowerSeries.C (2 : ℚ) * (PowerSeries.X * ((1 - PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹))
      * (1 + PowerSeries.C (4 : ℚ) * (PowerSeries.X * ((1 - PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹))) := by
  have h2 : PowerSeries.C (2 : ℚ) = 2 := map_ofNat _ 2
  have h4 : PowerSeries.C (4 : ℚ) = 4 := map_ofNat _ 4
  have hR := p517_hR
  unfold OMA.S_oeis_a337390.F
  rw [h2, h4]
  linear_combination ((1 - PowerSeries.X : PowerSeries ℚ) ^ 2
    - 8 * PowerSeries.X ^ 2 * ((1 - PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹) * hR

theorem p517_K (n j l : ℕ) : ((PowerSeries.C (2 : ℚ)) ^ j * ((n.choose j : ℕ) : PowerSeries ℚ))
      * ((PowerSeries.C (4 : ℚ)) ^ l * ((n.choose l : ℕ) : PowerSeries ℚ))
    = PowerSeries.C (((2 : ℚ) ^ j * (n.choose j : ℚ)) * ((4 : ℚ) ^ l * (n.choose l : ℚ))) := by
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast]

theorem p517_F_coeff (n : ℕ) : PowerSeries.coeff n (OMA.S_oeis_a337390.F ^ n) = PowerSeries.coeff n
    ((1 + PowerSeries.C (2 : ℚ) * PowerSeries.X : PowerSeries ℚ) ^ n
      * ((1 + PowerSeries.C (4 : ℚ) * PowerSeries.X : PowerSeries ℚ) ^ n * p517_W)) := by
  rw [p517_F_eq, mul_pow, mul_pow, ← pow_mul, p517_expand, ← mul_assoc, p517_expand, Finset.mul_sum,
    Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum, Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [p517_K, mul_left_comm, mul_assoc (PowerSeries.C _), PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    p517_key]

-- MODULE 6: [X^n] F^n as the double sum
theorem p517_R_eq : ((1 - PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ = (PowerSeries.mk 1 : PowerSeries ℚ) ^ 2 := by
  have hR := p517_hR
  have hM : ((1 - PowerSeries.X : PowerSeries ℚ) ^ 2) * (PowerSeries.mk 1 : PowerSeries ℚ) ^ 2 = 1 := by
    rw [← mul_pow, mul_comm, PowerSeries.mk_one_mul_one_sub_eq_one, one_pow]
  linear_combination (-((1 - PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹) * hM
    + ((PowerSeries.mk 1 : PowerSeries ℚ) ^ 2) * hR

theorem p517_G_coeff (n m : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff m ((1 + PowerSeries.X : PowerSeries ℚ) ^ (2 * n)
      * (((1 - PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹) ^ n)
    = ∑ j ∈ Finset.range (m + 1), ((2 * n).choose j : ℚ) * ((2 * n - 1 + (m - j)).choose (2 * n - 1) : ℚ) := by
  have h1 : (1 + PowerSeries.X : PowerSeries ℚ) = 1 + PowerSeries.C (1 : ℚ) * PowerSeries.X := by
    rw [map_one, one_mul]
  have h2 : (((1 - PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹) ^ n
      = PowerSeries.mk fun i => ((2 * n - 1 + i).choose (2 * n - 1) : ℚ) := by
    rw [p517_R_eq, ← pow_mul, show 2 * n = (2 * n - 1) + 1 from by omega,
      PowerSeries.mk_one_pow_eq_mk_choose_add]
    rw [show 2 * n - 1 + 1 - 1 = 2 * n - 1 from by omega]
  rw [h2, h1, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i ((1 + PowerSeries.C (1 : ℚ) * PowerSeries.X : PowerSeries ℚ) ^ (2 * n))
        * PowerSeries.coeff j (PowerSeries.mk fun i => ((2 * n - 1 + i).choose (2 * n - 1) : ℚ)))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [p517_lin_coeff, PowerSeries.coeff_mk, one_pow, one_mul]

theorem p517_dbl (n : ℕ) (hn : 1 ≤ n) : PowerSeries.coeff n (OMA.S_oeis_a337390.F ^ n)
    = ((∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - 2 * k),
      n.choose k * (2 * n).choose j * (3 * n - 2 * k - j - 1).choose (n - 2 * k - j) : ℕ) : ℚ) := by
  have hF : OMA.S_oeis_a337390.F ^ n = ∑ k ∈ Finset.range (n + 1),
      PowerSeries.C ((n.choose k : ℚ)) * (PowerSeries.X ^ (2 * k) * ((1 + PowerSeries.X : PowerSeries ℚ) ^ (2 * n)
        * (((1 - PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹) ^ n)) := by
    unfold OMA.S_oeis_a337390.F
    rw [mul_pow, mul_pow, add_comm 1 (PowerSeries.X ^ 2), add_pow, ← pow_mul, mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [one_pow, mul_one, ← pow_mul, map_natCast]
    ring
  rw [hF, map_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', Nat.cast_sum]
  split_ifs with h
  · rw [p517_G_coeff n (n - 2 * k) hn, show n + 1 - 2 * k = n - 2 * k + 1 from by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [Finset.mem_range] at hj
    rw [show 3 * n - 2 * k - j - 1 = (2 * n - 1) + (n - 2 * k - j) from by omega, Nat.choose_symm_add]
    push_cast
    ring
  · rw [show n + 1 - 2 * k = 0 from by omega, Finset.sum_range_zero, mul_zero]

end OeisA337390Corrected

open OMA.S_oeis_a337390 OeisA337390Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a337390.main := by
  refine ⟨fun n => ?_, p517_sq⟩
  have h1 : (OMA.S_oeis_a337390.a n : ℚ) = PowerSeries.coeff n (OMA.S_oeis_a337390.F ^ n) := by
    rw [p517_a_coeff, p517_F_coeff]
  refine ⟨h1, ?_⟩
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    decide
  · have h2 := p517_dbl n hpos
    rw [← h1] at h2
    exact_mod_cast h2
