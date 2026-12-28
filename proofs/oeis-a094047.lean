import OMAStatements.S_oeis_a094047

import Mathlib

/-!
# oeis-a094047: the closed form satisfies Manyama's and both of Mathar's recurrences

After reindexing, A(m+1) = 2(-1)^(m+1) m! + (m+1)! (-1)^m T(m+1) with T(n) = Σ_{i<n} (-1)^i i! C(n+i, 2i+1).
A telescoping certificate for the partial sums gives T(N+2) + (N+1) T(N+1) - T(N) = 2, which is Manyama's recurrence;
Mathar's recurrences are linear combinations of two or three consecutive instances of it.
-/

namespace OeisA094047Corrected
open OMA.S_oeis_a094047

theorem p530_step (N K : ℕ) :
    (4 * (K : ℤ) + 10) * (((K : ℤ) ^ 2 + 6 * (K : ℤ) + 7 - (N : ℤ) ^ 2) * ((N + K).choose (2 * K + 1) : ℤ)
      + (4 * (K : ℤ) + 6) * (((K : ℤ) + 2) * ((K : ℤ) + 1) * ((N + K + 4).choose (2 * K + 5) : ℤ)
        - ((N : ℤ) + 1) * ((K : ℤ) + 1) * ((N + K + 2).choose (2 * K + 3) : ℤ)
        - ((N + K).choose (2 * K + 1) : ℤ)))
    = -((4 * (K : ℤ) + 6) * (((K : ℤ) + 1) ^ 2 + 6 * ((K : ℤ) + 1) + 7 - (N : ℤ) ^ 2) * ((K : ℤ) + 1)
        * ((N + K + 1).choose (2 * K + 3) : ℤ)) := by
  have n1 : (N + K + 4) * (N + K + 3).choose (2 * K + 4) = (N + K + 4).choose (2 * K + 5) * (2 * K + 5) :=
    Nat.add_one_mul_choose_eq (N + K + 3) (2 * K + 4)
  have n2 : (N + K + 3) * (N + K + 2).choose (2 * K + 3) = (N + K + 3).choose (2 * K + 4) * (2 * K + 4) :=
    Nat.add_one_mul_choose_eq (N + K + 2) (2 * K + 3)
  have n3 : (N + K + 2) * (N + K + 1).choose (2 * K + 2) = (N + K + 2).choose (2 * K + 3) * (2 * K + 3) :=
    Nat.add_one_mul_choose_eq (N + K + 1) (2 * K + 2)
  have n4 : (N + K + 1) * (N + K).choose (2 * K + 1) = (N + K + 1).choose (2 * K + 2) * (2 * K + 2) :=
    Nat.add_one_mul_choose_eq (N + K) (2 * K + 1)
  have n5 : (N + K + 2).choose (2 * K + 3) = (N + K + 1).choose (2 * K + 2) + (N + K + 1).choose (2 * K + 3) :=
    Nat.choose_succ_succ' (N + K + 1) (2 * K + 2)
  have h1 : ((N : ℤ) + K + 4) * ((N + K + 3).choose (2 * K + 4) : ℤ)
      = ((N + K + 4).choose (2 * K + 5) : ℤ) * (2 * (K : ℤ) + 5) := by exact_mod_cast n1
  have h2 : ((N : ℤ) + K + 3) * ((N + K + 2).choose (2 * K + 3) : ℤ)
      = ((N + K + 3).choose (2 * K + 4) : ℤ) * (2 * (K : ℤ) + 4) := by exact_mod_cast n2
  have h3 : ((N : ℤ) + K + 2) * ((N + K + 1).choose (2 * K + 2) : ℤ)
      = ((N + K + 2).choose (2 * K + 3) : ℤ) * (2 * (K : ℤ) + 3) := by exact_mod_cast n3
  have h4 : ((N : ℤ) + K + 1) * ((N + K).choose (2 * K + 1) : ℤ)
      = ((N + K + 1).choose (2 * K + 2) : ℤ) * (2 * (K : ℤ) + 2) := by exact_mod_cast n4
  have h5 : ((N + K + 2).choose (2 * K + 3) : ℤ)
      = ((N + K + 1).choose (2 * K + 2) : ℤ) + ((N + K + 1).choose (2 * K + 3) : ℤ) := by exact_mod_cast n5
  generalize ((N + K + 4).choose (2 * K + 5) : ℤ) = B2 at h1 ⊢
  generalize ((N + K + 3).choose (2 * K + 4) : ℤ) = M2 at h1 h2
  generalize ((N + K + 2).choose (2 * K + 3) : ℤ) = B1 at h2 h3 h5 ⊢
  generalize ((N + K + 1).choose (2 * K + 2) : ℤ) = C1 at h3 h4 h5
  generalize ((N + K).choose (2 * K + 1) : ℤ) = B0 at h4 ⊢
  generalize ((N + K + 1).choose (2 * K + 3) : ℤ) = B3 at h5 ⊢
  have hD : (2 * (K : ℤ) + 5) * (2 * (K : ℤ) + 4) * ((N : ℤ) + K + 2) * ((N : ℤ) + K + 1) ≠ 0 := by positivity
  generalize (N : ℤ) = x at *
  generalize (K : ℤ) = k at *
  have key : (2 * k + 5) * (2 * k + 4) * (x + k + 2) * (x + k + 1) *
      ((4 * k + 10) * ((k ^ 2 + 6 * k + 7 - x ^ 2) * B0
        + (4 * k + 6) * ((k + 2) * (k + 1) * B2 - (x + 1) * (k + 1) * B1 - B0))
      + (4 * k + 6) * ((k + 1) ^ 2 + 6 * (k + 1) + 7 - x ^ 2) * (k + 1) * B3) = 0 := by
    linear_combination
      ((4 * k + 10) * (k ^ 2 + 6 * k + 7 - x ^ 2 - (4 * k + 6)) * (2 * k + 5) * (2 * k + 4)) *
        ((x + k + 2) * h4 + (2 * k + 2) * h3)
      + ((4 * k + 10) * (4 * k + 6) * (k + 2) * (k + 1) * (x + k + 2) * (x + k + 1)) *
        (-(2 * k + 4) * h1 - (x + k + 4) * h2)
      + ((4 * k + 6) * ((k + 1) ^ 2 + 6 * (k + 1) + 7 - x ^ 2) * (k + 1) * (2 * k + 5) * (2 * k + 4) * (x + k + 1)) *
        (-(x + k + 2) * h5 - h3)
  have := (mul_eq_zero.mp key).resolve_left hD
  linarith

def p530_tau (n i : ℕ) : ℤ := (-1 : ℤ) ^ i * (i.factorial : ℤ) * ((n + i).choose (2 * i + 1) : ℤ)

theorem p530_psum0 (N : ℕ) :
    6 * (((N : ℤ) + 2) - (((N + 3).choose 3 : ℕ) : ℤ) + ((N : ℤ) + 1) * ((N : ℤ) + 1) - 2) = (7 - (N : ℤ) ^ 2) * (N : ℤ) := by
  have n1 : (N + 3) * (N + 2).choose 2 = (N + 3).choose 3 * 3 := Nat.add_one_mul_choose_eq (N + 2) 2
  have n2 : (N + 2) * (N + 1).choose 1 = (N + 2).choose 2 * 2 := Nat.add_one_mul_choose_eq (N + 1) 1
  have n3 : (N + 1).choose 1 = N + 1 := Nat.choose_one_right (N + 1)
  rw [n3] at n2
  have h1 : ((N : ℤ) + 3) * (((N + 2).choose 2 : ℕ) : ℤ) = (((N + 3).choose 3 : ℕ) : ℤ) * 3 := by exact_mod_cast n1
  have h2 : ((N : ℤ) + 2) * ((N : ℤ) + 1) = (((N + 2).choose 2 : ℕ) : ℤ) * 2 := by exact_mod_cast n2
  linear_combination (2 : ℤ) * h1 + ((N : ℤ) + 3) * h2

theorem p530_psum (N K : ℕ) :
    (4 * (K : ℤ) + 6) * (∑ i ∈ Finset.range (K + 1 + 1), p530_tau (N + 2) i
      + ((N : ℤ) + 1) * ∑ i ∈ Finset.range (K + 1), p530_tau (N + 1) i
      - ∑ i ∈ Finset.range K, p530_tau N i - 2)
    = ((K : ℤ) ^ 2 + 6 * (K : ℤ) + 7 - (N : ℤ) ^ 2) * p530_tau N K := by
  induction K with
  | zero =>
    have t0 : p530_tau (N + 2) 0 = (N : ℤ) + 2 := by
      unfold p530_tau
      rw [show N + 2 + 0 = N + 2 from rfl, show 2 * 0 + 1 = 1 from rfl, Nat.choose_one_right, Nat.factorial_zero]
      push_cast
      ring
    have t1 : p530_tau (N + 2) 1 = -(((N + 3).choose 3 : ℕ) : ℤ) := by
      unfold p530_tau
      rw [show N + 2 + 1 = N + 3 from rfl, show 2 * 1 + 1 = 3 from rfl, Nat.factorial_one]
      push_cast
      ring
    have t2 : p530_tau (N + 1) 0 = (N : ℤ) + 1 := by
      unfold p530_tau
      rw [show N + 1 + 0 = N + 1 from rfl, show 2 * 0 + 1 = 1 from rfl, Nat.choose_one_right, Nat.factorial_zero]
      push_cast
      ring
    have t3 : p530_tau N 0 = (N : ℤ) := by
      unfold p530_tau
      rw [show N + 0 = N from rfl, show 2 * 0 + 1 = 1 from rfl, Nat.choose_one_right, Nat.factorial_zero]
      push_cast
      ring
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [t0, t1, t2, t3]
    have h := p530_psum0 N
    push_cast
    linear_combination h
  | succ K ih =>
    have hstep := p530_step N K
    have e2 : p530_tau (N + 2) (K + 1 + 1)
        = (-1 : ℤ) ^ K * (K.factorial : ℤ) * (((K : ℤ) + 2) * ((K : ℤ) + 1) * ((N + K + 4).choose (2 * K + 5) : ℤ)) := by
      unfold p530_tau
      rw [show N + 2 + (K + 1 + 1) = N + K + 4 by omega, show 2 * (K + 1 + 1) + 1 = 2 * K + 5 by omega,
        Nat.factorial_succ (K + 1), Nat.factorial_succ K]
      push_cast
      ring
    have e1 : p530_tau (N + 1) (K + 1)
        = -((-1 : ℤ) ^ K * (K.factorial : ℤ) * (((K : ℤ) + 1) * ((N + K + 2).choose (2 * K + 3) : ℤ))) := by
      unfold p530_tau
      rw [show N + 1 + (K + 1) = N + K + 2 by omega, show 2 * (K + 1) + 1 = 2 * K + 3 by omega,
        Nat.factorial_succ K]
      push_cast
      ring
    have e3 : p530_tau N (K + 1)
        = -((-1 : ℤ) ^ K * (K.factorial : ℤ) * (((K : ℤ) + 1) * ((N + K + 1).choose (2 * K + 3) : ℤ))) := by
      unfold p530_tau
      rw [show N + (K + 1) = N + K + 1 by omega, show 2 * (K + 1) + 1 = 2 * K + 3 by omega,
        Nat.factorial_succ K]
      push_cast
      ring
    have e0 : p530_tau N K = (-1 : ℤ) ^ K * (K.factorial : ℤ) * ((N + K).choose (2 * K + 1) : ℤ) := rfl
    rw [Finset.sum_range_succ _ K, Finset.sum_range_succ _ (K + 1), Finset.sum_range_succ _ (K + 1 + 1), e2, e1, e3, e0]
    rw [e0] at ih
    have hpos : (4 * (K : ℤ) + 6) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpos
    push_cast
    linear_combination (4 * (K : ℤ) + 10) * ih + ((-1 : ℤ) ^ K * (K.factorial : ℤ)) * hstep

def p530_T (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, p530_tau n i

theorem p530_Trec (N : ℕ) : p530_T (N + 2) + ((N : ℤ) + 1) * p530_T (N + 1) - p530_T N = 2 := by
  have h := p530_psum N N
  have hz : p530_tau N N = 0 := by
    unfold p530_tau
    rw [Nat.choose_eq_zero_of_lt (show N + N < 2 * N + 1 by omega)]
    push_cast
    ring
  rw [hz, mul_zero] at h
  have hpos : (4 * (N : ℤ) + 6) ≠ 0 := by positivity
  have h2 := (mul_eq_zero.mp h).resolve_left hpos
  have e2 : p530_T (N + 2) = ∑ i ∈ Finset.range (N + 1 + 1), p530_tau (N + 2) i := rfl
  have e1 : p530_T (N + 1) = ∑ i ∈ Finset.range (N + 1), p530_tau (N + 1) i := rfl
  have e0 : p530_T N = ∑ i ∈ Finset.range N, p530_tau N i := rfl
  rw [e2, e1, e0]
  linarith

theorem p530_A_T (m : ℕ) :
    A (m + 1) = (-1) ^ (m + 1) * 2 * (m.factorial : ℤ) + ((m + 1).factorial : ℤ) * ((-1) ^ m * p530_T (m + 1)) := by
  have hs : ∑ j ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ j * ((m + 1 - j - 1).factorial : ℤ) * ((2 * (m + 1) - j - 1).choose j : ℤ)
      = ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ m * p530_tau (m + 1) i := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨d, rfl⟩ : ∃ d, m = i + d := ⟨m - i, by have := Finset.mem_range.mp hi; omega⟩
    unfold p530_tau
    rw [show i + d + 1 - 1 - i = d by omega, show i + d + 1 - d - 1 = i by omega,
      show 2 * (i + d + 1) - d - 1 = 2 * i + d + 1 by omega, show i + d + 1 + i = 2 * i + d + 1 by omega,
      Nat.choose_symm_of_eq_add (show 2 * i + d + 1 = d + (2 * i + 1) by omega), pow_add]
    have hsq : (-1 : ℤ) ^ i * (-1 : ℤ) ^ i = 1 := by
      rw [← mul_pow]
      norm_num
    linear_combination (-((-1 : ℤ) ^ d * (i.factorial : ℤ) * ((2 * i + d + 1).choose (2 * i + 1) : ℤ))) * hsq
  unfold A p530_T
  rw [show m + 1 - 1 = m from rfl, hs, ← Finset.mul_sum]

theorem p530_A_man (m : ℕ) :
    A (m + 3) = ((m : ℤ) + 2) * (((m : ℤ) + 3) * (A (m + 2) + A (m + 1)) - 4 * (-1) ^ (m + 3) * (m.factorial : ℤ)) := by
  have h3 : A (m + 3) = (-1) ^ (m + 3) * 2 * ((m + 2).factorial : ℤ)
      + ((m + 3).factorial : ℤ) * ((-1) ^ (m + 2) * p530_T (m + 3)) := p530_A_T (m + 2)
  have h2 : A (m + 2) = (-1) ^ (m + 2) * 2 * ((m + 1).factorial : ℤ)
      + ((m + 2).factorial : ℤ) * ((-1) ^ (m + 1) * p530_T (m + 2)) := p530_A_T (m + 1)
  have h1 : A (m + 1) = (-1) ^ (m + 1) * 2 * (m.factorial : ℤ)
      + ((m + 1).factorial : ℤ) * ((-1) ^ m * p530_T (m + 1)) := p530_A_T m
  have hT : p530_T (m + 3) + (((m + 1 : ℕ) : ℤ) + 1) * p530_T (m + 2) - p530_T (m + 1) = 2 := p530_Trec (m + 1)
  push_cast at hT
  have f1 : ((m + 1).factorial : ℤ) = ((m : ℤ) + 1) * (m.factorial : ℤ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have f2 : ((m + 2).factorial : ℤ) = ((m : ℤ) + 2) * (((m : ℤ) + 1) * (m.factorial : ℤ)) := by
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
    push_cast
    ring
  have f3 : ((m + 3).factorial : ℤ) = ((m : ℤ) + 3) * (((m : ℤ) + 2) * (((m : ℤ) + 1) * (m.factorial : ℤ))) := by
    rw [Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1), Nat.factorial_succ m]
    push_cast
    ring
  rw [h3, h2, h1, f3, f2, f1]
  linear_combination (((m : ℤ) + 3) * ((m : ℤ) + 2) * ((m : ℤ) + 1) * (m.factorial : ℤ) * (-1 : ℤ) ^ m) * hT

theorem p530_A_m1 (m : ℕ) :
    A (m + 6) + (-((m : ℤ) + 6) ^ 2 + 2 * ((m : ℤ) + 6) - 3) * A (m + 5)
      - (((m : ℤ) + 6) - 2) * (((m : ℤ) + 6) ^ 2 - 3 * ((m : ℤ) + 6) + 5) * A (m + 4)
      - 3 * (((m : ℤ) + 6) - 2) * (((m : ℤ) + 6) - 3) * A (m + 3)
      + (((m : ℤ) + 6) - 2) * (((m : ℤ) + 6) - 3) * (((m : ℤ) + 6) - 4) * A (m + 2) = 0 := by
  have g6 : A (m + 6) = (((m + 3 : ℕ) : ℤ) + 2) * ((((m + 3 : ℕ) : ℤ) + 3) * (A (m + 5) + A (m + 4))
      - 4 * (-1) ^ (m + 6) * ((m + 3).factorial : ℤ)) := p530_A_man (m + 3)
  have g5 : A (m + 5) = (((m + 2 : ℕ) : ℤ) + 2) * ((((m + 2 : ℕ) : ℤ) + 3) * (A (m + 4) + A (m + 3))
      - 4 * (-1) ^ (m + 5) * ((m + 2).factorial : ℤ)) := p530_A_man (m + 2)
  have g4 : A (m + 4) = (((m + 1 : ℕ) : ℤ) + 2) * ((((m + 1 : ℕ) : ℤ) + 3) * (A (m + 3) + A (m + 2))
      - 4 * (-1) ^ (m + 4) * ((m + 1).factorial : ℤ)) := p530_A_man (m + 1)
  have f2 : ((m + 2).factorial : ℤ) = ((m : ℤ) + 2) * ((m + 1).factorial : ℤ) := by
    rw [Nat.factorial_succ (m + 1)]
    push_cast
    ring
  have f3 : ((m + 3).factorial : ℤ) = ((m : ℤ) + 3) * (((m : ℤ) + 2) * ((m + 1).factorial : ℤ)) := by
    rw [Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1)]
    push_cast
    ring
  rw [f3] at g6
  rw [f2] at g5
  push_cast at g6 g5 g4
  linear_combination g6 + ((m : ℤ) + 3) * g5 - ((m : ℤ) + 2) * g4

theorem p530_A_m2 (m : ℕ) :
    (-((m : ℤ) + 5) + 2) * A (m + 5) + (((m : ℤ) + 5) - 1) * (((m : ℤ) + 5) ^ 2 - 3 * ((m : ℤ) + 5) + 3) * A (m + 4)
      + (((m : ℤ) + 5) - 2) * (((m : ℤ) + 5) - 1) * (((m : ℤ) + 5) ^ 2 - 3 * ((m : ℤ) + 5) + 3) * A (m + 3)
      + (((m : ℤ) + 5) - 2) * (((m : ℤ) + 5) - 3) * (((m : ℤ) + 5) - 1) ^ 2 * A (m + 2) = 0 := by
  have g5 : A (m + 5) = (((m + 2 : ℕ) : ℤ) + 2) * ((((m + 2 : ℕ) : ℤ) + 3) * (A (m + 4) + A (m + 3))
      - 4 * (-1) ^ (m + 5) * ((m + 2).factorial : ℤ)) := p530_A_man (m + 2)
  have g4 : A (m + 4) = (((m + 1 : ℕ) : ℤ) + 2) * ((((m + 1 : ℕ) : ℤ) + 3) * (A (m + 3) + A (m + 2))
      - 4 * (-1) ^ (m + 4) * ((m + 1).factorial : ℤ)) := p530_A_man (m + 1)
  have f2 : ((m + 2).factorial : ℤ) = ((m : ℤ) + 2) * ((m + 1).factorial : ℤ) := by
    rw [Nat.factorial_succ (m + 1)]
    push_cast
    ring
  rw [f2] at g5
  push_cast at g5 g4
  linear_combination (-((m : ℤ) + 3)) * g5 - (((m : ℤ) + 4) * ((m : ℤ) + 2)) * g4

theorem p530_P : ∀ a : ℕ → ℚ, a 1 = 0 →
    a 2 = 0 →
    a 3 = 2 →
    (∀ n : ℕ, 4 ≤ n → a n = ((n : ℚ) - 1) *
      ((n : ℚ) * (a (n - 1) + a (n - 2)) - 4 * (-1 : ℚ) ^ n * ((n - 3).factorial : ℚ))) →
    ∀ n : ℕ, 6 ≤ n →
      a n + (-(n : ℚ) ^ 2 + 2 * (n : ℚ) - 3) * a (n - 1) -
        ((n : ℚ) - 2) * ((n : ℚ) ^ 2 - 3 * (n : ℚ) + 5) * a (n - 2) -
        3 * ((n : ℚ) - 2) * ((n : ℚ) - 3) * a (n - 3) +
        ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * a (n - 4) = 0 := by
  intro a _ _ _ hrec n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have g6 := hrec (m + 6) (by omega)
  have g5 := hrec (m + 5) (by omega)
  have g4 := hrec (m + 4) (by omega)
  rw [show m + 6 - 1 = m + 5 from rfl, show m + 6 - 2 = m + 4 from rfl, show m + 6 - 3 = m + 3 from rfl] at g6
  rw [show m + 5 - 1 = m + 4 from rfl, show m + 5 - 2 = m + 3 from rfl, show m + 5 - 3 = m + 2 from rfl] at g5
  rw [show m + 4 - 1 = m + 3 from rfl, show m + 4 - 2 = m + 2 from rfl, show m + 4 - 3 = m + 1 from rfl] at g4
  rw [show m + 6 - 1 = m + 5 from rfl, show m + 6 - 2 = m + 4 from rfl, show m + 6 - 3 = m + 3 from rfl,
    show m + 6 - 4 = m + 2 from rfl]
  have f2 : ((m + 2).factorial : ℚ) = ((m : ℚ) + 2) * ((m + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ (m + 1)]
    push_cast
    ring
  have f3 : ((m + 3).factorial : ℚ) = ((m : ℚ) + 3) * (((m : ℚ) + 2) * ((m + 1).factorial : ℚ)) := by
    rw [Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1)]
    push_cast
    ring
  rw [f3] at g6
  rw [f2] at g5
  push_cast at g6 g5 g4 ⊢
  linear_combination g6 + ((m : ℚ) + 3) * g5 - ((m : ℚ) + 2) * g4

end OeisA094047Corrected

open OMA.S_oeis_a094047 OeisA094047Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a094047.main := by
  refine ⟨p530_P, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold A
    decide
  · unfold A
    decide
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have h := p530_A_man m
    rw [show m + 3 - 1 = m + 2 from rfl, show m + 3 - 2 = m + 1 from rfl, show m + 3 - 3 = m from rfl]
    push_cast
    linear_combination h
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have h := p530_A_m1 m
    rw [show m + 6 - 1 = m + 5 from rfl, show m + 6 - 2 = m + 4 from rfl, show m + 6 - 3 = m + 3 from rfl,
      show m + 6 - 4 = m + 2 from rfl]
    push_cast
    linear_combination h
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have h := p530_A_m2 m
    rw [show m + 5 - 1 = m + 4 from rfl, show m + 5 - 2 = m + 3 from rfl, show m + 5 - 3 = m + 2 from rfl]
    push_cast
    linear_combination h
