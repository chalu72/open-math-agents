import OMAStatements.S_oeis_a369580

import Mathlib

/-!
# oeis-a369580: 9 a(n) − a(n+1) = 2 A162326(n), and 2^(A001511(n)) divides a(n)

With T(n, m) = Σ_k C(n, k) C(m, k) 4^k: f(n+1, m+1) + f(m+1, n+1) = 3^(n+m+1) + T(n, m), so 2 a(n+1) = 3^(2n+1) + T(n, n);
a contiguous relation for T gives the recurrence of the central terms and the identity. For 2^v | n:
C(n−1, j) ≡ (−1)^j modulo 2^(v+1−j), so 2^(v+2) divides 3 T(n−1, n−1) + 1 − 4^n, and 2^(v+2) divides 9^n − 1.
-/

namespace OeisA369580Corrected
open OMA.S_oeis_a369580

-- MODULE 0: the binomial sums T N n m = sum_{k<N} C(n,k) C(m,k) 4^k (weighted Delannoy numbers for n < N)
def p563_T (N n m : ℕ) : ℤ :=
  Finset.sum (Finset.range N) (fun k => (n.choose k : ℤ) * (m.choose k : ℤ) * 4 ^ k)

theorem p563_T_succ (N n m : ℕ) :
    p563_T (N + 1) n m = p563_T N n m + (n.choose N : ℤ) * (m.choose N : ℤ) * 4 ^ N := by
  unfold p563_T
  exact Finset.sum_range_succ _ N

theorem p563_T_zero (n m : ℕ) : p563_T 0 n m = 0 := by
  unfold p563_T
  exact Finset.sum_range_zero _

theorem p563_T_one (n m : ℕ) : p563_T (0 + 1) n m = 1 := by
  rw [p563_T_succ 0 n m, p563_T_zero, Nat.choose_zero_right, Nat.choose_zero_right]
  norm_num

theorem p563_T_comm (N n m : ℕ) : p563_T N n m = p563_T N m n := by
  unfold p563_T
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem p563_T_zero_left (N m : ℕ) (hN : 0 < N) : p563_T N 0 m = 1 := by
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  clear hN
  induction K with
  | zero => exact p563_T_one 0 m
  | succ K ih =>
    rw [p563_T_succ (K + 1) 0 m, ih, Nat.choose_eq_zero_of_lt (show 0 < K + 1 by omega), Nat.cast_zero,
      zero_mul, zero_mul, add_zero]

theorem p563_T_zero_right (N n : ℕ) (hN : 0 < N) : p563_T N n 0 = 1 := by
  rw [p563_T_comm N n 0]
  exact p563_T_zero_left N n hN

theorem p563_L1 (n m : ℕ) : ∀ K : ℕ, p563_T (K + 1) (n + 1) (m + 1)
    + (n.choose K : ℤ) * (m.choose K : ℤ) * 4 ^ (K + 1)
    = p563_T (K + 1) (n + 1) m + p563_T (K + 1) n (m + 1) + 3 * p563_T (K + 1) n m := by
  intro K
  induction K with
  | zero =>
    rw [p563_T_one, p563_T_one, p563_T_one, p563_T_one, Nat.choose_zero_right, Nat.choose_zero_right]
    norm_num
  | succ K ih =>
    rw [p563_T_succ (K + 1) (n + 1) (m + 1), p563_T_succ (K + 1) (n + 1) m, p563_T_succ (K + 1) n (m + 1),
      p563_T_succ (K + 1) n m, Nat.choose_succ_succ' n K, Nat.choose_succ_succ' m K,
      Nat.cast_add (n.choose K) (n.choose (K + 1)), Nat.cast_add (m.choose K) (m.choose (K + 1))]
    linear_combination ih

theorem p563_L2 (n m : ℕ) : ∀ K : ℕ, ((n : ℤ) + 1) * p563_T (K + 1) (n + 1) (m + 1)
    + ((m : ℤ) + 1) * ((n.choose K : ℤ) * (m.choose K : ℤ) * 4 ^ (K + 1))
    = ((n : ℤ) + (m : ℤ) + 2) * p563_T (K + 1) n (m + 1) + 3 * ((m : ℤ) + 1) * p563_T (K + 1) n m := by
  intro K
  induction K with
  | zero =>
    rw [p563_T_one, p563_T_one, p563_T_one, Nat.choose_zero_right, Nat.choose_zero_right]
    norm_num
    ring
  | succ K ih =>
    have hA : ((n : ℤ) + 1) * (n.choose K : ℤ)
        = ((n.choose K : ℤ) + (n.choose (K + 1) : ℤ)) * ((K : ℤ) + 1) := by
      have h := Nat.add_one_mul_choose_eq n K
      rw [Nat.choose_succ_succ' n K] at h
      exact_mod_cast h
    have hB : ((m : ℤ) + 1) * (m.choose K : ℤ)
        = ((m.choose K : ℤ) + (m.choose (K + 1) : ℤ)) * ((K : ℤ) + 1) := by
      have h := Nat.add_one_mul_choose_eq m K
      rw [Nat.choose_succ_succ' m K] at h
      exact_mod_cast h
    rw [p563_T_succ (K + 1) (n + 1) (m + 1), p563_T_succ (K + 1) n (m + 1),
      p563_T_succ (K + 1) n m, Nat.choose_succ_succ' n K, Nat.choose_succ_succ' m K,
      Nat.cast_add (n.choose K) (n.choose (K + 1)), Nat.cast_add (m.choose K) (m.choose (K + 1))]
    linear_combination ih + (4 : ℤ) ^ (K + 1) * ((((m.choose K : ℤ) + (m.choose (K + 1) : ℤ))) * hA
      - ((n.choose K : ℤ) + (n.choose (K + 1) : ℤ)) * hB)

theorem p563_T_rec (N n m : ℕ) (h : n + 1 < N) : p563_T N (n + 1) (m + 1)
    = p563_T N (n + 1) m + p563_T N n (m + 1) + 3 * p563_T N n m := by
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  have h1 := p563_L1 n m K
  rw [Nat.choose_eq_zero_of_lt (show n < K by omega), Nat.cast_zero, zero_mul, zero_mul, add_zero] at h1
  exact h1

theorem p563_T_cont (N n m : ℕ) (h : n + 1 < N) : ((n : ℤ) + 1) * p563_T N (n + 1) (m + 1)
    = ((n : ℤ) + (m : ℤ) + 2) * p563_T N n (m + 1) + 3 * ((m : ℤ) + 1) * p563_T N n m := by
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  have h1 := p563_L2 n m K
  rw [Nat.choose_eq_zero_of_lt (show n < K by omega), Nat.cast_zero, zero_mul, zero_mul, mul_zero,
    add_zero] at h1
  exact h1

theorem p563_c_rec (N n : ℕ) (h : n + 3 < N) :
    ((n : ℤ) + 2) * p563_T N (n + 1 + 1) (n + 1 + 1)
    = (10 * (n : ℤ) + 15) * p563_T N (n + 1) (n + 1) - 9 * ((n : ℤ) + 1) * p563_T N n n := by
  have h2 := p563_T_rec N (n + 1) (n + 1) (by omega)
  have h1 := p563_T_rec N n n (by omega)
  have hc : ((n : ℤ) + 2) * p563_T N (n + 1 + 1) (n + 1)
      = (2 * (n : ℤ) + 3) * p563_T N (n + 1) (n + 1) + 3 * ((n : ℤ) + 1) * p563_T N (n + 1) n := by
    have h0 := p563_T_cont N (n + 1) n (by omega)
    rw [Nat.cast_add, Nat.cast_one] at h0
    linear_combination h0
  have s2 := p563_T_comm N (n + 1) (n + 1 + 1)
  have s1 := p563_T_comm N n (n + 1)
  linear_combination ((n : ℤ) + 2) * h2 + ((n : ℤ) + 2) * s2 + 2 * hc - 3 * ((n : ℤ) + 1) * h1
    - 3 * ((n : ℤ) + 1) * s1

theorem p563_T11 (N : ℕ) (h : 3 < N) : p563_T N (0 + 1) (0 + 1) = 5 := by
  rw [p563_T_rec N 0 0 (by omega), p563_T_zero_right N (0 + 1) (by omega), p563_T_zero_left N (0 + 1) (by omega),
    p563_T_zero_left N 0 (by omega)]
  norm_num

theorem p563_T22 (N : ℕ) (h : 3 < N) : p563_T N (0 + 1 + 1) (0 + 1 + 1) = 33 := by
  have h0 := p563_c_rec N 0 (by omega)
  rw [p563_T11 N h, p563_T_zero_left N 0 (by omega), Nat.cast_zero] at h0
  linarith

-- MODULE 1: symmetrisation of f, the values of a, the sequence b, and the first conjunct
theorem p563_f00 : f 0 0 = 1 / 3 := by rw [f]

theorem p563_f0s (k : ℕ) : f 0 (k + 1) = 0 := by rw [f]

theorem p563_fs0 (k : ℕ) : f (k + 1) 0 = 3 ^ k := by rw [f]

theorem p563_fss (n m : ℕ) : f (n + 1) (m + 1) = f (n + 1) m + f n (m + 1) + 3 * f n m := by rw [f]

theorem p563_Y0 : ∀ m : ℕ, f (0 + 1) (m + 1) + f (m + 1) (0 + 1) = 3 ^ (m + 1) + 1 := by
  intro m
  induction m with
  | zero =>
    rw [p563_fss 0 0, p563_fs0 0, p563_f0s 0, p563_f00]
    norm_num
  | succ m ih =>
    rw [p563_fss 0 (m + 1), p563_fss (m + 1) 0, p563_f0s (m + 1), p563_f0s m, p563_fs0 (m + 1), p563_fs0 m]
    linear_combination ih

theorem p563_Y (N : ℕ) : ∀ n : ℕ, n < N → ∀ m : ℕ,
    f (n + 1) (m + 1) + f (m + 1) (n + 1) = 3 ^ (n + m + 1) + ((p563_T N n m : ℤ) : ℚ) := by
  intro n
  induction n with
  | zero =>
    intro hN m
    rw [p563_Y0 m, p563_T_zero_left N m hN, Int.cast_one, Nat.zero_add]
  | succ n ih =>
    intro hN m
    induction m with
    | zero =>
      have h := p563_Y0 (n + 1)
      rw [p563_T_zero_right N (n + 1) (by omega), Int.cast_one]
      linear_combination h
    | succ m ihm =>
      have h1 := ih (by omega) (m + 1)
      have h0 := ih (by omega) m
      have hT : ((p563_T N (n + 1) (m + 1) : ℤ) : ℚ) = ((p563_T N (n + 1) m : ℤ) : ℚ)
          + ((p563_T N n (m + 1) : ℤ) : ℚ) + 3 * ((p563_T N n m : ℤ) : ℚ) := by
        exact_mod_cast p563_T_rec N n m (by omega)
      rw [p563_fss (n + 1) (m + 1), p563_fss (m + 1) (n + 1)]
      linear_combination ihm + h1 + 3 * h0 - hT

theorem p563_a_eq (N n : ℕ) (h : n < N) :
    2 * a (n + 1) = 3 ^ (2 * n + 1) + ((p563_T N n n : ℤ) : ℚ) := by
  have h1 := p563_Y N n h n
  have e : a (n + 1) = f (n + 1) (n + 1) := rfl
  rw [e]
  linear_combination h1

theorem p563_b_rec (n : ℕ) : ((n : ℚ) + 2) * b (n + 1 + 1)
    = 2 * (5 * (n : ℚ) + 3) * b (n + 1) - 9 * (n : ℚ) * b n := by
  have h : ((n : ℚ) + 2) ≠ 0 := by positivity
  have e : b (n + 1 + 1) = (2 * (-7 + 5 * ((n : ℚ) + 2)) * b (n + 1) + 9 * (2 - ((n : ℚ) + 2)) * b n) /
      ((n : ℚ) + 2) := by
    show b (n + 2) = _
    rw [b]
  rw [e, mul_div_assoc', mul_div_cancel_left₀ _ h]
  ring

theorem p563_b1 : b (0 + 1) = 1 := by
  show b 1 = 1
  rw [b]

theorem p563_b2 : b (0 + 1 + 1) = 3 := by
  have h := p563_b_rec 0
  rw [Nat.cast_zero, p563_b1] at h
  linarith

theorem p563_b_eq (N : ℕ) : ∀ j : ℕ, j + 4 < N →
    4 * b (j + 1) = 9 * ((p563_T N j j : ℤ) : ℚ) - ((p563_T N (j + 1) (j + 1) : ℤ) : ℚ) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hN
    rcases j with _ | _ | j
    · rw [p563_b1, p563_T_zero_left N 0 (by omega), p563_T11 N (by omega)]
      norm_num
    · rw [p563_b2, p563_T11 N (by omega), p563_T22 N (by omega)]
      norm_num
    · have i1 := ih j (by omega) (by omega)
      have i2 := ih (j + 1) (by omega) (by omega)
      have hb := p563_b_rec (j + 1)
      rw [Nat.cast_add, Nat.cast_one] at hb
      have r1 : ((j : ℚ) + 2) * ((p563_T N (j + 1 + 1) (j + 1 + 1) : ℤ) : ℚ)
          = (10 * (j : ℚ) + 15) * ((p563_T N (j + 1) (j + 1) : ℤ) : ℚ)
            - 9 * ((j : ℚ) + 1) * ((p563_T N j j : ℤ) : ℚ) := by
        exact_mod_cast p563_c_rec N j (by omega)
      have r2 : ((j : ℚ) + 3) * ((p563_T N (j + 1 + 1 + 1) (j + 1 + 1 + 1) : ℤ) : ℚ)
          = (10 * (j : ℚ) + 25) * ((p563_T N (j + 1 + 1) (j + 1 + 1) : ℤ) : ℚ)
            - 9 * ((j : ℚ) + 2) * ((p563_T N (j + 1) (j + 1) : ℤ) : ℚ) := by
        have h0 := p563_c_rec N (j + 1) (by omega)
        rw [Nat.cast_add, Nat.cast_one] at h0
        have h0' : ((j : ℤ) + 3) * p563_T N (j + 1 + 1 + 1) (j + 1 + 1 + 1)
            = (10 * (j : ℤ) + 25) * p563_T N (j + 1 + 1) (j + 1 + 1)
              - 9 * ((j : ℤ) + 2) * p563_T N (j + 1) (j + 1) := by
          linear_combination h0
        exact_mod_cast h0'
      have hne : ((j : ℚ) + 3) ≠ 0 := by positivity
      have key : ((j : ℚ) + 3) * (4 * b (j + 1 + 1 + 1) - (9 * ((p563_T N (j + 1 + 1) (j + 1 + 1) : ℤ) : ℚ)
          - ((p563_T N (j + 1 + 1 + 1) (j + 1 + 1 + 1) : ℤ) : ℚ))) = 0 := by
        linear_combination 4 * hb + 2 * (5 * (j : ℚ) + 8) * i2 - 9 * ((j : ℚ) + 1) * i1 + r2 - 9 * r1
      rcases mul_eq_zero.mp key with h | h
      · exact absurd h hne
      · linarith

theorem p563_main1 (n : ℕ) (hn : 1 ≤ n) : 9 * a n - a (n + 1) = 2 * b n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 := p563_a_eq (k + 6) k (by omega)
  have h2 := p563_a_eq (k + 6) (k + 1) (by omega)
  have h3 := p563_b_eq (k + 6) k (by omega)
  linear_combination (9 / 2 : ℚ) * h1 - (1 / 2 : ℚ) * h2 - (1 / 2 : ℚ) * h3

-- MODULE 2: divisibility of a(n) by 2^(v2(n)+1)
theorem p563_W1 (v n k : ℕ) (hv : 2 ^ v ∣ n + 1) :
    2 ^ (v + 1) ∣ 2 ^ (k + 1) * (n + 1).choose (k + 1) := by
  obtain ⟨C, hC, h1⟩ : ∃ C, C = (n + 1).choose (k + 1) ∧ 2 ^ v ∣ C * (k + 1) := by
    refine ⟨_, rfl, ?_⟩
    rw [← Nat.add_one_mul_choose_eq n k]
    exact Dvd.dvd.mul_right hv _
  rw [← hC]
  obtain ⟨j, q, hq, hk⟩ := Nat.exists_eq_two_pow_mul_odd (show k + 1 ≠ 0 by omega)
  have hcop : Nat.Coprime (2 ^ v) q := Nat.Coprime.pow_left v (Nat.coprime_two_left.mpr hq)
  have hq1 : 0 < q := by
    obtain ⟨r, hr⟩ := hq
    omega
  have h2 : 2 ^ v ∣ C * 2 ^ j := by
    rw [hk, ← mul_assoc] at h1
    exact Nat.Coprime.dvd_of_dvd_mul_right hcop h1
  have hj : j < k + 1 := by
    have h3 : 2 ^ j ≤ k + 1 := by
      rw [hk]
      exact Nat.le_mul_of_pos_right _ hq1
    exact lt_of_lt_of_le Nat.lt_two_pow_self h3
  obtain ⟨d, hd⟩ : ∃ d, k + 1 = j + 1 + d := ⟨k - j, by omega⟩
  obtain ⟨c, hc⟩ := h2
  refine ⟨c * 2 ^ d, ?_⟩
  have e : 2 ^ (k + 1) * C = 2 * 2 ^ d * (C * 2 ^ j) := by
    rw [hd]
    ring
  rw [e, hc]
  ring

theorem p563_W2 (v n : ℕ) (hv : 2 ^ v ∣ n + 1) : ∀ k : ℕ,
    (2 : ℤ) ^ (v + 1) ∣ 2 ^ k * ((n.choose k : ℤ) - (-1) ^ k) := by
  intro k
  induction k with
  | zero =>
    rw [Nat.choose_zero_right, Nat.cast_one, pow_zero, pow_zero, sub_self, mul_zero]
    exact dvd_zero _
  | succ k ih =>
    have h1 : (2 : ℤ) ^ (v + 1) ∣ 2 ^ (k + 1) * ((n + 1).choose (k + 1) : ℤ) := by
      exact_mod_cast p563_W1 v n k hv
    have e : (2 : ℤ) ^ (k + 1) * ((n.choose (k + 1) : ℤ) - (-1) ^ (k + 1))
        = 2 ^ (k + 1) * ((n + 1).choose (k + 1) : ℤ) - 2 * (2 ^ k * ((n.choose k : ℤ) - (-1) ^ k)) := by
      rw [Nat.choose_succ_succ' n k, Nat.cast_add]
      ring
    rw [e]
    exact dvd_sub h1 (Dvd.dvd.mul_left ih 2)

theorem p563_W3 (v n : ℕ) (hv : 2 ^ v ∣ n + 1) (k : ℕ) :
    (2 : ℤ) ^ (v + 1 + 1) ∣ ((n.choose k : ℤ) * (n.choose k : ℤ) - 1) * 4 ^ k := by
  rcases k with _ | j
  · rw [Nat.choose_zero_right, Nat.cast_one, mul_one, sub_self, zero_mul]
    exact dvd_zero _
  · have h := p563_W2 v n hv (j + 1)
    have he : ((-1 : ℤ) ^ (j + 1)) * ((-1 : ℤ) ^ (j + 1)) = 1 := by
      rw [← mul_pow]
      norm_num
    have h4 : (4 : ℤ) ^ (j + 1) = 2 ^ (j + 1) * (2 * 2 ^ j) := by
      have h22 : (4 : ℤ) = 2 * 2 := by norm_num
      rw [h22, mul_pow]
      ring
    have e : ((n.choose (j + 1) : ℤ) * (n.choose (j + 1) : ℤ) - 1) * 4 ^ (j + 1)
        = (2 ^ (j + 1) * ((n.choose (j + 1) : ℤ) - (-1) ^ (j + 1)))
          * (2 * (2 ^ j * ((n.choose (j + 1) : ℤ) + (-1) ^ (j + 1)))) := by
      rw [h4]
      linear_combination ((2 : ℤ) ^ (j + 1) * (2 * 2 ^ j)) * he
    rw [e, pow_succ (2 : ℤ) (v + 1)]
    exact mul_dvd_mul h (dvd_mul_right 2 _)

theorem p563_H (v n : ℕ) (hv : 2 ^ v ∣ n + 1) : ∀ M : ℕ,
    (2 : ℤ) ^ (v + 1 + 1) ∣ 3 * p563_T M n n + 1 - 4 ^ M := by
  intro M
  induction M with
  | zero =>
    rw [p563_T_zero, mul_zero, zero_add, pow_zero, sub_self]
    exact dvd_zero _
  | succ M ih =>
    have e : 3 * p563_T (M + 1) n n + 1 - 4 ^ (M + 1) = (3 * p563_T M n n + 1 - 4 ^ M)
        + 3 * (((n.choose M : ℤ) * (n.choose M : ℤ) - 1) * 4 ^ M) := by
      rw [p563_T_succ]
      ring
    rw [e]
    exact dvd_add ih (Dvd.dvd.mul_left (p563_W3 v n hv M) 3)

theorem p563_nine (v : ℕ) : (2 : ℤ) ^ (v + 1 + 1) ∣ 9 ^ (2 ^ v) - 1 := by
  induction v with
  | zero => exact ⟨2, by norm_num⟩
  | succ v ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q * (2 ^ (v + 1) * q + 1), ?_⟩
    have hx : (9 : ℤ) ^ (2 ^ v) = 2 ^ (v + 1 + 1) * q + 1 := by linarith
    rw [pow_succ 2 v, pow_mul, hx]
    ring

theorem p563_pow_sub_one (d x : ℤ) (h : d ∣ x - 1) (q : ℕ) : d ∣ x ^ q - 1 := by
  induction q with
  | zero =>
    rw [pow_zero, sub_self]
    exact dvd_zero d
  | succ q ih =>
    have e : x ^ (q + 1) - 1 = (x ^ q - 1) * x + (x - 1) := by ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_right ih x) h

theorem p563_nine' (v n : ℕ) (hv : 2 ^ v ∣ n + 1) : (2 : ℤ) ^ (v + 1 + 1) ∣ 9 ^ (n + 1) - 1 := by
  obtain ⟨q, hq⟩ := hv
  rw [hq, pow_mul]
  exact p563_pow_sub_one _ _ (p563_nine v) q

theorem p563_four (v n : ℕ) (hv : 2 ^ v ∣ n + 1) : (2 : ℤ) ^ (v + 1 + 1) ∣ 4 ^ (n + 1) := by
  have h1 : 2 ^ v ≤ n + 1 := Nat.le_of_dvd (by omega) hv
  have h2 : v < 2 ^ v := Nat.lt_two_pow_self
  have h3 : v < n + 1 := lt_of_lt_of_le h2 h1
  have h4 : (4 : ℤ) ^ (n + 1) = 2 ^ (2 * (n + 1)) := by
    rw [pow_mul]
    norm_num
  rw [h4]
  exact pow_dvd_pow 2 (by omega)

theorem p563_main2 (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℤ, a n = (2 : ℚ) ^ (padicValNat 2 n + 1) * (m : ℚ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hv : 2 ^ padicValNat 2 (k + 1) ∣ k + 1 := pow_padicValNat_dvd
  generalize padicValNat 2 (k + 1) = v at hv ⊢
  have h1 := p563_H v k hv (k + 1)
  have h2 := p563_nine' v k hv
  have h3 := p563_four v k hv
  have h : (2 : ℤ) ^ (v + 1 + 1) ∣ 3 * (3 ^ (2 * k + 1) + p563_T (k + 1) k k) := by
    have e : 3 * (3 ^ (2 * k + 1) + p563_T (k + 1) k k)
        = (9 ^ (k + 1) - 1) + (3 * p563_T (k + 1) k k + 1 - 4 ^ (k + 1)) + 4 ^ (k + 1) := by
      have h9 : (9 : ℤ) ^ (k + 1) = 3 * 3 ^ (2 * k + 1) := by
        have h33 : (9 : ℤ) = 3 ^ 2 := by norm_num
        rw [h33, ← pow_mul]
        ring
      rw [h9]
      ring
    rw [e]
    exact dvd_add (dvd_add h2 h1) h3
  have hcop : IsCoprime ((2 : ℤ) ^ (v + 1 + 1)) 3 :=
    IsCoprime.pow_left (⟨-1, 1, by norm_num⟩ : IsCoprime (2 : ℤ) 3)
  obtain ⟨m, hm⟩ := IsCoprime.dvd_of_dvd_mul_left hcop h
  refine ⟨m, ?_⟩
  have ha := p563_a_eq (k + 1) k (by omega)
  have hm' : (3 : ℚ) ^ (2 * k + 1) + ((p563_T (k + 1) k k : ℤ) : ℚ) = 2 ^ (v + 1 + 1) * (m : ℚ) := by
    exact_mod_cast hm
  linear_combination (1 / 2 : ℚ) * ha + (1 / 2 : ℚ) * hm'

end OeisA369580Corrected

open OMA.S_oeis_a369580 OeisA369580Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a369580.main := by
  exact ⟨p563_main1, p563_main2⟩
