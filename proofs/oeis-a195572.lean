import OMAStatements.S_oeis_a195572

import Mathlib

/-!
# A195572: the order-9 recurrence and the generating function

The argument for the recurrence follows Bing Gao's proof for the companion entry A195571, as described in
issue 316794: P and Q satisfy u(n+6) = 10 u(n+3) + u(n); P(n+1) Q(n) − P(n) Q(n+1) = ±1, so P n and Q n are
coprime; P + Q is odd, even, odd for n ≡ 0, 1, 2 (mod 3), so the reduced numerator of (P² − Q²)/(2PQ) is
P² − Q² or its half, according to the residue of n modulo 3. From u₃ = 10u₂ + u₁ and u₂ = 10u₁ + u₀ one gets
u₃² = 101u₂² + 101u₁² − u₀², which gives the recurrence on each residue class. The generating function is then
checked coefficient by coefficient: for n ≥ 10 by the recurrence, for n ≤ 9 from the values b 0, …, b 9.
-/

namespace OeisA195572Corrected
open OMA.S_oeis_a195572

theorem p467_c1 (m : ℕ) : c (3 * m + 1) = 4 := by
  unfold c
  rw [if_neg (by omega), if_pos (by omega)]

theorem p467_c2 (m : ℕ) : c (3 * m + 2) = 1 := by
  unfold c
  rw [if_neg (by omega), if_neg (by omega)]

theorem p467_c3 (m : ℕ) : c (3 * m + 3) = 1 := by
  unfold c
  rw [if_neg (by omega), if_neg (by omega)]

theorem p467_c0 : c 0 = 1 := by
  unfold c
  rw [if_pos rfl]

theorem p467_P1 : P 1 = 1 := p467_c0

theorem p467_Prec (k : ℕ) : P (k + 2) = c (k + 1) * P (k + 1) + P k := rfl

theorem p467_Qrec (k : ℕ) : Q (k + 2) = c (k + 1) * Q (k + 1) + Q k := rfl

theorem p467_E1 (u : ℕ → ℕ) (hu : ∀ k, u (k + 2) = c (k + 1) * u (k + 1) + u k) (m : ℕ) :
    u (3 * m + 2) = 4 * u (3 * m + 1) + u (3 * m) := by
  rw [hu (3 * m), p467_c1 m]

theorem p467_E2 (u : ℕ → ℕ) (hu : ∀ k, u (k + 2) = c (k + 1) * u (k + 1) + u k) (m : ℕ) :
    u (3 * m + 3) = u (3 * m + 2) + u (3 * m + 1) := by
  rw [hu (3 * m + 1), p467_c2 m, one_mul]

theorem p467_E3 (u : ℕ → ℕ) (hu : ∀ k, u (k + 2) = c (k + 1) * u (k + 1) + u k) (m : ℕ) :
    u (3 * m + 4) = u (3 * m + 3) + u (3 * m + 2) := by
  rw [hu (3 * m + 2), p467_c3 m, one_mul]

theorem p467_step6 (u : ℕ → ℕ) (hu : ∀ k, u (k + 2) = c (k + 1) * u (k + 1) + u k) (n : ℕ) :
    u (n + 6) = 10 * u (n + 3) + u n := by
  have a1 := p467_E1 u hu
  have a2 := p467_E2 u hu
  have a3 := p467_E3 u hu
  obtain ⟨m, hm | hm | hm⟩ : ∃ m, n = 3 * m ∨ n = 3 * m + 1 ∨ n = 3 * m + 2 := ⟨n / 3, by omega⟩
  · subst hm
    have h2 := a1 m
    have h3 := a2 m
    have h4 := a3 m
    have h5 : u (3 * m + 5) = 4 * u (3 * m + 4) + u (3 * m + 3) := a1 (m + 1)
    have h6 : u (3 * m + 6) = u (3 * m + 5) + u (3 * m + 4) := a2 (m + 1)
    omega
  · subst hm
    have h3 := a2 m
    have h4 := a3 m
    have h5 : u (3 * m + 5) = 4 * u (3 * m + 4) + u (3 * m + 3) := a1 (m + 1)
    have h6 : u (3 * m + 6) = u (3 * m + 5) + u (3 * m + 4) := a2 (m + 1)
    have h7 : u (3 * m + 7) = u (3 * m + 6) + u (3 * m + 5) := a3 (m + 1)
    have e1 : 3 * m + 1 + 6 = 3 * m + 7 := by omega
    have e2 : 3 * m + 1 + 3 = 3 * m + 4 := by omega
    rw [e1, e2]
    omega
  · subst hm
    have h4 := a3 m
    have h5 : u (3 * m + 5) = 4 * u (3 * m + 4) + u (3 * m + 3) := a1 (m + 1)
    have h6 : u (3 * m + 6) = u (3 * m + 5) + u (3 * m + 4) := a2 (m + 1)
    have h7 : u (3 * m + 7) = u (3 * m + 6) + u (3 * m + 5) := a3 (m + 1)
    have h8 : u (3 * m + 8) = 4 * u (3 * m + 7) + u (3 * m + 6) := a1 (m + 2)
    have e1 : 3 * m + 2 + 6 = 3 * m + 8 := by omega
    have e2 : 3 * m + 2 + 3 = 3 * m + 5 := by omega
    rw [e1, e2]
    omega

theorem p467_P6 (n : ℕ) : (P (n + 6) : ℤ) = 10 * (P (n + 3) : ℤ) + (P n : ℤ) := by
  exact_mod_cast p467_step6 P p467_Prec n

theorem p467_Q6 (n : ℕ) : (Q (n + 6) : ℤ) = 10 * (Q (n + 3) : ℤ) + (Q n : ℤ) := by
  exact_mod_cast p467_step6 Q p467_Qrec n

theorem p467_sq (u0 u1 u2 u3 : ℤ) (h3 : u3 = 10 * u2 + u1) (h2 : u2 = 10 * u1 + u0) :
    u3 ^ 2 = 101 * u2 ^ 2 + 101 * u1 ^ 2 - u0 ^ 2 := by
  subst h3
  subst h2
  ring

theorem p467_Arec (m : ℕ) :
    (P (m + 9) : ℤ) ^ 2 - (Q (m + 9) : ℤ) ^ 2 =
      101 * ((P (m + 6) : ℤ) ^ 2 - (Q (m + 6) : ℤ) ^ 2) + 101 * ((P (m + 3) : ℤ) ^ 2 - (Q (m + 3) : ℤ) ^ 2)
        - ((P m : ℤ) ^ 2 - (Q m : ℤ) ^ 2) := by
  have hP := p467_sq (P m) (P (m + 3)) (P (m + 6)) (P (m + 9)) (p467_P6 (m + 3)) (p467_P6 m)
  have hQ := p467_sq (Q m) (Q (m + 3)) (Q (m + 6)) (Q (m + 9)) (p467_Q6 (m + 3)) (p467_Q6 m)
  rw [hP, hQ]
  ring

theorem p467_det (n : ℕ) : (P (n + 1) : ℤ) * (Q n : ℤ) - (P n : ℤ) * (Q (n + 1) : ℤ) = (-1) ^ (n + 1) := by
  induction n with
  | zero =>
    have a1 : P (0 + 1) = 1 := p467_P1
    have a2 : Q 0 = 0 := rfl
    have a3 : P 0 = 1 := rfl
    have a4 : Q (0 + 1) = 1 := rfl
    rw [a1, a2, a3, a4]
    norm_num only
  | succ n ih =>
    rw [p467_Prec n, p467_Qrec n, pow_succ, ← ih]
    push_cast
    ring

theorem p467_coprime (n : ℕ) : IsCoprime (P n : ℤ) (Q n : ℤ) := by
  have h := p467_det n
  have h2 : ((-1 : ℤ) ^ (n + 1)) * ((-1 : ℤ) ^ (n + 1)) = 1 := by
    rw [← mul_pow]
    norm_num
  refine ⟨-((-1 : ℤ) ^ (n + 1)) * (Q (n + 1) : ℤ), ((-1 : ℤ) ^ (n + 1)) * (P (n + 1) : ℤ), ?_⟩
  rw [← h] at h2 ⊢
  linear_combination h2

theorem p467_par (m : ℕ) : (P (3 * m) + Q (3 * m)) % 2 = 1 ∧ (P (3 * m + 1) + Q (3 * m + 1)) % 2 = 0 ∧
    (P (3 * m + 2) + Q (3 * m + 2)) % 2 = 1 := by
  induction m with
  | zero =>
    have a0 : P 0 = 1 := rfl
    have a1 : P 1 = 1 := p467_P1
    have a2 : P 2 = 4 * P 1 + P 0 := p467_E1 P p467_Prec 0
    have b0 : Q 0 = 0 := rfl
    have b1 : Q 1 = 1 := rfl
    have b2 : Q 2 = 4 * Q 1 + Q 0 := p467_E1 Q p467_Qrec 0
    show (P 0 + Q 0) % 2 = 1 ∧ (P 1 + Q 1) % 2 = 0 ∧ (P 2 + Q 2) % 2 = 1
    refine ⟨?_, ?_, ?_⟩ <;> omega
  | succ m ih =>
    obtain ⟨i0, i1, i2⟩ := ih
    have p2 := p467_E2 P p467_Prec m
    have p3 := p467_E3 P p467_Prec m
    have p4 : P (3 * m + 5) = 4 * P (3 * m + 4) + P (3 * m + 3) := p467_E1 P p467_Prec (m + 1)
    have q2 := p467_E2 Q p467_Qrec m
    have q3 := p467_E3 Q p467_Qrec m
    have q4 : Q (3 * m + 5) = 4 * Q (3 * m + 4) + Q (3 * m + 3) := p467_E1 Q p467_Qrec (m + 1)
    have e : 3 * (m + 1) = 3 * m + 3 := by ring
    have e1 : 3 * (m + 1) + 1 = 3 * m + 4 := by ring
    have e2 : 3 * (m + 1) + 2 = 3 * m + 5 := by ring
    rw [e1, e2, e]
    refine ⟨?_, ?_, ?_⟩ <;> omega

theorem p467_Ppos (n : ℕ) : 0 < P n ∧ 0 < P (n + 1) := by
  induction n with
  | zero =>
    have a0 : P 0 = 1 := rfl
    have a1 : P (0 + 1) = 1 := p467_P1
    constructor <;> omega
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [p467_Prec n]
    exact Nat.add_pos_right _ ih.1

theorem p467_Qpos (n : ℕ) : 0 < Q (n + 1) ∧ 0 < Q (n + 2) := by
  induction n with
  | zero =>
    have b0 : Q 0 = 0 := rfl
    have b1 : Q (0 + 1) = 1 := rfl
    have b2 : Q (0 + 2) = 4 * Q (0 + 1) + Q 0 := p467_E1 Q p467_Qrec 0
    constructor <;> omega
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [p467_Qrec (n + 1)]
    exact Nat.add_pos_right _ ih.1

theorem p467_copA (p q : ℤ) (hc : IsCoprime p q) : IsCoprime (p ^ 2 - q ^ 2) (p * q) := by
  obtain ⟨x, y, h⟩ := hc
  refine IsCoprime.mul_right ⟨-(y ^ 2), x ^ 2 * p + 2 * x * y * q + y ^ 2 * p, ?_⟩
    ⟨x ^ 2, x ^ 2 * q + 2 * x * y * p + y ^ 2 * q, ?_⟩
  · linear_combination (x * p + y * q + 1) * h
  · linear_combination (x * p + y * q + 1) * h

theorem p467_num_odd (p q j : ℤ) (hp : 0 < p) (hq : 0 < q) (hc : IsCoprime p q) (hj : p + q = 2 * j + 1) :
    (((p : ℚ) ^ 2 - (q : ℚ) ^ 2) / (2 * (p : ℚ) * (q : ℚ))).num = p ^ 2 - q ^ 2 := by
  have h2 : IsCoprime (p ^ 2 - q ^ 2) 2 :=
    ⟨1, -(2 * j ^ 2 + 2 * j - q * (2 * j + 1)), by linear_combination (p + q + 2 * j + 1 - 2 * q) * hj⟩
  have hcop : IsCoprime (p ^ 2 - q ^ 2) (2 * (p * q)) := IsCoprime.mul_right h2 (p467_copA p q hc)
  have hpos : (0 : ℤ) < 2 * (p * q) := by positivity
  have e : ((p : ℚ) ^ 2 - (q : ℚ) ^ 2) / (2 * (p : ℚ) * (q : ℚ)) =
      ((p ^ 2 - q ^ 2 : ℤ) : ℚ) / ((2 * (p * q) : ℤ) : ℚ) := by
    push_cast
    ring
  rw [e]
  exact Rat.num_div_eq_of_coprime hpos (Int.isCoprime_iff_gcd_eq_one.mp hcop)

theorem p467_num_even (p q j : ℤ) (hp : 0 < p) (hq : 0 < q) (hc : IsCoprime p q) (hj : p + q = 2 * j) :
    2 * (((p : ℚ) ^ 2 - (q : ℚ) ^ 2) / (2 * (p : ℚ) * (q : ℚ))).num = p ^ 2 - q ^ 2 := by
  have hA : p ^ 2 - q ^ 2 = j * (p - q) * 2 := by linear_combination (p - q) * hj
  have hcop : IsCoprime (j * (p - q)) (p * q) := by
    have h := p467_copA p q hc
    rw [hA] at h
    exact IsCoprime.of_mul_left_left h
  have hpos : (0 : ℤ) < p * q := by positivity
  have hA' : (p : ℚ) ^ 2 - (q : ℚ) ^ 2 = (j : ℚ) * ((p : ℚ) - (q : ℚ)) * 2 := by exact_mod_cast hA
  have e : ((p : ℚ) ^ 2 - (q : ℚ) ^ 2) / (2 * (p : ℚ) * (q : ℚ)) =
      ((j * (p - q) : ℤ) : ℚ) / ((p * q : ℤ) : ℚ) := by
    rw [hA']
    push_cast
    ring
  rw [e, Rat.num_div_eq_of_coprime hpos (Int.isCoprime_iff_gcd_eq_one.mp hcop), hA]
  ring

theorem p467_bA (n : ℕ) (hn : 1 ≤ n) :
    (n % 3 = 1 → 2 * b n = (P n : ℤ) ^ 2 - (Q n : ℤ) ^ 2) ∧ (n % 3 ≠ 1 → b n = (P n : ℤ) ^ 2 - (Q n : ℤ) ^ 2) := by
  have hp : (0 : ℤ) < (P n : ℤ) := by exact_mod_cast (p467_Ppos n).1
  have hq : (0 : ℤ) < (Q n : ℤ) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact_mod_cast (p467_Qpos k).1
  have hc := p467_coprime n
  obtain ⟨i0, i1, i2⟩ := p467_par (n / 3)
  constructor
  · intro h
    have e : 3 * (n / 3) + 1 = n := by omega
    rw [e] at i1
    have hj : (P n : ℤ) + (Q n : ℤ) = 2 * (((P n + Q n) / 2 : ℕ) : ℤ) := by
      have h2 : P n + Q n = 2 * ((P n + Q n) / 2) := by omega
      exact_mod_cast h2
    have h3 := p467_num_even _ _ _ hp hq hc hj
    simp only [Int.cast_natCast] at h3
    exact h3
  · intro h
    have hpar : (P n + Q n) % 2 = 1 := by
      have h02 : n % 3 = 0 ∨ n % 3 = 2 := by omega
      rcases h02 with h0 | h2
      · have e : 3 * (n / 3) = n := by omega
        rw [e] at i0
        exact i0
      · have e : 3 * (n / 3) + 2 = n := by omega
        rw [e] at i2
        exact i2
    have hj : (P n : ℤ) + (Q n : ℤ) = 2 * (((P n + Q n) / 2 : ℕ) : ℤ) + 1 := by
      have h2 : P n + Q n = 2 * ((P n + Q n) / 2) + 1 := by omega
      exact_mod_cast h2
    have h3 := p467_num_odd _ _ _ hp hq hc hj
    simp only [Int.cast_natCast] at h3
    exact h3

theorem p467_b0 : b 0 = 0 := by
  unfold b
  have h : Q 0 = 0 := rfl
  rw [h, Nat.cast_zero, mul_zero, div_zero, Rat.num_zero]

theorem p467_PQv : P 1 = 1 ∧ P 2 = 5 ∧ P 3 = 6 ∧ P 4 = 11 ∧ P 5 = 50 ∧ P 6 = 61 ∧ P 7 = 111 ∧ P 8 = 505 ∧ P 9 = 616 ∧
    Q 1 = 1 ∧ Q 2 = 4 ∧ Q 3 = 5 ∧ Q 4 = 9 ∧ Q 5 = 41 ∧ Q 6 = 50 ∧ Q 7 = 91 ∧ Q 8 = 414 ∧ Q 9 = 505 := by
  have p0 : P 0 = 1 := rfl
  have p1 : P 1 = 1 := p467_P1
  have q0 : Q 0 = 0 := rfl
  have q1 : Q 1 = 1 := rfl
  have p2 : P 2 = 4 * P 1 + P 0 := p467_E1 P p467_Prec 0
  have p3 : P 3 = P 2 + P 1 := p467_E2 P p467_Prec 0
  have p4 : P 4 = P 3 + P 2 := p467_E3 P p467_Prec 0
  have p5 : P 5 = 4 * P 4 + P 3 := p467_E1 P p467_Prec 1
  have p6 : P 6 = P 5 + P 4 := p467_E2 P p467_Prec 1
  have p7 : P 7 = P 6 + P 5 := p467_E3 P p467_Prec 1
  have p8 : P 8 = 4 * P 7 + P 6 := p467_E1 P p467_Prec 2
  have p9 : P 9 = P 8 + P 7 := p467_E2 P p467_Prec 2
  have q2 : Q 2 = 4 * Q 1 + Q 0 := p467_E1 Q p467_Qrec 0
  have q3 : Q 3 = Q 2 + Q 1 := p467_E2 Q p467_Qrec 0
  have q4 : Q 4 = Q 3 + Q 2 := p467_E3 Q p467_Qrec 0
  have q5 : Q 5 = 4 * Q 4 + Q 3 := p467_E1 Q p467_Qrec 1
  have q6 : Q 6 = Q 5 + Q 4 := p467_E2 Q p467_Qrec 1
  have q7 : Q 7 = Q 6 + Q 5 := p467_E3 Q p467_Qrec 1
  have q8 : Q 8 = 4 * Q 7 + Q 6 := p467_E1 Q p467_Qrec 2
  have q9 : Q 9 = Q 8 + Q 7 := p467_E2 Q p467_Qrec 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p467_b1 : b 1 = 0 := by
  have hv := p467_PQv
  have h := (p467_bA 1 (by omega)).1 (by omega)
  rw [hv.1, hv.2.2.2.2.2.2.2.2.2.1] at h
  norm_num only at h
  linarith

theorem p467_b2 : b 2 = 9 := by
  have hv := p467_PQv
  have h := (p467_bA 2 (by omega)).2 (by omega)
  rw [hv.2.1, hv.2.2.2.2.2.2.2.2.2.2.1] at h
  norm_num only at h
  linarith

theorem p467_b3 : b 3 = 11 := by
  have hv := p467_PQv
  have h := (p467_bA 3 (by omega)).2 (by omega)
  rw [hv.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.1] at h
  norm_num only at h
  linarith

theorem p467_b4 : b 4 = 20 := by
  have hv := p467_PQv
  have h := (p467_bA 4 (by omega)).1 (by omega)
  rw [hv.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
  norm_num only at h
  linarith

theorem p467_b5 : b 5 = 819 := by
  have hv := p467_PQv
  have h := (p467_bA 5 (by omega)).2 (by omega)
  rw [hv.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
  norm_num only at h
  linarith

theorem p467_b6 : b 6 = 1221 := by
  have hv := p467_PQv
  have h := (p467_bA 6 (by omega)).2 (by omega)
  rw [hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
  norm_num only at h
  linarith

theorem p467_b7 : b 7 = 2020 := by
  have hv := p467_PQv
  have h := (p467_bA 7 (by omega)).1 (by omega)
  rw [hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
  norm_num only at h
  linarith

theorem p467_b8 : b 8 = 83629 := by
  have hv := p467_PQv
  have h := (p467_bA 8 (by omega)).2 (by omega)
  rw [hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
  norm_num only at h
  linarith

theorem p467_b9 : b 9 = 124431 := by
  have hv := p467_PQv
  have h := (p467_bA 9 (by omega)).2 (by omega)
  rw [hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at h
  norm_num only at h
  linarith

theorem p467_rec (k : ℕ) : b (k + 10) = 101 * b (k + 7) + 101 * b (k + 4) - b (k + 1) := by
  have hA := p467_Arec (k + 1)
  have h10 := p467_bA (k + 10) (by omega)
  have h7 := p467_bA (k + 7) (by omega)
  have h4 := p467_bA (k + 4) (by omega)
  have h1 := p467_bA (k + 1) (by omega)
  have e9 : k + 1 + 9 = k + 10 := by omega
  have e6 : k + 1 + 6 = k + 7 := by omega
  have e3 : k + 1 + 3 = k + 4 := by omega
  rw [e9, e6, e3] at hA
  by_cases h : (k + 1) % 3 = 1
  · have a10 := h10.1 (by omega)
    have a7 := h7.1 (by omega)
    have a4 := h4.1 (by omega)
    have a1 := h1.1 h
    linarith
  · have a10 := h10.2 (by omega)
    have a7 := h7.2 (by omega)
    have a4 := h4.2 (by omega)
    have a1 := h1.2 h
    linarith

theorem p467_gf : (PowerSeries.mk b : PowerSeries ℤ) * (PowerSeries.X ^ 9 - 101 * PowerSeries.X ^ 6 - 101 * PowerSeries.X ^ 3 + 1) =
    -PowerSeries.X ^ 2 * (PowerSeries.X ^ 7 - PowerSeries.X ^ 6 - 110 * PowerSeries.X ^ 4 + 90 * PowerSeries.X ^ 3
      - 20 * PowerSeries.X ^ 2 - 11 * PowerSeries.X - 9) := by
  have hC : ∀ d : ℕ, [d.AtLeastTwo] → (OfNat.ofNat d : PowerSeries ℤ) = PowerSeries.C (OfNat.ofNat d) :=
    fun d _ => (map_ofNat PowerSeries.C d).symm
  have h1 : ((PowerSeries.X ^ 9 - 101 * PowerSeries.X ^ 6 - 101 * PowerSeries.X ^ 3 + 1) : PowerSeries ℤ) =
      PowerSeries.X ^ 9 - PowerSeries.C 101 * PowerSeries.X ^ 6 - PowerSeries.C 101 * PowerSeries.X ^ 3 + 1 := by
    rw [← hC 101]
  have h2 : (-PowerSeries.X ^ 2 * (PowerSeries.X ^ 7 - PowerSeries.X ^ 6 - 110 * PowerSeries.X ^ 4 + 90 * PowerSeries.X ^ 3
      - 20 * PowerSeries.X ^ 2 - 11 * PowerSeries.X - 9) : PowerSeries ℤ) =
      -PowerSeries.X ^ 9 + PowerSeries.X ^ 8 + PowerSeries.X ^ 6 * PowerSeries.C 110 - PowerSeries.X ^ 5 * PowerSeries.C 90
        + PowerSeries.X ^ 4 * PowerSeries.C 20 + PowerSeries.X ^ 3 * PowerSeries.C 11 + PowerSeries.X ^ 2 * PowerSeries.C 9 := by
    rw [← hC 110, ← hC 90, ← hC 20, ← hC 11, ← hC 9]
    ring
  rw [h1, h2, mul_add, mul_sub, mul_sub, mul_one,
    mul_left_comm (PowerSeries.mk b) (PowerSeries.C 101) (PowerSeries.X ^ 6),
    mul_left_comm (PowerSeries.mk b) (PowerSeries.C 101) (PowerSeries.X ^ 3)]
  ext n
  simp only [map_add, map_sub, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow,
    PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 10 with h | h
  · interval_cases n <;> norm_num only [p467_b0, p467_b1, p467_b2, p467_b3, p467_b4, p467_b5, p467_b6, p467_b7, p467_b8, p467_b9, if_true, if_false]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
    have e9 : k + 10 - 9 = k + 1 := by omega
    have e6 : k + 10 - 6 = k + 4 := by omega
    have e3 : k + 10 - 3 = k + 7 := by omega
    have hr := p467_rec k
    simp only [e9, e6, e3, if_pos (show 9 ≤ k + 10 by omega), if_pos (show 6 ≤ k + 10 by omega),
      if_pos (show 3 ≤ k + 10 by omega), if_neg (show ¬ k + 10 = 9 by omega), if_neg (show ¬ k + 10 = 8 by omega),
      if_neg (show ¬ k + 10 = 6 by omega), if_neg (show ¬ k + 10 = 5 by omega), if_neg (show ¬ k + 10 = 4 by omega),
      if_neg (show ¬ k + 10 = 3 by omega), if_neg (show ¬ k + 10 = 2 by omega), zero_mul]
    linarith

end OeisA195572Corrected

open OMA.S_oeis_a195572 OeisA195572Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a195572.main := by
  refine ⟨?_, p467_gf⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
  have e9 : k + 10 - 9 = k + 1 := by omega
  have e6 : k + 10 - 6 = k + 4 := by omega
  have e3 : k + 10 - 3 = k + 7 := by omega
  rw [e9, e6, e3]
  exact p467_rec k
