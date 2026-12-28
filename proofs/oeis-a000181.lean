import OMAStatements.S_oeis_a000181

import Mathlib

/-!
# A000181: Mathar's recurrence and van Hoeij's congruence

Let W_0 = 2, W_1 = 1 + 2X, W_(n+2) = (1 + 2X) W_(n+1) − X² W_n, c(n,i) = [X^i] W_n; then a(n) = Σ_i (−1)^i C(i,4) c(n,i) (n−i)!.
Congruence: W_(n+2p) = W_p W_(n+p) − X^(2p) W_n and W_p ≡ 1 + 2X^p (mod p); taking coefficients, the terms with a factorial
of a number ≥ p vanish mod p and the shifted sums give −2a(n+p) − a(n), using p | C(p+x,4) − C(x,4).
Recurrence: U_n = Σ c(n,i)(n−i)! X^i satisfies a three-term recurrence in n and a second-order differential equation;
for the Taylor coefficients at −1 these give two families of relations, and Mathar's left-hand side is an explicit
linear combination of 19 instances.
-/

namespace OeisA000181Corrected
open OMA.S_oeis_a000181

-- MODULE 1: the Lucas-type polynomials W and their coefficients
noncomputable def p513_W : ℕ → Polynomial ℤ
  | 0 => Polynomial.C 2
  | 1 => 1 + Polynomial.C 2 * Polynomial.X
  | (n + 2) => (1 + Polynomial.C 2 * Polynomial.X) * p513_W (n + 1) - Polynomial.X ^ 2 * p513_W n

theorem p513_W_rec (n : ℕ) : p513_W (n + 2) =
    p513_W (n + 1) + Polynomial.C 2 * (Polynomial.X * p513_W (n + 1)) - Polynomial.X ^ 2 * p513_W n := by
  rw [p513_W]; ring

theorem p513_c0 (n : ℕ) : (p513_W (n + 2)).coeff 0 = (p513_W (n + 1)).coeff 0 := by
  rw [p513_W_rec]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero,
    Polynomial.coeff_X_pow_mul']
  norm_num

theorem p513_c1 (n : ℕ) :
    (p513_W (n + 2)).coeff 1 = (p513_W (n + 1)).coeff 1 + 2 * (p513_W (n + 1)).coeff 0 := by
  have h := Polynomial.coeff_X_mul (p513_W (n + 1)) 0
  rw [zero_add] at h
  rw [p513_W_rec]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, h,
    Polynomial.coeff_X_pow_mul']
  norm_num

theorem p513_c2 (n i : ℕ) : (p513_W (n + 2)).coeff (i + 2) =
    (p513_W (n + 1)).coeff (i + 2) + 2 * (p513_W (n + 1)).coeff (i + 1) - (p513_W n).coeff i := by
  have h := Polynomial.coeff_X_mul (p513_W (n + 1)) (i + 1)
  rw [p513_W_rec]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, h,
    Polynomial.coeff_X_pow_mul]

theorem p513_pascal (B k : ℕ) :
    2 * ((B + 3).choose (k + 2) : ℤ) - ((B + 2).choose (k + 2) : ℤ) =
      (2 * ((B + 1).choose (k + 2) : ℤ) - (B.choose (k + 2) : ℤ))
      + 2 * (2 * ((B + 2).choose (k + 1) : ℤ) - ((B + 1).choose (k + 1) : ℤ))
      - (2 * ((B + 1).choose k : ℤ) - (B.choose k : ℤ)) := by
  have e1 : ((B + 1).choose (k + 1) : ℤ) = (B.choose k : ℤ) + (B.choose (k + 1) : ℤ) := by
    exact_mod_cast Nat.choose_succ_succ' B k
  have e2 : ((B + 1).choose (k + 2) : ℤ) = (B.choose (k + 1) : ℤ) + (B.choose (k + 2) : ℤ) := by
    exact_mod_cast Nat.choose_succ_succ' B (k + 1)
  have e3 : ((B + 2).choose (k + 2) : ℤ) = ((B + 1).choose (k + 1) : ℤ) + ((B + 1).choose (k + 2) : ℤ) := by
    exact_mod_cast Nat.choose_succ_succ' (B + 1) (k + 1)
  have e4 : ((B + 2).choose (k + 1) : ℤ) = ((B + 1).choose k : ℤ) + ((B + 1).choose (k + 1) : ℤ) := by
    exact_mod_cast Nat.choose_succ_succ' (B + 1) k
  have e5 : ((B + 3).choose (k + 2) : ℤ) = ((B + 2).choose (k + 1) : ℤ) + ((B + 2).choose (k + 2) : ℤ) := by
    exact_mod_cast Nat.choose_succ_succ' (B + 2) (k + 1)
  linarith

theorem p513_cmain : ∀ n : ℕ, ∀ i : ℕ, (n < i → (p513_W n).coeff i = 0) ∧ (i = n → (p513_W n).coeff i = 2) ∧
    (∀ d : ℕ, n = d + i + 1 →
      (p513_W n).coeff i = 2 * ((2 * d + i + 2).choose i : ℤ) - ((2 * d + i + 1).choose i : ℤ)) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    intro i
    refine ⟨fun h => ?_, fun h => ?_, fun d h => ?_⟩
    · rw [p513_W, Polynomial.coeff_C, if_neg (by omega)]
    · rw [h, p513_W, Polynomial.coeff_C_zero]
    · omega
  | one =>
    intro i
    have hX : ((Polynomial.X : Polynomial ℤ)).coeff 0 = 0 := Polynomial.coeff_X_zero
    refine ⟨fun h => ?_, fun h => ?_, fun d h => ?_⟩
    · rw [p513_W, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_one, Polynomial.coeff_X,
        if_neg (by omega), if_neg (by omega)]
      norm_num
    · rw [h, p513_W, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_one, Polynomial.coeff_X_one,
        if_neg (by omega)]
      norm_num
    · have hi : i = 0 := by omega
      have hd : d = 0 := by omega
      subst hi; subst hd
      rw [p513_W, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_one_zero, hX]
      norm_num
  | more n ih0 ih1 =>
    intro i
    rcases i with _ | _ | k
    · refine ⟨fun h => by omega, fun h => by omega, fun d h => ?_⟩
      rw [p513_c0, (ih1 0).2.2 n (by omega)]
      simp only [Nat.choose_zero_right]
    · refine ⟨fun h => by omega, fun h => by omega, fun d h => ?_⟩
      have hd : d = n := by omega
      subst hd
      rw [p513_c1, (ih1 0).2.2 d (by omega)]
      rcases d with _ | e
      · rw [(ih1 1).2.1 (by omega)]
        simp only [Nat.choose_zero_right, Nat.choose_one_right, zero_add]
        norm_num
      · rw [(ih1 1).2.2 e (by omega)]
        simp only [Nat.choose_zero_right, Nat.choose_one_right, zero_add]
        push_cast
        ring
    · refine ⟨fun h => ?_, fun h => ?_, fun d h => ?_⟩
      · rw [p513_c2, (ih1 (k + 2)).1 (by omega), (ih1 (k + 1)).1 (by omega), (ih0 k).1 (by omega)]
        norm_num
      · rw [p513_c2, (ih1 (k + 2)).1 (by omega), (ih1 (k + 1)).2.1 (by omega), (ih0 k).2.1 (by omega)]
        norm_num
      · obtain ⟨B, hB⟩ : ∃ B, B = 2 * d + k + 1 := ⟨_, rfl⟩
        have h0 := (ih0 k).2.2 d (by omega)
        have h1 := (ih1 (k + 1)).2.2 d (by omega)
        have hp := p513_pascal B k
        rw [show 2 * d + k + 2 = B + 1 by omega, show 2 * d + k + 1 = B by omega] at h0
        rw [show 2 * d + (k + 1) + 2 = B + 2 by omega, show 2 * d + (k + 1) + 1 = B + 1 by omega] at h1
        have g1 : (2 * d + (k + 1 + 1) + 2).choose (k + 1 + 1) = (B + 3).choose (k + 2) := by
          rw [show 2 * d + (k + 1 + 1) + 2 = B + 3 by omega]
        have g2 : (2 * d + (k + 1 + 1) + 1).choose (k + 1 + 1) = (B + 2).choose (k + 2) := by
          rw [show 2 * d + (k + 1 + 1) + 1 = B + 2 by omega]
        rw [p513_c2, h0, h1, g1, g2]
        rcases d with _ | e
        · rw [(ih1 (k + 2)).2.1 (by omega)]
          have s1 : B.choose (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have s2 : (B + 1).choose (k + 2) = 1 := by
            rw [show B + 1 = k + 2 by omega]; exact Nat.choose_self _
          rw [s1, s2] at hp
          push_cast at hp
          linarith
        · have h2 := (ih1 (k + 2)).2.2 e (by omega)
          rw [show 2 * e + (k + 2) + 2 = B + 1 by omega, show 2 * e + (k + 2) + 1 = B by omega] at h2
          rw [h2]
          linarith

-- MODULE 2: Lucas addition formula and W_p modulo p
theorem p513_cas {R : Type*} [CommRing R] (S N : R) (V : ℕ → R) (h : ∀ n, V (n + 2) = S * V (n + 1) - N * V n)
    (j k : ℕ) :
    V k * V (k + j + 2) - V (k + 1) * V (k + j + 1) = N ^ k * (V 0 * V (j + 2) - V 1 * V (j + 1)) := by
  induction k with
  | zero => simp only [zero_add, pow_zero, one_mul]
  | succ k ih =>
    have e1 : V (k + 1 + j + 2) = S * V (k + 1 + j + 1) - N * V (k + j + 1) := by
      have := h (k + j + 1)
      rw [show k + j + 1 + 2 = k + 1 + j + 2 by omega, show k + j + 1 + 1 = k + 1 + j + 1 by omega] at this
      exact this
    have e2 : V (k + 1 + 1) = S * V (k + 1) - N * V k := h k
    rw [show k + j + 2 = k + 1 + j + 1 by omega] at ih
    linear_combination N * ih + V (k + 1) * e1 - V (k + 1 + j + 1) * e2

theorem p513_ladd {R : Type*} [CommRing R] (S N : R) (V : ℕ → R) (h : ∀ n, V (n + 2) = S * V (n + 1) - N * V n)
    (h0 : V 0 = 2) (h1 : V 1 = S) (k : ℕ) : ∀ j : ℕ, V (2 * k + j) = V k * V (k + j) - N ^ k * V j := by
  induction k with
  | zero =>
    intro j
    simp only [Nat.mul_zero, zero_add, pow_zero, one_mul, h0]
    ring
  | succ k ih =>
    intro j
    have a := ih (j + 2)
    have c := p513_cas S N V h j k
    have r := h j
    rw [show 2 * (k + 1) + j = 2 * k + (j + 2) by omega, show k + 1 + j = k + j + 1 by omega]
    rw [show k + (j + 2) = k + j + 2 by omega] at a
    rw [h0, h1] at c
    linear_combination a + c + N ^ k * r

theorem p513_Wadd (k j : ℕ) :
    p513_W (2 * k + j) = p513_W k * p513_W (k + j) - Polynomial.X ^ (2 * k) * p513_W j := by
  have h := p513_ladd (1 + Polynomial.C 2 * Polynomial.X) ((Polynomial.X : Polynomial ℤ) ^ 2) p513_W
    (fun n => by rw [p513_W]) (by rw [p513_W]; exact Polynomial.C_ofNat 2) (by rw [p513_W]) k j
  rw [← pow_mul] at h
  exact h

theorem p513_c3 (n i : ℕ) (hn : 1 ≤ n) (hi : i ≤ n) :
    (2 * (n : ℤ) - (i : ℤ)) * (p513_W n).coeff i = 2 * (n : ℤ) * ((2 * n - i).choose i : ℤ) := by
  rcases Nat.eq_or_lt_of_le hi with h | h
  · subst h
    rw [(p513_cmain i i).2.1 rfl, show 2 * i - i = i by omega, Nat.choose_self]
    push_cast
    ring
  · obtain ⟨d, hd⟩ : ∃ d, n = d + i + 1 := ⟨n - i - 1, by omega⟩
    have e : ((2 * d + i + 1).choose i : ℤ) * (2 * (d : ℤ) + (i : ℤ) + 2)
        = ((2 * d + i + 2).choose i : ℤ) * (2 * (d : ℤ) + 2) := by
      have := Nat.choose_mul_succ_eq (2 * d + i + 1) i
      rw [show 2 * d + i + 1 + 1 - i = 2 * d + 2 by omega] at this
      exact_mod_cast this
    rw [(p513_cmain n i).2.2 d hd, show 2 * n - i = 2 * d + i + 2 by omega, hd]
    push_cast
    linear_combination -e

theorem p513_Wp (p : ℕ) (hp : p.Prime) : ∃ G : Polynomial ℤ,
    p513_W p = 1 + Polynomial.C 2 * Polynomial.X ^ p + Polynomial.C (p : ℤ) * G := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hd : Polynomial.C (p : ℤ) ∣ p513_W p - 1 - Polynomial.C 2 * Polynomial.X ^ p := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    rcases lt_trichotomy i p with h | h | h
    · rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        rw [(p513_cmain p 0).2.2 (p - 1) (by omega), if_pos rfl, if_neg (by omega)]
        simp only [Nat.choose_zero_right]
        norm_num
      · rw [if_neg (by omega), if_neg (by omega)]
        have h3 := p513_c3 p i hp1 h.le
        have h4 : (p : ℤ) ∣ (2 * (p : ℤ) - (i : ℤ)) * (p513_W p).coeff i :=
          ⟨2 * ((2 * p - i).choose i : ℤ), by linear_combination h3⟩
        rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h4 with h5 | h5
        · exfalso
          obtain ⟨z, hz⟩ := h5
          have h6 : (p : ℤ) ∣ (i : ℤ) := ⟨2 - z, by linear_combination -hz⟩
          have h7 := Nat.le_of_dvd h0 (Int.natCast_dvd_natCast.mp h6)
          omega
        · simpa only [mul_zero, sub_zero] using h5
    · subst h
      rw [(p513_cmain i i).2.1 rfl, if_neg (by omega), if_pos rfl]
      norm_num
    · rw [(p513_cmain p i).1 h, if_neg (by omega), if_neg (by omega)]
      norm_num
  obtain ⟨G, hG⟩ := hd
  exact ⟨G, by linear_combination hG⟩

-- MODULE 3: the integer form of a(n)
noncomputable def p513_F (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (i.choose 4 : ℤ) * (p513_W n).coeff i * ((n - i).factorial : ℤ)

theorem p513_link (m : ℕ) : a (m + 4) = (p513_F (m + 4) : ℚ) := by
  have hk : m + 4 - 4 = m := by omega
  unfold a tri p513_F
  rw [if_neg (by omega), hk, show m + 4 + 1 = 4 + (m + 1) by omega, Finset.sum_range_add _ 4 (m + 1),
    Finset.sum_eq_zero (s := Finset.range 4), zero_add, Int.cast_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ m := by have := Finset.mem_range.mp hj; omega
    have h3 := p513_c3 (m + 4) (4 + j) (by omega) (by omega)
    have h3q : (2 * ((m : ℚ) + 4) - (4 + (j : ℚ))) * ((p513_W (m + 4)).coeff (4 + j) : ℚ)
        = 2 * ((m : ℚ) + 4) * ((2 * (m + 4) - (4 + j)).choose (4 + j) : ℚ) := by exact_mod_cast h3
    have hD : ((m : ℚ) + 4) + (m : ℚ) - (j : ℚ) ≠ 0 := by
      have h1 : (j : ℚ) ≤ (m : ℚ) := by exact_mod_cast hj'
      have h2 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      linarith
    have hc : ((p513_W (m + 4)).coeff (4 + j) : ℚ)
        = 2 * ((m : ℚ) + 4) * ((2 * (m + 4) - (4 + j)).choose (4 + j) : ℚ) / (((m : ℚ) + 4) + (m : ℚ) - (j : ℚ)) := by
      rw [eq_div_iff hD]; linear_combination h3q
    rw [show m + 4 - m = 4 by omega, show m + 4 + m - j = 2 * (m + 4) - (4 + j) by omega,
      show m + 4 - (4 + j) = m - j by omega, pow_add]
    push_cast
    rw [hc]
    ring
  · intro i hi
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
    push_cast
    ring

-- MODULE 4: van Hoeij's congruence
theorem p513_shift (s N : ℕ) (g q : ℕ → ℤ) :
    ∑ i ∈ Finset.range (s + N), g i * (if s ≤ i then q (i - s) else 0) = ∑ x ∈ Finset.range N, g (s + x) * q x := by
  rw [Finset.sum_range_add]
  have h1 : ∑ i ∈ Finset.range s, g i * (if s ≤ i then q (i - s) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (by have := Finset.mem_range.mp hi; omega), mul_zero]
  rw [h1, zero_add]
  apply Finset.sum_congr rfl
  intro x _
  rw [if_pos (Nat.le_add_right s x), Nat.add_sub_cancel_left]

theorem p513_ch4 (p x : ℕ) (hp : p.Prime) (h3 : 3 < p) :
    (p : ℤ) ∣ ((p + x).choose 4 : ℤ) - (x.choose 4 : ℤ) := by
  have e : (p + x).choose 4 = x.choose 4 + p.choose 1 * x.choose 3 + p.choose 2 * x.choose 2
      + p.choose 3 * x.choose 1 + p.choose 4 * x.choose 0 := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right]
    norm_num
  have h5 : 4 < p := by
    rcases Nat.lt_or_ge 4 p with h | h
    · exact h
    · have h6 : p = 4 := by omega
      rw [h6] at hp
      exact absurd hp (by norm_num)
  obtain ⟨k1, h1⟩ := hp.dvd_choose_self (k := 1) (by omega) (by omega)
  obtain ⟨k2, h2⟩ := hp.dvd_choose_self (k := 2) (by omega) (by omega)
  obtain ⟨k3, h3'⟩ := hp.dvd_choose_self (k := 3) (by omega) (by omega)
  obtain ⟨k4, h4⟩ := hp.dvd_choose_self (k := 4) (by omega) (by omega)
  rw [e, h1, h2, h3', h4]
  refine ⟨(k1 : ℤ) * (x.choose 3 : ℤ) + (k2 : ℤ) * (x.choose 2 : ℤ) + (k3 : ℤ) * (x.choose 1 : ℤ)
    + (k4 : ℤ) * (x.choose 0 : ℤ), ?_⟩
  push_cast
  ring

theorem p513_Fcong (p n : ℕ) (hp : p.Prime) (h3 : 3 < p) :
    (p : ℤ) ∣ p513_F n + 2 * p513_F (n + p) + p513_F (n + 2 * p) := by
  obtain ⟨G, hG⟩ := p513_Wp p hp
  have hW : p513_W (n + 2 * p) = p513_W (n + p) + Polynomial.C 2 * (Polynomial.X ^ p * p513_W (n + p))
      - Polynomial.X ^ (2 * p) * p513_W n + Polynomial.C (p : ℤ) * (G * p513_W (n + p)) := by
    rw [show n + 2 * p = 2 * p + n by omega, show n + p = p + n by omega, p513_Wadd, hG]
    ring
  have hc : ∀ i : ℕ, (p513_W (n + 2 * p)).coeff i = (p513_W (n + p)).coeff i
      + 2 * (if p ≤ i then (p513_W (n + p)).coeff (i - p) else 0)
      - (if 2 * p ≤ i then (p513_W n).coeff (i - 2 * p) else 0) + (p : ℤ) * (G * p513_W (n + p)).coeff i := by
    intro i
    rw [hW]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℤ, g = fun i => (-1 : ℤ) ^ i * (i.choose 4 : ℤ) * ((n + 2 * p - i).factorial : ℤ) :=
    ⟨_, rfl⟩
  have e0 : p513_F (n + 2 * p) = ∑ i ∈ Finset.range (n + 2 * p + 1), g i * (p513_W (n + p)).coeff i
      + 2 * ∑ i ∈ Finset.range (p + (n + p + 1)), g i * (if p ≤ i then (p513_W (n + p)).coeff (i - p) else 0)
      - ∑ i ∈ Finset.range (2 * p + (n + 1)), g i * (if 2 * p ≤ i then (p513_W n).coeff (i - 2 * p) else 0)
      + (p : ℤ) * ∑ i ∈ Finset.range (n + 2 * p + 1), g i * (G * p513_W (n + p)).coeff i := by
    rw [show p + (n + p + 1) = n + 2 * p + 1 by omega, show 2 * p + (n + 1) = n + 2 * p + 1 by omega]
    unfold p513_F
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hc i, hg]
    ring
  rw [p513_shift, p513_shift] at e0
  have d1 : (p : ℤ) ∣ ∑ i ∈ Finset.range (n + 2 * p + 1), g i * (p513_W (n + p)).coeff i := by
    apply Finset.dvd_sum
    intro i _
    by_cases hi : i ≤ n + p
    · have hf : (p : ℤ) ∣ ((n + 2 * p - i).factorial : ℤ) :=
        Int.natCast_dvd_natCast.mpr ((Nat.Prime.dvd_factorial hp).mpr (by omega))
      rw [hg]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hf _) _
    · rw [(p513_cmain (n + p) i).1 (by omega), mul_zero]
      exact dvd_zero _
  have d2 : (p : ℤ) ∣ ∑ x ∈ Finset.range (n + p + 1), g (p + x) * (p513_W (n + p)).coeff x + p513_F (n + p) := by
    unfold p513_F
    rw [← Finset.sum_add_distrib]
    apply Finset.dvd_sum
    intro x _
    obtain ⟨k, hk⟩ := p513_ch4 p x hp h3
    rw [hg]
    simp only []
    rw [show n + 2 * p - (p + x) = n + p - x by omega, pow_add, (hp.odd_of_ne_two (by omega)).neg_one_pow]
    exact ⟨-((-1 : ℤ) ^ x * (p513_W (n + p)).coeff x * ((n + p - x).factorial : ℤ) * k), by
      linear_combination (-((-1 : ℤ) ^ x * (p513_W (n + p)).coeff x * ((n + p - x).factorial : ℤ))) * hk⟩
  have d3 : (p : ℤ) ∣ ∑ x ∈ Finset.range (n + 1), g (2 * p + x) * (p513_W n).coeff x - p513_F n := by
    unfold p513_F
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro x _
    obtain ⟨k, hk⟩ := p513_ch4 p x hp h3
    obtain ⟨k', hk'⟩ := p513_ch4 p (p + x) hp h3
    rw [hg]
    simp only []
    rw [show n + 2 * p - (2 * p + x) = n - x by omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul,
      show 2 * p + x = p + (p + x) by omega]
    exact ⟨(-1 : ℤ) ^ x * (p513_W n).coeff x * ((n - x).factorial : ℤ) * (k + k'), by
      linear_combination ((-1 : ℤ) ^ x * (p513_W n).coeff x * ((n - x).factorial : ℤ)) * (hk + hk')⟩
  have e1 : p513_F n + 2 * p513_F (n + p) + p513_F (n + 2 * p)
      = ∑ i ∈ Finset.range (n + 2 * p + 1), g i * (p513_W (n + p)).coeff i
      + 2 * (∑ x ∈ Finset.range (n + p + 1), g (p + x) * (p513_W (n + p)).coeff x + p513_F (n + p))
      - (∑ x ∈ Finset.range (n + 1), g (2 * p + x) * (p513_W n).coeff x - p513_F n)
      + (p : ℤ) * ∑ i ∈ Finset.range (n + 2 * p + 1), g i * (G * p513_W (n + p)).coeff i := by
    rw [e0]; ring
  rw [e1]
  exact dvd_add (dvd_sub (dvd_add d1 (dvd_mul_of_dvd_right d2 2)) d3) (dvd_mul_right _ _)

theorem p513_cong : ∀ p n : ℕ, p.Prime → 3 < p → 4 ≤ n →
      ∃ z : ℤ, a n + 2 * a (n + p) + a (n + 2 * p) = (p : ℚ) * (z : ℚ) := by
  intro p n hp h3 h4
  obtain ⟨z, hz⟩ := p513_Fcong p n hp h3
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  refine ⟨z, ?_⟩
  rw [show m + 4 + p = (m + p) + 4 by omega, show m + 4 + 2 * p = (m + 2 * p) + 4 by omega, p513_link, p513_link,
    p513_link]
  rw [show m + 4 + p = (m + p) + 4 by omega, show m + 4 + 2 * p = (m + 2 * p) + 4 by omega] at hz
  exact_mod_cast hz

-- MODULE 5: the polynomials U and their two identities
noncomputable def p513_U (n : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i ((p513_W n).coeff i * ((n - i).factorial : ℤ))

theorem p513_U_coeff (n i : ℕ) : (p513_U n).coeff i = (p513_W n).coeff i * ((n - i).factorial : ℤ) := by
  unfold p513_U
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : i ≤ n
  · rw [if_pos (Finset.mem_range.mpr (by omega))]
  · rw [if_neg (by rw [Finset.mem_range]; omega), (p513_cmain n i).1 (by omega), zero_mul]

theorem p513_P1 (n : ℕ) : p513_U (n + 2) = (Polynomial.C ((n : ℤ) + 2) + Polynomial.C 2 * Polynomial.X) * p513_U (n + 1)
    - Polynomial.X * Polynomial.derivative (p513_U (n + 1)) - Polynomial.X ^ 2 * p513_U n := by
  have e : (Polynomial.C ((n : ℤ) + 2) + Polynomial.C 2 * Polynomial.X) * p513_U (n + 1)
      - Polynomial.X * Polynomial.derivative (p513_U (n + 1)) - Polynomial.X ^ 2 * p513_U n
      = Polynomial.C ((n : ℤ) + 2) * p513_U (n + 1) + Polynomial.C 2 * (Polynomial.X * p513_U (n + 1))
      - Polynomial.X * Polynomial.derivative (p513_U (n + 1)) - Polynomial.X ^ 2 * p513_U n := by ring
  rw [e]
  ext i
  rcases i with _ | _ | k
  · simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero,
      Polynomial.coeff_X_pow_mul', p513_U_coeff, p513_c0]
    rw [if_neg (by omega), Nat.sub_zero, Nat.sub_zero, Nat.factorial_succ (n + 1)]
    push_cast
    ring
  · have hX := Polynomial.coeff_X_mul (p513_U (n + 1)) 0
    have hX' := Polynomial.coeff_X_mul (Polynomial.derivative (p513_U (n + 1))) 0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, hX, hX',
      Polynomial.coeff_X_pow_mul', Polynomial.coeff_derivative, p513_U_coeff, zero_add, p513_c1]
    rw [if_neg (by omega), show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega, Nat.sub_zero,
      Nat.factorial_succ n]
    push_cast
    ring
  · rw [show k + 1 + 1 = k + 2 from rfl]
    have hX := Polynomial.coeff_X_mul (p513_U (n + 1)) (k + 1)
    have hX' := Polynomial.coeff_X_mul (Polynomial.derivative (p513_U (n + 1))) (k + 1)
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, hX, hX',
      Polynomial.coeff_X_pow_mul, Polynomial.coeff_derivative, p513_U_coeff, p513_c2]
    by_cases hk : k < n
    · obtain ⟨r, rfl⟩ : ∃ r, n = k + 1 + r := ⟨n - k - 1, by omega⟩
      rw [show k + 1 + r + 2 - (k + 2) = r + 1 by omega, show k + 1 + r + 1 - (k + 1 + 1) = r by omega,
        show k + 1 + r + 1 - (k + 1) = r + 1 by omega, show k + 1 + r - k = r + 1 by omega, Nat.factorial_succ r]
      push_cast
      ring
    · rw [(p513_cmain (n + 1) (k + 1 + 1)).1 (by omega), show n + 2 - (k + 2) = n - k by omega,
        show n + 1 - (k + 1) = n - k by omega]
      ring

theorem p513_K (n i : ℕ) (hn : 1 ≤ n) (hi : i < n) :
    ((i : ℤ) + 1) * (2 * (n : ℤ) - 1 - (i : ℤ)) * (p513_W n).coeff (i + 1)
      = (2 * (n : ℤ) - 1 - 2 * (i : ℤ)) * (2 * (n : ℤ) - 2 * (i : ℤ)) * (p513_W n).coeff i := by
  obtain ⟨b, hb⟩ : ∃ b, 2 * n - i = b + 1 := ⟨2 * n - i - 1, by omega⟩
  have hA : 2 * (n : ℤ) = (b : ℤ) + 1 + (i : ℤ) := by omega
  have ha := p513_c3 n i hn hi.le
  have hb' := p513_c3 n (i + 1) hn hi
  rw [hb] at ha
  rw [show 2 * n - (i + 1) = b by omega] at hb'
  have e1 : (b.choose (i + 1) : ℤ) * ((i : ℤ) + 1) = (b.choose i : ℤ) * ((b : ℤ) - (i : ℤ)) := by
    have := Nat.choose_succ_right_eq b i
    zify [show i ≤ b by omega] at this
    linear_combination this
  have e2 : (b.choose i : ℤ) * ((b : ℤ) + 1) = ((b + 1).choose i : ℤ) * ((b : ℤ) + 1 - (i : ℤ)) := by
    have := Nat.choose_mul_succ_eq b i
    zify [show i ≤ b + 1 by omega] at this
    linear_combination this
  push_cast at ha hb'
  rw [hA] at ha hb' ⊢
  have hne : (b : ℤ) + 1 ≠ 0 := by omega
  apply mul_left_cancel₀ hne
  linear_combination ((i : ℤ) + 1) * ((b : ℤ) + 1) * hb' + ((b : ℤ) + 1 + (i : ℤ)) * ((b : ℤ) + 1) * e1
    + ((b : ℤ) + 1 + (i : ℤ)) * ((b : ℤ) - (i : ℤ)) * e2 - ((b : ℤ) - (i : ℤ)) * ((b : ℤ) + 1 - (i : ℤ)) * ha

theorem p513_uK (n i : ℕ) (hn : 1 ≤ n) :
    -(((i : ℤ) + 1) * (2 * (n : ℤ) - 1 - (i : ℤ))) * (p513_U n).coeff (i + 1)
      + 2 * (2 * (n : ℤ) - 1 - 2 * (i : ℤ)) * (p513_U n).coeff i = if i = n then -4 else 0 := by
  rw [p513_U_coeff, p513_U_coeff]
  rcases lt_trichotomy i n with h | h | h
  · have hK := p513_K n i hn h
    rw [if_neg (by omega), show n - i = (n - (i + 1)) + 1 by omega, Nat.factorial_succ,
      show n - (i + 1) + 1 = n - i by omega]
    push_cast [show i ≤ n by omega]
    linear_combination (-((n - (i + 1)).factorial : ℤ)) * hK
  · subst h
    rw [if_pos rfl, (p513_cmain i (i + 1)).1 (by omega), (p513_cmain i i).2.1 rfl, Nat.sub_self, Nat.factorial_zero]
    push_cast
    ring
  · rw [if_neg (by omega), (p513_cmain n (i + 1)).1 (by omega), (p513_cmain n i).1 (by omega)]
    ring

theorem p513_P2 (n : ℕ) (hn : 1 ≤ n) :
    Polynomial.X * Polynomial.derivative (Polynomial.derivative (p513_U n))
      - (Polynomial.C (2 * (n : ℤ) - 1) + Polynomial.C 4 * Polynomial.X) * Polynomial.derivative (p513_U n)
      + Polynomial.C (2 * (2 * (n : ℤ) - 1)) * p513_U n = -(Polynomial.C 4 * Polynomial.X ^ n) := by
  have e : Polynomial.X * Polynomial.derivative (Polynomial.derivative (p513_U n))
      - (Polynomial.C (2 * (n : ℤ) - 1) + Polynomial.C 4 * Polynomial.X) * Polynomial.derivative (p513_U n)
      + Polynomial.C (2 * (2 * (n : ℤ) - 1)) * p513_U n
      = Polynomial.X * Polynomial.derivative (Polynomial.derivative (p513_U n))
      - Polynomial.C (2 * (n : ℤ) - 1) * Polynomial.derivative (p513_U n)
      - Polynomial.C 4 * (Polynomial.X * Polynomial.derivative (p513_U n))
      + Polynomial.C (2 * (2 * (n : ℤ) - 1)) * p513_U n := by ring
  rw [e]
  ext i
  have hK := p513_uK n i hn
  rcases i with _ | k
  · simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul_zero, Polynomial.coeff_derivative, Polynomial.coeff_X_pow]
    rw [if_neg (by omega)] at hK
    rw [if_neg (by omega)]
    push_cast at hK ⊢
    linear_combination hK
  · have hX := Polynomial.coeff_X_mul (Polynomial.derivative (p513_U n)) k
    have hX' := Polynomial.coeff_X_mul (Polynomial.derivative (Polynomial.derivative (p513_U n))) k
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_C_mul,
      hX, hX', Polynomial.coeff_derivative, Polynomial.coeff_X_pow]
    by_cases h : k + 1 = n
    · rw [if_pos h] at hK
      rw [if_pos h]
      push_cast at hK ⊢
      linear_combination hK
    · rw [if_neg h] at hK
      rw [if_neg h]
      push_cast at hK ⊢
      linear_combination hK

-- MODULE 6: the hit numbers T h n and their two recurrences
noncomputable def p513_T (h n : ℕ) : ℤ := (Polynomial.taylor (-1) (p513_U n)).coeff h

theorem p513_dtaylor (f : Polynomial ℤ) :
    Polynomial.taylor (-1) (Polynomial.derivative f) = Polynomial.derivative (Polynomial.taylor (-1) f) := by
  rw [Polynomial.taylor_apply, Polynomial.taylor_apply, Polynomial.derivative_comp, Polynomial.derivative_add,
    Polynomial.derivative_X, Polynomial.derivative_C, add_zero, one_mul]

theorem p513_R1 (h n : ℕ) : p513_T (h + 2) (n + 2) = ((n : ℤ) - (h : ℤ) - 2) * p513_T (h + 2) (n + 1)
    + 2 * p513_T (h + 1) (n + 1) + ((h : ℤ) + 3) * p513_T (h + 3) (n + 1)
    - p513_T h n + 2 * p513_T (h + 1) n - p513_T (h + 2) n := by
  have hP := congrArg (Polynomial.taylor (-1)) (p513_P1 n)
  simp only [map_sub, map_add, Polynomial.taylor_mul, Polynomial.taylor_C, Polynomial.taylor_X,
    Polynomial.taylor_pow, p513_dtaylor, Polynomial.C_neg, Polynomial.C_1] at hP
  obtain ⟨V0, hV0⟩ : ∃ V0, V0 = Polynomial.taylor (-1) (p513_U n) := ⟨_, rfl⟩
  obtain ⟨V1, hV1⟩ : ∃ V1, V1 = Polynomial.taylor (-1) (p513_U (n + 1)) := ⟨_, rfl⟩
  rw [← hV0, ← hV1] at hP
  have e : Polynomial.taylor (-1) (p513_U (n + 2)) = Polynomial.C ((n : ℤ) + 2) * V1
      + Polynomial.C 2 * (Polynomial.X * V1) - Polynomial.C 2 * V1
      - Polynomial.X * Polynomial.derivative V1 + Polynomial.derivative V1
      - Polynomial.X ^ 2 * V0 + Polynomial.C 2 * (Polynomial.X * V0) - V0 := by
    have h2 : (Polynomial.C (2 : ℤ)) = 2 := Polynomial.C_ofNat 2
    rw [hP]
    simp only [Polynomial.C_add, h2]
    ring
  have hX := Polynomial.coeff_X_mul V1 (h + 1)
  have hX' := Polynomial.coeff_X_mul (Polynomial.derivative V1) (h + 1)
  have hX0 := Polynomial.coeff_X_mul V0 (h + 1)
  unfold p513_T
  rw [e, ← hV0, ← hV1]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, hX, hX', hX0,
    Polynomial.coeff_X_pow_mul, Polynomial.coeff_derivative]
  push_cast
  ring

theorem p513_R2 (h n : ℕ) (hn : 1 ≤ n) : ((h : ℤ) + 2) * ((h : ℤ) + 1) * p513_T (h + 2) n
    = ((h : ℤ) + 1) * ((h : ℤ) - 2 * (n : ℤ) + 5) * p513_T (h + 1) n
      + (4 * (n : ℤ) - 2 - 4 * (h : ℤ)) * p513_T h n + 4 * ((-1 : ℤ) ^ (n - h) * (n.choose h : ℤ)) := by
  have hP := congrArg (Polynomial.taylor (-1)) (p513_P2 n hn)
  simp only [map_sub, map_add, map_neg, Polynomial.taylor_mul, Polynomial.taylor_C, Polynomial.taylor_X,
    Polynomial.taylor_pow, p513_dtaylor] at hP
  obtain ⟨V, hV⟩ : ∃ V, V = Polynomial.taylor (-1) (p513_U n) := ⟨_, rfl⟩
  rw [← hV] at hP
  have e : Polynomial.X * Polynomial.derivative (Polynomial.derivative V)
      - Polynomial.derivative (Polynomial.derivative V)
      - Polynomial.C (2 * (n : ℤ) - 1) * Polynomial.derivative V
      - Polynomial.C 4 * (Polynomial.X * Polynomial.derivative V) + Polynomial.C 4 * Polynomial.derivative V
      + Polynomial.C (2 * (2 * (n : ℤ) - 1)) * V
      = -(Polynomial.C 4 * (Polynomial.X + Polynomial.C (-1)) ^ n) := by
    have h1 : (Polynomial.C (1 : ℤ)) = 1 := Polynomial.C_1
    simp only [Polynomial.C_neg, Polynomial.C_sub, h1] at hP ⊢
    linear_combination hP
  have ec := congrArg (fun q => Polynomial.coeff q h) e
  unfold p513_T
  rw [← hV]
  rcases h with _ | k
  · simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul_zero, Polynomial.coeff_derivative, Polynomial.coeff_X_add_C_pow] at ec
    push_cast at ec ⊢
    linear_combination -ec
  · have hX := Polynomial.coeff_X_mul (Polynomial.derivative V) k
    have hX' := Polynomial.coeff_X_mul (Polynomial.derivative (Polynomial.derivative V)) k
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_C_mul,
      hX, hX', Polynomial.coeff_derivative, Polynomial.coeff_X_add_C_pow] at ec
    push_cast at ec ⊢
    linear_combination -ec

theorem p513_T4 (n : ℕ) : p513_T 4 n = p513_F n := by
  unfold p513_T p513_F p513_U
  rw [Polynomial.taylor_coeff, map_sum, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial]
  by_cases hi : i < 4
  · rw [Nat.choose_eq_zero_of_lt hi]
    push_cast
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, i = 4 + j := ⟨i - 4, by omega⟩
    rw [Nat.add_sub_cancel_left, pow_add]
    ring

-- MODULE 7: Mathar's recurrence from 19 instances of the two recurrences (certificate computed by tools/p513_cert.py)
theorem p513_ch3 (m : ℕ) : ((m.choose 3 : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ)
      - 1) * ((m : ℚ) - 2) / 6 := by
  induction m with
  | zero =>
    have h : Nat.choose 0 3 = 0 := rfl
    rw [h]
    push_cast
    ring
       | succ m ih =>
    rw [Nat.choose_succ_succ' m 2, Nat.cast_add, ih, Nat.cast_choose_two]
    push_cast
    ring

theorem p513_main1 : ∀ n : ℕ, 8 ≤ n →
         3 * (2111 * (n : ℚ) - 8303) * ((n : ℚ) - 4) * (-9 + 2 * (n : ℚ)) ^ 2 * a n
      - ((n : ℚ) - 3)
        * (25332 * (n : ℚ) ^ 4 - 377236 * (n : ℚ) ^ 3
      + 1898681 * (n : ℚ) ^ 2 - 3320738 * (n : ℚ) + 484000)
        * a (n - 1)
      - 2 * ((n : ℚ) - 4)
        * (12140 * (n : ℚ) ^ 4 - 118152 * (n : ℚ) ^ 3
      + 337063 * (n : ℚ) ^ 2 - 377436 * (n : ℚ) + 225720)
        * a (n - 2)
      + (1052 * (n : ℚ) ^ 5 - 40656 * (n : ℚ) ^ 4 + 266063 * (n : ℚ) ^ 3
      - 549153 * (n : ℚ) ^ 2 + 49850 * (n : ℚ) + 655200)
        * a (n - 3)
      + (263 * (n : ℚ) + 640) * ((n : ℚ) - 3) * (-7 + 2 * (n : ℚ)) ^ 2 * a (n
      - 4)
      = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
  have l0 : a (k + 8) = ((p513_T 4 (k + 8) : ℤ) : ℚ) := by rw [p513_T4]; exact p513_link (k + 4)
  have l1 : a (k + 7) = ((p513_T 4 (k + 7) : ℤ) : ℚ) := by rw [p513_T4]; exact p513_link (k + 3)
  have l2 : a (k + 6) = ((p513_T 4 (k + 6) : ℤ) : ℚ) := by rw [p513_T4]; exact p513_link (k + 2)
  have l3 : a (k + 5) = ((p513_T 4 (k + 5) : ℤ) : ℚ) := by rw [p513_T4]; exact p513_link (k + 1)
  have l4 : a (k + 4) = ((p513_T 4 (k + 4) : ℤ) : ℚ) := by rw [p513_T4]; exact p513_link (k + 0)
  have q0 := congrArg (Int.cast : ℤ → ℚ) (p513_R1 0 (k + 5))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q0
  push_cast at q0
  have q1 := congrArg (Int.cast : ℤ → ℚ) (p513_R1 0 (k + 4))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q1
  push_cast at q1
  have q2 := congrArg (Int.cast : ℤ → ℚ) (p513_R1 1 (k + 5))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q2
  push_cast at q2
  have q3 := congrArg (Int.cast : ℤ → ℚ) (p513_R1 1 (k + 4))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q3
  push_cast at q3
  have q4 := congrArg (Int.cast : ℤ → ℚ) (p513_R1 2 (k + 6))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q4
  push_cast at q4
  have q5 := congrArg (Int.cast : ℤ → ℚ) (p513_R1 2 (k + 5))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q5
  push_cast at q5
  have q6 := congrArg (Int.cast : ℤ → ℚ) (p513_R1 2 (k + 4))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q6
  push_cast at q6
  have r7 := p513_R2 0 (k + 5) (by omega)
  rw [show k + 5 - 0 = k + 5 by omega, pow_add] at r7
  have q7 := congrArg (Int.cast : ℤ → ℚ) r7
  simp only [Nat.reduceAdd] at q7
  push_cast [p513_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q7
  have r8 := p513_R2 0 (k + 4) (by omega)
  rw [show k + 4 - 0 = k + 4 by omega, pow_add] at r8
  have q8 := congrArg (Int.cast : ℤ → ℚ) r8
  simp only [Nat.reduceAdd] at q8
  push_cast [p513_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q8
  have r9 := p513_R2 1 (k + 6) (by omega)
  rw [show k + 6 - 1 = k + 5 by omega, pow_add] at r9
  have q9 := congrArg (Int.cast : ℤ → ℚ) r9
  simp only [Nat.reduceAdd] at q9
  push_cast [p513_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q9
  have r10 := p513_R2 1 (k + 5) (by omega)
  rw [show k + 5 - 1 = k + 4 by omega, pow_add] at r10
  have q10 := congrArg (Int.cast : ℤ → ℚ) r10
  simp only [Nat.reduceAdd] at q10
  push_cast [p513_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q10
  have r11 := p513_R2 1 (k + 4) (by omega)
  rw [show k + 4 - 1 = k + 3 by omega, pow_add] at r11
  have q11 := congrArg (Int.cast : ℤ → ℚ) r11
  simp only [Nat.reduceAdd] at q11
  push_cast [p513_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q11
  have r12 := p513_R2 2 (k + 7) (by omega)
  rw [show k + 7 - 2 = k + 5 by omega, pow_add] at r12
  have q12 := congrArg (Int.cast : ℤ → ℚ) r12
  simp only [Nat.reduceAdd] at q12
  push_cast [p513_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q12
  have r13 := p513_R2 2 (k + 6) (by omega)
  rw [show k + 6 - 2 = k + 4 by omega, pow_add] at r13
  have q13 := congrArg (Int.cast : ℤ → ℚ) r13
  simp only [Nat.reduceAdd] at q13
  push_cast [p513_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q13
  have r14 := p513_R2 2 (k + 5) (by omega)
  rw [show k + 5 - 2 = k + 3 by omega, pow_add] at r14
  have q14 := congrArg (Int.cast : ℤ → ℚ) r14
  simp only [Nat.reduceAdd] at q14
  push_cast [p513_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q14
  have r15 := p513_R2 2 (k + 4) (by omega)
  rw [show k + 4 - 2 = k + 2 by omega, pow_add] at r15
  have q15 := congrArg (Int.cast : ℤ → ℚ) r15
  simp only [Nat.reduceAdd] at q15
  push_cast [p513_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q15
  have r16 := p513_R2 3 (k + 7) (by omega)
  rw [show k + 7 - 3 = k + 4 by omega, pow_add] at r16
  have q16 := congrArg (Int.cast : ℤ → ℚ) r16
  simp only [Nat.reduceAdd] at q16
  push_cast [p513_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q16
  have r17 := p513_R2 3 (k + 6) (by omega)
  rw [show k + 6 - 3 = k + 3 by omega, pow_add] at r17
  have q17 := congrArg (Int.cast : ℤ → ℚ) r17
  simp only [Nat.reduceAdd] at q17
  push_cast [p513_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q17
  have r18 := p513_R2 3 (k + 5) (by omega)
  rw [show k + 5 - 3 = k + 2 by omega, pow_add] at r18
  have q18 := congrArg (Int.cast : ℤ → ℚ) r18
  simp only [Nat.reduceAdd] at q18
  push_cast [p513_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q18
  rw [show k + 8 - 1 = k + 7 by omega, show k + 8 - 2 = k + 6 by omega, show k + 8 - 3 = k + 5 by omega,
    show k + 8 - 4 = k + 4 by omega, l0, l1, l2, l3, l4]
  push_cast
  linear_combination (-199916199 + (772286219 / 2) * ((k : ℚ) + 8) - 313102685 * ((k : ℚ) + 8) ^ 2 + (830685061 / 6) * ((k : ℚ) + 8) ^ 3 - (108362584 / 3) * ((k : ℚ)
      + 8) ^ 4 + (16710772 / 3) * ((k : ℚ) + 8) ^ 5 - (1413104 / 3) * ((k : ℚ) + 8) ^ 6 + 16888 * ((k : ℚ) + 8) ^ 7) * q0
    + (50626296 - (149272197 / 2) * ((k : ℚ) + 8) + (134376896 / 3) * ((k : ℚ) + 8) ^ 2 - (84294103 / 6) * ((k : ℚ) + 8) ^ 3 + (7312411 / 3) * ((k : ℚ)
      + 8) ^ 4 - (668554 / 3) * ((k : ℚ) + 8) ^ 5 + 8444 * ((k : ℚ) + 8) ^ 6) * q1
    + ((730752759 / 2) - (2772053901 / 4) * ((k : ℚ) + 8) + 549095316 * ((k : ℚ) + 8) ^ 2 - (945541143 / 4) * ((k : ℚ) + 8) ^ 3 + 59881781 * ((k : ℚ)
      + 8) ^ 4 - 8947944 * ((k : ℚ) + 8) ^ 5 + 731884 * ((k : ℚ) + 8) ^ 6 - 25332 * ((k : ℚ) + 8) ^ 7) * q2
    + (-105342090 + (599715429 / 4) * ((k : ℚ) + 8) - (172345031 / 2) * ((k : ℚ) + 8) ^ 2 + (102693355 / 4) * ((k : ℚ) + 8) ^ 3 - (8398303 / 2) * ((k : ℚ)
      + 8) ^ 4 + 359609 * ((k : ℚ) + 8) ^ 5 - 12666 * ((k : ℚ) + 8) ^ 6) * q3
    + (8070516 - 7656417 * ((k : ℚ) + 8) + 2720193 * ((k : ℚ) + 8) ^ 2 - 428952 * ((k : ℚ) + 8) ^ 3 + 25332 * ((k : ℚ) + 8) ^ 4) * q4
    + (-137622678 + 232878341 * ((k : ℚ) + 8) - 160242406 * ((k : ℚ) + 8) ^ 2 + 57546797 * ((k : ℚ) + 8) ^ 3 - 11402030 * ((k : ℚ) + 8) ^ 4
      + 1185116 * ((k : ℚ) + 8) ^ 5 - 50664 * ((k : ℚ) + 8) ^ 6) * q5
    + (33495504 - 42177184 * ((k : ℚ) + 8) + 20506089 * ((k : ℚ) + 8) ^ 2 - 4831163 * ((k : ℚ) + 8) ^ 3 + 555612 * ((k : ℚ) + 8) ^ 4 - 25332 * ((k : ℚ)
      + 8) ^ 5) * q6
    + ((28559457 / 2) - (94006913 / 4) * ((k : ℚ) + 8) + 15649698 * ((k : ℚ) + 8) ^ 2 - (65013187 / 12) * ((k : ℚ) + 8) ^ 3 + (2064257 / 2) * ((k : ℚ)
      + 8) ^ 4 - (308945 / 3) * ((k : ℚ) + 8) ^ 5 + 4222 * ((k : ℚ) + 8) ^ 6) * q7
    + (-2812572 + (42257207 / 12) * ((k : ℚ) + 8) - (10235521 / 6) * ((k : ℚ) + 8) ^ 2 + (4816891 / 12) * ((k : ℚ) + 8) ^ 3 - (138640 / 3) * ((k : ℚ)
      + 8) ^ 4 + 2111 * ((k : ℚ) + 8) ^ 5) * q8
    + (-28559457 + (94006913 / 2) * ((k : ℚ) + 8) - 31299396 * ((k : ℚ) + 8) ^ 2 + (65013187 / 6) * ((k : ℚ) + 8) ^ 3 - 2064257 * ((k : ℚ) + 8) ^ 4
      + (617890 / 3) * ((k : ℚ) + 8) ^ 5 - 8444 * ((k : ℚ) + 8) ^ 6) * q9
    + (-28159954 + (610872809 / 12) * ((k : ℚ) + 8) - (441961123 / 12) * ((k : ℚ) + 8) ^ 2 + (41161180 / 3) * ((k : ℚ) + 8) ^ 3 - (16726015 / 6) * ((k : ℚ)
      + 8) ^ 4 + 294168 * ((k : ℚ) + 8) ^ 5 - 12666 * ((k : ℚ) + 8) ^ 6) * q10
    + (7728693 - (29574886 / 3) * ((k : ℚ) + 8) + (19473473 / 4) * ((k : ℚ) + 8) ^ 2 - (14000597 / 12) * ((k : ℚ) + 8) ^ 3 + 136529 * ((k : ℚ)
      + 8) ^ 4 - 6333 * ((k : ℚ) + 8) ^ 5) * q11
    + ((28559457 / 2) - (94006913 / 4) * ((k : ℚ) + 8) + 15649698 * ((k : ℚ) + 8) ^ 2 - (65013187 / 12) * ((k : ℚ) + 8) ^ 3 + (2064257 / 2) * ((k : ℚ)
      + 8) ^ 4 - (308945 / 3) * ((k : ℚ) + 8) ^ 5 + 4222 * ((k : ℚ) + 8) ^ 6) * q12
    + (61135989 - (1423676845 / 12) * ((k : ℚ) + 8) + (1142515987 / 12) * ((k : ℚ) + 8) ^ 2 - (493923979 / 12) * ((k : ℚ) + 8) ^ 3 + (41574219 / 4) * ((k : ℚ)
      + 8) ^ 4 - (9231557 / 6) * ((k : ℚ) + 8) ^ 5 + (372275 / 3) * ((k : ℚ) + 8) ^ 6 - 4222 * ((k : ℚ) + 8) ^ 7) * q13
    + (-(13686243 / 2) + (13388055 / 2) * ((k : ℚ) + 8) - (19783091 / 12) * ((k : ℚ) + 8) ^ 2 - (2040223 / 6) * ((k : ℚ) + 8) ^ 3 + (2729603 / 12) * ((k : ℚ)
      + 8) ^ 4 - (113308 / 3) * ((k : ℚ) + 8) ^ 5 + 2111 * ((k : ℚ) + 8) ^ 6) * q14
    + (-2799132 + (42223643 / 12) * ((k : ℚ) + 8) - (10248355 / 6) * ((k : ℚ) + 8) ^ 2 + (4823203 / 12) * ((k : ℚ) + 8) ^ 3 - (138640 / 3) * ((k : ℚ)
      + 8) ^ 4 + 2111 * ((k : ℚ) + 8) ^ 5) * q15
    + (2017629 - (7656417 / 4) * ((k : ℚ) + 8) + (2720193 / 4) * ((k : ℚ) + 8) ^ 2 - 107238 * ((k : ℚ) + 8) ^ 3 + 6333 * ((k : ℚ) + 8) ^ 4) * q16
    + (-(68811339 / 2) + (232878341 / 4) * ((k : ℚ) + 8) - (80121203 / 2) * ((k : ℚ) + 8) ^ 2 + (57546797 / 4) * ((k : ℚ) + 8) ^ 3 - (5701015 / 2) * ((k : ℚ)
      + 8) ^ 4 + 296279 * ((k : ℚ) + 8) ^ 5 - 12666 * ((k : ℚ) + 8) ^ 6) * q17
    + (8373876 - 10544296 * ((k : ℚ) + 8) + (20506089 / 4) * ((k : ℚ) + 8) ^ 2 - (4831163 / 4) * ((k : ℚ) + 8) ^ 3 + 138903 * ((k : ℚ) + 8) ^ 4
      - 6333 * ((k : ℚ) + 8) ^ 5) * q18

end OeisA000181Corrected

open OMA.S_oeis_a000181 OeisA000181Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a000181.main := by
  exact ⟨p513_main1, p513_cong⟩
