import OMAStatements.S_oeis_a000185

import Mathlib

/-!
# A000185: Mathar's recurrences and van Hoeij's divisibility

Same method as for A000181 (h = 5 hits). W_0 = 2, W_1 = 1 + 2X, W_(n+2) = (1 + 2X) W_(n+1) − X² W_n, c(n,i) = [X^i] W_n,
a(n) = −Σ_i (−1)^i C(i,5) c(n,i) (n−i)!. Divisibility: W_(n+2p) = W_p W_(n+p) − X^(2p) W_n and W_p ≡ 1 + 2X^p (mod p); for
p > 5 use p | C(p+x,5) − C(x,5); for p = 2 an extra term appears, which is even. Recurrences: two families of relations
for the Taylor coefficients of U_n = Σ c(n,i)(n−i)! X^i at −1; a polynomial multiple of each of Mathar's left-hand sides
is an explicit combination of 27 (order 6) resp. 19 (order 4) instances.
-/

namespace OeisA000185Corrected
open OMA.S_oeis_a000185

-- MODULE 1: the Lucas-type polynomials W and their coefficients
noncomputable def p515_W : ℕ → Polynomial ℤ
  | 0 => Polynomial.C 2
  | 1 => 1 + Polynomial.C 2 * Polynomial.X
  | (n + 2) => (1 + Polynomial.C 2 * Polynomial.X) * p515_W (n + 1) - Polynomial.X ^ 2 * p515_W n

theorem p515_W_rec (n : ℕ) : p515_W (n + 2) =
    p515_W (n + 1) + Polynomial.C 2 * (Polynomial.X * p515_W (n + 1)) - Polynomial.X ^ 2 * p515_W n := by
  rw [p515_W]; ring

theorem p515_c0 (n : ℕ) : (p515_W (n + 2)).coeff 0 = (p515_W (n + 1)).coeff 0 := by
  rw [p515_W_rec]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero,
    Polynomial.coeff_X_pow_mul']
  norm_num

theorem p515_c1 (n : ℕ) :
    (p515_W (n + 2)).coeff 1 = (p515_W (n + 1)).coeff 1 + 2 * (p515_W (n + 1)).coeff 0 := by
  have h := Polynomial.coeff_X_mul (p515_W (n + 1)) 0
  rw [zero_add] at h
  rw [p515_W_rec]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, h,
    Polynomial.coeff_X_pow_mul']
  norm_num

theorem p515_c2 (n i : ℕ) : (p515_W (n + 2)).coeff (i + 2) =
    (p515_W (n + 1)).coeff (i + 2) + 2 * (p515_W (n + 1)).coeff (i + 1) - (p515_W n).coeff i := by
  have h := Polynomial.coeff_X_mul (p515_W (n + 1)) (i + 1)
  rw [p515_W_rec]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, h,
    Polynomial.coeff_X_pow_mul]

theorem p515_pascal (B k : ℕ) :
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

theorem p515_cmain : ∀ n : ℕ, ∀ i : ℕ, (n < i → (p515_W n).coeff i = 0) ∧ (i = n → (p515_W n).coeff i = 2) ∧
    (∀ d : ℕ, n = d + i + 1 →
      (p515_W n).coeff i = 2 * ((2 * d + i + 2).choose i : ℤ) - ((2 * d + i + 1).choose i : ℤ)) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    intro i
    refine ⟨fun h => ?_, fun h => ?_, fun d h => ?_⟩
    · rw [p515_W, Polynomial.coeff_C, if_neg (by omega)]
    · rw [h, p515_W, Polynomial.coeff_C_zero]
    · omega
  | one =>
    intro i
    have hX : ((Polynomial.X : Polynomial ℤ)).coeff 0 = 0 := Polynomial.coeff_X_zero
    refine ⟨fun h => ?_, fun h => ?_, fun d h => ?_⟩
    · rw [p515_W, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_one, Polynomial.coeff_X,
        if_neg (by omega), if_neg (by omega)]
      norm_num
    · rw [h, p515_W, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_one, Polynomial.coeff_X_one,
        if_neg (by omega)]
      norm_num
    · have hi : i = 0 := by omega
      have hd : d = 0 := by omega
      subst hi; subst hd
      rw [p515_W, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_one_zero, hX]
      norm_num
  | more n ih0 ih1 =>
    intro i
    rcases i with _ | _ | k
    · refine ⟨fun h => by omega, fun h => by omega, fun d h => ?_⟩
      rw [p515_c0, (ih1 0).2.2 n (by omega)]
      simp only [Nat.choose_zero_right]
    · refine ⟨fun h => by omega, fun h => by omega, fun d h => ?_⟩
      have hd : d = n := by omega
      subst hd
      rw [p515_c1, (ih1 0).2.2 d (by omega)]
      rcases d with _ | e
      · rw [(ih1 1).2.1 (by omega)]
        simp only [Nat.choose_zero_right, Nat.choose_one_right, zero_add]
        norm_num
      · rw [(ih1 1).2.2 e (by omega)]
        simp only [Nat.choose_zero_right, Nat.choose_one_right, zero_add]
        push_cast
        ring
    · refine ⟨fun h => ?_, fun h => ?_, fun d h => ?_⟩
      · rw [p515_c2, (ih1 (k + 2)).1 (by omega), (ih1 (k + 1)).1 (by omega), (ih0 k).1 (by omega)]
        norm_num
      · rw [p515_c2, (ih1 (k + 2)).1 (by omega), (ih1 (k + 1)).2.1 (by omega), (ih0 k).2.1 (by omega)]
        norm_num
      · obtain ⟨B, hB⟩ : ∃ B, B = 2 * d + k + 1 := ⟨_, rfl⟩
        have h0 := (ih0 k).2.2 d (by omega)
        have h1 := (ih1 (k + 1)).2.2 d (by omega)
        have hp := p515_pascal B k
        rw [show 2 * d + k + 2 = B + 1 by omega, show 2 * d + k + 1 = B by omega] at h0
        rw [show 2 * d + (k + 1) + 2 = B + 2 by omega, show 2 * d + (k + 1) + 1 = B + 1 by omega] at h1
        have g1 : (2 * d + (k + 1 + 1) + 2).choose (k + 1 + 1) = (B + 3).choose (k + 2) := by
          rw [show 2 * d + (k + 1 + 1) + 2 = B + 3 by omega]
        have g2 : (2 * d + (k + 1 + 1) + 1).choose (k + 1 + 1) = (B + 2).choose (k + 2) := by
          rw [show 2 * d + (k + 1 + 1) + 1 = B + 2 by omega]
        rw [p515_c2, h0, h1, g1, g2]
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
theorem p515_cas {R : Type*} [CommRing R] (S N : R) (V : ℕ → R) (h : ∀ n, V (n + 2) = S * V (n + 1) - N * V n)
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

theorem p515_ladd {R : Type*} [CommRing R] (S N : R) (V : ℕ → R) (h : ∀ n, V (n + 2) = S * V (n + 1) - N * V n)
    (h0 : V 0 = 2) (h1 : V 1 = S) (k : ℕ) : ∀ j : ℕ, V (2 * k + j) = V k * V (k + j) - N ^ k * V j := by
  induction k with
  | zero =>
    intro j
    simp only [Nat.mul_zero, zero_add, pow_zero, one_mul, h0]
    ring
  | succ k ih =>
    intro j
    have a := ih (j + 2)
    have c := p515_cas S N V h j k
    have r := h j
    rw [show 2 * (k + 1) + j = 2 * k + (j + 2) by omega, show k + 1 + j = k + j + 1 by omega]
    rw [show k + (j + 2) = k + j + 2 by omega] at a
    rw [h0, h1] at c
    linear_combination a + c + N ^ k * r

theorem p515_Wadd (k j : ℕ) :
    p515_W (2 * k + j) = p515_W k * p515_W (k + j) - Polynomial.X ^ (2 * k) * p515_W j := by
  have h := p515_ladd (1 + Polynomial.C 2 * Polynomial.X) ((Polynomial.X : Polynomial ℤ) ^ 2) p515_W
    (fun n => by rw [p515_W]) (by rw [p515_W]; exact Polynomial.C_ofNat 2) (by rw [p515_W]) k j
  rw [← pow_mul] at h
  exact h

theorem p515_c3 (n i : ℕ) (hn : 1 ≤ n) (hi : i ≤ n) :
    (2 * (n : ℤ) - (i : ℤ)) * (p515_W n).coeff i = 2 * (n : ℤ) * ((2 * n - i).choose i : ℤ) := by
  rcases Nat.eq_or_lt_of_le hi with h | h
  · subst h
    rw [(p515_cmain i i).2.1 rfl, show 2 * i - i = i by omega, Nat.choose_self]
    push_cast
    ring
  · obtain ⟨d, hd⟩ : ∃ d, n = d + i + 1 := ⟨n - i - 1, by omega⟩
    have e : ((2 * d + i + 1).choose i : ℤ) * (2 * (d : ℤ) + (i : ℤ) + 2)
        = ((2 * d + i + 2).choose i : ℤ) * (2 * (d : ℤ) + 2) := by
      have := Nat.choose_mul_succ_eq (2 * d + i + 1) i
      rw [show 2 * d + i + 1 + 1 - i = 2 * d + 2 by omega] at this
      exact_mod_cast this
    rw [(p515_cmain n i).2.2 d hd, show 2 * n - i = 2 * d + i + 2 by omega, hd]
    push_cast
    linear_combination -e

theorem p515_Wp (p : ℕ) (hp : p.Prime) : ∃ G : Polynomial ℤ,
    p515_W p = 1 + Polynomial.C 2 * Polynomial.X ^ p + Polynomial.C (p : ℤ) * G := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hd : Polynomial.C (p : ℤ) ∣ p515_W p - 1 - Polynomial.C 2 * Polynomial.X ^ p := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    rcases lt_trichotomy i p with h | h | h
    · rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        rw [(p515_cmain p 0).2.2 (p - 1) (by omega), if_pos rfl, if_neg (by omega)]
        simp only [Nat.choose_zero_right]
        norm_num
      · rw [if_neg (by omega), if_neg (by omega)]
        have h3 := p515_c3 p i hp1 h.le
        have h4 : (p : ℤ) ∣ (2 * (p : ℤ) - (i : ℤ)) * (p515_W p).coeff i :=
          ⟨2 * ((2 * p - i).choose i : ℤ), by linear_combination h3⟩
        rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h4 with h5 | h5
        · exfalso
          obtain ⟨z, hz⟩ := h5
          have h6 : (p : ℤ) ∣ (i : ℤ) := ⟨2 - z, by linear_combination -hz⟩
          have h7 := Nat.le_of_dvd h0 (Int.natCast_dvd_natCast.mp h6)
          omega
        · simpa only [mul_zero, sub_zero] using h5
    · subst h
      rw [(p515_cmain i i).2.1 rfl, if_neg (by omega), if_pos rfl]
      norm_num
    · rw [(p515_cmain p i).1 h, if_neg (by omega), if_neg (by omega)]
      norm_num
  obtain ⟨G, hG⟩ := hd
  exact ⟨G, by linear_combination hG⟩

-- MODULE 3: the integer form of a(n)
noncomputable def p515_F (h n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (i.choose h : ℤ) * (p515_W n).coeff i * ((n - i).factorial : ℤ)

theorem p515_link (m : ℕ) : a (m + 5) = -(p515_F 5 (m + 5) : ℚ) := by
  have hk : m + 5 - 5 = m := by omega
  unfold a tri p515_F
  rw [if_neg (by omega), hk, show m + 5 + 1 = 5 + (m + 1) by omega, Finset.sum_range_add _ 5 (m + 1),
    Finset.sum_eq_zero (s := Finset.range 5), zero_add, Int.cast_sum, ← Finset.sum_neg_distrib]
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ m := by have := Finset.mem_range.mp hj; omega
    have h3 := p515_c3 (m + 5) (5 + j) (by omega) (by omega)
    have h3q : (2 * ((m : ℚ) + 5) - (5 + (j : ℚ))) * ((p515_W (m + 5)).coeff (5 + j) : ℚ)
        = 2 * ((m : ℚ) + 5) * ((2 * (m + 5) - (5 + j)).choose (5 + j) : ℚ) := by exact_mod_cast h3
    have hD : ((m : ℚ) + 5) + (m : ℚ) - (j : ℚ) ≠ 0 := by
      have h1 : (j : ℚ) ≤ (m : ℚ) := by exact_mod_cast hj'
      have h2 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      linarith
    have hc : ((p515_W (m + 5)).coeff (5 + j) : ℚ)
        = 2 * ((m : ℚ) + 5) * ((2 * (m + 5) - (5 + j)).choose (5 + j) : ℚ) / (((m : ℚ) + 5) + (m : ℚ) - (j : ℚ)) := by
      rw [eq_div_iff hD]; linear_combination h3q
    rw [show m + 5 - m = 5 by omega, show m + 5 + m - j = 2 * (m + 5) - (5 + j) by omega,
      show m + 5 - (5 + j) = m - j by omega, pow_add]
    push_cast
    rw [hc]
    ring
  · intro i hi
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
    push_cast
    ring

-- MODULE 5: the polynomials U and their two identities
noncomputable def p515_U (n : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i ((p515_W n).coeff i * ((n - i).factorial : ℤ))

theorem p515_U_coeff (n i : ℕ) : (p515_U n).coeff i = (p515_W n).coeff i * ((n - i).factorial : ℤ) := by
  unfold p515_U
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : i ≤ n
  · rw [if_pos (Finset.mem_range.mpr (by omega))]
  · rw [if_neg (by rw [Finset.mem_range]; omega), (p515_cmain n i).1 (by omega), zero_mul]

theorem p515_P1 (n : ℕ) : p515_U (n + 2) = (Polynomial.C ((n : ℤ) + 2) + Polynomial.C 2 * Polynomial.X) * p515_U (n + 1)
    - Polynomial.X * Polynomial.derivative (p515_U (n + 1)) - Polynomial.X ^ 2 * p515_U n := by
  have e : (Polynomial.C ((n : ℤ) + 2) + Polynomial.C 2 * Polynomial.X) * p515_U (n + 1)
      - Polynomial.X * Polynomial.derivative (p515_U (n + 1)) - Polynomial.X ^ 2 * p515_U n
      = Polynomial.C ((n : ℤ) + 2) * p515_U (n + 1) + Polynomial.C 2 * (Polynomial.X * p515_U (n + 1))
      - Polynomial.X * Polynomial.derivative (p515_U (n + 1)) - Polynomial.X ^ 2 * p515_U n := by ring
  rw [e]
  ext i
  rcases i with _ | _ | k
  · simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero,
      Polynomial.coeff_X_pow_mul', p515_U_coeff, p515_c0]
    rw [if_neg (by omega), Nat.sub_zero, Nat.sub_zero, Nat.factorial_succ (n + 1)]
    push_cast
    ring
  · have hX := Polynomial.coeff_X_mul (p515_U (n + 1)) 0
    have hX' := Polynomial.coeff_X_mul (Polynomial.derivative (p515_U (n + 1))) 0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, hX, hX',
      Polynomial.coeff_X_pow_mul', Polynomial.coeff_derivative, p515_U_coeff, zero_add, p515_c1]
    rw [if_neg (by omega), show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega, Nat.sub_zero,
      Nat.factorial_succ n]
    push_cast
    ring
  · rw [show k + 1 + 1 = k + 2 from rfl]
    have hX := Polynomial.coeff_X_mul (p515_U (n + 1)) (k + 1)
    have hX' := Polynomial.coeff_X_mul (Polynomial.derivative (p515_U (n + 1))) (k + 1)
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, hX, hX',
      Polynomial.coeff_X_pow_mul, Polynomial.coeff_derivative, p515_U_coeff, p515_c2]
    by_cases hk : k < n
    · obtain ⟨r, rfl⟩ : ∃ r, n = k + 1 + r := ⟨n - k - 1, by omega⟩
      rw [show k + 1 + r + 2 - (k + 2) = r + 1 by omega, show k + 1 + r + 1 - (k + 1 + 1) = r by omega,
        show k + 1 + r + 1 - (k + 1) = r + 1 by omega, show k + 1 + r - k = r + 1 by omega, Nat.factorial_succ r]
      push_cast
      ring
    · rw [(p515_cmain (n + 1) (k + 1 + 1)).1 (by omega), show n + 2 - (k + 2) = n - k by omega,
        show n + 1 - (k + 1) = n - k by omega]
      ring

theorem p515_K (n i : ℕ) (hn : 1 ≤ n) (hi : i < n) :
    ((i : ℤ) + 1) * (2 * (n : ℤ) - 1 - (i : ℤ)) * (p515_W n).coeff (i + 1)
      = (2 * (n : ℤ) - 1 - 2 * (i : ℤ)) * (2 * (n : ℤ) - 2 * (i : ℤ)) * (p515_W n).coeff i := by
  obtain ⟨b, hb⟩ : ∃ b, 2 * n - i = b + 1 := ⟨2 * n - i - 1, by omega⟩
  have hA : 2 * (n : ℤ) = (b : ℤ) + 1 + (i : ℤ) := by omega
  have ha := p515_c3 n i hn hi.le
  have hb' := p515_c3 n (i + 1) hn hi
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

theorem p515_uK (n i : ℕ) (hn : 1 ≤ n) :
    -(((i : ℤ) + 1) * (2 * (n : ℤ) - 1 - (i : ℤ))) * (p515_U n).coeff (i + 1)
      + 2 * (2 * (n : ℤ) - 1 - 2 * (i : ℤ)) * (p515_U n).coeff i = if i = n then -4 else 0 := by
  rw [p515_U_coeff, p515_U_coeff]
  rcases lt_trichotomy i n with h | h | h
  · have hK := p515_K n i hn h
    rw [if_neg (by omega), show n - i = (n - (i + 1)) + 1 by omega, Nat.factorial_succ,
      show n - (i + 1) + 1 = n - i by omega]
    push_cast [show i ≤ n by omega]
    linear_combination (-((n - (i + 1)).factorial : ℤ)) * hK
  · subst h
    rw [if_pos rfl, (p515_cmain i (i + 1)).1 (by omega), (p515_cmain i i).2.1 rfl, Nat.sub_self, Nat.factorial_zero]
    push_cast
    ring
  · rw [if_neg (by omega), (p515_cmain n (i + 1)).1 (by omega), (p515_cmain n i).1 (by omega)]
    ring

theorem p515_P2 (n : ℕ) (hn : 1 ≤ n) :
    Polynomial.X * Polynomial.derivative (Polynomial.derivative (p515_U n))
      - (Polynomial.C (2 * (n : ℤ) - 1) + Polynomial.C 4 * Polynomial.X) * Polynomial.derivative (p515_U n)
      + Polynomial.C (2 * (2 * (n : ℤ) - 1)) * p515_U n = -(Polynomial.C 4 * Polynomial.X ^ n) := by
  have e : Polynomial.X * Polynomial.derivative (Polynomial.derivative (p515_U n))
      - (Polynomial.C (2 * (n : ℤ) - 1) + Polynomial.C 4 * Polynomial.X) * Polynomial.derivative (p515_U n)
      + Polynomial.C (2 * (2 * (n : ℤ) - 1)) * p515_U n
      = Polynomial.X * Polynomial.derivative (Polynomial.derivative (p515_U n))
      - Polynomial.C (2 * (n : ℤ) - 1) * Polynomial.derivative (p515_U n)
      - Polynomial.C 4 * (Polynomial.X * Polynomial.derivative (p515_U n))
      + Polynomial.C (2 * (2 * (n : ℤ) - 1)) * p515_U n := by ring
  rw [e]
  ext i
  have hK := p515_uK n i hn
  rcases i with _ | k
  · simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul_zero, Polynomial.coeff_derivative, Polynomial.coeff_X_pow]
    rw [if_neg (by omega)] at hK
    rw [if_neg (by omega)]
    push_cast at hK ⊢
    linear_combination hK
  · have hX := Polynomial.coeff_X_mul (Polynomial.derivative (p515_U n)) k
    have hX' := Polynomial.coeff_X_mul (Polynomial.derivative (Polynomial.derivative (p515_U n))) k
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
noncomputable def p515_T (h n : ℕ) : ℤ := (Polynomial.taylor (-1) (p515_U n)).coeff h

theorem p515_dtaylor (f : Polynomial ℤ) :
    Polynomial.taylor (-1) (Polynomial.derivative f) = Polynomial.derivative (Polynomial.taylor (-1) f) := by
  rw [Polynomial.taylor_apply, Polynomial.taylor_apply, Polynomial.derivative_comp, Polynomial.derivative_add,
    Polynomial.derivative_X, Polynomial.derivative_C, add_zero, one_mul]

theorem p515_R1 (h n : ℕ) : p515_T (h + 2) (n + 2) = ((n : ℤ) - (h : ℤ) - 2) * p515_T (h + 2) (n + 1)
    + 2 * p515_T (h + 1) (n + 1) + ((h : ℤ) + 3) * p515_T (h + 3) (n + 1)
    - p515_T h n + 2 * p515_T (h + 1) n - p515_T (h + 2) n := by
  have hP := congrArg (Polynomial.taylor (-1)) (p515_P1 n)
  simp only [map_sub, map_add, Polynomial.taylor_mul, Polynomial.taylor_C, Polynomial.taylor_X,
    Polynomial.taylor_pow, p515_dtaylor, Polynomial.C_neg, Polynomial.C_1] at hP
  obtain ⟨V0, hV0⟩ : ∃ V0, V0 = Polynomial.taylor (-1) (p515_U n) := ⟨_, rfl⟩
  obtain ⟨V1, hV1⟩ : ∃ V1, V1 = Polynomial.taylor (-1) (p515_U (n + 1)) := ⟨_, rfl⟩
  rw [← hV0, ← hV1] at hP
  have e : Polynomial.taylor (-1) (p515_U (n + 2)) = Polynomial.C ((n : ℤ) + 2) * V1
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
  unfold p515_T
  rw [e, ← hV0, ← hV1]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, hX, hX', hX0,
    Polynomial.coeff_X_pow_mul, Polynomial.coeff_derivative]
  push_cast
  ring

theorem p515_R2 (h n : ℕ) (hn : 1 ≤ n) : ((h : ℤ) + 2) * ((h : ℤ) + 1) * p515_T (h + 2) n
    = ((h : ℤ) + 1) * ((h : ℤ) - 2 * (n : ℤ) + 5) * p515_T (h + 1) n
      + (4 * (n : ℤ) - 2 - 4 * (h : ℤ)) * p515_T h n + 4 * ((-1 : ℤ) ^ (n - h) * (n.choose h : ℤ)) := by
  have hP := congrArg (Polynomial.taylor (-1)) (p515_P2 n hn)
  simp only [map_sub, map_add, map_neg, Polynomial.taylor_mul, Polynomial.taylor_C, Polynomial.taylor_X,
    Polynomial.taylor_pow, p515_dtaylor] at hP
  obtain ⟨V, hV⟩ : ∃ V, V = Polynomial.taylor (-1) (p515_U n) := ⟨_, rfl⟩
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
  unfold p515_T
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

theorem p515_TF (h n : ℕ) : p515_T h n = (-1 : ℤ) ^ h * p515_F h n := by
  unfold p515_T p515_F p515_U
  rw [Polynomial.taylor_coeff, map_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial]
  by_cases hi : i < h
  · rw [Nat.choose_eq_zero_of_lt hi]
    push_cast
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, i = h + j := ⟨i - h, by omega⟩
    have e : ((-1 : ℤ) ^ h) * ((-1 : ℤ) ^ h) = 1 := by rw [← mul_pow]; norm_num
    rw [Nat.add_sub_cancel_left, pow_add]
    linear_combination (-(((h + j).choose h : ℤ) * ((p515_W n).coeff (h + j) * ((n - (h + j)).factorial : ℤ))
      * (-1 : ℤ) ^ j)) * e

theorem p515_aT (n : ℕ) (hn : 5 ≤ n) : a n = ((p515_T 5 n : ℤ) : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [p515_TF, p515_link]
  push_cast
  ring

theorem p515_F1even (n : ℕ) (hn : 1 ≤ n) : (2 : ℤ) ∣ p515_F 1 n := by
  have r := p515_R2 0 n hn
  have t := p515_TF 1 n
  simp only [Nat.cast_zero, zero_add, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_one] at r t
  exact ⟨-(p515_T 2 n) + (2 - (n : ℤ)) * p515_T 1 n + (2 * (n : ℤ) - 1) * p515_T 0 n + 2 * (-1 : ℤ) ^ n, by
    linear_combination r + t⟩

-- MODULE 4: van Hoeij's congruence
theorem p515_shift (s N : ℕ) (g q : ℕ → ℤ) :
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

noncomputable def p515_S (p n q e : ℕ) : ℤ :=
  ∑ x ∈ Finset.range (q + 1), ((-1 : ℤ) ^ (e + x) * ((e + x).choose 5 : ℤ) * ((n + 2 * p - (e + x)).factorial : ℤ))
    * (p515_W q).coeff x

theorem p515_ch5 (p x : ℕ) (hp : p.Prime) (h5 : 5 < p) :
    (p : ℤ) ∣ ((p + x).choose 5 : ℤ) - (x.choose 5 : ℤ) := by
  have e : (p + x).choose 5 = x.choose 5 + p.choose 1 * x.choose 4 + p.choose 2 * x.choose 3
      + p.choose 3 * x.choose 2 + p.choose 4 * x.choose 1 + p.choose 5 * x.choose 0 := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right]
    norm_num
  obtain ⟨k1, h1⟩ := hp.dvd_choose_self (k := 1) (by omega) (by omega)
  obtain ⟨k2, h2⟩ := hp.dvd_choose_self (k := 2) (by omega) (by omega)
  obtain ⟨k3, h3⟩ := hp.dvd_choose_self (k := 3) (by omega) (by omega)
  obtain ⟨k4, h4⟩ := hp.dvd_choose_self (k := 4) (by omega) (by omega)
  obtain ⟨k5, h5'⟩ := hp.dvd_choose_self (k := 5) (by omega) (by omega)
  rw [e, h1, h2, h3, h4, h5']
  refine ⟨(k1 : ℤ) * (x.choose 4 : ℤ) + (k2 : ℤ) * (x.choose 3 : ℤ) + (k3 : ℤ) * (x.choose 2 : ℤ)
    + (k4 : ℤ) * (x.choose 1 : ℤ) + (k5 : ℤ) * (x.choose 0 : ℤ), ?_⟩
  push_cast
  ring

theorem p515_ch52 (x : ℕ) :
    (2 : ℤ) ∣ ((2 * 2 + x).choose 5 : ℤ) - (x.choose 5 : ℤ) - (x.choose 1 : ℤ) := by
  have c1 : Nat.choose 4 1 = 4 := by decide
  have c2 : Nat.choose 4 2 = 6 := by decide
  have c3 : Nat.choose 4 3 = 4 := by decide
  have c4 : Nat.choose 4 4 = 1 := by decide
  have c5 : Nat.choose 4 5 = 0 := by decide
  have e : (2 * 2 + x).choose 5 = x.choose 5 + 4 * x.choose 4 + 6 * x.choose 3
      + 4 * x.choose 2 + x.choose 1 := by
    rw [show 2 * 2 + x = 4 + x by omega, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right, c1, c2, c3, c4, c5]
    norm_num
  rw [e]
  refine ⟨2 * (x.choose 4 : ℤ) + 3 * (x.choose 3 : ℤ) + 2 * (x.choose 2 : ℤ), ?_⟩
  push_cast
  ring

theorem p515_Fsplit (p n : ℕ) (hp : p.Prime) : ∃ r : ℤ, p515_F 5 (n + 2 * p)
    = 2 * p515_S p n (n + p) p - p515_S p n n (2 * p) + (p : ℤ) * r := by
  obtain ⟨G, hG⟩ := p515_Wp p hp
  have hW : p515_W (n + 2 * p) = p515_W (n + p) + Polynomial.C 2 * (Polynomial.X ^ p * p515_W (n + p))
      - Polynomial.X ^ (2 * p) * p515_W n + Polynomial.C (p : ℤ) * (G * p515_W (n + p)) := by
    rw [show n + 2 * p = 2 * p + n by omega, show n + p = p + n by omega, p515_Wadd, hG]
    ring
  have hc : ∀ i : ℕ, (p515_W (n + 2 * p)).coeff i = (p515_W (n + p)).coeff i
      + 2 * (if p ≤ i then (p515_W (n + p)).coeff (i - p) else 0)
      - (if 2 * p ≤ i then (p515_W n).coeff (i - 2 * p) else 0) + (p : ℤ) * (G * p515_W (n + p)).coeff i := by
    intro i
    rw [hW]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℤ, g = fun i => (-1 : ℤ) ^ i * (i.choose 5 : ℤ) * ((n + 2 * p - i).factorial : ℤ) :=
    ⟨_, rfl⟩
  have e0 : p515_F 5 (n + 2 * p) = ∑ i ∈ Finset.range (n + 2 * p + 1), g i * (p515_W (n + p)).coeff i
      + 2 * ∑ i ∈ Finset.range (p + (n + p + 1)), g i * (if p ≤ i then (p515_W (n + p)).coeff (i - p) else 0)
      - ∑ i ∈ Finset.range (2 * p + (n + 1)), g i * (if 2 * p ≤ i then (p515_W n).coeff (i - 2 * p) else 0)
      + (p : ℤ) * ∑ i ∈ Finset.range (n + 2 * p + 1), g i * (G * p515_W (n + p)).coeff i := by
    rw [show p + (n + p + 1) = n + 2 * p + 1 by omega, show 2 * p + (n + 1) = n + 2 * p + 1 by omega]
    unfold p515_F
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hc i, hg]
    ring
  rw [p515_shift, p515_shift] at e0
  have d1 : (p : ℤ) ∣ ∑ i ∈ Finset.range (n + 2 * p + 1), g i * (p515_W (n + p)).coeff i := by
    apply Finset.dvd_sum
    intro i _
    by_cases hi : i ≤ n + p
    · have hf : (p : ℤ) ∣ ((n + 2 * p - i).factorial : ℤ) :=
        Int.natCast_dvd_natCast.mpr ((Nat.Prime.dvd_factorial hp).mpr (by omega))
      rw [hg]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hf _) _
    · rw [(p515_cmain (n + p) i).1 (by omega), mul_zero]
      exact dvd_zero _
  obtain ⟨k1, hk1⟩ := d1
  refine ⟨k1 + ∑ i ∈ Finset.range (n + 2 * p + 1), g i * (G * p515_W (n + p)).coeff i, ?_⟩
  rw [e0, hk1]
  unfold p515_S
  rw [hg]
  ring

theorem p515_Fcong (p n : ℕ) (hp : p.Prime) (h5 : 5 < p) :
    (p : ℤ) ∣ p515_F 5 n + 2 * p515_F 5 (n + p) + p515_F 5 (n + 2 * p) := by
  obtain ⟨r, hr⟩ := p515_Fsplit p n hp
  have d2 : (p : ℤ) ∣ p515_S p n (n + p) p + p515_F 5 (n + p) := by
    unfold p515_F p515_S
    rw [← Finset.sum_add_distrib]
    apply Finset.dvd_sum
    intro x _
    obtain ⟨k, hk⟩ := p515_ch5 p x hp h5
    rw [show n + 2 * p - (p + x) = n + p - x by omega, pow_add, (hp.odd_of_ne_two (by omega)).neg_one_pow]
    exact ⟨-((-1 : ℤ) ^ x * (p515_W (n + p)).coeff x * ((n + p - x).factorial : ℤ) * k), by
      linear_combination (-((-1 : ℤ) ^ x * (p515_W (n + p)).coeff x * ((n + p - x).factorial : ℤ))) * hk⟩
  have d3 : (p : ℤ) ∣ p515_S p n n (2 * p) - p515_F 5 n := by
    unfold p515_F p515_S
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro x _
    obtain ⟨k, hk⟩ := p515_ch5 p x hp h5
    obtain ⟨k', hk'⟩ := p515_ch5 p (p + x) hp h5
    rw [show n + 2 * p - (2 * p + x) = n - x by omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul,
      show 2 * p + x = p + (p + x) by omega]
    exact ⟨(-1 : ℤ) ^ x * (p515_W n).coeff x * ((n - x).factorial : ℤ) * (k + k'), by
      linear_combination ((-1 : ℤ) ^ x * (p515_W n).coeff x * ((n - x).factorial : ℤ)) * (hk + hk')⟩
  have e1 : p515_F 5 n + 2 * p515_F 5 (n + p) + p515_F 5 (n + 2 * p)
      = 2 * (p515_S p n (n + p) p + p515_F 5 (n + p)) - (p515_S p n n (2 * p) - p515_F 5 n) + (p : ℤ) * r := by
    rw [hr]; ring
  rw [e1]
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_right d2 2) d3) (dvd_mul_right _ _)

theorem p515_Fcong2 (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℤ) ∣ p515_F 5 n + 2 * p515_F 5 (n + 2) + p515_F 5 (n + 2 * 2) := by
  obtain ⟨r, hr⟩ := p515_Fsplit 2 n Nat.prime_two
  have d3 : (2 : ℤ) ∣ p515_S 2 n n (2 * 2) - p515_F 5 n - p515_F 1 n := by
    unfold p515_F p515_S
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro x _
    obtain ⟨k, hk⟩ := p515_ch52 x
    rw [show n + 2 * 2 - (2 * 2 + x) = n - x by omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    exact ⟨(-1 : ℤ) ^ x * (p515_W n).coeff x * ((n - x).factorial : ℤ) * k, by
      linear_combination ((-1 : ℤ) ^ x * (p515_W n).coeff x * ((n - x).factorial : ℤ)) * hk⟩
  have e1 : p515_F 5 n + 2 * p515_F 5 (n + 2) + p515_F 5 (n + 2 * 2)
      = 2 * (p515_S 2 n (n + 2) 2 + p515_F 5 (n + 2) + r) - (p515_S 2 n n (2 * 2) - p515_F 5 n - p515_F 1 n)
        - p515_F 1 n := by
    rw [hr]; push_cast; ring
  rw [e1]
  exact dvd_sub (dvd_sub (dvd_mul_right 2 _) d3) (p515_F1even n hn)

theorem p515_cong : ∀ p n : ℕ, p.Prime → p ≠ 3 → p ≠ 5 → 5 ≤ n →
      ∃ z : ℤ, a n + 2 * a (n + p) + a (n + 2 * p) = (p : ℚ) * (z : ℚ) := by
  intro p n hp h3 h5 hn
  have hd : (p : ℤ) ∣ p515_F 5 n + 2 * p515_F 5 (n + p) + p515_F 5 (n + 2 * p) := by
    by_cases h2 : p = 2
    · subst h2
      rw [Nat.cast_ofNat]
      exact p515_Fcong2 n (by omega)
    · have h6 : 5 < p := by
        have h7 := hp.two_le
        by_contra hc
        have h8 : p = 4 := by omega
        rw [h8] at hp
        exact absurd hp (by norm_num)
      exact p515_Fcong p n hp h6
  obtain ⟨z, hz⟩ := hd
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  refine ⟨-z, ?_⟩
  rw [show m + 5 + p = (m + p) + 5 by omega, show m + 5 + 2 * p = (m + 2 * p) + 5 by omega, p515_link, p515_link,
    p515_link]
  rw [show m + 5 + p = (m + p) + 5 by omega, show m + 5 + 2 * p = (m + 2 * p) + 5 by omega] at hz
  have hz' := congrArg (Int.cast : ℤ → ℚ) hz
  push_cast at hz' ⊢
  linear_combination -hz'

-- MODULE 7: Mathar's two recurrences from copies of the relations R1 and R2 (certificates computed by tools/p515_cert2.py)
theorem p515_ch3 (m : ℕ) : ((m.choose 3 : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) / 6 := by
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

theorem p515_ch4q (m : ℕ) :
    ((m.choose 4 : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) * ((m : ℚ) - 3) / 24 := by
  induction m with
  | zero =>
    have h : Nat.choose 0 4 = 0 := rfl
    rw [h]
    push_cast
    ring
  | succ m ih =>
    rw [Nat.choose_succ_succ' m 3, Nat.cast_add, ih, p515_ch3]
    push_cast
    ring

theorem p515_main4 : ∀ n : ℕ, 9 ≤ n →
      (241 * (n : ℚ) - 1066) * (2 * (n : ℚ) - 11) * (-5 + (n : ℚ)) ^ 2 * a n
        + (-482 * (n : ℚ) ^ 5
      + 10099 * (n : ℚ) ^ 4 - 79756 * (n : ℚ) ^ 3 + 285961 * (n : ℚ) ^ 2 - 426904 * (n : ℚ) + 149292)
          * a (n - 1)
       - (2 * (n : ℚ) - 9) * ((n : ℚ) - 3)
          * (248 * (n : ℚ) ^ 3 - 2229 * (n : ℚ) ^ 2 + 5065 * (n : ℚ) - 7134) * a (n - 2)
             + (-14 * (n : ℚ) ^ 5 - 49 * (n : ℚ) ^ 4 - 619 * (n : ℚ) ^ 3 + 13174 * (n : ℚ) ^ 2 - 51690 * (n : ℚ) + 61248)
       * a (n - 3)
        - ((n : ℚ) - 3) * ((n : ℚ) - 4) * (7 * (n : ℚ) - 87) * (2 * (n : ℚ) - 7) * a (n - 4)
        = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
  have l0 : a (k + 9) = ((p515_T 5 (k + 9) : ℤ) : ℚ) := p515_aT (k + 9) (by omega)
  have l1 : a (k + 8) = ((p515_T 5 (k + 8) : ℤ) : ℚ) := p515_aT (k + 8) (by omega)
  have l2 : a (k + 7) = ((p515_T 5 (k + 7) : ℤ) : ℚ) := p515_aT (k + 7) (by omega)
  have l3 : a (k + 6) = ((p515_T 5 (k + 6) : ℤ) : ℚ) := p515_aT (k + 6) (by omega)
  have l4 : a (k + 5) = ((p515_T 5 (k + 5) : ℤ) : ℚ) := p515_aT (k + 5) (by omega)
  have q0 := congrArg (Int.cast : ℤ → ℚ) (p515_R1 1 (k + 6))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q0
  push_cast at q0
  have q1 := congrArg (Int.cast : ℤ → ℚ) (p515_R1 1 (k + 5))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q1
  push_cast at q1
  have q2 := congrArg (Int.cast : ℤ → ℚ) (p515_R1 2 (k + 6))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q2
  push_cast at q2
  have q3 := congrArg (Int.cast : ℤ → ℚ) (p515_R1 2 (k + 5))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q3
  push_cast at q3
  have q4 := congrArg (Int.cast : ℤ → ℚ) (p515_R1 3 (k + 7))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q4
  push_cast at q4
  have q5 := congrArg (Int.cast : ℤ → ℚ) (p515_R1 3 (k + 6))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q5
  push_cast at q5
  have q6 := congrArg (Int.cast : ℤ → ℚ) (p515_R1 3 (k + 5))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q6
  push_cast at q6
  have r7 := p515_R2 1 (k + 6) (by omega)
  rw [show k + 6 - 1 = k + 5 by omega, pow_add] at r7
  have q7 := congrArg (Int.cast : ℤ → ℚ) r7
  simp only [Nat.reduceAdd] at q7
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q7
  have r8 := p515_R2 1 (k + 5) (by omega)
  rw [show k + 5 - 1 = k + 4 by omega, pow_add] at r8
  have q8 := congrArg (Int.cast : ℤ → ℚ) r8
  simp only [Nat.reduceAdd] at q8
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q8
  have r9 := p515_R2 2 (k + 7) (by omega)
  rw [show k + 7 - 2 = k + 5 by omega, pow_add] at r9
  have q9 := congrArg (Int.cast : ℤ → ℚ) r9
  simp only [Nat.reduceAdd] at q9
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q9
  have r10 := p515_R2 2 (k + 6) (by omega)
  rw [show k + 6 - 2 = k + 4 by omega, pow_add] at r10
  have q10 := congrArg (Int.cast : ℤ → ℚ) r10
  simp only [Nat.reduceAdd] at q10
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q10
  have r11 := p515_R2 2 (k + 5) (by omega)
  rw [show k + 5 - 2 = k + 3 by omega, pow_add] at r11
  have q11 := congrArg (Int.cast : ℤ → ℚ) r11
  simp only [Nat.reduceAdd] at q11
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q11
  have r12 := p515_R2 3 (k + 8) (by omega)
  rw [show k + 8 - 3 = k + 5 by omega, pow_add] at r12
  have q12 := congrArg (Int.cast : ℤ → ℚ) r12
  simp only [Nat.reduceAdd] at q12
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q12
  have r13 := p515_R2 3 (k + 7) (by omega)
  rw [show k + 7 - 3 = k + 4 by omega, pow_add] at r13
  have q13 := congrArg (Int.cast : ℤ → ℚ) r13
  simp only [Nat.reduceAdd] at q13
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q13
  have r14 := p515_R2 3 (k + 6) (by omega)
  rw [show k + 6 - 3 = k + 3 by omega, pow_add] at r14
  have q14 := congrArg (Int.cast : ℤ → ℚ) r14
  simp only [Nat.reduceAdd] at q14
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q14
  have r15 := p515_R2 3 (k + 5) (by omega)
  rw [show k + 5 - 3 = k + 2 by omega, pow_add] at r15
  have q15 := congrArg (Int.cast : ℤ → ℚ) r15
  simp only [Nat.reduceAdd] at q15
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q15
  have r16 := p515_R2 4 (k + 8) (by omega)
  rw [show k + 8 - 4 = k + 4 by omega, pow_add] at r16
  have q16 := congrArg (Int.cast : ℤ → ℚ) r16
  simp only [Nat.reduceAdd] at q16
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q16
  have r17 := p515_R2 4 (k + 7) (by omega)
  rw [show k + 7 - 4 = k + 3 by omega, pow_add] at r17
  have q17 := congrArg (Int.cast : ℤ → ℚ) r17
  simp only [Nat.reduceAdd] at q17
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q17
  have r18 := p515_R2 4 (k + 6) (by omega)
  rw [show k + 6 - 4 = k + 2 by omega, pow_add] at r18
  have q18 := congrArg (Int.cast : ℤ → ℚ) r18
  simp only [Nat.reduceAdd] at q18
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q18
  rw [show k + 9 - 1 = k + 8 by omega, show k + 9 - 2 = k + 7 by omega, show k + 9 - 3 = k + 6 by omega, show k + 9 - 4 = k + 5 by omega,
    l0, l1, l2, l3, l4]
  push_cast
  have hD : (2 * (k : ℚ) + 7) ≠ 0 := by positivity
  apply mul_left_cancel₀ hD
  linear_combination ((165315906 / 5) + (648379039 / 10) * (k : ℚ) + 55674087 * (k : ℚ) ^ 2 + (272680307 / 10) * (k : ℚ) ^ 3 + (41553696 / 5) * (k : ℚ) ^ 4
      + (8051543 / 5) * (k : ℚ) ^ 5 + 193334 * (k : ℚ) ^ 6 + (65644 / 5) * (k : ℚ) ^ 7 + (1928 / 5) * (k : ℚ) ^ 8) * q0
    + (-626857 - (9853977 / 10) * (k : ℚ) - (6449963 / 10) * (k : ℚ) ^ 2 - (1124617 / 5) * (k : ℚ) ^ 3 - 43945 * (k : ℚ) ^ 4 - 4540 * (k : ℚ) ^ 5
      - (964 / 5) * (k : ℚ) ^ 6) * q1
    + (-(273140896 / 5) - (554270528 / 5) * (k : ℚ) - (490834486 / 5) * (k : ℚ) ^ 2 - (247140564 / 5) * (k : ℚ) ^ 3 - (77209746 / 5) * (k : ℚ) ^ 4
      - (15294148 / 5) * (k : ℚ) ^ 5 - (1872516 / 5) * (k : ℚ) ^ 6 - 25872 * (k : ℚ) ^ 7 - (3856 / 5) * (k : ℚ) ^ 8) * q2
    + (-5322660 - 9738398 * (k : ℚ) - (37967116 / 5) * (k : ℚ) ^ 2 - 3271280 * (k : ℚ) ^ 3 - 840314 * (k : ℚ) ^ 4 - (642584 / 5) * (k : ℚ) ^ 5
      - (54076 / 5) * (k : ℚ) ^ 6 - (1928 / 5) * (k : ℚ) ^ 7) * q3
    + (864752 + 1115464 * (k : ℚ) + 574151 * (k : ℚ) ^ 2 + 147397 * (k : ℚ) ^ 3 + 18872 * (k : ℚ) ^ 4 + 964 * (k : ℚ) ^ 5) * q4
    + (-47180070 - 79234331 * (k : ℚ) - 57010222 * (k : ℚ) ^ 2 - 22709265 * (k : ℚ) ^ 3 - 5391248 * (k : ℚ) ^ 4 - 760562 * (k : ℚ) ^ 5
      - 58896 * (k : ℚ) ^ 6 - 1928 * (k : ℚ) ^ 7) * q5
    + (-4422110 - 6624687 * (k : ℚ) - 4112723 * (k : ℚ) ^ 2 - 1354974 * (k : ℚ) ^ 3 - 249178 * (k : ℚ) ^ 4 - 24174 * (k : ℚ) ^ 5 - 964 * (k : ℚ) ^ 6) * q6
    + ((9184217 / 5) + (63878367 / 20) * (k : ℚ) + (11916226 / 5) * (k : ℚ) ^ 2 + (19705611 / 20) * (k : ℚ) ^ 3 + (485513 / 2) * (k : ℚ) ^ 4
      + (355157 / 10) * (k : ℚ) ^ 5 + (14242 / 5) * (k : ℚ) ^ 6 + (482 / 5) * (k : ℚ) ^ 7) * q7
    + (-(89551 / 2) - (1151851 / 20) * (k : ℚ) - (592323 / 20) * (k : ℚ) ^ 2 - (38021 / 5) * (k : ℚ) ^ 3 - (9663 / 10) * (k : ℚ) ^ 4
      - (241 / 5) * (k : ℚ) ^ 5) * q8
    + (-(18368434 / 5) - (63878367 / 10) * (k : ℚ) - (23832452 / 5) * (k : ℚ) ^ 2 - (19705611 / 10) * (k : ℚ) ^ 3 - 485513 * (k : ℚ) ^ 4
      - (355157 / 5) * (k : ℚ) ^ 5 - (28484 / 5) * (k : ℚ) ^ 6 - (964 / 5) * (k : ℚ) ^ 7) * q9
    + (-(34806681 / 5) - (117885271 / 10) * (k : ℚ) - (42748698 / 5) * (k : ℚ) ^ 2 - (17128222 / 5) * (k : ℚ) ^ 3 - (8156257 / 10) * (k : ℚ) ^ 4
      - (575232 / 5) * (k : ℚ) ^ 5 - (44413 / 5) * (k : ℚ) ^ 6 - (1446 / 5) * (k : ℚ) ^ 7) * q10
    + (-442715 - (1327317 / 2) * (k : ℚ) - (2058048 / 5) * (k : ℚ) ^ 2 - (1354293 / 10) * (k : ℚ) ^ 3 - (124427 / 5) * (k : ℚ) ^ 4
      - (12073 / 5) * (k : ℚ) ^ 5 - (482 / 5) * (k : ℚ) ^ 6) * q11
    + ((9184217 / 5) + (63878367 / 20) * (k : ℚ) + (11916226 / 5) * (k : ℚ) ^ 2 + (19705611 / 20) * (k : ℚ) ^ 3 + (485513 / 2) * (k : ℚ) ^ 4
      + (355157 / 10) * (k : ℚ) ^ 5 + (14242 / 5) * (k : ℚ) ^ 6 + (482 / 5) * (k : ℚ) ^ 7) * q12
    + (-(9548959 / 2) - (204039127 / 20) * (k : ℚ) - (19030387 / 2) * (k : ℚ) ^ 2 - (50442451 / 10) * (k : ℚ) ^ 3 - (33119403 / 20) * (k : ℚ) ^ 4
      - (3434599 / 10) * (k : ℚ) ^ 5 - (438199 / 10) * (k : ℚ) ^ 6 - (15688 / 5) * (k : ℚ) ^ 7 - (482 / 5) * (k : ℚ) ^ 8) * q13
    + ((13639521 / 10) + (48996021 / 20) * (k : ℚ) + (35965813 / 20) * (k : ℚ) ^ 2 + (14175623 / 20) * (k : ℚ) ^ 3 + (3259987 / 20) * (k : ℚ) ^ 4
      + (219111 / 10) * (k : ℚ) ^ 5 + (15929 / 10) * (k : ℚ) ^ 6 + (241 / 5) * (k : ℚ) ^ 7) * q14
    + ((447755 / 2) + (1330953 / 4) * (k : ℚ) + (2056733 / 10) * (k : ℚ) ^ 2 + (1352743 / 20) * (k : ℚ) ^ 3 + (124357 / 10) * (k : ℚ) ^ 4
      + (12073 / 10) * (k : ℚ) ^ 5 + (241 / 5) * (k : ℚ) ^ 6) * q15
    + ((864752 / 5) + (1115464 / 5) * (k : ℚ) + (574151 / 5) * (k : ℚ) ^ 2 + (147397 / 5) * (k : ℚ) ^ 3 + (18872 / 5) * (k : ℚ) ^ 4
      + (964 / 5) * (k : ℚ) ^ 5) * q16
    + (-9436014 - (79234331 / 5) * (k : ℚ) - (57010222 / 5) * (k : ℚ) ^ 2 - 4541853 * (k : ℚ) ^ 3 - (5391248 / 5) * (k : ℚ) ^ 4 - (760562 / 5) * (k : ℚ) ^ 5
      - (58896 / 5) * (k : ℚ) ^ 6 - (1928 / 5) * (k : ℚ) ^ 7) * q17
    + (-884422 - (6624687 / 5) * (k : ℚ) - (4112723 / 5) * (k : ℚ) ^ 2 - (1354974 / 5) * (k : ℚ) ^ 3 - (249178 / 5) * (k : ℚ) ^ 4
      - (24174 / 5) * (k : ℚ) ^ 5 - (964 / 5) * (k : ℚ) ^ 6) * q18

-- MODULE 7b: the recurrence of order 6
theorem p515_main6 : ∀ n : ℕ, 11 ≤ n →
      4 * (210968408 * (n : ℚ) ^ 2 - 1603518486 * (n : ℚ) + 2343057493) * a n
        + (-843873632 * (n : ℚ) ^ 3
      - 4039256254 * (n : ℚ) ^ 2 + 144382575631 * (n : ℚ) - 553812368850)
          * a (n - 1)
        + (10453330198 * (n : ℚ) ^ 3
      - 175111274403 * (n : ℚ) ^ 2 + 798927275864 * (n : ℚ) - 639098546595)
          * a (n - 2)
        + (10059264970 * (n : ℚ) ^ 3
      - 98879552663 * (n : ℚ) ^ 2 + 170576803994 * (n : ℚ) - 134993524720)
          * a (n - 3)
        + (470894110 * (n : ℚ) ^ 3
      - 5178116941 * (n : ℚ) ^ 2 + 108179055193 * (n : ℚ) - 215961878286)
          * a (n - 4)
        + (1708832970 * (n : ℚ) ^ 3
      - 29554327949 * (n : ℚ) ^ 2 + 137453332457 * (n : ℚ) - 152801514054)
          * a (n - 5)
        + 3 * (569610990 * (n : ℚ) ^ 2
      - 3742686463 * (n : ℚ) + 4740040723) * a (n - 6)
        = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
  have l0 : a (k + 11) = ((p515_T 5 (k + 11) : ℤ) : ℚ) := p515_aT (k + 11) (by omega)
  have l1 : a (k + 10) = ((p515_T 5 (k + 10) : ℤ) : ℚ) := p515_aT (k + 10) (by omega)
  have l2 : a (k + 9) = ((p515_T 5 (k + 9) : ℤ) : ℚ) := p515_aT (k + 9) (by omega)
  have l3 : a (k + 8) = ((p515_T 5 (k + 8) : ℤ) : ℚ) := p515_aT (k + 8) (by omega)
  have l4 : a (k + 7) = ((p515_T 5 (k + 7) : ℤ) : ℚ) := p515_aT (k + 7) (by omega)
  have l5 : a (k + 6) = ((p515_T 5 (k + 6) : ℤ) : ℚ) := p515_aT (k + 6) (by omega)
  have l6 : a (k + 5) = ((p515_T 5 (k + 5) : ℤ) : ℚ) := p515_aT (k + 5) (by omega)
  have q0 := congrArg (Int.cast : ℤ → ℚ) (p515_R1 1 (k + 6))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q0
  push_cast at q0
  have q1 := congrArg (Int.cast : ℤ → ℚ) (p515_R1 1 (k + 5))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q1
  push_cast at q1
  have q2 := congrArg (Int.cast : ℤ → ℚ) (p515_R1 2 (k + 8))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q2
  push_cast at q2
  have q3 := congrArg (Int.cast : ℤ → ℚ) (p515_R1 2 (k + 7))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q3
  push_cast at q3
  have q4 := congrArg (Int.cast : ℤ → ℚ) (p515_R1 2 (k + 6))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q4
  push_cast at q4
  have q5 := congrArg (Int.cast : ℤ → ℚ) (p515_R1 2 (k + 5))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q5
  push_cast at q5
  have q6 := congrArg (Int.cast : ℤ → ℚ) (p515_R1 3 (k + 9))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q6
  push_cast at q6
  have q7 := congrArg (Int.cast : ℤ → ℚ) (p515_R1 3 (k + 8))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q7
  push_cast at q7
  have q8 := congrArg (Int.cast : ℤ → ℚ) (p515_R1 3 (k + 7))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q8
  push_cast at q8
  have q9 := congrArg (Int.cast : ℤ → ℚ) (p515_R1 3 (k + 6))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q9
  push_cast at q9
  have q10 := congrArg (Int.cast : ℤ → ℚ) (p515_R1 3 (k + 5))
  simp only [Nat.add_assoc, Nat.reduceAdd] at q10
  push_cast at q10
  have r11 := p515_R2 1 (k + 6) (by omega)
  rw [show k + 6 - 1 = k + 5 by omega, pow_add] at r11
  have q11 := congrArg (Int.cast : ℤ → ℚ) r11
  simp only [Nat.reduceAdd] at q11
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q11
  have r12 := p515_R2 1 (k + 5) (by omega)
  rw [show k + 5 - 1 = k + 4 by omega, pow_add] at r12
  have q12 := congrArg (Int.cast : ℤ → ℚ) r12
  simp only [Nat.reduceAdd] at q12
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q12
  have r13 := p515_R2 2 (k + 8) (by omega)
  rw [show k + 8 - 2 = k + 6 by omega, pow_add] at r13
  have q13 := congrArg (Int.cast : ℤ → ℚ) r13
  simp only [Nat.reduceAdd] at q13
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q13
  have r14 := p515_R2 2 (k + 7) (by omega)
  rw [show k + 7 - 2 = k + 5 by omega, pow_add] at r14
  have q14 := congrArg (Int.cast : ℤ → ℚ) r14
  simp only [Nat.reduceAdd] at q14
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q14
  have r15 := p515_R2 2 (k + 6) (by omega)
  rw [show k + 6 - 2 = k + 4 by omega, pow_add] at r15
  have q15 := congrArg (Int.cast : ℤ → ℚ) r15
  simp only [Nat.reduceAdd] at q15
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q15
  have r16 := p515_R2 2 (k + 5) (by omega)
  rw [show k + 5 - 2 = k + 3 by omega, pow_add] at r16
  have q16 := congrArg (Int.cast : ℤ → ℚ) r16
  simp only [Nat.reduceAdd] at q16
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q16
  have r17 := p515_R2 3 (k + 9) (by omega)
  rw [show k + 9 - 3 = k + 6 by omega, pow_add] at r17
  have q17 := congrArg (Int.cast : ℤ → ℚ) r17
  simp only [Nat.reduceAdd] at q17
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q17
  have r18 := p515_R2 3 (k + 8) (by omega)
  rw [show k + 8 - 3 = k + 5 by omega, pow_add] at r18
  have q18 := congrArg (Int.cast : ℤ → ℚ) r18
  simp only [Nat.reduceAdd] at q18
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q18
  have r19 := p515_R2 3 (k + 7) (by omega)
  rw [show k + 7 - 3 = k + 4 by omega, pow_add] at r19
  have q19 := congrArg (Int.cast : ℤ → ℚ) r19
  simp only [Nat.reduceAdd] at q19
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q19
  have r20 := p515_R2 3 (k + 6) (by omega)
  rw [show k + 6 - 3 = k + 3 by omega, pow_add] at r20
  have q20 := congrArg (Int.cast : ℤ → ℚ) r20
  simp only [Nat.reduceAdd] at q20
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q20
  have r21 := p515_R2 3 (k + 5) (by omega)
  rw [show k + 5 - 3 = k + 2 by omega, pow_add] at r21
  have q21 := congrArg (Int.cast : ℤ → ℚ) r21
  simp only [Nat.reduceAdd] at q21
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q21
  have r22 := p515_R2 4 (k + 10) (by omega)
  rw [show k + 10 - 4 = k + 6 by omega, pow_add] at r22
  have q22 := congrArg (Int.cast : ℤ → ℚ) r22
  simp only [Nat.reduceAdd] at q22
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q22
  have r23 := p515_R2 4 (k + 9) (by omega)
  rw [show k + 9 - 4 = k + 5 by omega, pow_add] at r23
  have q23 := congrArg (Int.cast : ℤ → ℚ) r23
  simp only [Nat.reduceAdd] at q23
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q23
  have r24 := p515_R2 4 (k + 8) (by omega)
  rw [show k + 8 - 4 = k + 4 by omega, pow_add] at r24
  have q24 := congrArg (Int.cast : ℤ → ℚ) r24
  simp only [Nat.reduceAdd] at q24
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q24
  have r25 := p515_R2 4 (k + 7) (by omega)
  rw [show k + 7 - 4 = k + 3 by omega, pow_add] at r25
  have q25 := congrArg (Int.cast : ℤ → ℚ) r25
  simp only [Nat.reduceAdd] at q25
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q25
  have r26 := p515_R2 4 (k + 6) (by omega)
  rw [show k + 6 - 4 = k + 2 by omega, pow_add] at r26
  have q26 := congrArg (Int.cast : ℤ → ℚ) r26
  simp only [Nat.reduceAdd] at q26
  push_cast [p515_ch4q, p515_ch3, Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right] at q26
  rw [show k + 11 - 1 = k + 10 by omega, show k + 11 - 2 = k + 9 by omega, show k + 11 - 3 = k + 8 by omega, show k + 11 - 4 = k + 7 by omega, show k
      + 11 - 5 = k + 6 by omega, show k + 11 - 6 = k + 5 by omega,
    l0, l1, l2, l3, l4, l5, l6]
  push_cast
  have hD : (2 * (k : ℚ) + 11) * (2 * (k : ℚ) + 9) * (2 * (k : ℚ) + 7) ≠ 0 := by positivity
  apply mul_left_cancel₀ hD
  linear_combination ((677274847705537956 / 5) + (508641615090771165 / 2) * (k : ℚ) + (2125221614939538379 / 10) * (k : ℚ) ^ 2 + (519524815032294643 / 5) * (k : ℚ) ^ 3
      + (164168415807068389 / 5) * (k : ℚ) ^ 4 + (34914622747501486 / 5) * (k : ℚ) ^ 5 + (5036708164425072 / 5) * (k : ℚ) ^ 6 + (483200120622848 / 5) * (k : ℚ) ^ 7
      + (29179037026576 / 5) * (k : ℚ) ^ 8 + 196552522336 * (k : ℚ) ^ 9 + (13501978112 / 5) * (k : ℚ) ^ 10) * q0
    + (-(5208396780986847 / 2) - (38386878544226179 / 10) * (k : ℚ) - (12182389528468472 / 5) * (k : ℚ) ^ 2 - (4332591981430401 / 5) * (k : ℚ) ^ 3
      - (938691042470172 / 5) * (k : ℚ) ^ 4 - (125676541763016 / 5) * (k : ℚ) ^ 5 - (9998785629936 / 5) * (k : ℚ) ^ 6 - (420495920752 / 5) * (k : ℚ) ^ 7
      - (6750989056 / 5) * (k : ℚ) ^ 8) * q1
    + (181515554301312 + 201783411692208 * (k : ℚ) + (457952091558592 / 5) * (k : ℚ) ^ 2 + (108631635025536 / 5) * (k : ℚ) ^ 3 + (14199538110976 / 5) * (k : ℚ) ^ 4
      + (969421729536 / 5) * (k : ℚ) ^ 5 + (27003956224 / 5) * (k : ℚ) ^ 6) * q2
    + (-1961862749389116 - (12577779882463392 / 5) * (k : ℚ) - (6753587894478316 / 5) * (k : ℚ) ^ 2 - (1957921517579296 / 5) * (k : ℚ) ^ 3
      - 65600350061216 * (k : ℚ) ^ 4 - (31251287237248 / 5) * (k : ℚ) ^ 5 - (1519959945664 / 5) * (k : ℚ) ^ 6 - (27003956224 / 5) * (k : ℚ) ^ 7) * q3
    + (-(1140007516747715826 / 5) - 440460924838500550 * (k : ℚ) - (1887837879435226278 / 5) * (k : ℚ) ^ 2 - (944207750602928654 / 5) * (k : ℚ) ^ 3
      - (304464318313325864 / 5) * (k : ℚ) ^ 4 - 13184751420409012 * (k : ℚ) ^ 5 - (9661282189337968 / 5) * (k : ℚ) ^ 6 - 187932246655136 * (k : ℚ) ^ 7
      - (57409066386752 / 5) * (k : ℚ) ^ 8 - (1952023245248 / 5) * (k : ℚ) ^ 9 - (27003956224 / 5) * (k : ℚ) ^ 10) * q4
    + (-22260287927239830 - 38357947513477488 * (k : ℚ) - (144539358601169422 / 5) * (k : ℚ) ^ 2 - (62416834676517754 / 5) * (k : ℚ) ^ 3
      - (16966544996473956 / 5) * (k : ℚ) ^ 4 - (2995419629885028 / 5) * (k : ℚ) ^ 5 - (340746853006872 / 5) * (k : ℚ) ^ 6 - (23771908063056 / 5) * (k : ℚ) ^ 7
      - (901750743008 / 5) * (k : ℚ) ^ 8 - (13501978112 / 5) * (k : ℚ) ^ 9) * q5
    + (28361805359580 + 27983432406960 * (k : ℚ) + 10813073810336 * (k : ℚ) ^ 2 + 2043104368256 * (k : ℚ) ^ 3 + 188347519936 * (k : ℚ) ^ 4
      + 6750989056 * (k : ℚ) ^ 5) * q6
    + (-598774682066715 - 674124042401919 * (k : ℚ) - 308033920318016 * (k : ℚ) ^ 2 - 72649211318648 * (k : ℚ) ^ 3 - 9215171426768 * (k : ℚ) ^ 4
      - 581839484464 * (k : ℚ) ^ 5 - 13501978112 * (k : ℚ) ^ 6) * q7
    + (5381804586305322 + 6841895626785237 * (k : ℚ) + 3640457772405710 * (k : ℚ) ^ 2 + 1044586882364632 * (k : ℚ) ^ 3 + 172828123297392 * (k : ℚ) ^ 4
      + 16210635624912 * (k : ℚ) ^ 5 + 773481950944 * (k : ℚ) ^ 6 + 13501978112 * (k : ℚ) ^ 7) * q8
    + (-187969722481468620 - 301865002851567271 * (k : ℚ) - 212697229457924141 * (k : ℚ) ^ 2 - 86096110354657022 * (k : ℚ) ^ 3 - 21984584183710458 * (k : ℚ) ^ 4
      - 3653481144764472 * (k : ℚ) ^ 5 - 392123066274192 * (k : ℚ) ^ 6 - 25898016128512 * (k : ℚ) ^ 7 - 935505688288 * (k : ℚ) ^ 8
      - 13501978112 * (k : ℚ) ^ 9) * q9
    + (-18533863255978845 - 25759924396556117 * (k : ℚ) - 15484426302062849 * (k : ℚ) ^ 2 - 5234586627420912 * (k : ℚ) ^ 3 - 1081609186029318 * (k : ℚ) ^ 4
      - 138577495384116 * (k : ℚ) ^ 5 - 10594086818520 * (k : ℚ) ^ 6 - 430622404336 * (k : ℚ) ^ 7 - 6750989056 * (k : ℚ) ^ 8) * q10
    + ((37626380428085442 / 5) + (249133003558796921 / 20) * (k : ℚ) + (180772845313549393 / 20) * (k : ℚ) ^ 2 + 3763910774652725 * (k : ℚ) ^ 3
      + (9876688923779321 / 10) * (k : ℚ) ^ 4 + (842291383330158 / 5) * (k : ℚ) ^ 5 + 18528251456716 * (k : ℚ) ^ 6 + (6257505082696 / 5) * (k : ℚ) ^ 7
      + (230500927544 / 5) * (k : ℚ) ^ 8 + (3375494528 / 5) * (k : ℚ) ^ 9) * q11
    + (-(744056682998121 / 4) - (4420901673463567 / 20) * (k : ℚ) - (221756795857283 / 2) * (k : ℚ) ^ 2 - (302146288979653 / 10) * (k : ℚ) ^ 3
      - (23885604607919 / 5) * (k : ℚ) ^ 4 - 430487476162 * (k : ℚ) ^ 5 - (99216864764 / 5) * (k : ℚ) ^ 6 - (1687747264 / 5) * (k : ℚ) ^ 7) * q12
    + (8250707013696 + 7671844710792 * (k : ℚ) + (13841599879216 / 5) * (k : ℚ) ^ 2 + (2421147068576 / 5) * (k : ℚ) ^ 3 + (205224992576 / 5) * (k : ℚ) ^ 4
      + (6750989056 / 5) * (k : ℚ) ^ 5) * q13
    + (-(75797722731001194 / 5) - (250288329379146049 / 10) * (k : ℚ) - (181266504897302733 / 10) * (k : ℚ) ^ 2 - (37693030099309062 / 5) * (k : ℚ) ^ 3
      - 1976585699635629 * (k : ℚ) ^ 4 - 336986475439196 * (k : ℚ) ^ 5 - (185289265556216 / 5) * (k : ℚ) ^ 6 - (12515010165392 / 5) * (k : ℚ) ^ 7
      - (461001855088 / 5) * (k : ℚ) ^ 8 - (6750989056 / 5) * (k : ℚ) ^ 9) * q14
    + (-(288142666159547457 / 10) - (461847993770614993 / 10) * (k : ℚ) - (324792455468164661 / 10) * (k : ℚ) ^ 2 - (131199970567944989 / 10) * (k : ℚ) ^ 3
      - (16713248405064421 / 5) * (k : ℚ) ^ 4 - (2770555817553127 / 5) * (k : ℚ) ^ 5 - 59308815085602 * (k : ℚ) ^ 6 - 3905558440588 * (k : ℚ) ^ 7
      - 140663402696 * (k : ℚ) ^ 8 - (10126483584 / 5) * (k : ℚ) ^ 9) * q15
    + (-(3708000902449845 / 2) - 2577698735211611 * (k : ℚ) - (15495328486121897 / 10) * (k : ℚ) ^ 2 - 523742937118092 * (k : ℚ) ^ 3
      - (540968158399443 / 5) * (k : ℚ) ^ 4 - (69295583023938 / 5) * (k : ℚ) ^ 5 - 1059408681852 * (k : ℚ) ^ 6 - (215311202168 / 5) * (k : ℚ) ^ 7
      - (3375494528 / 5) * (k : ℚ) ^ 8) * q16
    + (-15212241056502 - 14306110306884 * (k : ℚ) - (26168936723992 / 5) * (k : ℚ) ^ 2 - (4653272786992 / 5) * (k : ℚ) ^ 3 - (402011248832 / 5) * (k : ℚ) ^ 4
      - (13501978112 / 5) * (k : ℚ) ^ 5) * q17
    + ((77022032410325709 / 10) + (253024510797475423 / 20) * (k : ℚ) + (182498061603245717 / 20) * (k : ℚ) ^ 2 + (18917250428205003 / 5) * (k : ℚ) ^ 3
      + (9900112290968417 / 10) * (k : ℚ) ^ 4 + (842970351434318 / 5) * (k : ℚ) ^ 5 + (92654759261692 / 5) * (k : ℚ) ^ 6 + (6257505082696 / 5) * (k : ℚ) ^ 7
      + (230500927544 / 5) * (k : ℚ) ^ 8 + (3375494528 / 5) * (k : ℚ) ^ 9) * q18
    + (-(74860287342814665 / 4) - (157475341258716781 / 4) * (k : ℚ) - (723148631259656901 / 20) * (k : ℚ) ^ 2 - (382905166117996017 / 20) * (k : ℚ) ^ 3
      - (32379606120844181 / 5) * (k : ℚ) ^ 4 - (14601373865922059 / 10) * (k : ℚ) ^ 5 - (1107371101864068 / 5) * (k : ℚ) ^ 6 - (110882245515304 / 5) * (k : ℚ) ^ 7
      - (6940569129008 / 5) * (k : ℚ) ^ 8 - (240627411128 / 5) * (k : ℚ) ^ 9 - (3375494528 / 5) * (k : ℚ) ^ 10) * q19
    + ((132309767337146307 / 20) + (51497740372835949 / 5) * (k : ℚ) + (14044730549515611 / 2) * (k : ℚ) ^ 2 + (10978710351166069 / 4) * (k : ℚ) ^ 3
      + (3375507281019282 / 5) * (k : ℚ) ^ 4 + (1077901219151179 / 10) * (k : ℚ) ^ 5 + (55437409942689 / 5) * (k : ℚ) ^ 6 + (3503015524246 / 5) * (k : ℚ) ^ 7
      + (121157579196 / 5) * (k : ℚ) ^ 8 + (1687747264 / 5) * (k : ℚ) ^ 9) * q20
    + ((3720283414990605 / 4) + 1291239589115422 * (k : ℚ) + (15508741466327717 / 20) * (k : ℚ) ^ 2 + 261951542418468 * (k : ℚ) ^ 3
      + (541002335058843 / 10) * (k : ℚ) ^ 4 + (34647791511969 / 5) * (k : ℚ) ^ 5 + 529704340926 * (k : ℚ) ^ 6 + (107655601084 / 5) * (k : ℚ) ^ 7
      + (1687747264 / 5) * (k : ℚ) ^ 8) * q21
    + (5672361071916 + 5596686481392 * (k : ℚ) + (10813073810336 / 5) * (k : ℚ) ^ 2 + (2043104368256 / 5) * (k : ℚ) ^ 3 + (188347519936 / 5) * (k : ℚ) ^ 4
      + (6750989056 / 5) * (k : ℚ) ^ 5) * q22
    + (-119754936413343 - (674124042401919 / 5) * (k : ℚ) - (308033920318016 / 5) * (k : ℚ) ^ 2 - (72649211318648 / 5) * (k : ℚ) ^ 3
      - (9215171426768 / 5) * (k : ℚ) ^ 4 - (581839484464 / 5) * (k : ℚ) ^ 5 - (13501978112 / 5) * (k : ℚ) ^ 6) * q23
    + ((5381804586305322 / 5) + (6841895626785237 / 5) * (k : ℚ) + 728091554481142 * (k : ℚ) ^ 2 + (1044586882364632 / 5) * (k : ℚ) ^ 3
      + (172828123297392 / 5) * (k : ℚ) ^ 4 + (16210635624912 / 5) * (k : ℚ) ^ 5 + (773481950944 / 5) * (k : ℚ) ^ 6 + (13501978112 / 5) * (k : ℚ) ^ 7) * q24
    + (-37593944496293724 - (301865002851567271 / 5) * (k : ℚ) - (212697229457924141 / 5) * (k : ℚ) ^ 2 - (86096110354657022 / 5) * (k : ℚ) ^ 3
      - (21984584183710458 / 5) * (k : ℚ) ^ 4 - (3653481144764472 / 5) * (k : ℚ) ^ 5 - (392123066274192 / 5) * (k : ℚ) ^ 6 - (25898016128512 / 5) * (k : ℚ) ^ 7
      - (935505688288 / 5) * (k : ℚ) ^ 8 - (13501978112 / 5) * (k : ℚ) ^ 9) * q25
    + (-3706772651195769 - (25759924396556117 / 5) * (k : ℚ) - (15484426302062849 / 5) * (k : ℚ) ^ 2 - (5234586627420912 / 5) * (k : ℚ) ^ 3
      - (1081609186029318 / 5) * (k : ℚ) ^ 4 - (138577495384116 / 5) * (k : ℚ) ^ 5 - 2118817363704 * (k : ℚ) ^ 6 - (430622404336 / 5) * (k : ℚ) ^ 7
      - (6750989056 / 5) * (k : ℚ) ^ 8) * q26

end OeisA000185Corrected

open OMA.S_oeis_a000185 OeisA000185Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a000185.main := by
  exact ⟨⟨p515_main6, p515_main4⟩, p515_cong⟩
