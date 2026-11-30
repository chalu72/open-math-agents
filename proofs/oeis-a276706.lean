import OMAStatements.S_oeis_a276706

import Mathlib

/-!
# OEIS A276706 (records of lcm(n + 3, n - 3)): recurrence for n > 9, closed form and g.f.

For `n ≡ 2, 4 (mod 6)`, `n + 3` and `n - 3` are coprime, so `L n = (n + 3) (n - 3)`
(`L_coprime`), which exceeds every earlier value (`record_of`, for `n ≥ 8`). For the other
residues and `n ≥ 9`, `L n` is at most half (or a third) of that product and one of
`n - 1, n - 2, n - 3` is a larger earlier value (`not_record`). So the records are
1, 2, 4, 5, 6, 7 and then the numbers `≡ 2, 4 (mod 6)` from 8 on; counting them (`count_a`,
`count_b`) gives `a (2 q + 7) = 8 + 6 q` and `a (2 q + 8) = 10 + 6 q`.
-/

namespace A276706Corrected
open OMA.S_oeis_a276706 PowerSeries

lemma L_eq (n : ℕ) (hn : 3 ≤ n) : L n = Nat.lcm (n + 3) (n - 3) := by
  unfold L
  have e : ((n : ℤ) - 3).natAbs = n - 3 := by omega
  rw [e]

lemma L_le (n : ℕ) (hn : 4 ≤ n) : L n ≤ (n + 3) * (n - 3) := by
  rw [L_eq n (by omega)]
  exact Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul _ _)

/-- For `n ≡ 2, 4 (mod 6)` the numbers `n + 3` and `n - 3` are coprime. -/
lemma L_coprime (n : ℕ) (hn : 4 ≤ n) (h : n % 6 = 2 ∨ n % 6 = 4) : L n = (n + 3) * (n - 3) := by
  rw [L_eq n (by omega)]
  apply Nat.Coprime.lcm_eq_mul
  have h1 := Nat.gcd_dvd_left (n + 3) (n - 3)
  have h2 := Nat.gcd_dvd_right (n + 3) (n - 3)
  have hd : Nat.gcd (n + 3) (n - 3) ∣ 6 := by
    have h3 := Nat.dvd_sub h1 h2
    have e : n + 3 - (n - 3) = 6 := by omega
    rwa [e] at h3
  have hle : Nat.gcd (n + 3) (n - 3) ≤ 6 := Nat.le_of_dvd (by norm_num) hd
  have hpos : 0 < Nat.gcd (n + 3) (n - 3) := Nat.gcd_pos_of_pos_left _ (by omega)
  unfold Nat.Coprime
  generalize Nat.gcd (n + 3) (n - 3) = g at *
  interval_cases g <;> omega

lemma L_odd (c n : ℕ) (hc : 2 ≤ c) (hn : n = 2 * c + 1) : L n ≤ 2 * ((c + 2) * (c - 1)) := by
  subst hn
  rw [L_eq _ (by omega)]
  have e1 : 2 * c + 1 + 3 = 2 * (c + 2) := by ring
  have e2 : 2 * c + 1 - 3 = 2 * (c - 1) := by omega
  rw [e1, e2, Nat.lcm_mul_left]
  exact Nat.mul_le_mul_left _
    (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul _ _))

lemma L_six (c n : ℕ) (hc : 1 ≤ c) (hn : n = 6 * c) :
    L n ≤ 3 * ((2 * c + 1) * (2 * c - 1)) := by
  subst hn
  rw [L_eq _ (by omega)]
  have e1 : 6 * c + 3 = 3 * (2 * c + 1) := by ring
  have e2 : 6 * c - 3 = 3 * (2 * c - 1) := by omega
  rw [e1, e2, Nat.lcm_mul_left]
  exact Nat.mul_le_mul_left _
    (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul _ _))

lemma L1 : L 1 = 4 := by decide
lemma L2 : L 2 = 5 := by decide
lemma L3 : L 3 = 0 := by decide

lemma record_of (n : ℕ) (hn : 8 ≤ n) (h : n % 6 = 2 ∨ n % 6 = 4) : IsRecord n := by
  have hn2 : 55 ≤ (n + 3) * (n - 3) := by
    have h1 : 11 ≤ n + 3 := by omega
    have h2 : 5 ≤ n - 3 := by omega
    nlinarith
  refine ⟨by omega, ?_, ?_⟩
  · rw [L_coprime n (by omega) h]
    omega
  · intro j hj hj1
    rw [L_coprime n (by omega) h]
    rcases Nat.lt_or_ge j 4 with h4 | h4
    · interval_cases j
      · rw [L1]; omega
      · rw [L2]; omega
      · rw [L3]; omega
    · have h1 : j + 3 < n + 3 := by omega
      have h2 : j - 3 ≤ n - 3 := by omega
      have h3 : 0 < j - 3 := by omega
      calc L j ≤ (j + 3) * (j - 3) := L_le j h4
        _ < (n + 3) * (j - 3) := Nat.mul_lt_mul_of_pos_right h1 h3
        _ ≤ (n + 3) * (n - 3) := Nat.mul_le_mul_left _ h2

lemma not_record (n : ℕ) (hn : 9 ≤ n) (h : ¬ (n % 6 = 2 ∨ n % 6 = 4)) : ¬ IsRecord n := by
  rintro ⟨_, _, hrec⟩
  have key : ∃ j, j < n ∧ 8 ≤ j ∧ (j % 6 = 2 ∨ j % 6 = 4) ∧ L n ≤ (j + 3) * (j - 3) := by
    have h6 : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 3 ∨ n % 6 = 5 := by omega
    rcases h6 with h0 | h1 | h3 | h5
    · obtain ⟨d, hd⟩ : ∃ d, n = 6 * (d + 2) := ⟨n / 6 - 2, by omega⟩
      refine ⟨n - 2, by omega, by omega, by omega, ?_⟩
      refine (L_six (d + 2) n (by omega) hd).trans ?_
      have e1 : 2 * (d + 2) - 1 = 2 * d + 3 := by omega
      have e2 : n - 2 + 3 = 6 * d + 13 := by omega
      have e3 : n - 2 - 3 = 6 * d + 7 := by omega
      rw [e1, e2, e3]
      nlinarith
    · obtain ⟨d, hd⟩ : ∃ d, n = 6 * (d + 2) + 1 := ⟨n / 6 - 2, by omega⟩
      refine ⟨n - 3, by omega, by omega, by omega, ?_⟩
      refine (L_odd (3 * d + 6) n (by omega) (by omega)).trans ?_
      have e1 : 3 * d + 6 - 1 = 3 * d + 5 := by omega
      have e2 : n - 3 + 3 = 6 * d + 13 := by omega
      have e3 : n - 3 - 3 = 6 * d + 7 := by omega
      rw [e1, e2, e3]
      nlinarith
    · obtain ⟨d, hd⟩ : ∃ d, n = 6 * (d + 1) + 3 := ⟨n / 6 - 1, by omega⟩
      refine ⟨n - 1, by omega, by omega, by omega, ?_⟩
      refine (L_odd (3 * d + 4) n (by omega) (by omega)).trans ?_
      have e1 : 3 * d + 4 - 1 = 3 * d + 3 := by omega
      have e2 : n - 1 + 3 = 6 * d + 11 := by omega
      have e3 : n - 1 - 3 = 6 * d + 5 := by omega
      rw [e1, e2, e3]
      nlinarith
    · obtain ⟨d, hd⟩ : ∃ d, n = 6 * (d + 1) + 5 := ⟨n / 6 - 1, by omega⟩
      refine ⟨n - 1, by omega, by omega, by omega, ?_⟩
      refine (L_odd (3 * d + 5) n (by omega) (by omega)).trans ?_
      have e1 : 3 * d + 5 - 1 = 3 * d + 4 := by omega
      have e2 : n - 1 + 3 = 6 * d + 13 := by omega
      have e3 : n - 1 - 3 = 6 * d + 7 := by omega
      rw [e1, e2, e3]
      nlinarith
  obtain ⟨j, hjn, hj8, hjm, hle⟩ := key
  have h1 := hrec j hjn (by omega)
  rw [L_coprime j (by omega) hjm] at h1
  omega

lemma count8 : Nat.count IsRecord 8 = 6 := by decide

lemma count_a (q : ℕ) : Nat.count IsRecord (8 + 6 * q) = 6 + 2 * q := by
  induction q with
  | zero => exact count8
  | succ q ih =>
    have e : 8 + 6 * (q + 1) = 8 + 6 * q + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    rw [e]
    simp only [Nat.count_succ]
    rw [ih, if_pos (record_of (8 + 6 * q) (by omega) (by omega)),
      if_neg (not_record (8 + 6 * q + 1) (by omega) (by omega)),
      if_pos (record_of (8 + 6 * q + 1 + 1) (by omega) (by omega)),
      if_neg (not_record (8 + 6 * q + 1 + 1 + 1) (by omega) (by omega)),
      if_neg (not_record (8 + 6 * q + 1 + 1 + 1 + 1) (by omega) (by omega)),
      if_neg (not_record (8 + 6 * q + 1 + 1 + 1 + 1 + 1) (by omega) (by omega))]
    ring

lemma count_b (q : ℕ) : Nat.count IsRecord (10 + 6 * q) = 7 + 2 * q := by
  have e : 10 + 6 * q = 8 + 6 * q + 1 + 1 := by ring
  rw [e]
  simp only [Nat.count_succ]
  rw [count_a, if_pos (record_of (8 + 6 * q) (by omega) (by omega)),
    if_neg (not_record (8 + 6 * q + 1) (by omega) (by omega))]
  omega

lemma a_odd (q : ℕ) : a (2 * q + 7) = 8 + 6 * q := by
  unfold a
  have h := Nat.nth_count (record_of (8 + 6 * q) (by omega) (by omega))
  rw [count_a] at h
  have e : 2 * q + 7 - 1 = 6 + 2 * q := by omega
  rw [e]
  exact h

lemma a_even (q : ℕ) : a (2 * q + 8) = 10 + 6 * q := by
  unfold a
  have h := Nat.nth_count (record_of (10 + 6 * q) (by omega) (by omega))
  rw [count_b] at h
  have e : 2 * q + 8 - 1 = 7 + 2 * q := by omega
  rw [e]
  exact h

lemma a_small (k n : ℕ) (hr : IsRecord n) (hc : Nat.count IsRecord n = k) : a (k + 1) = n := by
  unfold a
  have h := Nat.nth_count hr
  rw [hc] at h
  exact h

lemma a1 : a 1 = 1 := a_small 0 1 (by decide) (by decide)
lemma a2 : a 2 = 2 := a_small 1 2 (by decide) (by decide)
lemma a3 : a 3 = 4 := a_small 2 4 (by decide) (by decide)
lemma a4 : a 4 = 5 := a_small 3 5 (by decide) (by decide)
lemma a5 : a 5 = 6 := a_small 4 6 (by decide) (by decide)
lemma a6 : a 6 = 7 := a_small 5 7 (by decide) (by decide)
lemma a7 : a 7 = 8 := a_odd 0
lemma a8 : a 8 = 10 := a_even 0
lemma a9 : a 9 = 14 := a_odd 1

lemma rec_big (m : ℕ) : (a (m + 10) : ℤ) = a (m + 9) + a (m + 8) - a (m + 7) := by
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · have e1 : 2 * i + 10 = 2 * (i + 1) + 8 := by ring
    have e2 : 2 * i + 9 = 2 * (i + 1) + 7 := by ring
    have e3 : 2 * i + 8 = 2 * i + 8 := rfl
    rw [e1, e2, a_even, a_odd, a_even, a_odd]
    push_cast
    ring
  · have e1 : 2 * i + 1 + 10 = 2 * (i + 2) + 7 := by ring
    have e2 : 2 * i + 1 + 9 = 2 * (i + 1) + 8 := by ring
    have e3 : 2 * i + 1 + 8 = 2 * (i + 1) + 7 := by ring
    have e4 : 2 * i + 1 + 7 = 2 * i + 8 := by ring
    rw [e1, e2, e3, e4, a_odd, a_even, a_odd, a_even]
    push_cast
    ring

end A276706Corrected

open OMA.S_oeis_a276706 A276706Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a276706.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    have e1 : m + 10 - 1 = m + 9 := by omega
    have e2 : m + 10 - 2 = m + 8 := by omega
    have e3 : m + 10 - 3 = m + 7 := by omega
    rw [e1, e2, e3]
    exact rec_big m
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
    · have hp : (-1 : ℤ) ^ (2 * q + 7) = -1 := Odd.neg_one_pow ⟨q + 3, by ring⟩
      rw [a_odd, hp]
      push_cast
      ring
    · have e : 2 * q + 1 + 7 = 2 * q + 8 := by ring
      have hp : (-1 : ℤ) ^ (2 * q + 8) = 1 := Even.neg_one_pow ⟨q + 4, by ring⟩
      rw [e, a_even, hp]
      push_cast
      ring
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) ^ 2 * (1 + X) : ℤ⟦X⟧) = 1 - X ^ 1 - X ^ 2 + X ^ 3 := by
      ring
    have h2 : (X * (1 + X + X ^ 2 - X ^ 4 + X ^ 7 + 3 * X ^ 8) : ℤ⟦X⟧) =
        X ^ 1 + X ^ 2 + X ^ 3 - X ^ 5 + X ^ 8 + C 3 * X ^ 9 := by
      rw [← hC 3]
      ring
    rw [h1, h2, mul_add, mul_sub, mul_sub, mul_one]
    ext n
    simp only [map_add, map_sub, coeff_mul_X_pow', coeff_C, coeff_X_pow, coeff_mk]
    rcases Nat.lt_or_ge n 10 with h | h
    · interval_cases n <;> simp [a1, a2, a3, a4, a5, a6, a7, a8, a9]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
      have e1 : m + 10 - 1 = m + 9 := by omega
      have e2 : m + 10 - 2 = m + 8 := by omega
      have e3 : m + 10 - 3 = m + 7 := by omega
      simp only [e1, e2, e3]
      have hr := rec_big m
      simp
      linarith

