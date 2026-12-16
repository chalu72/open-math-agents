import OMAStatements.S_mo_495589

import Mathlib

/-!
# MathOverflow 495589: first non-integral term of w(n+1) = (n+1)(w(n) + w(n)^k)/(n+2), for k ≥ 1

Residues modulo 60 for the two equivalences; k = 1 and a prime index for the last clause.
-/

namespace MO495589Corrected
open OMA.S_mo_495589

theorem p117_six (x : ℕ) : x ^ 6 % 60 = x ^ 2 % 60 := by
  have h : ∀ y, y < 60 → y ^ 6 % 60 = y ^ 2 % 60 := by decide
  rw [Nat.pow_mod, h _ (Nat.mod_lt _ (by norm_num)), ← Nat.pow_mod]

theorem p117_step (x m : ℕ) (hm : 2 ≤ m) : x ^ (m + 4) % 60 = x ^ m % 60 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have e1 : x ^ (n + 2 + 4) = x ^ n * x ^ 6 := by ring
  have e2 : x ^ (n + 2) = x ^ n * x ^ 2 := by ring
  rw [e1, e2, Nat.mul_mod, p117_six, ← Nat.mul_mod]

theorem p117_per (x s t : ℕ) (hs : 2 ≤ s) : x ^ (s + 4 * t) % 60 = x ^ s % 60 := by
  induction t with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]
  | succ t ih =>
    rw [show s + 4 * (t + 1) = (s + 4 * t) + 4 by ring, p117_step _ _ (by omega), ih]

def p117e (k : ℕ) : ℕ := if k ≤ 1 then k else (k - 2) % 4 + 2

theorem p117_e_props (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ p117e k ∧ p117e k < 6 ∧ k % 4 = p117e k % 4 := by
  unfold p117e
  split_ifs with h <;> omega

theorem p117_red (x k : ℕ) : x ^ k % 60 = x ^ p117e k % 60 := by
  unfold p117e
  split_ifs with h
  · rfl
  · rw [← p117_per x ((k - 2) % 4 + 2) ((k - 2) / 4) (by omega)]
    rw [show (k - 2) % 4 + 2 + 4 * ((k - 2) / 4) = k by omega]

theorem p117_powM (a k M b : ℕ) (hM : M ∣ 60) (ha : a % M = b) :
    a ^ k % M = b ^ p117e k % M := by
  rw [← Nat.mod_mod_of_dvd (a ^ k) hM, p117_red, Nat.mod_mod_of_dvd _ hM, Nat.pow_mod, ha]

def p117B1 (r e : ℕ) : ℕ := ((r + r ^ e) % 60) / 2
def p117C2 (r e : ℕ) : ℕ := (2 * (p117B1 r e + p117B1 r e ^ e)) % 60
def p117C3 (r e : ℕ) : ℕ := (3 * (p117C2 r e / 3 + (p117C2 r e / 3) ^ e)) % 20
def p117C4 (r e : ℕ) : ℕ := (4 * (p117C3 r e / 4 + (p117C3 r e / 4) ^ e)) % 5

theorem p117_m1 : ∀ r, r < 60 → ∀ e, e < 5 → (r + r ^ (e + 1)) % 2 = 0 := by
  decide

theorem p117_m2 : ∀ r, r < 60 → ∀ e, e < 5 →
    ((p117C2 r (e + 1) % 3 ≠ 0) ↔
      ((e + 1) % 2 = 1 ∧ (r % 3 = 1 ∨ r % 3 = 2)) ∨ ((e + 1) % 2 = 0 ∧ r % 3 = 1)) := by
  decide

def p117F5 (r e : ℕ) : Bool :=
  p117C2 r e % 3 == 0 && p117C3 r e % 4 == 0 && p117C4 r e != 0

def p117G5 (r e : ℕ) : Bool :=
  (e % 4 == 1 && (r % 15 == 3 || r % 15 == 6 || r % 15 == 9 || r % 15 == 12)) ||
  (e % 4 == 0 && (r % 15 == 3 || r % 15 == 6 || r % 15 == 8 || r % 15 == 11))

theorem p117_m3b : ∀ r, r < 60 → ∀ e, e < 5 → p117F5 r (e + 1) = p117G5 r (e + 1) := by
  decide

theorem p117_m3 (r e : ℕ) (h : p117F5 r e = p117G5 r e) :
    ((p117C2 r e % 3 = 0 ∧ p117C3 r e % 4 = 0 ∧ p117C4 r e ≠ 0) ↔
      (e % 4 = 1 ∧ (r % 15 = 3 ∨ r % 15 = 6 ∨ r % 15 = 9 ∨ r % 15 = 12)) ∨
      (e % 4 = 0 ∧ (r % 15 = 3 ∨ r % 15 = 6 ∨ r % 15 = 8 ∨ r % 15 = 11))) := by
  have h2 := Bool.eq_iff_iff.mp h
  simp only [p117F5, p117G5, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    ne_eq] at h2
  simpa only [and_assoc, or_assoc, ne_eq] using h2

theorem p117_wstep (k l n : ℕ) : weighted k l (n + 1) =
    ((n : ℚ) + 1) * (weighted k l n + weighted k l n ^ k) / ((n : ℚ) + 2) := rfl

theorem p117_next (k l n n' a d m : ℕ) (hn : n' = n + 1) (hd : d = n + 2)
    (hm : m = (n + 1) * (a + a ^ k)) (h : weighted k l n = (a : ℚ)) :
    ((weighted k l n').den = 1 ↔ d ∣ m) ∧ (d ∣ m → weighted k l n' = ((m / d : ℕ) : ℚ)) := by
  have hw : weighted k l n' = (m : ℚ) / (d : ℚ) := by
    subst hn hd hm
    rw [p117_wstep, h]
    push_cast
    ring
  have hd0 : d ≠ 0 := by omega
  refine ⟨by rw [hw]; exact Rat.den_div_natCast_eq_one_iff m d hd0, fun hdm => ?_⟩
  rw [hw, Nat.cast_div hdm (by exact_mod_cast hd0)]

theorem p117_den0 (k l : ℕ) : (weighted k l 0).den = 1 := by
  have h := Rat.den_div_natCast_eq_one_iff l 1 one_ne_zero
  simp only [Nat.cast_one, div_one] at h
  exact h.mpr (one_dvd l)

theorem p117_ff3 (k l : ℕ) : firstFailure k l 3 ↔
    (weighted k l 2).den ≠ 1 ∧ (weighted k l 0).den = 1 ∧ (weighted k l 1).den = 1 := by
  unfold firstFailure
  constructor
  · rintro ⟨-, h, h'⟩
    exact ⟨h, h' 1 (by norm_num) (by norm_num), h' 2 (by norm_num) (by norm_num)⟩
  · rintro ⟨h, h0, h1⟩
    refine ⟨by norm_num, h, fun j hj hj' => ?_⟩
    interval_cases j
    · exact h0
    · exact h1

theorem p117_ff5 (k l : ℕ) : firstFailure k l 5 ↔
    (weighted k l 4).den ≠ 1 ∧ (weighted k l 0).den = 1 ∧ (weighted k l 1).den = 1 ∧
      (weighted k l 2).den = 1 ∧ (weighted k l 3).den = 1 := by
  unfold firstFailure
  constructor
  · rintro ⟨-, h, h'⟩
    exact ⟨h, h' 1 (by norm_num) (by norm_num), h' 2 (by norm_num) (by norm_num),
      h' 3 (by norm_num) (by norm_num), h' 4 (by norm_num) (by norm_num)⟩
  · rintro ⟨h, h0, h1, h2, h3⟩
    refine ⟨by norm_num, h, fun j hj hj' => ?_⟩
    interval_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3

theorem p117_partI (k l : ℕ) (hk : 1 ≤ k) :
      (firstFailure k l 3 ↔
        (k % 2 = 1 ∧ (l % 3 = 1 ∨ l % 3 = 2)) ∨ (k % 2 = 0 ∧ l % 3 = 1)) ∧
      (firstFailure k l 5 ↔
        (k % 4 = 1 ∧ (l % 15 = 3 ∨ l % 15 = 6 ∨ l % 15 = 9 ∨ l % 15 = 12)) ∨
        (k % 4 = 0 ∧ (l % 15 = 3 ∨ l % 15 = 6 ∨ l % 15 = 8 ∨ l % 15 = 11))) := by
  obtain ⟨he1, he6, hek⟩ := p117_e_props k hk
  have hr : l % 60 < 60 := Nat.mod_lt _ (by norm_num)
  obtain ⟨e', he'⟩ : ∃ e', p117e k = e' + 1 := ⟨p117e k - 1, by omega⟩
  have hev := p117_m1 (l % 60) hr e' (by omega)
  have hm2 := p117_m2 (l % 60) hr e' (by omega)
  have hm3 := p117_m3 (l % 60) (e' + 1) (p117_m3b (l % 60) hr e' (by omega))
  rw [← he'] at hev hm2 hm3
  have h3 : l % 60 % 3 = l % 3 := Nat.mod_mod_of_dvd l (by norm_num)
  have h15 : l % 60 % 15 = l % 15 := Nat.mod_mod_of_dvd l (by norm_num)
  have hk2 : p117e k % 2 = k % 2 := by omega
  have hk4 : p117e k % 4 = k % 4 := by omega
  rw [h3, hk2] at hm2
  rw [h15, hk4] at hm3
  rw [← hm2, ← hm3]
  clear hm2 hm3 h3 h15 hk2 hk4 he' he1 he6 hek
  have hpl : l ^ k % 60 = (l % 60) ^ p117e k % 60 := p117_powM l k 60 (l % 60) dvd_rfl rfl
  obtain ⟨a1, ha1⟩ : ∃ a1, l + l ^ k = 2 * a1 := ⟨(l + l ^ k) / 2, by omega⟩
  have hden0 := p117_den0 k l
  have hw1 := p117_next k l 0 1 l 2 (l + l ^ k) rfl rfl (by ring) rfl
  have hden1 : (weighted k l 1).den = 1 := hw1.1.mpr ⟨a1, ha1⟩
  have hv1 : weighted k l 1 = (a1 : ℚ) := by
    rw [hw1.2 ⟨a1, ha1⟩, ha1, Nat.mul_div_cancel_left a1 (by norm_num : 0 < 2)]
  have hb1 : a1 % 30 = p117B1 (l % 60) (p117e k) := by unfold p117B1; omega
  have hp1 := p117_powM a1 k 30 _ (by norm_num) hb1
  have hc2 : 2 * (a1 + a1 ^ k) % 60 = p117C2 (l % 60) (p117e k) := by unfold p117C2; omega
  have hw2 := p117_next k l 1 2 a1 3 (2 * (a1 + a1 ^ k)) rfl rfl (by ring) hv1
  constructor
  · rw [p117_ff3]
    constructor
    · rintro ⟨h, -, -⟩
      rw [Ne, hw2.1] at h
      omega
    · intro h
      refine ⟨?_, hden0, hden1⟩
      rw [Ne, hw2.1]
      omega
  · rw [p117_ff5]
    by_cases D2 : 3 ∣ 2 * (a1 + a1 ^ k)
    · obtain ⟨a2, ha2⟩ := D2
      have hden2 : (weighted k l 2).den = 1 := hw2.1.mpr ⟨a2, ha2⟩
      have hv2 : weighted k l 2 = (a2 : ℚ) := by
        rw [hw2.2 ⟨a2, ha2⟩, ha2, Nat.mul_div_cancel_left a2 (by norm_num : 0 < 3)]
      have hb2 : a2 % 20 = p117C2 (l % 60) (p117e k) / 3 := by omega
      have hp2 := p117_powM a2 k 20 _ (by norm_num) hb2
      have hc3 : 3 * (a2 + a2 ^ k) % 20 = p117C3 (l % 60) (p117e k) := by unfold p117C3; omega
      have hw3 := p117_next k l 2 3 a2 4 (3 * (a2 + a2 ^ k)) rfl rfl (by ring) hv2
      by_cases D3 : 4 ∣ 3 * (a2 + a2 ^ k)
      · obtain ⟨a3, ha3⟩ := D3
        have hden3 : (weighted k l 3).den = 1 := hw3.1.mpr ⟨a3, ha3⟩
        have hv3 : weighted k l 3 = (a3 : ℚ) := by
          rw [hw3.2 ⟨a3, ha3⟩, ha3, Nat.mul_div_cancel_left a3 (by norm_num : 0 < 4)]
        have hb3 : a3 % 5 = p117C3 (l % 60) (p117e k) / 4 := by omega
        have hp3 := p117_powM a3 k 5 _ (by norm_num) hb3
        have hc4 : 4 * (a3 + a3 ^ k) % 5 = p117C4 (l % 60) (p117e k) := by unfold p117C4; omega
        have hw4 := p117_next k l 3 4 a3 5 (4 * (a3 + a3 ^ k)) rfl rfl (by ring) hv3
        rw [Ne, hw4.1]
        constructor
        · rintro ⟨h, -⟩
          omega
        · intro h
          exact ⟨by omega, hden0, hden1, hden2, hden3⟩
      · constructor
        · rintro ⟨-, -, -, -, h⟩
          exact absurd (hw3.1.mp h) D3
        · intro h
          omega
    · constructor
      · rintro ⟨-, -, -, h, -⟩
        exact absurd (hw2.1.mp h) D2
      · intro h
        omega

theorem p117_k1 (l n : ℕ) : weighted 1 l n = (l : ℚ) * 2 ^ n / ((n : ℚ) + 1) := by
  induction n with
  | zero => simp only [weighted, pow_zero, mul_one, Nat.cast_zero, zero_add, div_one]
  | succ n ih =>
    rw [p117_wstep, ih, pow_one]
    have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℚ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem p117_partII (B : ℕ) : ∃ k l n : ℕ, B < n ∧ firstFailure k l n := by
  obtain ⟨p, hBp, hp⟩ := Nat.exists_infinite_primes (B + 3)
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  refine ⟨1, q.factorial, q + 1, by omega, ?_⟩
  unfold firstFailure
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.add_sub_cancel, p117_k1]
    have hc : (q.factorial : ℚ) * 2 ^ q / ((q : ℚ) + 1) =
        (((q.factorial * 2 ^ q : ℕ) : ℚ) / ((q + 1 : ℕ) : ℚ)) := by push_cast; ring
    rw [hc, Ne, Rat.den_div_natCast_eq_one_iff _ _ (by omega)]
    intro hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · have := (Nat.Prime.dvd_factorial hp).mp h
      omega
    · have h2 := Nat.le_of_dvd (by norm_num) (Nat.Prime.dvd_of_dvd_pow hp h)
      omega
  · intro j hj hjq
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel, p117_k1]
    have hc : (q.factorial : ℚ) * 2 ^ i / ((i : ℚ) + 1) =
        (((q.factorial * 2 ^ i : ℕ) : ℚ) / ((i + 1 : ℕ) : ℚ)) := by push_cast; ring
    rw [hc, Rat.den_div_natCast_eq_one_iff _ _ (by omega)]
    exact Dvd.dvd.mul_right (Nat.dvd_factorial (by omega) (by omega)) _

end MO495589Corrected

open OMA.S_mo_495589 MO495589Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_495589.main := by
  exact ⟨fun k l hk => p117_partI k l hk, p117_partII⟩
