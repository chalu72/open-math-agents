import OMAStatements.S_oeis_a033212

import Mathlib

/-!
# OEIS A033212: the three further theorems, with integer x, y in item 2

Elementary proof. Converses: four times each form is u² + 15w, and squares mod 3 and mod 5 force p ≡ 1 mod 3 and
p ≡ ±1 mod 5 (and exclude 2, 3, 5). Forward: for p ≡ 1, 19 mod 30 the numbers −3, 5 and −15 are squares mod p (an element
of order 3 in the unit group; quadratic reciprocity). Thue's lemma (pigeonhole) gives small x, y with p ∣ x² + d·y².
d = 3: p = a² + 3b²; one of b, a − b, a + b is divisible by 5, which gives x² + xy + 19y². d = 15: x² + 15y² = kp with
k ∈ {1, 4, 9, 15} after congruences mod 3, 5, 8, which gives x² + xy + 4y². d = −5: 5y² − x² = p or 4p, and the units
2 + √5 and (3 + √5)/2 give x² + 5xy − 5y². The forms x² − xy + c·y² with x, y ≥ 0 follow by a change of signs.
-/

namespace OeisA033212Corrected
open OMA.S_oeis_a033212

/-- Thue's lemma (pigeonhole), in `ZMod p`. -/
lemma p195_thue (p : ℕ) [Fact p.Prime] (t : ZMod p) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ x ^ 2 < p ∧ y ^ 2 < p ∧ (x : ZMod p) = t * (y : ZMod p) := by
  have hp : p.Prime := Fact.out
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = Nat.sqrt p := ⟨_, rfl⟩
  have hs1 : s * s ≤ p := by rw [hs]; exact Nat.sqrt_le p
  have hs2 : p < (s + 1) * (s + 1) := by rw [hs]; exact Nat.lt_succ_sqrt p
  have hs3 : s * s ≠ p := by
    intro h
    have hd : s ∣ p := ⟨s, h.symm⟩
    have h2 := hp.two_le
    rcases (Nat.dvd_prime hp).1 hd with h1 | h1
    · rw [h1] at h; omega
    · rw [h1] at h; nlinarith
  have hs4 : ((s : ℤ)) ^ 2 < p := by
    have h1 : s * s < p := lt_of_le_of_ne hs1 hs3
    have h2 : ((s * s : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast h1
    push_cast at h2
    nlinarith
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (s + 1) × Fin (s + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]; exact hs2
  obtain ⟨a, b, hab, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun ab : Fin (s + 1) × Fin (s + 1) =>
      (((ab.1 : ℕ) : ℤ) : ZMod p) - t * (((ab.2 : ℕ) : ℤ) : ZMod p)) hcard
  have ha1 := a.1.isLt
  have ha2 := a.2.isLt
  have hb1 := b.1.isLt
  have hb2 := b.2.isLt
  refine ⟨((a.1 : ℕ) : ℤ) - ((b.1 : ℕ) : ℤ), ((a.2 : ℕ) : ℤ) - ((b.2 : ℕ) : ℤ), ?_, ?_, ?_, ?_⟩
  · by_contra hcon
    apply hab
    have h1 : (a.1 : ℕ) = (b.1 : ℕ) := by
      by_contra hne
      exact hcon (Or.inl (by omega))
    have h2 : (a.2 : ℕ) = (b.2 : ℕ) := by
      by_contra hne
      exact hcon (Or.inr (by omega))
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · have h1 : (((a.1 : ℕ) : ℤ) - ((b.1 : ℕ) : ℤ)) ^ 2 ≤ (s : ℤ) ^ 2 :=
      sq_le_sq' (by omega) (by omega)
    linarith
  · have h1 : (((a.2 : ℕ) : ℤ) - ((b.2 : ℕ) : ℤ)) ^ 2 ≤ (s : ℤ) ^ 2 :=
      sq_le_sq' (by omega) (by omega)
    linarith
  · have hf' : (((a.1 : ℕ) : ℤ) : ZMod p) - t * (((a.2 : ℕ) : ℤ) : ZMod p)
        = (((b.1 : ℕ) : ℤ) : ZMod p) - t * (((b.2 : ℕ) : ℤ) : ZMod p) := hf
    rw [Int.cast_sub, Int.cast_sub]
    linear_combination hf'

/-- If `-d` is a square mod `p`, a small nonzero value of `x² + d y²` is divisible by `p`. -/
lemma p195_thue_form (p : ℕ) [Fact p.Prime] (d : ℤ) (h : IsSquare (-((d : ℤ) : ZMod p))) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ x ^ 2 < p ∧ y ^ 2 < p ∧ (p : ℤ) ∣ x ^ 2 + d * y ^ 2 := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨x, y, h0, hx, hy, hxy⟩ := p195_thue p t
  refine ⟨x, y, h0, hx, hy, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_pow, hxy]
  linear_combination (-((y : ZMod p)) ^ 2) * ht

lemma p195_neg_three_sq (p : ℕ) [Fact p.Prime] (h3 : p % 3 = 1) :
    IsSquare (-(3 : ZMod p)) := by
  have hdvd : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units]; omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card 3 hdvd
  have hw3 : w ^ 3 = 1 := by rw [← hw]; exact pow_orderOf_eq_one w
  have hw1 : w ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hw
    omega
  have hv3 : (w : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hw3, Units.val_one]
  have h1 : ((w : ZMod p) - 1) * ((w : ZMod p) ^ 2 + (w : ZMod p) + 1) = 0 := by
    linear_combination hv3
  have h2 : (w : ZMod p) - 1 ≠ 0 := by
    intro h
    apply hw1
    apply Units.ext
    rw [Units.val_one]
    exact sub_eq_zero.1 h
  have h4 : (w : ZMod p) ^ 2 + (w : ZMod p) + 1 = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h h2
    · exact h
  exact ⟨2 * (w : ZMod p) + 1, by linear_combination (-4 : ZMod p) * h4⟩

lemma p195_z5a : ((1 : ℕ) : ZMod 5) = 1 * 1 := by decide

lemma p195_z5b : ((4 : ℕ) : ZMod 5) = 2 * 2 := by decide

lemma p195_five_sq (p : ℕ) [Fact p.Prime] (h5 : p % 5 = 1 ∨ p % 5 = 4) (h2 : p ≠ 2) :
    IsSquare ((5 : ZMod p)) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have key := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by norm_num) h2
  have h1 : IsSquare ((p : ℕ) : ZMod 5) := by
    have hp : ((p : ℕ) : ZMod 5) = ((p % 5 : ℕ) : ZMod 5) := (ZMod.natCast_mod p 5).symm
    rcases h5 with h | h
    · rw [hp, h]; exact ⟨1, p195_z5a⟩
    · rw [hp, h]; exact ⟨2, p195_z5b⟩
  have h3 := key.1 h1
  exact_mod_cast h3

lemma p195_neg_fifteen_sq (p : ℕ) [Fact p.Prime] (h3 : p % 3 = 1) (h5 : p % 5 = 1 ∨ p % 5 = 4)
    (h2 : p ≠ 2) : IsSquare (-(15 : ZMod p)) := by
  have h := (p195_neg_three_sq p h3).mul (p195_five_sq p h5 h2)
  have e : (-(15 : ZMod p)) = -(3 : ZMod p) * 5 := by ring
  rw [e]
  exact h

lemma p195_sqm (x m : ℤ) : x ^ 2 % m = (x % m) ^ 2 % m := by
  rw [pow_two, pow_two, Int.mul_emod]

lemma p195_sq3 (x : ℤ) : (x % 3 = 0 ∧ x ^ 2 % 3 = 0) ∨ (x % 3 ≠ 0 ∧ x ^ 2 % 3 = 1) := by
  have h := p195_sqm x 3
  have h0 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h0 with h0 | h0 | h0 <;> rw [h0] at h <;> omega

lemma p195_sq4 (x : ℤ) : (x % 2 = 0 ∧ x ^ 2 % 4 = 0) ∨ (x % 2 = 1 ∧ x ^ 2 % 4 = 1) := by
  have h := p195_sqm x 4
  have h0 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h0 with h0 | h0 | h0 | h0 <;> rw [h0] at h <;> omega

lemma p195_sq5 (x : ℤ) :
    (x % 5 = 0 ∧ x ^ 2 % 5 = 0) ∨ (x % 5 ≠ 0 ∧ (x ^ 2 % 5 = 1 ∨ x ^ 2 % 5 = 4)) := by
  have h := p195_sqm x 5
  have h0 : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases h0 with h0 | h0 | h0 | h0 | h0 <;> rw [h0] at h <;> omega

lemma p195_sq8 (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have h := p195_sqm x 8
  have h0 : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6
      ∨ x % 8 = 7 := by omega
  rcases h0 with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] at h <;> omega

lemma p195_mod5_pm (a b : ℤ) (h : a ^ 2 % 5 = b ^ 2 % 5) :
    (a - b) % 5 = 0 ∨ (a + b) % 5 = 0 := by
  have h5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)
  have hd : (5 : ℤ) ∣ (a - b) * (a + b) := by
    have e : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
    rw [e]
    omega
  rcases h5.dvd_or_dvd hd with h1 | h1 <;> omega

/-- Bounds for the cofactor. -/
lemma p195_cof (P N k lo hi : ℤ) (hP : 0 < P) (h : N = P * k) (h1 : lo * P < N) (h2 : N < hi * P) :
    lo < k ∧ k < hi := by
  constructor
  · by_contra hc
    have hc' := not_lt.1 hc
    nlinarith
  · by_contra hc
    have hc' := not_lt.1 hc
    nlinarith

/-- Step (1): `p = a² + 3 b²`. -/
lemma p195_step1 (p : ℕ) [Fact p.Prime] (h2 : p % 2 = 1) (h3 : p % 3 = 1) :
    ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 3 * b ^ 2 := by
  have hp : p.Prime := Fact.out
  have hP : (0 : ℤ) < p := by exact_mod_cast hp.pos
  obtain ⟨x, y, h0, hx, hy, k, hk⟩ := p195_thue_form p 3
    (by rw [Int.cast_ofNat]; exact p195_neg_three_sq p h3)
  have hx0 := sq_nonneg x
  have hy0 := sq_nonneg y
  have hpos : 0 < x ^ 2 + 3 * y ^ 2 := by
    rcases h0 with h | h
    · have : 0 < x ^ 2 := by positivity
      linarith
    · have : 0 < y ^ 2 := by positivity
      linarith
  obtain ⟨hk1, hk2⟩ := p195_cof p (x ^ 2 + 3 * y ^ 2) k 0 4 hP hk (by linarith) (by linarith)
  have hx3 := p195_sq3 x
  have hx4 := p195_sq4 x
  have hy4 := p195_sq4 y
  interval_cases k
  · exact ⟨x, y, by linarith⟩
  · exfalso; omega
  · have hx30 : x % 3 = 0 := by omega
    obtain ⟨a, rfl⟩ : ∃ a, x = 3 * a := ⟨x / 3, by omega⟩
    exact ⟨y, a, by linarith⟩

/-- Sign fix: from integer `x, y` to natural `x, y` with the middle sign changed. -/
lemma p195_to_nat (P c : ℤ) (h : ∃ x y : ℤ, P = x ^ 2 + x * y + c * y ^ 2) :
    ∃ x y : ℕ, P = (x : ℤ) ^ 2 - (x : ℤ) * (y : ℤ) + c * (y : ℤ) ^ 2 := by
  obtain ⟨x, y, h⟩ := h
  have key : ∃ X Y : ℤ, 0 ≤ X ∧ 0 ≤ Y ∧ P = X ^ 2 - X * Y + c * Y ^ 2 := by
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · exact ⟨x + y, y, by linarith, hy, by rw [h]; ring⟩
    · exact ⟨x, -y, hx, by linarith, by rw [h]; ring⟩
    · exact ⟨-x, y, by linarith, hy, by rw [h]; ring⟩
    · exact ⟨-x - y, -y, by linarith, by linarith, by rw [h]; ring⟩
  obtain ⟨X, Y, hX, hY, h⟩ := key
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hX
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hY
  exact ⟨m, n, h⟩

/-- Step (C): from `P = a² + 3 b²` to `x² + x y + 19 y²`. -/
lemma p195_stepC (P a b : ℤ) (h : P = a ^ 2 + 3 * b ^ 2) (h5 : P % 5 = 1 ∨ P % 5 = 4) :
    ∃ x y : ℤ, P = x ^ 2 + x * y + 19 * y ^ 2 := by
  have ha := p195_sq5 a
  have hb := p195_sq5 b
  have key : b % 5 = 0 ∨ (a - b) % 5 = 0 ∨ (a + b) % 5 = 0 := by
    by_cases hb0 : b % 5 = 0
    · exact Or.inl hb0
    · right
      exact p195_mod5_pm a b (by omega)
  rcases key with hb | hb | hb
  · obtain ⟨c, rfl⟩ : ∃ c, b = 5 * c := ⟨b / 5, by omega⟩
    exact ⟨a - c, 2 * c, by rw [h]; ring⟩
  · obtain ⟨c, rfl⟩ : ∃ c, a = b + 5 * c := ⟨(a - b) / 5, by omega⟩
    exact ⟨2 * b + 2 * c, c, by rw [h]; ring⟩
  · obtain ⟨c, rfl⟩ : ∃ c, a = -b + 5 * c := ⟨(a + b) / 5, by omega⟩
    exact ⟨2 * c - 2 * b, c, by rw [h]; ring⟩

lemma p195_A15 (P a b : ℤ) (h : P = a ^ 2 + 15 * b ^ 2) :
    ∃ x y : ℤ, P = x ^ 2 + x * y + 4 * y ^ 2 :=
  ⟨a - b, 2 * b, by rw [h]; ring⟩

lemma p195_Ak3 (N x w k : ℤ) (hk : x ^ 2 + 15 * w = N) (e3 : N % 3 = k % 3) :
    k % 3 = 0 ∨ k % 3 = 1 := by
  have hx3 : x ^ 2 % 3 = 0 ∨ x ^ 2 % 3 = 1 := by
    have := p195_sq3 x
    omega
  have hN : N % 3 = x ^ 2 % 3 := by omega
  rcases hx3 with h | h
  · left; omega
  · right; omega

lemma p195_Ak5 (N x w k : ℤ) (hk : x ^ 2 + 15 * w = N)
    (e5 : N % 5 = k % 5 ∨ N % 5 = 4 * (k % 5) % 5) :
    k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 4 := by
  have hx5 : x ^ 2 % 5 = 0 ∨ x ^ 2 % 5 = 1 ∨ x ^ 2 % 5 = 4 := by
    have := p195_sq5 x
    omega
  have hN : N % 5 = x ^ 2 % 5 := by omega
  clear hk
  rcases e5 with e | e <;> rcases hx5 with h | h | h <;> omega

lemma p195_Ak (P x w k : ℤ) (hk : x ^ 2 + 15 * w = P * k) (h3 : P % 3 = 1)
    (h5 : P % 5 = 1 ∨ P % 5 = 4) (hk1 : 0 < k) (hk2 : k < 16) :
    k = 1 ∨ k = 4 ∨ k = 6 ∨ k = 9 ∨ k = 10 ∨ k = 15 := by
  have e3 : (P * k) % 3 = k % 3 := by
    rw [Int.mul_emod, h3]
    omega
  have e5 : (P * k) % 5 = k % 5 ∨ (P * k) % 5 = 4 * (k % 5) % 5 := by
    rcases h5 with h | h
    · left
      rw [Int.mul_emod, h]
      omega
    · right
      rw [Int.mul_emod, h]
  have k3 := p195_Ak3 (P * k) x w k hk e3
  have k5 := p195_Ak5 (P * k) x w k hk e5
  clear hk e3 e5 h3 h5
  interval_cases k <;> omega

lemma p195_A4 (P x y : ℤ) (hk : x ^ 2 + 15 * y ^ 2 = P * 4) :
    ∃ X Y : ℤ, P = X ^ 2 + X * Y + 4 * Y ^ 2 := by
  have hx4 := p195_sq4 x
  have hy4 := p195_sq4 y
  obtain ⟨m, rfl⟩ : ∃ m, x = y + 2 * m := ⟨(x - y) / 2, by omega⟩
  exact ⟨m, y, by linarith⟩

lemma p195_A6 (P x y : ℤ) (hk : x ^ 2 + 15 * y ^ 2 = P * 6) (h2 : P % 2 = 1) : False := by
  have hx3 := p195_sq3 x
  have hx30 : x % 3 = 0 := by omega
  obtain ⟨a, rfl⟩ : ∃ a, x = 3 * a := ⟨x / 3, by omega⟩
  have h' : 3 * a ^ 2 + 5 * y ^ 2 = 2 * P := by linarith
  have ha8 := p195_sq8 a
  have hy8 := p195_sq8 y
  clear hx3 hx30 hk
  omega

lemma p195_A9 (P x y : ℤ) (hk : x ^ 2 + 15 * y ^ 2 = P * 9) :
    ∃ X Y : ℤ, P = X ^ 2 + X * Y + 4 * Y ^ 2 := by
  have hx3 := p195_sq3 x
  have hx30 : x % 3 = 0 := by omega
  obtain ⟨a, rfl⟩ : ∃ a, x = 3 * a := ⟨x / 3, by omega⟩
  have h' : 9 * a ^ 2 + 15 * y ^ 2 = 9 * P := by linarith
  have hy3 := p195_sq3 y
  clear hx3 hx30 hk
  have hy30 : y % 3 = 0 := by omega
  obtain ⟨b, rfl⟩ : ∃ b, y = 3 * b := ⟨y / 3, by omega⟩
  exact p195_A15 P a b (by linarith)

lemma p195_A10 (P x y : ℤ) (hk : x ^ 2 + 15 * y ^ 2 = P * 10) (h2 : P % 2 = 1) : False := by
  have hx5 := p195_sq5 x
  have hx50 : x % 5 = 0 := by omega
  obtain ⟨a, rfl⟩ : ∃ a, x = 5 * a := ⟨x / 5, by omega⟩
  have h' : 5 * a ^ 2 + 3 * y ^ 2 = 2 * P := by linarith
  have ha8 := p195_sq8 a
  have hy8 := p195_sq8 y
  clear hx5 hx50 hk
  omega

lemma p195_A15b (P x y : ℤ) (hk : x ^ 2 + 15 * y ^ 2 = P * 15) :
    ∃ X Y : ℤ, P = X ^ 2 + X * Y + 4 * Y ^ 2 := by
  have hx3 := p195_sq3 x
  have hx5 := p195_sq5 x
  have hx150 : x % 15 = 0 := by omega
  obtain ⟨a, rfl⟩ : ∃ a, x = 15 * a := ⟨x / 15, by omega⟩
  exact p195_A15 P y a (by linarith)

/-- Step (A): `p = x² + x y + 4 y²` with integers. -/
lemma p195_stepA (p : ℕ) [Fact p.Prime] (h2 : p % 2 = 1) (h3 : p % 3 = 1)
    (h5 : p % 5 = 1 ∨ p % 5 = 4) : ∃ x y : ℤ, (p : ℤ) = x ^ 2 + x * y + 4 * y ^ 2 := by
  have hp : p.Prime := Fact.out
  have hP : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp2 : p ≠ 2 := by omega
  obtain ⟨x, y, h0, hx, hy, k, hk⟩ := p195_thue_form p 15
    (by rw [Int.cast_ofNat]; exact p195_neg_fifteen_sq p h3 h5 hp2)
  have hx0 := sq_nonneg x
  have hy0 := sq_nonneg y
  have hpos : 0 < x ^ 2 + 15 * y ^ 2 := by
    rcases h0 with h | h
    · have : 0 < x ^ 2 := by positivity
      linarith
    · have : 0 < y ^ 2 := by positivity
      linarith
  obtain ⟨hk1, hk2⟩ := p195_cof p (x ^ 2 + 15 * y ^ 2) k 0 16 hP hk (by linarith) (by linarith)
  have hP2 : (p : ℤ) % 2 = 1 := by omega
  rcases p195_Ak p x (y ^ 2) k hk (by omega) (by omega) hk1 hk2 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact p195_A15 p x y (by linarith)
  · exact p195_A4 p x y hk
  · exact (p195_A6 p x y hk hP2).elim
  · exact p195_A9 p x y hk
  · exact (p195_A10 p x y hk hP2).elim
  · exact p195_A15b p x y hk

lemma p195_Dcore (P U V : ℤ) (h : U ^ 2 - 5 * V ^ 2 = 4 * P) (hV : V % 3 = 0) :
    ∃ x y : ℤ, P = x ^ 2 + 5 * x * y - 5 * y ^ 2 := by
  obtain ⟨v, rfl⟩ : ∃ v, V = 3 * v := ⟨V / 3, by omega⟩
  have h' : U ^ 2 - 45 * v ^ 2 = 4 * P := by linarith
  have hU4 := p195_sq4 U
  have hv4 := p195_sq4 v
  obtain ⟨x, rfl⟩ : ∃ x, U = 2 * x + 5 * v := ⟨(U - 5 * v) / 2, by omega⟩
  exact ⟨x, v, by linarith⟩

lemma p195_Dany (P U V : ℤ) (h : U ^ 2 - 5 * V ^ 2 = 4 * P) (h3 : P % 3 = 1) :
    ∃ x y : ℤ, P = x ^ 2 + 5 * x * y - 5 * y ^ 2 := by
  have hU := p195_sq3 U
  have hV := p195_sq3 V
  by_cases hv : V % 3 = 0
  · exact p195_Dcore P U V h hv
  · have hu : U % 3 = 0 := by omega
    have hU4 := p195_sq4 U
    have hV4 := p195_sq4 V
    obtain ⟨m, rfl⟩ : ∃ m, U = V + 2 * m := ⟨(U - V) / 2, by omega⟩
    exact p195_Dcore P (4 * V + 3 * m) (2 * V + m) (by linarith) (by omega)

lemma p195_D2 (P x y : ℤ) (hk : x ^ 2 + -5 * y ^ 2 = P * -2) (h2 : P % 2 = 1) : False := by
  have hx4 := p195_sq4 x
  have hy4 := p195_sq4 y
  omega

lemma p195_D3 (P x y : ℤ) (hk : x ^ 2 + -5 * y ^ 2 = P * -3) (h3 : P % 3 = 1) : False := by
  have hx3 := p195_sq3 x
  have hy3 := p195_sq3 y
  have hx30 : x % 3 = 0 := by omega
  have hy30 : y % 3 = 0 := by omega
  obtain ⟨a, rfl⟩ : ∃ a, x = 3 * a := ⟨x / 3, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = 3 * b := ⟨y / 3, by omega⟩
  have h' : 3 * a ^ 2 - 15 * b ^ 2 = -P := by linarith
  clear hx3 hy3 hx30 hy30 hk
  omega

lemma p195_no5 (x y : ℤ) (h : x ^ 2 - 5 * y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  have hns : ∀ n : ℤ, (5 : ℤ) ≠ n * n := by
    intro n hn
    have h1 : n ≤ 2 := by nlinarith
    have h2 : -2 ≤ n := by nlinarith
    interval_cases n <;> omega
  have hz := (Zsqrtd.norm_eq_zero hns (⟨x, y⟩ : Zsqrtd 5)).1
    (by rw [Zsqrtd.norm]; linarith)
  exact ⟨congrArg Zsqrtd.re hz, congrArg Zsqrtd.im hz⟩

/-- Step (D): `p = x² + 5 x y - 5 y²`. -/
lemma p195_stepD (p : ℕ) [Fact p.Prime] (h2 : p % 2 = 1) (h3 : p % 3 = 1)
    (h5 : p % 5 = 1 ∨ p % 5 = 4) : ∃ x y : ℤ, (p : ℤ) = x ^ 2 + 5 * x * y - 5 * y ^ 2 := by
  have hp : p.Prime := Fact.out
  have hP : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp2 : p ≠ 2 := by omega
  obtain ⟨x, y, h0, hx, hy, k, hk⟩ := p195_thue_form p (-5)
    (by rw [Int.cast_neg, neg_neg, Int.cast_ofNat]; exact p195_five_sq p h5 hp2)
  have hx0 := sq_nonneg x
  have hy0 := sq_nonneg y
  have hne : x ^ 2 + -5 * y ^ 2 ≠ 0 := by
    intro hz
    obtain ⟨hx1, hy1⟩ := p195_no5 x y (by linarith)
    rcases h0 with h | h
    · exact h hx1
    · exact h hy1
  obtain ⟨hk1, hk2⟩ := p195_cof p (x ^ 2 + -5 * y ^ 2) k (-5) 1 hP hk (by linarith) (by linarith)
  have hk0 : k ≠ 0 := by
    intro hk0
    rw [hk0, mul_zero] at hk
    exact hne hk
  have hP3 : (p : ℤ) % 3 = 1 := by omega
  have hP2 : (p : ℤ) % 2 = 1 := by omega
  interval_cases k
  · exact p195_Dany p (2 * x + 5 * y) (x + 2 * y) (by linarith) hP3
  · exact (p195_D3 p x y hk hP3).elim
  · exact (p195_D2 p x y hk hP2).elim
  · exact p195_Dany p (2 * (2 * x + 5 * y)) (2 * (x + 2 * y)) (by linarith) hP3
  · exact absurd rfl hk0

/-- Converse: `u² + 15 w = 4 p` forces `p ≡ 1, 19 (mod 30)`. -/
lemma p195_conv (p : ℕ) (hp : p.Prime) (u w : ℤ) (h : u ^ 2 + 15 * w = 4 * (p : ℤ)) :
    p % 30 = 1 ∨ p % 30 = 19 := by
  have hu3 := p195_sq3 u
  have hu5 := p195_sq5 u
  have p2 : p ≠ 2 := by
    rintro rfl
    omega
  have p3 : p ≠ 3 := by
    rintro rfl
    omega
  have p5 : p ≠ 5 := by
    rintro rfl
    omega
  have d2 : p % 2 ≠ 0 := by
    intro hd
    exact p2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.dvd_of_mod_eq_zero hd)).symm
  have d3 : p % 3 ≠ 0 := by
    intro hd
    exact p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero hd)).symm
  have d5 : p % 5 ≠ 0 := by
    intro hd
    exact p5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).1 (Nat.dvd_of_mod_eq_zero hd)).symm
  omega

end OeisA033212Corrected

open OMA.S_oeis_a033212 OeisA033212Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a033212.main := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have fwd : (p % 30 = 1 ∨ p % 30 = 19) →
      (p % 2 = 1 ∧ p % 3 = 1 ∧ (p % 5 = 1 ∨ p % 5 = 4)) := by omega
  have hC : (p % 30 = 1 ∨ p % 30 = 19) → ∃ x y : ℤ, (p : ℤ) = x ^ 2 + x * y + 19 * y ^ 2 := by
    intro h
    obtain ⟨h2, h3, h5⟩ := fwd h
    obtain ⟨a, b, hab⟩ := p195_step1 p h2 h3
    exact p195_stepC p a b hab (by omega)
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩, ⟨hC, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨h2, h3, h5⟩ := fwd h
    exact p195_to_nat p 4 (p195_stepA p h2 h3 h5)
  · rintro ⟨x, y, h⟩
    exact p195_conv p hp (2 * x - y) ((y : ℤ) ^ 2) (by linarith)
  · exact p195_to_nat p 19 (hC h)
  · rintro ⟨x, y, h⟩
    exact p195_conv p hp (2 * x - y) (5 * (y : ℤ) ^ 2) (by linarith)
  · rintro ⟨x, y, h⟩
    exact p195_conv p hp (2 * x + y) (5 * y ^ 2) (by linarith)
  · obtain ⟨h2, h3, h5⟩ := fwd h
    exact p195_stepD p h2 h3 h5
  · rintro ⟨x, y, h⟩
    exact p195_conv p hp (2 * x + 5 * y) (-3 * y ^ 2) (by linarith)
