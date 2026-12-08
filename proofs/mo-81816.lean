import OMAStatements.S_mo_81816

import Mathlib

/-!
# MathOverflow 81816: no solution with three odd prime powers (positive exponents)

For odd x, y, z ≥ 3 the divisibility (x-1)(y-1)(z-1) ∣ xyz - 1 holds only for {3, 5, 15}, and 15 is not a prime power.
-/

namespace MO81816Corrected
open OMA.S_mo_81816 Finset

-- With x = 2A+1, y = 2B+1, z = 2C+1 the divisibility (x-1)(y-1)(z-1) | xyz - 1 reads
-- 2(AB+BC+CA) + (A+B+C) = 4kABC. For 1 <= A <= B <= C this forces (A, B, C) = (1, 2, 7).
theorem p25_abc (A B C k : ℕ) (hA : 1 ≤ A) (hAB : A ≤ B) (hBC : B ≤ C)
    (h : 2 * (A * B + B * C + C * A) + (A + B + C) = 4 * (k * (A * B * C))) : C = 7 := by
  have hB : 1 ≤ B := le_trans hA hAB
  have hC : 1 ≤ C := le_trans hB hBC
  have hAC : A ≤ C := le_trans hAB hBC
  have h1 : A * B ≤ B * C := by
    calc A * B = B * A := mul_comm A B
      _ ≤ B * C := Nat.mul_le_mul_left B hAC
  have h2 : C * A ≤ B * C := by
    calc C * A ≤ C * B := Nat.mul_le_mul_left C hAB
      _ = B * C := mul_comm C B
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0] at h
      omega
    · exact h0
  have hkk : A * B * C ≤ k * (A * B * C) := Nat.le_mul_of_pos_left (A * B * C) hk
  have hA1 : A = 1 := by
    by_contra hne
    have hA2 : 2 ≤ A := by omega
    have hB2 : 2 ≤ B := le_trans hA2 hAB
    have h3 : 2 * (B * C) ≤ A * B * C := by
      calc 2 * (B * C) ≤ A * (B * C) := Nat.mul_le_mul_right (B * C) hA2
        _ = A * B * C := (mul_assoc A B C).symm
    have h4 : 2 * C ≤ B * C := Nat.mul_le_mul_right C hB2
    omega
  subst hA1
  have hBC1 : B ≤ B * C := Nat.le_mul_of_pos_right B hC
  have hBC2 : C ≤ B * C := Nat.le_mul_of_pos_left C hB
  have hBC3 : 1 ≤ B * C := Nat.mul_pos hB hC
  have e1 : 1 * B * C = B * C := by ring
  have e2 : 1 * B = B := one_mul B
  have e3 : C * 1 = C := mul_one C
  rw [e1, e2, e3] at h
  have hk3 : k < 3 := by
    by_contra hge
    have hk3 : 3 ≤ k := by omega
    have h5 : 3 * (B * C) ≤ k * (B * C) := Nat.mul_le_mul_right (B * C) hk3
    omega
  have hk12 : k = 1 ∨ k = 2 := by omega
  rcases hk12 with rfl | rfl
  · rw [one_mul] at h
    have hB3 : B ≤ 3 := by
      by_contra hge
      have hB4 : 4 ≤ B := by omega
      have h6 : 4 * C ≤ B * C := Nat.mul_le_mul_right C hB4
      omega
    interval_cases B <;> omega
  · omega

-- The same for odd x <= y <= z, all at least 3.
theorem p25_sorted (x y z : ℕ) (hx : 3 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (ox : Odd x) (oy : Odd y) (oz : Odd z)
    (h : (x - 1) * (y - 1) * (z - 1) ∣ x * y * z - 1) : z = 15 := by
  obtain ⟨A, rfl⟩ := ox
  obtain ⟨B, rfl⟩ := oy
  obtain ⟨C, rfl⟩ := oz
  obtain ⟨k, hk⟩ := h
  have e1 : (2 * A + 1) * (2 * B + 1) * (2 * C + 1) - 1
      = 8 * (A * B * C) + 4 * (A * B + B * C + C * A) + 2 * (A + B + C) := by
    have : (2 * A + 1) * (2 * B + 1) * (2 * C + 1)
        = 8 * (A * B * C) + 4 * (A * B + B * C + C * A) + 2 * (A + B + C) + 1 := by ring
    rw [this, Nat.add_sub_cancel]
  have e2 : (2 * A + 1 - 1) * (2 * B + 1 - 1) * (2 * C + 1 - 1) * k
      = 8 * (k * (A * B * C)) := by
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel]
    ring
  rw [e1, e2] at hk
  have hk1 : 2 * (A * B + B * C + C * A) + (A + B + C) = 4 * ((k - 1) * (A * B * C)) := by
    have hk0 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0] at hk
        omega
      · exact h0
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk0
    have e3 : (1 + j) * (A * B * C) = A * B * C + j * (A * B * C) := by ring
    rw [e3] at hk
    rw [Nat.add_sub_cancel_left]
    omega
  have hC := p25_abc A B C (k - 1) (by omega) (by omega) (by omega) hk1
  omega

-- In any order: one of the three numbers is 15.
theorem p25_any (x y z : ℕ) (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z)
    (ox : Odd x) (oy : Odd y) (oz : Odd z)
    (h : (x - 1) * (y - 1) * (z - 1) ∣ x * y * z - 1) : x = 15 ∨ y = 15 ∨ z = 15 := by
  have hxzy : (x - 1) * (z - 1) * (y - 1) ∣ x * z * y - 1 := by
    have e1 : (x - 1) * (z - 1) * (y - 1) = (x - 1) * (y - 1) * (z - 1) := by ring
    have e2 : x * z * y = x * y * z := by ring
    rw [e1, e2]; exact h
  have hyxz : (y - 1) * (x - 1) * (z - 1) ∣ y * x * z - 1 := by
    have e1 : (y - 1) * (x - 1) * (z - 1) = (x - 1) * (y - 1) * (z - 1) := by ring
    have e2 : y * x * z = x * y * z := by ring
    rw [e1, e2]; exact h
  have hyzx : (y - 1) * (z - 1) * (x - 1) ∣ y * z * x - 1 := by
    have e1 : (y - 1) * (z - 1) * (x - 1) = (x - 1) * (y - 1) * (z - 1) := by ring
    have e2 : y * z * x = x * y * z := by ring
    rw [e1, e2]; exact h
  have hzxy : (z - 1) * (x - 1) * (y - 1) ∣ z * x * y - 1 := by
    have e1 : (z - 1) * (x - 1) * (y - 1) = (x - 1) * (y - 1) * (z - 1) := by ring
    have e2 : z * x * y = x * y * z := by ring
    rw [e1, e2]; exact h
  have hzyx : (z - 1) * (y - 1) * (x - 1) ∣ z * y * x - 1 := by
    have e1 : (z - 1) * (y - 1) * (x - 1) = (x - 1) * (y - 1) * (z - 1) := by ring
    have e2 : z * y * x = x * y * z := by ring
    rw [e1, e2]; exact h
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact Or.inr (Or.inr (p25_sorted x y z hx hxy hyz ox oy oz h))
    · rcases le_total x z with hxz | hzx
      · exact Or.inr (Or.inl (p25_sorted x z y hx hxz hzy ox oz oy hxzy))
      · exact Or.inr (Or.inl (p25_sorted z x y hz hzx hxy oz ox oy hzxy))
  · rcases le_total x z with hxz | hzx
    · exact Or.inr (Or.inr (p25_sorted y x z hy hyx hxz oy ox oz hyxz))
    · rcases le_total y z with hyz | hzy
      · exact Or.inl (p25_sorted y z x hy hyz hzx oy oz ox hyzx)
      · exact Or.inl (p25_sorted z y x hz hzy hyx oz oy ox hzyx)

-- 15 is not a prime power.
theorem p25_fifteen (p a : ℕ) (hp : p.Prime) (h : p ^ a = 15) : False := by
  have h3 : 3 ∣ p ^ a := by rw [h]; decide
  have h5 : 5 ∣ p ^ a := by rw [h]; decide
  have e3 : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.prime_three.dvd_of_dvd_pow h3)
  have e5 : 5 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp (Nat.prime_five.dvd_of_dvd_pow h5)
  omega

-- An odd prime power with positive exponent is odd and at least 3.
theorem p25_pp (p a : ℕ) (hp : p.Prime) (op : Odd p) (ha : 0 < a) : 3 ≤ p ^ a ∧ Odd (p ^ a) := by
  have h2 : 2 ≤ p := hp.two_le
  have h3 : 3 ≤ p := by
    rcases op with ⟨c, rfl⟩
    omega
  exact ⟨le_trans h3 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha) p), op.pow⟩

end MO81816Corrected

open OMA.S_mo_81816 MO81816Corrected Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_81816.main) := by
  intro hmain
  obtain ⟨p, a, -, hp, ha, hdvd⟩ := hmain 3 (by norm_num)
  rw [Fin.prod_univ_three, Fin.prod_univ_three] at hdvd
  have h0 := p25_pp (p 0) (a 0) (hp 0).1 (hp 0).2 (ha 0)
  have h1 := p25_pp (p 1) (a 1) (hp 1).1 (hp 1).2 (ha 1)
  have h2 := p25_pp (p 2) (a 2) (hp 2).1 (hp 2).2 (ha 2)
  rcases p25_any _ _ _ h0.1 h1.1 h2.1 h0.2 h1.2 h2.2 hdvd with h | h | h
  · exact p25_fifteen _ _ (hp 0).1 h
  · exact p25_fifteen _ _ (hp 1).1 h
  · exact p25_fifteen _ _ (hp 2).1 h
