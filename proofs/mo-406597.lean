import OMAStatements.S_mo_406597

import Mathlib

/-!
# MO 406597: three equal consecutive values of the quadratic character

χ = quadratic character of F, q = |F| odd. The sums Σ χ(x)χ(x−1), Σ χ(x)χ(x+1), Σ χ(x−1)χ(x+1) all equal −1 (Jacobi sum
of χ with itself; shifts and x = 2y + 1). For f(x) = (1 + χ(x)χ(x−1))(1 + χ(x)χ(x+1)) this gives Σ f = q − 3 − χ(−1).
If no x has χ(x−1) = χ(x) = χ(x+1), then f vanishes off {0, 1, −1} and f ≤ 1, 2, 2 there, so q − 3 − χ(−1) ≤ 5 and q ≤ 9.
Prime fields: bridge chi ↔ quadraticChar (ZMod p) for p ≥ 11; p = 3, 5, 7 by explicit values.
Sharpness: in a field of 9 elements χ(−1) = 1, so Σ f = 5 = f(0) + f(1) + f(−1), while a run at x would add 4.
-/

namespace Mo406597Corrected
open OMA.S_mo_406597

-- MODULE 1: the three character sums
theorem p493_S1 (F : Type) [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2) :
    ∑ x : F, quadraticChar F x * quadraticChar F (x - 1) = -1 := by
  have h := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
  rw [MulChar.IsQuadratic.inv (quadraticChar_isQuadratic F), jacobiSum] at h
  have h2 : ∀ x : F, quadraticChar F x * quadraticChar F (1 - x)
      = quadraticChar F (-1) * (quadraticChar F x * quadraticChar F (x - 1)) := by
    intro x
    rw [show (1 : F) - x = (-1) * (x - 1) by ring, map_mul]
    ring
  rw [Finset.sum_congr rfl (fun x _ => h2 x), ← Finset.mul_sum] at h
  have hsq : quadraticChar F (-1) ^ 2 = 1 := quadraticChar_sq_one (neg_ne_zero.2 one_ne_zero)
  linear_combination quadraticChar F (-1) * h
    - (∑ x : F, quadraticChar F x * quadraticChar F (x - 1) + 1) * hsq

theorem p493_S2 (F : Type) [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2) :
    ∑ x : F, quadraticChar F x * quadraticChar F (x + 1) = -1 := by
  rw [← p493_S1 F hF]
  refine Fintype.sum_equiv (Equiv.addRight (1 : F)) _ _ (fun x => ?_)
  show quadraticChar F x * quadraticChar F (x + 1) = quadraticChar F (x + 1) * quadraticChar F (x + 1 - 1)
  rw [add_sub_cancel_right, mul_comm]

theorem p493_S3 (F : Type) [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2) :
    ∑ x : F, quadraticChar F (x - 1) * quadraticChar F (x + 1) = -1 := by
  rw [← p493_S2 F hF]
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hsq : quadraticChar F 2 ^ 2 = 1 := quadraticChar_sq_one h2
  symm
  refine Fintype.sum_equiv ((Equiv.mulLeft₀ (2 : F) h2).trans (Equiv.addRight (1 : F))) _ _ (fun y => ?_)
  show quadraticChar F y * quadraticChar F (y + 1)
    = quadraticChar F (2 * y + 1 - 1) * quadraticChar F (2 * y + 1 + 1)
  rw [show (2 : F) * y + 1 - 1 = 2 * y by ring, show (2 : F) * y + 1 + 1 = 2 * (y + 1) by ring, map_mul, map_mul]
  linear_combination (-(quadraticChar F y * quadraticChar F (y + 1))) * hsq

-- MODULE 2: the sum of f(x) = (1 + chi(x)chi(x-1)) (1 + chi(x)chi(x+1))
theorem p493_T (F : Type) [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2) :
    ∑ x : F, (1 + quadraticChar F x * quadraticChar F (x - 1)) * (1 + quadraticChar F x * quadraticChar F (x + 1))
      = (Fintype.card F : ℤ) - 3 - quadraticChar F (-1) := by
  have hpt : ∀ x : F,
      (1 + quadraticChar F x * quadraticChar F (x - 1)) * (1 + quadraticChar F x * quadraticChar F (x + 1))
      = 1 + quadraticChar F x * quadraticChar F (x - 1) + quadraticChar F x * quadraticChar F (x + 1)
        + quadraticChar F (x - 1) * quadraticChar F (x + 1) - (if x = 0 then quadraticChar F (-1) else 0) := by
    intro x
    by_cases hx : x = 0
    · rw [if_pos hx, hx, zero_sub, zero_add, quadraticChar_zero, map_one]
      ring
    · rw [if_neg hx]
      have hsq : quadraticChar F x ^ 2 = 1 := quadraticChar_sq_one hx
      linear_combination (quadraticChar F (x - 1) * quadraticChar F (x + 1)) * hsq
  rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, p493_S1 F hF, p493_S2 F hF, p493_S3 F hF,
    Finset.sum_ite_eq' Finset.univ (0 : F) (fun _ => quadraticChar F (-1)), if_pos (Finset.mem_univ (0 : F)),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

-- MODULE 3: every finite field of odd characteristic with more than 9 elements has a run of three
theorem p493_int (a b c : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    (h : ¬ (a = b ∧ b = c)) : (1 + b * a) * (1 + b * c) ≤ 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    first
      | exact absurd ⟨rfl, rfl⟩ h
      | norm_num only

theorem p493_int2 (b c : ℤ) (hb : b = 0 ∨ b = 1 ∨ b = -1) (hc : c = 0 ∨ c = 1 ∨ c = -1) : 1 + b * c ≤ 2 := by
  rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;> norm_num only

theorem p493_ite_nonneg (P : Prop) [Decidable P] : (0 : ℤ) ≤ if P then 2 else 0 := by
  by_cases h : P
  · rw [if_pos h]; norm_num only
  · rw [if_neg h]

theorem p493_bound (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hno : ¬ ∃ x : F, quadraticChar F (x - 1) = quadraticChar F x ∧ quadraticChar F x = quadraticChar F (x + 1))
    (x : F) :
    (1 + quadraticChar F x * quadraticChar F (x - 1)) * (1 + quadraticChar F x * quadraticChar F (x + 1))
      ≤ (if x = 0 then 1 else 0) + (if x = 1 then 2 else 0) + (if x = -1 then 2 else 0) := by
  have i1 : (0 : ℤ) ≤ if x = 1 then 2 else 0 := p493_ite_nonneg (x = 1)
  have i2 : (0 : ℤ) ≤ if x = -1 then 2 else 0 := p493_ite_nonneg (x = -1)
  by_cases h0 : x = 0
  · subst h0
    rw [if_pos rfl, quadraticChar_zero, zero_mul, zero_mul, add_zero, one_mul]
    linarith
  rw [if_neg h0, zero_add]
  by_cases h1 : x = 1
  · subst h1
    rw [if_pos rfl, sub_self, quadraticChar_zero, mul_zero, add_zero, one_mul]
    have := p493_int2 _ _ (quadraticChar_isQuadratic F (1 : F)) (quadraticChar_isQuadratic F ((1 : F) + 1))
    linarith
  rw [if_neg h1, zero_add]
  by_cases hm : x = -1
  · rw [if_pos hm, hm, neg_add_cancel, quadraticChar_zero, mul_zero, add_zero, mul_one]
    exact p493_int2 _ _ (quadraticChar_isQuadratic F (-1 : F)) (quadraticChar_isQuadratic F ((-1 : F) - 1))
  rw [if_neg hm]
  have hxm : x - 1 ≠ 0 := sub_ne_zero.2 h1
  have hxp : x + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  exact p493_int _ _ _ (quadraticChar_dichotomy hxm) (quadraticChar_dichotomy h0) (quadraticChar_dichotomy hxp)
    (fun h => hno ⟨x, h⟩)

theorem p493_field (F : Type) [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (h9 : 9 < Fintype.card F) :
    ∃ x : F, quadraticChar F (x - 1) = quadraticChar F x ∧ quadraticChar F x = quadraticChar F (x + 1) := by
  by_contra hno
  have hle := Finset.sum_le_sum (fun (x : F) (_ : x ∈ Finset.univ) => p493_bound F hno x)
  rw [p493_T F hF, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ (0 : F) (fun _ => (1 : ℤ)), if_pos (Finset.mem_univ (0 : F)),
    Finset.sum_ite_eq' Finset.univ (1 : F) (fun _ => (2 : ℤ)), if_pos (Finset.mem_univ (1 : F)),
    Finset.sum_ite_eq' Finset.univ (-1 : F) (fun _ => (2 : ℤ)), if_pos (Finset.mem_univ (-1 : F))] at hle
  have h9' : (9 : ℤ) < (Fintype.card F : ℤ) := by exact_mod_cast h9
  have hm1 : quadraticChar F (-1 : F) ≤ 1 := by
    rcases quadraticChar_isQuadratic F (-1 : F) with h | h | h <;> rw [h] <;> norm_num only
  linarith

-- MODULE 4: evaluation of the statement's chi and the bridge to quadraticChar (ZMod p)
theorem p493_chi_zero (p a : ℕ) (h : a % p = 0) : chi p a = 0 := by
  unfold OMA.S_mo_406597.chi
  rw [if_pos h]

theorem p493_chi_one (p a : ℕ) (h : a % p ≠ 0) (x : ℕ) (hx : x < p) (hxx : x * x % p = a % p) : chi p a = 1 := by
  unfold OMA.S_mo_406597.chi
  rw [if_neg h, if_pos ⟨x, Finset.mem_range.2 hx, hxx⟩]

theorem p493_chi_neg (p a : ℕ) (h : a % p ≠ 0) (hx : ∀ x : ℕ, x < p → x * x % p ≠ a % p) : chi p a = -1 := by
  unfold OMA.S_mo_406597.chi
  rw [if_neg h, if_neg (fun ⟨x, hx1, hx2⟩ => hx x (Finset.mem_range.1 hx1) hx2)]

theorem p493_bridge (p : ℕ) [Fact p.Prime] (a : ℕ) : chi p a = quadraticChar (ZMod p) (a : ZMod p) := by
  by_cases h0 : a % p = 0
  · rw [p493_chi_zero p a h0]
    have : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).2 (Nat.dvd_of_mod_eq_zero h0)
    rw [this, quadraticChar_zero]
  · have hne : (a : ZMod p) ≠ 0 := fun h => h0 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a p).1 h))
    by_cases hs : ∃ x : ℕ, x < p ∧ x * x % p = a % p
    · obtain ⟨x, hx1, hx⟩ := hs
      rw [p493_chi_one p a h0 x hx1 hx]
      refine ((quadraticChar_one_iff_isSquare hne).2 ⟨(x : ZMod p), ?_⟩).symm
      rw [← Nat.cast_mul]
      exact ((ZMod.natCast_eq_natCast_iff' _ _ _).2 hx).symm
    · rw [p493_chi_neg p a h0 (fun x hx1 hx2 => hs ⟨x, hx1, hx2⟩)]
      refine (quadraticChar_neg_one_iff_not_isSquare.2 ?_).symm
      rintro ⟨r, hr⟩
      refine hs ⟨r.val, ZMod.val_lt r, ?_⟩
      refine (ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, hr]

-- MODULE 5: conjunct 1 (prime fields)
theorem p493_s3_0 : ¬ (chi 3 (0 + 3 - 1) = chi 3 0 ∧ chi 3 0 = chi 3 (0 + 1)) := by
  intro h
  have e1 : chi 3 (0 + 3 - 1) = -1 := p493_chi_neg 3 (0 + 3 - 1) (by decide) (by decide)
  have e2 : chi 3 (0) = 0 := p493_chi_zero 3 (0) (by decide)
  exact absurd (e1.symm.trans ((h.1).trans e2)) (by decide)

theorem p493_s3_1 : ¬ (chi 3 (1 + 3 - 1) = chi 3 1 ∧ chi 3 1 = chi 3 (1 + 1)) := by
  intro h
  have e1 : chi 3 (1 + 3 - 1) = 0 := p493_chi_zero 3 (1 + 3 - 1) (by decide)
  have e2 : chi 3 (1) = 1 := p493_chi_one 3 (1) (by decide) 1 (by decide) (by decide)
  exact absurd (e1.symm.trans ((h.1).trans e2)) (by decide)

theorem p493_s3_2 : ¬ (chi 3 (2 + 3 - 1) = chi 3 2 ∧ chi 3 2 = chi 3 (2 + 1)) := by
  intro h
  have e1 : chi 3 (2 + 3 - 1) = 1 := p493_chi_one 3 (2 + 3 - 1) (by decide) 1 (by decide) (by decide)
  have e2 : chi 3 (2) = -1 := p493_chi_neg 3 (2) (by decide) (by decide)
  exact absurd (e1.symm.trans ((h.1).trans e2)) (by decide)

theorem p493_small3 : ¬ ∃ x : ℕ, x < 3 ∧ chi 3 (x + 3 - 1) = chi 3 x ∧ chi 3 x = chi 3 (x + 1) := by
  rintro ⟨x, hx, h⟩
  interval_cases x
  · exact p493_s3_0 h
  · exact p493_s3_1 h
  · exact p493_s3_2 h

theorem p493_s5_0 : ¬ (chi 5 (0 + 5 - 1) = chi 5 0 ∧ chi 5 0 = chi 5 (0 + 1)) := by
  intro h
  have e1 : chi 5 (0 + 5 - 1) = 1 := p493_chi_one 5 (0 + 5 - 1) (by decide) 2 (by decide) (by decide)
  have e2 : chi 5 (0) = 0 := p493_chi_zero 5 (0) (by decide)
  exact absurd (e1.symm.trans ((h.1).trans e2)) (by decide)

theorem p493_s5_1 : ¬ (chi 5 (1 + 5 - 1) = chi 5 1 ∧ chi 5 1 = chi 5 (1 + 1)) := by
  intro h
  have e1 : chi 5 (1 + 5 - 1) = 0 := p493_chi_zero 5 (1 + 5 - 1) (by decide)
  have e2 : chi 5 (1) = 1 := p493_chi_one 5 (1) (by decide) 1 (by decide) (by decide)
  exact absurd (e1.symm.trans ((h.1).trans e2)) (by decide)

theorem p493_s5_2 : ¬ (chi 5 (2 + 5 - 1) = chi 5 2 ∧ chi 5 2 = chi 5 (2 + 1)) := by
  intro h
  have e1 : chi 5 (2 + 5 - 1) = 1 := p493_chi_one 5 (2 + 5 - 1) (by decide) 1 (by decide) (by decide)
  have e2 : chi 5 (2) = -1 := p493_chi_neg 5 (2) (by decide) (by decide)
  exact absurd (e1.symm.trans ((h.1).trans e2)) (by decide)

theorem p493_s5_3 : ¬ (chi 5 (3 + 5 - 1) = chi 5 3 ∧ chi 5 3 = chi 5 (3 + 1)) := by
  intro h
  have e1 : chi 5 (3) = -1 := p493_chi_neg 5 (3) (by decide) (by decide)
  have e2 : chi 5 (3 + 1) = 1 := p493_chi_one 5 (3 + 1) (by decide) 2 (by decide) (by decide)
  exact absurd (e1.symm.trans ((h.2).trans e2)) (by decide)

theorem p493_s5_4 : ¬ (chi 5 (4 + 5 - 1) = chi 5 4 ∧ chi 5 4 = chi 5 (4 + 1)) := by
  intro h
  have e1 : chi 5 (4 + 5 - 1) = -1 := p493_chi_neg 5 (4 + 5 - 1) (by decide) (by decide)
  have e2 : chi 5 (4) = 1 := p493_chi_one 5 (4) (by decide) 2 (by decide) (by decide)
  exact absurd (e1.symm.trans ((h.1).trans e2)) (by decide)

theorem p493_small5 : ¬ ∃ x : ℕ, x < 5 ∧ chi 5 (x + 5 - 1) = chi 5 x ∧ chi 5 x = chi 5 (x + 1) := by
  rintro ⟨x, hx, h⟩
  interval_cases x
  · exact p493_s5_0 h
  · exact p493_s5_1 h
  · exact p493_s5_2 h
  · exact p493_s5_3 h
  · exact p493_s5_4 h

theorem p493_s7_0 : ¬ (chi 7 (0 + 7 - 1) = chi 7 0 ∧ chi 7 0 = chi 7 (0 + 1)) := by
  intro h
  have e1 : chi 7 (0 + 7 - 1) = -1 := p493_chi_neg 7 (0 + 7 - 1) (by decide) (by decide)
  have e2 : chi 7 (0) = 0 := p493_chi_zero 7 (0) (by decide)
  exact absurd (e1.symm.trans ((h.1).trans e2)) (by decide)

theorem p493_s7_1 : ¬ (chi 7 (1 + 7 - 1) = chi 7 1 ∧ chi 7 1 = chi 7 (1 + 1)) := by
  intro h
  have e1 : chi 7 (1 + 7 - 1) = 0 := p493_chi_zero 7 (1 + 7 - 1) (by decide)
  have e2 : chi 7 (1) = 1 := p493_chi_one 7 (1) (by decide) 1 (by decide) (by decide)
  exact absurd (e1.symm.trans ((h.1).trans e2)) (by decide)

theorem p493_s7_2 : ¬ (chi 7 (2 + 7 - 1) = chi 7 2 ∧ chi 7 2 = chi 7 (2 + 1)) := by
  intro h
  have e1 : chi 7 (2) = 1 := p493_chi_one 7 (2) (by decide) 3 (by decide) (by decide)
  have e2 : chi 7 (2 + 1) = -1 := p493_chi_neg 7 (2 + 1) (by decide) (by decide)
  exact absurd (e1.symm.trans ((h.2).trans e2)) (by decide)

theorem p493_s7_3 : ¬ (chi 7 (3 + 7 - 1) = chi 7 3 ∧ chi 7 3 = chi 7 (3 + 1)) := by
  intro h
  have e1 : chi 7 (3 + 7 - 1) = 1 := p493_chi_one 7 (3 + 7 - 1) (by decide) 3 (by decide) (by decide)
  have e2 : chi 7 (3) = -1 := p493_chi_neg 7 (3) (by decide) (by decide)
  exact absurd (e1.symm.trans ((h.1).trans e2)) (by decide)

theorem p493_s7_4 : ¬ (chi 7 (4 + 7 - 1) = chi 7 4 ∧ chi 7 4 = chi 7 (4 + 1)) := by
  intro h
  have e1 : chi 7 (4 + 7 - 1) = -1 := p493_chi_neg 7 (4 + 7 - 1) (by decide) (by decide)
  have e2 : chi 7 (4) = 1 := p493_chi_one 7 (4) (by decide) 2 (by decide) (by decide)
  exact absurd (e1.symm.trans ((h.1).trans e2)) (by decide)

theorem p493_s7_5 : ¬ (chi 7 (5 + 7 - 1) = chi 7 5 ∧ chi 7 5 = chi 7 (5 + 1)) := by
  intro h
  have e1 : chi 7 (5 + 7 - 1) = 1 := p493_chi_one 7 (5 + 7 - 1) (by decide) 2 (by decide) (by decide)
  have e2 : chi 7 (5) = -1 := p493_chi_neg 7 (5) (by decide) (by decide)
  exact absurd (e1.symm.trans ((h.1).trans e2)) (by decide)

theorem p493_s7_6 : ¬ (chi 7 (6 + 7 - 1) = chi 7 6 ∧ chi 7 6 = chi 7 (6 + 1)) := by
  intro h
  have e1 : chi 7 (6) = -1 := p493_chi_neg 7 (6) (by decide) (by decide)
  have e2 : chi 7 (6 + 1) = 0 := p493_chi_zero 7 (6 + 1) (by decide)
  exact absurd (e1.symm.trans ((h.2).trans e2)) (by decide)

theorem p493_small7 : ¬ ∃ x : ℕ, x < 7 ∧ chi 7 (x + 7 - 1) = chi 7 x ∧ chi 7 x = chi 7 (x + 1) := by
  rintro ⟨x, hx, h⟩
  interval_cases x
  · exact p493_s7_0 h
  · exact p493_s7_1 h
  · exact p493_s7_2 h
  · exact p493_s7_3 h
  · exact p493_s7_4 h
  · exact p493_s7_5 h
  · exact p493_s7_6 h

theorem p493_c1 : ∀ p : ℕ, p.Prime → 3 ≤ p →
    ((∃ x : ℕ, x < p ∧ chi p (x + p - 1) = chi p x ∧ chi p x = chi p (x + 1)) ↔ 11 ≤ p) := by
  intro p hp h3
  constructor
  · intro h
    by_contra h11
    have hlt : p < 11 := not_le.1 h11
    interval_cases p
    · exact p493_small3 h
    · exact absurd hp (by decide)
    · exact p493_small5 h
    · exact absurd hp (by decide)
    · exact p493_small7 h
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
  · intro h11
    have : Fact p.Prime := ⟨hp⟩
    have hF : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      omega
    have hc : 9 < Fintype.card (ZMod p) := by
      rw [ZMod.card]
      omega
    obtain ⟨x, hx1, hx2⟩ := p493_field (ZMod p) hF hc
    have ex : ((x.val : ℕ) : ZMod p) = x := ZMod.natCast_zmod_val x
    have em : ((x.val + p - 1 : ℕ) : ZMod p) = x - 1 := by
      rw [show x.val + p - 1 = x.val + (p - 1) by omega, Nat.cast_add, ex, Nat.cast_sub (by omega : 1 ≤ p),
        ZMod.natCast_self, Nat.cast_one, zero_sub, sub_eq_add_neg]
    have ep : ((x.val + 1 : ℕ) : ZMod p) = x + 1 := by
      rw [Nat.cast_add, ex, Nat.cast_one]
    refine ⟨x.val, ZMod.val_lt x, ?_, ?_⟩
    · rw [p493_bridge p (x.val + p - 1), p493_bridge p x.val, em, ex]
      exact hx1
    · rw [p493_bridge p (x.val + 1), p493_bridge p x.val, ep, ex]
      exact hx2

-- MODULE 6: sharpness - a field of 9 elements has no run of three
theorem p493_int3 (a b : ℤ) (ha : a = 0 ∨ a = 1 ∨ a = -1) (hb : b = 0 ∨ b = 1 ∨ b = -1) : 0 ≤ 1 + b * a := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> norm_num only

theorem p493_ite_nonneg' (P : Prop) [Decidable P] (c : ℤ) (hc : 0 ≤ c) : (0 : ℤ) ≤ if P then c else 0 := by
  by_cases h : P
  · rw [if_pos h]; exact hc
  · rw [if_neg h]

theorem p493_sharp9 (F : Type) [Field F] [Fintype F] [DecidableEq F] (h9 : Fintype.card F = 9) :
    ringChar F ≠ 2 ∧ ¬ ∃ x : F, quadraticChar F (x - 1) = quadraticChar F x ∧
      quadraticChar F x = quadraticChar F (x + 1) := by
  have h9F : ((Fintype.card F : ℕ) : F) = 0 := FiniteField.cast_card_eq_zero F
  rw [h9] at h9F
  have h3 : (3 : F) = 0 := by
    have h33 : (3 : F) * 3 = 0 := by
      rw [← h9F]
      norm_num only [Nat.cast_ofNat]
    exact mul_self_eq_zero.1 h33
  have hF : ringChar F ≠ 2 := by
    intro h
    have h2 : ((ringChar F : ℕ) : F) = 0 := CharP.cast_eq_zero F (ringChar F)
    rw [h, Nat.cast_ofNat] at h2
    exact one_ne_zero (show (1 : F) = 0 by linear_combination h3 - h2)
  refine ⟨hF, ?_⟩
  have hm1 : quadraticChar F (-1 : F) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.2 one_ne_zero)).2
      (FiniteField.isSquare_neg_one_iff.2 (by rw [h9]; decide))
  have hT := p493_T F hF
  rw [h9, hm1] at hT
  rintro ⟨x, e1, e2⟩
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_add, quadraticChar_zero, map_one] at e2
    exact absurd e2 (by decide)
  have hx1 : x ≠ 1 := by
    intro h
    rw [h, sub_self, quadraticChar_zero, map_one] at e1
    exact absurd e1 (by decide)
  have hxm : x ≠ -1 := by
    intro h
    rw [h, neg_add_cancel, quadraticChar_zero, hm1] at e2
    exact absurd e2 (by decide)
  have hsq : quadraticChar F x ^ 2 = 1 := quadraticChar_sq_one hx0
  have h01 : (0 : F) ≠ 1 := zero_ne_one
  have h0m : (0 : F) ≠ -1 := fun h => one_ne_zero (neg_eq_zero.1 h.symm)
  have h1m : (1 : F) ≠ -1 := fun h => Ring.two_ne_zero hF (by linear_combination h)
  have hpt : ∀ y : F, (if y = 0 then 1 else 0) + (if y = 1 then 2 else 0) + (if y = -1 then 2 else 0)
      + (if y = x then (4 : ℤ) else 0)
      ≤ (1 + quadraticChar F y * quadraticChar F (y - 1)) * (1 + quadraticChar F y * quadraticChar F (y + 1)) := by
    intro y
    by_cases hy0 : y = 0
    · subst hy0
      rw [if_pos rfl, if_neg h01, if_neg h0m, if_neg (fun h => hx0 h.symm), quadraticChar_zero, zero_mul, zero_mul]
      norm_num only
    rw [if_neg hy0]
    by_cases hy1 : y = 1
    · subst hy1
      rw [if_pos rfl, if_neg h1m, if_neg (fun h => hx1 h.symm), sub_self, quadraticChar_zero, map_one,
        show (1 : F) + 1 = -1 by linear_combination h3, hm1]
      norm_num only
    rw [if_neg hy1]
    by_cases hym : y = -1
    · subst hym
      rw [if_pos rfl, if_neg (fun h => hxm h.symm), neg_add_cancel, quadraticChar_zero, hm1,
        show (-1 : F) - 1 = 1 by linear_combination -h3, map_one]
      norm_num only
    rw [if_neg hym]
    by_cases hyx : y = x
    · subst hyx
      rw [if_pos rfl, e1, ← e2, show quadraticChar F y * quadraticChar F y = 1 by rw [← pow_two]; exact hsq]
      norm_num only
    rw [if_neg hyx]
    have := mul_nonneg (p493_int3 _ _ (quadraticChar_isQuadratic F (y - 1)) (quadraticChar_isQuadratic F y))
      (p493_int3 _ _ (quadraticChar_isQuadratic F (y + 1)) (quadraticChar_isQuadratic F y))
    linarith
  have hle := Finset.sum_le_sum (fun (y : F) (_ : y ∈ Finset.univ) => hpt y)
  rw [hT, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ (0 : F) (fun _ => (1 : ℤ)), if_pos (Finset.mem_univ (0 : F)),
    Finset.sum_ite_eq' Finset.univ (1 : F) (fun _ => (2 : ℤ)), if_pos (Finset.mem_univ (1 : F)),
    Finset.sum_ite_eq' Finset.univ (-1 : F) (fun _ => (2 : ℤ)), if_pos (Finset.mem_univ (-1 : F)),
    Finset.sum_ite_eq' Finset.univ x (fun _ => (4 : ℤ)), if_pos (Finset.mem_univ x)] at hle
  norm_num only [Nat.cast_ofNat] at hle

theorem p493_sharp : ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F), ringChar F ≠ 2 ∧
    Fintype.card F = 9 ∧ ¬ ∃ x : F, quadraticChar F (x - 1) = quadraticChar F x ∧
      quadraticChar F x = quadraticChar F (x + 1) := by
  have hp3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let iF : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
  let iD : DecidableEq (GaloisField 3 2) := Classical.decEq (GaloisField 3 2)
  have h9 : Fintype.card (GaloisField 3 2) = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]
    norm_num only
  exact ⟨GaloisField 3 2, inferInstance, iF, iD, (p493_sharp9 (GaloisField 3 2) h9).1, h9,
    (p493_sharp9 (GaloisField 3 2) h9).2⟩

end Mo406597Corrected

open OMA.S_mo_406597 Mo406597Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_406597.main := by
  exact ⟨p493_c1, fun F _ _ _ hF h9 => p493_field F hF h9, p493_sharp⟩
