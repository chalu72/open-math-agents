import OMAStatements.S_oeis_a068073

import Mathlib

/-!
# OEIS A068073: Barry's exponential sum with the summand in k

J(k) has ceil(k/2) binary ones and is odd for k >= 1, so the summands are +1, +1, -1, -1 with
period 4 and the partial sums are 1, 2, 3, 2.
-/

namespace A068073Corrected
open OMA.S_oeis_a068073


theorem p4_s_bit (n : ℕ) : a000120 n = a000120 (n / 2) + n % 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [a000120]
  · unfold a000120
    rw [Nat.digits_def' (by norm_num) h, List.count_cons]
    rcases Nat.mod_two_eq_zero_or_one n with g | g <;> simp [g]

theorem p4_s0 : a000120 0 = 0 := by simp [a000120]

theorem p4_s_odd (x : ℕ) : a000120 (2 * x + 1) = a000120 x + 1 := by
  have h := p4_s_bit (2 * x + 1)
  have e1 : (2 * x + 1) / 2 = x := by omega
  have e2 : (2 * x + 1) % 2 = 1 := by omega
  rw [e1, e2] at h
  exact h

theorem p4_s_even (x : ℕ) : a000120 (2 * x) = a000120 x := by
  have h := p4_s_bit (2 * x)
  have e1 : (2 * x) / 2 = x := by omega
  have e2 : (2 * x) % 2 = 0 := by omega
  rw [e1, e2] at h
  exact h

theorem p4_spos : ∀ k : ℕ, 1 ≤ k → 1 ≤ a000120 k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have h := p4_s_bit k
    rcases Nat.mod_two_eq_zero_or_one k with g | g
    · have := ih (k / 2) (by omega) (by omega)
      omega
    · omega

theorem p4_J0 : a001045 0 = 0 := by rw [a001045]

theorem p4_J1 : a001045 1 = 1 := by rw [a001045]

theorem p4_Jrec (n : ℕ) : a001045 (n + 2) = a001045 (n + 1) + 2 * a001045 n := by
  rw [a001045]

theorem p4_J (m : ℕ) :
    a001045 (2 * m + 1) = 2 * a001045 (2 * m) + 1 ∧
    a001045 (2 * m + 2) = 4 * a001045 (2 * m) + 1 := by
  induction m with
  | zero =>
    have r := p4_Jrec 0
    rw [p4_J1, p4_J0] at r
    refine ⟨?_, ?_⟩
    · show a001045 1 = 2 * a001045 0 + 1
      rw [p4_J1, p4_J0]
    · show a001045 2 = 4 * a001045 0 + 1
      rw [p4_J0]
      exact r
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    have r2 : a001045 (2 * m + 3) = a001045 (2 * m + 2) + 2 * a001045 (2 * m + 1) :=
      p4_Jrec (2 * m + 1)
    have r3 : a001045 (2 * m + 4) = a001045 (2 * m + 3) + 2 * a001045 (2 * m + 2) :=
      p4_Jrec (2 * m + 2)
    have e : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [e]
    show a001045 (2 * m + 3) = 2 * a001045 (2 * m + 2) + 1 ∧
      a001045 (2 * m + 4) = 4 * a001045 (2 * m + 2) + 1
    constructor <;> omega

theorem p4_sJ (m : ℕ) :
    a000120 (a001045 (2 * m)) = m ∧ a000120 (a001045 (2 * m + 1)) = m + 1 := by
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · show a000120 (a001045 0) = 0
      rw [p4_J0, p4_s0]
    · show a000120 (a001045 1) = 0 + 1
      rw [p4_J1]
      have h := p4_s_odd 0
      rw [p4_s0] at h
      exact h
  | succ m ih =>
    obtain ⟨h1, _⟩ := ih
    obtain ⟨_, j2⟩ := p4_J m
    obtain ⟨j3, _⟩ := p4_J (m + 1)
    have e : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [e] at j3
    rw [e]
    have k1 : a000120 (a001045 (2 * m + 2)) = m + 1 := by
      have e4 : 4 * a001045 (2 * m) + 1 = 2 * (2 * a001045 (2 * m)) + 1 := by ring
      rw [j2, e4, p4_s_odd, p4_s_even, h1]
    refine ⟨k1, ?_⟩
    rw [j3, p4_s_odd, k1]

theorem p4_sJall (k : ℕ) : a000120 (a001045 k) = (k + 1) / 2 := by
  obtain ⟨m, hm⟩ : ∃ m, k = 2 * m ∨ k = 2 * m + 1 := ⟨k / 2, by omega⟩
  obtain ⟨h1, h2⟩ := p4_sJ m
  rcases hm with rfl | rfl
  · rw [h1]
    omega
  · rw [h2]
    omega

theorem p4_Jodd (m : ℕ) : a001045 (m + 1) % 2 = 1 := by
  induction m with
  | zero =>
    show a001045 1 % 2 = 1
    rw [p4_J1]
  | succ m ih =>
    have r := p4_Jrec m
    show a001045 (m + 2) % 2 = 1
    omega

theorem p4_exp (p q : ℕ) :
    Complex.exp (Complex.I * Real.pi * ((p : ℂ) - (q : ℂ))) = (-1 : ℂ) ^ p * (-1 : ℂ) ^ q := by
  have h : Complex.I * Real.pi * ((p : ℂ) - (q : ℂ)) =
      (p : ℂ) * (Real.pi * Complex.I) - (q : ℂ) * (Real.pi * Complex.I) := by ring
  have hq : (-1 : ℂ) ^ q * (-1 : ℂ) ^ q = 1 := by
    rw [← mul_pow]
    norm_num
  rw [h, Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_pi_mul_I,
    div_eq_iff (pow_ne_zero _ (by norm_num)), mul_assoc, hq, mul_one]

noncomputable def p4_g (k : ℕ) : ℂ := if k = 0 then 1 else -(-1 : ℂ) ^ ((k + 1) / 2)

noncomputable def p4_G (n : ℕ) : ℂ := ∑ k ∈ Finset.range (n + 1), p4_g k

theorem p4_term (k : ℕ) :
    Complex.exp (Complex.I * Real.pi *
      ((a000120 (a001045 k) : ℂ) - (a001045 (a000120 k) : ℂ))) = p4_g k := by
  rw [p4_exp, p4_sJall k]
  unfold p4_g
  by_cases h : k = 0
  · subst h
    rw [if_pos rfl, p4_s0, p4_J0]
    norm_num
  · rw [if_neg h]
    obtain ⟨j, hj⟩ : ∃ j, a000120 k = j + 1 :=
      ⟨a000120 k - 1, by have := p4_spos k (by omega); omega⟩
    rw [hj, Odd.neg_one_pow (Nat.odd_iff.mpr (p4_Jodd j))]
    ring

theorem p4_g1 (m : ℕ) : p4_g (4 * m + 1) = 1 := by
  unfold p4_g
  rw [if_neg (by omega), show (4 * m + 1 + 1) / 2 = 2 * m + 1 by omega,
    Odd.neg_one_pow ⟨m, rfl⟩]
  norm_num

theorem p4_g2 (m : ℕ) : p4_g (4 * m + 2) = 1 := by
  unfold p4_g
  rw [if_neg (by omega), show (4 * m + 2 + 1) / 2 = 2 * m + 1 by omega,
    Odd.neg_one_pow ⟨m, rfl⟩]
  norm_num

theorem p4_g3 (m : ℕ) : p4_g (4 * m + 3) = -1 := by
  unfold p4_g
  rw [if_neg (by omega), show (4 * m + 3 + 1) / 2 = 2 * m + 2 by omega,
    Even.neg_one_pow ⟨m + 1, by ring⟩]

theorem p4_g4 (m : ℕ) : p4_g (4 * m + 4) = -1 := by
  unfold p4_g
  rw [if_neg (by omega), show (4 * m + 4 + 1) / 2 = 2 * m + 2 by omega,
    Even.neg_one_pow ⟨m + 1, by ring⟩]

theorem p4_Gs (n : ℕ) : p4_G (n + 1) = p4_G n + p4_g (n + 1) :=
  Finset.sum_range_succ _ _

theorem p4_G0 (m : ℕ) : p4_G (4 * m) = 1 := by
  induction m with
  | zero => simp [p4_G, p4_g]
  | succ m ih =>
    have s1 : p4_G (4 * m + 1) = p4_G (4 * m) + p4_g (4 * m + 1) := p4_Gs (4 * m)
    have s2 : p4_G (4 * m + 2) = p4_G (4 * m + 1) + p4_g (4 * m + 2) := p4_Gs (4 * m + 1)
    have s3 : p4_G (4 * m + 3) = p4_G (4 * m + 2) + p4_g (4 * m + 3) := p4_Gs (4 * m + 2)
    have s4 : p4_G (4 * m + 4) = p4_G (4 * m + 3) + p4_g (4 * m + 4) := p4_Gs (4 * m + 3)
    have e : 4 * (m + 1) = 4 * m + 4 := by ring
    rw [e, s4, s3, s2, s1, ih, p4_g1, p4_g2, p4_g3, p4_g4]
    norm_num

theorem p4_Gall (m : ℕ) :
    p4_G (4 * m) = 1 ∧ p4_G (4 * m + 1) = 2 ∧ p4_G (4 * m + 2) = 3 ∧ p4_G (4 * m + 3) = 2 := by
  have s0 := p4_G0 m
  have s1 : p4_G (4 * m + 1) = p4_G (4 * m) + p4_g (4 * m + 1) := p4_Gs (4 * m)
  have s2 : p4_G (4 * m + 2) = p4_G (4 * m + 1) + p4_g (4 * m + 2) := p4_Gs (4 * m + 1)
  have s3 : p4_G (4 * m + 3) = p4_G (4 * m + 2) + p4_g (4 * m + 3) := p4_Gs (4 * m + 2)
  rw [p4_g3] at s3
  rw [p4_g2] at s2
  rw [p4_g1] at s1
  rw [s0] at s1
  rw [s1] at s2
  rw [s2] at s3
  refine ⟨s0, ?_, ?_, ?_⟩
  · rw [s1]
    norm_num
  · rw [s2]
    norm_num
  · rw [s3]
    norm_num

theorem p4_main (n : ℕ) : (a n : ℂ) = p4_G n := by
  obtain ⟨m, hm⟩ : ∃ m, n = 4 * m ∨ n = 4 * m + 1 ∨ n = 4 * m + 2 ∨ n = 4 * m + 3 :=
    ⟨n / 4, by omega⟩
  obtain ⟨h0, h1, h2, h3⟩ := p4_Gall m
  rcases hm with rfl | rfl | rfl | rfl
  · rw [h0]
    unfold a
    rw [if_pos (by omega)]
    norm_num
  · rw [h1]
    unfold a
    rw [if_neg (by omega), if_neg (by omega)]
    norm_num
  · rw [h2]
    unfold a
    rw [if_neg (by omega), if_pos (by omega)]
    norm_num
  · rw [h3]
    unfold a
    rw [if_neg (by omega), if_neg (by omega)]
    norm_num

end A068073Corrected

open OMA.S_oeis_a068073 A068073Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a068073.main := by
  intro n
  rw [p4_main n]
  unfold p4_G
  apply Finset.sum_congr rfl
  intro k _
  exact (p4_term k).symm

