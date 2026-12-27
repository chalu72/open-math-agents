import OMAStatements.S_mo_150048

import Mathlib

/-!
# Agreement modulo the first 3n primes: the sharp bound 2/9

The argument and the pair (1, 7) are from a comment by Cameron-Lyons in issue 231530.
The d primes modulo which x and y agree are distinct and their product P divides |x - y|, which is positive
and below 2^n. For any d distinct primes 8^d ≤ 2 P²: apart from 2 and 3 every prime is at least 5 and
25 ≥ 8. Hence 2^(3d) ≤ 2 P² < 2^(2n+1), so 3d ≤ 2n, and the quotient d / (3n) is at most 2/9. For (1, 7): n = 3
and the primes dividing 6 are the first two, so the quotient is 2/9.
-/

namespace Mo150048Corrected
open OMA.S_mo_150048

-- MODULE 1: a set of d distinct primes has product P with 8^d <= 2 P^2
theorem p463_big (Q : Finset ℕ) (h : ∀ q ∈ Q, 5 ≤ q) : 8 ^ Q.card ≤ (∏ q ∈ Q, q) ^ 2 := by
  have h1 : 5 ^ Q.card ≤ ∏ q ∈ Q, q := Finset.pow_card_le_prod Q (fun q => q) 5 h
  calc 8 ^ Q.card ≤ 25 ^ Q.card := Nat.pow_le_pow_left (by norm_num) _
    _ = (5 ^ Q.card) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ (∏ q ∈ Q, q) ^ 2 := Nat.pow_le_pow_left h1 2

theorem p463_ge5 (q : ℕ) (hq : Nat.Prime q) (h2 : q ≠ 2) (h3 : q ≠ 3) : 5 ≤ q := by
  have h1 : 2 ≤ q := Nat.Prime.two_le hq
  by_contra h
  have h4 : q = 4 := by omega
  rw [h4] at hq
  exact absurd hq (by norm_num)

theorem p463_step (Q : Finset ℕ) (a : ℕ) (ha : a ∈ Q) :
    Q.card = (Q.erase a).card + 1 ∧ ∏ q ∈ Q, q = a * ∏ q ∈ Q.erase a, q :=
  ⟨(Finset.card_erase_add_one ha).symm, (Finset.mul_prod_erase Q (fun q => q) ha).symm⟩

theorem p463_prod (Q : Finset ℕ) (h : ∀ q ∈ Q, Nat.Prime q) : 8 ^ Q.card ≤ 2 * (∏ q ∈ Q, q) ^ 2 := by
  by_cases m2 : 2 ∈ Q
  · obtain ⟨c2, e2⟩ := p463_step Q 2 m2
    have hp2 : ∀ q ∈ Q.erase 2, Nat.Prime q := fun q hq => h q (Finset.mem_of_mem_erase hq)
    by_cases m3 : 3 ∈ Q
    · have m3' : 3 ∈ Q.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, m3⟩
      obtain ⟨c3, e3⟩ := p463_step (Q.erase 2) 3 m3'
      have hb := p463_big ((Q.erase 2).erase 3) (fun q hq => p463_ge5 q (hp2 q (Finset.mem_of_mem_erase hq))
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)) (Finset.ne_of_mem_erase hq))
      rw [c2, e2, c3, e3, pow_succ, pow_succ]
      nlinarith [hb]
    · have hb := p463_big (Q.erase 2) (fun q hq => p463_ge5 q (hp2 q hq)
        (Finset.ne_of_mem_erase hq) (fun e => m3 (e ▸ Finset.mem_of_mem_erase hq)))
      rw [c2, e2, pow_succ]
      nlinarith [hb]
  · by_cases m3 : 3 ∈ Q
    · obtain ⟨c3, e3⟩ := p463_step Q 3 m3
      have hb := p463_big (Q.erase 3) (fun q hq => p463_ge5 q (h q (Finset.mem_of_mem_erase hq))
        (fun e => m2 (e ▸ Finset.mem_of_mem_erase hq)) (Finset.ne_of_mem_erase hq))
      rw [c3, e3, pow_succ]
      nlinarith [hb]
    · have hb := p463_big Q (fun q hq => p463_ge5 q (h q hq) (fun e => m2 (e ▸ hq)) (fun e => m3 (e ▸ hq)))
      nlinarith [hb]

-- MODULE 2: at most 2n/3 of the primes can match
theorem p463_bound (x y n : ℕ) (hxy : x ≠ y) (hx : x < 2 ^ n) (hy : y < 2 ^ n) (F : Finset ℕ)
    (hF : ∀ i ∈ F, x % Nat.nth Nat.Prime i = y % Nat.nth Nat.Prime i) : 3 * F.card ≤ 2 * n := by
  classical
  have hm0 : 0 < ((y : ℤ) - x).natAbs := Int.natAbs_pos.mpr (fun h => hxy (by omega))
  have hmlt : ((y : ℤ) - x).natAbs < 2 ^ n := by omega
  have hcard : (F.image (Nat.nth Nat.Prime)).card = F.card :=
    Finset.card_image_of_injective F (Nat.nth_injective Nat.infinite_setOfPred_prime)
  have hpr : ∀ q ∈ F.image (Nat.nth Nat.Prime), Nat.Prime q := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact Nat.prime_nth_prime i
  have hdvd : (∏ q ∈ F.image (Nat.nth Nat.Prime), q) ∣ ((y : ℤ) - x).natAbs := by
    refine Finset.prod_primes_dvd _ (fun q hq => Nat.Prime.prime (hpr q hq)) ?_
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    have h1 : Nat.ModEq (Nat.nth Nat.Prime i) x y := hF i hi
    exact Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp h1)
  have hle : (∏ q ∈ F.image (Nat.nth Nat.Prime), q) < 2 ^ n := lt_of_le_of_lt (Nat.le_of_dvd hm0 hdvd) hmlt
  have hA := p463_prod (F.image (Nat.nth Nat.Prime)) hpr
  have h8 : (2 : ℕ) ^ (3 * F.card) < 2 ^ (2 * n + 1) := by
    have e1 : (2 : ℕ) ^ (3 * F.card) = 8 ^ F.card := by rw [pow_mul]; norm_num
    have e2 : (2 : ℕ) ^ (2 * n + 1) = 2 * (2 ^ n) ^ 2 := by ring
    have h3 : (∏ q ∈ F.image (Nat.nth Nat.Prime), q) ^ 2 < (2 ^ n) ^ 2 := Nat.pow_lt_pow_left hle (by norm_num)
    rw [e1, e2, ← hcard]
    linarith
  have h9 : 3 * F.card < 2 * n + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h8
  omega

theorem p463_quot (d n : ℕ) (hn : 1 ≤ n) (h : 3 * d ≤ 2 * n) : ((d : ℚ) / (3 * n : ℕ)) ≤ 2 / 9 := by
  have hn' : (0 : ℚ) < ((3 * n : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 3 * n)
  rw [div_le_iff₀ hn']
  have h' : ((3 * d : ℕ) : ℚ) ≤ ((2 * n : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at h' ⊢
  linarith

theorem p463_c2 (x y : ℕ) (hxy : x ≠ y) (F : Finset ℕ)
    (hF : ∀ i ∈ F, x % Nat.nth Nat.Prime i = y % Nat.nth Nat.Prime i) :
    ((F.card : ℚ) / (3 * max (Nat.log 2 x + 1) (Nat.log 2 y + 1) : ℕ)) ≤ 2 / 9 := by
  refine p463_quot _ _ (le_max_of_le_left (Nat.le_add_left 1 _)) (p463_bound x y _ hxy ?_ ?_ F hF)
  · exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self one_lt_two x) (Nat.pow_le_pow_right two_pos (le_max_left _ _))
  · exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self one_lt_two y) (Nat.pow_le_pow_right two_pos (le_max_right _ _))

-- MODULE 3: the pair (1, 7) matches exactly at the primes 2 and 3
theorem p463_ex (F : Finset ℕ)
    (hF : ∀ i, i ∈ F ↔ (i ∈ Finset.range (3 * 3) ∧ 1 % Nat.nth Nat.Prime i = 7 % Nat.nth Nat.Prime i)) :
    F.card = 2 := by
  have hinj := Nat.nth_injective Nat.infinite_setOfPred_prime
  have e : F = {0, 1} := by
    ext i
    rw [hF i, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h⟩
      have hp : Nat.Prime (Nat.nth Nat.Prime i) := Nat.prime_nth_prime i
      have h1 : Nat.ModEq (Nat.nth Nat.Prime i) 1 7 := h
      have h2 : ((Nat.nth Nat.Prime i : ℕ) : ℤ) ∣ ((2 * 3 : ℕ) : ℤ) := by
        have h3 := Nat.modEq_iff_dvd.mp h1
        norm_num at h3 ⊢
        exact h3
      rcases (Nat.Prime.dvd_mul hp).mp (Int.natCast_dvd_natCast.mp h2) with h4 | h4
      · left
        apply hinj
        rw [Nat.nth_prime_zero_eq_two]
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h4
      · right
        apply hinj
        rw [Nat.nth_prime_one_eq_three]
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h4
    · rintro (h | h)
      · rw [h, Nat.nth_prime_zero_eq_two]
        exact ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩
      · rw [h, Nat.nth_prime_one_eq_three]
        exact ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩
  rw [e]
  exact Finset.card_pair (by norm_num)

theorem p463_n17 : max (Nat.log 2 1 + 1) (Nat.log 2 7 + 1) = 3 := by
  have h1 : Nat.log 2 7 = 2 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  have h0 : Nat.log 2 1 = 0 := Nat.log_one_right 2
  rw [h1, h0]
  norm_num

end Mo150048Corrected

open OMA.S_mo_150048 Mo150048Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_150048.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y _ _ hxy
    exact le_trans (p463_c2 x y hxy _ (fun i hi => (Finset.mem_filter.mp hi).2)) (by norm_num)
  · intro x y _ _ hxy
    exact p463_c2 x y hxy _ (fun i hi => (Finset.mem_filter.mp hi).2)
  · refine ⟨1, 7, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [p463_n17, p463_ex _ (fun i => Finset.mem_filter)]
    norm_num
