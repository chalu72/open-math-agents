import OMAStatements.S_oeis_a088201

import Mathlib

/-!
# A088201: the terms are odd primes > 3, and distance 5 forces the difference -2

Let p ≥ 3 be prime and d = p − lq p. `p296_A`, `p296_B`: for 2 ≤ m < p, m is of the form j² mod p with
2 ≤ j ≤ (p−1)/2 iff m is a square mod p. Hence lq p is a non-square and −1, ..., −(d−1) are squares
(`p296_core`). If lq p ≤ lq q for a prime q < p, then d ≥ 2 (as lq q ≤ q − 1), so −1 is a square, p ≡ 1 (mod 4),
the numbers 1, ..., d−1 are squares and d is not; so d is prime (`p296_prime`: a product of squares is a square).
d = 2 would force q = p − 1 = 2, p = 3. d = 3: 2 is a square, so p ≡ 1 (mod 8); 3 is a non-square, so
p ≡ 2 (mod 3) by quadratic reciprocity, and q = p − 2 is divisible by 3, so p = 5: contradiction.
d = 5: 2 and 3 are squares, so p ≡ 1 (mod 24); lq q ≥ p − 5 gives q ≥ p − 4, and q = p − 1, p − 3 are even,
q = p − 4 is divisible by 3; so q = p − 2 ≡ 3 (mod 4), −1 is a non-square mod q, lq q = q − 1 = p − 3 and the
difference is −2. The hypothesis that no prime lies between q and p is not used.
-/

namespace OeisA088201Corrected
open OMA.S_oeis_a088201

theorem p296_lq_le (p : ℕ) : lq p ≤ p - 1 :=
  Nat.findGreatest_le (p - 1)

theorem p296_lq_gt (p m : ℕ) (h1 : lq p < m) (h2 : m ≤ p - 1) :
    ¬ (0 < m ∧ ∀ j ∈ Finset.Icc 2 ((p - 1) / 2), j ^ 2 % p ≠ m) :=
  Nat.findGreatest_is_greatest
    (P := fun m => 0 < m ∧ ∀ j ∈ Finset.Icc 2 ((p - 1) / 2), j ^ 2 % p ≠ m) h1 h2

theorem p296_lq_spec (p m : ℕ) (h2 : m ≤ p - 1)
    (h : 0 < m ∧ ∀ j ∈ Finset.Icc 2 ((p - 1) / 2), j ^ 2 % p ≠ m) :
    (0 < lq p ∧ ∀ j ∈ Finset.Icc 2 ((p - 1) / 2), j ^ 2 % p ≠ lq p) ∧ m ≤ lq p :=
  ⟨Nat.findGreatest_spec
      (P := fun m => 0 < m ∧ ∀ j ∈ Finset.Icc 2 ((p - 1) / 2), j ^ 2 % p ≠ m) h2 h,
    Nat.le_findGreatest
      (P := fun m => 0 < m ∧ ∀ j ∈ Finset.Icc 2 ((p - 1) / 2), j ^ 2 % p ≠ m) h2 h⟩

/-- A non-square of `ZMod p` satisfies the literal predicate of `lq`. -/
theorem p296_B (p m : ℕ) (hm : 0 < m) (hns : ¬ IsSquare ((m : ℕ) : ZMod p)) :
    0 < m ∧ ∀ j ∈ Finset.Icc 2 ((p - 1) / 2), j ^ 2 % p ≠ m := by
  refine ⟨hm, fun j _ hj => hns ?_⟩
  rw [← hj, ZMod.natCast_mod]
  exact ⟨((j : ℕ) : ZMod p), by rw [Nat.cast_pow, pow_two]⟩

theorem p296_A_aux (p m j : ℕ) (h2 : 2 ≤ m) (hm : m < p) (hj : j ≤ (p - 1) / 2)
    (h : ((j : ℕ) : ZMod p) * ((j : ℕ) : ZMod p) = ((m : ℕ) : ZMod p)) :
    ∃ j ∈ Finset.Icc 2 ((p - 1) / 2), j ^ 2 % p = m := by
  have h1 : j ^ 2 % p = m := by
    have h3 : ((j ^ 2 : ℕ) : ZMod p) = ((m : ℕ) : ZMod p) := by
      rw [← h, Nat.cast_pow, pow_two]
    have h4 := (ZMod.natCast_eq_natCast_iff' (j ^ 2) m p).1 h3
    rwa [Nat.mod_eq_of_lt hm] at h4
  refine ⟨j, Finset.mem_Icc.2 ⟨?_, hj⟩, h1⟩
  by_contra h5
  have h6 : j = 0 ∨ j = 1 := by omega
  rcases h6 with h6 | h6
  · rw [h6, zero_pow (by norm_num), Nat.zero_mod] at h1
    omega
  · rw [h6, one_pow, Nat.mod_eq_of_lt (by omega)] at h1
    omega

/-- A square `m` of `ZMod p` with `2 ≤ m < p` is `j ^ 2 % p` for some `j` in `[2, (p - 1) / 2]`. -/
theorem p296_A (p m : ℕ) (hodd : p % 2 = 1) (h2 : 2 ≤ m) (hm : m < p)
    (hs : IsSquare ((m : ℕ) : ZMod p)) :
    ∃ j ∈ Finset.Icc 2 ((p - 1) / 2), j ^ 2 % p = m := by
  obtain ⟨x, hx⟩ := hs
  have : NeZero p := ⟨by omega⟩
  have hlt : x.val < p := ZMod.val_lt x
  have hv : ((x.val : ℕ) : ZMod p) = x := ZMod.natCast_zmod_val x
  by_cases hc : x.val ≤ (p - 1) / 2
  · exact p296_A_aux p m x.val h2 hm hc (by rw [hv]; exact hx.symm)
  · refine p296_A_aux p m (p - x.val) h2 hm (by omega) ?_
    rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, hv, neg_mul_neg]
    exact hx.symm

theorem p296_lq_nonsq (p : ℕ) [Fact p.Prime] (hodd : p % 2 = 1) :
    ¬ IsSquare ((lq p : ℕ) : ZMod p) := by
  intro hs
  have : NeZero p := ⟨by omega⟩
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; omega)
  have hv : ((a.val : ℕ) : ZMod p) = a := ZMod.natCast_zmod_val a
  have hlt : a.val < p := ZMod.val_lt a
  have h0 : 0 < a.val := by
    rcases Nat.eq_zero_or_pos a.val with h | h
    · exfalso
      apply ha
      rw [← hv, h, Nat.cast_zero]
      exact ⟨0, (mul_zero 0).symm⟩
    · exact h
  have hP := p296_B p a.val h0 (by rw [hv]; exact ha)
  obtain ⟨hL, hle⟩ := p296_lq_spec p a.val (by omega) hP
  have hLp := p296_lq_le p
  by_cases h2 : 2 ≤ lq p
  · obtain ⟨j, hj, hj2⟩ := p296_A p (lq p) hodd h2 (by omega) hs
    exact hL.2 j hj hj2
  · have h1 : a.val = 1 := by omega
    apply ha
    rw [← hv, h1, Nat.cast_one]
    exact ⟨1, (mul_one 1).symm⟩

theorem p296_neg (p k : ℕ) (hk : k ≤ p) :
    ((p - k : ℕ) : ZMod p) = -((k : ℕ) : ZMod p) := by
  rw [Nat.cast_sub hk, ZMod.natCast_self, zero_sub]

theorem p296_core (p d : ℕ) [Fact p.Prime] (h3 : 3 ≤ p) (hd : lq p + d = p) (h2 : 2 ≤ d) :
    p % 4 = 1 ∧ (∀ k : ℕ, 1 ≤ k → k < d → IsSquare ((k : ℕ) : ZMod p)) ∧
      ¬ IsSquare ((d : ℕ) : ZMod p) := by
  have hpp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hgt : ∀ k : ℕ, 1 ≤ k → k < d → IsSquare (-((k : ℕ) : ZMod p)) := by
    intro k hk1 hkd
    rw [← p296_neg p k (by omega)]
    by_contra hns
    exact p296_lq_gt p (p - k) (by omega) (by omega) (p296_B p (p - k) (by omega) hns)
  have hm1 : IsSquare (-1 : ZMod p) := by
    have h := hgt 1 le_rfl (by omega)
    rwa [Nat.cast_one] at h
  have h4 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.1 hm1
  refine ⟨by omega, ?_, ?_⟩
  · intro k hk1 hkd
    have h := hm1.mul (hgt k hk1 hkd)
    rwa [neg_mul_neg, one_mul] at h
  · intro hs
    apply p296_lq_nonsq p hodd
    have hL : lq p = p - d := by omega
    rw [hL, p296_neg p d (by omega)]
    have h := hm1.mul hs
    rwa [neg_one_mul] at h

theorem p296_prime (p d : ℕ) (h2 : 2 ≤ d)
    (hk : ∀ k : ℕ, 1 ≤ k → k < d → IsSquare ((k : ℕ) : ZMod p))
    (hn : ¬ IsSquare ((d : ℕ) : ZMod p)) : d.Prime := by
  by_contra hnp
  obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq h2).1 hnp
  apply hn
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, zero_mul] at hab
      omega
    · exact h
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h, mul_zero] at hab
      omega
    · exact h
  rw [← hab, Nat.cast_mul]
  exact (hk a ha1 ha).mul (hk b hb1 hb)

theorem p296_three (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) :
    IsSquare (((3 : ℕ) : ℕ) : ZMod p) ↔ p % 3 ≠ 2 := by
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by norm_num : (3 : ℕ) ≠ 2),
    ← ZMod.natCast_mod p 3]
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h
  · rw [h]
    exact ⟨fun _ => by norm_num, fun _ => ⟨0, by rw [Nat.cast_zero, mul_zero]⟩⟩
  · rw [h]
    exact ⟨fun _ => by norm_num, fun _ => ⟨1, by rw [Nat.cast_one, mul_one]⟩⟩
  · rw [h]
    refine ⟨fun hs => ?_, fun hc => absurd rfl hc⟩
    exfalso
    obtain ⟨r, hr⟩ := hs
    revert r
    decide

theorem p296_two (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1)
    (h : IsSquare (((2 : ℕ) : ℕ) : ZMod p)) : p % 8 = 1 := by
  rw [Nat.cast_ofNat] at h
  rcases (ZMod.exists_sq_eq_two_iff (by omega)).1 h with h8 | h8
  · exact h8
  · omega

end OeisA088201Corrected

open OMA.S_oeis_a088201 OeisA088201Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a088201.main := by
  constructor
  · intro q p hq hp h3 hqp _ hle
    have : Fact p.Prime := ⟨hp⟩
    have hq1 := p296_lq_le q
    have hp1 := p296_lq_le p
    have hq2 := hq.two_le
    obtain ⟨d, hd⟩ : ∃ d, lq p + d = p := ⟨p - lq p, by omega⟩
    have hd2 : 2 ≤ d := by omega
    obtain ⟨h4, hk, hn⟩ := p296_core p d h3 hd hd2
    have hdp := p296_prime p d hd2 hk hn
    have hqodd : q = 2 ∨ q % 2 = 1 := hq.eq_two_or_odd
    have hne2 : d ≠ 2 := by
      intro h
      omega
    have hne3 : d ≠ 3 := by
      intro h
      have h8 : p % 8 = 1 := p296_two p h4 (hk 2 (by norm_num) (by omega))
      have h3' : p % 3 = 2 := by
        by_contra hc
        apply hn
        rw [h]
        exact (p296_three p h4).2 hc
      have hq3 : q + 2 = p := by omega
      have hdvd : 3 ∣ q := by omega
      have h9 := hq.eq_one_or_self_of_dvd 3 hdvd
      omega
    have hpd : p - lq p = d := by omega
    rw [hpd]
    exact ⟨hdp.odd_of_ne_two hne2, hdp, by omega⟩
  · intro q p hq hp h3 hqp _ hle h5
    have : Fact p.Prime := ⟨hp⟩
    have : Fact q.Prime := ⟨hq⟩
    have hq1 := p296_lq_le q
    have hq2 := hq.two_le
    have hd : lq p + 5 = p := by omega
    obtain ⟨h4, hk, hn⟩ := p296_core p 5 h3 hd (by norm_num)
    have h8 : p % 8 = 1 := p296_two p h4 (hk 2 (by norm_num) (by norm_num))
    have h3a : p % 3 ≠ 2 := (p296_three p h4).1 (hk 3 (by norm_num) (by norm_num))
    have h3b : p % 3 ≠ 0 := by
      intro h
      have h9 := hp.eq_one_or_self_of_dvd 3 (by omega)
      omega
    have hqodd : q = 2 ∨ q % 2 = 1 := hq.eq_two_or_odd
    have hq3 : ¬ (3 ∣ q) ∨ q = 3 := by
      by_cases h : 3 ∣ q
      · right
        have h9 := hq.eq_one_or_self_of_dvd 3 h
        omega
      · left
        exact h
    have hqe : q + 2 = p := by omega
    have hL : lq q = q - 1 := by
      have hns : ¬ IsSquare (((q - 1 : ℕ) : ℕ) : ZMod q) := by
        rw [p296_neg q 1 (by omega), Nat.cast_one, ZMod.exists_sq_eq_neg_one_iff]
        omega
      have h9 := (p296_lq_spec q (q - 1) le_rfl (p296_B q (q - 1) (by omega) hns)).2
      omega
    omega
