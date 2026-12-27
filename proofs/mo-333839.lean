import OMAStatements.S_mo_333839

import Mathlib

/-!
# Primality of 4 p^n - 1 by a Dickson iteration (Lucas N + 1 test)

For an odd prime q take a commutative ring of characteristic q with an element s, s² = 2 (the quotient of
the polynomial ring over ZMod q by X² - 2), and put a = 3 + 2s, b = 3 - 2s, so ab = 1 and a + b = 6. The image
of T p i is a^(p^i) + b^(p^i), which vanishes iff a^(2 p^i) = -1. By Frobenius a^(q-1) = 1 or a^(q+1) = 1.
If N divides T p n and q is the least prime factor of N, then a^g = 1 for g = gcd(q ± 1, 4 p^n), g does not
divide 2 p^n, and g does not divide 4 p^(n-1) because T p (n-1) is coprime to N; so g = 4 p^n ≤ q + 1 and
q = N. Conversely a prime N is 3 mod 8, 2 is a non-residue, (1 + s)^(N+1) = -1 and (1 + s)² = a.
First part: for odd n the premise gives S(n-1)² ≡ 3, hence N divides S n and S(n-1) is coprime to N, and
the second part applies with p = 3 (T 3 = S); for even n the number N is a difference of squares and N does
not divide S n.
-/

namespace Mo333839Corrected
open OMA.S_mo_333839

-- MODULE 1: a commutative ring R of prime characteristic q > 2 with an element s, s^2 = 2
theorem p464_spow {R : Type*} [CommRing R] (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) (s : R) (hs : s ^ 2 = 2) :
    s ^ q = (2 : R) ^ (q / 2) * s := by
  have hodd : q = 2 * (q / 2) + 1 := by
    have h := Nat.Prime.eq_two_or_odd (Fact.out : q.Prime)
    omega
  have h1 : s ^ (2 * (q / 2) + 1) = (2 : R) ^ (q / 2) * s := by rw [pow_succ, pow_mul, hs]
  rw [← hodd] at h1
  exact h1

theorem p464_two_ne {R : Type*} [CommRing R] (q : ℕ) [Fact q.Prime] [CharP R q] (hq : q ≠ 2) : (-1 : R) ≠ 1 := by
  intro h
  have h2 : ((2 : ℕ) : R) = 0 := by
    push_cast
    linear_combination (-1 : R) * h
  have h3 : q ∣ 2 := (CharP.cast_eq_zero_iff R q 2).mp h2
  have h4 := Nat.le_of_dvd (by norm_num) h3
  have h5 := Nat.Prime.two_le (Fact.out : q.Prime)
  omega

theorem p464_zmod_two_ne (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) : (2 : ZMod q) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod q) = 0 := by
    push_cast
    exact h
  have h3 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
  have h4 := Nat.le_of_dvd (by norm_num) h3
  have h5 := Nat.Prime.two_le (Fact.out : q.Prime)
  omega

theorem p464_c (R : Type*) [CommRing R] (q : ℕ) [Fact q.Prime] [CharP R q] (hq : q ≠ 2) :
    (2 : R) ^ (q / 2) = 1 ∨ (2 : R) ^ (q / 2) = -1 := by
  rcases ZMod.pow_div_two_eq_neg_one_or_one q (p464_zmod_two_ne q hq) with h | h
  · left
    have h1 := congrArg (ZMod.castHom (dvd_refl q) R) h
    simpa only [map_pow, map_ofNat, map_one] using h1
  · right
    have h1 := congrArg (ZMod.castHom (dvd_refl q) R) h
    simpa only [map_pow, map_ofNat, map_neg, map_one] using h1

theorem p464_cneg (R : Type*) [CommRing R] (q : ℕ) [Fact q.Prime] [CharP R q] (hq : q ≠ 2) (hq8 : q % 8 = 3) :
    (2 : R) ^ (q / 2) = -1 := by
  have hns : ¬ IsSquare (2 : ZMod q) := by
    rw [ZMod.exists_sq_eq_two_iff hq]
    omega
  have h0 : (2 : ZMod q) ^ (q / 2) ≠ 1 := fun h => hns ((ZMod.euler_criterion q (p464_zmod_two_ne q hq)).mpr h)
  rcases ZMod.pow_div_two_eq_neg_one_or_one q (p464_zmod_two_ne q hq) with h | h
  · exact absurd h h0
  · have h1 := congrArg (ZMod.castHom (dvd_refl q) R) h
    simpa only [map_pow, map_ofNat, map_neg, map_one] using h1

theorem p464_natpow (R : Type*) [CommRing R] (q : ℕ) [Fact q.Prime] [CharP R q] (k : ℕ) : ((k : ℕ) : R) ^ q = k := by
  have h1 := congrArg (ZMod.castHom (dvd_refl q) R) (ZMod.pow_card (k : ZMod q))
  simpa only [map_pow, map_natCast] using h1

theorem p464_aq {R : Type*} [CommRing R] (q : ℕ) [Fact q.Prime] [CharP R q] (hq : q ≠ 2) (s : R) (hs : s ^ 2 = 2) :
    (3 + 2 * s) ^ q = 3 + 2 * ((2 : R) ^ (q / 2) * s) := by
  have h3 : (3 : R) ^ q = 3 := by exact_mod_cast p464_natpow R q 3
  have h2 : (2 : R) ^ q = 2 := by exact_mod_cast p464_natpow R q 2
  rw [add_pow_char, mul_pow, p464_spow q hq s hs, h3, h2]

theorem p464_ae {R : Type*} [CommRing R] (q : ℕ) [Fact q.Prime] [CharP R q] (hq : q ≠ 2) (s : R) (hs : s ^ 2 = 2) :
    ∃ e : ℕ, 0 < e ∧ e ≤ q + 1 ∧ (3 + 2 * s) ^ e = 1 := by
  have hab : (3 + 2 * s) * (3 - 2 * s) = 1 := by linear_combination (-4 : R) * hs
  have hq2 := Nat.Prime.two_le (Fact.out : q.Prime)
  have haq := p464_aq q hq s hs
  rcases p464_c R q hq with h | h
  · refine ⟨q - 1, by omega, by omega, ?_⟩
    rw [h, one_mul] at haq
    calc (3 + 2 * s) ^ (q - 1) = (3 + 2 * s) ^ (q - 1) * ((3 + 2 * s) * (3 - 2 * s)) := by rw [hab, mul_one]
      _ = (3 + 2 * s) ^ (q - 1 + 1) * (3 - 2 * s) := by rw [pow_succ, mul_assoc]
      _ = (3 + 2 * s) ^ q * (3 - 2 * s) := by rw [Nat.sub_add_cancel (by omega)]
      _ = 1 := by rw [haq, hab]
  · refine ⟨q + 1, by omega, le_refl _, ?_⟩
    rw [pow_succ, haq, h]
    linear_combination (-4 : R) * hs

theorem p464_half {R : Type*} [CommRing R] (q : ℕ) [Fact q.Prime] [CharP R q] (hq : q ≠ 2) (s : R) (hs : s ^ 2 = 2)
    (hc : (2 : R) ^ (q / 2) = -1) : (1 + s) ^ (q + 1) = -1 := by
  rw [pow_succ, add_pow_char, one_pow, p464_spow q hq s hs, hc]
  linear_combination (-1 : R) * hs

-- MODULE 2: the image of T in a ring with a * b = 1, a + b = 6; T 3 = S
theorem p464_Timg {R : Type*} [CommRing R] (a b : R) (hab : a * b = 1) (h6 : a + b = 6) (p i : ℕ) :
    ((OMA.S_mo_333839.T p i : ℤ) : R) = a ^ (p ^ i) + b ^ (p ^ i) := by
  induction i with
  | zero =>
    rw [OMA.S_mo_333839.T, pow_zero, pow_one, pow_one, h6, Int.cast_ofNat]
  | succ i ih =>
    have hxy : a ^ (p ^ i) * b ^ (p ^ i) = 1 := by rw [← mul_pow, hab, one_pow]
    have h := Polynomial.eval_intCast_map (Int.castRingHom R) (Polynomial.dickson 1 (1 : ℤ) p) (OMA.S_mo_333839.T p i)
    rw [Polynomial.map_dickson, map_one, ih, Polynomial.dickson_one_one_eval_add_inv _ _ hxy] at h
    rw [OMA.S_mo_333839.T, pow_succ, pow_mul, pow_mul, h]
    rfl

theorem p464_Tkey {R : Type*} [CommRing R] (a b : R) (hab : a * b = 1) (h6 : a + b = 6) (p i : ℕ) :
    a ^ (2 * p ^ i) + 1 = a ^ (p ^ i) * ((OMA.S_mo_333839.T p i : ℤ) : R) := by
  have hxy : a ^ (p ^ i) * b ^ (p ^ i) = 1 := by rw [← mul_pow, hab, one_pow]
  rw [p464_Timg a b hab h6, mul_add, hxy, two_mul, pow_add]

theorem p464_Tback {R : Type*} [CommRing R] (a b : R) (hab : a * b = 1) (h6 : a + b = 6) (p i : ℕ)
    (h : a ^ (2 * p ^ i) = -1) : ((OMA.S_mo_333839.T p i : ℤ) : R) = 0 := by
  have hxy : a ^ (p ^ i) * b ^ (p ^ i) = 1 := by rw [← mul_pow, hab, one_pow]
  have hk := p464_Tkey a b hab h6 p i
  rw [h, neg_add_cancel] at hk
  calc ((OMA.S_mo_333839.T p i : ℤ) : R) = b ^ (p ^ i) * (a ^ (p ^ i) * ((OMA.S_mo_333839.T p i : ℤ) : R)) := by
        rw [← mul_assoc, mul_comm (b ^ (p ^ i)), hxy, one_mul]
    _ = 0 := by rw [← hk, mul_zero]

theorem p464_T3 (i : ℕ) : OMA.S_mo_333839.T 3 i = OMA.S_mo_333839.S i := by
  induction i with
  | zero => rw [OMA.S_mo_333839.T, OMA.S_mo_333839.S]
  | succ i ih =>
    have hd : Polynomial.dickson 1 (1 : ℤ) 3 = Polynomial.X * (Polynomial.X * Polynomial.X - Polynomial.C 1 * 2)
        - Polynomial.C 1 * Polynomial.X := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, Polynomial.dickson_add_two, show (1 + 1 : ℕ) = 0 + 2 from rfl,
        Polynomial.dickson_add_two, zero_add, Polynomial.dickson_one, Polynomial.dickson_zero]
      norm_num
    rw [OMA.S_mo_333839.T, OMA.S_mo_333839.S, ih, hd]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]
    ring

-- MODULE 3: arithmetic lemma; both directions in the ring R
theorem p464_arith (p n g : ℕ) (hp : Nat.Prime p) (hn : 1 ≤ n) (h1 : g ∣ 4 * p ^ n) (h2 : ¬ g ∣ 2 * p ^ n)
    (h3 : ¬ g ∣ 4 * p ^ (n - 1)) : g = 4 * p ^ n := by
  obtain ⟨u, v, hu, hv, rfl⟩ := dvd_mul.mp h1
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show u ∣ 2 ^ 2 from hu)
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hv
  have hi2 : i = 2 := by
    by_contra hne
    have hi1 : i ≤ 1 := by omega
    have h21 : 2 ^ i ∣ 2 := by
      have h := pow_dvd_pow 2 hi1
      rw [pow_one] at h
      exact h
    exact h2 (Nat.mul_dvd_mul h21 (pow_dvd_pow p hj))
  have hjn : j = n := by
    by_contra hne
    exact h3 (Nat.mul_dvd_mul hu (pow_dvd_pow p (by omega)))
  rw [hi2, hjn]
  norm_num

theorem p464_oddpow {R : Type*} [CommRing R] (u : R) (m : ℕ) (h : u ^ 2 = 1) : u ^ (2 * m + 1) = u := by
  rw [pow_succ, pow_mul, h, one_pow, one_mul]

theorem p464_back {R : Type*} [CommRing R] (q : ℕ) [Fact q.Prime] [CharP R q] (hq : q ≠ 2) (s : R) (hs : s ^ 2 = 2)
    (p n : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) (hn : 1 ≤ n) (hT : ((OMA.S_mo_333839.T p n : ℤ) : R) = 0)
    (hT' : ((OMA.S_mo_333839.T p (n - 1) : ℤ) : R) ≠ 0) : 4 * p ^ n ≤ q + 1 := by
  have hab : (3 + 2 * s) * (3 - 2 * s) = 1 := by linear_combination (-4 : R) * hs
  have h6 : (3 + 2 * s) + (3 - 2 * s) = 6 := by ring
  have hm1 : (-1 : R) ≠ 1 := p464_two_ne q hq
  have h2n : (3 + 2 * s) ^ (2 * p ^ n) = -1 := by
    have hk := p464_Tkey _ _ hab h6 p n
    rw [hT, mul_zero] at hk
    exact eq_neg_of_add_eq_zero_left hk
  have h4n : (3 + 2 * s) ^ (4 * p ^ n) = 1 := by
    rw [show 4 * p ^ n = (2 * p ^ n) * 2 by ring, pow_mul, h2n]
    norm_num
  obtain ⟨e, he0, heq, he⟩ := p464_ae q hq s hs
  have hg : (3 + 2 * s) ^ (Nat.gcd e (4 * p ^ n)) = 1 := pow_gcd_eq_one.mpr ⟨he, h4n⟩
  have hgd : Nat.gcd e (4 * p ^ n) = 4 * p ^ n := by
    refine p464_arith p n _ hp hn (Nat.gcd_dvd_right _ _) ?_ ?_
    · rintro ⟨k, hk⟩
      rw [hk, pow_mul, hg, one_pow] at h2n
      exact hm1 h2n.symm
    · rintro ⟨k, hk⟩
      have hu2 : ((3 + 2 * s) ^ (2 * p ^ (n - 1))) ^ 2 = 1 := by
        rw [← pow_mul, show 2 * p ^ (n - 1) * 2 = 4 * p ^ (n - 1) by ring, hk, pow_mul, hg, one_pow]
      have hup : ((3 + 2 * s) ^ (2 * p ^ (n - 1))) ^ p = -1 := by
        rw [← pow_mul, mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
        exact h2n
      obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by have h := Nat.Prime.eq_two_or_odd hp; omega⟩
      have hodd := p464_oddpow ((3 + 2 * s) ^ (2 * p ^ (n - 1))) m hu2
      rw [← hm, hup] at hodd
      exact hT' (p464_Tback _ _ hab h6 p (n - 1) hodd.symm)
  have hle := Nat.le_of_dvd he0 (Nat.gcd_dvd_left e (4 * p ^ n))
  rw [hgd] at hle
  omega

theorem p464_fwd {R : Type*} [CommRing R] (q : ℕ) [Fact q.Prime] [CharP R q] (hq : q ≠ 2) (hq8 : q % 8 = 3)
    (s : R) (hs : s ^ 2 = 2) (p n : ℕ) (hqN : q + 1 = 4 * p ^ n) : ((OMA.S_mo_333839.T p n : ℤ) : R) = 0 := by
  have hab : (3 + 2 * s) * (3 - 2 * s) = 1 := by linear_combination (-4 : R) * hs
  have h6 : (3 + 2 * s) + (3 - 2 * s) = 6 := by ring
  have h := p464_half q hq s hs (p464_cneg R q hq hq8)
  apply p464_Tback _ _ hab h6 p n
  have ha : (3 + 2 * s) = (1 + s) ^ 2 := by linear_combination (-1 : R) * hs
  rw [ha, ← pow_mul, show 2 * (2 * p ^ n) = q + 1 by omega]
  exact h

-- MODULE 4: the ring exists; conjunct 2
theorem p464_ring (q : ℕ) [Fact q.Prime] : ∃ (R : Type) (_ : CommRing R) (_ : CharP R q) (s : R), s ^ 2 = 2 := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C 2 : Polynomial (ZMod q)).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num)]
    norm_num
  have := AdjoinRoot.nontrivial (Polynomial.X ^ 2 - Polynomial.C 2 : Polynomial (ZMod q)) hdeg
  refine ⟨AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C 2 : Polynomial (ZMod q)), inferInstance,
    charP_of_injective_algebraMap (algebraMap (ZMod q) _).injective q, AdjoinRoot.root _, ?_⟩
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C 2 : Polynomial (ZMod q))
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, map_ofNat] at h
  exact sub_eq_zero.mp h

theorem p464_c2 (p n : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) (hn : 1 ≤ n)
    (hco : IsCoprime (OMA.S_mo_333839.T p (n - 1)) (4 * (p : ℤ) ^ n - 1)) :
    ((4 * p ^ n - 1 : ℕ).Prime ↔ (4 * (p : ℤ) ^ n - 1) ∣ OMA.S_mo_333839.T p n) := by
  have hp3 : 3 ≤ p := by
    have h := Nat.Prime.two_le hp
    omega
  have hpn : 3 ≤ p ^ n := le_trans hp3 (Nat.le_self_pow (by omega) p)
  have hodd : p ^ n % 2 = 1 := Nat.odd_iff.mp (Odd.pow (Nat.Prime.odd_of_ne_two hp hp2))
  have hcast : ((4 * p ^ n - 1 : ℕ) : ℤ) = 4 * (p : ℤ) ^ n - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  constructor
  · intro hN
    have : Fact (4 * p ^ n - 1).Prime := ⟨hN⟩
    obtain ⟨R, iR, iC, s, hs⟩ := p464_ring (4 * p ^ n - 1)
    have h := p464_fwd (R := R) (4 * p ^ n - 1) (by omega) (by omega) s hs p n (by omega)
    rw [← hcast]
    exact (CharP.intCast_eq_zero_iff R (4 * p ^ n - 1) _).mp h
  · intro hd
    have hq : Nat.Prime (Nat.minFac (4 * p ^ n - 1)) := Nat.minFac_prime (by omega)
    have hqN : Nat.minFac (4 * p ^ n - 1) ∣ 4 * p ^ n - 1 := Nat.minFac_dvd _
    generalize Nat.minFac (4 * p ^ n - 1) = q at hq hqN
    have : Fact q.Prime := ⟨hq⟩
    have hq2 : q ≠ 2 := by
      rintro rfl
      omega
    obtain ⟨R, iR, iC, s, hs⟩ := p464_ring q
    have hqZ : (q : ℤ) ∣ 4 * (p : ℤ) ^ n - 1 := by
      rw [← hcast]
      exact Int.natCast_dvd_natCast.mpr hqN
    have hT : ((OMA.S_mo_333839.T p n : ℤ) : R) = 0 := (CharP.intCast_eq_zero_iff R q _).mpr (dvd_trans hqZ hd)
    have hT' : ((OMA.S_mo_333839.T p (n - 1) : ℤ) : R) ≠ 0 := by
      intro h0
      have h1 := (CharP.intCast_eq_zero_iff R q _).mp h0
      have hu : IsUnit (q : ℤ) := IsCoprime.isUnit_of_dvd' hco h1 hqZ
      have h2 := Int.isUnit_iff.mp hu
      have h3 := Nat.Prime.two_le hq
      omega
    have hle := p464_back q hq2 s hs p n hp hp2 hn hT hT'
    have hqle : q ≤ 4 * p ^ n - 1 := Nat.le_of_dvd (by omega) hqN
    have hqe : q = 4 * p ^ n - 1 := by omega
    rw [← hqe]
    exact hq

-- MODULE 5: conjunct 1
theorem p464_c1odd (j : ℕ)
    (hsq : (4 * 3 ^ (2 * j + 1) - 1 : ℤ) ∣ OMA.S_mo_333839.S (2 * j) ^ 2 - (2 * 3 ^ (j + 1)) ^ 2) :
    (4 * 3 ^ (2 * j + 1) - 1 : ℕ).Prime ∧ (4 * 3 ^ (2 * j + 1) - 1 : ℤ) ∣ OMA.S_mo_333839.S (2 * j + 1) := by
  obtain ⟨c, hc⟩ := hsq
  have hx : OMA.S_mo_333839.S (2 * j) ^ 2 - 3 = (4 * 3 ^ (2 * j + 1) - 1 : ℤ) * (c + 3) := by
    linear_combination hc
  have hdiv : (4 * 3 ^ (2 * j + 1) - 1 : ℤ) ∣ OMA.S_mo_333839.S (2 * j + 1) := by
    refine ⟨OMA.S_mo_333839.S (2 * j) * (c + 3), ?_⟩
    rw [OMA.S_mo_333839.S]
    linear_combination OMA.S_mo_333839.S (2 * j) * hx
  refine ⟨?_, hdiv⟩
  have hco : IsCoprime (OMA.S_mo_333839.T 3 (2 * j + 1 - 1)) (4 * ((3 : ℕ) : ℤ) ^ (2 * j + 1) - 1) := by
    rw [Nat.add_sub_cancel, p464_T3, Nat.cast_ofNat]
    refine ⟨OMA.S_mo_333839.S (2 * j) * (4 * 3 ^ (2 * j)), -(c + 3) * (4 * 3 ^ (2 * j)) - 1, ?_⟩
    linear_combination (4 * 3 ^ (2 * j) : ℤ) * hx
  have h := p464_c2 3 (2 * j + 1) Nat.prime_three (by norm_num) (by omega) hco
  rw [p464_T3, Nat.cast_ofNat] at h
  exact h.mpr hdiv

theorem p464_c1even (j : ℕ)
    (h : (4 * 3 ^ (2 * j + 1 + 1) - 1 : ℤ) ∣ 2 * 3 ^ (j + 1) - OMA.S_mo_333839.S (2 * j + 1) ∨
      (4 * 3 ^ (2 * j + 1 + 1) - 1 : ℤ) ∣ 2 * 3 ^ (j + 1) + OMA.S_mo_333839.S (2 * j + 1)) :
    ¬ (4 * 3 ^ (2 * j + 1 + 1) - 1 : ℕ).Prime ∧ ¬ (4 * 3 ^ (2 * j + 1 + 1) - 1 : ℤ) ∣ OMA.S_mo_333839.S (2 * j + 1 + 1) := by
  have hw : 3 ≤ 3 ^ (j + 1) := Nat.le_self_pow (by omega) 3
  constructor
  · obtain ⟨v, hv⟩ : ∃ v, 3 ^ (j + 1) = v + 1 := ⟨3 ^ (j + 1) - 1, by omega⟩
    have e1 : 4 * 3 ^ (2 * j + 1 + 1) = (2 * v + 1) * (2 * v + 3) + 1 := by
      rw [show 2 * j + 1 + 1 = (j + 1) + (j + 1) by ring, pow_add, hv]
      ring
    rw [e1, Nat.add_sub_cancel]
    exact Nat.not_prime_mul (by omega) (by omega)
  · intro hd
    have hwz : (3 : ℤ) ≤ 3 ^ (j + 1) := by exact_mod_cast hw
    have e2 : (4 * 3 ^ (2 * j + 1 + 1) - 1 : ℤ) = 4 * (3 ^ (j + 1)) ^ 2 - 1 := by ring
    rw [e2] at h hd
    rw [OMA.S_mo_333839.S] at hd
    have key : (4 * (3 ^ (j + 1)) ^ 2 - 1 : ℤ) ∣ 4 * 3 ^ (j + 1) := by
      obtain ⟨d, hd⟩ := hd
      rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
      · refine ⟨OMA.S_mo_333839.S (2 * j + 1) * (1 - 4 * 3 ^ (j + 1) * c + (4 * (3 ^ (j + 1)) ^ 2 - 1) * c ^ 2) - d + 2 * c, ?_⟩
        linear_combination (2 - OMA.S_mo_333839.S (2 * j + 1) * (OMA.S_mo_333839.S (2 * j + 1) + 2 * 3 ^ (j + 1)
          - (4 * (3 ^ (j + 1)) ^ 2 - 1) * c)) * hc - hd
      · refine ⟨-OMA.S_mo_333839.S (2 * j + 1) * (1 - 4 * 3 ^ (j + 1) * c + (4 * (3 ^ (j + 1)) ^ 2 - 1) * c ^ 2) + d + 2 * c, ?_⟩
        linear_combination (2 + OMA.S_mo_333839.S (2 * j + 1) * (2 * 3 ^ (j + 1) - OMA.S_mo_333839.S (2 * j + 1)
          - (4 * (3 ^ (j + 1)) ^ 2 - 1) * c)) * hc + hd
    have hle := Int.le_of_dvd (by positivity) key
    nlinarith
theorem p464_c1 (n : ℕ) (hn : 1 ≤ n)
    (h : OMA.S_mo_333839.S (n - 1) ≡ 2 * 3 ^ ((n + 1) / 2) [ZMOD 4 * 3 ^ n - 1] ∨
      OMA.S_mo_333839.S (n - 1) ≡ -(2 * 3 ^ ((n + 1) / 2)) [ZMOD 4 * 3 ^ n - 1]) :
    ((4 * 3 ^ n - 1 : ℕ).Prime ↔ (4 * 3 ^ n - 1 : ℤ) ∣ OMA.S_mo_333839.S n) := by
  have h' : (4 * 3 ^ n - 1 : ℤ) ∣ 2 * 3 ^ ((n + 1) / 2) - OMA.S_mo_333839.S (n - 1) ∨
      (4 * 3 ^ n - 1 : ℤ) ∣ 2 * 3 ^ ((n + 1) / 2) + OMA.S_mo_333839.S (n - 1) := by
    rcases h with h | h
    · exact Or.inl (Int.modEq_iff_dvd.mp h)
    · right
      have h1 := Int.modEq_iff_dvd.mp h
      rw [show -(2 * 3 ^ ((n + 1) / 2)) - OMA.S_mo_333839.S (n - 1)
        = -(2 * 3 ^ ((n + 1) / 2) + OMA.S_mo_333839.S (n - 1)) by ring, dvd_neg] at h1
      exact h1
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h'
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega] at h'
    have hsq : (4 * 3 ^ (2 * j + 1) - 1 : ℤ) ∣ OMA.S_mo_333839.S (2 * j) ^ 2 - (2 * 3 ^ (j + 1)) ^ 2 := by
      rcases h' with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact ⟨-c * (2 * 3 ^ (j + 1) + OMA.S_mo_333839.S (2 * j)),
          by linear_combination (-(2 * 3 ^ (j + 1) + OMA.S_mo_333839.S (2 * j))) * hc⟩
      · exact ⟨c * (OMA.S_mo_333839.S (2 * j) - 2 * 3 ^ (j + 1)),
          by linear_combination (OMA.S_mo_333839.S (2 * j) - 2 * 3 ^ (j + 1)) * hc⟩
    obtain ⟨h1, h2⟩ := p464_c1odd j hsq
    exact ⟨fun _ => h2, fun _ => h1⟩
  · rw [show (2 * j + 1 + 1 + 1) / 2 = j + 1 by omega] at h'
    obtain ⟨h1, h2⟩ := p464_c1even j h'
    exact ⟨fun hp => absurd hp h1, fun hd => absurd hd h2⟩

end Mo333839Corrected

open OMA.S_mo_333839 Mo333839Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_333839.main := by
  exact ⟨p464_c1, p464_c2⟩
