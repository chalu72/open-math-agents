import OMAStatements.S_oeis_a360116

import Mathlib

/-!
# A360116: both conjectured formulas

Both counts are numbers of c < n with n | (c^e + 1)·c, where v2(e) = v2(n−1) (e = n − 1, resp. e = 2^v2(n−1)). If an odd prime
p has v2(p−1) ≤ v2(e), then p never divides c^e + 1. If v2(e) < v2(p−1), then −1 is an e-th power modulo every power of p.
Condition true: for odd n the only solution is 0; an even n must be a power of 2, with solutions 0 and n − 1. Condition
false: the Chinese remainder theorem gives a non-zero solution c, and a third one (n − c for odd n, n − 1 for even n).
-/

namespace OeisA360116Corrected
open OMA.S_oeis_a360116

-- MODULE 1: no solution of c^e = -1 modulo an odd prime p with v2(p-1) <= v2(e)
theorem p514_noroot (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (e c : ℕ) (he : e ≠ 0)
    (hv : padicValNat 2 (p - 1) ≤ padicValNat 2 e) : ¬ p ∣ c ^ e + 1 := by
  intro h
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le (Ne.symm hp2)⟩
  have h1 : (c : ZMod p) ^ e = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (c ^ e + 1) p).2 h
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hc0 : (c : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow he] at h1
    exact one_ne_zero (neg_eq_zero.mp h1.symm)
  have h2 : (c : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hc0
  have hp1 : p - 1 ≠ 0 := by
    have := hp.two_le
    omega
  have hnd : ¬ 2 ^ (padicValNat 2 (p - 1) + 1) ∣ p - 1 := pow_succ_padicValNat_not_dvd hp1
  have hd1 : 2 ^ padicValNat 2 (p - 1) ∣ p - 1 := pow_padicValNat_dvd
  have hd2 : 2 ^ padicValNat 2 (p - 1) ∣ e := (pow_dvd_pow 2 hv).trans pow_padicValNat_dvd
  obtain ⟨t, ht⟩ : ∃ t, t = padicValNat 2 (p - 1) := ⟨_, rfl⟩
  rw [← ht] at hnd hd1 hd2
  obtain ⟨q, hq⟩ := hd1
  obtain ⟨r, hr⟩ := hd2
  have hqodd : Odd q := by
    rw [← Nat.not_even_iff_odd]
    intro hq2
    obtain ⟨s, hs⟩ := hq2.two_dvd
    apply hnd
    exact ⟨s, by rw [hq, hs, pow_succ]; ring⟩
  have key : (c : ZMod p) ^ (e * q) = 1 := by
    have hx : e * q = (p - 1) * r := by rw [hq, hr]; ring
    rw [hx, pow_mul, h2, one_pow]
  have key2 : (c : ZMod p) ^ (e * q) = -1 := by
    rw [pow_mul, h1, hqodd.neg_one_pow]
  exact ZMod.neg_one_ne_one (key2.symm.trans key)

-- MODULE 2: a root of y^(2^v) = -1 modulo a prime p with 2^(v+1) | p - 1
theorem p514_root (p : ℕ) (hp : p.Prime) (v : ℕ) (h : 2 ^ (v + 1) ∣ p - 1) :
    ∃ y : ℕ, p ∣ y ^ (2 ^ v) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := h
  obtain ⟨w, hw⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have ho : orderOf w = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hw]
    exact (@Nat.card_eq_fintype_card (ZMod p)ˣ _).trans (ZMod.card_units p)
  have hp1 : 0 < p - 1 := by
    have := hp.two_le
    omega
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, mul_zero] at hk
      omega
    · exact h0
  have hpos : 0 < 2 ^ v * k := Nat.mul_pos (pow_pos (by decide) v) hk0
  have hdbl : 2 ^ v * k * 2 = p - 1 := by rw [hk, pow_succ]; ring
  have hz1 : w ^ (2 ^ v * k) ≠ 1 := by
    apply pow_ne_one_of_lt_orderOf hpos.ne'
    rw [ho]
    omega
  have hz2 : (w ^ (2 ^ v * k)) ^ 2 = 1 := by
    rw [← pow_mul, hdbl, ← ho, pow_orderOf_eq_one]
  have hz1' : ((w ^ (2 ^ v * k) : (ZMod p)ˣ) : ZMod p) ≠ 1 := fun h => hz1 (Units.ext h)
  have hz2' : ((w ^ (2 ^ v * k) : (ZMod p)ˣ) : ZMod p) * ((w ^ (2 ^ v * k) : (ZMod p)ˣ) : ZMod p) = 1 := by
    rw [← Units.val_mul, ← sq, hz2, Units.val_one]
  have hz : ((w ^ (2 ^ v * k) : (ZMod p)ˣ) : ZMod p) = -1 := by
    rcases mul_self_eq_one_iff.1 hz2' with h1 | h1
    · exact absurd h1 hz1'
    · exact h1
  refine ⟨((w ^ k : (ZMod p)ˣ) : ZMod p).val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one, ZMod.natCast_zmod_val,
    ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm k, hz, neg_add_cancel]

-- MODULE 3: a root of x^e = -1 modulo p^g when v2(e) < v2(p-1)
theorem p514_lift (p : ℕ) (hp : p.Prime) (e : ℕ) (he : e ≠ 0)
    (hv : padicValNat 2 e < padicValNat 2 (p - 1)) (g : ℕ) : ∃ x : ℕ, p ^ g ∣ x ^ e + 1 := by
  have hd : 2 ^ (padicValNat 2 e + 1) ∣ p - 1 := (pow_dvd_pow 2 (Nat.succ_le_of_lt hv)).trans pow_padicValNat_dvd
  have hpodd : Odd p := by
    obtain ⟨j, hj⟩ := (dvd_pow_self 2 (Nat.succ_ne_zero (padicValNat 2 e))).trans hd
    have := hp.two_le
    exact ⟨j, by omega⟩
  obtain ⟨y, hy⟩ := p514_root p hp _ hd
  have he2 : 2 ^ padicValNat 2 e ∣ e := pow_padicValNat_dvd
  have hne : ¬ 2 ^ (padicValNat 2 e + 1) ∣ e := pow_succ_padicValNat_not_dvd he
  obtain ⟨v, hv'⟩ : ∃ v, v = padicValNat 2 e := ⟨_, rfl⟩
  rw [← hv'] at he2 hne hy
  obtain ⟨o, ho⟩ := he2
  have hoodd : Odd o := by
    rw [← Nat.not_even_iff_odd]
    intro ho2
    obtain ⟨s, hs⟩ := ho2.two_dvd
    apply hne
    exact ⟨s, by rw [ho, hs, pow_succ]; ring⟩
  cases g with
  | zero => exact ⟨0, by rw [pow_zero]; exact one_dvd _⟩
  | succ k =>
    refine ⟨y ^ (p ^ k), ?_⟩
    have hz : ((p : ℕ) : ℤ) ∣ ((y : ℤ) ^ (2 ^ v)) - (-1) := by
      rw [sub_neg_eq_add]
      exact_mod_cast hy
    have hl := dvd_sub_pow_of_dvd_sub hz k
    rw [(hpodd.pow).neg_one_pow, sub_neg_eq_add] at hl
    have hl' : p ^ (k + 1) ∣ (y ^ (p ^ k)) ^ (2 ^ v) + 1 := by
      have hsw : (y ^ (p ^ k)) ^ (2 ^ v) = (y ^ (2 ^ v)) ^ (p ^ k) := by rw [← pow_mul, ← pow_mul, mul_comm]
      rw [hsw]
      exact_mod_cast hl
    have hdv : (y ^ (p ^ k)) ^ (2 ^ v) + 1 ∣ ((y ^ (p ^ k)) ^ (2 ^ v)) ^ o + 1 ^ o :=
      Odd.nat_add_dvd_pow_add_pow _ _ hoodd
    have hexp : (y ^ (p ^ k)) ^ e = ((y ^ (p ^ k)) ^ (2 ^ v)) ^ o := by rw [← pow_mul (y ^ (p ^ k)), ← ho]
    rw [one_pow, ← hexp] at hdv
    exact hl'.trans hdv

-- MODULE 4: n odd, every prime factor p of n has v2(p-1) <= v2(e): the only solution is 0
theorem p514_only0 (n e c : ℕ) (hn : Odd n) (he : e ≠ 0)
    (hC : ∀ p ∈ n.primeFactors, padicValNat 2 (p - 1) ≤ padicValNat 2 e) (hc : c < n)
    (h : n ∣ c ^ (1 + e) + c) : c = 0 := by
  have hfac : c ^ (1 + e) + c = (c ^ e + 1) * c := by ring
  rw [hfac] at h
  have hcop : Nat.Coprime n (c ^ e + 1) := by
    apply Nat.coprime_of_dvd
    intro p hp hpn hpc
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hn.not_two_dvd_nat hpn
    exact p514_noroot p hp hp2 e c he (hC p (Nat.mem_primeFactors.2 ⟨hp, hpn, hn.pos.ne'⟩)) hpc
  exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left h) hc

-- MODULE 5: modulo 2^k with e odd the only solutions are 0 and 2^k - 1
theorem p514_pow2 (k e c : ℕ) (he : Odd e) (hc : c < 2 ^ k) (h : 2 ^ k ∣ c ^ (1 + e) + c) :
    c = 0 ∨ c + 1 = 2 ^ k := by
  have hfac : c ^ (1 + e) + c = (c ^ e + 1) * c := by ring
  rw [hfac] at h
  rcases Nat.even_or_odd c with hce | hco
  · left
    have hodd : Odd (c ^ e + 1) := (hce.pow_of_ne_zero he.pos.ne').add_one
    have hcop : Nat.Coprime (2 ^ k) (c ^ e + 1) := Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hodd)
    exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left h) hc
  · right
    have hcop : Nat.Coprime (2 ^ k) c := Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hco)
    have h1 : 2 ^ k ∣ c ^ e + 1 := hcop.dvd_of_dvd_mul_right h
    have h2 : (2 : ℤ) ^ k ∣ (c : ℤ) ^ e - (-1) ^ e := by
      rw [he.neg_one_pow, sub_neg_eq_add]
      exact_mod_cast h1
    have hxy : (2 : ℤ) ∣ (c : ℤ) - (-1) := by
      rw [sub_neg_eq_add]
      exact_mod_cast hco.add_one.two_dvd
    have hx : ¬ (2 : ℤ) ∣ (c : ℤ) := by exact_mod_cast hco.not_two_dvd_nat
    have hn : ¬ (2 : ℤ) ∣ ((e : ℕ) : ℤ) := by exact_mod_cast he.not_two_dvd_nat
    have hm := emultiplicity_pow_sub_pow_of_prime Int.prime_two hxy hx hn
    have h3 : (2 : ℤ) ^ k ∣ (c : ℤ) - (-1) := by
      rw [pow_dvd_iff_le_emultiplicity] at h2 ⊢
      rw [← hm]
      exact h2
    rw [sub_neg_eq_add] at h3
    have h4 : 2 ^ k ∣ c + 1 := by exact_mod_cast h3
    have h5 := Nat.le_of_dvd (Nat.succ_pos c) h4
    omega

-- MODULE 6: a prime factor p of n with v2(e) < v2(p-1) gives three solutions
theorem p514_three (n e p : ℕ) (hn : 2 ≤ n) (he : e ≠ 0) (hp : p.Prime) (hpn : p ∣ n)
    (hv : padicValNat 2 e < padicValNat 2 (p - 1)) (ho : Odd n → Even e) (hev : Even n → Odd e)
    (s : Finset ℕ) (hs : ∀ c : ℕ, c ∈ s ↔ c < n ∧ n ∣ c ^ (1 + e) + c) : 3 ≤ s.card := by
  have hfac : ∀ c : ℕ, c ^ (1 + e) + c = (c ^ e + 1) * c := fun c => by ring
  have hp2 : p ≠ 2 := by
    rintro rfl
    rw [show (2 : ℕ) - 1 = 1 from rfl, padicValNat_one_right] at hv
    exact Nat.not_lt_zero _ hv
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨g, m, hpm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.ne_one
  have hg : g ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hnm
    rw [hnm] at hpn
    exact hpm hpn
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hnm
    omega
  have hco : Nat.Coprime (p ^ g) m := Nat.Coprime.pow_left g ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)
  obtain ⟨x, hx⟩ := p514_lift p hp e he hv g
  have hcm := (Nat.chineseRemainder hco x 0).2
  have hlt := Nat.chineseRemainder_lt_mul hco x 0 (pow_ne_zero g hp.ne_zero) hm0
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ, c = (Nat.chineseRemainder hco x 0 : ℕ) := ⟨_, rfl⟩
  rw [← hcdef] at hcm hlt
  obtain ⟨hc1, hc2⟩ := hcm
  rw [← hnm] at hlt
  have hpg : p ^ g ∣ c ^ e + 1 := by
    have h1 : c ^ e + 1 ≡ x ^ e + 1 [MOD p ^ g] := Nat.ModEq.add_right 1 (hc1.pow e)
    exact Nat.modEq_zero_iff_dvd.1 (h1.trans (Nat.modEq_zero_iff_dvd.2 hx))
  have hmc : m ∣ c := Nat.modEq_zero_iff_dvd.1 hc2
  have hcF : n ∣ c ^ (1 + e) + c := by
    rw [hfac, hnm]
    exact Nat.mul_dvd_mul hpg hmc
  have hpc : p ∣ c ^ e + 1 := (dvd_pow_self p hg).trans hpg
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow he, zero_add] at hpc
    exact hp.ne_one (Nat.dvd_one.1 hpc)
  have h0F : n ∣ 0 ^ (1 + e) + 0 := by
    rw [hfac, mul_zero]
    exact dvd_zero n
  apply Nat.succ_le_of_lt
  rw [Finset.two_lt_card]
  rcases Nat.even_or_odd n with hne | hno
  · have hoe := hev hne
    have hdF : n ∣ (n - 1) ^ (1 + e) + (n - 1) := by
      rw [hfac]
      apply Dvd.dvd.mul_right
      have h1 := Odd.nat_add_dvd_pow_add_pow (n - 1) 1 hoe
      rw [one_pow, Nat.sub_add_cancel (by omega : 1 ≤ n)] at h1
      exact h1
    have hdc : c ≠ n - 1 := by
      intro hcd
      have hm1 : m ∣ n - 1 := hcd ▸ hmc
      have hmn : m ∣ n := ⟨p ^ g, by rw [hnm]; ring⟩
      have hd1 := Nat.dvd_sub hmn hm1
      rw [show n - (n - 1) = 1 by omega] at hd1
      rw [Nat.dvd_one.1 hd1, mul_one] at hnm
      have hodd : Odd n := by
        rw [hnm]
        exact hpodd.pow
      exact (Nat.not_even_iff_odd.2 hodd) hne
    exact ⟨0, (hs 0).2 ⟨by omega, h0F⟩, c, (hs c).2 ⟨hlt, hcF⟩, n - 1, (hs (n - 1)).2 ⟨by omega, hdF⟩,
      fun h => hc0 h.symm, by omega, hdc⟩
  · have hee := ho hno
    have hdF : n ∣ (n - c) ^ (1 + e) + (n - c) := by
      rw [← ZMod.natCast_eq_zero_iff] at hcF ⊢
      rw [Nat.cast_add, Nat.cast_pow] at hcF ⊢
      rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, Odd.neg_pow hee.one_add, ← neg_add, hcF, neg_zero]
    obtain ⟨j, hj⟩ := hno
    exact ⟨0, (hs 0).2 ⟨by omega, h0F⟩, c, (hs c).2 ⟨hlt, hcF⟩, n - c, (hs (n - c)).2 ⟨by omega, hdF⟩,
      fun h => hc0 h.symm, by omega, by omega⟩

-- MODULE 7: the key equivalence for any exponent 1 + e with v2(e) = v2(n-1)
theorem p514_key (n e : ℕ) (hn : 2 ≤ n) (he : e ≠ 0) (hv : padicValNat 2 e = padicValNat 2 (n - 1))
    (s : Finset ℕ) (hs : ∀ c : ℕ, c ∈ s ↔ c < n ∧ n ∣ c ^ (1 + e) + c) :
    (∀ p ∈ n.primeFactors, padicValNat 2 (p - 1) ≤ padicValNat 2 (n - 1)) ↔ s.card ≤ 2 := by
  have hodd_e : Odd n → Even e := by
    intro hno
    obtain ⟨j, hj⟩ := hno
    have h1 : 1 ≤ padicValNat 2 (n - 1) := one_le_padicValNat_of_dvd (by omega) ⟨j, by omega⟩
    rw [← hv] at h1
    exact even_iff_two_dvd.2 (dvd_of_one_le_padicValNat h1)
  have heven_e : Even n → Odd e := by
    intro hne
    obtain ⟨j, hj⟩ := hne
    have h0 : padicValNat 2 (n - 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    rw [← hv] at h0
    rcases padicValNat.eq_zero_iff.1 h0 with h3 | h3 | h3
    · omega
    · exact absurd h3 he
    · rw [← Nat.not_even_iff_odd]
      exact fun h => h3 h.two_dvd
  constructor
  · intro hC
    rcases Nat.even_or_odd n with hne | hno
    · have hv0 : padicValNat 2 (n - 1) = 0 := by
        obtain ⟨j, hj⟩ := hne
        exact padicValNat.eq_zero_of_not_dvd (by omega)
      have hall : ∀ {d : ℕ}, d.Prime → d ∣ n → d = 2 := by
        intro d hd hdn
        have h1 := hC d (Nat.mem_primeFactors.2 ⟨hd, hdn, by omega⟩)
        rw [hv0] at h1
        have h2 : padicValNat 2 (d - 1) = 0 := Nat.le_zero.1 h1
        have hd2 := hd.two_le
        rcases padicValNat.eq_zero_iff.1 h2 with h3 | h3 | h3
        · omega
        · omega
        · rcases hd.eq_two_or_odd with h4 | h4
          · exact h4
          · exact absurd (by omega : 2 ∣ d - 1) h3
      obtain ⟨k, hk⟩ : ∃ k, n = 2 ^ k := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega : n ≠ 0) hall⟩
      have hsub : s ⊆ {0, n - 1} := by
        intro c hc
        obtain ⟨hc1, hc2⟩ := (hs c).1 hc
        have hc1' : c < 2 ^ k := hk ▸ hc1
        have hc2' : 2 ^ k ∣ c ^ (1 + e) + c := hk ▸ hc2
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases p514_pow2 k e c (heven_e hne) hc1' hc2' with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have hsub : s ⊆ {0} := by
        intro c hc
        obtain ⟨hc1, hc2⟩ := (hs c).1 hc
        rw [Finset.mem_singleton]
        exact p514_only0 n e c hno he (fun p hp => by rw [hv]; exact hC p hp) hc1 hc2
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton]; exact one_le_two)
  · intro hcard
    by_contra hC
    obtain ⟨p, hC1⟩ := not_forall.1 hC
    obtain ⟨hp, hC2⟩ := Classical.not_imp.1 hC1
    have hlt := Nat.lt_of_not_le hC2
    have hpr := Nat.mem_primeFactors.1 hp
    have h3 := p514_three n e p hn he hpr.1 hpr.2.1 (by rw [hv]; exact hlt) hodd_e heven_e s hs
    omega

end OeisA360116Corrected

open OMA.S_oeis_a360116 OeisA360116Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a360116.main := by
  constructor
  · intro n hn
    have h1 : 1 + (n - 1) = n := by omega
    have hk := p514_key n (n - 1) hn (by omega) rfl ((Finset.range n).filter (fun c => n ∣ c ^ n + c))
      (fun c => by rw [Finset.mem_filter, Finset.mem_range, h1])
    unfold OMA.S_oeis_a360116.a OMA.S_oeis_a360116.a333570
    by_cases hC : ∀ p ∈ n.primeFactors, padicValNat 2 (p - 1) ≤ padicValNat 2 (n - 1)
    · rw [if_pos hC, if_pos (hk.1 hC)]
    · rw [if_neg hC, if_neg (fun h => hC (hk.2 h))]
  · intro n hn
    have hk := p514_key n (2 ^ padicValNat 2 (n - 1)) hn (pow_ne_zero _ (by decide))
      (@padicValNat.prime_pow 2 Nat.fact_prime_two (padicValNat 2 (n - 1)))
      ((Finset.range n).filter (fun m => n ∣ m ^ (1 + 2 ^ padicValNat 2 (n - 1)) + m))
      (fun c => by rw [Finset.mem_filter, Finset.mem_range])
    unfold OMA.S_oeis_a360116.a OMA.S_oeis_a360116.a360112
    by_cases hC : ∀ p ∈ n.primeFactors, padicValNat 2 (p - 1) ≤ padicValNat 2 (n - 1)
    · rw [if_pos hC, if_pos (hk.1 hC)]
    · rw [if_neg hC, if_neg (fun h => hC (hk.2 h))]
