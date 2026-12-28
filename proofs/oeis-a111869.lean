import OMAStatements.S_oeis_a111869

import Mathlib

/-!
# A111869: Conjectures 1, 2 and 3

By Kummer's theorem v_p(C(2m,m)) is the number of positions i ≥ 1 with p^i ≤ 2(m mod p^i) (carries). For k = n² − 1 every
position up to the exponent of p in n² carries, so the set defining a(n) is non-empty. If 2m < q^N then no position ≥ N
carries, so q^N ∤ C(2m,m); hence q^(2e) ≤ 2a(n), and equality would force q = 2 and an even m, which loses the carry at
position 1. For an odd prime p the number (p²+1)/2 carries at positions 1 and 2. In base 2, carries at all positions
1..N force m ≡ −1 mod 2^N, which gives a(2^k) = 4^k − 1.
-/

namespace OeisA111869Corrected
open OMA.S_oeis_a111869

theorem p512_val (p m b : ℕ) (hp : p.Prime) (hb : Nat.log p (2 * m) < b) :
    padicValNat p ((2 * m).choose m) =
      ((Finset.Ico 1 b).filter (fun i => p ^ i ≤ 2 * (m % p ^ i))).card := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : 2 * m = m + m := two_mul m
  rw [h2] at hb ⊢
  rw [padicValNat_choose' hb]
  congr 1
  apply Finset.filter_congr
  intro i _
  rw [two_mul]

theorem p512_dvd (p m N : ℕ) (hp : p.Prime)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ N → p ^ i ≤ 2 * (m % p ^ i)) : p ^ N ∣ (2 * m).choose m := by
  have : Fact p.Prime := ⟨hp⟩
  have hc : (2 * m).choose m ≠ 0 := Nat.choose_ne_zero (by omega)
  rw [padicValNat_dvd_iff_le hc, p512_val p m (N + 1 + Nat.log p (2 * m)) hp (by omega)]
  have hsub : Finset.Ico 1 (N + 1) ⊆
      (Finset.Ico 1 (N + 1 + Nat.log p (2 * m))).filter (fun i => p ^ i ≤ 2 * (m % p ^ i)) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hi.1, by omega⟩, h i hi.1 (by omega)⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hcard
  omega

theorem p512_ndvd (p m N : ℕ) (hp : p.Prime) (T : Finset ℕ) (hT : T.card < N)
    (h : ∀ i : ℕ, 1 ≤ i → p ^ i ≤ 2 * (m % p ^ i) → i ∈ T) : ¬ p ^ N ∣ (2 * m).choose m := by
  have : Fact p.Prime := ⟨hp⟩
  have hc : (2 * m).choose m ≠ 0 := Nat.choose_ne_zero (by omega)
  rw [padicValNat_dvd_iff_le hc, p512_val p m (Nat.log p (2 * m) + 1) hp (by omega)]
  have hsub : (Finset.Ico 1 (Nat.log p (2 * m) + 1)).filter
      (fun i => p ^ i ≤ 2 * (m % p ^ i)) ⊆ T := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_Ico] at hi
    exact h i hi.1.1 hi.2
  have hcard := Finset.card_le_card hsub
  omega

theorem p512_ex (n : ℕ) (hn : 2 ≤ n) : n ^ 2 ∣ (2 * (n ^ 2 - 1)).choose (n ^ 2 - 1) := by
  have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have hc : (2 * (n ^ 2 - 1)).choose (n ^ 2 - 1) ≠ 0 := Nat.choose_ne_zero (by omega)
  rw [← Nat.factorization_prime_le_iff_dvd hn2 hc]
  intro p hp
  rw [← hp.pow_dvd_iff_le_factorization hc]
  apply p512_dvd p _ _ hp
  intro i hi1 hi2
  have hd : p ^ i ∣ n ^ 2 := dvd_trans (pow_dvd_pow p hi2) (Nat.ordProj_dvd (n ^ 2) p)
  obtain ⟨c, hcq⟩ := hd
  have hpi : 2 ≤ p ^ i :=
    le_trans hp.two_le (le_trans (le_of_eq (pow_one p).symm) (Nat.pow_le_pow_right hp.pos hi1))
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hcq
    exact hn2 hcq
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  have e : n ^ 2 - 1 = (p ^ i - 1) + p ^ i * d := by
    rw [hcq, mul_add, mul_one]
    omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

theorem p512_mem (n : ℕ) (hn : n ≠ 0) : 1 ≤ a n ∧ n ^ 2 ∣ (2 * a n).choose (a n) := by
  have hne : {k : ℕ | 1 ≤ k ∧ n ^ 2 ∣ (2 * k).choose k}.Nonempty := by
    rcases Nat.lt_or_ge n 2 with h | h
    · have h1 : n = 1 := by omega
      subst h1
      refine ⟨1, le_refl 1, ?_⟩
      rw [one_pow]
      exact one_dvd _
    · have h4 : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left h 2
      exact ⟨n ^ 2 - 1, by omega, p512_ex n h⟩
  exact Nat.sInf_mem hne

theorem p512_small (q m N : ℕ) (hq : q.Prime) (hN : 1 ≤ N) (h : 2 * m < q ^ N) :
    ¬ q ^ N ∣ (2 * m).choose m := by
  apply p512_ndvd q m N hq (Finset.Ico 1 N) (by rw [Nat.card_Ico]; omega)
  intro i hi hc
  rw [Finset.mem_Ico]
  refine ⟨hi, ?_⟩
  by_contra hge
  have h3 : q ^ N ≤ q ^ i := Nat.pow_le_pow_right hq.pos (by omega)
  have h4 : m % q ^ i ≤ m := Nat.mod_le m _
  omega

theorem p512_c2 (n q : ℕ) (hn : n ≠ 0) (hq : q.Prime) (hqn : q ∣ n) :
    q ^ (2 * n.factorization q) + 1 ≤ 2 * a n := by
  obtain ⟨h1, hdv⟩ := p512_mem n hn
  have he : 1 ≤ n.factorization q := hq.factorization_pos_of_dvd hn hqn
  have hd : q ^ (2 * n.factorization q) ∣ (2 * a n).choose (a n) := by
    refine dvd_trans ?_ hdv
    rw [mul_comm 2, pow_mul]
    exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd n q) 2
  generalize a n = m at h1 hd ⊢
  generalize n.factorization q = e at he hd ⊢
  by_contra hlt
  have hle : 2 * m ≤ q ^ (2 * e) := by omega
  rcases Nat.lt_or_ge (2 * m) (q ^ (2 * e)) with hs | hs
  · exact p512_small q m (2 * e) hq (by omega) hs hd
  · have heq : q ^ (2 * e) = 2 * m := le_antisymm hs hle
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    have hq2 : q = 2 := by
      have h2 : 2 ∣ q ^ (2 * (f + 1)) := ⟨m, heq⟩
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.prime_two.dvd_of_dvd_pow h2)).symm
    subst hq2
    have hm : m = 2 * 2 ^ (2 * f) := by
      have h3 : 2 ^ (2 * (f + 1)) = 2 * (2 * 2 ^ (2 * f)) := by
        rw [show 2 * (f + 1) = 2 * f + 1 + 1 from by ring, pow_succ, pow_succ]
        ring
      omega
    refine p512_ndvd 2 m (2 * (f + 1)) Nat.prime_two (Finset.Ico 2 (2 * (f + 1) + 1))
      (by rw [Nat.card_Ico]; omega) ?_ hd
    intro i hi hc
    rw [Finset.mem_Ico]
    constructor
    · by_contra h1'
      have hi1 : i = 1 := by omega
      subst hi1
      rw [pow_one] at hc
      omega
    · by_contra hge
      have h3 : 2 ^ (2 * (f + 1) + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 : m % 2 ^ i ≤ m := Nat.mod_le m _
      rw [pow_succ] at h3
      omega

theorem p512_c1 (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : a p = (p ^ 2 - 1) / 2 + 1 := by
  have hlow := p512_c2 p p hp.ne_zero hp (dvd_refl p)
  rw [hp.factorization_self, mul_one] at hlow
  obtain ⟨t, rfl⟩ : ∃ t, p = 2 * t + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h h2
    · exact ⟨p / 2, by omega⟩
  have ht : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      exact absurd hp Nat.not_prime_one
    · exact h
  have hsq : (2 * t + 1) ^ 2 = 4 * (t * t) + 4 * t + 1 := by ring
  have hm : ((2 * t + 1) ^ 2 - 1) / 2 + 1 = 2 * (t * t) + 2 * t + 1 := by omega
  rw [hm]
  have hup : a (2 * t + 1) ≤ 2 * (t * t) + 2 * t + 1 := by
    refine Nat.sInf_le ⟨by omega, ?_⟩
    apply p512_dvd (2 * t + 1) _ 2 hp
    intro i hi1 hi2
    rcases Nat.lt_or_ge i 2 with h | h
    · have hi : i = 1 := by omega
      subst hi
      rw [pow_one]
      have e : 2 * (t * t) + 2 * t + 1 = (t + 1) + (2 * t + 1) * t := by ring
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hi : i = 2 := by omega
      subst hi
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  omega

theorem p512_bits (m : ℕ) : ∀ N : ℕ,
    (∀ i : ℕ, 1 ≤ i → i ≤ N → 2 ^ i ≤ 2 * (m % 2 ^ i)) → m % 2 ^ N + 1 = 2 ^ N := by
  intro N
  induction N with
  | zero =>
    intro _
    rw [pow_zero, Nat.mod_one]
    rfl
  | succ N ih =>
    intro h
    have h1 := ih (fun i hi1 hi2 => h i hi1 (by omega))
    have h2 := h (N + 1) (by omega) (le_refl _)
    have h3 : m % 2 ^ (N + 1) = m % 2 ^ N + 2 ^ N * (m / 2 ^ N % 2) := Nat.mod_pow_succ
    have h4 : m / 2 ^ N % 2 < 2 := Nat.mod_lt _ (by omega)
    have h5 : 2 ^ (N + 1) = 2 * 2 ^ N := pow_succ' 2 N
    rcases Nat.lt_or_ge (m / 2 ^ N % 2) 1 with h6 | h6
    · have h7 : m / 2 ^ N % 2 = 0 := by omega
      rw [h7, mul_zero, add_zero] at h3
      omega
    · have h7 : m / 2 ^ N % 2 = 1 := by omega
      rw [h7, mul_one] at h3
      omega

theorem p512_c3low (k m : ℕ) (hk : 1 ≤ k) (hm : m + 1 < 4 ^ k) :
    ¬ 2 ^ (2 * k) ∣ (2 * m).choose m := by
  have h4 : (4 : ℕ) ^ k = 2 ^ (2 * k) := by
    rw [pow_mul]
    norm_num only
  rw [h4] at hm
  by_cases hall : ∀ i : ℕ, 1 ≤ i → i ≤ 2 * k → 2 ^ i ≤ 2 * (m % 2 ^ i)
  · exfalso
    have h5 := p512_bits m (2 * k) hall
    have h6 := Nat.mod_le m (2 ^ (2 * k))
    omega
  · rw [not_forall] at hall
    obtain ⟨j, hj⟩ := hall
    rw [Classical.not_imp] at hj
    obtain ⟨hj1, hj⟩ := hj
    rw [Classical.not_imp] at hj
    obtain ⟨hj2, hj3⟩ := hj
    apply p512_ndvd 2 m (2 * k) Nat.prime_two ((Finset.Ico 1 (2 * k + 1)).erase j)
    · rw [Finset.card_erase_of_mem (Finset.mem_Ico.mpr ⟨hj1, by omega⟩), Nat.card_Ico]
      omega
    · intro i hi hc
      rw [Finset.mem_erase, Finset.mem_Ico]
      refine ⟨?_, hi, ?_⟩
      · rintro rfl
        exact hj3 hc
      · by_contra hge
        have h3 : 2 ^ (2 * k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        have h5 := Nat.mod_le m (2 ^ i)
        rw [pow_succ] at h3
        omega

theorem p512_c3 (k : ℕ) (hk : 1 ≤ k) : a (2 ^ k) = 4 ^ k - 1 := by
  have hsq : (2 ^ k) ^ 2 = 4 ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num only
  have h22 : (2 ^ k) ^ 2 = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
  have hk2 : 2 ≤ 2 ^ k :=
    le_trans (le_of_eq (pow_one 2).symm) (Nat.pow_le_pow_right (by omega) hk)
  have hn0 : 2 ^ k ≠ 0 := by omega
  have hup : a (2 ^ k) ≤ 4 ^ k - 1 := by
    have hex := p512_ex (2 ^ k) hk2
    have h4 : 2 ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hk2 2
    rw [← hsq]
    exact Nat.sInf_le ⟨by omega, hex⟩
  obtain ⟨h1, hdv⟩ := p512_mem (2 ^ k) hn0
  rw [h22] at hdv
  by_contra hne
  exact p512_c3low k (a (2 ^ k)) hk (by omega) hdv

end OeisA111869Corrected

open OMA.S_oeis_a111869 OeisA111869Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a111869.main := by
  refine ⟨fun p hp h2 => p512_c1 p hp h2, fun n q hn _ hq hqn _ => p512_c2 n q hn hq hqn, ?_⟩
  exact fun k hk => p512_c3 k hk
