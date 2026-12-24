import OMAStatements.S_oeis_a190646

import Mathlib

/-!
# OEIS A190646 for primes p ≥ 5: the least k with d(k-1) = d(k+1) = 2p is even

More is shown: for a prime p ≥ 5 no odd k at all has d(k-1) = d(k+1) = 2p. Write k = 2j + 1; then
k - 1 = 2j and k + 1 = 2(j+1), and one of j, j+1 is odd, call it m. From d(2m) = 2p, d(m) = p, so m = q^(p-1)
for an odd prime q (`a190646_prime_card`, `a190646_odd_half`); with p = 2M + 1, m = Q² for Q = q^M.
Plus case (the other number is m + 1): m + 1 = 2·odd, so 2(m+1) = 4·odd and 3 divides its number of divisors
2p, impossible (`a190646_case_plus`).
Minus case (the other number is m - 1): 2(m-1) = 2(Q-1)(Q+1) = 2^e·u with u odd, e ≥ 4; from (e+1)·d(u) = 2p,
u = 1 or u is prime, so one of Q - 1, Q + 1 is a power of two. Q + 1 = q^M + 1 is never a power of two for
M ≥ 2 (`a190646_plus`), and q^M - 1 is one only for q = 3, M = 2 (`a190646_minus`), i.e. p = 5, m = 81, where
2(m-1) = 160 has 12 divisors, not 10 (`a190646_case_minus`).
-/

namespace OeisA190646Corrected
open OMA.S_oeis_a190646

theorem a190646_d_zero : d 0 = 0 := by
  unfold d
  rw [Nat.divisors_zero, Finset.card_empty]

theorem a190646_d_one : d 1 = 1 := by
  unfold d
  rw [Nat.divisors_one, Finset.card_singleton]

/-- `d (q ^ e * u) = (e + 1) * d u` for a prime `q` not dividing `u`. -/
theorem a190646_split (q e u : ℕ) (hq : q.Prime) (hu : ¬ q ∣ u) :
    d (q ^ e * u) = (e + 1) * d u := by
  unfold d
  rw [Nat.Coprime.card_divisors_mul
      (Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hq).2 hu)),
    Nat.divisors_prime_pow hq, Finset.card_map, Finset.card_range]

/-- A number with a prime number `p` of divisors is the `(p - 1)`-th power of a prime. -/
theorem a190646_prime_card (n p : ℕ) (hp : p.Prime) (h : d n = p) :
    ∃ q : ℕ, q.Prime ∧ n = q ^ (p - 1) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [a190646_d_zero] at h
    exact hp.ne_zero h.symm
  have hn1 : n ≠ 1 := by
    rintro rfl
    rw [a190646_d_one] at h
    subst h
    exact Nat.not_prime_one hp
  obtain ⟨q, hq, hqn⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ n :=
    ⟨n.minFac, Nat.minFac_prime hn1, Nat.minFac_dvd n⟩
  obtain ⟨e, u, hu, hnu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 q hq.ne_one
  have hd : (e + 1) * d u = p := by
    rw [← a190646_split q e u hq hu, ← hnu]
    exact h
  have he : e + 1 = 1 ∨ e + 1 = p :=
    Nat.Prime.eq_one_or_self_of_dvd hp (e + 1) (Dvd.intro _ hd)
  rcases he with he | he
  · exfalso
    have he0 : e = 0 := by omega
    rw [he0, pow_zero, one_mul] at hnu
    rw [hnu] at hqn
    exact hu hqn
  · rw [he] at hd
    have hdu : d u = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hd, mul_one])
    have hu1 : u = 1 := (Nat.divisors_card_eq_one_iff u).1 hdu
    refine ⟨q, hq, ?_⟩
    have hpe : p - 1 = e := by omega
    rw [hpe, hnu, hu1, mul_one]

/-- `(q ^ M - 1) / (q - 1)` is odd for odd `q = 2 r + 1` and odd `M = 2 t + 1`. -/
theorem a190646_powA (r t : ℕ) :
    ∃ w : ℕ, (2 * r + 1) ^ (2 * t + 1) = 2 * r * (2 * w + 1) + 1 := by
  induction t with
  | zero => exact ⟨0, by ring⟩
  | succ t ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨(2 * r * r + 2 * r) * (2 * w + 1) + w + r + 1, ?_⟩
    have e : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by ring
    rw [e, pow_add, hw]
    ring

/-- `(q ^ M + 1) / (q + 1)` is odd for odd `q = 2 r + 1` and odd `M = 2 t + 1`. -/
theorem a190646_powB (r t : ℕ) :
    ∃ w : ℕ, (2 * r + 1) ^ (2 * t + 1) + 1 = (2 * r + 2) * (2 * w + 1) := by
  induction t with
  | zero => exact ⟨0, by ring⟩
  | succ t ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨4 * r * r * w + 2 * r * r + 4 * r * w + r + w, ?_⟩
    have e : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by ring
    have key : (2 * r + 1) ^ (2 * t + 1) * (2 * r + 1) ^ 2 + 1 + (2 * r + 1) ^ 2
        = (2 * r + 2) * (2 * (4 * r * r * w + 2 * r * r + 4 * r * w + r + w) + 1)
          + (2 * r + 1) ^ 2 := by
      have h1 : (2 * r + 1) ^ (2 * t + 1) * (2 * r + 1) ^ 2 + 1 + (2 * r + 1) ^ 2
          = ((2 * r + 1) ^ (2 * t + 1) + 1) * (2 * r + 1) ^ 2 + 1 := by ring
      rw [h1, hw]
      ring
    rw [e, pow_add]
    exact Nat.add_right_cancel key

/-- An odd divisor of a power of two is `1`. -/
theorem a190646_odd_dvd_two_pow (w a : ℕ) (h : 2 * w + 1 ∣ 2 ^ a) : w = 0 := by
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
  have hi' : i = 0 ∨ 1 ≤ i := by omega
  rcases hi' with rfl | hi1
  · rw [pow_zero] at hi
    omega
  · exfalso
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [pow_succ] at hi
    omega

theorem a190646_pow_gt (r n : ℕ) (hr : 1 ≤ r) (hn : 2 ≤ n) :
    2 * r + 1 < (2 * r + 1) ^ n := by
  have h1 : (2 * r + 1) ^ 2 ≤ (2 * r + 1) ^ n := Nat.pow_le_pow_right (by omega) hn
  have h2 : (2 * r + 1) ^ 2 = 4 * (r * r) + 4 * r + 1 := by ring
  rw [h2] at h1
  omega

/-- `q ^ M + 1` is not a power of two for odd `q ≥ 3` and `M ≥ 2`. -/
theorem a190646_plus (r M a : ℕ) (hr : 1 ≤ r) (hM : 2 ≤ M) :
    (2 * r + 1) ^ M + 1 ≠ 2 ^ a := by
  intro h
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' M
  · have hY : 2 * r + 1 ≤ (2 * r + 1) ^ t := by
      have h0 : (2 * r + 1) ^ 1 ≤ (2 * r + 1) ^ t :=
        Nat.pow_le_pow_right (by omega) (by omega)
      rwa [pow_one] at h0
    obtain ⟨y, hy⟩ := (Odd.pow (odd_two_mul_add_one r) : Odd ((2 * r + 1) ^ t))
    rw [pow_mul', hy] at h
    have h2 : (2 * y + 1) ^ 2 + 1 = 4 * (y * y + y) + 2 := by ring
    rw [h2] at h
    rw [hy] at hY
    have ha : a = 0 ∨ a = 1 ∨ 2 ≤ a := by omega
    rcases ha with rfl | rfl | ha2
    · rw [pow_zero] at h
      omega
    · rw [pow_one] at h
      omega
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
      rw [pow_add] at h
      omega
  · obtain ⟨w, hw⟩ := a190646_powB r t
    rw [hw] at h
    have hw0 : w = 0 := a190646_odd_dvd_two_pow w a (Dvd.intro_left _ h)
    rw [hw0] at hw
    have hgt := a190646_pow_gt r (2 * t + 1) hr hM
    omega

/-- `q ^ M - 1` is a power of two for odd `q ≥ 3` and `M ≥ 2` only when `q = 3`, `M = 2`. -/
theorem a190646_minus (r M a : ℕ) (hr : 1 ≤ r) (hM : 2 ≤ M)
    (h : (2 * r + 1) ^ M = 2 ^ a + 1) : r = 1 ∧ M = 2 := by
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' M
  · have hY : 2 * r + 1 ≤ (2 * r + 1) ^ t := by
      have h0 : (2 * r + 1) ^ 1 ≤ (2 * r + 1) ^ t :=
        Nat.pow_le_pow_right (by omega) (by omega)
      rwa [pow_one] at h0
    obtain ⟨y, hy⟩ := (Odd.pow (odd_two_mul_add_one r) : Odd ((2 * r + 1) ^ t))
    rw [pow_mul', hy] at h
    have h2 : (2 * y + 1) ^ 2 = 2 * y * (2 * y + 2) + 1 := by ring
    rw [h2] at h
    have h3 : 2 * y * (2 * y + 2) = 2 ^ a := by omega
    obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ h3)
    obtain ⟨c, _, hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ h3)
    have hy1 : y = 1 := by
      have hb' : b = 0 ∨ b = 1 ∨ 2 ≤ b := by omega
      rcases hb' with rfl | rfl | hb2
      · rw [pow_zero] at hb
        omega
      · rw [pow_one] at hb
        omega
      · exfalso
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
        rw [pow_add] at hb
        have hpos : 0 < 2 ^ b' := Nat.two_pow_pos b'
        have hc' : c = 0 ∨ c = 1 ∨ 2 ≤ c := by omega
        rcases hc' with rfl | rfl | hc2
        · rw [pow_zero] at hc
          omega
        · rw [pow_one] at hc
          omega
        · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
          rw [pow_add] at hc
          omega
    rw [hy] at hY
    have hr1 : r = 1 := by omega
    refine ⟨hr1, ?_⟩
    have ht : t = 1 := by
      by_contra hne
      have h9 : (2 * r + 1) ^ 2 ≤ (2 * r + 1) ^ t :=
        Nat.pow_le_pow_right (by omega) (by omega)
      rw [hy, hr1, hy1] at h9
      norm_num at h9
    omega
  · exfalso
    obtain ⟨w, hw⟩ := a190646_powA r t
    rw [hw] at h
    have h3 : 2 * r * (2 * w + 1) = 2 ^ a := by omega
    have hw0 : w = 0 := a190646_odd_dvd_two_pow w a (Dvd.intro_left _ h3)
    rw [hw0] at hw
    have hgt := a190646_pow_gt r (2 * t + 1) hr hM
    omega

/-- If `m` is odd and `d (2 m) = 2 p` with `p` prime then `m = q ^ (p - 1)`, `q` an odd prime. -/
theorem a190646_odd_half (m p : ℕ) (hp : p.Prime) (hm : m % 2 = 1) (h : d (2 * m) = 2 * p) :
    ∃ r : ℕ, 1 ≤ r ∧ (2 * r + 1).Prime ∧ m = (2 * r + 1) ^ (p - 1) := by
  have h2 : ¬ 2 ∣ m := by omega
  have hs := a190646_split 2 1 m Nat.prime_two h2
  rw [pow_one] at hs
  rw [hs] at h
  have hdm : d m = p := by omega
  obtain ⟨q, hq, hmq⟩ := a190646_prime_card m p hp hdm
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hqodd : q % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hq with h2q | hodd
    · exfalso
      rw [hmq, h2q] at hm
      obtain ⟨n, hn⟩ : ∃ n, p - 1 = n + 1 := ⟨p - 2, by omega⟩
      rw [hn, pow_succ] at hm
      omega
    · exact hodd
  have hqq : 2 * (q / 2) + 1 = q := by omega
  refine ⟨q / 2, by omega, ?_, ?_⟩
  · rw [hqq]
    exact hq
  · rw [hqq]
    exact hmq

/-- Plus case: `m` odd, `d (2 m) = d (2 (m + 1)) = 2 p` is impossible for a prime `p ≥ 5`. -/
theorem a190646_case_plus (p m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hm : m % 2 = 1)
    (hA : d (2 * m) = 2 * p) (hB : d (2 * (m + 1)) = 2 * p) : False := by
  obtain ⟨r, hr, hq, hmq⟩ := a190646_odd_half m p hp hm hA
  obtain ⟨M, hM⟩ : ∃ M, p = 2 * M + 1 := by
    rcases Nat.Prime.eq_two_or_odd hp with h2 | hodd
    · exfalso
      omega
    · exact ⟨p / 2, by omega⟩
  have hpM : p - 1 = 2 * M := by omega
  rw [hpM, pow_mul'] at hmq
  obtain ⟨s, hs⟩ := (Odd.pow (odd_two_mul_add_one r) : Odd ((2 * r + 1) ^ M))
  rw [hs] at hmq
  have e : 2 * (m + 1) = 2 ^ 2 * (2 * (s * s + s) + 1) := by
    rw [hmq]
    ring
  have h2 : ¬ 2 ∣ 2 * (s * s + s) + 1 := by omega
  rw [e, a190646_split 2 2 _ Nat.prime_two h2] at hB
  have h3p : 3 ∣ p := by omega
  have h3 := Nat.Prime.eq_one_or_self_of_dvd hp 3 h3p
  omega

/-- Minus case: `j` even, `d (2 (j + 1)) = d (2 j) = 2 p` is impossible for a prime `p ≥ 5`. -/
theorem a190646_case_minus (p j : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hj : j % 2 = 0)
    (hA : d (2 * (j + 1)) = 2 * p) (hB : d (2 * j) = 2 * p) : False := by
  obtain ⟨r, hr, hq, hmq⟩ := a190646_odd_half (j + 1) p hp (by omega) hA
  obtain ⟨M, hM⟩ : ∃ M, p = 2 * M + 1 := by
    rcases Nat.Prime.eq_two_or_odd hp with h2 | hodd
    · exfalso
      omega
    · exact ⟨p / 2, by omega⟩
  have hpM : p - 1 = 2 * M := by omega
  have hM2 : 2 ≤ M := by omega
  rw [hpM, pow_mul'] at hmq
  obtain ⟨s, hs⟩ := (Odd.pow (odd_two_mul_add_one r) : Odd ((2 * r + 1) ^ M))
  rw [hs] at hmq
  have hjs : j = 2 * s * (2 * s + 2) := by
    have h2 : (2 * s + 1) ^ 2 = 2 * s * (2 * s + 2) + 1 := by ring
    rw [h2] at hmq
    omega
  have hj0 : 2 * j ≠ 0 := by
    intro h0
    rw [h0, a190646_d_zero] at hB
    omega
  obtain ⟨e, u, hu, heu⟩ := Nat.exists_eq_two_pow_mul_odd hj0
  have hu' : u % 2 = 1 := Nat.odd_iff.1 hu
  have hu2 : ¬ 2 ∣ u := by omega
  have hu0 : 0 < u := by omega
  have hsplit := a190646_split 2 e u Nat.prime_two hu2
  rw [← heu, hB] at hsplit
  have he2 : 2 ≤ e := by
    by_contra hlt
    have he' : e = 0 ∨ e = 1 := by omega
    rcases he' with rfl | rfl
    · rw [pow_zero] at heu
      omega
    · rw [pow_one] at heu
      omega
  have hu1 : u = 1 ∨ u.Prime := by
    have hdvd : p ∣ (e + 1) * d u := Dvd.intro_left 2 hsplit
    rcases (Nat.Prime.dvd_mul hp).1 hdvd with h1 | h1
    · obtain ⟨c, hc⟩ := h1
      rw [hc, mul_assoc] at hsplit
      have h2 : c * d u = 2 :=
        Nat.eq_of_mul_eq_mul_left hp.pos (by omega : p * (c * d u) = p * 2)
      have hc2 : c = 1 ∨ c = 2 := by
        have hcd : c ∣ 2 := Dvd.intro _ h2
        have hcle : c ≤ 2 := Nat.le_of_dvd (by norm_num) hcd
        have hc0 : c ≠ 0 := by
          rintro rfl
          omega
        omega
      rcases hc2 with rfl | rfl
      · right
        have hdu : d u = 2 := by omega
        obtain ⟨q', hq', hq''⟩ := a190646_prime_card u 2 Nat.prime_two hdu
        have h21 : (2 : ℕ) - 1 = 1 := rfl
        rw [h21, pow_one] at hq''
        rw [hq'']
        exact hq'
      · left
        have hdu : d u = 1 := by omega
        exact (Nat.divisors_card_eq_one_iff u).1 hdu
    · exfalso
      obtain ⟨c, hc⟩ := h1
      rw [hc] at hsplit
      have h' : p * ((e + 1) * c) = p * 2 := by
        rw [mul_comm p 2, hsplit]
        ring
      have hx : (e + 1) * c = 2 := Nat.eq_of_mul_eq_mul_left hp.pos h'
      have hc0 : c ≠ 0 := by
        rintro rfl
        omega
      have hy : 3 * 1 ≤ (e + 1) * c := Nat.mul_le_mul (by omega) (by omega)
      omega
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have hju : 2 * s * (2 * s + 2) = 2 ^ e' * u := by
    rw [pow_succ, hjs] at heu
    have h2 : 2 * (2 * s * (2 * s + 2)) = 2 * (2 ^ e' * u) := by
      rw [heu]
      ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h2
  have hudvd : u ∣ 2 * s * (2 * s + 2) := Dvd.intro_left _ hju.symm
  have hcases : u ∣ 2 * s ∨ u ∣ 2 * s + 2 := by
    rcases hu1 with h1 | hpr
    · left
      rw [h1]
      exact one_dvd _
    · exact (Nat.Prime.dvd_mul hpr).1 hudvd
  rcases hcases with ⟨c, hc⟩ | ⟨c, hc⟩
  · -- `u ∣ Q - 1`, so `Q + 1` is a power of two
    have h1 : u * (c * (2 * s + 2)) = u * 2 ^ e' := by
      calc u * (c * (2 * s + 2)) = u * c * (2 * s + 2) := by ring
        _ = 2 * s * (2 * s + 2) := by rw [← hc]
        _ = 2 ^ e' * u := hju
        _ = u * 2 ^ e' := by ring
    have h2 : c * (2 * s + 2) = 2 ^ e' := Nat.eq_of_mul_eq_mul_left hu0 h1
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ h2)
    exact a190646_plus r M a hr hM2 (by rw [hs]; omega)
  · -- `u ∣ Q + 1`, so `Q - 1` is a power of two, hence `q = 3`, `M = 2`, `p = 5`
    have h1 : u * (2 * s * c) = u * 2 ^ e' := by
      calc u * (2 * s * c) = 2 * s * (u * c) := by ring
        _ = 2 * s * (2 * s + 2) := by rw [← hc]
        _ = 2 ^ e' * u := hju
        _ = u * 2 ^ e' := by ring
    have h2 : 2 * s * c = 2 ^ e' := Nat.eq_of_mul_eq_mul_left hu0 h1
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ h2)
    obtain ⟨hr1, hM2'⟩ := a190646_minus r M a hr hM2 (by rw [hs]; omega)
    subst hr1
    subst hM2'
    have h9 : (2 * 1 + 1) ^ 2 = 9 := by norm_num
    rw [h9] at hs
    have hs4 : s = 4 := by omega
    subst hs4
    have hu1' : 1 ≤ u := hu0
    have he7 : e' < 7 := by
      by_contra hge
      have h128 : (2 : ℕ) ^ 7 ≤ 2 ^ e' := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hle : 2 ^ e' * 1 ≤ 2 ^ e' * u := Nat.mul_le_mul_left _ hu1'
      rw [mul_one, ← hju] at hle
      have h7 : (2 : ℕ) ^ 7 = 128 := by norm_num
      rw [h7] at h128
      omega
    have h80 : 2 * 4 * (2 * 4 + 2) = 80 := by norm_num
    rw [h80] at hju
    interval_cases e' <;> omega

end OeisA190646Corrected

open OMA.S_oeis_a190646 OeisA190646Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a190646.main := by
  intro p hp h5 k hk
  have hmem : 1 ≤ k ∧ d (k - 1) = 2 * p ∧ d (k + 1) = 2 * p := hk.1
  obtain ⟨_, hA, hB⟩ := hmem
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨j, rfl⟩ := hodd
  have e1 : 2 * j + 1 - 1 = 2 * j := by omega
  have e2 : 2 * j + 1 + 1 = 2 * (j + 1) := by ring
  rw [e1] at hA
  rw [e2] at hB
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · exact a190646_case_minus p j hp h5 hj hB hA
  · exact a190646_case_plus p j hp h5 hj hA hB
