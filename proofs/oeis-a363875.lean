import OMAStatements.S_oeis_a363875

import Mathlib

/-!
# OEIS A363875: under the strong Goldbach hypothesis, a positive k ≠ 5 is not in the sequence iff infinitely many odd numbers reach it

No number has aliquot sum 5: for composite n the proper divisor n / minFac n is at most 5 and at least minFac n, so
n ≤ 25, a finite check. Hence 5 is reached only from itself. For distinct primes p, q the aliquot sum of pq is p + q + 1,
so under the hypothesis every odd m ≥ 9 is the aliquot sum of a larger odd number pq (m - 1 = p + q, neither prime is 2).
Iterating gives infinitely many odd starts for m and for everything in its aliquot sequence. A positive k ≠ 5 reached
from an odd number below 9 is 1, 3 or 7, and these are reached from 9 (9, 4, 3, 1) or 49 (49, 8, 7).
-/

namespace OeisA363875Corrected
open OMA.S_oeis_a363875

theorem al_small : ∀ n < 26, aliquot n ≠ 5 := by decide +kernel

theorem al_prime {p : ℕ} (hp : Nat.Prime p) : aliquot p = 1 := by
  unfold aliquot
  rw [Nat.Prime.properDivisors hp, Finset.sum_singleton]
  rfl

theorem al_ne_five (n : ℕ) : aliquot n ≠ 5 := by
  intro h
  by_cases hn : n < 26
  · exact al_small n hn h
  · by_cases hp : Nat.Prime n
    · rw [al_prime hp] at h
      omega
    · have h1 : n ≠ 1 := by omega
      have hpos : 0 < n := by omega
      have hq : Nat.Prime (Nat.minFac n) := Nat.minFac_prime h1
      have hle : Nat.minFac n ≤ n / Nat.minFac n := Nat.minFac_le_div hpos hp
      have hmem : n / Nat.minFac n ∈ Nat.properDivisors n :=
        Nat.mem_properDivisors.2 ⟨Nat.div_dvd_of_dvd (Nat.minFac_dvd n),
          Nat.div_lt_self hpos hq.one_lt⟩
      have hs : n / Nat.minFac n ≤ aliquot n :=
        Finset.single_le_sum (f := id) (fun i _ => Nat.zero_le _) hmem
      rw [h] at hs
      have he : Nat.minFac n * (n / Nat.minFac n) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hm : Nat.minFac n * (n / Nat.minFac n) ≤ 5 * 5 := Nat.mul_le_mul (hle.trans hs) hs
      omega

theorem al_mul {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    aliquot (p * q) = p + q + 1 := by
  have hp1 := hp.one_lt
  have hq1 := hq.one_lt
  have hset : Nat.properDivisors (p * q) = {p, q, 1} := by
    ext d
    rw [Nat.mem_properDivisors]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, hlt⟩
      obtain ⟨a, b, ha, hb, rfl⟩ := (Nat.dvd_mul).1 hd
      rcases (Nat.dvd_prime hp).1 ha with rfl | rfl <;>
        rcases (Nat.dvd_prime hq).1 hb with rfl | rfl
      · right; right; rfl
      · right; left; exact one_mul _
      · left; exact mul_one _
      · exact absurd hlt (lt_irrefl _)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Nat.dvd_mul_right _ _, by nlinarith⟩
      · exact ⟨Nat.dvd_mul_left _ _, by nlinarith⟩
      · exact ⟨Nat.one_dvd _, by nlinarith⟩
  unfold aliquot
  rw [hset, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp only [id]
    omega
  · simp only [Finset.mem_singleton]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

theorem al_step (hG : strongGoldbach) {m : ℕ} (hm : Odd m) (h9 : 9 ≤ m) :
    ∃ n, Odd n ∧ m < n ∧ aliquot n = m := by
  obtain ⟨c, hc⟩ := hm
  obtain ⟨p, q, hp, hq, hne, hs⟩ := hG (m - 1) (by omega) ⟨c, by omega⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    rcases hq.eq_two_or_odd with h | h <;> omega
  have hq2 : q ≠ 2 := by
    rintro rfl
    rcases hp.eq_two_or_odd with h | h <;> omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  refine ⟨p * q, (hp.odd_of_ne_two hp2).mul (hq.odd_of_ne_two hq2), ?_, ?_⟩
  · have hm' : m = p + q + 1 := by omega
    rw [hm']
    nlinarith
  · rw [al_mul hp hq hne]
    omega

theorem st_infinite (hG : strongGoldbach) {m : ℕ} (hm : Odd m) (h9 : 9 ≤ m) :
    (starts m).Infinite := by
  have key : ∀ N : ℕ, ∃ n, N ≤ n ∧ 9 ≤ n ∧ n ∈ starts m := by
    intro N
    induction N with
    | zero => exact ⟨m, Nat.zero_le _, h9, hm, 0, rfl⟩
    | succ N ih =>
      obtain ⟨n, h1, h2, h3, t, ht⟩ := ih
      obtain ⟨n', ho, hlt, ha⟩ := al_step hG h3 h2
      refine ⟨n', by omega, by omega, ho, t + 1, ?_⟩
      rw [Function.iterate_succ_apply, ha, ht]
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨n, h1, _, h3⟩ := key (B + 1)
  have := hB h3
  omega

theorem st_infinite_of (hG : strongGoldbach) {m k t : ℕ} (hm : Odd m) (h9 : 9 ≤ m)
    (hk : aliquot^[t] m = k) : (starts k).Infinite := by
  refine (st_infinite hG hm h9).mono ?_
  rintro n ⟨ho, s, hs⟩
  refine ⟨ho, t + s, ?_⟩
  rw [Function.iterate_add_apply, hs, hk]

theorem al_zero_iter (t : ℕ) : aliquot^[t] 0 = 0 :=
  Function.iterate_fixed (by decide +kernel) t

theorem al_one_iter (t : ℕ) (h : 0 < aliquot^[t] 1) : aliquot^[t] 1 = 1 := by
  cases t with
  | zero => rfl
  | succ t =>
    have h1 : aliquot 1 = 0 := by decide +kernel
    rw [Function.iterate_succ_apply, h1, al_zero_iter] at h
    omega

theorem al_prime_iter {p : ℕ} (hp : Nat.Prime p) (t : ℕ) (h : 0 < aliquot^[t] p) :
    aliquot^[t] p = p ∨ aliquot^[t] p = 1 := by
  cases t with
  | zero => exact Or.inl rfl
  | succ t =>
    right
    rw [Function.iterate_succ_apply, al_prime hp] at h ⊢
    exact al_one_iter t h

theorem st_five : starts 5 = {5} := by
  ext n
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, t, ht⟩
    cases t with
    | zero => exact ht
    | succ t =>
      rw [Function.iterate_succ_apply'] at ht
      exact absurd ht (al_ne_five _)
  · rintro rfl
    exact ⟨by decide, 0, rfl⟩

theorem st_inf_of_ne (hG : strongGoldbach) {k : ℕ} (hk : 0 < k) (h5 : k ≠ 5)
    (hne : (starts k).Nonempty) : (starts k).Infinite := by
  obtain ⟨n, ho, t, ht⟩ := hne
  by_cases h9 : 9 ≤ n
  · exact st_infinite_of hG ho h9 ht
  · have hk' : 0 < aliquot^[t] n := by omega
    have o9 : Odd 9 := by decide
    have o49 : Odd 49 := by decide
    have i1 : (starts 1).Infinite :=
      st_infinite_of (t := 3) hG o9 (by omega) (by decide +kernel)
    have i3 : (starts 3).Infinite :=
      st_infinite_of (t := 2) hG o9 (by omega) (by decide +kernel)
    have i7 : (starts 7).Infinite :=
      st_infinite_of (t := 2) hG o49 (by omega) (by decide +kernel)
    have hn : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 := by
      obtain ⟨c, hc⟩ := ho
      omega
    rcases hn with rfl | rfl | rfl | rfl
    · rw [← ht, al_one_iter t hk']
      exact i1
    · rcases al_prime_iter Nat.prime_three t hk' with h | h
      · rw [← ht, h]; exact i3
      · rw [← ht, h]; exact i1
    · rcases al_prime_iter Nat.prime_five t hk' with h | h
      · exact absurd (ht.symm.trans h) h5
      · rw [← ht, h]; exact i1
    · rcases al_prime_iter (by decide +kernel : Nat.Prime 7) t hk' with h | h
      · rw [← ht, h]; exact i7
      · rw [← ht, h]; exact i1

end OeisA363875Corrected

open OMA.S_oeis_a363875 OeisA363875Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a363875.main := by
  intro hG
  refine ⟨st_five, fun k hk h5 => ⟨fun h => ?_, fun h hm => ?_⟩⟩
  · exact st_inf_of_ne hG hk h5 (Set.nonempty_iff_ne_empty.2 fun he => h ⟨hk, he⟩)
  · exact h.nonempty.ne_empty hm.2
