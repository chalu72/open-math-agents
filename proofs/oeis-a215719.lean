import OMAStatements.S_oeis_a215719

import Mathlib

/-!
# OEIS A215719: gap triples of consecutive primes p > 3 are sums of consecutive blocks of the wheel

`W i = 7 + wheel 0 + ... + wheel (i - 1)` runs through the numbers from 7 on that are divisible by
none of 2, 3, 5 (`W (i + 8) = W i + 30`). Primes `≥ 7` are such numbers, so four consecutive primes
are `W i0 < W i1 < W i2 < W i3` and their gaps are sums of consecutive blocks of the wheel. The
quadruple 5, 7, 11, 13 has gaps `wheel 1, wheel 2, wheel 3`.
-/

namespace A215719Corrected
open OMA.S_oeis_a215719


/-- The numbers from 7 on that are coprime to 30, in increasing order: 7, 11, 13, 17, 19, 23,
29, 31, 37, ... -/
def W (i : ℕ) : ℕ := 7 + ∑ j ∈ Finset.range i, wheel j

lemma wheel_add_eight (i : ℕ) : wheel (i + 8) = wheel i := by
  unfold wheel
  rw [Nat.add_mod_right]

lemma wheel_pos (i : ℕ) : 0 < wheel i := by
  have h := Nat.mod_lt i (by decide : 0 < 8)
  unfold wheel
  generalize i % 8 = j at *
  interval_cases j <;> decide

lemma W_succ (i : ℕ) : W (i + 1) = W i + wheel i := by
  unfold W
  rw [Finset.sum_range_succ]
  ring

lemma W0 : W 0 = 7 := by decide
lemma W1 : W 1 = 11 := by decide
lemma W2 : W 2 = 13 := by decide
lemma W3 : W 3 = 17 := by decide
lemma W4 : W 4 = 19 := by decide
lemma W5 : W 5 = 23 := by decide
lemma W6 : W 6 = 29 := by decide
lemma W7 : W 7 = 31 := by decide
lemma W8 : W 8 = 37 := by decide

lemma W_add_eight (i : ℕ) : W (i + 8) = W i + 30 := by
  induction i with
  | zero => rw [Nat.zero_add, W8, W0]
  | succ i ih =>
    have e : W (i + 1 + 8) = W (i + 8) + wheel (i + 8) := W_succ (i + 8)
    rw [e, ih, wheel_add_eight, W_succ]
    ring

lemma W_mul (k t : ℕ) : W (8 * k + t) = 30 * k + W t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : W (8 * (k + 1) + t) = W (8 * k + t) + 30 := by
      rw [← W_add_eight (8 * k + t)]
      congr 1
      ring
    rw [e, ih]
    ring

lemma W_strictMono : StrictMono W :=
  strictMono_nat_of_lt_succ (fun i => by
    rw [W_succ]
    have := wheel_pos i
    omega)

lemma W_add (i a : ℕ) : W (i + a) = W i + ∑ j ∈ Finset.range a, wheel (i + j) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have e : W (i + (a + 1)) = W (i + a) + wheel (i + a) := W_succ (i + a)
    rw [e, ih, Finset.sum_range_succ]
    ring

/-- Every number from 7 on that is divisible by none of 2, 3, 5 is a value of `W`. -/
lemma exists_W (n : ℕ) (hn : 7 ≤ n) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) :
    ∃ i, W i = n := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 30 ∧ n = 30 * k + r + 7 :=
    ⟨(n - 7) / 30, (n - 7) % 30, Nat.mod_lt _ (by norm_num), by omega⟩
  have m0 := W_mul k 0
  have m1 := W_mul k 1
  have m2 := W_mul k 2
  have m3 := W_mul k 3
  have m4 := W_mul k 4
  have m5 := W_mul k 5
  have m6 := W_mul k 6
  have m7 := W_mul k 7
  rw [W0] at m0
  rw [W1] at m1
  rw [W2] at m2
  rw [W3] at m3
  rw [W4] at m4
  rw [W5] at m5
  rw [W6] at m6
  rw [W7] at m7
  interval_cases r
  all_goals first
    | (exfalso; omega)
    | exact ⟨8 * k + 0, by omega⟩
    | exact ⟨8 * k + 1, by omega⟩
    | exact ⟨8 * k + 2, by omega⟩
    | exact ⟨8 * k + 3, by omega⟩
    | exact ⟨8 * k + 4, by omega⟩
    | exact ⟨8 * k + 5, by omega⟩
    | exact ⟨8 * k + 6, by omega⟩
    | exact ⟨8 * k + 7, by omega⟩

lemma prime_W (p : ℕ) (hp : p.Prime) (h : 7 ≤ p) : ∃ i, W i = p := by
  apply exists_W p h
  · intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  · intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  · intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp hd
    omega

end A215719Corrected

open OMA.S_oeis_a215719 A215719Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a215719.main := by
  intro p q r s hp3 hpq hqr hrs
  obtain ⟨hp, hq, hlt1, hmid1⟩ := hpq
  obtain ⟨_, hr, hlt2, hmid2⟩ := hqr
  obtain ⟨_, hs, hlt3, hmid3⟩ := hrs
  by_cases h5 : p = 5
  · -- the quadruple 5, 7, 11, 13 with gaps 2, 4, 2
    subst h5
    have hq7 : q = 7 := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have h6 : q = 6 := by omega
        subst h6
        exact absurd hq (by decide)
      · exact hmid1 7 (by norm_num) h (by decide)
    subst hq7
    have hr11 : r = 11 := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · interval_cases r <;> exact absurd hr (by decide)
      · exact hmid2 11 (by norm_num) h (by decide)
    subst hr11
    have hs13 : s = 13 := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have h12 : s = 12 := by omega
        subst h12
        exact absurd hs (by decide)
      · exact hmid3 13 (by norm_num) h (by decide)
    subst hs13
    exact ⟨1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · have hp7 : 7 ≤ p := by
      by_contra hc
      have h46 : p = 4 ∨ p = 6 := by omega
      rcases h46 with rfl | rfl <;> exact absurd hp (by decide)
    obtain ⟨i0, h0⟩ := prime_W p hp hp7
    obtain ⟨i1, h1⟩ := prime_W q hq (by omega)
    obtain ⟨i2, h2⟩ := prime_W r hr (by omega)
    obtain ⟨i3, h3⟩ := prime_W s hs (by omega)
    have l1 : i0 < i1 := W_strictMono.lt_iff_lt.mp (by rw [h0, h1]; exact hlt1)
    have l2 : i1 < i2 := W_strictMono.lt_iff_lt.mp (by rw [h1, h2]; exact hlt2)
    have l3 : i2 < i3 := W_strictMono.lt_iff_lt.mp (by rw [h2, h3]; exact hlt3)
    refine ⟨i0, i1 - i0, i2 - i1, i3 - i2, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · have e := W_add i0 (i1 - i0)
      rw [show i0 + (i1 - i0) = i1 by omega, h0, h1] at e
      omega
    · have e := W_add i1 (i2 - i1)
      rw [show i1 + (i2 - i1) = i2 by omega, h1, h2] at e
      rw [show i0 + (i1 - i0) = i1 by omega]
      omega
    · have e := W_add i2 (i3 - i2)
      rw [show i2 + (i3 - i2) = i3 by omega, h2, h3] at e
      rw [show i0 + (i1 - i0) + (i2 - i1) = i2 by omega]
      omega

