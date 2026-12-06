import OMAStatements.S_oeis_a249596

import Mathlib

/-!
# OEIS A249596: a(n) = n * A165781(n-1)

The divisibility condition reduces to (2n-1) | 2^(L+1) - 1, so the least term is governed by the multiplicative order of 2 mod 2n-1.
-/

namespace A249596Corrected
open OMA.S_oeis_a249596

/-- The set defining `period k` is nonempty (Euler), so `period k` belongs to it. -/
lemma p15_period_mem (k : ℕ) : 0 < period k ∧ 2 * k + 1 ∣ 2 ^ period k - 1 := by
  have hne : {d : ℕ | 0 < d ∧ 2 * k + 1 ∣ 2 ^ d - 1}.Nonempty := by
    refine ⟨Nat.totient (2 * k + 1), Nat.totient_pos.2 (by omega), ?_⟩
    have hc : Nat.Coprime 2 (2 * k + 1) := Nat.coprime_two_left.mpr ⟨k, rfl⟩
    have h := Nat.ModEq.pow_totient hc
    exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).1 h.symm
  exact Nat.sInf_mem hne

lemma p15_period_le (k d : ℕ) (hd : 0 < d) (h : 2 * k + 1 ∣ 2 ^ d - 1) : period k ≤ d :=
  Nat.sInf_le (show d ∈ {d : ℕ | 0 < d ∧ 2 * k + 1 ∣ 2 ^ d - 1} from ⟨hd, h⟩)

/-- The quotient `q = (2^d - 1) / (2k+1)` with `d = period k = e + 1`. -/
lemma p15_q (k : ℕ) : ∃ e : ℕ, period k = e + 1 ∧ (2 * k + 1) * a165781 k + 1 = 2 * 2 ^ e := by
  obtain ⟨hpos, hdvd⟩ := p15_period_mem k
  obtain ⟨e, he⟩ : ∃ e, period k = e + 1 := ⟨period k - 1, by omega⟩
  refine ⟨e, he, ?_⟩
  have h1 : (2 * k + 1) * a165781 k = 2 ^ period k - 1 := by
    unfold a165781
    exact Nat.mul_div_cancel' hdvd
  have h2 : 2 ^ period k = 2 * 2 ^ e := by rw [he, pow_succ]; ring
  have h3 : 0 < 2 ^ e := Nat.pos_of_ne_zero (by positivity)
  omega

lemma p15_rot (k : ℕ) (e q : ℕ) (hq : (2 * k + 1) * q + 1 = 2 * 2 ^ e) :
    0 < (k + 1) * q ∧ rotate ((k + 1) * q) = q := by
  have e1 : (2 * k + 1) * q = 2 * (k * q) + q := by ring
  have e2 : (k + 1) * q = k * q + q := by ring
  have h3 : 0 < 2 ^ e := Nat.pos_of_ne_zero (by positivity)
  have hlog : Nat.log 2 ((k + 1) * q) = e := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [pow_succ]; omega
  unfold rotate
  rw [hlog]
  constructor
  · omega
  · omega

lemma p15_low (k m : ℕ) (hm : 0 < m) (h : m = (k + 1) * rotate m) : (k + 1) * a165781 k ≤ m := by
  obtain ⟨e, he, hq⟩ := p15_q k
  have hL1 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hrot : rotate m = 2 * (m - 2 ^ Nat.log 2 m) + 1 := rfl
  obtain ⟨r, hr⟩ : ∃ r, m = 2 ^ Nat.log 2 m + r := ⟨m - 2 ^ Nat.log 2 m, by omega⟩
  have hrot2 : rotate m = 2 * r + 1 := by rw [hrot]; omega
  rw [hrot2] at h
  have e1 : (k + 1) * (2 * r + 1) = 2 * (k * r) + k + 2 * r + 1 := by ring
  have e2 : (2 * k + 1) * (2 * r + 1) = 4 * (k * r) + 2 * k + 2 * r + 1 := by ring
  have h2 : (2 * k + 1) * (2 * r + 1) + 1 = 2 * 2 ^ Nat.log 2 m := by omega
  have hdvd : 2 * k + 1 ∣ 2 ^ (Nat.log 2 m + 1) - 1 := by
    refine ⟨2 * r + 1, ?_⟩
    rw [pow_succ]
    omega
  have hle : period k ≤ Nat.log 2 m + 1 := p15_period_le k _ (by omega) hdvd
  have hpow : 2 ^ e ≤ 2 ^ Nat.log 2 m := Nat.pow_le_pow_right (by omega) (by omega)
  have hq2 : (2 * k + 1) * a165781 k ≤ (2 * k + 1) * (2 * r + 1) := by omega
  have hq3 : a165781 k ≤ 2 * r + 1 := Nat.le_of_mul_le_mul_left hq2 (by omega)
  rw [h]
  exact Nat.mul_le_mul_left _ hq3

lemma p15_val (k : ℕ) : a249596 (k + 1) = (k + 1) * a165781 k := by
  obtain ⟨e, he, hq⟩ := p15_q k
  obtain ⟨hpos, hrot⟩ := p15_rot k e (a165781 k) hq
  unfold a249596
  apply IsLeast.csInf_eq
  refine ⟨⟨hpos, ?_⟩, ?_⟩
  · rw [hrot]
  · intro m hm
    exact p15_low k m hm.1 hm.2

end A249596Corrected

open OMA.S_oeis_a249596 A249596Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a249596.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact p15_val k

