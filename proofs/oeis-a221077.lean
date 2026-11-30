import OMAStatements.S_oeis_a221077

import Mathlib

/-!
# OEIS A221077: Bala's periodicity conjecture for every odd prime

`a(n + (p - 1)) ≡ a(n) (mod p)` for every odd prime `p` and every `n ≥ 1`.

Work in `ZMod p`. By Fermat, `x ^ (n + (p - 1)) = x ^ n` for `n ≥ 1`, and `2 ^ (p - 1) = 1`
because `p` is odd. So `j! S(n + p - 1, j) = j! S(n, j)` in `ZMod p`, and this is `0` for
`j > n` (the `j`-th difference of `x ^ n` vanishes). Hence the terms of the sums that define
`a(n + p - 1)` with `j > n` or `m > n` vanish modulo `p`, and the remaining terms are those of
`a(n)`.
-/

namespace A221077Corrected
open OMA.S_oeis_a221077

/-- `j! S(n, j) = 0` for `j > n`: the `j`-th difference of `x ^ n` vanishes. -/
lemma stir_zero {n j : ℕ} (h : n < j) : stirling2Fact n j = 0 := by
  have h1 := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℤ) h) 0
  rw [fwdDiff_iter_eq_sum_shift] at h1
  simpa [stirling2Fact] using h1

section
variable {p : ℕ} [Fact p.Prime]

/-- Fermat: `x ^ (n + (p - 1)) = x ^ n` in `ZMod p` for `n ≥ 1`. -/
lemma fermat (x : ZMod p) (n : ℕ) (hn : 1 ≤ n) : x ^ (n + (p - 1)) = x ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have : k + 1 + (p - 1) = k + p := by omega
  rw [this, pow_add, ZMod.pow_card, pow_succ]

lemma stir_mod (n j : ℕ) (hn : 1 ≤ n) :
    ((stirling2Fact (n + (p - 1)) j : ℤ) : ZMod p) = ((stirling2Fact n j : ℤ) : ZMod p) := by
  unfold stirling2Fact
  push_cast
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [fermat _ n hn]

lemma two_pow (hp2 : p ≠ 2) (k : ℕ) : (2 : ZMod p) ^ (k + (p - 1)) = 2 ^ k := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  rw [pow_add, ZMod.pow_card_sub_one_eq_one h2, mul_one]

lemma tanh_mod (hp2 : p ≠ 2) (m n : ℕ) (hn : 1 ≤ n) :
    ((tanhPowCoeff m (n + (p - 1)) : ℤ) : ZMod p) = ((tanhPowCoeff m n : ℤ) : ZMod p) := by
  unfold tanhPowCoeff
  by_cases hm : m = 0
  · have h1 : n ≠ 0 := by omega
    simp [hm, h1]
  · rw [if_neg hm, if_neg hm]
    push_cast
    have hsub : Finset.Icc m n ⊆ Finset.Icc m (n + (p - 1)) :=
      Finset.Icc_subset_Icc le_rfl (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' := (Finset.mem_Icc.mp hj).2
      have e : n + (p - 1) - j = (n - j) + (p - 1) := by omega
      rw [e, two_pow hp2, stir_mod n j hn]
    · intro j hj hj'
      have hlt : n < j := by
        simp only [Finset.mem_Icc] at hj hj'
        omega
      rw [stir_mod n j hn, stir_zero hlt]
      simp

end

end A221077Corrected

open OMA.S_oeis_a221077 A221077Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a221077.main := by
  intro p n hp hp2 hn
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  unfold a
  push_cast
  have hsub : Finset.range (n + 1) ⊆ Finset.range (n + (p - 1) + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [fermat _ n hn, tanh_mod hp2 m n hn]
  · intro m hm hm'
    have hmn : n < m := by
      simp only [Finset.mem_range] at hm hm'
      omega
    have h0 : tanhPowCoeff m n = 0 := by
      unfold tanhPowCoeff
      rw [if_neg (by omega), Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    rw [tanh_mod hp2 m n hn, h0]
    simp

