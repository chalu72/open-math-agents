import OMAStatements.S_oeis_a380680

import Mathlib

/-!
# OEIS A380680: a(n) = 2 mod 4 exactly when n is twice a square

Modulo 2 the m-th term of the generating function is x^(2 m^2): (2 - x^m)^m becomes x^(m^2) and 1/(1 - 2 x^m)
becomes 1. Hence a(n)/2 is odd exactly when n = 2 m^2.
-/

namespace A380680Corrected
open OMA.S_oeis_a380680

theorem p86_two_zero : (2 : PowerSeries (ZMod 2)) = 0 := by
  rw [(_root_.map_ofNat PowerSeries.C 2).symm, show (2 : ZMod 2) = 0 from rfl, _root_.map_zero]

theorem p86_neg_one : (-1 : PowerSeries (ZMod 2)) = 1 := by
  rw [← _root_.map_one PowerSeries.C, ← _root_.map_neg PowerSeries.C, show (-1 : ZMod 2) = 1 from rfl]

theorem p86_mapInv (m : ℕ) (hm : 1 ≤ m) :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (invOneSubTwoXpow m) = 1 := by
  ext k
  rw [PowerSeries.coeff_map, invOneSubTwoXpow, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [if_neg hk]
    split_ifs with h
    · obtain ⟨j, rfl⟩ := h
      have hj : j ≠ 0 := by
        rintro rfl
        simp at hk
      rw [Nat.mul_div_cancel_left _ (by omega), _root_.map_pow, _root_.map_ofNat,
        show (2 : ZMod 2) = 0 from rfl, _root_.zero_pow hj]
    · simp

theorem p86_mapTerm (m : ℕ) (hm : 1 ≤ m) :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (term m) = PowerSeries.X ^ (2 * m ^ 2) := by
  rw [term, _root_.map_mul, _root_.map_mul, _root_.map_pow, _root_.map_pow, _root_.map_pow, _root_.map_sub, _root_.map_pow, PowerSeries.map_X,
    _root_.map_ofNat, p86_mapInv m hm, _root_.one_pow, _root_.mul_one, p86_two_zero, _root_.zero_sub, _root_.neg_pow, p86_neg_one,
    _root_.one_pow, _root_.one_mul, ← _root_.pow_mul, ← _root_.pow_add]
  congr 1
  ring

theorem p86_coeff_mod (m n : ℕ) (hm : 1 ≤ m) :
    (((term m).coeff n : ℤ) : ZMod 2) = if n = 2 * m ^ 2 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff n) (p86_mapTerm m hm)
  rw [PowerSeries.coeff_map, PowerSeries.coeff_X_pow] at h
  exact h

theorem p86_sum_yes (n : ℕ) (hn : 1 ≤ n) (h : ∃ k : ℕ, n = 2 * k ^ 2) :
    ((∑ m ∈ Finset.Icc 1 n, (term m).coeff n : ℤ) : ZMod 2) = 1 := by
  rw [Int.cast_sum, Finset.sum_congr rfl (fun m hm => p86_coeff_mod m n
    (Finset.mem_Icc.mp hm).1)]
  obtain ⟨k, hk⟩ := h
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      omega
    · exact h0
  have hkn : k ≤ n := by nlinarith
  rw [Finset.sum_eq_single k]
  · rw [if_pos hk]
  · intro b _ hb
    rw [if_neg]
    intro hb2
    apply hb
    have h2 : b ^ 2 = k ^ 2 := by omega
    exact (Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0)) h2
  · intro hk2
    exact absurd (Finset.mem_Icc.mpr ⟨hk1, hkn⟩) hk2

theorem p86_sum_no (n : ℕ) (h : ¬ ∃ k : ℕ, n = 2 * k ^ 2) :
    ((∑ m ∈ Finset.Icc 1 n, (term m).coeff n : ℤ) : ZMod 2) = 0 := by
  rw [Int.cast_sum, Finset.sum_congr rfl (fun m hm => p86_coeff_mod m n
    (Finset.mem_Icc.mp hm).1)]
  apply Finset.sum_eq_zero
  intro m _
  rw [if_neg]
  exact fun h' => h ⟨m, h'⟩

end A380680Corrected

open OMA.S_oeis_a380680 A380680Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a380680.main := by
  intro n hn
  have hA : A380680 n = 2 * ∑ m ∈ Finset.Icc 1 n, (term m).coeff n := by
    rw [A380680, if_neg (by omega), _root_.zero_add]
  rw [hA]
  by_cases h : ∃ k : ℕ, n = 2 * k ^ 2
  · have hS := p86_sum_yes n hn h
    generalize (∑ m ∈ Finset.Icc 1 n, (term m).coeff n : ℤ) = s at hS
    have h1 : (((s - 1 : ℤ)) : ZMod 2) = 0 := by
      rw [Int.cast_sub, hS, Int.cast_one, _root_.sub_self]
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (s - 1) 2).mp h1
    push_cast at h2
    refine ⟨⟨fun _ => h, fun _ => by omega⟩, fun h' => absurd h h'⟩
  · have hS := p86_sum_no n h
    generalize (∑ m ∈ Finset.Icc 1 n, (term m).coeff n : ℤ) = s at hS
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd s 2).mp hS
    push_cast at h2
    refine ⟨⟨fun h3 => by omega, fun h3 => absurd h3 h⟩, fun _ => by omega⟩
