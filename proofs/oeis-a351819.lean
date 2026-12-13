import OMAStatements.S_oeis_a351819

import Mathlib

/-!
# OEIS A351819 (subparts in the symmetric representation of sigma): both conjectures, with 2k - 2 zeros in column k

Column k is non-zero exactly in the rows n >= k(2k - 1) with 2k - 1 dividing n, so the non-zero terms of row n
correspond to the odd divisors d of n with d(d+1)/2 <= n.
-/

namespace A351819Corrected
open OMA.S_oeis_a351819 Finset

theorem p66_subparts_pos (n k : ℕ) :
    0 < subparts n k ↔ steps n (2 * k - 1) ≠ 0 := by
  unfold subparts
  simp only
  split_ifs <;> simp_all

theorem p66_steps_ne (n j : ℕ) :
    steps n j ≠ 0 ↔ (j * (j + 1) / 2 ≤ n ∧ (n - j * (j + 1) / 2) % j = 0) := by
  unfold steps
  simp only
  split_ifs with h <;> simp_all

theorem p66_top (k : ℕ) (hk : 1 ≤ k) :
    (2 * k - 1) * (2 * k - 1 + 1) / 2 = k * (2 * k - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have h1 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
  rw [h1]
  apply Nat.div_eq_of_eq_mul_left (by norm_num)
  ring

theorem p66_char (n k : ℕ) (hk : 1 ≤ k) :
    0 < subparts n k ↔
      (k * (2 * k - 1) ≤ n ∧ (n - k * (2 * k - 1)) % (2 * k - 1) = 0) := by
  rw [p66_subparts_pos, p66_steps_ne, p66_top k hk]

theorem p66_conj2 (k n : ℕ) (hk : 1 ≤ k) (hn : firstRow k ≤ n) :
    0 < subparts n k ↔ (n - firstRow k) % (2 * k - 1) = 0 := by
  unfold firstRow at hn ⊢
  rw [p66_char n k hk]
  exact ⟨fun h => h.2, fun h => ⟨hn, h⟩⟩

theorem p66_conj1 (n : ℕ) (hn : 1 ≤ n) :
    #{k ∈ Icc 1 n | 0 < subparts n k} = representations n := by
  unfold representations
  apply Finset.card_nbij' (fun k => 2 * k - 1) (fun d => (d + 1) / 2)
  · intro k hk
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, _⟩, hp⟩ := hk
    rw [p66_char n k hk1] at hp
    obtain ⟨hle, hmod⟩ := hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors, decide_eq_true_eq]
    have hdvd : (2 * k - 1) ∣ n := by
      have h1 : (2 * k - 1) ∣ n - k * (2 * k - 1) := Nat.dvd_of_mod_eq_zero hmod
      have h2 : (2 * k - 1) ∣ k * (2 * k - 1) := Dvd.intro_left _ rfl
      have h3 : n = (n - k * (2 * k - 1)) + k * (2 * k - 1) := by omega
      rw [h3]
      exact dvd_add h1 h2
    refine ⟨⟨hdvd, by omega⟩, by omega, ⟨k - 1, by omega⟩, ?_⟩
    rw [p66_top k hk1]
    exact hle
  · intro d hd
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors,
      decide_eq_true_eq] at hd
    obtain ⟨⟨hdvd, _⟩, _, ⟨r, rfl⟩, hle⟩ := hd
    have hk : (2 * r + 1 + 1) / 2 = r + 1 := by omega
    have hm : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc]
    rw [hk, p66_char n (r + 1) (by omega), hm]
    have htop : (2 * r + 1) * (2 * r + 1 + 1) / 2 = (r + 1) * (2 * r + 1) := by
      have := p66_top (r + 1) (by omega)
      rw [hm] at this
      exact this
    rw [htop] at hle
    have hr : r + 1 ≤ (r + 1) * (2 * r + 1) := Nat.le_mul_of_pos_right _ (by omega)
    refine ⟨⟨by omega, by omega⟩, hle, ?_⟩
    apply Nat.mod_eq_zero_of_dvd
    exact Nat.dvd_sub hdvd (Dvd.intro_left _ rfl)
  · intro k hk
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hk
    simp only
    omega
  · intro d hd
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors,
      decide_eq_true_eq] at hd
    obtain ⟨_, _, ⟨r, rfl⟩, _⟩ := hd
    simp only
    omega

end A351819Corrected

open OMA.S_oeis_a351819 A351819Corrected Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a351819.main := by
  exact ⟨p66_conj1, p66_conj2⟩

