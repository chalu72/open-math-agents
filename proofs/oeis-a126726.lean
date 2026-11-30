import OMAStatements.S_oeis_a126726

import Mathlib

/-!
# OEIS A126726: squares with n binary digits, a(n) = A190568(n-1) - (-1)^n for n > 1

For n ≥ 2 the square k^2 has n binary digits iff 2^(n-1) ≤ k^2 < 2^n, so the count is
`(sqrt(2^n - 1) + 1) - (sqrt(2^(n-1) - 1) + 1)`. For even m, `sqrt(2^m - 1) = sqrt(2^m) - 1`
(2^m is a square); for odd m, `sqrt(2^m - 1) = sqrt(2^m)` (2^m is not a square). The two parities
of n give the term `- (-1)^n`.
-/

namespace A126726Corrected
open OMA.S_oeis_a126726


lemma sc_eq (n : ℕ) : squareCount n =
    ((Finset.range (2 ^ n)).filter (fun k => binaryDigits (k * k) = n)).card := by
  rw [← Nat.count_eq_card_filter_range]
  unfold squareCount Nat.count
  rw [List.countP_eq_length_filter]
  rfl

/-- For `n ≥ 2`, `k^2` has exactly `n` binary digits iff `2^(n-1) ≤ k^2 < 2^n`. -/
lemma digits_iff (n k : ℕ) (hn : 2 ≤ n) :
    binaryDigits (k * k) = n ↔ 2 ^ (n - 1) ≤ k * k ∧ k * k < 2 ^ n := by
  unfold binaryDigits
  rw [Nat.log2_eq_log_two]
  have e : n - 1 + 1 = n := by omega
  constructor
  · intro h
    have h1 : Nat.log 2 (k * k) = n - 1 := by omega
    have h2 := (Nat.log_eq_iff (Or.inl (by omega))).mp h1
    rw [e] at h2
    exact h2
  · rintro ⟨h1, h2⟩
    have h3 : Nat.log 2 (k * k) = n - 1 :=
      (Nat.log_eq_iff (Or.inl (by omega))).mpr ⟨h1, by rw [e]; exact h2⟩
    omega

lemma lt_iff (k M : ℕ) (hM : 1 ≤ M) : k * k < M ↔ k < Nat.sqrt (M - 1) + 1 := by
  rw [Nat.lt_succ_iff, Nat.le_sqrt]
  omega

lemma filt (n : ℕ) (hn : 2 ≤ n) :
    (Finset.range (2 ^ n)).filter (fun k => binaryDigits (k * k) = n) =
      Finset.Ico (Nat.sqrt (2 ^ (n - 1) - 1) + 1) (Nat.sqrt (2 ^ n - 1) + 1) := by
  have p1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  have p2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  rw [digits_iff n k hn]
  have e1 : 2 ^ (n - 1) ≤ k * k ↔ Nat.sqrt (2 ^ (n - 1) - 1) + 1 ≤ k := by
    rw [← not_lt, lt_iff k _ p1, not_lt]
  have e2 := lt_iff k (2 ^ n) p2
  constructor
  · rintro ⟨_, h1, h2⟩
    exact ⟨e1.mp h1, e2.mp h2⟩
  · rintro ⟨h1, h2⟩
    have h3 := e2.mpr h2
    exact ⟨lt_of_le_of_lt (Nat.le_mul_self k) h3, e1.mpr h1, h3⟩

lemma sc_formula (n : ℕ) (hn : 2 ≤ n) :
    squareCount n = (Nat.sqrt (2 ^ n - 1) + 1) - (Nat.sqrt (2 ^ (n - 1) - 1) + 1) := by
  rw [sc_eq, filt n hn, Nat.card_Ico]

lemma sqE (j : ℕ) : Nat.sqrt (2 ^ (2 * j)) = 2 ^ j := by
  have e : 2 ^ (2 * j) = 2 ^ j * 2 ^ j := by rw [two_mul, pow_add]
  rw [e]
  exact Nat.sqrt_eq (2 ^ j)

lemma sqE1 (j : ℕ) : Nat.sqrt (2 ^ (2 * j) - 1) = 2 ^ j - 1 := by
  have e : 2 ^ (2 * j) = 2 ^ j * 2 ^ j := by rw [two_mul, pow_add]
  obtain ⟨y, hy⟩ : ∃ y, 2 ^ j = y + 1 := ⟨2 ^ j - 1, by have : 1 ≤ 2 ^ j := Nat.one_le_two_pow; omega⟩
  rw [e, hy]
  symm
  rw [Nat.eq_sqrt]
  have h1 : (y + 1) * (y + 1) = y * y + 2 * y + 1 := by ring
  have h2 : y + 1 - 1 = y := by omega
  rw [h2, h1]
  constructor <;> omega

/-- `2^(2j+1)` is not a perfect square. -/
lemma not_sq (j s : ℕ) : s * s ≠ 2 ^ (2 * j + 1) := by
  intro h
  have hd : s ∣ 2 ^ (2 * j + 1) := Dvd.intro s h
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  rw [← pow_add] at h
  have := Nat.pow_right_injective (le_refl 2) h
  omega

lemma sqO (j : ℕ) : Nat.sqrt (2 ^ (2 * j + 1) - 1) = Nat.sqrt (2 ^ (2 * j + 1)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.sqrt (2 ^ (2 * j + 1)) := ⟨_, rfl⟩
  have h1 : s * s ≤ 2 ^ (2 * j + 1) := by rw [hs]; exact Nat.sqrt_le _
  have h2 : 2 ^ (2 * j + 1) < (s + 1) * (s + 1) := by rw [hs]; exact Nat.lt_succ_sqrt _
  have h3 := not_sq j s
  rw [← hs]
  symm
  rw [Nat.eq_sqrt]
  constructor <;> omega

lemma sqO_lt (j : ℕ) : Nat.sqrt (2 ^ (2 * j + 1)) < 2 ^ (j + 1) := by
  rw [Nat.sqrt_lt]
  have e : 2 ^ (j + 1) * 2 ^ (j + 1) = 2 ^ (2 * j + 1) * 2 := by ring
  rw [e]
  have : 1 ≤ 2 ^ (2 * j + 1) := Nat.one_le_two_pow
  omega

lemma sqO_ge (j : ℕ) : 2 ^ j ≤ Nat.sqrt (2 ^ (2 * j + 1)) := by
  rw [Nat.le_sqrt]
  have e : 2 ^ (2 * j + 1) = 2 ^ j * 2 ^ j * 2 := by ring
  rw [e]
  omega

lemma sc_even (i : ℕ) : squareCount (2 * i + 2) + 1 + Nat.sqrt (2 ^ (2 * i + 1)) = 2 ^ (i + 1) := by
  have hS := sc_formula (2 * i + 2) (by omega)
  have a1 : Nat.sqrt (2 ^ (2 * i + 2) - 1) = 2 ^ (i + 1) - 1 := by
    have h := sqE1 (i + 1)
    rwa [show 2 * (i + 1) = 2 * i + 2 by ring] at h
  have a2 : Nat.sqrt (2 ^ (2 * i + 2 - 1) - 1) = Nat.sqrt (2 ^ (2 * i + 1)) := by
    rw [show 2 * i + 2 - 1 = 2 * i + 1 by omega]
    exact sqO i
  rw [a1, a2] at hS
  have h1 := sqO_lt i
  have h2 : 1 ≤ 2 ^ (i + 1) := Nat.one_le_two_pow
  omega

lemma bp_even (i : ℕ) : betweenPowers (2 * i + 1) + Nat.sqrt (2 ^ (2 * i + 1)) = 2 ^ (i + 1) := by
  unfold betweenPowers
  rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, sqE]
  have h1 := sqO_lt i
  omega

lemma sc_odd (i : ℕ) : squareCount (2 * i + 3) + 2 ^ (i + 1) = Nat.sqrt (2 ^ (2 * i + 3)) + 1 := by
  have hS := sc_formula (2 * i + 3) (by omega)
  have a1 : Nat.sqrt (2 ^ (2 * i + 3) - 1) = Nat.sqrt (2 ^ (2 * i + 3)) := by
    have h := sqO (i + 1)
    rwa [show 2 * (i + 1) + 1 = 2 * i + 3 by ring] at h
  have a2 : Nat.sqrt (2 ^ (2 * i + 3 - 1) - 1) = 2 ^ (i + 1) - 1 := by
    rw [show 2 * i + 3 - 1 = 2 * (i + 1) by omega]
    exact sqE1 (i + 1)
  have ge : 2 ^ (i + 1) ≤ Nat.sqrt (2 ^ (2 * i + 3)) := by
    have h := sqO_ge (i + 1)
    rwa [show 2 * (i + 1) + 1 = 2 * i + 3 by ring] at h
  rw [a1, a2] at hS
  have h2 : 1 ≤ 2 ^ (i + 1) := Nat.one_le_two_pow
  omega

lemma bp_odd (i : ℕ) : betweenPowers (2 * i + 2) + 2 ^ (i + 1) = Nat.sqrt (2 ^ (2 * i + 3)) := by
  unfold betweenPowers
  have ge : 2 ^ (i + 1) ≤ Nat.sqrt (2 ^ (2 * i + 3)) := by
    have h := sqO_ge (i + 1)
    rwa [show 2 * (i + 1) + 1 = 2 * i + 3 by ring] at h
  have e : Nat.sqrt (2 ^ (2 * i + 2)) = 2 ^ (i + 1) := by
    have h := sqE (i + 1)
    rwa [show 2 * (i + 1) = 2 * i + 2 by ring] at h
  rw [show 2 * i + 2 + 1 = 2 * i + 3 by ring, e]
  omega

end A126726Corrected

open OMA.S_oeis_a126726 A126726Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a126726.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · have hpow : (-1 : Int) ^ (2 * i + 2) = 1 := Even.neg_one_pow ⟨i + 1, by ring⟩
    have h1 := sc_even i
    have h2 := bp_even i
    rw [hpow, show 2 * i + 2 - 1 = 2 * i + 1 by omega]
    omega
  · have e : 2 * i + 1 + 2 = 2 * i + 3 := by ring
    rw [e]
    have hpow : (-1 : Int) ^ (2 * i + 3) = -1 := Odd.neg_one_pow ⟨i + 1, by ring⟩
    have h1 := sc_odd i
    have h2 := bp_odd i
    rw [hpow, show 2 * i + 3 - 1 = 2 * i + 2 by omega]
    omega

