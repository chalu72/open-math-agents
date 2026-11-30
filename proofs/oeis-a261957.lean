import OMAStatements.S_oeis_a261957
import Mathlib

/-!
# A261957: Barker's recurrence and generating function (numerator sign corrected), proved

The sequence is defined by the program of the entry: a(n) = a(n-2) + inc(n mod 8) for n ≥ 7,
with increments 12, 15, 21, 12, 24, -9, -3, 6. In the two cases with a negative increment the
term a(n-2) was itself obtained by adding 12 or 24, so it is at least 12 and the truncated
subtraction of the definition is exact (`a_ge`, `step`).

* Recurrence: for n > 14 both a(n) - a(n-2) and a(n-8) - a(n-10) are inc(n mod 8).
* G.f.: the denominator is (x-1)^2 (x+1)^2 (x^2+1) (x^4+1) = 1 - x^2 - x^8 + x^10, so the
  coefficient of x^n of the product is a(n) - a(n-2) - a(n-8) + a(n-10) (with the terms of
  negative index omitted). It vanishes for n > 14 by the recurrence, and for n ≤ 14 it is
  compared with the numerator using the values a(0), ..., a(14).
-/

namespace A261957Corrected

open OMA.S_oeis_a261957 PowerSeries

/-- The increment a(n) - a(n-2), by the residue of n modulo 8. -/
def inc (r : ℕ) : ℤ :=
  if r = 0 then 12 else if r = 1 then 15 else if r = 2 then 21 else if r = 3 then 12
  else if r = 4 then 24 else if r = 5 then -9 else if r = 6 then -3 else 6

lemma a_ge (m : ℕ) (h : (m + 7) % 8 = 3 ∨ (m + 7) % 8 = 4) : 12 ≤ a (m + 7) := by
  rw [a]
  rcases h with h | h <;> simp [h]

/-- One step of the program, in the integers. -/
lemma step (m : ℕ) : (a (m + 7) : ℤ) = a (m + 5) + inc ((m + 7) % 8) := by
  have hr : (m + 7) % 8 = 0 ∨ (m + 7) % 8 = 1 ∨ (m + 7) % 8 = 2 ∨ (m + 7) % 8 = 3 ∨
      (m + 7) % 8 = 4 ∨ (m + 7) % 8 = 5 ∨ (m + 7) % 8 = 6 ∨ (m + 7) % 8 = 7 := by omega
  rw [a]
  rcases hr with h | h | h | h | h | h | h | h
  · simp [h, inc]
  · simp [h, inc]
  · simp [h, inc]
  · simp [h, inc]
  · simp [h, inc]
  · -- residue 5: a(m+5) is at least 12, so the subtraction of 9 is exact
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 6 := ⟨m - 6, by omega⟩
    have h12 : 12 ≤ a (j + 6 + 5) := a_ge (j + 4) (Or.inl (by omega))
    simp only [h, inc]
    norm_num
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 7 := ⟨m - 7, by omega⟩
    have h12 : 12 ≤ a (j + 7 + 5) := a_ge (j + 5) (Or.inr (by omega))
    simp only [h, inc]
    norm_num
    omega
  · simp [h, inc]

/-- Barker's recurrence. -/
lemma rec (n : ℕ) (hn : 14 < n) : (a n : ℤ) = a (n - 2) + a (n - 8) - a (n - 10) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 15 := ⟨n - 15, by omega⟩
  have e1 : m + 15 - 2 = m + 13 := by omega
  have e2 : m + 15 - 8 = m + 7 := by omega
  have e3 : m + 15 - 10 = m + 5 := by omega
  have h1 : (a (m + 15) : ℤ) = a (m + 13) + inc ((m + 15) % 8) := step (m + 8)
  have h2 : (a (m + 7) : ℤ) = a (m + 5) + inc ((m + 7) % 8) := step m
  have h3 : (m + 15) % 8 = (m + 7) % 8 := by omega
  rw [e1, e2, e3]
  rw [h3] at h1
  linarith

lemma lit (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℤ⟦X⟧) = C (OfNat.ofNat k) := (map_ofNat C k).symm

lemma a0 : a 0 = 1 := by decide
lemma a1 : a 1 = 3 := by decide
lemma a2 : a 2 = 9 := by decide
lemma a3 : a 3 = 12 := by decide
lemma a4 : a 4 = 24 := by decide
lemma a5 : a 5 = 12 := by decide
lemma a6 : a 6 = 24 := by decide
lemma a7 : a 7 = 18 := by decide
lemma a8 : a 8 = 36 := by decide
lemma a9 : a 9 = 33 := by decide
lemma a10 : a 10 = 57 := by decide
lemma a11 : a 11 = 45 := by decide
lemma a12 : a 12 = 81 := by decide
lemma a13 : a 13 = 36 := by decide
lemma a14 : a 14 = 78 := by decide


end A261957Corrected

open OMA.S_oeis_a261957 PowerSeries A261957Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a261957.main := by
  refine ⟨rec, ?_⟩
  rw [show ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1) : ℤ⟦X⟧) = 1 - X ^ 2 - X ^ 8 + X ^ 10 by ring,
      show (-(3 * X ^ 14 + 9 * X ^ 13 - 9 * X ^ 12 - 3 * X ^ 11 - 13 * X ^ 10 - 12 * X ^ 9 -
        11 * X ^ 8 - 6 * X ^ 7 - 15 * X ^ 4 - 9 * X ^ 3 - 8 * X ^ 2 - 3 * X - 1) : ℤ⟦X⟧) =
        1 + C 3 * X ^ 1 + C 8 * X ^ 2 + C 9 * X ^ 3 + C 15 * X ^ 4 + C 6 * X ^ 7 + C 11 * X ^ 8 +
          C 12 * X ^ 9 + C 13 * X ^ 10 + C 3 * X ^ 11 + C 9 * X ^ 12 - C 9 * X ^ 13 - C 3 * X ^ 14 by
        simp only [lit]; ring,
      show (mk (fun n => (a n : ℤ)) : ℤ⟦X⟧) * (1 - X ^ 2 - X ^ 8 + X ^ 10) =
        mk (fun n => (a n : ℤ)) - mk (fun n => (a n : ℤ)) * X ^ 2 - mk (fun n => (a n : ℤ)) * X ^ 8 +
          mk (fun n => (a n : ℤ)) * X ^ 10 by ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul_X_pow, coeff_one]
  simp only [coeff_mul_X_pow', coeff_mk]
  rcases Nat.lt_or_ge n 15 with h | h
  · interval_cases n <;>
      simp [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 15 := ⟨n - 15, by omega⟩
    have hrec := rec (m + 15) (by omega)
    have e1 : m + 15 - 2 = m + 13 := by omega
    have e2 : m + 15 - 8 = m + 7 := by omega
    have e3 : m + 15 - 10 = m + 5 := by omega
    have L2 : 2 ≤ m + 15 := by omega
    have L8 : 8 ≤ m + 15 := by omega
    have L10 : 10 ≤ m + 15 := by omega
    have N0 : ¬ (m + 15 = 0) := by omega
    have N1 : ¬ (m + 15 = 1) := by omega
    have N2 : ¬ (m + 15 = 2) := by omega
    have N3 : ¬ (m + 15 = 3) := by omega
    have N4 : ¬ (m + 15 = 4) := by omega
    have N7 : ¬ (m + 15 = 7) := by omega
    have N8 : ¬ (m + 15 = 8) := by omega
    have N9 : ¬ (m + 15 = 9) := by omega
    have N10 : ¬ (m + 15 = 10) := by omega
    have N11 : ¬ (m + 15 = 11) := by omega
    have N12 : ¬ (m + 15 = 12) := by omega
    have N13 : ¬ (m + 15 = 13) := by omega
    have N14 : ¬ (m + 15 = 14) := by omega
    rw [e1, e2, e3] at hrec
    simp only [e1, e2, e3, L2, L8, L10, N0, N1, N2, N3, N4, N7, N8, N9, N10, N11, N12, N13, N14,
      if_true, if_false, add_zero, sub_zero]
    linarith
