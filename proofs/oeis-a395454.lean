import OMAStatements.S_oeis_a395454

import Mathlib

/-!
# OEIS A395454: recurrence for the binomial transform of second-order Eulerian polynomials

The row polynomial is a binomial transform of reversed second-order Eulerian polynomials; the recurrence is a finite polynomial identity.
-/

namespace A395454Corrected
open OMA.S_oeis_a395454

lemma se_E (n k : ℕ) : eulerian2 (n + 1) (k + 1) = if k ≤ n then
    ((k : ℤ) + 2) * eulerian2 n (k + 1) + (2 * (n : ℤ) - (k : ℤ)) * eulerian2 n k else 0 := rfl

lemma se_E0 (n : ℕ) : eulerian2 (n + 1) 0 = eulerian2 n 0 := rfl

lemma se_E00 : eulerian2 0 0 = 1 := rfl

/-- The second-order Eulerian numbers vanish beyond the row. -/
lemma se_ez (j i : ℕ) (h : j < i) : eulerian2 j i = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  cases j with
  | zero => rfl
  | succ j => rw [se_E, if_neg (by omega)]

/-- The reversed second-order Eulerian polynomials, by their differential recurrence. -/
noncomputable def seB : ℕ → Polynomial ℤ
  | 0 => 1
  | j + 1 => (Polynomial.X + Polynomial.C (j : ℤ) * (1 + Polynomial.X)) * seB j +
      (Polynomial.X - Polynomial.X ^ 2) * Polynomial.derivative (seB j)

lemma se_Bs (j : ℕ) : seB (j + 1) = (Polynomial.X + Polynomial.C (j : ℤ) * (1 + Polynomial.X)) * seB j +
    (Polynomial.X - Polynomial.X ^ 2) * Polynomial.derivative (seB j) := rfl

lemma se_rc0 (p : Polynomial ℤ) (j : ℕ) :
    ((Polynomial.X + Polynomial.C (j : ℤ) * (1 + Polynomial.X)) * p +
      (Polynomial.X - Polynomial.X ^ 2) * Polynomial.derivative p).coeff 0 = (j : ℤ) * p.coeff 0 := by
  have hq : (Polynomial.X + Polynomial.C (j : ℤ) * (1 + Polynomial.X)) * p +
      (Polynomial.X - Polynomial.X ^ 2) * Polynomial.derivative p =
      Polynomial.X * (p + Polynomial.C (j : ℤ) * p + Polynomial.derivative p -
        Polynomial.X * Polynomial.derivative p) + Polynomial.C (j : ℤ) * p := by ring
  rw [hq, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul, zero_add]

lemma se_rc (p : Polynomial ℤ) (j e : ℕ) :
    ((Polynomial.X + Polynomial.C (j : ℤ) * (1 + Polynomial.X)) * p +
      (Polynomial.X - Polynomial.X ^ 2) * Polynomial.derivative p).coeff (e + 1) =
      ((j : ℤ) + 1 - (e : ℤ)) * p.coeff e + ((j : ℤ) + (e : ℤ) + 1) * p.coeff (e + 1) := by
  have hq : (Polynomial.X + Polynomial.C (j : ℤ) * (1 + Polynomial.X)) * p +
      (Polynomial.X - Polynomial.X ^ 2) * Polynomial.derivative p =
      Polynomial.X * (p + Polynomial.C (j : ℤ) * p + Polynomial.derivative p -
        Polynomial.X * Polynomial.derivative p) + Polynomial.C (j : ℤ) * p := by ring
  rw [hq, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_derivative]
  cases e with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero]
    push_cast
    ring
  | succ e =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

/-- The coefficients of `seB j` are the second-order Eulerian numbers of row `j`, reversed. -/
lemma se_Bc : ∀ j d : ℕ, (seB j).coeff d = if d ≤ j then eulerian2 j (j - d) else 0 := by
  intro j
  induction j with
  | zero =>
    intro d
    show (1 : Polynomial ℤ).coeff d = _
    rw [Polynomial.coeff_one]
    rcases d with _ | d
    · simp [se_E00]
    · simp
  | succ j ih =>
    intro d
    rw [se_Bs]
    rcases d with _ | e
    · rw [se_rc0, ih 0, if_pos (Nat.zero_le _), if_pos (Nat.zero_le _), Nat.sub_zero, Nat.sub_zero,
        se_E, if_pos le_rfl, se_ez j (j + 1) (by omega)]
      ring
    · rw [se_rc, ih e, ih (e + 1)]
      rcases Nat.lt_trichotomy e j with h | h | h
      · obtain ⟨s, rfl⟩ : ∃ s, j = e + s + 1 := ⟨j - e - 1, by omega⟩
        rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
          show e + s + 1 - e = s + 1 by omega, show e + s + 1 - (e + 1) = s by omega,
          show e + s + 1 + 1 - (e + 1) = s + 1 by omega, se_E (e + s + 1) s, if_pos (by omega)]
        push_cast
        ring
      · subst h
        rw [if_pos le_rfl, if_neg (by omega), if_pos le_rfl, Nat.sub_self, Nat.sub_self, se_E0]
        ring
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        ring

/-- The weights of the binomial transform. -/
noncomputable def seC (N j : ℕ) : Polynomial ℤ :=
  (N.choose j : Polynomial ℤ) * (-Polynomial.X) ^ (N - j)

lemma se_c_gt (N j : ℕ) (h : N < j) : seC N j = 0 := by
  unfold seC
  rw [Nat.choose_eq_zero_of_lt h]
  simp

lemma se_c0 (N : ℕ) : seC (N + 1) 0 = (-Polynomial.X) * seC N 0 := by
  unfold seC
  rw [Nat.choose_zero_right, Nat.choose_zero_right, Nat.sub_zero, Nat.sub_zero, pow_succ]
  ring

lemma se_cP0 (j d : ℕ) :
    seC (j + d + 1 + 1) (j + 1) = seC (j + d + 1) j + (-Polynomial.X) * seC (j + d + 1) (j + 1) := by
  unfold seC
  rw [show j + d + 1 + 1 - (j + 1) = d + 1 by omega, show j + d + 1 - j = d + 1 by omega,
    show j + d + 1 - (j + 1) = d by omega, Nat.choose_succ_succ' (j + d + 1) j]
  push_cast
  ring

/-- Pascal's rule for the weights. -/
lemma se_cP (M j : ℕ) (h : j ≤ M + 1) :
    seC (M + 1 + 1) (j + 1) = seC (M + 1) j + (-Polynomial.X) * seC (M + 1) (j + 1) := by
  rcases Nat.lt_or_ge j (M + 1) with h1 | h1
  · obtain ⟨d, rfl⟩ : ∃ d, M = j + d := ⟨M - j, by omega⟩
    exact se_cP0 j d
  · have h2 : j = M + 1 := by omega
    subst h2
    rw [se_c_gt (M + 1) (M + 1 + 1) (by omega)]
    unfold seC
    simp

lemma se_K (j d : ℕ) : ((j + d + 1).choose j : Polynomial ℤ) * ((d : Polynomial ℤ) + 1) =
    ((j : Polynomial ℤ) + (d : Polynomial ℤ) + 1) * ((j + d).choose j : Polynomial ℤ) := by
  have h := Nat.choose_mul_succ_eq (j + d) j
  rw [show j + d + 1 - j = d + 1 by omega] at h
  have h' := congrArg (Nat.cast : ℕ → Polynomial ℤ) h
  push_cast at h'
  linear_combination -h'

lemma se_K1 (M j : ℕ) (h : j ≤ M + 1) : (j : Polynomial ℤ) * seC (M + 1) j =
    ((M : Polynomial ℤ) + 1) * seC (M + 1) j + ((M : Polynomial ℤ) + 1) * Polynomial.X * seC M j := by
  rcases Nat.lt_or_ge j (M + 1) with h1 | h1
  · obtain ⟨d, rfl⟩ : ∃ d, M = j + d := ⟨M - j, by omega⟩
    unfold seC
    rw [show j + d + 1 - j = d + 1 by omega, Nat.add_sub_cancel_left]
    have hk := se_K j d
    push_cast
    linear_combination (Polynomial.X * (-Polynomial.X) ^ d) * hk
  · have h2 : j = M + 1 := by omega
    subst h2
    rw [se_c_gt M (M + 1) (by omega)]
    push_cast
    ring

lemma se_K2 (M j : ℕ) (h : j ≤ M + 1) :
    Polynomial.derivative (seC (M + 1) j) = -(((M : Polynomial ℤ) + 1) * seC M j) := by
  rcases Nat.lt_or_ge j (M + 1) with h1 | h1
  · obtain ⟨d, rfl⟩ : ∃ d, M = j + d := ⟨M - j, by omega⟩
    unfold seC
    rw [show j + d + 1 - j = d + 1 by omega, Nat.add_sub_cancel_left]
    have hk := se_K j d
    have hC : Polynomial.C (((d + 1 : ℕ)) : ℤ) = (d : Polynomial ℤ) + 1 := by simp
    simp only [Polynomial.derivative_mul, Polynomial.derivative_natCast, Polynomial.derivative_pow,
      Polynomial.derivative_neg, Polynomial.derivative_X, zero_mul, zero_add]
    rw [hC, Nat.add_sub_cancel]
    push_cast
    linear_combination (-(-Polynomial.X) ^ d) * hk
  · have h2 : j = M + 1 := by omega
    subst h2
    rw [se_c_gt M (M + 1) (by omega)]
    unfold seC
    simp

/-- The identity for one term of the binomial transform. -/
lemma se_tm (M j : ℕ) (h : j ≤ M + 1) : seC (M + 1) j * seB (j + 1) =
    Polynomial.X * (seC (M + 1) j * seB j) +
      (1 + Polynomial.X) * (((M : Polynomial ℤ) + 1) * (seC (M + 1) j * seB j) +
        ((M : Polynomial ℤ) + 1) * Polynomial.X * (seC M j * seB j)) +
      (Polynomial.X - Polynomial.X ^ 2) * (Polynomial.derivative (seC (M + 1) j * seB j) +
        ((M : Polynomial ℤ) + 1) * (seC M j * seB j)) := by
  have hC : Polynomial.C (j : ℤ) = (j : Polynomial ℤ) := by simp
  rw [se_Bs, Polynomial.derivative_mul, se_K2 M j h, hC]
  linear_combination ((1 + Polynomial.X) * seB j) * se_K1 M j h

/-- The binomial transform. -/
noncomputable def sePS (N : ℕ) : Polynomial ℤ := ∑ j ∈ Finset.range (N + 1), seC N j * seB j

lemma se_ext (N : ℕ) : ∑ j ∈ Finset.range (N + 1 + 1), seC N j * seB j = sePS N := by
  rw [Finset.sum_range_succ, se_c_gt N (N + 1) (by omega), zero_mul, add_zero]
  rfl

lemma se_s1 (M : ℕ) : sePS (M + 1 + 1) = (-Polynomial.X) * sePS (M + 1) +
    ∑ j ∈ Finset.range (M + 1 + 1), seC (M + 1) j * seB (j + 1) := by
  have hL : sePS (M + 1 + 1) = ∑ j ∈ Finset.range (M + 1 + 1), seC (M + 1 + 1) (j + 1) * seB (j + 1) +
      seC (M + 1 + 1) 0 * seB 0 := Finset.sum_range_succ' _ _
  have hR : sePS (M + 1) = ∑ j ∈ Finset.range (M + 1 + 1), seC (M + 1) (j + 1) * seB (j + 1) +
      seC (M + 1) 0 * seB 0 := by
    rw [← se_ext]
    exact Finset.sum_range_succ' _ _
  have e1 : ∑ j ∈ Finset.range (M + 1 + 1), seC (M + 1 + 1) (j + 1) * seB (j + 1) =
      ∑ j ∈ Finset.range (M + 1 + 1), seC (M + 1) j * seB (j + 1) +
        (-Polynomial.X) * ∑ j ∈ Finset.range (M + 1 + 1), seC (M + 1) (j + 1) * seB (j + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [se_cP M j (by have := Finset.mem_range.mp hj; omega)]
    ring
  rw [hL, hR, e1, se_c0]
  ring

lemma se_s2 (M : ℕ) : ∑ j ∈ Finset.range (M + 1 + 1), seC (M + 1) j * seB (j + 1) =
    Polynomial.X * sePS (M + 1) +
      (1 + Polynomial.X) * (((M : Polynomial ℤ) + 1) * sePS (M + 1) +
        ((M : Polynomial ℤ) + 1) * Polynomial.X * sePS M) +
      (Polynomial.X - Polynomial.X ^ 2) * (Polynomial.derivative (sePS (M + 1)) +
        ((M : Polynomial ℤ) + 1) * sePS M) := by
  rw [← se_ext M]
  unfold sePS
  simp only [Polynomial.derivative_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  linear_combination se_tm M j (by have := Finset.mem_range.mp hj; omega)

/-- The recurrence of the binomial transform. -/
lemma se_rec (M : ℕ) : sePS (M + 1 + 1) =
    ((M : Polynomial ℤ) + 1) * (1 + Polynomial.X) * sePS (M + 1) +
      (Polynomial.X - Polynomial.X ^ 2) * Polynomial.derivative (sePS (M + 1)) +
      2 * ((M : Polynomial ℤ) + 1) * Polynomial.X * sePS M := by
  rw [se_s1, se_s2]
  ring

lemma se_csb (n j : ℕ) : seC n j = Polynomial.C (signedBinomial n j) * Polynomial.X ^ (n - j) := by
  unfold seC signedBinomial
  rw [neg_pow]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

lemma se_pSc (n k : ℕ) : (sePS n).coeff k = ∑ j ∈ Finset.range (n + 1), signedBinomial n j *
    (if n - j ≤ k then (if k - (n - j) ≤ j then eulerian2 j (j - (k - (n - j))) else 0) else 0) := by
  unfold sePS
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [se_csb, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', se_Bc]

lemma se_rowc (n k : ℕ) : (rowPolynomial n).coeff k = if k ≤ n then triangle n k else 0 := by
  unfold rowPolynomial
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- The row polynomial is the binomial transform of the reversed Eulerian polynomials. -/
lemma se_row (n : ℕ) : rowPolynomial n = sePS n := by
  ext k
  rw [se_rowc, se_pSc]
  by_cases hk : k ≤ n
  · rw [if_pos hk]
    unfold triangle
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    by_cases h1 : n - j ≤ k
    · rw [if_pos h1, if_pos (by omega), show j - (k - (n - j)) = n - k by omega]
    · rw [if_neg h1, se_ez j (n - k) (by omega)]
  · rw [if_neg hk]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [if_pos (by omega), if_neg (by omega), mul_zero]

end A395454Corrected

open OMA.S_oeis_a395454 A395454Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a395454.main := by
  intro n hn
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 1 + 1 := ⟨n - 2, by omega⟩
  unfold recurrenceRHS
  rw [show M + 1 + 1 - 1 = M + 1 by omega, show M + 1 + 1 - 2 = M by omega]
  simp only [se_row]
  rw [se_rec]
  push_cast
  ring

