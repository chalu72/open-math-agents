import OMAStatements.S_oeis_a108946

import Mathlib

/-!
# OEIS A108946: Dement's four identities, with the index of A011943 in the second one shifted by one

Each sequence satisfies a linear recurrence read off from its rational generating function; d has period two, and the
bisections of a, the sequence A076139 and the sequence A011943 are all linear combinations of consecutive coefficients
of 1/(1 - 14x + x^2).
-/

namespace A108946Corrected
open OMA.S_oeis_a108946 PowerSeries

theorem dement_key (S N P : PowerSeries ℚ) (hP : PowerSeries.constantCoeff P ≠ 0)
    (hS : S = N * P⁻¹) : S * P = N := by
  rw [hS, mul_assoc, PowerSeries.inv_mul_cancel P hP, mul_one]

def dement_u : ℕ → ℚ
  | 0 => 1
  | 1 => 14
  | (n+2) => 14 * dement_u (n+1) - dement_u n

theorem dement_a_coeff (k : ℕ) :
    PowerSeries.coeff k signedSeries
      + 4 * (if 1 ≤ k then PowerSeries.coeff (k-1) signedSeries else 0)
      - 4 * (if 3 ≤ k then PowerSeries.coeff (k-3) signedSeries else 0)
      - (if 4 ≤ k then PowerSeries.coeff (k-4) signedSeries else 0)
      = (if k = 2 then 1 else 0) + (if k = 1 then 1 else 0) + (if k = 0 then 1 else 0) := by
  have h := dement_key signedSeries (PowerSeries.X^2+PowerSeries.X+1)
    ((1-PowerSeries.X)*(PowerSeries.X+1)*(PowerSeries.X^2+4*PowerSeries.X+1)) (by simp) rfl
  have e : signedSeries * ((1-PowerSeries.X)*(PowerSeries.X+1)*(PowerSeries.X^2+4*PowerSeries.X+1))
      = signedSeries + PowerSeries.C (4:ℚ) * (signedSeries * PowerSeries.X ^ 1)
        - PowerSeries.C (4:ℚ) * (signedSeries * PowerSeries.X ^ 3)
        - signedSeries * PowerSeries.X ^ 4 := by
    simp only [map_ofNat]; ring
  rw [e] at h
  have h2 := congrArg (PowerSeries.coeff k) h
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, PowerSeries.coeff_X, PowerSeries.coeff_one] at h2
  exact h2

theorem dement_tri_coeff (k : ℕ) :
    PowerSeries.coeff k triangularSeries
      - 15 * (if 1 ≤ k then PowerSeries.coeff (k-1) triangularSeries else 0)
      + 15 * (if 2 ≤ k then PowerSeries.coeff (k-2) triangularSeries else 0)
      - (if 3 ≤ k then PowerSeries.coeff (k-3) triangularSeries else 0)
      = (if k = 1 then 1 else 0) := by
  have h := dement_key triangularSeries PowerSeries.X
    ((1-PowerSeries.X)*(1-14*PowerSeries.X+PowerSeries.X^2)) (by simp) rfl
  have e : triangularSeries * ((1-PowerSeries.X)*(1-14*PowerSeries.X+PowerSeries.X^2))
      = triangularSeries - PowerSeries.C (15:ℚ) * (triangularSeries * PowerSeries.X ^ 1)
        + PowerSeries.C (15:ℚ) * (triangularSeries * PowerSeries.X ^ 2)
        - triangularSeries * PowerSeries.X ^ 3 := by
    simp only [map_ofNat]; ring
  rw [e] at h
  have h2 := congrArg (PowerSeries.coeff k) h
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X] at h2
  exact h2

theorem dement_dev_coeff (k : ℕ) :
    PowerSeries.coeff k deviationSeries
      - 14 * (if 1 ≤ k then PowerSeries.coeff (k-1) deviationSeries else 0)
      + (if 2 ≤ k then PowerSeries.coeff (k-2) deviationSeries else 0)
      = (if k = 0 then 1 else 0) - 7 * (if k = 1 then 1 else 0) := by
  have h := dement_key deviationSeries (1-7*PowerSeries.X)
    (1-14*PowerSeries.X+PowerSeries.X^2) (by simp) rfl
  have e : deviationSeries * (1-14*PowerSeries.X+PowerSeries.X^2)
      = deviationSeries - PowerSeries.C (14:ℚ) * (deviationSeries * PowerSeries.X ^ 1)
        + deviationSeries * PowerSeries.X ^ 2 := by
    simp only [map_ofNat]; ring
  have e2 : (1-7*PowerSeries.X : PowerSeries ℚ) = 1 - PowerSeries.C (7:ℚ) * PowerSeries.X := by
    simp only [map_ofNat]
  rw [e, e2] at h
  have h2 := congrArg (PowerSeries.coeff k) h
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X, PowerSeries.coeff_one] at h2
  exact h2

theorem dement_dev (n : ℕ) :
    PowerSeries.coeff (n+1) deviationSeries = dement_u (n+1) - 7 * dement_u n ∧
    PowerSeries.coeff (n+2) deviationSeries = dement_u (n+2) - 7 * dement_u (n+1) := by
  have h0 := dement_dev_coeff 0
  have h1 := dement_dev_coeff 1
  have h2 := dement_dev_coeff 2
  simp at h0 h1 h2
  induction n with
  | zero =>
    simp only [dement_u]
    constructor <;> linarith
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have r := dement_dev_coeff (n+3)
    simp at r
    have u3 : dement_u (n+3) = 14 * dement_u (n+2) - dement_u (n+1) := rfl
    have u2 : dement_u (n+2) = 14 * dement_u (n+1) - dement_u n := rfl
    rw [u3]
    linarith [ih.1, ih.2]

theorem dement_tri (n : ℕ) :
    12 * PowerSeries.coeff n triangularSeries = dement_u (n+1) - 13 * dement_u n - 1 ∧
    12 * PowerSeries.coeff (n+1) triangularSeries = dement_u (n+2) - 13 * dement_u (n+1) - 1 ∧
    12 * PowerSeries.coeff (n+2) triangularSeries = dement_u (n+3) - 13 * dement_u (n+2) - 1 := by
  have h0 := dement_tri_coeff 0
  have h1 := dement_tri_coeff 1
  have h2 := dement_tri_coeff 2
  simp at h0 h1 h2
  induction n with
  | zero =>
    simp only [dement_u, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  | succ n ih =>
    refine ⟨ih.2.1, ih.2.2, ?_⟩
    have r := dement_tri_coeff (n+3)
    simp at r
    have u4 : dement_u (n+4) = 14 * dement_u (n+3) - dement_u (n+2) := rfl
    have u3 : dement_u (n+3) = 14 * dement_u (n+2) - dement_u (n+1) := rfl
    have u2 : dement_u (n+2) = 14 * dement_u (n+1) - dement_u n := rfl
    rw [u4]
    linarith [ih.1, ih.2.1, ih.2.2]

theorem dement_d_step (n : ℕ) : d (n+2) = d n := by
  have r := dement_a_coeff (n+4)
  simp at r
  unfold d a
  linarith

theorem dement_d (n : ℕ) : d (2*n) = -2 ∧ d (2*n+1) = -1 := by
  induction n with
  | zero =>
    have h0 := dement_a_coeff 0
    have h1 := dement_a_coeff 1
    have h2 := dement_a_coeff 2
    have h3 := dement_a_coeff 3
    simp at h0 h1 h2 h3
    unfold d a
    simp only [Nat.mul_zero, Nat.zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    constructor <;> linarith
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 by ring, show 2*n+2+1 = (2*n+1)+2 by ring,
      dement_d_step, dement_d_step]
    exact ih

theorem dement_a (n : ℕ) : a (2*n) = dement_u (n+1) - 13 * dement_u n ∧
    2 * a (2*n+1) = 1 - dement_u (n+1) + 7 * dement_u n := by
  induction n with
  | zero =>
    have h0 := dement_a_coeff 0
    have h1 := dement_a_coeff 1
    simp at h0 h1
    simp only [dement_u, a, Nat.mul_zero, Nat.zero_add,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    constructor <;> linarith
  | succ n ih =>
    have d0 := (dement_d n).1
    have d1 := (dement_d n).2
    unfold d at d0 d1
    rw [show 2*n+1+1 = 2*(n+1) by ring, show 2*n+1+2 = 2*(n+1)+1 by ring] at d1
    rw [show 2*n+1 = 2*n+1 by rfl, show 2*n+2 = 2*(n+1) by ring] at d0
    have u2 : dement_u (n+2) = 14 * dement_u (n+1) - dement_u n := rfl
    rw [u2]
    constructor <;> linarith [ih.1, ih.2]

end A108946Corrected

open OMA.S_oeis_a108946 A108946Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a108946.main := by
  intro n
  have hd := dement_d n
  have ha := dement_a n
  have ht := (dement_tri n).1
  have hv := (dement_dev n).1
  have c0 : c (2*n) = d (2*n) + 2 * a (2*n) := by unfold c d; ring
  have c1 : c (2*n+1) = d (2*n+1) + 2 * a (2*n+1) := by unfold c d; ring
  have tv : triangular n = PowerSeries.coeff n triangularSeries := rfl
  have dv : deviation (n+2) = PowerSeries.coeff (n+1) deviationSeries := rfl
  refine ⟨?_, ?_, hd.1, hd.2⟩
  · rw [c0, tv, hd.1]; linarith [ha.1]
  · rw [c1, dv, hd.2, hv]; linarith [ha.2]
