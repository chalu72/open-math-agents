import OMAStatements.S_oeis_a100434

import Mathlib

/-!
# OEIS A100434: Dement's relations with b(2n) = -c(2n+1)

The g.f. is the series of an explicit sequence with u(n+4) = -6u(n+2) - u(n); the relations follow from identities
between four sequences with x(n+2) = 6x(n+1) - x(n).
-/

namespace A100434Corrected
open OMA.S_oeis_a100434 PowerSeries

/-- The coefficients of the generating function, as an integer sequence. -/
def p22u : ℕ → ℤ
  | 0 => 3
  | 1 => 4
  | 2 => -17
  | 3 => -24
  | (n + 4) => -6 * p22u (n + 2) - p22u n

lemma p22_lit (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k) :=
  (map_ofNat C k).symm

lemma p22_D_mul :
    (1 + 6 * X ^ 2 + X ^ 4 : ℚ⟦X⟧) * PowerSeries.mk (fun n => (p22u n : ℚ)) = (1 + X) * (3 + X) := by
  rw [show (1 + 6 * X ^ 2 + X ^ 4 : ℚ⟦X⟧) * PowerSeries.mk (fun n => (p22u n : ℚ))
        = PowerSeries.mk (fun n => (p22u n : ℚ)) + C 6 * (X ^ 2 * PowerSeries.mk (fun n => (p22u n : ℚ)))
          + X ^ 4 * PowerSeries.mk (fun n => (p22u n : ℚ)) by simp only [p22_lit]; ring,
      show ((1 + X) * (3 + X) : ℚ⟦X⟧) = C 3 + C 4 * X + X ^ 2 by
        rw [show (C 3 : ℚ⟦X⟧) = 3 from map_ofNat C 3, show (C 4 : ℚ⟦X⟧) = 4 from map_ofNat C 4]; ring]
  ext n
  simp only [map_add, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_C, coeff_X, coeff_X_pow]
  rcases n with _ | _ | _ | _ | n
  · norm_num [p22u]
  · norm_num [p22u]
  · norm_num [p22u]
  · norm_num [p22u]
  · have e2 : n + 1 + 1 + 1 + 1 - 2 = n + 2 := by omega
    have e4 : n + 1 + 1 + 1 + 1 - 4 = n := by omega
    have i2 : 2 ≤ n + 1 + 1 + 1 + 1 := by omega
    have i4 : 4 ≤ n + 1 + 1 + 1 + 1 := by omega
    have j0 : ¬ (n + 1 + 1 + 1 + 1 = 0) := by omega
    have j1 : ¬ (n + 1 + 1 + 1 + 1 = 1) := by omega
    have j2 : ¬ (n + 1 + 1 + 1 + 1 = 2) := by omega
    rw [show p22u (n + 1 + 1 + 1 + 1) = -6 * p22u (n + 2) - p22u n from p22u.eq_5 n]
    simp only [e2, e4, if_pos i2, if_pos i4, if_neg j0, if_neg j1, if_neg j2]
    push_cast
    ring

lemma p22_A_eq : A = PowerSeries.mk (fun n => (p22u n : ℚ)) := by
  have h0 : constantCoeff (1 + 6 * X ^ 2 + X ^ 4 : ℚ⟦X⟧) ≠ 0 := by simp [p22_lit]
  unfold A
  rw [← p22_D_mul, mul_comm, ← mul_assoc, PowerSeries.inv_mul_cancel _ h0, one_mul]

lemma p22_coeff (n : ℕ) : coeff n A = (p22u n : ℚ) := by
  rw [p22_A_eq, coeff_mk]

lemma p22_h1 : ∀ m : ℕ, nsw m + s75870 m = s1541 (m + 1) ∧
    nsw (m + 1) + s75870 (m + 1) = s1541 (m + 2) := by
  intro m
  induction m with
  | zero => decide
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [show nsw (k + 1 + 1) = 6 * nsw (k + 1) - nsw k from rfl,
      show s75870 (k + 1 + 1) = 6 * s75870 (k + 1) - s75870 k from rfl,
      show s1541 (k + 1 + 2) = 6 * s1541 (k + 2) - s1541 (k + 1) from rfl]
    linarith [ih.1, ih.2]

lemma p22_h2 : ∀ m : ℕ, s5319 (m + 1) = nsw m + s1541 (m + 1) ∧
    s5319 (m + 2) = nsw (m + 1) + s1541 (m + 2) := by
  intro m
  induction m with
  | zero => decide
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [show nsw (k + 1 + 1) = 6 * nsw (k + 1) - nsw k from rfl,
      show s5319 (k + 1 + 2) = 6 * s5319 (k + 2) - s5319 (k + 1) from rfl,
      show s1541 (k + 1 + 2) = 6 * s1541 (k + 2) - s1541 (k + 1) from rfl]
    linarith [ih.1, ih.2]

lemma p22_ev75 : ∀ m : ℕ, s75870 m % 2 = 0 ∧ s75870 (m + 1) % 2 = 0 := by
  intro m
  induction m with
  | zero => decide
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [show s75870 (k + 1 + 1) = 6 * s75870 (k + 1) - s75870 k from rfl]
    omega

lemma p22_ev53 : ∀ m : ℕ, s5319 m % 2 = 0 ∧ s5319 (m + 1) % 2 = 0 := by
  intro m
  induction m with
  | zero => decide
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [show s5319 (k + 1 + 1) = 6 * s5319 (k + 1) - s5319 k from rfl]
    omega

lemma p22_u : ∀ m : ℕ,
    (p22u (2 * m) = (-1) ^ m * s1541 (m + 1) ∧ p22u (2 * m + 1) = (-1) ^ m * s5319 (m + 1)) ∧
    (p22u (2 * m + 2) = (-1) ^ (m + 1) * s1541 (m + 2) ∧
      p22u (2 * m + 3) = (-1) ^ (m + 1) * s5319 (m + 2)) := by
  intro m
  induction m with
  | zero => decide
  | succ k ih =>
    refine ⟨ih.2, ?_, ?_⟩
    · rw [show p22u (2 * (k + 1) + 2) = -6 * p22u (2 * k + 2) - p22u (2 * k) from rfl,
        show s1541 (k + 1 + 2) = 6 * s1541 (k + 2) - s1541 (k + 1) from rfl, ih.1.1, ih.2.1]
      ring
    · rw [show p22u (2 * (k + 1) + 3) = -6 * p22u (2 * k + 3) - p22u (2 * k + 1) from rfl,
        show s5319 (k + 1 + 2) = 6 * s5319 (k + 2) - s5319 (k + 1) from rfl, ih.1.2, ih.2.2]
      ring

lemma p22_c_even (m : ℕ) : c (2 * m) = (-1) ^ m * nsw m := by
  unfold c
  rw [if_pos (by omega), show 2 * m / 2 = m by omega]

lemma p22_c_odd (m : ℕ) : c (2 * m + 1) = (-1) ^ (m + 1) * s1541 (m + 1) := by
  unfold c
  rw [if_neg (by omega), show (2 * m + 1) / 2 = m by omega]

lemma p22_d_even (m : ℕ) : d (2 * m) = (-1) ^ m * s75870 m := by
  unfold d
  rw [if_pos (by omega), show 2 * m / 2 = m by omega]

lemma p22_d_odd (m : ℕ) : d (2 * m + 1) = (-1) ^ m * s5319 (m + 1) := by
  unfold d
  rw [if_neg (by omega), show (2 * m + 1) / 2 = m by omega]

lemma p22_key_even (m : ℕ) :
    c (2 * m) + d (2 * m) = e (2 * m) + f (2 * m) ∧
    e (2 * m) + f (2 * m) = g (2 * m) + p22u (2 * m) ∧
    c (2 * m) + d (2 * m) = b (2 * m) := by
  have h1 := (p22_h1 m).1
  have h2 := (p22_h2 m).1
  have h3 := (p22_ev75 m).1
  have h4 := (p22_ev53 m).2
  have hu := (p22_u m).1.1
  unfold b e f g
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), show 2 * (2 * m / 2) + 1 = 2 * m + 1 by omega,
    p22_c_even, p22_d_even, p22_d_odd, p22_c_odd, hu, pow_succ]
  rcases neg_one_pow_eq_or ℤ m with h | h <;> rw [h] <;> omega

lemma p22_key_odd (m : ℕ) :
    c (2 * m + 1) + d (2 * m + 1) = e (2 * m + 1) + f (2 * m + 1) ∧
    e (2 * m + 1) + f (2 * m + 1) = g (2 * m + 1) + p22u (2 * m + 1) ∧
    c (2 * m + 1) + d (2 * m + 1) = b (2 * m + 1) := by
  have h1 := (p22_h1 m).1
  have h2 := (p22_h2 m).1
  have h3 := (p22_ev75 m).1
  have h4 := (p22_ev53 m).2
  have hu := (p22_u m).1.2
  unfold b e f g
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show 2 * ((2 * m + 1) / 2) + 1 = 2 * m + 1 by omega, show 2 * m + 1 - 1 = 2 * m by omega,
    p22_c_even, p22_d_even, p22_d_odd, p22_c_odd, hu, pow_succ]
  rcases neg_one_pow_eq_or ℤ m with h | h <;> rw [h] <;> omega

lemma p22_key (n : ℕ) :
    c n + d n = e n + f n ∧ e n + f n = g n + p22u n ∧ c n + d n = b n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact p22_key_even m
  · exact p22_key_odd m

end A100434Corrected

open OMA.S_oeis_a100434 A100434Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a100434.main := by
  intro n
  obtain ⟨k1, k2, k3⟩ := p22_key n
  rw [p22_coeff]
  refine ⟨?_, ?_, ?_⟩
  · rw [k1]
  · rw [k2]; push_cast; ring
  · rw [k3]

