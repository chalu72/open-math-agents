import OMAStatements.S_oeis_a168494

import Mathlib

/-!
# OEIS A168494: Mathar's recurrence for weighted Dyck walks, with a(n-1) in place of the repeated a(n-2)

The walk counts are coefficients of an algebraic series F; its quadratic equation gives a first-order ODE whose coefficients are the recurrence.
-/

namespace A168494Corrected
open OMA.S_oeis_a168494

open PowerSeries in
/-- Iteration converging X-adically to the series F with 3X(1-X)F^2 - (1+X)F + (1-X) = 0. -/
noncomputable def wk_fi : ℕ → ℚ⟦X⟧
  | 0 => 0
  | k + 1 => (1 - X) + 3 * X * (1 - X) * wk_fi k ^ 2 - X * wk_fi k

open PowerSeries in
lemma wk_fi_succ (k : ℕ) :
    wk_fi (k + 1) = (1 - X) + 3 * X * (1 - X) * wk_fi k ^ 2 - X * wk_fi k := rfl

open PowerSeries in
lemma wk_fi_d : ∀ k, (X : ℚ⟦X⟧) ^ k ∣ wk_fi (k + 1) - wk_fi k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have e : wk_fi (k + 2) - wk_fi (k + 1) =
        X * ((wk_fi (k + 1) - wk_fi k) * (3 * (1 - X) * (wk_fi (k + 1) + wk_fi k) - 1)) := by
      rw [wk_fi_succ (k + 1), wk_fi_succ k]
      ring
    rw [e, pow_succ']
    exact mul_dvd_mul_left X (Dvd.dvd.mul_right ih _)

open PowerSeries in
lemma wk_fi_stab (n : ℕ) : ∀ m, n + 1 ≤ m → coeff n (wk_fi m) = coeff n (wk_fi (n + 1)) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [← ih]
    have h1 : (X : ℚ⟦X⟧) ^ (n + 1) ∣ wk_fi (m + 1) - wk_fi m :=
      dvd_trans (pow_dvd_pow _ (by omega)) (wk_fi_d m)
    have h2 := (X_pow_dvd_iff.mp h1) n (by omega)
    rw [map_sub] at h2
    linarith

open PowerSeries in
noncomputable def wk_F : ℚ⟦X⟧ := PowerSeries.mk fun n => coeff n (wk_fi (n + 1))

open PowerSeries in
lemma wk_F_dvd (n : ℕ) : (X : ℚ⟦X⟧) ^ (n + 1) ∣ wk_F - wk_fi (n + 1) := by
  rw [X_pow_dvd_iff]
  intro j hj
  rw [map_sub, wk_F, coeff_mk, wk_fi_stab j (n + 1) (by omega)]
  simp

open PowerSeries in
lemma wk_F_eq : wk_F = (1 - X) + 3 * X * (1 - X) * wk_F ^ 2 - X * wk_F := by
  ext n
  have h1 := wk_F_dvd n
  have h2 : (X : ℚ⟦X⟧) ^ (n + 1) ∣
      ((1 - X) + 3 * X * (1 - X) * wk_F ^ 2 - X * wk_F) - wk_fi (n + 2) := by
    have e : ((1 - X) + 3 * X * (1 - X) * wk_F ^ 2 - X * wk_F) - wk_fi (n + 2) =
        (wk_F - wk_fi (n + 1)) * (3 * X * (1 - X) * (wk_F + wk_fi (n + 1)) - X) := by
      rw [wk_fi_succ (n + 1)]
      ring
    rw [e]
    exact Dvd.dvd.mul_right h1 _
  have h3 := (X_pow_dvd_iff.mp h2) n (by omega)
  have h4 := (X_pow_dvd_iff.mp (wk_F_dvd (n + 1))) n (by omega)
  rw [map_sub] at h3 h4
  linarith

open PowerSeries in
lemma wk_quad : 3 * X * (1 - X) * wk_F ^ 2 - (1 + X) * wk_F + (1 - X) = 0 := by
  linear_combination (-1 : ℚ⟦X⟧) * wk_F_eq

open PowerSeries in
lemma wk_F0 : coeff 0 wk_F = 1 := by
  simp [wk_F, wk_fi]

open PowerSeries in
noncomputable def wk_F2 : ℚ⟦X⟧ := (1 - 3 * X * wk_F)⁻¹

open PowerSeries in
noncomputable def wk_F1 : ℚ⟦X⟧ := (1 - X * wk_F2)⁻¹

open PowerSeries in
lemma wk_h2 : wk_F2 * (1 - 3 * X * wk_F) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp)

open PowerSeries in
lemma wk_h1 : wk_F1 * (1 - X * wk_F2) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp)

open PowerSeries in
lemma wk_r1 : wk_F1 = 1 + X * wk_F1 * wk_F2 := by
  linear_combination wk_h1

open PowerSeries in
lemma wk_r2 : wk_F2 = 1 + 3 * X * wk_F2 * wk_F := by
  linear_combination wk_h2

open PowerSeries in
lemma wk_r0 : wk_F = 1 + X * wk_F * wk_F1 := by
  have e1 : (wk_F - 1 - X * wk_F * wk_F1) * (1 - X * wk_F2) =
      (wk_F - 1) * (1 - X * wk_F2) - X * wk_F := by
    linear_combination (-X * wk_F) * wk_h1
  have e2 : (wk_F - 1 - X * wk_F * wk_F1) * (1 - X * wk_F2) * (1 - 3 * X * wk_F) = 0 := by
    rw [e1]
    linear_combination (-1 : ℚ⟦X⟧) * wk_quad - (wk_F - 1) * X * wk_h2
  have e3 : wk_F - 1 - X * wk_F * wk_F1 = 0 := by
    calc wk_F - 1 - X * wk_F * wk_F1
        = (wk_F - 1 - X * wk_F * wk_F1) * (wk_F1 * (1 - X * wk_F2)) *
            (wk_F2 * (1 - 3 * X * wk_F)) := by rw [wk_h1, wk_h2]; ring
      _ = ((wk_F - 1 - X * wk_F * wk_F1) * (1 - X * wk_F2) * (1 - 3 * X * wk_F)) *
            (wk_F1 * wk_F2) := by ring
      _ = 0 := by rw [e2]; ring
  linear_combination e3

/-- The excursion series above height `i` (period 3). -/
noncomputable def wk_Fh (i : ℕ) : PowerSeries ℚ :=
  if i % 3 = 0 then wk_F else if i % 3 = 1 then wk_F1 else wk_F2

open PowerSeries in
lemma wk_rel (i : ℕ) :
    wk_Fh i = 1 + X * (weight (i + 1) : ℚ⟦X⟧) * wk_Fh i * wk_Fh (i + 1) := by
  have h3 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases h3 with h | h | h
  · have h' : (i + 1) % 3 = 1 := by omega
    simp only [wk_Fh, weight, h, h']
    norm_num
    linear_combination wk_r0
  · have h' : (i + 1) % 3 = 2 := by omega
    simp only [wk_Fh, weight, h, h']
    norm_num
    linear_combination wk_r1
  · have h' : (i + 1) % 3 = 0 := by omega
    simp only [wk_Fh, weight, h, h']
    norm_num
    linear_combination wk_r2

/-- Generating series (in X = z^2) of the walks from height `h` to 0. -/
noncomputable def wk_P : ℕ → PowerSeries ℚ
  | 0 => wk_F
  | h + 1 => wk_P h * ((weight (h + 1) : PowerSeries ℚ) * wk_Fh (h + 1))

lemma wk_P_succ (h : ℕ) :
    wk_P (h + 1) = wk_P h * ((weight (h + 1) : PowerSeries ℚ) * wk_Fh (h + 1)) := rfl

open PowerSeries in
lemma wk_P0 : wk_P 0 = 1 + X * wk_P 1 := by
  rw [wk_P_succ 0]
  have h := wk_rel 0
  have e : wk_P 0 = wk_Fh 0 := by simp [wk_P, wk_Fh]
  rw [e]
  linear_combination h

open PowerSeries in
lemma wk_Ps (h : ℕ) :
    wk_P (h + 1) = X * wk_P (h + 2) + (weight (h + 1) : ℚ⟦X⟧) * wk_P h := by
  rw [wk_P_succ (h + 1), wk_P_succ h]
  linear_combination (wk_P h * (weight (h + 1) : ℚ⟦X⟧)) * wk_rel (h + 1)

lemma wk_w0 (h : ℕ) : walks 0 h = if h = 0 then 1 else 0 := by
  cases h <;> rfl

lemma wk_wz (t : ℕ) : walks (t + 1) 0 = walks t 1 := rfl

lemma wk_ws (t h : ℕ) :
    walks (t + 1) (h + 1) = walks t (h + 2) + weight (h + 1) * walks t h := rfl

lemma wk_van : ∀ t h : ℕ, t < h → walks t h = 0 := by
  intro t
  induction t with
  | zero =>
    intro h hh
    rw [wk_w0, if_neg (by omega)]
  | succ t ih =>
    intro h hh
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    rw [wk_ws, ih (k + 2) (by omega), ih k (by omega)]
    rw [mul_zero, add_zero]

open PowerSeries in
lemma wk_cn (c : ℕ) (F : ℚ⟦X⟧) (m : ℕ) : coeff m ((c : ℚ⟦X⟧) * F) = (c : ℚ) * coeff m F := by
  rw [← map_natCast (C : ℚ →+* ℚ⟦X⟧) c, coeff_C_mul]

open PowerSeries in
lemma wk_count : ∀ t h m : ℕ, h + 2 * m = t → (walks t h : ℚ) = coeff m (wk_P h) := by
  intro t
  induction t with
  | zero =>
    intro h m hm
    obtain rfl : h = 0 := by omega
    obtain rfl : m = 0 := by omega
    rw [wk_w0, if_pos rfl]
    have e : wk_P 0 = wk_F := rfl
    rw [e, wk_F0]
    norm_num
  | succ t ih =>
    intro h m hm
    rcases h with _ | h
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [wk_wz, ih 1 k (by omega), wk_P0, map_add, coeff_one, if_neg (Nat.succ_ne_zero k), zero_add,
        coeff_succ_X_mul]
    · rw [wk_ws, Nat.cast_add, Nat.cast_mul, wk_Ps, map_add, wk_cn, ih h m (by omega)]
      rcases m with _ | k
      · rw [wk_van t (h + 2) (by omega), coeff_zero_X_mul]
        norm_num
      · rw [ih (h + 2) k (by omega), coeff_succ_X_mul]

open PowerSeries in
lemma wk_a (n : ℕ) : ((a n : ℤ) : ℚ) = coeff n wk_F := by
  unfold a
  rw [Int.cast_natCast]
  exact wk_count (2 * n) 0 n (by omega)

open PowerSeries in
lemma wk_dmul (F H : ℚ⟦X⟧) : PowerSeries.derivative ℚ (F * H) =
    F * PowerSeries.derivative ℚ H + H * PowerSeries.derivative ℚ F := by
  rw [Derivation.leibniz]
  simp [smul_eq_mul]

open PowerSeries in
lemma wk_dlit (c : ℕ) [c.AtLeastTwo] : PowerSeries.derivative ℚ (ofNat(c) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ c

open PowerSeries in
/-- The Euler operator x d/dx. -/
noncomputable def wk_th (F : ℚ⟦X⟧) : ℚ⟦X⟧ := X * PowerSeries.derivative ℚ F

open PowerSeries in
lemma wk_th_coeff (F : ℚ⟦X⟧) (n : ℕ) : coeff n (wk_th F) = (n : ℚ) * coeff n F := by
  unfold wk_th
  rcases n with _ | m
  · rw [coeff_zero_X_mul]
    simp
  · rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

open PowerSeries in
lemma wk_dquad : (X * (6 * (1 - X) * wk_F - 1) - 1) * PowerSeries.derivative ℚ wk_F +
    (3 * (1 - 2 * X) * wk_F ^ 2 - wk_F - 1) = 0 := by
  have h := congrArg (PowerSeries.derivative ℚ) wk_quad
  rw [sq] at h
  simp only [map_add, map_sub, wk_dmul, wk_dlit, derivative_X, Derivation.map_one_eq_zero,
    map_zero] at h
  linear_combination h

open PowerSeries in
lemma wk_ode_aux : (1 - X) * (1 - 10 * X + 25 * X ^ 2 - 12 * X ^ 3) * wk_th wk_F +
    (1 - 7 * X + 15 * X ^ 2 - 19 * X ^ 3 + 6 * X ^ 4) * wk_F -
    (1 - 5 * X + 3 * X ^ 2 + X ^ 3) = 0 := by
  have hs : (X * (6 * (1 - X) * wk_F - 1) - 1) *
      ((1 - X) * (1 - 10 * X + 25 * X ^ 2 - 12 * X ^ 3) * wk_th wk_F +
        (1 - 7 * X + 15 * X ^ 2 - 19 * X ^ 3 + 6 * X ^ 4) * wk_F -
        (1 - 5 * X + 3 * X ^ 2 + X ^ 3)) = 0 := by
    unfold wk_th
    linear_combination (X * (1 - X) * (1 - 10 * X + 25 * X ^ 2 - 12 * X ^ 3)) * wk_dquad +
      (-12 * X ^ 4 + 24 * X ^ 3 - 15 * X ^ 2 - 2 * X + 1) * wk_quad
  rcases mul_eq_zero.mp hs with h | h
  · exfalso
    have h0 := congrArg (coeff 0) h
    rw [map_sub, coeff_zero_X_mul] at h0
    simp at h0
  · exact h

open PowerSeries in
lemma wk_ode : (C (1 : ℚ) * wk_th wk_F + C (1 : ℚ) * wk_F) +
    X * (C (-11 : ℚ) * wk_th wk_F + C (-7 : ℚ) * wk_F) +
    X ^ 2 * (C (35 : ℚ) * wk_th wk_F + C (15 : ℚ) * wk_F) +
    X ^ 3 * (C (-37 : ℚ) * wk_th wk_F + C (-19 : ℚ) * wk_F) +
    X ^ 4 * (C (12 : ℚ) * wk_th wk_F + C (6 : ℚ) * wk_F) =
    C (1 : ℚ) + C (-5 : ℚ) * X + C (3 : ℚ) * X ^ 2 + X ^ 3 := by
  simp only [map_neg, map_ofNat, map_one]
  linear_combination wk_ode_aux

open PowerSeries in
lemma wk_s1 (F : ℚ⟦X⟧) (m : ℕ) : coeff (m + 4) (X * F) = coeff (m + 3) F :=
  coeff_succ_X_mul (m + 3) F

open PowerSeries in
lemma wk_s2 (F : ℚ⟦X⟧) (m : ℕ) : coeff (m + 4) (X ^ 2 * F) = coeff (m + 2) F := by
  rw [show m + 4 = (m + 2) + 2 by ring, coeff_X_pow_mul]

open PowerSeries in
lemma wk_s3 (F : ℚ⟦X⟧) (m : ℕ) : coeff (m + 4) (X ^ 3 * F) = coeff (m + 1) F := by
  rw [show m + 4 = (m + 1) + 3 by ring, coeff_X_pow_mul]

open PowerSeries in
lemma wk_s4 (F : ℚ⟦X⟧) (m : ℕ) : coeff (m + 4) (X ^ 4 * F) = coeff m F := by
  rw [coeff_X_pow_mul]

open PowerSeries in
lemma wk_rhs (m : ℕ) : coeff (m + 4)
    (C (1 : ℚ) + C (-5 : ℚ) * X + C (3 : ℚ) * X ^ 2 + X ^ 3 : ℚ⟦X⟧) = 0 := by
  rw [map_add, map_add, map_add, coeff_C, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X_pow, coeff_X_pow,
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  ring

open PowerSeries in
lemma wk_recQ (m : ℕ) :
    (((m + 4 : ℕ) : ℚ) + 1) * coeff (m + 4) wk_F + (4 - 11 * ((m + 4 : ℕ) : ℚ)) * coeff (m + 3) wk_F +
    5 * (7 * ((m + 4 : ℕ) : ℚ) - 11) * coeff (m + 2) wk_F +
    (92 - 37 * ((m + 4 : ℕ) : ℚ)) * coeff (m + 1) wk_F +
    6 * (2 * ((m + 4 : ℕ) : ℚ) - 7) * coeff m wk_F = 0 := by
  have h := congrArg (coeff (m + 4)) wk_ode
  rw [wk_rhs] at h
  simp only [map_add, coeff_C_mul, wk_s1, wk_s2, wk_s3, wk_s4, wk_th_coeff] at h
  push_cast at h ⊢
  linear_combination h

end A168494Corrected

open OMA.S_oeis_a168494 A168494Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a168494.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
    show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
  have h := wk_recQ m
  rw [← wk_a, ← wk_a, ← wk_a, ← wk_a, ← wk_a] at h
  exact_mod_cast h

