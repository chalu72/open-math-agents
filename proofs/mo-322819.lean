import OMAStatements.S_mo_322819

import Mathlib

/-!
# MathOverflow 322819: the smoothed Weyl sum bound for every smooth weight

Summation by parts against the geometric sum of e(α), and |1 - e(α)| >= 4 * (distance of α to the integers).
-/

namespace MO322819Corrected
open OMA.S_mo_322819

theorem p130_norm_phase (α : ℝ) : ‖phase α‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_I_mul_ofReal _

-- Summation by parts after multiplying by (1 - e).
theorem p130_abel (a : ℕ → ℂ) (e : ℂ) (N : ℕ) :
    (1 - e) * ∑ j ∈ Finset.range (N + 1), a j * e ^ (j + 1) =
      a 0 * e - a N * e ^ (N + 2) +
        ∑ j ∈ Finset.range N, (a (j + 1) - a j) * e ^ (j + 2) := by
  induction N with
  | zero => simp only [zero_add, Finset.sum_range_one, Finset.sum_range_zero]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
    ring

theorem p130_bound (a : ℕ → ℂ) (e : ℂ) (he : ‖e‖ = 1) (N : ℕ) :
    ‖(1 - e) * ∑ j ∈ Finset.range (N + 1), a j * e ^ (j + 1)‖ ≤
      ‖a 0‖ + ‖a N‖ + ∑ j ∈ Finset.range N, ‖a (j + 1) - a j‖ := by
  rw [p130_abel]
  have h1 : ∀ k : ℕ, ‖e ^ k‖ = 1 := fun k => by rw [norm_pow, he, one_pow]
  calc _ ≤ ‖a 0 * e - a N * e ^ (N + 2)‖ +
        ‖∑ j ∈ Finset.range N, (a (j + 1) - a j) * e ^ (j + 2)‖ := norm_add_le _ _
    _ ≤ (‖a 0 * e‖ + ‖a N * e ^ (N + 2)‖) +
        ∑ j ∈ Finset.range N, ‖(a (j + 1) - a j) * e ^ (j + 2)‖ :=
        add_le_add (norm_sub_le _ _) (norm_sum_le _ _)
    _ = _ := by simp only [norm_mul, he, h1, mul_one]

-- Jordan's inequality applied at the nearest integer.
theorem p130_sin (α : ℝ) : 2 * distanceToInt α ≤ |Real.sin (Real.pi * α)| := by
  unfold distanceToInt
  set n : ℤ := ⌊α + 1 / 2⌋ with hn
  have h1 : (n : ℝ) ≤ α + 1 / 2 := Int.floor_le _
  have h2 : α + 1 / 2 < n + 1 := Int.lt_floor_add_one _
  set t := α - n with ht
  have hs : Real.sin (Real.pi * α) = (-1) ^ n * Real.sin (Real.pi * t) := by
    rw [← Real.sin_add_int_mul_pi]
    congr 1
    rw [ht]
    ring
  have hab : |Real.sin (Real.pi * α)| = |Real.sin (Real.pi * t)| := by
    rcases Int.even_or_odd n with h | h
    · rw [hs, h.neg_one_zpow, one_mul]
    · rw [hs, h.neg_one_zpow, neg_one_mul, abs_neg]
  rw [hab]
  have hpi := Real.pi_pos
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  rcases le_or_gt 0 t with h0 | h0
  · have h3 := Real.mul_le_sin (x := Real.pi * t) (by positivity) (by nlinarith)
    have e : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp
    rw [abs_of_nonneg h0]
    linarith [le_abs_self (Real.sin (Real.pi * t))]
  · have h3 := Real.mul_le_sin (x := Real.pi * (-t)) (by nlinarith) (by nlinarith)
    have e : 2 / Real.pi * (Real.pi * (-t)) = 2 * (-t) := by field_simp
    rw [show Real.pi * (-t) = -(Real.pi * t) by ring, Real.sin_neg] at h3
    rw [abs_of_neg h0]
    linarith [neg_le_abs (Real.sin (Real.pi * t))]

theorem p130_norm_sub (α : ℝ) : 4 * distanceToInt α ≤ ‖1 - phase α‖ := by
  have h := p130_sin α
  rw [norm_sub_rev]
  unfold phase
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have e : 2 * Real.pi * α / 2 = Real.pi * α := by ring
  rw [e]
  linarith

end MO322819Corrected

open OMA.S_mo_322819 MO322819Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_322819.main := by
  intro w hw _
  have h1 : ContDiff ℝ 1 w := hw.of_le (by exact_mod_cast le_top)
  obtain ⟨K, hK⟩ := (h1.contDiffOn (s := Set.Icc (0 : ℝ) 1)).exists_lipschitzOnWith
    one_ne_zero (convex_Icc 0 1) isCompact_Icc
  obtain ⟨W, hW⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    h1.continuous.continuousOn
  set L : ℝ := (K : ℝ) with hLdef
  have hL : 0 ≤ L := K.coe_nonneg
  have hW0 : 0 ≤ W := le_trans (norm_nonneg _) (hW 0 ⟨le_refl 0, zero_le_one⟩)
  refine ⟨W + L + 1, by linarith, ?_⟩
  intro α X hX
  have hpt : ∀ j : ℕ, j < ⌊X⌋₊ → ((j : ℝ) + 1) / X ∈ Set.Icc (0 : ℝ) 1 := by
    intro j hj
    have h' : ((j + 1 : ℕ) : ℝ) ≤ X := (Nat.le_floor_iff hX.le).1 (Nat.succ_le_of_lt hj)
    push_cast at h'
    constructor
    · positivity
    · rw [div_le_one hX]
      exact h'
  have htriv : ‖∑ j ∈ Finset.range ⌊X⌋₊, w (((j : ℝ) + 1) / X) * phase α ^ (j + 1)‖ ≤
      X * W := by
    calc _ ≤ ∑ j ∈ Finset.range ⌊X⌋₊, ‖w (((j : ℝ) + 1) / X) * phase α ^ (j + 1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range ⌊X⌋₊, W := by
          apply Finset.sum_le_sum
          intro j hj
          rw [norm_mul, norm_pow, p130_norm_phase, one_pow, mul_one]
          exact hW _ (hpt j (Finset.mem_range.1 hj))
      _ = (⌊X⌋₊ : ℝ) * W := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ X * W := mul_le_mul_of_nonneg_right (Nat.floor_le hX.le) hW0
  set S := ∑ j ∈ Finset.range ⌊X⌋₊, w (((j : ℝ) + 1) / X) * phase α ^ (j + 1) with hS
  set d := distanceToInt α with hd
  have hd0 : 0 ≤ d := abs_nonneg _
  have hCX : ‖S‖ ≤ (W + L + 1) * X := by nlinarith
  by_cases hd' : d = 0
  · rw [if_pos hd']
    exact hCX
  rw [if_neg hd']
  have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd')
  have hab : ‖1 - phase α‖ * ‖S‖ ≤ 2 * W + L := by
    rcases Nat.eq_zero_or_pos ⌊X⌋₊ with h0 | h0
    · have hS0 : S = 0 := by rw [hS, h0, Finset.sum_range_zero]
      rw [hS0, norm_zero, mul_zero]
      linarith
    obtain ⟨N, hN⟩ : ∃ N, ⌊X⌋₊ = N + 1 := ⟨⌊X⌋₊ - 1, by omega⟩
    have key := p130_bound (fun j : ℕ => w (((j : ℝ) + 1) / X)) (phase α) (p130_norm_phase α) N
    beta_reduce at key
    rw [← hN, norm_mul, ← hS] at key
    have hNX : (N : ℝ) + 1 ≤ X := by
      have := Nat.floor_le hX.le
      rw [hN] at this
      push_cast at this
      exact this
    have ha0 : ‖w ((((0 : ℕ) : ℝ) + 1) / X)‖ ≤ W := hW _ (hpt 0 (by omega))
    have haN : ‖w ((((N : ℕ) : ℝ) + 1) / X)‖ ≤ W := hW _ (hpt N (by omega))
    have hstep : ∀ j ∈ Finset.range N,
        ‖w ((((j + 1 : ℕ) : ℝ) + 1) / X) - w (((j : ℝ) + 1) / X)‖ ≤ L / X := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      have hd1 := hK.dist_le_mul _ (hpt (j + 1) (by omega)) _ (hpt j (by omega))
      rw [dist_eq_norm, Real.dist_eq] at hd1
      have e : (((j + 1 : ℕ) : ℝ) + 1) / X - ((j : ℝ) + 1) / X = 1 / X := by
        push_cast
        field_simp
        ring
      rw [e, abs_of_pos (by positivity)] at hd1
      have e2 : L / X = L * (1 / X) := by ring
      rw [e2]
      exact hd1
    have hsum : ∑ j ∈ Finset.range N,
        ‖w ((((j + 1 : ℕ) : ℝ) + 1) / X) - w (((j : ℝ) + 1) / X)‖ ≤ L := by
      calc _ ≤ ∑ j ∈ Finset.range N, L / X := Finset.sum_le_sum hstep
        _ = (N : ℝ) * (L / X) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ X * (L / X) := by
            apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = L := by field_simp
    linarith
  have h4 := p130_norm_sub α
  have hSd : ‖S‖ * d ≤ W + L + 1 := by nlinarith [norm_nonneg S]
  rw [mul_min_of_nonneg _ _ (by linarith)]
  refine le_min hCX ?_
  rw [← div_eq_mul_inv, le_div_iff₀ hdpos]
  exact hSd
