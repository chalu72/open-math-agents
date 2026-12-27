import OMAStatements.S_mse_2084716

import Mathlib

/-!
# MSE 2084716: A_k/((k−1)(k−2)) and B_k/k equal the integrals and the root sums, for every k ≥ 3

Write p(x) = x^k − x + 1 and w = (x − 1)/x^k; for x > 1, 0 ≤ w ≤ 1/4 and p = x^k (1 − w) > 0.
Series = integral: ∫_1^∞ (x−1)^m / x^(m+d+2) dx = m! d!/(m+d+1)! (induction on m). The terms have the closed
forms aTermK k n = (k−1)(k−2) n! ((k−1)n+k−3)!/(kn+k−1)! and bTermK k n = k n! ((k−1)(n+1))!/(k(n+1))!, so each
term is a combination of such integrals; summing the geometric series in w under the integral gives the
two integrals (and summability, integrability).
Integral = root sum: P splits over ℂ, so P'(z)/P(z) = Σ_r 1/(z − r) over the roots with multiplicity. Hence
Σ_r r/(x − r) = ((k−1)x − k)/p(x), using Σ r = 0, and Σ_r 1/(((k−1)r − k)(x − r)) + 1/x = 1/(x p(x)), using
Σ_r 1/((k−1)r − k) = −1. No root is a real number ≥ 1, so t ↦ Σ c_r Log(t − r) is an antiderivative on (1, ∞);
its limit at infinity is controlled because the coefficients sum to 0 (resp. cancel against log t).
-/

namespace Mse2084716Corrected
open OMA.S_mse_2084716

-- MODULE 1: closed forms of the terms
theorem p473_oldA (n : ℕ) : aTerm n = 2 * (n.factorial : ℚ) * ((2*n).factorial : ℚ) / ((3*n+2).factorial : ℚ) := by
  induction n with
  | zero => norm_num only [aTerm, Nat.factorial]
  | succ n ih =>
    rw [aTerm, ih]
    have e1 : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    have e2 : 3 * (n + 1) + 2 = 3 * n + 2 + 1 + 1 + 1 := by ring
    rw [e1, e2]
    simp only [Nat.factorial_succ]
    push_cast
    have h3 : ((3 * n + 2).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
    ring

theorem p473_oldB (n : ℕ) : bTerm n = 3 * (n.factorial : ℚ) * ((2*n+2).factorial : ℚ) / ((3*n+3).factorial : ℚ) := by
  induction n with
  | zero => norm_num only [bTerm, Nat.factorial]
  | succ n ih =>
    rw [bTerm, ih]
    have e1 : 2 * (n + 1) + 2 = 2 * n + 2 + 1 + 1 := by ring
    have e2 : 3 * (n + 1) + 3 = 3 * n + 3 + 1 + 1 + 1 := by ring
    rw [e1, e2]
    simp only [Nat.factorial_succ]
    push_cast
    have h3 : ((3 * n + 2).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
    ring

theorem p473_old : ∀ n : ℕ, aTerm n = 2 * (n.factorial : ℚ) * ((2*n).factorial : ℚ) / ((3*n+2).factorial : ℚ) ∧
    bTerm n = 3 / (((n+1 : ℕ) : ℚ) * (Nat.choose (3*(n+1)) (n+1) : ℚ)) := by
  intro n
  refine ⟨p473_oldA n, ?_⟩
  rw [p473_oldB]
  have e : 3 * (n + 1) = (n + 1) + (2 * n + 2) := by ring
  rw [e, Nat.cast_add_choose, ← e]
  have e3 : 3 * (n + 1) = 3 * n + 3 := by ring
  rw [e3, Nat.factorial_succ n]
  push_cast
  have h1 : ((3 * n + 3).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : ((2 * n + 2).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h3 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h4 : ((n : ℚ) + 1) ≠ 0 := by positivity
  field_simp

theorem p473_agree : ∀ n : ℕ, aTermK 3 n = ((aTerm n : ℚ) : ℝ) ∧ bTermK 3 n = ((bTerm n : ℚ) : ℝ) := by
  have hI : Finset.Icc 1 2 = {1, 2} := by decide
  have h12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by decide
  intro n
  induction n with
  | zero => exact ⟨by rw [aTermK, aTerm, Rat.cast_one], by rw [bTermK, bTerm, Rat.cast_one]⟩
  | succ n ih =>
    constructor
    · rw [aTermK, aTerm, ih.1]
      simp only [show (3 : ℕ) - 1 = 2 from rfl, hI, Finset.prod_range_succ, Finset.prod_range_zero,
        Finset.prod_insert h12, Finset.prod_singleton]
      push_cast
      ring
    · rw [bTermK, bTerm, ih.2]
      simp only [show (3 : ℕ) - 1 = 2 from rfl, hI, Finset.prod_range_succ, Finset.prod_range_zero,
        Finset.prod_insert h12, Finset.prod_singleton]
      push_cast
      ring

theorem p473_prod (M N : ℕ) :
    ∏ j ∈ Finset.range M, ((N : ℝ) + j + 1) = ((N + M).factorial : ℝ) / (N.factorial : ℝ) := by
  have h0 : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  induction M with
  | zero => rw [Finset.prod_range_zero, Nat.add_zero, div_self h0]
  | succ M ih =>
    rw [Finset.prod_range_succ, ih, ← Nat.add_assoc, Nat.factorial_succ]
    push_cast
    field_simp

theorem p473_prodI (M N : ℕ) :
    ∏ j ∈ Finset.Icc 1 M, ((N : ℝ) + j) = ((N + M).factorial : ℝ) / (N.factorial : ℝ) := by
  have h0 : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  induction M with
  | zero => rw [Finset.Icc_eq_empty (by decide), Finset.prod_empty, Nat.add_zero, div_self h0]
  | succ M ih =>
    rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 M), ih, ← Nat.add_assoc, Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem p473_low (K n : ℕ) :
    ∏ j ∈ Finset.Icc 1 (K + 2), ((n : ℝ) + (((K + 3 : ℕ) : ℝ) + j) / ((K + 3 : ℕ) : ℝ)) =
      (((K+3)*n+K+3+(K+2)).factorial : ℝ) / (((K+3)*n+K+3).factorial : ℝ) / ((K:ℝ)+3) ^ (K+2) := by
  have hK : ((K:ℝ) + 3) ≠ 0 := by positivity
  have h : ∀ j ∈ Finset.Icc 1 (K + 2), ((n : ℝ) + (((K + 3 : ℕ) : ℝ) + j) / ((K + 3 : ℕ) : ℝ)) =
      ((((K+3)*n+K+3 : ℕ) : ℝ) + j) / ((K:ℝ)+3) := by
    intro j _
    push_cast
    field_simp
    ring
  rw [Finset.prod_congr rfl h, Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc, p473_prodI]
  rfl

theorem p473_upA (K n : ℕ) :
    ∏ j ∈ Finset.range (K + 2), ((n : ℝ) + (((K + 3 : ℕ) : ℝ) - 2 + j) / (((K + 3 : ℕ) : ℝ) - 1)) =
      (((K+2)*n+K+(K+2)).factorial : ℝ) / (((K+2)*n+K).factorial : ℝ) / ((K:ℝ)+2) ^ (K+2) := by
  have hK : ((K:ℝ) + 2) ≠ 0 := by positivity
  have h : ∀ j ∈ Finset.range (K + 2), ((n : ℝ) + (((K + 3 : ℕ) : ℝ) - 2 + j) / (((K + 3 : ℕ) : ℝ) - 1)) =
      ((((K+2)*n+K : ℕ) : ℝ) + j + 1) / ((K:ℝ)+2) := by
    intro j _
    push_cast
    have e : (K:ℝ) + 3 - 1 = K + 2 := by ring
    rw [e]
    field_simp
    ring
  rw [Finset.prod_congr rfl h, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, p473_prod]

theorem p473_upB (K n : ℕ) :
    ∏ j ∈ Finset.range (K + 2), ((n : ℝ) + (((K + 3 : ℕ) : ℝ) - 1 + j) / (((K + 3 : ℕ) : ℝ) - 1)) =
      (((K+2)*n+K+1+(K+2)).factorial : ℝ) / (((K+2)*n+K+1).factorial : ℝ) / ((K:ℝ)+2) ^ (K+2) := by
  have hK : ((K:ℝ) + 2) ≠ 0 := by positivity
  have h : ∀ j ∈ Finset.range (K + 2), ((n : ℝ) + (((K + 3 : ℕ) : ℝ) - 1 + j) / (((K + 3 : ℕ) : ℝ) - 1)) =
      ((((K+2)*n+K+1 : ℕ) : ℝ) + j + 1) / ((K:ℝ)+2) := by
    intro j _
    push_cast
    have e : (K:ℝ) + 3 - 1 = K + 2 := by ring
    rw [e]
    field_simp
    ring
  rw [Finset.prod_congr rfl h, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, p473_prod]

theorem p473_aK (K n : ℕ) : aTermK (K+3) n = ((K:ℝ)+2) * ((K:ℝ)+1) *
    ((n.factorial : ℝ) * (((K+2)*n+K).factorial : ℝ) / (((K+3)*n+K+2).factorial : ℝ)) := by
  induction n with
  | zero =>
    rw [aTermK]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.factorial_succ, Nat.factorial_zero]
    push_cast
    have h0 : (K.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
    ring
  | succ n ih =>
    rw [aTermK, ih, show K + 3 - 1 = K + 2 from rfl, p473_upA, p473_low]
    have e1 : (K + 2) * (n + 1) + K = (K+2)*n+K+(K+2) := by ring
    have e2 : (K + 3) * (n + 1) + K + 2 = (K+3)*n+K+3+(K+2) := by ring
    have e3 : (K+3)*n+K+3 = (K+3)*n+K+2+1 := by ring
    have e4 : (((K + 3 : ℕ) : ℝ) - 1) = (K:ℝ) + 2 := by push_cast; ring
    have e5 : ((K + 3 : ℕ) : ℝ) = (K:ℝ) + 3 := by push_cast; ring
    rw [e1, e2, e4, e5, pow_succ ((K:ℝ)+3) (K+2)]
    generalize (((K+2)*n+K+(K+2)).factorial : ℝ) = F1
    generalize (((K+3)*n+K+3+(K+2)).factorial : ℝ) = G1
    rw [e3, Nat.factorial_succ ((K+3)*n+K+2), Nat.factorial_succ n]
    have hF0 : ((((K+2)*n+K).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hG0 : ((((K+3)*n+K+2).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hu : ((K:ℝ)+2) ^ (K+2) ≠ 0 := by positivity
    have hv : ((K:ℝ)+3) ^ (K+2) ≠ 0 := by positivity
    have hK3 : ((K:ℝ)+3) ≠ 0 := by positivity
    have hn : ((n:ℝ)+1) ≠ 0 := by positivity
    push_cast
    generalize ((((K+2)*n+K).factorial : ℕ) : ℝ) = F0 at hF0 ⊢
    generalize ((((K+3)*n+K+2).factorial : ℕ) : ℝ) = G0 at hG0 ⊢
    generalize ((K:ℝ)+2) ^ (K+2) = u at hu ⊢
    generalize ((K:ℝ)+3) ^ (K+2) = v at hv ⊢
    by_cases hG1 : G1 = 0
    · rw [hG1]
      simp only [div_zero, mul_zero, zero_div, zero_mul]
    · field_simp
      ring

theorem p473_bK (K n : ℕ) : bTermK (K+3) n = ((K:ℝ)+3) *
    ((n.factorial : ℝ) * (((K+2)*(n+1)).factorial : ℝ) / (((K+3)*(n+1)).factorial : ℝ)) := by
  induction n with
  | zero =>
    rw [bTermK]
    simp only [Nat.zero_add, Nat.mul_one, Nat.factorial_succ, Nat.factorial_zero]
    push_cast
    have h0 : ((K + 2).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [Nat.factorial_succ] at h0
    push_cast at h0
    field_simp
    ring
  | succ n ih =>
    rw [bTermK, ih, show K + 3 - 1 = K + 2 from rfl, p473_upB, p473_low]
    have e1 : (K + 2) * (n + 1 + 1) = (K+2)*n+K+1+(K+2)+1 := by ring
    have e2 : (K + 3) * (n + 1 + 1) = (K+3)*n+K+3+(K+2)+1 := by ring
    have e3 : (K+3)*(n+1) = (K+3)*n+K+3 := by ring
    have e6 : (K+2)*(n+1) = (K+2)*n+K+1+1 := by ring
    have e4 : (((K + 3 : ℕ) : ℝ) - 1) = (K:ℝ) + 2 := by push_cast; ring
    have e5 : ((K + 3 : ℕ) : ℝ) = (K:ℝ) + 3 := by push_cast; ring
    rw [e1, e2, e3, e6, e4, e5, pow_succ ((K:ℝ)+3) (K+2)]
    rw [Nat.factorial_succ ((K+2)*n+K+1+(K+2)), Nat.factorial_succ ((K+3)*n+K+3+(K+2)),
      Nat.factorial_succ ((K+2)*n+K+1), Nat.factorial_succ n]
    have hF0 : ((((K+2)*n+K+1).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hG0 : ((((K+3)*n+K+3).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hF1 : ((((K+2)*n+K+1+(K+2)).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hG1 : ((((K+3)*n+K+3+(K+2)).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hu : ((K:ℝ)+2) ^ (K+2) ≠ 0 := by positivity
    have hv : ((K:ℝ)+3) ^ (K+2) ≠ 0 := by positivity
    have hK3 : ((K:ℝ)+3) ≠ 0 := by positivity
    have hK2 : ((K:ℝ)+2) ≠ 0 := by positivity
    have hn : ((n:ℝ)+1) ≠ 0 := by positivity
    have hn2 : ((n:ℝ)+1+1) ≠ 0 := by positivity
    push_cast
    generalize ((((K+2)*n+K+1).factorial : ℕ) : ℝ) = F0 at hF0 ⊢
    generalize ((((K+3)*n+K+3).factorial : ℕ) : ℝ) = G0 at hG0 ⊢
    generalize ((((K+2)*n+K+1+(K+2)).factorial : ℕ) : ℝ) = F1 at hF1 ⊢
    generalize ((((K+3)*n+K+3+(K+2)).factorial : ℕ) : ℝ) = G1 at hG1 ⊢
    generalize ((K:ℝ)+2) ^ (K+2) = u at hu ⊢
    generalize ((K:ℝ)+3) ^ (K+2) = v at hv ⊢
    have hd1 : ((K:ℝ)+3) * n + K + 3 + (K + 2) + 1 ≠ 0 := by positivity
    have hd2 : ((K:ℝ)+2) * n + K + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

-- MODULE 2: Beta integrals on (1, ∞)
theorem p473_int2 : MeasureTheory.IntegrableOn (fun x : ℝ => 1 / x ^ 2) (Set.Ioi 1) := by
  have h := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) zero_lt_one
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_trans zero_lt_one hx)
  show x ^ (-2 : ℝ) = 1 / x ^ 2
  rw [Real.rpow_neg hx0, one_div, ← Real.rpow_natCast x 2]
  norm_num only [Nat.cast_ofNat]

theorem p473_bound (m d : ℕ) (x : ℝ) (hx : 1 < x) :
    0 ≤ (x-1)^m / x^(m+d+2) ∧ (x-1)^m / x^(m+d+2) ≤ 1 / x ^ 2 := by
  have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx
  have h1 : (0 : ℝ) ≤ x - 1 := by linarith
  have hp : (0 : ℝ) < x ^ (m+d+2) := pow_pos hx0 _
  refine ⟨div_nonneg (pow_nonneg h1 m) (le_of_lt hp), ?_⟩
  rw [div_le_div_iff₀ hp (pow_pos hx0 2), one_mul]
  have h2 : (x-1)^m ≤ x^m := pow_le_pow_left₀ h1 (by linarith) m
  have h3 : (1 : ℝ) ≤ x ^ d := one_le_pow₀ (le_of_lt hx)
  have h4 : x ^ (m+d+2) = x^m * x^d * x^2 := by rw [pow_add, pow_add]
  rw [h4]
  have h5 : (0 : ℝ) < x ^ 2 := pow_pos hx0 2
  have h6 : (0 : ℝ) < x ^ m := pow_pos hx0 m
  have h7 : (x-1)^m * x^2 ≤ x^m * x^2 := mul_le_mul_of_nonneg_right h2 (le_of_lt h5)
  have h8 : x^m * x^2 * 1 ≤ x^m * x^2 * x^d := mul_le_mul_of_nonneg_left h3 (le_of_lt (mul_pos h6 h5))
  nlinarith only [h7, h8]

theorem p473_betaInt (m d : ℕ) : MeasureTheory.IntegrableOn (fun x : ℝ => (x-1)^m / x^(m+d+2)) (Set.Ioi 1) := by
  have hm : Measurable (fun x : ℝ => (x-1)^m / x^(m+d+2)) := by fun_prop
  refine MeasureTheory.Integrable.mono' p473_int2 hm.aestronglyMeasurable ?_
  refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun x hx => ?_))
  have hb := p473_bound m d x hx
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

theorem p473_betaZero (d : ℕ) : ∫ x in Set.Ioi (1:ℝ), (x-1)^0 / x^(0+d+2) = 1 / ((d:ℝ) + 1) := by
  have ha : (-((d:ℝ) + 2)) < -1 := by
    have : (0:ℝ) ≤ (d:ℝ) := Nat.cast_nonneg d
    linarith
  have h := integral_Ioi_rpow_of_lt ha zero_lt_one
  have hc : ∫ x in Set.Ioi (1:ℝ), (x-1)^0 / x^(0+d+2) = ∫ x in Set.Ioi (1:ℝ), x ^ (-((d:ℝ) + 2)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_trans zero_lt_one hx)
    show (x-1)^0 / x^(0+d+2) = x ^ (-((d:ℝ) + 2))
    rw [Real.rpow_neg hx0, pow_zero, one_div, Nat.zero_add, ← Real.rpow_natCast x (d+2), Nat.cast_add, Nat.cast_ofNat]
  rw [hc, h, Real.one_rpow]
  have hd : ((d:ℝ) + 1) ≠ 0 := by positivity
  have hd' : (-((d:ℝ) + 2) + 1) ≠ 0 := by
    intro h0
    apply hd
    linarith
  field_simp
  ring

theorem p473_betaStep (m d : ℕ) :
    ((m:ℝ) + 1) * (∫ x in Set.Ioi (1:ℝ), (x-1)^m / x^(m+d+2)) -
      ((m:ℝ) + d + 2) * (∫ x in Set.Ioi (1:ℝ), (x-1)^(m+1) / x^(m+1+d+2)) = 0 := by
  have hI0 := p473_betaInt m d
  have hI1 := p473_betaInt (m+1) d
  have hderiv : ∀ x ∈ Set.Ici (1:ℝ), HasDerivAt (fun x : ℝ => (x-1)^(m+1) / x^(m+d+2))
      (((m:ℝ) + 1) * ((x-1)^m / x^(m+d+2)) - ((m:ℝ) + d + 2) * ((x-1)^(m+1) / x^(m+1+d+2))) x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
    have hxn : x ≠ 0 := ne_of_gt hx0
    have h1 : HasDerivAt (fun x : ℝ => (x-1)^(m+1)) (((m+1 : ℕ) : ℝ) * (x-1)^m * 1) x :=
      ((hasDerivAt_id x).sub_const 1).pow (m+1)
    have h2 : HasDerivAt (fun x : ℝ => x^(m+d+2)) (((m+d+2 : ℕ) : ℝ) * x^(m+d+1)) x := hasDerivAt_pow (m+d+2) x
    have h3 := h1.div h2 (pow_ne_zero _ hxn)
    refine h3.congr_deriv ?_
    have e1 : x ^ (m+d+2) = x ^ (m+d+1) * x := pow_succ x (m+d+1)
    have e2 : x ^ (m+1+d+2) = x ^ (m+d+1) * x * x := by
      rw [show m+1+d+2 = m+d+1+1+1 by ring, pow_succ, pow_succ]
    have e3 : (x-1) ^ (m+1) = (x-1)^m * (x-1) := pow_succ (x-1) m
    have hp : x ^ (m+d+1) ≠ 0 := pow_ne_zero _ hxn
    rw [e2, e1, e3]
    push_cast
    generalize x ^ (m+d+1) = y at hp
    generalize (x-1)^m = z
    field_simp
  have hlim : Filter.Tendsto (fun x : ℝ => (x-1)^(m+1) / x^(m+d+2)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with x hx
      have hx0 : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
      exact div_nonneg (pow_nonneg (by linarith) _) (le_of_lt (pow_pos hx0 _))
    · filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with x hx
      have hx0 : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
      have h1 : (0 : ℝ) ≤ x - 1 := by linarith
      have h2 : (x-1)^(m+1) ≤ x^(m+1) := pow_le_pow_left₀ h1 (by linarith) (m+1)
      have h3 : (1 : ℝ) ≤ x ^ d := one_le_pow₀ hx
      have h4 : x ^ (m+d+2) = x^(m+1) * x^d * x := by
        rw [show m+d+2 = m+1+d+1 by ring, pow_succ, pow_add]
      have h6 : (0 : ℝ) < x ^ (m+1) := pow_pos hx0 _
      rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos hx0 _) hx0, one_mul, h4]
      have h7 : (x-1)^(m+1) * x ≤ x^(m+1) * x := mul_le_mul_of_nonneg_right h2 (le_of_lt hx0)
      have h8 : x^(m+1) * x * 1 ≤ x^(m+1) * x * x^d := mul_le_mul_of_nonneg_left h3 (le_of_lt (mul_pos h6 hx0))
      nlinarith only [h7, h8]
  have hint : MeasureTheory.IntegrableOn (fun x : ℝ =>
      ((m:ℝ) + 1) * ((x-1)^m / x^(m+d+2)) - ((m:ℝ) + d + 2) * ((x-1)^(m+1) / x^(m+1+d+2))) (Set.Ioi 1) :=
    (hI0.const_mul _).sub (hI1.const_mul _)
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  have hsub := MeasureTheory.integral_sub (hI0.const_mul ((m:ℝ) + 1)) (hI1.const_mul ((m:ℝ) + d + 2))
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hsub
  rw [← hsub, h]
  norm_num only [sub_self, zero_pow (Nat.succ_ne_zero m), zero_div]

theorem p473_beta (m d : ℕ) : MeasureTheory.IntegrableOn (fun x : ℝ => (x-1)^m / x^(m+d+2)) (Set.Ioi 1) ∧
    ∫ x in Set.Ioi (1:ℝ), (x-1)^m / x^(m+d+2) = (m.factorial : ℝ) * (d.factorial : ℝ) / ((m+d+1).factorial : ℝ) := by
  refine ⟨p473_betaInt m d, ?_⟩
  induction m with
  | zero =>
    rw [p473_betaZero, Nat.zero_add, Nat.factorial_succ, Nat.factorial_zero]
    have h0 : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hd : ((d:ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
  | succ m ih =>
    have hs := p473_betaStep m d
    rw [ih] at hs
    have e : m + 1 + d + 1 = (m + d + 1) + 1 := by ring
    rw [e, Nat.factorial_succ (m+d+1), Nat.factorial_succ m]
    have h0 : (((m+d+1).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hd : ((m:ℝ) + d + 2) ≠ 0 := by positivity
    push_cast
    have hs' : (∫ x in Set.Ioi (1:ℝ), (x-1)^(m+1) / x^(m+1+d+2)) =
        ((m:ℝ) + 1) * ((m.factorial : ℝ) * (d.factorial : ℝ) / ((m+d+1).factorial : ℝ)) / ((m:ℝ) + d + 2) := by
      rw [eq_div_iff hd]
      linarith
    rw [hs']
    field_simp
    ring

-- MODULE 3: sum and integral interchanged (geometric expansion in w = (x-1)/x^k)
theorem p473_w (k : ℕ) (hk : 2 ≤ k) (x : ℝ) (hx : 1 < x) : 0 ≤ (x-1)/x^k ∧ (x-1)/x^k ≤ 1/4 := by
  have hx0 : (0:ℝ) < x := by linarith
  have hp : (0:ℝ) < x^k := pow_pos hx0 k
  have h2 : x^2 ≤ x^k := pow_le_pow_right₀ (le_of_lt hx) hk
  refine ⟨div_nonneg (by linarith) (le_of_lt hp), ?_⟩
  rw [div_le_iff₀ hp]
  nlinarith only [h2, sq_nonneg (x-2)]

theorem p473_series (k j s : ℕ) (hk : 2 ≤ k) (hs : j + 2 ≤ s) :
    MeasureTheory.IntegrableOn (fun x : ℝ => (x-1)^j / x^s * (1 - (x-1)/x^k)⁻¹) (Set.Ioi 1) ∧
    HasSum (fun m : ℕ => ∫ x in Set.Ioi (1:ℝ), (x-1)^(m+j) / x^(k*m+s))
      (∫ x in Set.Ioi (1:ℝ), (x-1)^j / x^s * (1 - (x-1)/x^k)⁻¹) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, s = j + d0 + 2 := ⟨s - j - 2, by omega⟩
  have hh : MeasureTheory.IntegrableOn (fun x : ℝ => (x-1)^j / x^s) (Set.Ioi 1) := by
    rw [hd0]
    exact (p473_beta j d0).1
  have hF : ∀ m : ℕ, MeasureTheory.IntegrableOn (fun x : ℝ => (x-1)^(m+j) / x^(k*m+s)) (Set.Ioi 1) := by
    intro m
    have hm : m ≤ k * m := Nat.le_mul_of_pos_left m (by omega)
    obtain ⟨d, hd⟩ : ∃ d, k*m+s = (m+j)+d+2 := ⟨k*m+s-(m+j)-2, by omega⟩
    rw [hd]
    exact (p473_beta (m+j) d).1
  have hfac : ∀ (m : ℕ) (x : ℝ), (x-1)^(m+j) / x^(k*m+s) = (x-1)^j / x^s * ((x-1)/x^k)^m := by
    intro m x
    rw [pow_add, pow_add, pow_mul, div_pow]
    ring
  have hn : ∀ x : ℝ, 1 < x → 0 ≤ (x-1)^j / x^s := by
    intro x hx
    exact div_nonneg (pow_nonneg (by linarith) j) (le_of_lt (pow_pos (by linarith) s))
  have hcl : MeasureTheory.IntegrableOn (fun x : ℝ => (x-1)^j / x^s * (1 - (x-1)/x^k)⁻¹) (Set.Ioi 1) := by
    have hm : Measurable (fun x : ℝ => (x-1)^j / x^s * (1 - (x-1)/x^k)⁻¹) := by fun_prop
    refine MeasureTheory.Integrable.mono' (hh.const_mul (4/3)) hm.aestronglyMeasurable ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun x hx => ?_))
    have hx1 : (1:ℝ) < x := hx
    have hw := p473_w k hk x hx1
    have h1 : (0:ℝ) < 1 - (x-1)/x^k := by linarith [hw.2]
    have h2 : (1 - (x-1)/x^k)⁻¹ ≤ 4/3 := by
      rw [inv_le_comm₀ h1 (by norm_num)]
      linarith [hw.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hn x hx1) (le_of_lt (inv_pos.mpr h1)))]
    linarith [mul_le_mul_of_nonneg_left h2 (hn x hx1)]
  refine ⟨hcl, ?_⟩
  have hsum : Summable (fun m : ℕ => ∫ x in Set.Ioi (1:ℝ), ‖(x-1)^(m+j) / x^(k*m+s)‖) := by
    refine Summable.of_nonneg_of_le (fun m => MeasureTheory.integral_nonneg (fun x => norm_nonneg _)) (fun m => ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/4:ℝ) < 1)).mul_right
        (∫ x in Set.Ioi (1:ℝ), (x-1)^j / x^s))
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on (hF m).norm (hh.const_mul _) measurableSet_Ioi (fun x hx => ?_)
    have hx1 : (1:ℝ) < x := hx
    have hw := p473_w k hk x hx1
    rw [hfac, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hn x hx1) (pow_nonneg hw.1 m))]
    have h3 := pow_le_pow_left₀ hw.1 hw.2 m
    linarith [mul_le_mul_of_nonneg_left h3 (hn x hx1)]
  have hsm := MeasureTheory.hasSum_integral_of_summable_integral_norm hF hsum
  have heq : ∫ x in Set.Ioi (1:ℝ), ∑' m : ℕ, (x-1)^(m+j) / x^(k*m+s) =
      ∫ x in Set.Ioi (1:ℝ), (x-1)^j / x^s * (1 - (x-1)/x^k)⁻¹ := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx1 : (1:ℝ) < x := hx
    have hw := p473_w k hk x hx1
    show ∑' m : ℕ, (x-1)^(m+j) / x^(k*m+s) = (x-1)^j / x^s * (1 - (x-1)/x^k)⁻¹
    simp only [hfac]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hw.1 (by linarith [hw.2])]
  rw [heq] at hsm
  exact hsm

-- MODULE 4: the two series as integrals over (1, ∞)
theorem p473_pne (K : ℕ) (x : ℝ) (hx : 1 < x) :
    x ^ (K+3) ≠ 0 ∧ x ^ (K+3) - x + 1 ≠ 0 ∧ 1 - (x-1)/x^(K+3) = (x ^ (K+3) - x + 1) / x ^ (K+3) := by
  have hx0 : (0:ℝ) < x := by linarith
  have hw := p473_w (K+3) (by omega) x hx
  have hp : (0:ℝ) < x ^ (K+3) := pow_pos hx0 _
  have h1 := hw.2
  rw [div_le_iff₀ hp] at h1
  refine ⟨ne_of_gt hp, ne_of_gt (by linarith), ?_⟩
  field_simp
  ring

theorem p473_serB (k : ℕ) (hk : 3 ≤ k) :
    MeasureTheory.IntegrableOn (fun x : ℝ => 1 / (x * (x ^ k - x + 1))) (Set.Ioi 1) ∧
    HasSum (bTermK k) ((k:ℝ) * ∫ x in Set.Ioi (1 : ℝ), 1 / (x * (x ^ k - x + 1))) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨hcl, hs⟩ := p473_series (K+3) 0 (K+3+1) (by omega) (by omega)
  have hEq : Set.EqOn (fun x : ℝ => (x-1)^0 / x^(K+3+1) * (1 - (x-1)/x^(K+3))⁻¹)
      (fun x : ℝ => 1 / (x * (x ^ (K+3) - x + 1))) (Set.Ioi 1) := by
    intro x hx
    have hx1 : (1:ℝ) < x := hx
    have hx0 : x ≠ 0 := ne_of_gt (by linarith)
    obtain ⟨hp, hq, h1⟩ := p473_pne K x hx1
    show (x-1)^0 / x^(K+3+1) * (1 - (x-1)/x^(K+3))⁻¹ = 1 / (x * (x ^ (K+3) - x + 1))
    rw [h1, inv_div, pow_zero, pow_succ x (K+3)]
    field_simp
  refine ⟨hcl.congr_fun hEq measurableSet_Ioi, ?_⟩
  rw [← MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hEq]
  have h2 := hs.mul_left ((K+3 : ℕ) : ℝ)
  have hf : (fun m : ℕ => ((K+3 : ℕ) : ℝ) * ∫ x in Set.Ioi (1:ℝ), (x-1)^(m+0) / x^((K+3)*m+(K+3+1))) =
      bTermK (K+3) := by
    funext m
    have e5 : ((K + 3 : ℕ) : ℝ) = (K:ℝ) + 3 := by push_cast; ring
    simp only [add_zero]
    rw [p473_bK, show (K+3)*m+(K+3+1) = m + (K+2)*(m+1) + 2 by ring, (p473_beta m ((K+2)*(m+1))).2,
      show m + (K+2)*(m+1) + 1 = (K+3)*(m+1) by ring, e5]
  rw [hf] at h2
  exact h2

theorem p473_serA (k : ℕ) (hk : 3 ≤ k) :
    MeasureTheory.IntegrableOn (fun x : ℝ => (((k : ℝ) - 1) * x - k) / (x ^ k - x + 1)) (Set.Ioi 1) ∧
    HasSum (aTermK k) ((((k:ℝ) - 1) * ((k:ℝ) - 2)) *
      ∫ x in Set.Ioi (1 : ℝ), (((k : ℝ) - 1) * x - k) / (x ^ k - x + 1)) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨hcl1, hs1⟩ := p473_series (K+3) 1 (K+3) (by omega) (by omega)
  obtain ⟨hcl0, hs0⟩ := p473_series (K+3) 0 (K+3) (by omega) (by omega)
  have hEq : Set.EqOn (fun x : ℝ => (((K+3 : ℕ) : ℝ) - 1) * ((x-1)^1 / x^(K+3) * (1 - (x-1)/x^(K+3))⁻¹) -
        (x-1)^0 / x^(K+3) * (1 - (x-1)/x^(K+3))⁻¹)
      (fun x : ℝ => ((((K+3 : ℕ) : ℝ) - 1) * x - ((K+3 : ℕ) : ℝ)) / (x ^ (K+3) - x + 1)) (Set.Ioi 1) := by
    intro x hx
    have hx1 : (1:ℝ) < x := hx
    obtain ⟨hp, hq, h1⟩ := p473_pne K x hx1
    show (((K+3 : ℕ) : ℝ) - 1) * ((x-1)^1 / x^(K+3) * (1 - (x-1)/x^(K+3))⁻¹) -
        (x-1)^0 / x^(K+3) * (1 - (x-1)/x^(K+3))⁻¹ = ((((K+3 : ℕ) : ℝ) - 1) * x - ((K+3 : ℕ) : ℝ)) / (x ^ (K+3) - x + 1)
    rw [h1, inv_div, pow_zero, pow_one]
    push_cast
    field_simp
    ring
  have hi1 := hcl1.const_mul (((K+3 : ℕ) : ℝ) - 1)
  have hi : MeasureTheory.IntegrableOn (fun x : ℝ => (((K+3 : ℕ) : ℝ) - 1) * ((x-1)^1 / x^(K+3) * (1 - (x-1)/x^(K+3))⁻¹) -
      (x-1)^0 / x^(K+3) * (1 - (x-1)/x^(K+3))⁻¹) (Set.Ioi 1) := hi1.sub hcl0
  refine ⟨hi.congr_fun hEq measurableSet_Ioi, ?_⟩
  rw [← MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hEq, MeasureTheory.integral_sub hi1 hcl0,
    MeasureTheory.integral_const_mul]
  have h2 := ((hs1.mul_left (((K+3 : ℕ) : ℝ) - 1)).sub hs0).mul_left
    ((((K+3 : ℕ) : ℝ) - 1) * (((K+3 : ℕ) : ℝ) - 2))
  have hf : (fun m : ℕ => ((((K+3 : ℕ) : ℝ) - 1) * (((K+3 : ℕ) : ℝ) - 2)) *
      ((((K+3 : ℕ) : ℝ) - 1) * (∫ x in Set.Ioi (1:ℝ), (x-1)^(m+1) / x^((K+3)*m+(K+3))) -
        ∫ x in Set.Ioi (1:ℝ), (x-1)^(m+0) / x^((K+3)*m+(K+3)))) = aTermK (K+3) := by
    funext m
    have e5 : ((K + 3 : ℕ) : ℝ) = (K:ℝ) + 3 := by push_cast; ring
    have i1 : ∫ x in Set.Ioi (1:ℝ), (x-1)^(m+1) / x^((K+3)*m+(K+3)) =
        ((m+1).factorial : ℝ) * (((K+2)*m+K).factorial : ℝ) / (((K+3)*m+K+2).factorial : ℝ) := by
      rw [show (K+3)*m+(K+3) = (m+1) + ((K+2)*m+K) + 2 by ring, (p473_beta (m+1) ((K+2)*m+K)).2,
        show m+1+((K+2)*m+K)+1 = (K+3)*m+K+2 by ring]
    have i0 : ∫ x in Set.Ioi (1:ℝ), (x-1)^(m+0) / x^((K+3)*m+(K+3)) =
        (m.factorial : ℝ) * (((K+2)*m+K+1).factorial : ℝ) / (((K+3)*m+K+2).factorial : ℝ) := by
      simp only [add_zero]
      rw [show (K+3)*m+(K+3) = m + ((K+2)*m+K+1) + 2 by ring, (p473_beta m ((K+2)*m+K+1)).2,
        show m+((K+2)*m+K+1)+1 = (K+3)*m+K+2 by ring]
    rw [i1, i0, p473_aK, Nat.factorial_succ m, Nat.factorial_succ ((K+2)*m+K), e5]
    have hG : ((((K+3)*m+K+2).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    push_cast
    field_simp
    ring
  rw [hf] at h2
  exact h2

-- MODULE 5: the polynomial X^k - X + 1 and its roots
theorem p473_evalP (k : ℕ) (z : ℂ) : (P k).eval z = z ^ k - z + 1 := by
  simp only [P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one]

theorem p473_evalD (K : ℕ) (z : ℂ) :
    (Polynomial.derivative (P (K+3))).eval z = ((K:ℂ)+3) * z ^ (K+2) - 1 := by
  simp only [P, Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
    Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
    add_zero, show K + 3 - 1 = K + 2 from rfl]
  push_cast
  ring

theorem p473_ne0 (k : ℕ) : P k ≠ 0 := by
  intro h
  have h1 := p473_evalP k 1
  rw [h, Polynomial.eval_zero, one_pow, sub_self, zero_add] at h1
  exact zero_ne_one h1

theorem p473_evalReal (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (hx : 1 ≤ x) : (P k).eval (x:ℂ) ≠ 0 := by
  rw [p473_evalP]
  have h1 : x ≤ x ^ k := le_self_pow₀ hx (by omega)
  have h2 : ((x ^ k - x + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith))
  intro h
  apply h2
  push_cast
  exact h

theorem p473_subne (k : ℕ) (r z : ℂ) (hr : r ∈ (P k).roots) (hz : (P k).eval z ≠ 0) : z - r ≠ 0 := by
  intro h
  have h1 : z = r := sub_eq_zero.mp h
  rw [h1] at hz
  exact hz ((Polynomial.mem_roots (p473_ne0 k)).mp hr)

theorem p473_slit (k : ℕ) (hk : 3 ≤ k) (r : ℂ) (hr : r ∈ (P k).roots) (x : ℝ) (hx : 1 ≤ x) :
    (x:ℂ) - r ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hcon
  have h1 : ¬ (0 < ((x:ℂ) - r).re) := fun h => hcon (Or.inl h)
  have h2 : ((x:ℂ) - r).im = 0 := by
    by_contra h
    exact hcon (Or.inr h)
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im] at h1 h2
  have hr' : r = ((r.re : ℝ) : ℂ) :=
    Complex.ext (by rw [Complex.ofReal_re]) (by rw [Complex.ofReal_im]; linarith)
  have hroot : (P k).eval r = 0 := (Polynomial.mem_roots (p473_ne0 k)).mp hr
  rw [hr'] at hroot
  exact p473_evalReal k (by omega) r.re (by linarith) hroot

theorem p473_L (k : ℕ) (z : ℂ) (hz : (P k).eval z ≠ 0) :
    ((P k).roots.map (fun r => 1 / (z - r))).sum = (Polynomial.derivative (P k)).eval z / (P k).eval z :=
  ((IsAlgClosed.splits (P k)).eval_derivative_div_eval_of_ne_zero hz).symm

theorem p473_deg (K : ℕ) : (P (K+3)).natDegree = K + 3 := by
  unfold P
  compute_degree!

theorem p473_monic (K : ℕ) : (P (K+3)).Monic := by
  unfold P
  monicity!

theorem p473_sumr (k : ℕ) (hk : 3 ≤ k) : ((P k).roots.map (fun r => r)).sum = 0 := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := (IsAlgClosed.splits (P (K+3))).nextCoeff_eq_neg_sum_roots_of_monic (p473_monic K)
  rw [Polynomial.nextCoeff_of_natDegree_pos (by rw [p473_deg]; omega), p473_deg] at h
  have hc : (P (K+3)).coeff (K + 3 - 1) = 0 := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  rw [hc] at h
  rw [Multiset.map_id']
  exact neg_eq_zero.mp h.symm

theorem p473_dne (K : ℕ) (r : ℂ) (hr : r ∈ (P (K+3)).roots) : ((K:ℂ)+2) * r - ((K:ℂ)+3) ≠ 0 := by
  intro h
  have hK : ((K:ℝ)+2) ≠ 0 := by positivity
  have hK' : ((K:ℂ)+2) ≠ 0 := by exact_mod_cast hK
  have hx : (1:ℝ) ≤ ((K:ℝ)+3) / ((K:ℝ)+2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hr' : r = (((((K:ℝ)+3) / ((K:ℝ)+2) : ℝ)) : ℂ) := by
    push_cast
    rw [eq_div_iff hK']
    linear_combination h
  have hroot : (P (K+3)).eval r = 0 := (Polynomial.mem_roots (p473_ne0 _)).mp hr
  rw [hr'] at hroot
  exact p473_evalReal (K+3) (by omega) _ hx hroot

theorem p473_sumcK (K : ℕ) : ((P (K+3)).roots.map (fun r => 1 / (((K:ℂ)+2) * r - ((K:ℂ)+3)))).sum = -1 := by
  have hK : ((K:ℝ)+2) ≠ 0 := by positivity
  have hK' : ((K:ℂ)+2) ≠ 0 := by exact_mod_cast hK
  have hx : (1:ℝ) ≤ ((K:ℝ)+3) / ((K:ℝ)+2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hz := p473_evalReal (K+3) (by omega) _ hx
  generalize hz0 : (((((K:ℝ)+3) / ((K:ℝ)+2) : ℝ)) : ℂ) = z0 at hz
  have hz1 : ((K:ℂ)+2) * z0 = (K:ℂ)+3 := by
    rw [← hz0]
    push_cast
    field_simp
  have hterm : ∀ r ∈ (P (K+3)).roots, 1 / (((K:ℂ)+2) * r - ((K:ℂ)+3)) = (-(1 / ((K:ℂ)+2))) * (1 / (z0 - r)) := by
    intro r hr
    have h1 := p473_subne _ r z0 hr hz
    have h2 := p473_dne K r hr
    have h3 : ((K:ℂ)+2) * r - ((K:ℂ)+3) = -(((K:ℂ)+2) * (z0 - r)) := by linear_combination hz1
    rw [h3]
    field_simp
  rw [Multiset.map_congr rfl hterm, Multiset.sum_map_mul_left, p473_L _ _ hz, p473_evalD]
  rw [p473_evalP] at hz ⊢
  have hnum : ((K:ℂ)+3) * z0 ^ (K+2) - 1 = ((K:ℂ)+2) * (z0 ^ (K+3) - z0 + 1) := by
    linear_combination (1 - z0 ^ (K+2)) * hz1
  rw [hnum]
  field_simp

theorem p473_sumc (k : ℕ) (hk : 3 ≤ k) : ((P k).roots.map (fun r => 1 / (((k:ℂ) - 1) * r - k))).sum = -1 := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [← p473_sumcK K]
  refine congrArg Multiset.sum (Multiset.map_congr rfl (fun r _ => ?_))
  push_cast
  ring

theorem p473_pfA (k : ℕ) (hk : 3 ≤ k) (x : ℝ) (hx : 1 ≤ x) : ((P k).roots.map (fun r => r / ((x:ℂ) - r))).sum =
    (((((k : ℝ) - 1) * x - k) / (x ^ k - x + 1) : ℝ) : ℂ) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hz := p473_evalReal (K+3) (by omega) x hx
  have hterm : ∀ r ∈ (P (K+3)).roots, r / ((x:ℂ) - r) = (x:ℂ) * (1 / ((x:ℂ) - r)) - 1 := by
    intro r hr
    have h1 := p473_subne _ r x hr hz
    field_simp
    ring
  rw [Multiset.map_congr rfl hterm, Multiset.sum_map_sub, Multiset.sum_map_mul_left, p473_L _ _ hz,
    Multiset.map_const', Multiset.sum_replicate, ← (IsAlgClosed.splits (P (K+3))).natDegree_eq_card_roots,
    p473_deg, p473_evalD]
  rw [p473_evalP] at hz ⊢
  push_cast
  rw [nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem p473_pfB (k : ℕ) (hk : 3 ≤ k) (x : ℝ) (hx : 1 ≤ x) (hx0 : ((k:ℝ) - 1) * x - k ≠ 0) :
    ((P k).roots.map (fun r => 1 / (((k:ℂ) - 1) * r - k) / ((x:ℂ) - r))).sum + ((x⁻¹ : ℝ) : ℂ) =
    ((1 / (x * (x ^ k - x + 1)) : ℝ) : ℂ) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hz := p473_evalReal (K+3) (by omega) x hx
  have hxc : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith))
  have hd0 : ((K:ℂ)+2) * (x:ℂ) - ((K:ℂ)+3) ≠ 0 := by
    have h := Complex.ofReal_ne_zero.mpr hx0
    push_cast at h
    intro h0
    apply h
    linear_combination h0
  have hterm : ∀ r ∈ (P (K+3)).roots, 1 / ((((K+3 : ℕ) : ℂ) - 1) * r - ((K+3 : ℕ) : ℂ)) / ((x:ℂ) - r) =
      (1 / (((K:ℂ)+2) * (x:ℂ) - ((K:ℂ)+3))) *
        (((K:ℂ)+2) * (1 / (((K:ℂ)+2) * r - ((K:ℂ)+3))) + 1 / ((x:ℂ) - r)) := by
    intro r hr
    have h1 := p473_subne _ r x hr hz
    have h2 := p473_dne K r hr
    have h3 : (((K+3 : ℕ) : ℂ) - 1) * r - ((K+3 : ℕ) : ℂ) = ((K:ℂ)+2) * r - ((K:ℂ)+3) := by
      push_cast
      ring
    rw [h3]
    field_simp
    ring
  rw [Multiset.map_congr rfl hterm, Multiset.sum_map_mul_left, Multiset.sum_map_add, Multiset.sum_map_mul_left,
    p473_sumcK, p473_L _ _ hz, p473_evalD]
  rw [p473_evalP] at hz ⊢
  push_cast
  field_simp
  ring

-- MODULE 6: sums of complex logarithms along the real ray
theorem p473_deriv1 (a : ℂ) (x : ℝ) (h : (x:ℂ) - a ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℝ => Complex.log ((t:ℂ) - a)) (1 / ((x:ℂ) - a)) x := by
  have h0 : HasDerivAt (fun t : ℝ => ((t:ℝ):ℂ)) ((1:ℝ):ℂ) x := (hasDerivAt_id x).ofReal_comp
  rw [Complex.ofReal_one] at h0
  exact (h0.sub_const a).clog_real h

theorem p473_deriv (s : Multiset ℂ) (c : ℂ → ℂ) (x : ℝ) (h : ∀ r ∈ s, (x:ℂ) - r ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℝ => (s.map (fun r => c r * Complex.log ((t:ℂ) - r))).sum)
      ((s.map (fun r => c r / ((x:ℂ) - r))).sum) x := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.sum_zero]
    exact hasDerivAt_const x 0
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have h1 := (p473_deriv1 a x (h a (Multiset.mem_cons_self a s))).const_mul (c a)
    have h2 := ih (fun r hr => h r (Multiset.mem_cons_of_mem hr))
    have h3 : HasDerivAt (fun t : ℝ => c a * Complex.log ((t:ℂ) - a) +
        (s.map (fun r => c r * Complex.log ((t:ℂ) - r))).sum)
        (c a * (1 / ((x:ℂ) - a)) + (s.map (fun r => c r / ((x:ℂ) - r))).sum) x := h1.add h2
    refine h3.congr_deriv ?_
    rw [mul_one_div]

theorem p473_lim1 (a c0 : ℂ) : Filter.Tendsto (fun t : ℝ =>
    c0 * Complex.log ((t:ℂ) - a) - c0 * ((Real.log t : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    rw [Complex.ofReal_zero] at h
    exact h
  have h1 : Filter.Tendsto (fun t : ℝ => 1 - a * ((t⁻¹ : ℝ) : ℂ)) Filter.atTop (nhds 1) := by
    have h := (hinv.const_mul a).const_sub 1
    rw [mul_zero, sub_zero] at h
    exact h
  have h2 : Filter.Tendsto (fun t : ℝ => c0 * Complex.log (1 - a * ((t⁻¹ : ℝ) : ℂ))) Filter.atTop (nhds 0) := by
    have hc := (continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp h1
    rw [Complex.log_one] at hc
    have h := hc.const_mul c0
    rw [mul_zero] at h
    exact h
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (‖a‖), Filter.eventually_gt_atTop (0:ℝ)] with t hta ht
  have htc : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  have hne : (1 - a * ((t⁻¹ : ℝ) : ℂ)) ≠ 0 := by
    intro h0
    have h3 : a * ((t⁻¹ : ℝ) : ℂ) = 1 := (sub_eq_zero.mp h0).symm
    have hn := congrArg norm h3
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), norm_one,
      ← div_eq_mul_inv, div_eq_one_iff_eq (ne_of_gt ht)] at hn
    linarith
  have he : (t:ℂ) - a = ((t:ℝ):ℂ) * (1 - a * ((t⁻¹ : ℝ) : ℂ)) := by
    rw [Complex.ofReal_inv]
    field_simp
  rw [he, Complex.log_ofReal_mul ht hne]
  ring

theorem p473_lim (s : Multiset ℂ) (c : ℂ → ℂ) : Filter.Tendsto (fun t : ℝ =>
    (s.map (fun r => c r * Complex.log ((t:ℂ) - r))).sum - (s.map c).sum * ((Real.log t : ℝ) : ℂ))
    Filter.atTop (nhds 0) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.sum_zero, zero_mul, sub_zero]
    exact tendsto_const_nhds
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have h := (p473_lim1 a (c a)).add ih
    rw [add_zero] at h
    refine h.congr (fun t => ?_)
    ring

-- MODULE 7: the integrals as sums of logarithms over the roots
theorem p473_rootA (k : ℕ) (hk : 3 ≤ k)
    (hint : MeasureTheory.IntegrableOn (fun x : ℝ => (((k : ℝ) - 1) * x - k) / (x ^ k - x + 1)) (Set.Ioi 1)) :
    ((∫ x in Set.Ioi (1 : ℝ), (((k : ℝ) - 1) * x - k) / (x ^ k - x + 1) : ℝ) : ℂ) =
      -((P k).roots.map (fun r => r * Complex.log (1 - r))).sum := by
  have hderiv : ∀ x ∈ Set.Ici (1:ℝ),
      HasDerivAt (fun t : ℝ => ((P k).roots.map (fun r => r * Complex.log ((t:ℂ) - r))).sum)
        (((((k : ℝ) - 1) * x - k) / (x ^ k - x + 1) : ℝ) : ℂ) x := by
    intro x hx
    have h := p473_deriv (P k).roots (fun r => r) x (fun r hr => p473_slit k hk r hr x hx)
    rw [p473_pfA k hk x hx] at h
    exact h
  have hlim : Filter.Tendsto (fun t : ℝ => ((P k).roots.map (fun r => r * Complex.log ((t:ℂ) - r))).sum)
      Filter.atTop (nhds 0) := by
    have h := p473_lim (P k).roots (fun r => r)
    rw [p473_sumr k hk] at h
    simp only [zero_mul, sub_zero] at h
    exact h
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint.ofReal hlim
  rw [integral_complex_ofReal] at h
  rw [h, zero_sub, Complex.ofReal_one]

theorem p473_rootB (k : ℕ) (hk : 3 ≤ k)
    (hint : MeasureTheory.IntegrableOn (fun x : ℝ => 1 / (x * (x ^ k - x + 1))) (Set.Ioi 1)) :
    ((∫ x in Set.Ioi (1 : ℝ), 1 / (x * (x ^ k - x + 1)) : ℝ) : ℂ) =
      -((P k).roots.map (fun r => Complex.log (1 - r) / (((k : ℂ) - 1) * r - k))).sum := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hderiv : ∀ x ∈ Set.Ici (1:ℝ),
      HasDerivAt (fun t : ℝ => ((P k).roots.map (fun r => 1 / (((k:ℂ) - 1) * r - k) * Complex.log ((t:ℂ) - r))).sum +
          ((Real.log t : ℝ) : ℂ))
        (((P k).roots.map (fun r => 1 / (((k:ℂ) - 1) * r - k) / ((x:ℂ) - r))).sum + ((x⁻¹ : ℝ) : ℂ)) x := by
    intro x hx
    have hx1 : (1:ℝ) ≤ x := hx
    have h1 := p473_deriv (P k).roots (fun r => 1 / (((k:ℂ) - 1) * r - k)) x (fun r hr => p473_slit k hk r hr x hx)
    have h2 : HasDerivAt (fun t : ℝ => ((Real.log t : ℝ) : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
      (Real.hasDerivAt_log (ne_of_gt (by linarith))).ofReal_comp
    exact h1.add h2
  have hlim : Filter.Tendsto (fun t : ℝ =>
      ((P k).roots.map (fun r => 1 / (((k:ℂ) - 1) * r - k) * Complex.log ((t:ℂ) - r))).sum + ((Real.log t : ℝ) : ℂ))
      Filter.atTop (nhds 0) := by
    have h := p473_lim (P k).roots (fun r => 1 / (((k:ℂ) - 1) * r - k))
    refine h.congr (fun t => ?_)
    rw [p473_sumc k hk]
    ring
  have hae : (fun x : ℝ => ((P k).roots.map (fun r => 1 / (((k:ℂ) - 1) * r - k) / ((x:ℂ) - r))).sum + ((x⁻¹ : ℝ) : ℂ))
      =ᵐ[MeasureTheory.volume.restrict (Set.Ioi (1:ℝ))] (fun x : ℝ => ((1 / (x * (x ^ k - x + 1)) : ℝ) : ℂ)) := by
    have h0 : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), x ∉ ({(k:ℝ) / ((k:ℝ) - 1)} : Set ℝ) :=
      (Set.countable_singleton _).ae_notMem _
    filter_upwards [MeasureTheory.ae_restrict_of_ae h0, MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx hx1
    have hx2 : (1:ℝ) < x := hx1
    refine p473_pfB k hk x (le_of_lt hx2) (fun h => hx ?_)
    rw [Set.mem_singleton_iff, eq_div_iff (ne_of_gt (by linarith))]
    linarith
  have hintG := hint.ofReal.congr (Filter.EventuallyEq.symm hae)
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hintG hlim
  rw [MeasureTheory.integral_congr_ae hae, integral_complex_ofReal] at h
  rw [h, zero_sub, Real.log_one, Complex.ofReal_zero, add_zero, Complex.ofReal_one]
  refine congrArg Neg.neg (congrArg Multiset.sum (Multiset.map_congr rfl (fun r _ => ?_)))
  ring

end Mse2084716Corrected

open OMA.S_mse_2084716 Mse2084716Corrected in
theorem OMA.solution : type_of% @OMA.S_mse_2084716.main := by
  refine ⟨p473_old, ?_⟩
  intro k hk
  obtain ⟨hiA, hsA⟩ := p473_serA k hk
  obtain ⟨hiB, hsB⟩ := p473_serB k hk
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hc : ((k : ℝ) - 1) * ((k : ℝ) - 2) ≠ 0 := mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (by linarith))
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt (by linarith)
  refine ⟨hsA.summable, hsB.summable, hiA, hiB, ?_, p473_rootA k hk hiA, ?_, p473_rootB k hk hiB⟩
  · rw [hsA.tsum_eq, mul_div_cancel_left₀ _ hc]
  · rw [hsB.tsum_eq, mul_div_cancel_left₀ _ hk0]
