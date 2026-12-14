import OMAStatements.S_mo_261217

import Mathlib

/-!
# MathOverflow 261217: ₂F₁(α, α+1; m; z) · ₂F₁(α, α+1; n; z) = ₄F₃(α, α+1, α+1/2, α+1; 2α+1, m, n; 4z(1−z))

Cauchy product, a common order-3 recurrence for the coefficients, and the identity theorem on (0, 1/4).
-/

namespace MO261217Corrected
open OMA.S_mo_261217

open Filter Topology

noncomputable def hgA (a b c : ℝ) (k : ℕ) : ℝ := poch a k * poch b k / (poch c k * k.factorial)

theorem hg_poch_succ (x : ℝ) (k : ℕ) : poch x (k + 1) = poch x k * (x + k) :=
  Finset.prod_range_succ _ _

theorem hg_poch_pos (x : ℝ) (hx : 0 < x) (k : ℕ) : 0 < poch x k :=
  Finset.prod_pos (fun i _ => by positivity)

noncomputable def hgB (a₁ a₂ a₃ a₄ b₁ b₂ b₃ : ℝ) (k : ℕ) : ℝ :=
  poch a₁ k * poch a₂ k * poch a₃ k * poch a₄ k /
    (poch b₁ k * poch b₂ k * poch b₃ k * k.factorial)

theorem hg_ratio_tendsto (p q : ℝ) :
    Tendsto (fun n : ℕ => (p + n) / (q + n)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (1 + p / (n : ℝ)) / (1 + q / (n : ℝ))) atTop
      (𝓝 ((1 + 0) / (1 + 0))) :=
    Tendsto.div (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat p))
      (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat q)) (by norm_num)
  rw [show ((1 : ℝ) + 0) / (1 + 0) = 1 by norm_num] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have e1 : 1 + p / (n : ℝ) = (p + n) / n := by field_simp; ring
  have e2 : 1 + q / (n : ℝ) = (q + n) / n := by field_simp; ring
  rw [e1, e2, div_div_div_cancel_right₀ hn']

theorem hg_radius (c r : ℕ → ℝ) (hc : ∀ n, c n ≠ 0) (hrec : ∀ n, c (n + 1) = c n * r n)
    (hr : Tendsto r atTop (𝓝 1)) : (FormalMultilinearSeries.ofScalars ℝ c).radius = 1 := by
  have h : Tendsto (fun n => ‖c n.succ‖ / ‖c n‖) atTop (𝓝 ((1 : NNReal) : ℝ)) := by
    have e : (fun n => ‖c n.succ‖ / ‖c n‖) = fun n => |r n| := by
      funext n
      rw [Nat.succ_eq_add_one, hrec n, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        mul_div_cancel_left₀ _ (abs_ne_zero.mpr (hc n))]
    rw [e, NNReal.coe_one]
    simpa only [abs_one] using hr.abs
  rw [FormalMultilinearSeries.ofScalars_radius_eq_inv_of_tendsto ℝ c one_ne_zero h, inv_one,
    ENNReal.coe_one]

theorem hg_analytic (c : ℕ → ℝ) (h : (FormalMultilinearSeries.ofScalars ℝ c).radius = 1)
    (z : ℝ) (hz : |z| < 1) : AnalyticAt ℝ (fun z => ∑' n, c n * z ^ n) z := by
  have hmem : z ∈ Metric.eball (0 : ℝ) (FormalMultilinearSeries.ofScalars ℝ c).radius := by
    rw [h, mem_eball_zero_iff, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_lt_one]
    exact hz
  have hp := (FormalMultilinearSeries.ofScalars ℝ c).hasFPowerSeriesOnBall (by rw [h]; norm_num)
  have e : (FormalMultilinearSeries.ofScalars ℝ c).sum = fun z => ∑' n, c n * z ^ n := by
    funext w
    exact FormalMultilinearSeries.ofScalars_sum_eq c w
  rw [← e]
  exact hp.analyticAt_of_mem hmem

theorem hg_summable (c : ℕ → ℝ) (h : (FormalMultilinearSeries.ofScalars ℝ c).radius = 1)
    (z : ℝ) (hz : |z| < 1) : Summable (fun n => ‖c n * z ^ n‖) := by
  have hmem : z ∈ Metric.eball (0 : ℝ) (FormalMultilinearSeries.ofScalars ℝ c).radius := by
    rw [h, mem_eball_zero_iff, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_lt_one]
    exact hz
  have := (FormalMultilinearSeries.ofScalars ℝ c).summable_norm_apply hmem
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using this

theorem hg_radA (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (FormalMultilinearSeries.ofScalars ℝ (hgA a b c)).radius = 1 := by
  refine hg_radius _ (fun n => (a + n) / (1 + n) * ((b + n) / (c + n))) ?_ ?_ ?_
  · intro k
    unfold hgA
    have := hg_poch_pos a ha k
    have := hg_poch_pos b hb k
    have := hg_poch_pos c hc k
    have := Nat.factorial_pos k
    positivity
  · intro k
    unfold hgA
    have h1 := (hg_poch_pos c hc k).ne'
    have h2 : (c + k) ≠ 0 := by positivity
    have h3 : ((k.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    have h4 : (1 + (k : ℝ)) ≠ 0 := by positivity
    rw [hg_poch_succ, hg_poch_succ, hg_poch_succ, Nat.factorial_succ, Nat.cast_mul]
    field_simp
    push_cast
    ring
  · simpa only [mul_one] using (hg_ratio_tendsto a 1).mul (hg_ratio_tendsto b c)

theorem hg_radB (a₁ a₂ a₃ a₄ b₁ b₂ b₃ : ℝ) (h1 : 0 < a₁) (h2 : 0 < a₂) (h3 : 0 < a₃)
    (h4 : 0 < a₄) (h5 : 0 < b₁) (h6 : 0 < b₂) (h7 : 0 < b₃) :
    (FormalMultilinearSeries.ofScalars ℝ (hgB a₁ a₂ a₃ a₄ b₁ b₂ b₃)).radius = 1 := by
  refine hg_radius _ (fun n => (a₁ + n) / (1 + n) * ((a₂ + n) / (b₁ + n)) *
    ((a₃ + n) / (b₂ + n)) * ((a₄ + n) / (b₃ + n))) ?_ ?_ ?_
  · intro k
    unfold hgB
    have := hg_poch_pos a₁ h1 k
    have := hg_poch_pos a₂ h2 k
    have := hg_poch_pos a₃ h3 k
    have := hg_poch_pos a₄ h4 k
    have := hg_poch_pos b₁ h5 k
    have := hg_poch_pos b₂ h6 k
    have := hg_poch_pos b₃ h7 k
    have := Nat.factorial_pos k
    positivity
  · intro k
    unfold hgB
    have e1 := (hg_poch_pos b₁ h5 k).ne'
    have e2 := (hg_poch_pos b₂ h6 k).ne'
    have e3 := (hg_poch_pos b₃ h7 k).ne'
    have e4 : (b₁ + k) ≠ 0 := by positivity
    have e5 : (b₂ + k) ≠ 0 := by positivity
    have e6 : (b₃ + k) ≠ 0 := by positivity
    have e7 : ((k.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    have e8 : (1 + (k : ℝ)) ≠ 0 := by positivity
    simp only [hg_poch_succ, Nat.factorial_succ, Nat.cast_mul]
    field_simp
    push_cast
    ring
  · simpa only [mul_one] using (((hg_ratio_tendsto a₁ 1).mul (hg_ratio_tendsto a₂ b₁)).mul
      (hg_ratio_tendsto a₃ b₂)).mul (hg_ratio_tendsto a₄ b₃)

noncomputable def hgV0 (x c : ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, hgA x (x + 1) c p.1 * hgA x (x + 1) (2 * x + 2 - c) p.2

noncomputable def hgV1 (x c : ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
    (p.1 : ℝ) * (hgA x (x + 1) c p.1 * hgA x (x + 1) (2 * x + 2 - c) p.2)

noncomputable def hgV2 (x c : ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
    (p.2 : ℝ) * (hgA x (x + 1) c p.1 * hgA x (x + 1) (2 * x + 2 - c) p.2)

noncomputable def hgV3 (x c : ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
    (p.1 : ℝ) * (p.2 : ℝ) * (hgA x (x + 1) c p.1 * hgA x (x + 1) (2 * x + 2 - c) p.2)

theorem hg_recA (a c : ℝ) (hc : 0 < c) (k : ℕ) :
    hgA a (a + 1) c (k + 1) * (((k : ℝ) + 1) * (c + k)) = hgA a (a + 1) c k * ((a + k) * (a + 1 + k)) := by
  unfold hgA
  have h1 := (hg_poch_pos c hc k).ne'
  have h2 : (c + k) ≠ 0 := by positivity
  have h3 : ((k.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have h4 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [hg_poch_succ, hg_poch_succ, hg_poch_succ, Nat.factorial_succ, Nat.cast_mul]
  push_cast
  field_simp
  try ring

theorem hg_R0 (x c : ℝ) (n : ℕ) : hgV1 x c n + hgV2 x c n = (n : ℝ) * hgV0 x c n := by
  unfold hgV0 hgV1 hgV2
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hpn : (p.1 : ℝ) + p.2 = n := by exact_mod_cast Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [← hpn]
  ring

theorem hg_E1 (x c : ℝ) (hc : 0 < c) (n m : ℕ) (hm : m = n + 1) :
    ((n : ℝ) + 1 + c - 1) * hgV1 x c m - hgV3 x c m =
      ((n : ℝ) + 1 + 2 * x) * hgV1 x c n + x * (x + 1) * hgV0 x c n - hgV3 x c n := by
  subst hm
  unfold hgV0 hgV1 hgV3
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [Finset.Nat.sum_antidiagonal_succ]
  simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero, zero_add]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hpn : (n : ℝ) = p.1 + p.2 := by
    exact_mod_cast (Finset.HasAntidiagonal.mem_antidiagonal.mp hp).symm
  have hrec := hg_recA x c hc p.1
  push_cast
  rw [hpn]
  linear_combination (hgA x (x + 1) (2 * x + 2 - c) p.2) * hrec

theorem hg_E2raw (x c : ℝ) (hc' : 0 < 2 * x + 2 - c) (n m : ℕ) (hm : m = n + 1) :
    ((n : ℝ) + 1 + (2 * x + 2 - c) - 1) * hgV2 x c m - hgV3 x c m =
      ((n : ℝ) + 1 + 2 * x) * hgV2 x c n + x * (x + 1) * hgV0 x c n - hgV3 x c n := by
  subst hm
  unfold hgV0 hgV2 hgV3
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [Finset.Nat.sum_antidiagonal_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero, zero_add]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hpn : (n : ℝ) = p.1 + p.2 := by
    exact_mod_cast (Finset.HasAntidiagonal.mem_antidiagonal.mp hp).symm
  have hrec := hg_recA x (2 * x + 2 - c) hc' p.2
  push_cast
  rw [hpn]
  linear_combination (hgA x (x + 1) c p.1) * hrec

theorem hg_E2 (x c : ℝ) (hc' : 0 < 2 * x + 2 - c) (n m : ℕ) (hm : m = n + 1) :
    ((n : ℝ) + 1 + (2 * x + 2 - c) - 1) * (((n : ℝ) + 1) * hgV0 x c m - hgV1 x c m) - hgV3 x c m =
      ((n : ℝ) + 1 + 2 * x) * ((n : ℝ) * hgV0 x c n - hgV1 x c n) + x * (x + 1) * hgV0 x c n -
        hgV3 x c n := by
  have h := hg_E2raw x c hc' n m hm
  have h1 := hg_R0 x c m
  have h2 := hg_R0 x c n
  have hmr : (m : ℝ) = (n : ℝ) + 1 := by rw [hm]; push_cast; ring
  rw [hmr] at h1
  linear_combination h - ((n : ℝ) + 1 + (2 * x + 2 - c) - 1) * h1 + ((n : ℝ) + 1 + 2 * x) * h2

theorem hg_E3 (x c : ℝ) (hc : 0 < c) (hc' : 0 < 2 * x + 2 - c) (n m : ℕ) (hm : m = n + 1) :
    ((n : ℝ) + 1 + 2 * x) * hgV3 x c m =
      ((n : ℝ) + 1 + 4 * x + 1) * hgV3 x c n + x * (x + 1) * (n : ℝ) * hgV0 x c n := by
  subst hm
  unfold hgV0 hgV3
  set a := hgA x (x + 1) c with ha
  set b := hgA x (x + 1) (2 * x + 2 - c) with hb
  have split : ((n : ℝ) + 1 + 2 * x) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
      (p.1 : ℝ) * (p.2 : ℝ) * (a p.1 * b p.2) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
        ((p.2 : ℝ) * (((p.1 : ℝ) * ((p.1 : ℝ) + c - 1)) * a p.1) * b p.2) +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
        ((p.1 : ℝ) * a p.1 * (((p.2 : ℝ) * ((p.2 : ℝ) + (2 * x + 2 - c) - 1)) * b p.2)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hpn : (n : ℝ) + 1 = p.1 + p.2 := by
      exact_mod_cast (Finset.HasAntidiagonal.mem_antidiagonal.mp hp).symm
    rw [hpn]
    ring
  have s1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
        ((p.2 : ℝ) * (((p.1 : ℝ) * ((p.1 : ℝ) + c - 1)) * a p.1) * b p.2) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((p.2 : ℝ) * (((x + p.1) * (x + 1 + p.1)) * a p.1) * b p.2) := by
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hra := hg_recA x c hc p.1
    rw [← ha] at hra
    push_cast
    linear_combination ((p.2 : ℝ) * b p.2) * hra
  have s2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
        ((p.1 : ℝ) * a p.1 * (((p.2 : ℝ) * ((p.2 : ℝ) + (2 * x + 2 - c) - 1)) * b p.2)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((p.1 : ℝ) * a p.1 * (((x + p.2) * (x + 1 + p.2)) * b p.2)) := by
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hrb := hg_recA x (2 * x + 2 - c) hc' p.2
    rw [← hb] at hrb
    push_cast
    linear_combination ((p.1 : ℝ) * a p.1) * hrb
  rw [split, s1, s2]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hpn : (n : ℝ) = p.1 + p.2 := by
    exact_mod_cast (Finset.HasAntidiagonal.mem_antidiagonal.mp hp).symm
  rw [hpn]
  ring

noncomputable def hgD (x c : ℝ) (k : ℕ) : ℝ :=
  hgB x (x + 1) (x + 1 / 2) (x + 1) (2 * x + 1) c (2 * x + 2 - c) k * 4 ^ k

noncomputable def hgE (k n : ℕ) : ℝ :=
  if k ≤ n then (-1) ^ (n - k) * ((Nat.choose k (n - k) : ℕ) : ℝ) else 0

noncomputable def hgW (x c : ℝ) (m N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), (k : ℝ) ^ m * hgD x c k * hgE k N

theorem hg_recD (x c : ℝ) (hx : 0 < x) (hc : 0 < c) (hc' : 0 < 2 * x + 2 - c) (k : ℕ) :
    hgD x c (k + 1) * (((k : ℝ) + 1) * (2 * x + 1 + k) * (c + k) * ((2 * x + 2 - c) + k)) =
      hgD x c k * ((x + k) * (x + 1 + k) * (2 * x + 1 + 2 * k) * (2 * x + 2 + 2 * k)) := by
  unfold hgD hgB
  simp only [hg_poch_succ, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have e1 := (hg_poch_pos (2 * x + 1) (by linarith) k).ne'
  have e2 := (hg_poch_pos c hc k).ne'
  have e3 := (hg_poch_pos (2 * x + 2 - c) hc' k).ne'
  have e7 : ((k.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have e4 : (2 * x + 1 + k) ≠ 0 := by positivity
  have e5 : (c + k) ≠ 0 := by positivity
  have e6 : ((2 * x + 2 - c) + k) ≠ 0 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    intro h; linarith
  have e8 : ((k : ℝ) + 1) ≠ 0 := by positivity
  generalize poch x k = P1 at *
  generalize poch (x + 1) k = P2 at *
  generalize poch (x + 1 / 2) k = P3 at *
  generalize poch (2 * x + 1) k = P5 at *
  generalize poch c k = P6 at *
  generalize poch (2 * x + 2 - c) k = P7 at *
  generalize ((k.factorial : ℕ) : ℝ) = F at *
  generalize 2 * x + 2 - c = d at *
  push_cast
  field_simp
  ring

theorem hg_E_zero (k n : ℕ) (h : n < k) : hgE k n = 0 := by
  unfold hgE
  rw [if_neg (by omega)]

theorem hg_e3 (k n : ℕ) : ((n : ℝ) + 1 - k) * hgE k (n + 1) = ((n : ℝ) - 2 * k) * hgE k n := by
  rcases Nat.lt_or_ge n k with h | h
  · rw [hg_E_zero k n h, mul_zero]
    rcases Nat.lt_or_ge (n + 1) k with h' | h'
    · rw [hg_E_zero k (n + 1) h', mul_zero]
    · have hk : k = n + 1 := by omega
      subst hk
      push_cast
      ring
  · unfold hgE
    rw [if_pos (by omega), if_pos h]
    obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
    rw [show k + m + 1 - k = m + 1 by omega, show k + m - k = m by omega]
    rcases Nat.lt_or_ge k m with hkm | hkm
    · rw [Nat.choose_eq_zero_of_lt hkm, Nat.choose_eq_zero_of_lt (by omega : k < m + 1)]
      simp only [Nat.cast_zero, mul_zero]
    · have hc := Nat.choose_succ_right_eq k m
      have hc' : ((k.choose (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) =
          ((k.choose m : ℕ) : ℝ) * ((k : ℝ) - m) := by
        have := congrArg (fun t : ℕ => (t : ℝ)) hc
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hkm] at this
        exact this
      push_cast
      rw [pow_succ]
      linear_combination (-(-1 : ℝ) ^ m) * hc'

theorem hg_e1 (k n : ℕ) : hgE (k + 1) (n + 2) = hgE k (n + 1) - hgE k n := by
  rcases Nat.lt_or_ge n k with h | h
  · rw [hg_E_zero k n h, sub_zero]
    rcases Nat.lt_or_ge (n + 1) k with h' | h'
    · rw [hg_E_zero k (n + 1) h', hg_E_zero (k + 1) (n + 2) (by omega)]
    · have hk : k = n + 1 := by omega
      subst hk
      unfold hgE
      rw [if_pos (by omega), if_pos (by omega), show n + 2 - (n + 1 + 1) = 0 by omega,
        show n + 1 - (n + 1) = 0 by omega]
      simp only [pow_zero, Nat.choose_zero_right]
  · unfold hgE
    rw [if_pos (by omega), if_pos (by omega), if_pos h]
    obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
    rw [show k + m + 2 - (k + 1) = m + 1 by omega, show k + m + 1 - k = m + 1 by omega,
      show k + m - k = m by omega, Nat.choose_succ_succ]
    push_cast
    rw [pow_succ]
    ring

theorem hg_W_ext (x c : ℝ) (N K : ℕ) (hK : N + 1 ≤ K) (m : ℕ) :
    hgW x c m N = ∑ k ∈ Finset.range K, (k : ℝ) ^ m * hgD x c k * hgE k N := by
  unfold hgW
  apply Finset.sum_subset (Finset.range_mono hK)
  intro k _ hk'
  rw [Finset.mem_range, not_lt] at hk'
  rw [hg_E_zero k N (by omega), mul_zero]

theorem hg_S (x c : ℝ) (m n n1 : ℕ) (h1 : n1 = n + 1) :
    ((n : ℝ) + 1) * hgW x c m n1 - hgW x c (m + 1) n1 - (n : ℝ) * hgW x c m n +
      2 * hgW x c (m + 1) n = 0 := by
  subst h1
  rw [hg_W_ext x c (n + 1) (n + 2) le_rfl m, hg_W_ext x c (n + 1) (n + 2) le_rfl (m + 1),
    hg_W_ext x c n (n + 2) (by omega) m, hg_W_ext x c n (n + 2) (by omega) (m + 1)]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro k _
  have h := hg_e3 k n
  rw [pow_succ]
  linear_combination ((k : ℝ) ^ m * hgD x c k) * h

noncomputable def hgp0 (x c : ℝ) (N : ℕ) : ℝ := (((N : ℝ) + 3) * ((N : ℝ) + 2 * x) * ((N : ℝ) + 2 * x + 1) * ((N : ℝ) + 2 * x + 2) * (-2 - 2 * x - (N : ℝ)))

noncomputable def hgp1 (x c : ℝ) (N : ℕ) : ℝ := (((N : ℝ) + 2 * x + 1) * ((N : ℝ) + 2 * x + 2) * (36 + 42 * x + 10 * x ^ 2 + 48 * (N : ℝ) + 38 * (N : ℝ) * x + 4 * (N : ℝ) * x ^ 2 + 21 * (N : ℝ) ^ 2 + 8 * (N : ℝ) ^ 2 * x + 3 * (N : ℝ) ^ 3))

noncomputable def hgp2 (x c : ℝ) (N : ℕ) : ℝ := (((N : ℝ) + 2) * (-108 - 12 * c + 6 * c ^ 2 - 234 * x - 36 * x * c + 12 * x * c ^ 2 - 164 * x ^ 2 - 24 * x ^ 2 * c - 42 * x ^ 3 - 4 * x ^ 4 - 180 * (N : ℝ) - 10 * (N : ℝ) * c + 5 * (N : ℝ) * c ^ 2 - 294 * (N : ℝ) * x - 18 * (N : ℝ) * x * c + 4 * (N : ℝ) * x * c ^ 2 - 138 * (N : ℝ) * x ^ 2 - 8 * (N : ℝ) * x ^ 2 * c - 16 * (N : ℝ) * x ^ 3 - 111 * (N : ℝ) ^ 2 - 2 * (N : ℝ) ^ 2 * c + (N : ℝ) ^ 2 * c ^ 2 - 120 * (N : ℝ) ^ 2 * x - 2 * (N : ℝ) ^ 2 * x * c - 28 * (N : ℝ) ^ 2 * x ^ 2 - 30 * (N : ℝ) ^ 3 - 16 * (N : ℝ) ^ 3 * x - 3 * (N : ℝ) ^ 4))

noncomputable def hgp3 (x c : ℝ) (N : ℕ) : ℝ := (((N : ℝ) + 2) * ((N : ℝ) + 3) * ((N : ℝ) + c + 2) * ((N : ℝ) + 2 * x - c + 4) * ((N : ℝ) + 2 * x + 3))

noncomputable def hgP (x c : ℝ) (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  hgp0 x c N * f N + hgp1 x c N * f (N + 1) + hgp2 x c N * f (N + 2) + hgp3 x c N * f (N + 3)

theorem hg_L3 (x c : ℝ) (hc : 0 < c) (hc' : 0 < 2 * x + 2 - c) (N : ℕ) :
    hgP x c N (hgV0 x c) = 0 := by
  have h1_1 := hg_E1 x c hc N (N + 1) rfl
  try push_cast at h1_1
  have h1_2 := hg_E1 x c hc (N + 1) (N + 2) rfl
  try push_cast at h1_2
  have h1_3 := hg_E1 x c hc (N + 2) (N + 3) rfl
  try push_cast at h1_3
  have h2_1 := hg_E2 x c hc' N (N + 1) rfl
  try push_cast at h2_1
  have h2_2 := hg_E2 x c hc' (N + 1) (N + 2) rfl
  try push_cast at h2_2
  have h2_3 := hg_E2 x c hc' (N + 2) (N + 3) rfl
  try push_cast at h2_3
  have h3_1 := hg_E3 x c hc hc' N (N + 1) rfl
  try push_cast at h3_1
  have h3_2 := hg_E3 x c hc hc' (N + 1) (N + 2) rfl
  try push_cast at h3_2
  have h3_3 := hg_E3 x c hc hc' (N + 2) (N + 3) rfl
  try push_cast at h3_3
  unfold hgP hgp0 hgp1 hgp2 hgp3
  linear_combination (12 + 36 * x + 24 * x ^ 2 + 16 * (N : ℝ) + 30 * (N : ℝ) * x + 8 * (N : ℝ) * x ^ 2 + 7 * (N : ℝ) ^ 2 + 6 * (N : ℝ) ^ 2 * x + (N : ℝ) ^ 3) * h1_1 + (-36 + 6 * c - 72 * x + 12 * x * c - 32 * x ^ 2 - 42 * (N : ℝ) + 5 * (N : ℝ) * c - 54 * (N : ℝ) * x + 4 * (N : ℝ) * x * c - 12 * (N : ℝ) * x ^ 2 - 16 * (N : ℝ) ^ 2 + (N : ℝ) ^ 2 * c - 10 * (N : ℝ) ^ 2 * x - 2 * (N : ℝ) ^ 3) * h1_2 + (24 - 6 * c + 28 * x - 4 * x * c + 8 * x ^ 2 + 26 * (N : ℝ) - 5 * (N : ℝ) * c + 22 * (N : ℝ) * x - 2 * (N : ℝ) * x * c + 4 * (N : ℝ) * x ^ 2 + 9 * (N : ℝ) ^ 2 - (N : ℝ) ^ 2 * c + 4 * (N : ℝ) ^ 2 * x + (N : ℝ) ^ 3) * h1_3 + (12 + 36 * x + 24 * x ^ 2 + 16 * (N : ℝ) + 30 * (N : ℝ) * x + 8 * (N : ℝ) * x ^ 2 + 7 * (N : ℝ) ^ 2 + 6 * (N : ℝ) ^ 2 * x + (N : ℝ) ^ 3) * h2_1 + (-24 - 6 * c - 36 * x - 12 * x * c - 8 * x ^ 2 - 32 * (N : ℝ) - 5 * (N : ℝ) * c - 36 * (N : ℝ) * x - 4 * (N : ℝ) * x * c - 4 * (N : ℝ) * x ^ 2 - 14 * (N : ℝ) ^ 2 - (N : ℝ) ^ 2 * c - 8 * (N : ℝ) ^ 2 * x - 2 * (N : ℝ) ^ 3) * h2_2 + (12 + 6 * c + 8 * x + 4 * x * c + 16 * (N : ℝ) + 5 * (N : ℝ) * c + 8 * (N : ℝ) * x + 2 * (N : ℝ) * x * c + 7 * (N : ℝ) ^ 2 + (N : ℝ) ^ 2 * c + 2 * (N : ℝ) ^ 2 * x + (N : ℝ) ^ 3) * h2_3 + (12 + 12 * x + 10 * (N : ℝ) + 4 * (N : ℝ) * x + 2 * (N : ℝ) ^ 2) * h3_1 + (-24 - 16 * x - 20 * (N : ℝ) - 6 * (N : ℝ) * x - 4 * (N : ℝ) ^ 2) * h3_2 + (12 + 4 * x + 10 * (N : ℝ) + 2 * (N : ℝ) * x + 2 * (N : ℝ) ^ 2) * h3_3

theorem hg_O (x c : ℝ) (hx : 0 < x) (hc : 0 < c) (hc' : 0 < 2 * x + 2 - c) (n n1 n2 : ℕ)
    (h1 : n1 = n + 1) (h2 : n2 = n + 2) :
    (-2 * x + 4 * x * c - 2 * x * c ^ 2 - 4 * x ^ 2 + 4 * x ^ 2 * c) * hgW x c 1 n2 + (-1 + 2 * c - c ^ 2 - 2 * x + 2 * x * c + 4 * x ^ 2) * hgW x c 2 n2 + (4 * x) * hgW x c 3 n2 + (1) * hgW x c 4 n2 =
      (2 * x + 8 * x ^ 2 + 10 * x ^ 3 + 4 * x ^ 4) * (hgW x c 0 n1 - hgW x c 0 n) + (2 + 16 * x + 30 * x ^ 2 + 16 * x ^ 3) * (hgW x c 1 n1 - hgW x c 1 n) + (8 + 30 * x + 24 * x ^ 2) * (hgW x c 2 n1 - hgW x c 2 n) + (10 + 16 * x) * (hgW x c 3 n1 - hgW x c 3 n) + (4) * (hgW x c 4 n1 - hgW x c 4 n) := by
  subst h1 h2
  have key : ∀ k : ℕ, ((k : ℝ) + 1) * ((k : ℝ) + 1 + 2 * x) * ((k : ℝ) + 1 + c - 1) *
      ((k : ℝ) + 1 + (2 * x + 2 - c) - 1) * hgD x c (k + 1) * hgE (k + 1) (n + 2) =
      ((x + k) * (x + 1 + k) * (2 * x + 1 + 2 * k) * (2 * x + 2 + 2 * k)) * hgD x c k *
        (hgE k (n + 1) - hgE k n) := by
    intro k
    rw [hg_e1]
    have hD := hg_recD x c hx hc hc' k
    linear_combination (hgE k (n + 1) - hgE k n) * hD
  have hl : (-2 * x + 4 * x * c - 2 * x * c ^ 2 - 4 * x ^ 2 + 4 * x ^ 2 * c) * hgW x c 1 (n + 2) + (-1 + 2 * c - c ^ 2 - 2 * x + 2 * x * c + 4 * x ^ 2) * hgW x c 2 (n + 2) + (4 * x) * hgW x c 3 (n + 2) + (1) * hgW x c 4 (n + 2) =
      ∑ k ∈ Finset.range (n + 3), (k : ℝ) * ((k : ℝ) + 2 * x) * ((k : ℝ) + c - 1) *
        ((k : ℝ) + (2 * x + 2 - c) - 1) * hgD x c k * hgE k (n + 2) := by
    simp only [hg_W_ext x c (n + 2) (n + 3) le_rfl, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  have hr : (2 * x + 8 * x ^ 2 + 10 * x ^ 3 + 4 * x ^ 4) * (hgW x c 0 (n + 1) - hgW x c 0 (n)) + (2 + 16 * x + 30 * x ^ 2 + 16 * x ^ 3) * (hgW x c 1 (n + 1) - hgW x c 1 (n)) + (8 + 30 * x + 24 * x ^ 2) * (hgW x c 2 (n + 1) - hgW x c 2 (n)) + (10 + 16 * x) * (hgW x c 3 (n + 1) - hgW x c 3 (n)) + (4) * (hgW x c 4 (n + 1) - hgW x c 4 (n)) =
      ∑ k ∈ Finset.range (n + 2), ((x + k) * (x + 1 + k) * (2 * x + 1 + 2 * k) *
        (2 * x + 2 + 2 * k)) * hgD x c k * (hgE k (n + 1) - hgE k n) := by
    simp only [hg_W_ext x c (n + 1) (n + 2) le_rfl, hg_W_ext x c n (n + 2) (by omega),
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  rw [hl, hr, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  push_cast
  exact key k

theorem hg_RW (x c : ℝ) (hx : 0 < x) (hc : 0 < c) (hc' : 0 < 2 * x + 2 - c) (N : ℕ) :
    ((N : ℝ) + 5) * hgP x c N (hgW x c 0) - ((N : ℝ) + 4) * hgP x c (N + 1) (hgW x c 0) = 0 := by
  have hO0_2 := hg_O x c hx hc hc' N (N + 1) (N + 2) rfl rfl
  try push_cast at hO0_2
  have hO0_3 := hg_O x c hx hc hc' (N + 1) (N + 2) (N + 3) rfl rfl
  try push_cast at hO0_3
  have hO0_4 := hg_O x c hx hc hc' (N + 2) (N + 3) (N + 4) rfl rfl
  try push_cast at hO0_4
  have hS0_1 := hg_S x c 0 N (N + 1) rfl
  try push_cast at hS0_1
  have hS0_2 := hg_S x c 0 (N + 1) (N + 2) rfl
  try push_cast at hS0_2
  have hS0_3 := hg_S x c 0 (N + 2) (N + 3) rfl
  try push_cast at hS0_3
  have hS0_4 := hg_S x c 0 (N + 3) (N + 4) rfl
  try push_cast at hS0_4
  have hS1_1 := hg_S x c 1 N (N + 1) rfl
  try push_cast at hS1_1
  have hS1_2 := hg_S x c 1 (N + 1) (N + 2) rfl
  try push_cast at hS1_2
  have hS1_3 := hg_S x c 1 (N + 2) (N + 3) rfl
  try push_cast at hS1_3
  have hS1_4 := hg_S x c 1 (N + 3) (N + 4) rfl
  try push_cast at hS1_4
  have hS2_1 := hg_S x c 2 N (N + 1) rfl
  try push_cast at hS2_1
  have hS2_2 := hg_S x c 2 (N + 1) (N + 2) rfl
  try push_cast at hS2_2
  have hS2_3 := hg_S x c 2 (N + 2) (N + 3) rfl
  try push_cast at hS2_3
  have hS2_4 := hg_S x c 2 (N + 3) (N + 4) rfl
  try push_cast at hS2_4
  have hS3_1 := hg_S x c 3 N (N + 1) rfl
  try push_cast at hS3_1
  have hS3_2 := hg_S x c 3 (N + 1) (N + 2) rfl
  try push_cast at hS3_2
  have hS3_3 := hg_S x c 3 (N + 2) (N + 3) rfl
  try push_cast at hS3_3
  have hS3_4 := hg_S x c 3 (N + 3) (N + 4) rfl
  try push_cast at hS3_4
  unfold hgP hgp0 hgp1 hgp2 hgp3
  push_cast
  simp only [show N + 1 + 1 = N + 2 from rfl, show N + 1 + 2 = N + 3 from rfl,
    show N + 1 + 3 = N + 4 from rfl]
  linear_combination (-60 - 32 * (N : ℝ) - 4 * (N : ℝ) ^ 2) * hO0_2 + (54 + 30 * (N : ℝ) + 4 * (N : ℝ) ^ 2) * hO0_3 + (-12 - 7 * (N : ℝ) - (N : ℝ) ^ 2) * hO0_4 + (60 + 480 * x + 900 * x ^ 2 + 480 * x ^ 3 + 152 * (N : ℝ) + 706 * (N : ℝ) * x + 840 * (N : ℝ) * x ^ 2 + 256 * (N : ℝ) * x ^ 3 + 143 * (N : ℝ) ^ 2 + 392 * (N : ℝ) ^ 2 * x + 252 * (N : ℝ) ^ 2 * x ^ 2 + 32 * (N : ℝ) ^ 2 * x ^ 3 + 63 * (N : ℝ) ^ 3 + 94 * (N : ℝ) ^ 3 * x + 24 * (N : ℝ) ^ 3 * x ^ 2 + 13 * (N : ℝ) ^ 4 + 8 * (N : ℝ) ^ 4 * x + (N : ℝ) ^ 5) * hS0_1 + (-588 - 2040 * x - 2124 * x ^ 2 - 672 * x ^ 3 - 1060 * (N : ℝ) - 2600 * (N : ℝ) * x - 1842 * (N : ℝ) * x ^ 2 - 368 * (N : ℝ) * x ^ 3 - 753 * (N : ℝ) ^ 2 - 1240 * (N : ℝ) ^ 2 * x - 522 * (N : ℝ) ^ 2 * x ^ 2 - 48 * (N : ℝ) ^ 2 * x ^ 3 - 263 * (N : ℝ) ^ 3 - 260 * (N : ℝ) ^ 3 * x - 48 * (N : ℝ) ^ 3 * x ^ 2 - 45 * (N : ℝ) ^ 4 - 20 * (N : ℝ) ^ 4 * x - 3 * (N : ℝ) ^ 5) * hS0_2 + (1248 + 60 * c - 30 * c ^ 2 + 2280 * x + 180 * x * c - 60 * x * c ^ 2 + 1224 * x ^ 2 + 120 * x ^ 2 * c + 192 * x ^ 3 + 1892 * (N : ℝ) + 62 * (N : ℝ) * c - 31 * (N : ℝ) * c ^ 2 + 2668 * (N : ℝ) * x + 126 * (N : ℝ) * x * c - 32 * (N : ℝ) * x * c ^ 2 + 1062 * (N : ℝ) * x ^ 2 + 64 * (N : ℝ) * x ^ 2 * c + 112 * (N : ℝ) * x ^ 3 + 1143 * (N : ℝ) ^ 2 + 20 * (N : ℝ) ^ 2 * c - 10 * (N : ℝ) ^ 2 * c ^ 2 + 1164 * (N : ℝ) ^ 2 * x + 28 * (N : ℝ) ^ 2 * x * c - 4 * (N : ℝ) ^ 2 * x * c ^ 2 + 302 * (N : ℝ) ^ 2 * x ^ 2 + 8 * (N : ℝ) ^ 2 * x ^ 2 * c + 16 * (N : ℝ) ^ 2 * x ^ 3 + 343 * (N : ℝ) ^ 3 + 2 * (N : ℝ) ^ 3 * c - (N : ℝ) ^ 3 * c ^ 2 + 224 * (N : ℝ) ^ 3 * x + 2 * (N : ℝ) ^ 3 * x * c + 28 * (N : ℝ) ^ 3 * x ^ 2 + 51 * (N : ℝ) ^ 4 + 16 * (N : ℝ) ^ 4 * x + 3 * (N : ℝ) ^ 5) * hS0_3 + (-720 - 96 * c + 48 * c ^ 2 - 648 * x - 144 * x * c + 24 * x * c ^ 2 - 144 * x ^ 2 - 48 * x ^ 2 * c - 984 * (N : ℝ) - 80 * (N : ℝ) * c + 40 * (N : ℝ) * c ^ 2 - 738 * (N : ℝ) * x - 108 * (N : ℝ) * x * c + 14 * (N : ℝ) * x * c ^ 2 - 132 * (N : ℝ) * x ^ 2 - 28 * (N : ℝ) * x ^ 2 * c - 533 * (N : ℝ) ^ 2 - 22 * (N : ℝ) ^ 2 * c + 11 * (N : ℝ) ^ 2 * c ^ 2 - 312 * (N : ℝ) ^ 2 * x - 26 * (N : ℝ) ^ 2 * x * c + 2 * (N : ℝ) ^ 2 * x * c ^ 2 - 40 * (N : ℝ) ^ 2 * x ^ 2 - 4 * (N : ℝ) ^ 2 * x ^ 2 * c - 143 * (N : ℝ) ^ 3 - 2 * (N : ℝ) ^ 3 * c + (N : ℝ) ^ 3 * c ^ 2 - 58 * (N : ℝ) ^ 3 * x - 2 * (N : ℝ) ^ 3 * x * c - 4 * (N : ℝ) ^ 3 * x ^ 2 - 19 * (N : ℝ) ^ 4 - 4 * (N : ℝ) ^ 4 * x - (N : ℝ) ^ 5) * hS0_4 + (240 + 900 * x + 720 * x ^ 2 + 278 * (N : ℝ) + 720 * (N : ℝ) * x + 384 * (N : ℝ) * x ^ 2 + 126 * (N : ℝ) ^ 2 + 188 * (N : ℝ) ^ 2 * x + 48 * (N : ℝ) ^ 2 * x ^ 2 + 26 * (N : ℝ) ^ 3 + 16 * (N : ℝ) ^ 3 * x + 2 * (N : ℝ) ^ 4) * hS1_1 + (-768 - 1836 * x - 1008 * x ^ 2 - 862 * (N : ℝ) - 1458 * (N : ℝ) * x - 552 * (N : ℝ) * x ^ 2 - 367 * (N : ℝ) ^ 2 - 378 * (N : ℝ) ^ 2 * x - 72 * (N : ℝ) ^ 2 * x ^ 2 - 70 * (N : ℝ) ^ 3 - 32 * (N : ℝ) ^ 3 * x - 5 * (N : ℝ) ^ 4) * hS1_2 + (708 + 60 * c - 30 * c ^ 2 + 996 * x + 60 * x * c + 408 * x ^ 2 + 785 * (N : ℝ) + 32 * (N : ℝ) * c - 16 * (N : ℝ) * c ^ 2 + 830 * (N : ℝ) * x + 32 * (N : ℝ) * x * c + 232 * (N : ℝ) * x ^ 2 + 324 * (N : ℝ) ^ 2 + 4 * (N : ℝ) ^ 2 * c - 2 * (N : ℝ) ^ 2 * c ^ 2 + 226 * (N : ℝ) ^ 2 * x + 4 * (N : ℝ) ^ 2 * x * c + 32 * (N : ℝ) ^ 2 * x ^ 2 + 59 * (N : ℝ) ^ 3 + 20 * (N : ℝ) ^ 3 * x + 4 * (N : ℝ) ^ 4) * hS1_3 + (-180 - 24 * c + 12 * c ^ 2 - 168 * x - 24 * x * c - 48 * x ^ 2 - 201 * (N : ℝ) - 14 * (N : ℝ) * c + 7 * (N : ℝ) * c ^ 2 - 146 * (N : ℝ) * x - 14 * (N : ℝ) * x * c - 28 * (N : ℝ) * x ^ 2 - 83 * (N : ℝ) ^ 2 - 2 * (N : ℝ) ^ 2 * c + (N : ℝ) ^ 2 * c ^ 2 - 42 * (N : ℝ) ^ 2 * x - 2 * (N : ℝ) ^ 2 * x * c - 4 * (N : ℝ) ^ 2 * x ^ 2 - 15 * (N : ℝ) ^ 3 - 4 * (N : ℝ) ^ 3 * x - (N : ℝ) ^ 4) * hS1_4 + (300 + 480 * x + 220 * (N : ℝ) + 256 * (N : ℝ) * x + 52 * (N : ℝ) ^ 2 + 32 * (N : ℝ) ^ 2 * x + 4 * (N : ℝ) ^ 3) * hS2_1 + (-564 - 672 * x - 422 * (N : ℝ) - 368 * (N : ℝ) * x - 102 * (N : ℝ) ^ 2 - 48 * (N : ℝ) ^ 2 * x - 8 * (N : ℝ) ^ 3) * hS2_2 + (294 + 312 * x + 233 * (N : ℝ) + 176 * (N : ℝ) * x + 60 * (N : ℝ) ^ 2 + 24 * (N : ℝ) ^ 2 * x + 5 * (N : ℝ) ^ 3) * hS2_3 + (-48 - 48 * x - 40 * (N : ℝ) - 28 * (N : ℝ) * x - 11 * (N : ℝ) ^ 2 - 4 * (N : ℝ) ^ 2 * x - (N : ℝ) ^ 3) * hS2_4 + (120 + 64 * (N : ℝ) + 8 * (N : ℝ) ^ 2) * hS3_1 + (-168 - 92 * (N : ℝ) - 12 * (N : ℝ) ^ 2) * hS3_2 + (78 + 44 * (N : ℝ) + 6 * (N : ℝ) ^ 2) * hS3_3 + (-12 - 7 * (N : ℝ) - (N : ℝ) ^ 2) * hS3_4

theorem hg_p3_pos (x c : ℝ) (hx : 0 < x) (hc : 0 < c) (hc' : 0 < 2 * x + 2 - c) (N : ℕ) :
    0 < hgp3 x c N := by
  unfold hgp3
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have a1 : (0 : ℝ) < (N : ℝ) + 2 := by linarith
  have a2 : (0 : ℝ) < (N : ℝ) + 3 := by linarith
  have a3 : (0 : ℝ) < (N : ℝ) + c + 2 := by linarith
  have a4 : (0 : ℝ) < (N : ℝ) + 2 * x - c + 4 := by linarith
  have a5 : (0 : ℝ) < (N : ℝ) + 2 * x + 3 := by linarith
  exact mul_pos (mul_pos (mul_pos (mul_pos a1 a2) a3) a4) a5

theorem hg_VW (x c : ℝ) (hx : 0 < x) (hc : 0 < c) (hc' : 0 < 2 * x + 2 - c)
    (h0 : hgV0 x c 0 = hgW x c 0 0) (h1 : hgV0 x c 1 = hgW x c 0 1)
    (h2 : hgV0 x c 2 = hgW x c 0 2) (h3 : hgV0 x c 3 = hgW x c 0 3) (N : ℕ) :
    hgV0 x c N = hgW x c 0 N := by
  have hL := hg_L3 x c hc hc'
  have hR := hg_RW x c hx hc hc'
  have hD : ∀ N, hgP x c N (hgW x c 0) = 0 := by
    intro N
    induction N with
    | zero =>
      have := hL 0
      simp only [hgP, zero_add] at this ⊢
      rw [← h0, ← h1, ← h2, ← h3]
      exact this
    | succ n ih =>
      have := hR n
      rw [ih, mul_zero, zero_sub, neg_eq_zero] at this
      have hn : ((n : ℝ) + 4) ≠ 0 := by positivity
      exact (mul_eq_zero.mp this).resolve_left hn
  have key : ∀ N, hgV0 x c N = hgW x c 0 N ∧ hgV0 x c (N + 1) = hgW x c 0 (N + 1) ∧
      hgV0 x c (N + 2) = hgW x c 0 (N + 2) := by
    intro N
    induction N with
    | zero => exact ⟨h0, h1, h2⟩
    | succ n ih =>
      obtain ⟨a, b, d⟩ := ih
      refine ⟨b, d, ?_⟩
      have e1 := hL n
      have e2 := hD n
      unfold hgP at e1 e2
      have hp := hg_p3_pos x c hx hc hc' n
      rw [a, b, d] at e1
      have h4 : hgp3 x c n * (hgV0 x c (n + 3) - hgW x c 0 (n + 3)) = 0 := by
        linear_combination e1 - e2
      have h5 := (mul_eq_zero.mp h4).resolve_left hp.ne'
      show hgV0 x c (n + 3) = hgW x c 0 (n + 3)
      linarith
  exact (key N).1

theorem hg_rhs_eq (x c : ℝ) (N : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        hgB x (x + 1) (x + 1 / 2) (x + 1) (2 * x + 1) c (2 * x + 2 - c) p.1 * 4 ^ p.1 *
          (p.1.choose p.2 : ℝ) * (-1) ^ p.2 = hgW x c 0 N := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold hgW
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ N := by rw [Finset.mem_range] at hk; omega
  unfold hgE hgD
  rw [if_pos hk']
  simp only [pow_zero, one_mul]
  ring

theorem hg_init0 (x c : ℝ) (hx : 0 < x) (hc : 0 < c) (hc' : 0 < 2 * x + 2 - c) :
    hgV0 x c 0 = hgW x c 0 0 := by
  simp only [hgV0, hgW, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, hgA, hgD, hgB, hgE, poch, Finset.prod_range_succ, Finset.prod_range_zero]
  generalize hd : 2 * x + 2 - c = d at *
  have q1 : c ≠ 0 := hc.ne'
  have q2 : c + 1 ≠ 0 := by positivity
  have q3 : c + 2 ≠ 0 := by positivity
  have q4 : d ≠ 0 := hc'.ne'
  have q5 : d + 1 ≠ 0 := by positivity
  have q6 : d + 2 ≠ 0 := by positivity
  have q7 : 2 * x + 1 ≠ 0 := by positivity
  have q8 : 2 * x + 2 ≠ 0 := by positivity
  have q9 : 2 * x + 3 ≠ 0 := by positivity
  have q10 : 2 * x + 1 + 1 ≠ 0 := by positivity
  have q11 : 2 * x + 1 + 2 ≠ 0 := by positivity
  norm_num [Nat.choose, Nat.factorial] <;> field_simp <;> subst hd <;> ring

theorem hg_init1 (x c : ℝ) (hx : 0 < x) (hc : 0 < c) (hc' : 0 < 2 * x + 2 - c) :
    hgV0 x c 1 = hgW x c 0 1 := by
  simp only [hgV0, hgW, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, hgA, hgD, hgB, hgE, poch, Finset.prod_range_succ, Finset.prod_range_zero]
  generalize hd : 2 * x + 2 - c = d at *
  have q1 : c ≠ 0 := hc.ne'
  have q2 : c + 1 ≠ 0 := by positivity
  have q3 : c + 2 ≠ 0 := by positivity
  have q4 : d ≠ 0 := hc'.ne'
  have q5 : d + 1 ≠ 0 := by positivity
  have q6 : d + 2 ≠ 0 := by positivity
  have q7 : 2 * x + 1 ≠ 0 := by positivity
  have q8 : 2 * x + 2 ≠ 0 := by positivity
  have q9 : 2 * x + 3 ≠ 0 := by positivity
  have q10 : 2 * x + 1 + 1 ≠ 0 := by positivity
  have q11 : 2 * x + 1 + 2 ≠ 0 := by positivity
  norm_num [Nat.choose, Nat.factorial] <;> field_simp <;> subst hd <;> ring

theorem hg_init2 (x c : ℝ) (hx : 0 < x) (hc : 0 < c) (hc' : 0 < 2 * x + 2 - c) :
    hgV0 x c 2 = hgW x c 0 2 := by
  simp only [hgV0, hgW, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, hgA, hgD, hgB, hgE, poch, Finset.prod_range_succ, Finset.prod_range_zero]
  generalize hd : 2 * x + 2 - c = d at *
  have q1 : c ≠ 0 := hc.ne'
  have q2 : c + 1 ≠ 0 := by positivity
  have q3 : c + 2 ≠ 0 := by positivity
  have q4 : d ≠ 0 := hc'.ne'
  have q5 : d + 1 ≠ 0 := by positivity
  have q6 : d + 2 ≠ 0 := by positivity
  have q7 : 2 * x + 1 ≠ 0 := by positivity
  have q8 : 2 * x + 2 ≠ 0 := by positivity
  have q9 : 2 * x + 3 ≠ 0 := by positivity
  have q10 : 2 * x + 1 + 1 ≠ 0 := by positivity
  have q11 : 2 * x + 1 + 2 ≠ 0 := by positivity
  norm_num [Nat.choose, Nat.factorial] <;> field_simp <;> subst hd <;> ring

theorem hg_init3 (x c : ℝ) (hx : 0 < x) (hc : 0 < c) (hc' : 0 < 2 * x + 2 - c) :
    hgV0 x c 3 = hgW x c 0 3 := by
  simp only [hgV0, hgW, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, hgA, hgD, hgB, hgE, poch, Finset.prod_range_succ, Finset.prod_range_zero]
  generalize hd : 2 * x + 2 - c = d at *
  have q1 : c ≠ 0 := hc.ne'
  have q2 : c + 1 ≠ 0 := by positivity
  have q3 : c + 2 ≠ 0 := by positivity
  have q4 : d ≠ 0 := hc'.ne'
  have q5 : d + 1 ≠ 0 := by positivity
  have q6 : d + 2 ≠ 0 := by positivity
  have q7 : 2 * x + 1 ≠ 0 := by positivity
  have q8 : 2 * x + 2 ≠ 0 := by positivity
  have q9 : 2 * x + 3 ≠ 0 := by positivity
  have q10 : 2 * x + 1 + 1 ≠ 0 := by positivity
  have q11 : 2 * x + 1 + 2 ≠ 0 := by positivity
  norm_num [Nat.choose, Nat.factorial] <;> field_simp <;> subst hd <;> ring


/-- The coefficient identity (Bailey's formula at the level of z-coefficients). -/
theorem hg_coeff (x c : ℝ) (hx : 0 < x) (hc : 0 < c) (hc' : 0 < 2 * x + 2 - c) (N : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        hgA x (x + 1) c p.1 * hgA x (x + 1) (2 * x + 2 - c) p.2 =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        hgB x (x + 1) (x + 1 / 2) (x + 1) (2 * x + 1) c (2 * x + 2 - c) p.1 * 4 ^ p.1 *
          (p.1.choose p.2 : ℝ) * (-1) ^ p.2 := by
  show hgV0 x c N = _
  rw [hg_rhs_eq]
  exact hg_VW x c hx hc hc' (hg_init0 x c hx hc hc') (hg_init1 x c hx hc hc')
    (hg_init2 x c hx hc hc') (hg_init3 x c hx hc hc') N

theorem hg_lhs (x c z : ℝ) (hx : 0 < x) (hc : 0 < c) (hc' : 0 < 2 * x + 2 - c) (hz : |z| < 1) :
    F21 x (x + 1) c z * F21 x (x + 1) (2 * x + 2 - c) z =
      ∑' N : ℕ, (∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        hgA x (x + 1) c p.1 * hgA x (x + 1) (2 * x + 2 - c) p.2) * z ^ N := by
  have hz' : |z| < 1 := hz
  have hA := hg_summable _ (hg_radA x (x + 1) c hx (by linarith) hc) z hz'
  have hB := hg_summable _ (hg_radA x (x + 1) (2 * x + 2 - c) hx (by linarith) hc') z hz'
  have := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hA hB
  refine this.trans ?_
  congr 1
  funext N
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
  ring

theorem hg_rhs (x c z : ℝ) (hx : 0 < x) (hc : 0 < c) (hc' : 0 < 2 * x + 2 - c) (hz0 : 0 < z)
    (hz : z < 1 / 5) :
    F43 x (x + 1) (x + 1 / 2) (x + 1) (2 * x + 1) c (2 * x + 2 - c) (4 * z * (1 - z)) =
      ∑' N : ℕ, (∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        hgB x (x + 1) (x + 1 / 2) (x + 1) (2 * x + 1) c (2 * x + 2 - c) p.1 * 4 ^ p.1 *
          (p.1.choose p.2 : ℝ) * (-1) ^ p.2) * z ^ N := by
  set B : ℕ → ℝ := hgB x (x + 1) (x + 1 / 2) (x + 1) (2 * x + 1) c (2 * x + 2 - c) with hBdef
  have hrad := hg_radB x (x + 1) (x + 1 / 2) (x + 1) (2 * x + 1) c (2 * x + 2 - c) hx
      (by linarith) (by linarith) (by linarith) (by linarith) hc hc'
  have hBpos : ∀ k, 0 < B k := by
    intro k
    simp only [hBdef, hgB]
    have := hg_poch_pos x hx k
    have := hg_poch_pos (x + 1) (by linarith) k
    have := hg_poch_pos (x + 1 / 2) (by linarith) k
    have := hg_poch_pos (2 * x + 1) (by linarith) k
    have := hg_poch_pos c hc k
    have := hg_poch_pos (2 * x + 2 - c) hc' k
    have := Nat.factorial_pos k
    positivity
  set f : ℕ × ℕ → ℝ := fun p => B p.1 * 4 ^ p.1 * (p.1.choose p.2 : ℝ) * (-1) ^ p.2 *
    z ^ (p.1 + p.2) with hfdef
  set g : ℕ × ℕ → ℝ := fun p => B p.1 * 4 ^ p.1 * (p.1.choose p.2 : ℝ) *
    z ^ (p.1 + p.2) with hgdef
  have hfz : ∀ k j, k < j → f (k, j) = 0 := by
    intro k j hkj
    simp only [hfdef, Nat.choose_eq_zero_of_lt hkj, Nat.cast_zero, mul_zero, zero_mul]
  have hgz : ∀ k j, k < j → g (k, j) = 0 := by
    intro k j hkj
    simp only [hgdef, Nat.choose_eq_zero_of_lt hkj, Nat.cast_zero, mul_zero, zero_mul]
  have hfin : ∀ (h : ℕ × ℕ → ℝ), (∀ k j, k < j → h (k, j) = 0) → ∀ k,
      ∑' j, h (k, j) = ∑ j ∈ Finset.range (k + 1), h (k, j) := by
    intro h hh k
    apply tsum_eq_sum
    intro j hj
    apply hh
    simp only [Finset.mem_range, not_lt] at hj
    omega
  have hfins : ∀ (h : ℕ × ℕ → ℝ), (∀ k j, k < j → h (k, j) = 0) → ∀ k,
      Summable fun j => h (k, j) := by
    intro h hh k
    apply summable_of_ne_finset_zero (s := Finset.range (k + 1))
    intro j hj
    apply hh
    simp only [Finset.mem_range, not_lt] at hj
    omega
  -- inner sums
  have hf_in : ∀ k, ∑' j, f (k, j) = B k * (4 * z * (1 - z)) ^ k := by
    intro k
    rw [hfin f hfz k]
    have hb : (4 * z * (1 - z)) ^ k = (4 * z) ^ k * (-z + 1) ^ k := by
      rw [mul_pow, neg_add_eq_sub]
    rw [hb, add_pow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hfdef, one_pow, mul_one]
    rw [neg_pow, pow_add, mul_pow]
    ring
  have hg_in : ∀ k, ∑' j, g (k, j) = B k * (4 * z * (1 + z)) ^ k := by
    intro k
    rw [hfin g hgz k]
    have hb : (4 * z * (1 + z)) ^ k = (4 * z) ^ k * (z + 1) ^ k := by
      rw [mul_pow, add_comm z 1]
    rw [hb, add_pow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hgdef, one_pow, mul_one]
    rw [pow_add, mul_pow]
    ring
  have hgs : Summable g := by
    have hg0 : 0 ≤ g := by
      intro p
      simp only [hgdef, Pi.zero_apply]
      have := hBpos p.1
      positivity
    refine (summable_prod_of_nonneg hg0).mpr ⟨hfins g hgz, ?_⟩
    simp only [hg_in]
    have hw : |4 * z * (1 + z)| < 1 := by
      rw [abs_lt]; constructor <;> nlinarith
    have := hg_summable B hrad _ hw
    exact this.of_norm
  have hfs : Summable f := by
    refine Summable.of_norm (hgs.congr ?_)
    intro p
    simp only [hfdef, hgdef, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      mul_one, abs_of_pos (hBpos p.1), abs_of_pos hz0, Nat.abs_cast,
      abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
  have e1 : F43 x (x + 1) (x + 1 / 2) (x + 1) (2 * x + 1) c (2 * x + 2 - c) (4 * z * (1 - z)) =
      ∑' k, ∑' j, f (k, j) := by
    simp only [hf_in]
    rfl
  rw [e1, ← hfs.tsum_prod' (hfins f hfz)]
  have hsig : Summable (fun s : (Σ n : ℕ, Finset.HasAntidiagonal.antidiagonal n) =>
      f (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd s)) :=
    (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff).mpr hfs
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq f,
    hsig.tsum_sigma' (fun n => (hasSum_fintype _).summable)]
  congr 1
  funext N
  rw [Finset.sum_mul]
  have := Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal N) f
  refine this.trans (Finset.sum_congr rfl (fun p hp => ?_))
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp]

theorem hg_small (x c z : ℝ) (hx : 0 < x) (hc : 0 < c) (hc' : 0 < 2 * x + 2 - c) (hz0 : 0 < z)
    (hz : z < 1 / 5) :
    F21 x (x + 1) c z * F21 x (x + 1) (2 * x + 2 - c) z =
      F43 x (x + 1) (x + 1 / 2) (x + 1) (2 * x + 1) c (2 * x + 2 - c) (4 * z * (1 - z)) := by
  rw [hg_lhs x c z hx hc hc' (by rw [abs_lt]; constructor <;> linarith),
    hg_rhs x c z hx hc hc' hz0 hz]
  congr 1
  funext N
  rw [hg_coeff x c hx hc hc' N]

theorem hg_anaL (x c : ℝ) (hx : 0 < x) (hc : 0 < c) (hc' : 0 < 2 * x + 2 - c) :
    AnalyticOnNhd ℝ (fun z => F21 x (x + 1) c z * F21 x (x + 1) (2 * x + 2 - c) z)
      (Set.Ioo 0 (1 / 4)) := by
  intro z hz
  have hz' : |z| < 1 := by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2]
  have h1 : AnalyticAt ℝ (fun z => F21 x (x + 1) c z) z :=
    hg_analytic _ (hg_radA x (x + 1) c hx (by linarith) hc) z hz'
  have h2 : AnalyticAt ℝ (fun z => F21 x (x + 1) (2 * x + 2 - c) z) z :=
    hg_analytic _ (hg_radA x (x + 1) (2 * x + 2 - c) hx (by linarith) hc') z hz'
  exact h1.mul h2

theorem hg_anaR (x c : ℝ) (hx : 0 < x) (hc : 0 < c) (hc' : 0 < 2 * x + 2 - c) :
    AnalyticOnNhd ℝ (fun z =>
      F43 x (x + 1) (x + 1 / 2) (x + 1) (2 * x + 1) c (2 * x + 2 - c) (4 * z * (1 - z)))
      (Set.Ioo 0 (1 / 4)) := by
  intro z hz
  have hw : |4 * z * (1 - z)| < 1 := by
    rw [abs_lt]; constructor <;> nlinarith [hz.1, hz.2]
  have h1 : AnalyticAt ℝ
      (fun w => F43 x (x + 1) (x + 1 / 2) (x + 1) (2 * x + 1) c (2 * x + 2 - c) w)
      (4 * z * (1 - z)) :=
    hg_analytic _ (hg_radB x (x + 1) (x + 1 / 2) (x + 1) (2 * x + 1) c (2 * x + 2 - c) hx
      (by linarith) (by linarith) (by linarith) (by linarith) hc hc') _ hw
  have h2 : AnalyticAt ℝ (fun z : ℝ => 4 * z * (1 - z)) z :=
    (analyticAt_const.mul analyticAt_id).mul (analyticAt_const.sub analyticAt_id)
  exact AnalyticAt.comp (f := fun z : ℝ => 4 * z * (1 - z)) h1 h2

theorem hg_all (x c : ℝ) (hx : 0 < x) (hc : 0 < c) (hc' : 0 < 2 * x + 2 - c) (z : ℝ)
    (hz0 : 0 < z) (hz : z < 1 / 4) :
    F21 x (x + 1) c z * F21 x (x + 1) (2 * x + 2 - c) z =
      F43 x (x + 1) (x + 1 / 2) (x + 1) (2 * x + 1) c (2 * x + 2 - c) (4 * z * (1 - z)) := by
  have hev : (fun z => F21 x (x + 1) c z * F21 x (x + 1) (2 * x + 2 - c) z) =ᶠ[𝓝 (1 / 10 : ℝ)]
      (fun z => F43 x (x + 1) (x + 1 / 2) (x + 1) (2 * x + 1) c (2 * x + 2 - c)
        (4 * z * (1 - z))) := by
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num)
      (show (1 / 10 : ℝ) < 1 / 5 by norm_num)] with w hw
    exact hg_small x c w hx hc hc' hw.1 hw.2
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hg_anaL x c hx hc hc')
    (hg_anaR x c hx hc hc') isPreconnected_Ioo (by norm_num) hev ⟨hz0, hz⟩

end MO261217Corrected

open OMA.S_mo_261217 MO261217Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_261217.main := by
  intro α m n hj hm hn hmn _ z hz0 hz
  obtain ⟨j, rfl⟩ := hj
  have hx : (0 : ℝ) < (j : ℝ) + 1 / 2 := by positivity
  have hc : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn' : (n : ℝ) = 2 * ((j : ℝ) + 1 / 2) + 2 - m := by linarith
  have hc' : (0 : ℝ) < 2 * ((j : ℝ) + 1 / 2) + 2 - m := by
    rw [← hn']; exact_mod_cast hn
  rw [hn']
  exact hg_all _ _ hx hc hc' z hz0 hz
