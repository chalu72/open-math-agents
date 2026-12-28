import OMAStatements.S_mo_183058

import Mathlib

/-!
# MO 183058: the moment-ratio series under power-law bounds near 1

The numerator is ∫ x^(2k) (1−x)² w. With r = 1 − δ and A = ∫_0^r |w|: |numerator| ≤ r^(2k) A + C Γ(3+β) / (2k)^(3+β)
(x ≤ exp(−(1−x)) and the Gamma integral), and the denominator is ≥ c h^(α+1) / (2(α+1)) − r^(2k+1) A with h = 1/(8k)
(Bernoulli on [1−h, 1]). The exponential terms are eventually negligible against any power, so the ratio is
O(k^(α−β−2)) with α − β − 2 < −1, and the series converges by comparison. The first part is the case α = β = 0, δ = 1.
-/

namespace Mo183058Corrected
open OMA.S_mo_183058

-- MODULE 1: upper bound of the beta-type integral by the Gamma integral
theorem p498_upper (s : ℝ) (m : ℕ) (hs : 0 < s) (hm : 0 < m) :
    ∫ x in (0:ℝ)..1, x ^ m * (1 - x) ^ s ≤ Real.Gamma (s + 1) / (m : ℝ) ^ (s + 1) := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hI := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := s + 1) (r := (m:ℝ)) (by linarith) hm'
  rw [add_sub_cancel_right] at hI
  have hpos : 0 < (1 / (m:ℝ)) ^ (s + 1) * Real.Gamma (s + 1) :=
    mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hm') _) (Real.Gamma_pos_of_pos (by linarith))
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ s * Real.exp (-((m:ℝ) * t))) (Set.Ioi 0) := by
    by_contra h
    have h0 := MeasureTheory.integral_undef h
    rw [hI] at h0
    linarith
  have hsub : Continuous (fun x : ℝ => 1 - x) := continuous_const.sub continuous_id
  have hc1 : Continuous (fun x : ℝ => x ^ m * (1 - x) ^ s) :=
    (continuous_pow m).mul ((Real.continuous_rpow_const hs.le).comp hsub)
  have hc2 : Continuous (fun t : ℝ => t ^ s * Real.exp (-((m:ℝ) * t))) :=
    (Real.continuous_rpow_const hs.le).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
  have hc3 : Continuous (fun x : ℝ => (1 - x) ^ s * Real.exp (-((m:ℝ) * (1 - x)))) := hc2.comp hsub
  have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))] (fun t : ℝ => t ^ s * Real.exp (-((m:ℝ) * t))) :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall
      (fun t ht => mul_nonneg (Real.rpow_nonneg (le_of_lt ht) s) (Real.exp_pos _).le))
  have hsubst := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t : ℝ => t ^ s * Real.exp (-((m:ℝ) * t))) 1
  rw [sub_zero, sub_self] at hsubst
  calc ∫ x in (0:ℝ)..1, x ^ m * (1 - x) ^ s
      ≤ ∫ x in (0:ℝ)..1, (1 - x) ^ s * Real.exp (-((m:ℝ) * (1 - x))) := by
        apply intervalIntegral.integral_mono_on zero_le_one (hc1.intervalIntegrable _ _) (hc3.intervalIntegrable _ _)
        intro x hx
        have h1 : x ≤ Real.exp (-(1 - x)) := by
          have := Real.one_sub_le_exp_neg (1 - x)
          linarith
        have h2 : x ^ m ≤ Real.exp (-((m:ℝ) * (1 - x))) := by
          have h3 : Real.exp (-((m:ℝ) * (1 - x))) = Real.exp (-(1 - x)) ^ m := by
            rw [← Real.exp_nat_mul, mul_neg]
          rw [h3]
          exact pow_le_pow_left₀ hx.1 h1 m
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by linarith [hx.2]) s)
    _ = ∫ t in (0:ℝ)..1, t ^ s * Real.exp (-((m:ℝ) * t)) := hsubst
    _ = ∫ t in Set.Ioc (0:ℝ) 1, t ^ s * Real.exp (-((m:ℝ) * t)) := intervalIntegral.integral_of_le zero_le_one
    _ ≤ ∫ t in Set.Ioi (0:ℝ), t ^ s * Real.exp (-((m:ℝ) * t)) :=
        MeasureTheory.setIntegral_mono_set hint hnn (Set.Ioc_subset_Ioi_self.eventuallyLE)
    _ = Real.Gamma (s + 1) / (m : ℝ) ^ (s + 1) := by
        rw [hI, one_div, Real.inv_rpow hm'.le, inv_mul_eq_div]

-- MODULE 2: lower bound of the integral near 1 (Bernoulli)
theorem p498_ii (a h : ℝ) (ha : -1 < a) :
    IntervalIntegrable (fun x : ℝ => (1 - x) ^ a) MeasureTheory.volume (1 - h) 1 := by
  have h1 := (intervalIntegral.intervalIntegrable_rpow' (a := h) (b := 0) ha).comp_sub_left 1
  rw [sub_zero] at h1
  exact h1

theorem p498_lower (a : ℝ) (m : ℕ) (h : ℝ) (ha : -1 < a) (hh : 0 < h) (hh1 : h ≤ 1) (hmh : (m:ℝ) * h ≤ 1 / 2) :
    h ^ (a + 1) / (2 * (a + 1)) ≤ ∫ x in (1 - h)..1, x ^ m * (1 - x) ^ a := by
  have hi : IntervalIntegrable (fun u : ℝ => u ^ a) MeasureTheory.volume 0 h :=
    intervalIntegral.intervalIntegrable_rpow' ha
  have ha1 : a + 1 ≠ 0 := by linarith
  have hsubst := intervalIntegral.integral_comp_sub_left (a := 1 - h) (b := 1)
    (fun u : ℝ => (1 - u) ^ m * u ^ a) 1
  rw [sub_self, sub_sub_cancel] at hsubst
  have hcong : ∫ x in (1 - h)..1, x ^ m * (1 - x) ^ a = ∫ x in (1 - h)..1, (1 - (1 - x)) ^ m * (1 - x) ^ a := by
    apply intervalIntegral.integral_congr
    intro x _
    simp only [sub_sub_cancel]
  rw [hcong, hsubst]
  have hc : Continuous (fun u : ℝ => (1 - u) ^ m) := (continuous_const.sub continuous_id).pow m
  calc h ^ (a + 1) / (2 * (a + 1)) = ∫ u in (0:ℝ)..h, (1 / 2) * u ^ a := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl ha), Real.zero_rpow ha1, sub_zero]
        field_simp
    _ ≤ ∫ u in (0:ℝ)..h, (1 - u) ^ m * u ^ a := by
        apply intervalIntegral.integral_mono_on hh.le (hi.const_mul _) (hi.continuousOn_mul hc.continuousOn)
        intro u hu
        have hb := one_add_mul_le_pow (a := -u) (by linarith [hu.2]) m
        have hmu : (m:ℝ) * u ≤ (m:ℝ) * h := mul_le_mul_of_nonneg_left hu.2 (Nat.cast_nonneg m)
        have h2 : (1:ℝ) / 2 ≤ (1 - u) ^ m := by
          rw [sub_eq_add_neg]
          linarith
        exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hu.1 a)

-- MODULE 3: the numerator as one integral; bounds of the integrals against w
theorem p498_numid (w : ℝ → ℝ) (hw : IntervalIntegrable w MeasureTheory.volume 0 1) (k : ℕ) :
    moment w (2*k) - 2 * moment w (2*k+1) + moment w (2*k+2) = ∫ x in (0:ℝ)..1, x ^ (2*k) * (1 - x) ^ 2 * w x := by
  unfold moment
  have h : ∀ j : ℕ, IntervalIntegrable (fun x : ℝ => x ^ j * w x) MeasureTheory.volume 0 1 :=
    fun j => hw.continuousOn_mul (continuous_pow j).continuousOn
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (h _) ((h _).const_mul 2),
    ← intervalIntegral.integral_add ((h _).sub ((h _).const_mul 2)) (h _)]
  apply intervalIntegral.integral_congr
  intro x _
  ring

theorem p498_abs (w g : ℝ → ℝ) (r B : ℝ) (hr : 0 ≤ r) (hw : IntervalIntegrable w MeasureTheory.volume 0 r)
    (hg : Continuous g) (hB : ∀ x ∈ Set.Icc 0 r, |g x| ≤ B) :
    |∫ x in (0:ℝ)..r, g x * w x| ≤ B * ∫ x in (0:ℝ)..r, |w x| := by
  calc |∫ x in (0:ℝ)..r, g x * w x| ≤ ∫ x in (0:ℝ)..r, |g x * w x| :=
        intervalIntegral.abs_integral_le_integral_abs hr
    _ ≤ ∫ x in (0:ℝ)..r, B * |w x| := by
        apply intervalIntegral.integral_mono_on hr (hw.continuousOn_mul hg.continuousOn).abs (hw.abs.const_mul B)
        intro x hx
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hB x hx) (abs_nonneg _)
    _ = B * ∫ x in (0:ℝ)..r, |w x| := intervalIntegral.integral_const_mul _ _

theorem p498_num (w : ℝ → ℝ) (C b r : ℝ) (m : ℕ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hb : 0 < 2 + b) (hC : 0 ≤ C)
    (hw : IntervalIntegrable w MeasureTheory.volume 0 1)
    (hlo : ∀ x ∈ Set.Ico r 1, 0 ≤ w x) (hup : ∀ x ∈ Set.Ico r 1, w x ≤ C * (1 - x) ^ b) :
    |∫ x in (0:ℝ)..1, x ^ m * (1 - x) ^ 2 * w x| ≤
      r ^ m * (∫ x in (0:ℝ)..r, |w x|) + C * ∫ x in (0:ℝ)..1, x ^ m * (1 - x) ^ (2 + b) := by
  have hsub : Continuous (fun x : ℝ => 1 - x) := continuous_const.sub continuous_id
  have hg : Continuous (fun x : ℝ => x ^ m * (1 - x) ^ 2) := (continuous_pow m).mul (hsub.pow 2)
  have hG : Continuous (fun x : ℝ => x ^ m * (1 - x) ^ (2 + b)) :=
    (continuous_pow m).mul ((Real.continuous_rpow_const hb.le).comp hsub)
  have hw0 : IntervalIntegrable w MeasureTheory.volume 0 r :=
    hw.mono_set (by rw [Set.uIcc_of_le hr0, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc le_rfl hr1.le)
  have hw1 : IntervalIntegrable w MeasureTheory.volume r 1 :=
    hw.mono_set (by rw [Set.uIcc_of_le hr1.le, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc hr0 le_rfl)
  have hf0 : IntervalIntegrable (fun x : ℝ => x ^ m * (1 - x) ^ 2 * w x) MeasureTheory.volume 0 r :=
    hw0.continuousOn_mul hg.continuousOn
  have hf1 : IntervalIntegrable (fun x : ℝ => x ^ m * (1 - x) ^ 2 * w x) MeasureTheory.volume r 1 :=
    hw1.continuousOn_mul hg.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals hf0 hf1]
  have h1 : |∫ x in (0:ℝ)..r, x ^ m * (1 - x) ^ 2 * w x| ≤ r ^ m * ∫ x in (0:ℝ)..r, |w x| := by
    apply p498_abs w (fun x : ℝ => x ^ m * (1 - x) ^ 2) r (r ^ m) hr0 hw0 hg
    intro x hx
    have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
    have hx2 : (1 - x) ^ 2 ≤ 1 := pow_le_one₀ hx1 (by linarith [hx.1])
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg hx.1 m) (pow_nonneg hx1 2))]
    calc x ^ m * (1 - x) ^ 2 ≤ r ^ m * 1 :=
          mul_le_mul (pow_le_pow_left₀ hx.1 hx.2 m) hx2 (pow_nonneg hx1 2) (pow_nonneg hr0 m)
      _ = r ^ m := mul_one _
  have h2 : 0 ≤ ∫ x in r..1, x ^ m * (1 - x) ^ 2 * w x := by
    apply intervalIntegral.integral_nonneg hr1.le
    intro x hx
    have hx0 : 0 ≤ x := le_trans hr0 hx.1
    rcases eq_or_lt_of_le hx.2 with h | h
    · rw [h, sub_self, zero_pow two_ne_zero, mul_zero, zero_mul]
    · exact mul_nonneg (mul_nonneg (pow_nonneg hx0 m) (sq_nonneg _)) (hlo x ⟨hx.1, h⟩)
  have h3 : ∫ x in r..1, x ^ m * (1 - x) ^ 2 * w x ≤ ∫ x in r..1, C * (x ^ m * (1 - x) ^ (2 + b)) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hr1.le hf1 ((hG.intervalIntegrable _ _).const_mul C)
    intro x hx
    have hx0 : 0 ≤ x := le_trans hr0 hx.1.le
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have e : (1 - x) ^ (2 + b) = (1 - x) ^ 2 * (1 - x) ^ b := by
      rw [Real.rpow_add hx1, Real.rpow_two]
    rw [e]
    have := mul_le_mul_of_nonneg_left (hup x ⟨hx.1.le, hx.2⟩) (mul_nonneg (pow_nonneg hx0 m) (sq_nonneg (1 - x)))
    linarith
  have h4 : ∫ x in r..1, x ^ m * (1 - x) ^ (2 + b) ≤ ∫ x in (0:ℝ)..1, x ^ m * (1 - x) ^ (2 + b) := by
    apply intervalIntegral.integral_mono_interval hr0 hr1.le le_rfl _ (hG.intervalIntegrable _ _)
    exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall
      (fun x hx => mul_nonneg (pow_nonneg hx.1.le m) (Real.rpow_nonneg (by linarith [hx.2]) _)))
  rw [intervalIntegral.integral_const_mul] at h3
  have h5 := mul_le_mul_of_nonneg_left h4 hC
  have h6 := abs_add_le (∫ x in (0:ℝ)..r, x ^ m * (1 - x) ^ 2 * w x) (∫ x in r..1, x ^ m * (1 - x) ^ 2 * w x)
  rw [abs_of_nonneg h2] at h6
  linarith

theorem p498_den (w : ℝ → ℝ) (c a r h : ℝ) (m : ℕ) (hr0 : 0 ≤ r) (hh : 0 < h) (hrh : r ≤ 1 - h) (hc : 0 ≤ c)
    (ha : -1 < a) (hw : IntervalIntegrable w MeasureTheory.volume 0 1)
    (hlo : ∀ x ∈ Set.Ico r 1, c * (1 - x) ^ a ≤ w x) :
    c * (∫ x in (1 - h)..1, x ^ m * (1 - x) ^ a) - r ^ m * (∫ x in (0:ℝ)..r, |w x|) ≤
      ∫ x in (0:ℝ)..1, x ^ m * w x := by
  have hh1 : 1 - h ≤ 1 := by linarith
  have h01 : (0:ℝ) ≤ 1 - h := le_trans hr0 hrh
  have hg : Continuous (fun x : ℝ => x ^ m) := continuous_pow m
  have hw0 : IntervalIntegrable w MeasureTheory.volume 0 r :=
    hw.mono_set (by rw [Set.uIcc_of_le hr0, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc le_rfl (by linarith))
  have hw1 : IntervalIntegrable w MeasureTheory.volume r (1 - h) :=
    hw.mono_set (by rw [Set.uIcc_of_le hrh, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc hr0 hh1)
  have hw2 : IntervalIntegrable w MeasureTheory.volume (1 - h) 1 :=
    hw.mono_set (by rw [Set.uIcc_of_le hh1, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc h01 le_rfl)
  have hf0 : IntervalIntegrable (fun x : ℝ => x ^ m * w x) MeasureTheory.volume 0 r := hw0.continuousOn_mul hg.continuousOn
  have hf1 : IntervalIntegrable (fun x : ℝ => x ^ m * w x) MeasureTheory.volume r (1 - h) :=
    hw1.continuousOn_mul hg.continuousOn
  have hf2 : IntervalIntegrable (fun x : ℝ => x ^ m * w x) MeasureTheory.volume (1 - h) 1 :=
    hw2.continuousOn_mul hg.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf0.trans hf1) hf2,
    ← intervalIntegral.integral_add_adjacent_intervals hf0 hf1]
  have h1 : |∫ x in (0:ℝ)..r, x ^ m * w x| ≤ r ^ m * ∫ x in (0:ℝ)..r, |w x| := by
    apply p498_abs w (fun x : ℝ => x ^ m) r (r ^ m) hr0 hw0 hg
    intro x hx
    rw [abs_of_nonneg (pow_nonneg hx.1 m)]
    exact pow_le_pow_left₀ hx.1 hx.2 m
  have h2 : 0 ≤ ∫ x in r..(1 - h), x ^ m * w x := by
    apply intervalIntegral.integral_nonneg hrh
    intro x hx
    have hx1 : x < 1 := by linarith [hx.2]
    have hwx : 0 ≤ w x :=
      le_trans (mul_nonneg hc (Real.rpow_nonneg (by linarith) a)) (hlo x ⟨hx.1, hx1⟩)
    exact mul_nonneg (pow_nonneg (le_trans hr0 hx.1) m) hwx
  have h3 : ∫ x in (1 - h)..1, c * (x ^ m * (1 - x) ^ a) ≤ ∫ x in (1 - h)..1, x ^ m * w x := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hh1
      (((p498_ii a h ha).continuousOn_mul hg.continuousOn).const_mul c) hf2
    intro x hx
    have hx0 : 0 ≤ x := le_trans h01 hx.1.le
    have := mul_le_mul_of_nonneg_left (hlo x ⟨by linarith [hx.1], hx.2⟩) (pow_nonneg hx0 m)
    linarith
  rw [intervalIntegral.integral_const_mul] at h3
  have h4 := neg_abs_le (∫ x in (0:ℝ)..r, x ^ m * w x)
  linarith

-- MODULE 4: an exponentially small term is eventually below any power
theorem p498_ev (r A q ε : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, r ^ (2 * k) * A ≤ ε / (k:ℝ) ^ q := by
  obtain ⟨N, hN⟩ := exists_nat_ge q
  have hr2 : |r ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg r)]
    nlinarith
  have ht := (tendsto_pow_const_mul_const_pow_of_abs_lt_one N hr2).mul_const |A|
  rw [zero_mul] at ht
  filter_upwards [ht (Iio_mem_nhds hε), Filter.eventually_ge_atTop 1] with k hk hk1
  have hk' : (k:ℝ) ^ N * (r ^ 2) ^ k * |A| < ε := hk
  have hk0 : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1' : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have hq : (k:ℝ) ^ q ≤ (k:ℝ) ^ N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hk1' hN
  have hqpos : 0 < (k:ℝ) ^ q := Real.rpow_pos_of_pos hk0 q
  rw [le_div_iff₀ hqpos, pow_mul]
  have h1 : (r ^ 2) ^ k * A ≤ (r ^ 2) ^ k * |A| :=
    mul_le_mul_of_nonneg_left (le_abs_self A) (pow_nonneg (sq_nonneg r) k)
  have h2 : 0 ≤ (r ^ 2) ^ k * |A| := mul_nonneg (pow_nonneg (sq_nonneg r) k) (abs_nonneg A)
  calc (r ^ 2) ^ k * A * (k:ℝ) ^ q ≤ (r ^ 2) ^ k * |A| * (k:ℝ) ^ q := mul_le_mul_of_nonneg_right h1 hqpos.le
    _ ≤ (r ^ 2) ^ k * |A| * (k:ℝ) ^ N := mul_le_mul_of_nonneg_left hq h2
    _ = (k:ℝ) ^ N * (r ^ 2) ^ k * |A| := by ring
    _ ≤ ε := hk'.le

-- MODULE 5: the general statement
theorem p498_general (w : ℝ → ℝ) (c C α β δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : -1 < α)
    (hαβ : α - β < 1)
    (hb : ∀ x ∈ Set.Ico (1 - δ) 1, c * (1 - x) ^ α ≤ w x ∧ w x ≤ C * (1 - x) ^ β)
    (hw : IntervalIntegrable w MeasureTheory.volume 0 1) :
    Summable (fun k : ℕ => (moment w (2*k) - 2 * moment w (2*k+1) + moment w (2*k+2)) / moment w (2*k+1)) := by
  have hr0 : 0 ≤ 1 - δ := by linarith
  have hr1 : 1 - δ < 1 := by linarith
  have hs : 0 < 2 + β := by linarith
  have hp : 0 < α + 1 := by linarith
  have hC : 0 ≤ C := by
    have h := hb (1 - δ) ⟨le_rfl, hr1⟩
    rw [sub_sub_cancel] at h
    have h1 : 0 < c * δ ^ α := mul_pos hc (Real.rpow_pos_of_pos hδ α)
    have h2 : 0 < C * δ ^ β := by linarith [h.1, h.2]
    by_contra hneg
    have hneg' : C < 0 := not_le.mp hneg
    nlinarith [Real.rpow_pos_of_pos hδ β]
  have hA0 : 0 ≤ ∫ x in (0:ℝ)..(1 - δ), |w x| := intervalIntegral.integral_nonneg hr0 (fun x _ => abs_nonneg (w x))
  have hG : 0 < Real.Gamma (2 + β + 1) := Real.Gamma_pos_of_pos (by linarith)
  obtain ⟨ε2, hε2⟩ : ∃ e : ℝ, e = c * (1 / 8 : ℝ) ^ (α + 1) / (4 * (α + 1)) := ⟨_, rfl⟩
  have hε2pos : 0 < ε2 := by
    rw [hε2]
    exact div_pos (mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)) (by linarith)
  obtain ⟨K1, hK1⟩ : ∃ e : ℝ, e = 1 + C * Real.Gamma (2 + β + 1) := ⟨_, rfl⟩
  have hK1pos : 0 < K1 := by
    rw [hK1]
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hC hG.le)
  have hsum : Summable (fun k : ℕ => 1 / (k:ℝ) ^ (2 + β + 1 - (α + 1))) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  apply summable_of_isBigO_nat hsum
  apply Asymptotics.IsBigO.of_bound (K1 / ε2)
  obtain ⟨n0, hn0⟩ := exists_nat_ge (1 / δ)
  filter_upwards [p498_ev (1 - δ) (∫ x in (0:ℝ)..(1 - δ), |w x|) (2 + β + 1) 1 hr0 hr1 one_pos,
    p498_ev (1 - δ) (∫ x in (0:ℝ)..(1 - δ), |w x|) (α + 1) ε2 hr0 hr1 hε2pos,
    Filter.eventually_ge_atTop 1, Filter.eventually_ge_atTop n0] with k he1 he2 hk1 hkn
  have hk0 : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1' : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have hkq : 0 < (k:ℝ) ^ (2 + β + 1) := Real.rpow_pos_of_pos hk0 _
  have hkp : 0 < (k:ℝ) ^ (α + 1) := Real.rpow_pos_of_pos hk0 _
  have hN : |∫ x in (0:ℝ)..1, x ^ (2*k) * (1 - x) ^ 2 * w x| ≤ K1 / (k:ℝ) ^ (2 + β + 1) := by
    have h1 := p498_num w C β (1 - δ) (2*k) hr0 hr1 hs hC hw
      (fun x hx => le_trans (mul_nonneg hc.le (Real.rpow_nonneg (by linarith [hx.2]) α)) (hb x hx).1)
      (fun x hx => (hb x hx).2)
    have h2 := p498_upper (2 + β) (2*k) hs (by omega)
    have h3 : Real.Gamma (2 + β + 1) / ((2*k : ℕ) : ℝ) ^ (2 + β + 1) ≤ Real.Gamma (2 + β + 1) / (k:ℝ) ^ (2 + β + 1) := by
      apply div_le_div_of_nonneg_left hG.le hkq
      apply Real.rpow_le_rpow hk0.le _ (by linarith)
      push_cast
      linarith
    have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) hC
    calc |∫ x in (0:ℝ)..1, x ^ (2*k) * (1 - x) ^ 2 * w x|
        ≤ (1 - δ) ^ (2*k) * (∫ x in (0:ℝ)..(1 - δ), |w x|) + C * ∫ x in (0:ℝ)..1, x ^ (2*k) * (1 - x) ^ (2 + β) := h1
      _ ≤ 1 / (k:ℝ) ^ (2 + β + 1) + C * (Real.Gamma (2 + β + 1) / (k:ℝ) ^ (2 + β + 1)) := add_le_add he1 h4
      _ = K1 / (k:ℝ) ^ (2 + β + 1) := by
        rw [hK1]
        ring
  have hD : ε2 / (k:ℝ) ^ (α + 1) ≤ moment w (2*k+1) := by
    have hh : (0:ℝ) < 1 / (8 * (k:ℝ)) := by positivity
    have hkδ : 1 / (8 * (k:ℝ)) ≤ δ := by
      have h0 : 1 / δ ≤ (k:ℝ) := hn0.trans (by exact_mod_cast hkn)
      rw [div_le_iff₀ hδ] at h0
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h1 := p498_den w c α (1 - δ) (1 / (8 * (k:ℝ))) (2*k+1) hr0 hh (by linarith) hc.le hα hw
      (fun x hx => (hb x hx).1)
    have h2 := p498_lower α (2*k+1) (1 / (8 * (k:ℝ))) hα hh
      (by rw [div_le_one (by positivity)]; linarith)
      (by push_cast; rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith)
    have h3 : c * ((1 / (8 * (k:ℝ))) ^ (α + 1) / (2 * (α + 1))) = 2 * (ε2 / (k:ℝ) ^ (α + 1)) := by
      rw [hε2, show (1 / (8 * (k:ℝ))) = (1 / 8) * (k:ℝ)⁻¹ by field_simp,
        Real.mul_rpow (by norm_num) (inv_nonneg.mpr hk0.le), Real.inv_rpow hk0.le]
      field_simp
      ring
    have h4 : (1 - δ) ^ (2*k+1) * (∫ x in (0:ℝ)..(1 - δ), |w x|) ≤ ε2 / (k:ℝ) ^ (α + 1) := by
      rw [pow_succ]
      have h5 : (1 - δ) ^ (2*k) * (1 - δ) ≤ (1 - δ) ^ (2*k) * 1 :=
        mul_le_mul_of_nonneg_left hr1.le (pow_nonneg hr0 _)
      rw [mul_one] at h5
      exact (mul_le_mul_of_nonneg_right h5 hA0).trans he2
    have h6 := mul_le_mul_of_nonneg_left h2 hc.le
    rw [h3] at h6
    unfold moment
    linarith
  have hDpos : 0 < moment w (2*k+1) := lt_of_lt_of_le (div_pos hε2pos hkp) hD
  rw [p498_numid w hw k, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hDpos,
    Real.norm_of_nonneg (div_nonneg zero_le_one (Real.rpow_pos_of_pos hk0 _).le)]
  calc |∫ x in (0:ℝ)..1, x ^ (2*k) * (1 - x) ^ 2 * w x| / moment w (2*k+1)
      ≤ (K1 / (k:ℝ) ^ (2 + β + 1)) / (ε2 / (k:ℝ) ^ (α + 1)) :=
        div_le_div₀ (div_pos hK1pos hkq).le hN (div_pos hε2pos hkp) hD
    _ = K1 / ε2 * (1 / (k:ℝ) ^ (2 + β + 1 - (α + 1))) := by
        rw [Real.rpow_sub hk0]
        field_simp

end Mo183058Corrected

open OMA.S_mo_183058 Mo183058Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_183058.main := by
  constructor
  · intro w c C hc hb hw _
    apply p498_general w c C 0 0 1 hc one_pos le_rfl (by norm_num) (by norm_num) _ hw
    intro x hx
    rw [sub_self] at hx
    rw [Real.rpow_zero, mul_one, mul_one]
    exact hb x ⟨hx.1, hx.2.le⟩
  · intro w c C α β δ hc hδ hδ1 hα hαβ hb hw _
    exact p498_general w c C α β δ hc hδ hδ1 hα hαβ hb hw
