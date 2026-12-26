import OMAStatements.S_mo_358940

import Mathlib

/-!
# Question (a) fails for the cylinder [-1/2, 1/2] × B^13 in ℝ^14

A = {x ∈ ℝ^14 : |x_0| ≤ 1/2, x_1² + ... + x_13² ≤ 1}, u = e_1, t = 0. Write ω_m for the volume of the unit m-ball.
1. vol A = ω_13 (Fubini along the axis).
2. For a unit normal u with c = u_0, b = √(1 - c²), the 13-volume of the section {⟨u, x⟩ = t} is the Lebesgue
   volume of a subset of ℝ^13 (two reflections and an isometric parametrisation of the hyperplane); for b > 0 it
   equals ω_12 times the integral of (1 - σ²)₊⁶, σ = bt - cs, over an s-interval of length 1/b.
3. (1 - σ²)⁶ ≤ (1 + 4σ²)^(-3/2) (from (1-y)⁴(1+4y) ≤ 1), with antiderivative R(σ) = σ/√(1+4σ²), and
   R(τ+a) - R(τ-a) ≤ 2R(a); hence every section has volume ≤ ω_12 (for b = 0 the section lies in a unit 13-ball
   and ω_13 ≤ ω_12).
4. The section by {x_1 = 0} is [-1/2, 1/2] × B^12, of volume exactly ω_12, so it is maximal.
5. er_14(ω_13) > er_13(ω_12): with ω_12 = π⁶/720, ω_13 = 128π⁶/135135, ω_14 = π⁷/5040 this is
   (3003/2048)^14 < (2048/(429π))^13, which holds already for π < 3.15.
No cube-slicing theorem is used.
-/

namespace Mo358940Corrected
open OMA.S_mo_358940

/-- The twelfth power of `√π`. -/
theorem p378_sqrt_pi_pow12 : (Real.sqrt Real.pi) ^ 12 = Real.pi ^ 6 := by
  have h := Real.sq_sqrt Real.pi_pos.le
  calc (Real.sqrt Real.pi) ^ 12 = ((Real.sqrt Real.pi) ^ 2) ^ 6 := by ring
    _ = Real.pi ^ 6 := by rw [h]

/-- Volume of the unit ball of `ℝ¹²`. -/
theorem p378_V12 : MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 12)) 1) =
    ENNReal.ofReal (Real.pi ^ 6 / 720) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  congr 1
  have h2 : Real.Gamma (((12 : ℕ) : ℝ) / 2 + 1) = 720 := by
    have h : (((12 : ℕ) : ℝ) / 2 + 1) = ((6 : ℕ) : ℝ) + 1 := by norm_num
    rw [h, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [p378_sqrt_pi_pow12, h2]

/-- Volume of the unit ball of `ℝ¹⁴`. -/
theorem p378_V14 : MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 14)) 1) =
    ENNReal.ofReal (Real.pi ^ 7 / 5040) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  congr 1
  have h1 : (Real.sqrt Real.pi) ^ 14 = Real.pi ^ 7 := by
    have h := Real.sq_sqrt Real.pi_pos.le
    calc (Real.sqrt Real.pi) ^ 14 = ((Real.sqrt Real.pi) ^ 2) ^ 7 := by ring
      _ = Real.pi ^ 7 := by rw [h]
  have h2 : Real.Gamma (((14 : ℕ) : ℝ) / 2 + 1) = 5040 := by
    have h : (((14 : ℕ) : ℝ) / 2 + 1) = ((7 : ℕ) : ℝ) + 1 := by norm_num
    rw [h, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [h1, h2]

/-- Volume of the unit ball of `ℝ¹³`. -/
theorem p378_V13 : MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 13)) 1) =
    ENNReal.ofReal (128 * Real.pi ^ 6 / 135135) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  congr 1
  have h1 : (Real.sqrt Real.pi) ^ 13 = Real.pi ^ 6 * Real.sqrt Real.pi := by
    rw [← p378_sqrt_pi_pow12]; ring
  have h2 : Real.Gamma (((13 : ℕ) : ℝ) / 2 + 1) = 135135 * Real.sqrt Real.pi / 128 := by
    have h : (((13 : ℕ) : ℝ) / 2 + 1) = ((7 : ℕ) : ℝ) + 1 / 2 := by norm_num
    rw [h, Real.Gamma_nat_add_half]
    have hd : Nat.doubleFactorial (2 * 7 - 1) = 135135 := by decide
    rw [hd]
    norm_num
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [h1, h2]
  field_simp

/-- The unit ball of `ℝ¹³` has smaller volume than the unit ball of `ℝ¹²`. -/
theorem p378_V13_le_V12 : MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 13)) 1) ≤
    MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 12)) 1) := by
  rw [p378_V13, p378_V12]
  apply ENNReal.ofReal_le_ofReal
  have h : 0 < Real.pi ^ 6 := by positivity
  nlinarith

theorem p378_omega12 : OMA.S_mo_358940.omega 12 = Real.pi ^ 6 / 720 := by
  unfold OMA.S_mo_358940.omega
  rw [p378_V12, ENNReal.toReal_ofReal (by positivity)]

theorem p378_omega13 : OMA.S_mo_358940.omega 13 = 128 * Real.pi ^ 6 / 135135 := by
  unfold OMA.S_mo_358940.omega
  rw [p378_V13, ENNReal.toReal_ofReal (by positivity)]

theorem p378_omega14 : OMA.S_mo_358940.omega 14 = Real.pi ^ 7 / 5040 := by
  unfold OMA.S_mo_358940.omega
  rw [p378_V14, ENNReal.toReal_ofReal (by positivity)]

/-- The effective radius of the cylinder exceeds that of its maximal section. -/
theorem p378_er_gt : ¬ (OMA.S_mo_358940.er 14 (OMA.S_mo_358940.omega 13) ≤
    OMA.S_mo_358940.er 13 (OMA.S_mo_358940.omega 12)) := by
  unfold OMA.S_mo_358940.er
  rw [p378_omega12, p378_omega13, p378_omega14]
  intro h
  have hpi : 0 < Real.pi := Real.pi_pos
  have hX : (128 * Real.pi ^ 6 / 135135) / (Real.pi ^ 7 / 5040) = 2048 / (429 * Real.pi) := by
    field_simp
    ring
  have hY : (Real.pi ^ 6 / 720) / (128 * Real.pi ^ 6 / 135135) = 3003 / 2048 := by
    field_simp
    norm_num
  rw [hX, hY] at h
  have h2 := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 182)
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at h2
  have e1 : (1 : ℝ) / ((14 : ℕ) : ℝ) * 182 = ((13 : ℕ) : ℝ) := by norm_num
  have e2 : (1 : ℝ) / ((13 : ℕ) : ℝ) * 182 = ((14 : ℕ) : ℝ) := by norm_num
  rw [e1, e2, Real.rpow_natCast, Real.rpow_natCast] at h2
  have h3 : (2048 / (429 * 3.15) : ℝ) < 2048 / (429 * Real.pi) := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    have := Real.pi_lt_d2
    linarith
  have h4 : (3003 / 2048 : ℝ) ^ 14 < (2048 / (429 * 3.15)) ^ 13 := by norm_num
  have h5 := pow_lt_pow_left₀ h3 (by positivity) (by norm_num : 13 ≠ 0)
  linarith

/-- The comparison density `(1 + 4 x²)^(-3/2)`. -/
noncomputable def p378_rr (x : ℝ) : ℝ := 1 / (Real.sqrt (1 + 4 * x ^ 2)) ^ 3

/-- Its antiderivative `x / √(1 + 4 x²)`. -/
noncomputable def p378_RR (x : ℝ) : ℝ := x / Real.sqrt (1 + 4 * x ^ 2)

theorem p378_rr_pos (x : ℝ) : 0 < p378_rr x := by
  unfold p378_rr
  have h : 0 < Real.sqrt (1 + 4 * x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  positivity

theorem p378_rr_le_one (x : ℝ) : p378_rr x ≤ 1 := by
  unfold p378_rr
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + 4 * x ^ 2) := by
    rw [Real.one_le_sqrt]
    nlinarith [sq_nonneg x]
  have h3 : (1 : ℝ) ≤ (Real.sqrt (1 + 4 * x ^ 2)) ^ 3 := one_le_pow₀ h1
  rw [div_le_one (by positivity)]
  exact h3

theorem p378_rr_neg (x : ℝ) : p378_rr (-x) = p378_rr x := by
  unfold p378_rr
  rw [neg_sq]

theorem p378_RR_neg (x : ℝ) : p378_RR (-x) = -p378_RR x := by
  unfold p378_RR
  rw [neg_sq, neg_div]

theorem p378_rr_anti (x y : ℝ) (h : x ^ 2 ≤ y ^ 2) : p378_rr y ≤ p378_rr x := by
  unfold p378_rr
  have hx : 0 < Real.sqrt (1 + 4 * x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs : Real.sqrt (1 + 4 * x ^ 2) ≤ Real.sqrt (1 + 4 * y ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx.le hs 3)

theorem p378_rr_continuous : Continuous p378_rr := by
  unfold p378_rr
  refine Continuous.div continuous_const ?_ ?_
  · exact (Real.continuous_sqrt.comp (by fun_prop)).pow 3
  · intro x
    exact (pow_pos (Real.sqrt_pos.mpr (by positivity)) 3).ne'

/-- Pointwise comparison: `(1 - x²)⁶ ≤ (1 + 4 x²)^(-3/2)` for `x² ≤ 1`. -/
theorem p378_pw (x : ℝ) (h : x ^ 2 ≤ 1) : (1 - x ^ 2) ^ 6 ≤ p378_rr x := by
  unfold p378_rr
  have hs : 0 < Real.sqrt (1 + 4 * x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (1 + 4 * x ^ 2) ^ 2 = 1 + 4 * x ^ 2 := Real.sq_sqrt (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have hy0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hy1 : 0 ≤ 1 - x ^ 2 := by linarith
  have h9 : 0 ≤ 9 - 11 * x ^ 2 + 4 * (x ^ 2) ^ 2 := by nlinarith [sq_nonneg (x ^ 2 - 11 / 8)]
  have hid : 1 - (1 - x ^ 2) ^ 4 * (1 + 4 * x ^ 2) =
      (x ^ 2) ^ 2 * (1 + (1 - x ^ 2) * (9 - 11 * x ^ 2 + 4 * (x ^ 2) ^ 2)) := by ring
  have hnn : 0 ≤ (x ^ 2) ^ 2 * (1 + (1 - x ^ 2) * (9 - 11 * x ^ 2 + 4 * (x ^ 2) ^ 2)) :=
    mul_nonneg (sq_nonneg _) (by nlinarith [mul_nonneg hy1 h9])
  have hp : (1 - x ^ 2) ^ 4 * (1 + 4 * x ^ 2) ≤ 1 := by linarith
  have hP0 : 0 ≤ (1 - x ^ 2) ^ 6 * Real.sqrt (1 + 4 * x ^ 2) ^ 3 :=
    mul_nonneg (pow_nonneg hy1 6) (pow_nonneg hs.le 3)
  have hP2 : ((1 - x ^ 2) ^ 6 * Real.sqrt (1 + 4 * x ^ 2) ^ 3) ^ 2 =
      ((1 - x ^ 2) ^ 4 * (1 + 4 * x ^ 2)) ^ 3 := by
    have h0 : ((1 - x ^ 2) ^ 6 * Real.sqrt (1 + 4 * x ^ 2) ^ 3) ^ 2 =
        (1 - x ^ 2) ^ 12 * (Real.sqrt (1 + 4 * x ^ 2) ^ 2) ^ 3 := by ring
    rw [h0, hsq]
    ring
  have hle : ((1 - x ^ 2) ^ 6 * Real.sqrt (1 + 4 * x ^ 2) ^ 3) ^ 2 ≤ 1 := by
    rw [hP2]
    exact pow_le_one₀ (mul_nonneg (pow_nonneg hy1 4) (by linarith)) hp
  exact (pow_le_one_iff_of_nonneg hP0 two_ne_zero).mp hle

theorem p378_hasDerivAt_RR (x : ℝ) : HasDerivAt p378_RR (p378_rr x) x := by
  have hpos : 0 < 1 + 4 * x ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + 4 * x ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (1 + 4 * x ^ 2) ^ 2 = 1 + 4 * x ^ 2 := Real.sq_sqrt hpos.le
  have h1 : HasDerivAt (fun y : ℝ => 1 + 4 * y ^ 2) (8 * x) x := by
    have h := ((hasDerivAt_pow 2 x).const_mul 4).const_add 1
    have e : (4 * (((2 : ℕ) : ℝ) * x ^ (2 - 1)) : ℝ) = 8 * x := by
      norm_num
      ring
    rw [e] at h
    exact h
  have h2 : HasDerivAt (fun y : ℝ => Real.sqrt (1 + 4 * y ^ 2))
      (8 * x / (2 * Real.sqrt (1 + 4 * x ^ 2))) x := h1.sqrt hpos.ne'
  have h3 := (hasDerivAt_id x).div h2 hs.ne'
  have he : p378_rr x = (1 * Real.sqrt (1 + 4 * x ^ 2) -
      id x * (8 * x / (2 * Real.sqrt (1 + 4 * x ^ 2)))) / Real.sqrt (1 + 4 * x ^ 2) ^ 2 := by
    unfold p378_rr
    simp only [id]
    field_simp
    nlinarith [hsq]
  rw [he]
  exact h3

/-- `R(τ + a) - R(τ - a)` is largest at `τ = 0`. -/
theorem p378_RR_diff (a τ : ℝ) (ha : 0 ≤ a) :
    p378_RR (τ + a) - p378_RR (τ - a) ≤ 2 * p378_RR a := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => p378_RR (y + a) - p378_RR (y - a))
      (p378_rr (x + a) - p378_rr (x - a)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => p378_RR (y + a)) (p378_rr (x + a)) x := by
      exact HasDerivAt.comp_add_const x a (p378_hasDerivAt_RR (x + a))
    have h2 : HasDerivAt (fun y : ℝ => p378_RR (y - a)) (p378_rr (x - a)) x := by
      exact HasDerivAt.comp_sub_const x a (p378_hasDerivAt_RR (x - a))
    exact h1.sub h2
  have key : ∀ τ : ℝ, 0 ≤ τ → p378_RR (τ + a) - p378_RR (τ - a) ≤ 2 * p378_RR a := by
    intro τ hτ
    have hanti : AntitoneOn (fun y : ℝ => p378_RR (y + a) - p378_RR (y - a)) (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · exact fun x _ => (hd x).continuousAt.continuousWithinAt
      · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(hd x).deriv]
        have hx0 : 0 < x := hx
        have h := p378_rr_anti (x - a) (x + a) (by nlinarith)
        linarith
    have h0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hτ) hτ
    simp only [zero_add, zero_sub] at h0
    rw [p378_RR_neg] at h0
    linarith
  rcases le_total 0 τ with h | h
  · exact key τ h
  · have h1 := key (-τ) (by linarith)
    have e1 : -τ + a = -(τ - a) := by ring
    have e2 : -τ - a = -(τ + a) := by ring
    rw [e1, e2, p378_RR_neg, p378_RR_neg] at h1
    linarith

/-- The one-dimensional integral bound, case `0 ≤ c`. -/
theorem p378_key_nonneg (b c t : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (hbc : b ^ 2 + c ^ 2 = 1) :
    ∫⁻ s in Set.Icc ((-1 / 2 - c * t) / b) ((1 / 2 - c * t) / b),
      ENNReal.ofReal (p378_rr (b * t - c * s)) ≤ 1 := by
  have hαβ : (-1 / 2 - c * t) / b ≤ (1 / 2 - c * t) / b :=
    div_le_div_of_nonneg_right (by linarith) hb.le
  rcases hc.eq_or_lt with hc0 | hcpos
  · have hb1 : b = 1 := by
      have h : b ^ 2 = 1 := by rw [← hc0] at hbc; linarith
      nlinarith
    calc ∫⁻ s in Set.Icc ((-1 / 2 - c * t) / b) ((1 / 2 - c * t) / b),
          ENNReal.ofReal (p378_rr (b * t - c * s))
        ≤ ∫⁻ _ in Set.Icc ((-1 / 2 - c * t) / b) ((1 / 2 - c * t) / b), (1 : ENNReal) :=
          MeasureTheory.lintegral_mono (fun s => ENNReal.ofReal_le_one.mpr (p378_rr_le_one _))
      _ = MeasureTheory.volume (Set.Icc ((-1 / 2 - c * t) / b) ((1 / 2 - c * t) / b)) := by
          rw [MeasureTheory.lintegral_one, MeasureTheory.Measure.restrict_apply_univ]
      _ = ENNReal.ofReal ((1 / 2 - c * t) / b - (-1 / 2 - c * t) / b) := Real.volume_Icc
      _ ≤ 1 := by
          apply ENNReal.ofReal_le_one.mpr
          rw [hb1]
          linarith
  · have hcont : Continuous (fun s : ℝ => p378_rr (b * t - c * s)) :=
      p378_rr_continuous.comp (by fun_prop)
    have hint : ∫ s in ((-1 / 2 - c * t) / b)..((1 / 2 - c * t) / b), p378_rr (b * t - c * s) =
        (-p378_RR (b * t - c * ((1 / 2 - c * t) / b)) / c) -
          (-p378_RR (b * t - c * ((-1 / 2 - c * t) / b)) / c) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => -p378_RR (b * t - c * s) / c)
      · intro s _
        have h1 : HasDerivAt (fun s : ℝ => b * t - c * s) (-c) s := by
          have h := ((hasDerivAt_id' s).const_mul c).const_sub (b * t)
          rw [mul_one] at h
          exact h
        have h2' := HasDerivAt.comp s (p378_hasDerivAt_RR (b * t - c * s)) h1
        have h2 : HasDerivAt (fun s : ℝ => p378_RR (b * t - c * s))
            (p378_rr (b * t - c * s) * -c) s := h2'
        have h3 : HasDerivAt (fun s : ℝ => -p378_RR (b * t - c * s) / c)
            (-(p378_rr (b * t - c * s) * -c) / c) s := (h2.neg).div_const c
        have e : -(p378_rr (b * t - c * s) * -c) / c = p378_rr (b * t - c * s) := by
          field_simp
        rw [e] at h3
        exact h3
      · exact hcont.intervalIntegrable _ _
    have hl : ∫⁻ s in Set.Icc ((-1 / 2 - c * t) / b) ((1 / 2 - c * t) / b),
          ENNReal.ofReal (p378_rr (b * t - c * s)) =
        ENNReal.ofReal (∫ s in ((-1 / 2 - c * t) / b)..((1 / 2 - c * t) / b),
          p378_rr (b * t - c * s)) := by
      rw [intervalIntegral.integral_of_le hαβ, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
      · exact hcont.integrableOn_Icc
      · exact Filter.Eventually.of_forall (fun s => (p378_rr_pos _).le)
    rw [hl, hint]
    apply ENNReal.ofReal_le_one.mpr
    have e1 : b * t - c * ((-1 / 2 - c * t) / b) = t / b + c / (2 * b) := by
      field_simp
      linear_combination (2 * t) * hbc
    have e2 : b * t - c * ((1 / 2 - c * t) / b) = t / b - c / (2 * b) := by
      field_simp
      linear_combination (2 * t) * hbc
    have hR := p378_RR_diff (c / (2 * b)) (t / b) (by positivity)
    have h2R : 2 * p378_RR (c / (2 * b)) = c := by
      unfold p378_RR
      have h : 1 + 4 * (c / (2 * b)) ^ 2 = (1 / b) ^ 2 := by
        field_simp
        linarith
      rw [h, Real.sqrt_sq (by positivity)]
      field_simp
    rw [e1, e2]
    have h4 : -p378_RR (t / b - c / (2 * b)) / c - -p378_RR (t / b + c / (2 * b)) / c =
        (p378_RR (t / b + c / (2 * b)) - p378_RR (t / b - c / (2 * b))) / c := by ring
    rw [h4, div_le_one hcpos]
    linarith

/-- The one-dimensional integral bound. -/
theorem p378_key (b c t : ℝ) (hb : 0 < b) (hbc : b ^ 2 + c ^ 2 = 1) :
    ∫⁻ s in Set.Icc ((-1 / 2 - c * t) / b) ((1 / 2 - c * t) / b),
      ENNReal.ofReal (p378_rr (b * t - c * s)) ≤ 1 := by
  rcases le_or_gt 0 c with h | h
  · exact p378_key_nonneg b c t hb h hbc
  · have h1 := p378_key_nonneg b (-c) (-t) hb (by linarith) (by rw [neg_sq]; exact hbc)
    have e : ∀ s : ℝ, p378_rr (b * -t - -c * s) = p378_rr (b * t - c * s) := by
      intro s
      rw [← p378_rr_neg]
      congr 1
      ring
    simp only [e, neg_mul_neg] at h1
    exact h1

/-- The vector of `ℝ^(m+1)` with coordinate `0` equal to `s` and remaining coordinates `q`. -/
noncomputable def p378_cons {m : ℕ} (s : ℝ) (q : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cons s (WithLp.ofLp q) : Fin (m + 1) → ℝ)

/-- The vector of the coordinates `1, …, m` of a vector of `ℝ^(m+1)`. -/
noncomputable def p378_tail {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m => x i.succ)

theorem p378_cons_zero {m : ℕ} (s : ℝ) (q : EuclideanSpace ℝ (Fin m)) :
    p378_cons s q 0 = s := rfl

theorem p378_cons_succ {m : ℕ} (s : ℝ) (q : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    p378_cons s q i.succ = q i := rfl

theorem p378_cons_tail {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    p378_cons (x 0) (p378_tail x) = x := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

theorem p378_cons_zero_zero {m : ℕ} : p378_cons 0 (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

theorem p378_inner_cons {m : ℕ} (a s : ℝ) (g q : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (p378_cons a g) (p378_cons s q) = a * s + inner ℝ g q := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [p378_cons_zero, p378_cons_succ]
  have h : inner ℝ a s = a * s := by simp [mul_comm]
  rw [h]

theorem p378_norm_cons {m : ℕ} (s : ℝ) (q : EuclideanSpace ℝ (Fin m)) :
    ‖p378_cons s q‖ ^ 2 = s ^ 2 + ‖q‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, p378_inner_cons, real_inner_self_eq_norm_sq]
  ring

theorem p378_isometry_cons {m : ℕ} (t : ℝ) :
    Isometry (fun q : EuclideanSpace ℝ (Fin m) => p378_cons t q) := by
  refine Isometry.of_dist_eq (fun q q' => ?_)
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_succ]
  simp only [p378_cons_zero, p378_cons_succ, dist_self]
  norm_num

/-- The `m`-dimensional Euclidean Hausdorff measure of the part of `S` in the coordinate
hyperplane `x 0 = t` is the Lebesgue measure of the corresponding subset of `ℝ^m`. -/
theorem p378_slice_hausdorff {m : ℕ} (S : Set (EuclideanSpace ℝ (Fin (m + 1)))) (t : ℝ) :
    (MeasureTheory.Measure.euclideanHausdorffMeasure m) (S ∩ {x | x 0 = t}) =
      MeasureTheory.volume {q : EuclideanSpace ℝ (Fin m) | p378_cons t q ∈ S} := by
  have h : S ∩ {x | x 0 = t} =
      (fun q : EuclideanSpace ℝ (Fin m) => p378_cons t q) ''
        {q : EuclideanSpace ℝ (Fin m) | p378_cons t q ∈ S} := by
    ext x
    constructor
    · rintro ⟨hx, hx0⟩
      have hx0' : x 0 = t := hx0
      have hxe : p378_cons t (p378_tail x) = x := by
        rw [← hx0']
        exact p378_cons_tail x
      refine ⟨p378_tail x, ?_, hxe⟩
      show p378_cons t (p378_tail x) ∈ S
      rw [hxe]
      exact hx
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq, p378_cons_zero t q⟩
  rw [h, (p378_isometry_cons t).euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

/-- Fubini along coordinate `0`. -/
theorem p378_fubini {m : ℕ} (S : Set (EuclideanSpace ℝ (Fin (m + 1)))) (hS : MeasurableSet S) :
    MeasureTheory.volume S =
      ∫⁻ s : ℝ, MeasureTheory.volume {q : EuclideanSpace ℝ (Fin m) | p378_cons s q ∈ S} := by
  have hT : MeasurableSet
      ((WithLp.toLp 2 : (Fin (m + 1) → ℝ) → EuclideanSpace ℝ (Fin (m + 1))) ⁻¹' S) :=
    (PiLp.volume_preserving_toLp (Fin (m + 1))).measurable hS
  have h1 : MeasureTheory.volume S = MeasureTheory.volume
      ((WithLp.toLp 2 : (Fin (m + 1) → ℝ) → EuclideanSpace ℝ (Fin (m + 1))) ⁻¹' S) :=
    ((PiLp.volume_preserving_toLp (Fin (m + 1))).measure_preimage hS.nullMeasurableSet).symm
  have e := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hU : MeasurableSet ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm ⁻¹'
      ((WithLp.toLp 2 : (Fin (m + 1) → ℝ) → EuclideanSpace ℝ (Fin (m + 1))) ⁻¹' S)) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm.measurable hT
  have h3 := (MeasureTheory.MeasurePreserving.symm _ e).measure_preimage hT.nullMeasurableSet
  rw [h1, ← h3, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply hU]
  refine MeasureTheory.lintegral_congr (fun s => ?_)
  have hm : MeasurableSet {q : EuclideanSpace ℝ (Fin m) | p378_cons s q ∈ S} :=
    (p378_isometry_cons s).continuous.measurable hS
  rw [← (PiLp.volume_preserving_toLp (Fin m)).measure_preimage hm.nullMeasurableSet]
  congr 1
  ext g
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv_zero]
  rfl

/-- The set `{q : |κ + ⟪g, q⟫| ≤ 1/2 ∧ μ + ‖q‖² - (κ + ⟪g, q⟫)² ≤ 1}`. For a unit vector `g` and
`κ = μ = 0` this is the cylinder with axis `g`, half-height `1/2` and radius `1`. -/
def p378_W {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (g : V) (κ μ : ℝ) : Set V :=
  {q | |κ + inner ℝ g q| ≤ 1 / 2 ∧ μ + ‖q‖ ^ 2 - (κ + inner ℝ g q) ^ 2 ≤ 1}

theorem p378_W_mem {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (g q : V)
    (κ μ : ℝ) : q ∈ p378_W g κ μ ↔
      (|κ + inner ℝ g q| ≤ 1 / 2 ∧ μ + ‖q‖ ^ 2 - (κ + inner ℝ g q) ^ 2 ≤ 1) := Iff.rfl

theorem p378_W_zero_mem {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (q : V)
    (κ μ : ℝ) : q ∈ p378_W (0 : V) κ μ ↔ (|κ| ≤ 1 / 2 ∧ μ + ‖q‖ ^ 2 - κ ^ 2 ≤ 1) := by
  rw [p378_W_mem, inner_zero_left, add_zero]

theorem p378_W_closed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (g : V)
    (κ μ : ℝ) : IsClosed (p378_W g κ μ) := by
  have h : p378_W g κ μ = {q : V | |κ + inner ℝ g q| ≤ 1 / 2} ∩
      {q : V | μ + ‖q‖ ^ 2 - (κ + inner ℝ g q) ^ 2 ≤ 1} := rfl
  rw [h]
  apply IsClosed.inter
  · exact isClosed_le (by fun_prop) continuous_const
  · exact isClosed_le (by fun_prop) continuous_const

/-- Rotating the set `W`. -/
theorem p378_W_preimage {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (Θ : V ≃ₗᵢ[ℝ] V) (g : V) (κ μ : ℝ) : Θ ⁻¹' p378_W g κ μ = p378_W (Θ.symm g) κ μ := by
  ext q
  rw [Set.mem_preimage, p378_W_mem, p378_W_mem, LinearIsometryEquiv.norm_map,
    ← LinearIsometryEquiv.inner_map_map Θ (Θ.symm g) q, LinearIsometryEquiv.apply_symm_apply]

theorem p378_exists_isometry {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v w : V) (h : ‖v‖ = ‖w‖) : ∃ Θ : V ≃ₗᵢ[ℝ] V, Θ v = w :=
  ⟨_, Submodule.reflection_sub h⟩

/-- Slices of `W` are again of the form `W`. -/
theorem p378_W_slice {m : ℕ} (a s κ μ : ℝ) (g : EuclideanSpace ℝ (Fin m)) :
    {q : EuclideanSpace ℝ (Fin m) | p378_cons s q ∈ p378_W (p378_cons a g) κ μ} =
      p378_W g (κ + a * s) (μ + s ^ 2) := by
  ext q
  have e1 : κ + (a * s + inner ℝ g q) = κ + a * s + inner ℝ g q := by ring
  have e2 : μ + (s ^ 2 + ‖q‖ ^ 2) = μ + s ^ 2 + ‖q‖ ^ 2 := by ring
  show p378_cons s q ∈ p378_W (p378_cons a g) κ μ ↔ q ∈ p378_W g (κ + a * s) (μ + s ^ 2)
  rw [p378_W_mem, p378_W_mem, p378_inner_cons, p378_norm_cons, e1, e2]

/-- The cylinder `[-1/2, 1/2] × B^m` has the volume of the unit ball of `ℝ^m`. -/
theorem p378_cyl_volume (m : ℕ) :
    MeasureTheory.volume (p378_W (p378_cons 1 (0 : EuclideanSpace ℝ (Fin m))) 0 0) =
      MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) := by
  rw [p378_fubini _ (p378_W_closed _ _ _).measurableSet]
  have hs : ∀ s : ℝ, MeasureTheory.volume {q : EuclideanSpace ℝ (Fin m) |
        p378_cons s q ∈ p378_W (p378_cons 1 (0 : EuclideanSpace ℝ (Fin m))) 0 0} =
      (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator
        (fun _ => MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)) s := by
    intro s
    rw [p378_W_slice]
    by_cases h : s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem h]
      congr 1
      ext q
      rw [p378_W_zero_mem, Metric.mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨_, h2⟩
        have h3 : ‖q‖ ^ 2 ≤ 1 := by nlinarith
        exact (pow_le_one_iff_of_nonneg (norm_nonneg q) two_ne_zero).mp h3
      · intro hq
        have h3 : ‖q‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg q) hq
        refine ⟨abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩, by nlinarith⟩
    · rw [Set.indicator_of_notMem h]
      have hemp : p378_W (0 : EuclideanSpace ℝ (Fin m)) (0 + 1 * s) (0 + s ^ 2) = ∅ := by
        ext q
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hq
        rw [p378_W_zero_mem] at hq
        apply h
        have h1 := abs_le.mp hq.1
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      rw [hemp, MeasureTheory.measure_empty]
  rw [MeasureTheory.lintegral_congr hs, MeasureTheory.lintegral_indicator measurableSet_Icc,
    MeasureTheory.setLIntegral_const, Real.volume_Icc,
    MeasureTheory.Measure.addHaar_unitClosedBall_eq_addHaar_unitBall]
  norm_num

/-- Upper bound for the section volumes, case `0 < b`. -/
theorem p378_ub_pos (b c t : ℝ) (hb : 0 < b) (hbc : b ^ 2 + c ^ 2 = 1) :
    MeasureTheory.volume (p378_W (p378_cons b (0 : EuclideanSpace ℝ (Fin 12))) (c * t) (t ^ 2)) ≤
      MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 12)) 1) := by
  rw [p378_fubini _ (p378_W_closed _ _ _).measurableSet]
  have hs : ∀ s : ℝ, MeasureTheory.volume {q : EuclideanSpace ℝ (Fin 12) |
        p378_cons s q ∈ p378_W (p378_cons b (0 : EuclideanSpace ℝ (Fin 12))) (c * t) (t ^ 2)} ≤
      (Set.Icc ((-1 / 2 - c * t) / b) ((1 / 2 - c * t) / b)).indicator
        (fun s => ENNReal.ofReal (p378_rr (b * t - c * s)) *
          MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 12)) 1)) s := by
    intro s
    rw [p378_W_slice]
    have hid : (c * t + b * s) ^ 2 + (b * t - c * s) ^ 2 = t ^ 2 + s ^ 2 := by
      linear_combination (t ^ 2 + s ^ 2) * hbc
    by_cases h : s ∈ Set.Icc ((-1 / 2 - c * t) / b) ((1 / 2 - c * t) / b)
    · rw [Set.indicator_of_mem h]
      by_cases hσ : (b * t - c * s) ^ 2 ≤ 1
      · have hsub : p378_W (0 : EuclideanSpace ℝ (Fin 12)) (c * t + b * s) (t ^ 2 + s ^ 2) ⊆
            Metric.closedBall 0 (Real.sqrt (1 - (b * t - c * s) ^ 2)) := by
          intro q hq
          rw [p378_W_zero_mem] at hq
          rw [Metric.mem_closedBall, dist_zero_right]
          apply Real.le_sqrt_of_sq_le
          linarith [hq.2]
        have hpow : Real.sqrt (1 - (b * t - c * s) ^ 2) ^ 12 = (1 - (b * t - c * s) ^ 2) ^ 6 := by
          have h2 := Real.sq_sqrt (show 0 ≤ 1 - (b * t - c * s) ^ 2 by linarith)
          calc Real.sqrt (1 - (b * t - c * s) ^ 2) ^ 12
              = (Real.sqrt (1 - (b * t - c * s) ^ 2) ^ 2) ^ 6 := by ring
            _ = (1 - (b * t - c * s) ^ 2) ^ 6 := by rw [h2]
        calc MeasureTheory.volume (p378_W (0 : EuclideanSpace ℝ (Fin 12)) (c * t + b * s)
              (t ^ 2 + s ^ 2))
            ≤ MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 12))
                (Real.sqrt (1 - (b * t - c * s) ^ 2))) := MeasureTheory.measure_mono hsub
          _ = ENNReal.ofReal (Real.sqrt (1 - (b * t - c * s) ^ 2) ^ 12) *
                MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 12)) 1) := by
              rw [MeasureTheory.Measure.addHaar_closedBall _ _ (Real.sqrt_nonneg _),
                finrank_euclideanSpace_fin]
          _ ≤ ENNReal.ofReal (p378_rr (b * t - c * s)) *
                MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 12)) 1) := by
              rw [hpow]
              exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (p378_pw _ hσ)) _
      · have hemp : p378_W (0 : EuclideanSpace ℝ (Fin 12)) (c * t + b * s) (t ^ 2 + s ^ 2) = ∅ := by
          ext q
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hq
          rw [p378_W_zero_mem] at hq
          apply hσ
          nlinarith [sq_nonneg ‖q‖, hq.2]
        rw [hemp, MeasureTheory.measure_empty]
        exact zero_le
    · rw [Set.indicator_of_notMem h]
      have hemp : p378_W (0 : EuclideanSpace ℝ (Fin 12)) (c * t + b * s) (t ^ 2 + s ^ 2) = ∅ := by
        ext q
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hq
        rw [p378_W_zero_mem] at hq
        apply h
        have h1 := abs_le.mp hq.1
        rw [Set.mem_Icc, div_le_iff₀ hb, le_div_iff₀ hb]
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      rw [hemp, MeasureTheory.measure_empty]
  have hV : MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 12)) 1) ≠ ⊤ := by
    rw [p378_V12]
    exact ENNReal.ofReal_ne_top
  calc ∫⁻ s : ℝ, MeasureTheory.volume {q : EuclideanSpace ℝ (Fin 12) |
          p378_cons s q ∈ p378_W (p378_cons b (0 : EuclideanSpace ℝ (Fin 12))) (c * t) (t ^ 2)}
      ≤ ∫⁻ s : ℝ, (Set.Icc ((-1 / 2 - c * t) / b) ((1 / 2 - c * t) / b)).indicator
          (fun s => ENNReal.ofReal (p378_rr (b * t - c * s)) *
            MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 12)) 1)) s :=
        MeasureTheory.lintegral_mono hs
    _ = ∫⁻ s in Set.Icc ((-1 / 2 - c * t) / b) ((1 / 2 - c * t) / b),
          ENNReal.ofReal (p378_rr (b * t - c * s)) *
            MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 12)) 1) :=
        MeasureTheory.lintegral_indicator measurableSet_Icc _
    _ = (∫⁻ s in Set.Icc ((-1 / 2 - c * t) / b) ((1 / 2 - c * t) / b),
          ENNReal.ofReal (p378_rr (b * t - c * s))) *
            MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 12)) 1) :=
        MeasureTheory.lintegral_mul_const' _ _ hV
    _ ≤ 1 * MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 12)) 1) :=
        mul_le_mul_left (p378_key b c t hb hbc) _
    _ = MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 12)) 1) := one_mul _

/-- Upper bound for all section volumes. -/
theorem p378_ub (b c t : ℝ) (hb : 0 ≤ b) (hbc : b ^ 2 + c ^ 2 = 1) :
    MeasureTheory.volume (p378_W (p378_cons b (0 : EuclideanSpace ℝ (Fin 12))) (c * t) (t ^ 2)) ≤
      MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 12)) 1) := by
  rcases hb.eq_or_lt with h0 | hpos
  · rw [← h0, p378_cons_zero_zero]
    have hc : c ^ 2 = 1 := by
      rw [← h0] at hbc
      linarith
    have hsub : p378_W (0 : EuclideanSpace ℝ (Fin (12 + 1))) (c * t) (t ^ 2) ⊆
        Metric.closedBall 0 1 := by
      intro q hq
      rw [p378_W_zero_mem] at hq
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : (c * t) ^ 2 = t ^ 2 := by rw [mul_pow, hc, one_mul]
      have h2 : ‖q‖ ^ 2 ≤ 1 := by linarith [hq.2]
      exact (pow_le_one_iff_of_nonneg (norm_nonneg q) two_ne_zero).mp h2
    calc MeasureTheory.volume (p378_W (0 : EuclideanSpace ℝ (Fin (12 + 1))) (c * t) (t ^ 2))
        ≤ MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (12 + 1))) 1) :=
          MeasureTheory.measure_mono hsub
      _ = MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (12 + 1))) 1) :=
          MeasureTheory.Measure.addHaar_unitClosedBall_eq_addHaar_unitBall _
      _ ≤ MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 12)) 1) := p378_V13_le_V12
  · exact p378_ub_pos b c t hpos hbc

theorem p378_proj_norm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (g q : V)
    (hg : ‖g‖ = 1) : ‖q - inner ℝ g q • g‖ ^ 2 = ‖q‖ ^ 2 - (inner ℝ g q) ^ 2 := by
  have h1 : inner ℝ q (inner ℝ g q • g) = (inner ℝ g q) ^ 2 := by
    rw [real_inner_smul_right, real_inner_comm g q]
    ring
  have h2 : ‖inner ℝ g q • g‖ ^ 2 = (inner ℝ g q) ^ 2 := by
    rw [norm_smul, hg, mul_one, Real.norm_eq_abs, sq_abs]
  rw [norm_sub_sq_real, h1, h2]
  ring

theorem p378_W_convex {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (g : V)
    (hg : ‖g‖ = 1) : Convex ℝ (p378_W g 0 0) := by
  intro x hx y hy a b ha hb hab
  rw [p378_W_mem, zero_add, zero_add] at hx hy ⊢
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have hin : inner ℝ g (a • x + b • y) = a * inner ℝ g x + b * inner ℝ g y := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hX := abs_le.mp hx1
  have hY := abs_le.mp hy1
  refine ⟨?_, ?_⟩
  · rw [hin, abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hX.1 ha, mul_le_mul_of_nonneg_left hY.1 hb]
    · nlinarith [mul_le_mul_of_nonneg_left hX.2 ha, mul_le_mul_of_nonneg_left hY.2 hb]
  · have hPx : ‖x - inner ℝ g x • g‖ ≤ 1 := by
      have h := p378_proj_norm g x hg
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by rw [h]; exact hx2)
    have hPy : ‖y - inner ℝ g y • g‖ ≤ 1 := by
      have h := p378_proj_norm g y hg
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by rw [h]; exact hy2)
    have hz : (a • x + b • y) - inner ℝ g (a • x + b • y) • g =
        a • (x - inner ℝ g x • g) + b • (y - inner ℝ g y • g) := by
      rw [hin]
      module
    have hle : ‖(a • x + b • y) - inner ℝ g (a • x + b • y) • g‖ ≤ 1 := by
      rw [hz]
      calc ‖a • (x - inner ℝ g x • g) + b • (y - inner ℝ g y • g)‖
          ≤ ‖a • (x - inner ℝ g x • g)‖ + ‖b • (y - inner ℝ g y • g)‖ := norm_add_le _ _
        _ = a * ‖x - inner ℝ g x • g‖ + b * ‖y - inner ℝ g y • g‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := by
            nlinarith [mul_le_mul_of_nonneg_left hPx ha, mul_le_mul_of_nonneg_left hPy hb]
        _ = 1 := by linarith
    rw [← p378_proj_norm g _ hg]
    exact pow_le_one₀ (norm_nonneg _) hle

theorem p378_W_isCompact {n : ℕ} (g : EuclideanSpace ℝ (Fin n)) :
    IsCompact (p378_W g 0 0) := by
  apply Metric.isCompact_of_isClosed_isBounded (p378_W_closed g 0 0)
  apply (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := 2)).subset
  intro q hq
  rw [p378_W_mem, zero_add, zero_add] at hq
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 := abs_le.mp hq.1
  nlinarith [norm_nonneg q, hq.2]

theorem p378_W_interior {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (g : V)
    (hg : ‖g‖ = 1) : (interior (p378_W g 0 0)).Nonempty := by
  refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 (1 / 2), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩⟩
  intro q hq
  rw [Metric.mem_ball, dist_zero_right] at hq
  rw [p378_W_mem, zero_add, zero_add]
  have h1 : |inner ℝ g q| ≤ ‖q‖ := by
    have h := abs_real_inner_le_norm g q
    rw [hg, one_mul] at h
    exact h
  refine ⟨by linarith, ?_⟩
  nlinarith [norm_nonneg q, sq_nonneg (inner ℝ g q)]

theorem p378_norm_cons_one {m : ℕ} : ‖p378_cons 1 (0 : EuclideanSpace ℝ (Fin m))‖ = 1 := by
  have h := p378_norm_cons 1 (0 : EuclideanSpace ℝ (Fin m))
  rw [norm_zero] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by rw [h]; norm_num)

theorem p378_inner_cons_one {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1))) :
    inner ℝ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin m))) y = y 0 := by
  have h := p378_inner_cons 1 (y 0) (0 : EuclideanSpace ℝ (Fin m)) (p378_tail y)
  rw [p378_cons_tail, inner_zero_left, one_mul, add_zero] at h
  exact h

/-- Every hyperplane section of the cylinder: its `(m+1)`-dimensional measure is the volume of a
set `W` in `ℝ^(m+1)` that depends only on the coordinate `u 0` of the unit normal and on `t`. -/
theorem p378_sec_formula {m : ℕ} (u : EuclideanSpace ℝ (Fin (m + 1 + 1))) (hu : ‖u‖ = 1) (t : ℝ) :
    ∃ b : ℝ, 0 ≤ b ∧ b ^ 2 + (u 0) ^ 2 = 1 ∧
      (MeasureTheory.Measure.euclideanHausdorffMeasure (m + 1))
        (p378_W (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1)))) 0 0 ∩
          {x | inner ℝ u x = t}) =
      MeasureTheory.volume
        (p378_W (p378_cons b (0 : EuclideanSpace ℝ (Fin m))) (u 0 * t) (t ^ 2)) := by
  obtain ⟨Θ, hΘ⟩ := p378_exists_isometry u (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1))))
    (by rw [hu, p378_norm_cons_one])
  have hfn : ‖Θ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1))))‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, p378_norm_cons_one]
  have hf0 : (Θ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1))))) 0 = u 0 := by
    calc (Θ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1))))) 0
        = inner ℝ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1))))
            (Θ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1))))) :=
          (p378_inner_cons_one _).symm
      _ = inner ℝ (Θ u) (Θ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1))))) := by rw [hΘ]
      _ = inner ℝ u (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1)))) :=
          LinearIsometryEquiv.inner_map_map Θ _ _
      _ = inner ℝ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1)))) u := real_inner_comm _ _
      _ = u 0 := p378_inner_cons_one u
  have hset : p378_W (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1)))) 0 0 ∩
        {x | inner ℝ u x = t} =
      Θ ⁻¹' (p378_W (Θ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1))))) 0 0 ∩
        {y | y 0 = t}) := by
    ext x
    have h1 : x ∈ p378_W (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1)))) 0 0 ↔
        Θ x ∈ p378_W (Θ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1))))) 0 0 := by
      rw [p378_W_mem, p378_W_mem, LinearIsometryEquiv.inner_map_map,
        LinearIsometryEquiv.norm_map]
    have h2 : inner ℝ u x = (Θ x) 0 := by
      rw [← p378_inner_cons_one (Θ x), ← hΘ, LinearIsometryEquiv.inner_map_map]
    show (x ∈ p378_W (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1)))) 0 0 ∧
        inner ℝ u x = t) ↔
      (Θ x ∈ p378_W (Θ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1))))) 0 0 ∧ (Θ x) 0 = t)
    rw [h1, h2]
  have hb : ‖p378_tail (Θ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1)))))‖ ^ 2 +
      (u 0) ^ 2 = 1 := by
    have h := p378_norm_cons ((Θ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1))))) 0)
      (p378_tail (Θ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1))))))
    rw [p378_cons_tail, hfn, hf0] at h
    linarith
  have hnb : ‖p378_cons ‖p378_tail (Θ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1)))))‖
      (0 : EuclideanSpace ℝ (Fin m))‖ =
      ‖p378_tail (Θ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1)))))‖ := by
    have h := p378_norm_cons ‖p378_tail (Θ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1)))))‖
      (0 : EuclideanSpace ℝ (Fin m))
    rw [norm_zero] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [h]; ring)
  obtain ⟨Θ', hΘ'⟩ := p378_exists_isometry
    (p378_tail (Θ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1))))))
    (p378_cons ‖p378_tail (Θ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1)))))‖
      (0 : EuclideanSpace ℝ (Fin m))) hnb.symm
  have hsymm : Θ'.symm (p378_cons ‖p378_tail (Θ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1)))))‖
      (0 : EuclideanSpace ℝ (Fin m))) =
      p378_tail (Θ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1))))) := by
    rw [← hΘ', LinearIsometryEquiv.symm_apply_apply]
  refine ⟨‖p378_tail (Θ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1)))))‖, norm_nonneg _, hb, ?_⟩
  rw [hset, Θ.isometry.euclideanHausdorffMeasure_preimage, Θ.surjective.range_eq, Set.inter_univ,
    p378_slice_hausdorff]
  have hsl := p378_W_slice ((Θ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1))))) 0) t 0 0
    (p378_tail (Θ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1))))))
  rw [p378_cons_tail, zero_add, zero_add, hf0] at hsl
  have hpre := p378_W_preimage Θ'
    (p378_cons ‖p378_tail (Θ (p378_cons 1 (0 : EuclideanSpace ℝ (Fin (m + 1)))))‖
      (0 : EuclideanSpace ℝ (Fin m))) (u 0 * t) (t ^ 2)
  rw [hsymm] at hpre
  rw [hsl, ← hpre]
  exact (LinearIsometryEquiv.measurePreserving Θ').measure_preimage
    (p378_W_closed _ _ _).measurableSet.nullMeasurableSet

/-- The counterexample: the cylinder `[-1/2, 1/2] × B¹³` in `ℝ¹⁴` (axis = coordinate `0`). -/
def p378_A : Set (EuclideanSpace ℝ (Fin 14)) :=
  p378_W (p378_cons 1 (0 : EuclideanSpace ℝ (Fin 13))) 0 0

/-- The normal of the maximal section: the unit vector of coordinate `1`. -/
noncomputable def p378_u0 : EuclideanSpace ℝ (Fin 14) :=
  p378_cons 0 (p378_cons 1 (0 : EuclideanSpace ℝ (Fin 12)))

theorem p378_u0_norm : ‖p378_u0‖ = 1 := by
  have h := p378_norm_cons 0 (p378_cons 1 (0 : EuclideanSpace ℝ (Fin 12)))
  rw [p378_norm_cons_one] at h
  unfold p378_u0
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by rw [h]; norm_num)

theorem p378_A_isCompact : IsCompact p378_A :=
  p378_W_isCompact (p378_cons 1 (0 : EuclideanSpace ℝ (Fin 13)))

theorem p378_A_convex : Convex ℝ p378_A :=
  p378_W_convex (p378_cons 1 (0 : EuclideanSpace ℝ (Fin 13))) p378_norm_cons_one

theorem p378_A_interior : (interior p378_A).Nonempty :=
  p378_W_interior (p378_cons 1 (0 : EuclideanSpace ℝ (Fin 13))) p378_norm_cons_one

theorem p378_A_volume : (MeasureTheory.volume p378_A).toReal = OMA.S_mo_358940.omega 13 := by
  unfold OMA.S_mo_358940.omega p378_A
  rw [p378_cyl_volume 13]

theorem p378_sec_eq (u : EuclideanSpace ℝ (Fin 14)) (hu : ‖u‖ = 1) (t : ℝ) :
    ∃ b : ℝ, 0 ≤ b ∧ b ^ 2 + (u 0) ^ 2 = 1 ∧ OMA.S_mo_358940.sec p378_A u t =
      (MeasureTheory.volume
        (p378_W (p378_cons b (0 : EuclideanSpace ℝ (Fin 12))) (u 0 * t) (t ^ 2))).toReal := by
  obtain ⟨b, hb0, hb, h⟩ := p378_sec_formula (m := 12) u hu t
  exact ⟨b, hb0, hb, congrArg ENNReal.toReal h⟩

/-- Every hyperplane section of the cylinder has `13`-volume at most `ω₁₂`. -/
theorem p378_sec_le (u : EuclideanSpace ℝ (Fin 14)) (hu : ‖u‖ = 1) (t : ℝ) :
    OMA.S_mo_358940.sec p378_A u t ≤ OMA.S_mo_358940.omega 12 := by
  obtain ⟨b, hb0, hb, h⟩ := p378_sec_eq u hu t
  rw [h]
  unfold OMA.S_mo_358940.omega
  have hV : MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 12)) 1) ≠ ⊤ := by
    rw [p378_V12]
    exact ENNReal.ofReal_ne_top
  exact ENNReal.toReal_mono hV (p378_ub b (u 0) t hb0 hb)

/-- The section by the hyperplane `x 1 = 0` has `13`-volume exactly `ω₁₂`. -/
theorem p378_sec_u0 : OMA.S_mo_358940.sec p378_A p378_u0 0 = OMA.S_mo_358940.omega 12 := by
  obtain ⟨b, hb0, hb, h⟩ := p378_sec_eq p378_u0 p378_u0_norm 0
  have h0 : p378_u0 0 = 0 := rfl
  rw [h0] at hb h
  have hb1 : b = 1 := (pow_eq_one_iff_of_nonneg hb0 two_ne_zero).mp (by linarith)
  have h2 : ((0 : ℝ)) ^ 2 = 0 := by norm_num
  rw [h, hb1, mul_zero, h2, p378_cyl_volume 12]
  rfl

end Mo358940Corrected

open OMA.S_mo_358940 Mo358940Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358940.main) := by
  intro h
  have h1 := h 14 p378_A (by norm_num) p378_A_isCompact p378_A_convex p378_A_interior p378_u0 0
    p378_u0_norm (fun u' t' hu' => by rw [p378_sec_u0]; exact p378_sec_le u' hu' t')
  rw [p378_A_volume, p378_sec_u0] at h1
  exact p378_er_gt h1
