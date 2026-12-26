import OMAStatements.S_mo_343532

import Mathlib

/-!
# A coupling kernel for every gap δ = α₁ - α₂ > 0

Put g(t) = e^(-t) t^(δ-1), so that the integral of g over (0, ∞) is Γ(δ) > 0.
1. Nonnegativity: for y ≤ x the base e^(a-y) - e^(a-x) is ≥ 0, so every factor is ≥ 0.
2. Mass: for fixed x, φ(y) = e^(a-y) - e^(a-x) is a decreasing bijection (-∞, x) → (0, ∞) with φ'(y) = -e^(a-y),
   and p = (-φ') · g(φ) / Γ(δ) there; the change of variables gives Γ(δ)/Γ(δ) = 1.
3. Transport: for fixed y, ψ(x) = e^(x-b) - e^(y-b) is an increasing bijection (y, ∞) → (0, ∞). Since
   e^(a-y) - e^(a-x) = e^(a+b-x-y) ψ(x), collecting exponents gives for x > y
   f12(x) p(x, y) = (f21(y)/Γ(δ)) · ψ'(x) · g(ψ(x)); the change of variables gives f21(y).
For δ = 1 the kernel is literally the original one (lemma `p381_p_one`). The hypothesis b < a is not used.
-/

namespace Mo343532Corrected
open OMA.S_mo_343532

/-! ### The repaired kernel contains the original one (`δ = 1`) -/

/-- For `δ = 1` the gamma-increment kernel is the kernel of the original statement. -/
theorem p381_p_one (a x y : ℝ) :
    OMA.S_mo_343532.p 1 a x y =
      if y ≤ x then Real.exp (a - y - Real.exp (a - y) + Real.exp (a - x)) else 0 := by
  unfold OMA.S_mo_343532.p
  split_ifs with h
  · rw [sub_self, Real.rpow_zero, mul_one, Real.Gamma_one, div_one, ← Real.exp_add]
    congr 1
    ring
  · rfl

/-! ### Nonnegativity -/

theorem p381_nonneg (δ : ℝ) (hδ : 0 < δ) (a x y : ℝ) : 0 ≤ OMA.S_mo_343532.p δ a x y := by
  unfold OMA.S_mo_343532.p
  split_ifs with h
  · have h1 : 0 ≤ Real.exp (a - y) - Real.exp (a - x) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
    exact div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg h1 _))
      (Real.exp_pos _).le) (Real.Gamma_pos_of_pos hδ).le
  · exact le_refl 0

/-! ### The two substitutions -/

/-- `φ(y) = e^(a-y) - e^(a-x)` has derivative `-e^(a-y)`. -/
theorem p381_deriv_phi (a x y : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (a - y) - Real.exp (a - x)) (-Real.exp (a - y)) y := by
  exact ((((hasDerivAt_id' y).const_sub a).exp).sub_const (Real.exp (a - x))).congr_deriv
    (mul_neg_one _)

/-- `φ` maps `(-∞, x)` onto `(0, ∞)`. -/
theorem p381_image_phi (a x : ℝ) :
    (fun y : ℝ => Real.exp (a - y) - Real.exp (a - x)) '' Set.Iio x = Set.Ioi 0 := by
  ext t
  simp only [Set.mem_image, Set.mem_Iio, Set.mem_Ioi]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  · intro ht
    have hpos : 0 < t + Real.exp (a - x) := add_pos ht (Real.exp_pos _)
    refine ⟨a - Real.log (t + Real.exp (a - x)), ?_, ?_⟩
    · have h1 : a - x < Real.log (t + Real.exp (a - x)) := by
        rw [Real.lt_log_iff_exp_lt hpos]
        linarith
      linarith
    · rw [sub_sub_cancel, Real.exp_log hpos]
      ring

/-- `ψ(x) = e^(x-b) - e^(y-b)` has derivative `e^(x-b)`. -/
theorem p381_deriv_psi (b y x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (x - b) - Real.exp (y - b)) (Real.exp (x - b)) x := by
  exact ((((hasDerivAt_id' x).sub_const b).exp).sub_const (Real.exp (y - b))).congr_deriv
    (mul_one _)

/-- `ψ` maps `(y, ∞)` onto `(0, ∞)`. -/
theorem p381_image_psi (b y : ℝ) :
    (fun x : ℝ => Real.exp (x - b) - Real.exp (y - b)) '' Set.Ioi y = Set.Ioi 0 := by
  ext t
  simp only [Set.mem_image, Set.mem_Ioi]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  · intro ht
    have hpos : 0 < t + Real.exp (y - b) := add_pos ht (Real.exp_pos _)
    refine ⟨b + Real.log (t + Real.exp (y - b)), ?_, ?_⟩
    · have h1 : y - b < Real.log (t + Real.exp (y - b)) := by
        rw [Real.lt_log_iff_exp_lt hpos]
        linarith
      linarith
    · rw [add_sub_cancel_left, Real.exp_log hpos]
      ring

/-! ### Total mass -/

theorem p381_mass (δ : ℝ) (hδ : 0 < δ) (a x : ℝ) :
    ∫ y in Set.Iic x, OMA.S_mo_343532.p δ a x y = 1 := by
  have hG := Real.Gamma_pos_of_pos hδ
  have hcv := MeasureTheory.integral_image_eq_integral_deriv_smul_of_antitoneOn
    (s := Set.Iio x) (f := fun y : ℝ => Real.exp (a - y) - Real.exp (a - x))
    (f' := fun y : ℝ => -Real.exp (a - y)) measurableSet_Iio
    (fun y _ => (p381_deriv_phi a x y).hasDerivWithinAt)
    (fun y1 _ y2 _ h12 => sub_le_sub_right (Real.exp_le_exp.mpr (by linarith)) _)
    (fun t : ℝ => Real.exp (-t) * t ^ (δ - 1))
  rw [p381_image_phi, ← Real.Gamma_eq_integral hδ] at hcv
  have hcongr : ∫ y in Set.Iio x, OMA.S_mo_343532.p δ a x y =
      ∫ y in Set.Iio x, (Real.Gamma δ)⁻¹ * ((- -Real.exp (a - y)) •
        (Real.exp (-(Real.exp (a - y) - Real.exp (a - x))) *
          (Real.exp (a - y) - Real.exp (a - x)) ^ (δ - 1))) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Iio (fun y hy => ?_)
    have hy' : y ≤ x := le_of_lt hy
    simp only [OMA.S_mo_343532.p, if_pos hy', smul_eq_mul, neg_neg, neg_sub, neg_add_eq_sub]
    ring
  rw [MeasureTheory.integral_Iic_eq_integral_Iio, hcongr, MeasureTheory.integral_const_mul, ← hcv,
    inv_mul_cancel₀ hG.ne']

/-! ### Transport -/

/-- The pointwise identity behind the transport integral, for `y < x`. -/
theorem p381_pointwise (α₁ α₂ a b x y : ℝ) (hxy : y < x) :
    OMA.S_mo_343532.f12 α₁ α₂ a b x * OMA.S_mo_343532.p (α₁ - α₂) a x y =
      OMA.S_mo_343532.f21 α₁ α₂ a b y / Real.Gamma (α₁ - α₂) *
        (Real.exp (x - b) • (Real.exp (-(Real.exp (x - b) - Real.exp (y - b))) *
          (Real.exp (x - b) - Real.exp (y - b)) ^ (α₁ - α₂ - 1))) := by
  have hψ : 0 ≤ Real.exp (x - b) - Real.exp (y - b) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  have hkey : Real.exp (a - y) - Real.exp (a - x) =
      Real.exp (a + b - x - y) * (Real.exp (x - b) - Real.exp (y - b)) := by
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> ring
  have hpow : (Real.exp (a - y) - Real.exp (a - x)) ^ (α₁ - α₂ - 1) =
      Real.exp ((a + b - x - y) * (α₁ - α₂ - 1)) *
        (Real.exp (x - b) - Real.exp (y - b)) ^ (α₁ - α₂ - 1) := by
    rw [hkey, Real.mul_rpow (Real.exp_pos _).le hψ, ← Real.exp_mul]
  have hexp : Real.exp (α₂ * (a - x) + α₁ * (x - b) - Real.exp (a - x) - Real.exp (x - b)) *
      Real.exp (a - y) * Real.exp ((a + b - x - y) * (α₁ - α₂ - 1)) *
      Real.exp (-Real.exp (a - y) + Real.exp (a - x)) =
      Real.exp (α₁ * (a - y) + α₂ * (y - b) - Real.exp (a - y) - Real.exp (y - b)) *
      Real.exp (x - b) * Real.exp (-(Real.exp (x - b) - Real.exp (y - b))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hxy' : y ≤ x := le_of_lt hxy
  simp only [OMA.S_mo_343532.f12, OMA.S_mo_343532.f21, OMA.S_mo_343532.p, if_pos hxy',
    smul_eq_mul]
  rw [hpow]
  calc Real.exp (α₂ * (a - x) + α₁ * (x - b) - Real.exp (a - x) - Real.exp (x - b)) *
        (Real.exp (a - y) * (Real.exp ((a + b - x - y) * (α₁ - α₂ - 1)) *
          (Real.exp (x - b) - Real.exp (y - b)) ^ (α₁ - α₂ - 1)) *
          Real.exp (-Real.exp (a - y) + Real.exp (a - x)) / Real.Gamma (α₁ - α₂))
      = (Real.exp (α₂ * (a - x) + α₁ * (x - b) - Real.exp (a - x) - Real.exp (x - b)) *
          Real.exp (a - y) * Real.exp ((a + b - x - y) * (α₁ - α₂ - 1)) *
          Real.exp (-Real.exp (a - y) + Real.exp (a - x))) *
          (Real.exp (x - b) - Real.exp (y - b)) ^ (α₁ - α₂ - 1) / Real.Gamma (α₁ - α₂) := by
        ring
    _ = (Real.exp (α₁ * (a - y) + α₂ * (y - b) - Real.exp (a - y) - Real.exp (y - b)) *
          Real.exp (x - b) * Real.exp (-(Real.exp (x - b) - Real.exp (y - b)))) *
          (Real.exp (x - b) - Real.exp (y - b)) ^ (α₁ - α₂ - 1) / Real.Gamma (α₁ - α₂) := by
        rw [hexp]
    _ = Real.exp (α₁ * (a - y) + α₂ * (y - b) - Real.exp (a - y) - Real.exp (y - b)) /
          Real.Gamma (α₁ - α₂) *
          (Real.exp (x - b) * (Real.exp (-(Real.exp (x - b) - Real.exp (y - b))) *
            (Real.exp (x - b) - Real.exp (y - b)) ^ (α₁ - α₂ - 1))) := by
        ring

theorem p381_transport (α₁ α₂ a b : ℝ) (h : α₂ < α₁) (y : ℝ) :
    ∫ x in Set.Ioi y, OMA.S_mo_343532.f12 α₁ α₂ a b x * OMA.S_mo_343532.p (α₁ - α₂) a x y =
      OMA.S_mo_343532.f21 α₁ α₂ a b y := by
  have hδ : 0 < α₁ - α₂ := sub_pos.mpr h
  have hG := Real.Gamma_pos_of_pos hδ
  have hcv := MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
    (s := Set.Ioi y) (f := fun x : ℝ => Real.exp (x - b) - Real.exp (y - b))
    (f' := fun x : ℝ => Real.exp (x - b)) measurableSet_Ioi
    (fun x _ => (p381_deriv_psi b y x).hasDerivWithinAt)
    (fun x1 _ x2 _ h12 => sub_le_sub_right (Real.exp_le_exp.mpr (by linarith)) _)
    (fun t : ℝ => Real.exp (-t) * t ^ (α₁ - α₂ - 1))
  rw [p381_image_psi, ← Real.Gamma_eq_integral hδ] at hcv
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      (fun x hx => p381_pointwise α₁ α₂ a b x y hx),
    MeasureTheory.integral_const_mul, ← hcv, div_mul_cancel₀ _ hG.ne']

end Mo343532Corrected

open OMA.S_mo_343532 Mo343532Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_343532.main := by
  intro α₁ α₂ a b h _
  exact ⟨fun x y => p381_nonneg (α₁ - α₂) (sub_pos.mpr h) a x y,
    fun x => p381_mass (α₁ - α₂) (sub_pos.mpr h) a x,
    fun y => p381_transport α₁ α₂ a b h y⟩
