import OMAStatements.S_mo_381228

import Mathlib

/-!
# Moments of the second Gaussian chaos with the constant C^k (MathOverflow 381228)

C = 256. Symmetrise the coefficient matrix and take an orthonormal eigenbasis; by rotation invariance of the standard
Gaussian, G has the same moments as Σ λ_i g_i², and S := E G² = 2Σλ_i² + (Σλ_i)². For |s| ≤ 1/4,
E exp(s g²) = (1−2s)^(−1/2) ≤ exp(s + 2s²). With t²S = 1/16 the one-dimensional bounds multiply to E exp(±tG) ≤ exp(5/16) ≤ 2.
From x^(2k) ≤ (2k)!·(e^x + e^(−x)) we get E G^(2k) ≤ 4·(2k)!·(16S)^k ≤ 256^k k^(2k) S^k for k ≥ 1; k = 0 and S = 0 are
handled separately.
-/

namespace Mo381228Corrected
open OMA.S_mo_381228 MeasureTheory ProbabilityTheory

theorem p176_exp_bound (s : ℝ) (h2 : s ≤ 1/4) :
    1 ≤ (1 - 2 * s) * Real.exp (2 * s + 4 * s ^ 2) := by
  rcases le_total 0 s with h | h
  · have h3 := Real.quadratic_le_exp_of_nonneg (x := 2 * s + 4 * s ^ 2) (by positivity)
    have h4 : 0 < 1 - 2 * s := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 h4.le)
    nlinarith [mul_nonneg h h, mul_nonneg (mul_nonneg h h) h, mul_nonneg (mul_nonneg h h) (sub_nonneg.2 h2),
      mul_nonneg (mul_nonneg (mul_nonneg h h) h) (sub_nonneg.2 h2),
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h h) h) h) (sub_nonneg.2 h2)]
  · have h3 := Real.add_one_le_exp (2 * s + 4 * s ^ 2)
    have h4 : 0 < 1 - 2 * s := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 h4.le)
    nlinarith [mul_nonneg (mul_self_nonneg s) (neg_nonneg.2 h)]

theorem p176_pdf (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/2) * x ^ 2) := by
  rw [gaussianPDFReal]
  congr 1
  · simp
  · congr 1
    simp only [NNReal.coe_one]
    ring

theorem p176_sq_exp_integrable (s : ℝ) (h2 : s < 1/2) :
    Integrable (fun x : ℝ => Real.exp (s * x ^ 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have h := (integrable_exp_neg_mul_sq (b := 1/2 - s) (by linarith)).const_mul
    ((Real.sqrt (2 * Real.pi))⁻¹)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [toReal_gaussianPDF, p176_pdf]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

theorem p176_sq_exp_integral (s : ℝ) (h2 : s ≤ 1/4) :
    ∫ x : ℝ, Real.exp (s * x ^ 2) ∂(gaussianReal 0 1) ≤ Real.exp (s + 2 * s ^ 2) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h : ∀ x : ℝ, gaussianPDFReal 0 1 x • Real.exp (s * x ^ 2)
      = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/2 - s) * x ^ 2) := by
    intro x
    rw [p176_pdf, smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [h]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  have h4 : 0 < 1 - 2 * s := by linarith
  have h5 : (2 * Real.pi)⁻¹ * (Real.pi / (1/2 - s)) = (1 - 2 * s)⁻¹ := by
    have := Real.pi_pos
    have : 1/2 - s ≠ 0 := by linarith
    field_simp
  rw [h5]
  refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
  have h6 : Real.exp (s + 2 * s ^ 2) ^ 2 = Real.exp (2 * s + 4 * s ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h6, inv_le_iff_one_le_mul₀' h4]
  exact p176_exp_bound s h2

theorem p176_fourth : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h : ∀ x : ℝ, gaussianPDFReal 0 1 x • x ^ 4
      = (Real.sqrt (2 * Real.pi))⁻¹ * (fun y : ℝ => y ^ 4 * Real.exp (-(1/2) * y ^ 2)) |x| := by
    intro x
    have : |x| ^ 4 = x ^ 4 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    simp only [this, sq_abs]
    rw [p176_pdf, smul_eq_mul]
    ring
  simp only [h]
  rw [integral_const_mul, integral_comp_abs (f := fun y : ℝ => y ^ 4 * Real.exp (-(1/2) * y ^ 2))]
  have h2 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 4) (b := 1/2) (by norm_num)
    (by norm_num) (by norm_num)
  have h3 : ∫ y in Set.Ioi (0:ℝ), y ^ 4 * Real.exp (-(1/2) * y ^ 2)
      = ∫ y in Set.Ioi (0:ℝ), y ^ (4:ℝ) * Real.exp (-(1/2) * y ^ (2:ℝ)) := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    norm_cast
  rw [h3, h2, show ((4:ℝ) + 1) / 2 = (1/2 + 1) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    show (-(4 + 1) / 2 : ℝ) = -(1/2) + (-2 : ℤ) by norm_num,
    Real.rpow_add_intCast (by norm_num), Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by norm_num), one_div, Real.sqrt_inv, inv_inv]
  have h6 : Real.sqrt 2 ≠ 0 := by positivity
  have h7 : Real.sqrt Real.pi ≠ 0 := by have := Real.pi_pos; positivity
  field_simp
  norm_num

theorem p176_second : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_eq_sub (μ := gaussianReal 0 1) (X := id) IsGaussian.memLp_two_id
  rw [variance_id_gaussianReal] at h
  simp only [id, integral_id_gaussianReal, Pi.pow_apply] at h
  norm_num at h
  exact h.symm

theorem p176_memLp : MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 1) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (p := 4) (by norm_num)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [id, Real.norm_eq_abs]
  rw [← abs_pow, abs_of_nonneg (by positivity)]
  ring

theorem p176_var : Var[fun x : ℝ => x ^ 2; gaussianReal 0 1] = 2 := by
  rw [variance_eq_sub p176_memLp]
  have h : ∀ x : ℝ, ((fun x : ℝ => x ^ 2) ^ 2) x = x ^ 4 := by
    intro x
    simp only [Pi.pow_apply]
    ring
  simp only [h, p176_second, p176_fourth]
  norm_num

theorem p176_diag_second (n : ℕ) (l : Fin n → ℝ) :
    ∫ w, (∑ i, l i * w i ^ 2) ^ 2 ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)
      = 2 * ∑ i, l i ^ 2 + (∑ i, l i) ^ 2 := by
  have hm : ∀ i : Fin n, MemLp (fun x : ℝ => l i * x ^ 2) 2 (gaussianReal 0 1) :=
    fun i => p176_memLp.const_mul _
  have hm' : ∀ i : Fin n, MemLp (fun w : Fin n → ℝ => l i * w i ^ 2) 2
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := fun i =>
    (hm i).comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i)
  have hs : (∑ i, fun w : Fin n → ℝ => l i * w i ^ 2) = fun w => ∑ i, l i * w i ^ 2 := by
    ext w
    simp only [Finset.sum_apply]
  have hv := variance_sum_pi (μ := fun _ : Fin n => gaussianReal 0 1)
    (X := fun i x => l i * x ^ 2) hm
  rw [hs] at hv
  have hG : MemLp (fun w : Fin n → ℝ => ∑ i, l i * w i ^ 2) 2
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := memLp_finsetSum _ fun i _ => hm' i
  rw [variance_eq_sub hG] at hv
  have he : ∫ w, (∑ i, l i * w i ^ 2) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)
      = ∑ i, l i := by
    rw [integral_finsetSum _ fun i _ => (hm' i).integrable (by norm_num)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1)
      (f := fun x : ℝ => x ^ 2) (by fun_prop), p176_second, mul_one]
  rw [he] at hv
  simp only [variance_const_mul, p176_var, Pi.pow_apply] at hv
  rw [← Finset.sum_mul] at hv
  linarith

theorem p176_diag_exp (n : ℕ) (l : Fin n → ℝ) (h : ∀ i, |l i| ≤ 1/4) :
    Integrable (fun w : Fin n → ℝ => Real.exp (∑ i, l i * w i ^ 2))
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) ∧
    ∫ w, Real.exp (∑ i, l i * w i ^ 2) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)
      ≤ Real.exp (∑ i, l i + 2 * ∑ i, l i ^ 2) := by
  simp only [Real.exp_sum]
  constructor
  · exact Integrable.fintype_prod (f := fun i (x : ℝ) => Real.exp (l i * x ^ 2))
      fun i => p176_sq_exp_integrable _ (by linarith [(abs_le.1 (h i)).2])
  · rw [integral_fintype_prod_eq_prod (f := fun i (x : ℝ) => Real.exp (l i * x ^ 2)),
      Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum]
    exact Finset.prod_le_prod (fun i _ => integral_nonneg fun _ => (Real.exp_pos _).le)
      fun i _ => p176_sq_exp_integral _ (abs_le.1 (h i)).2

theorem p176_pow_le (x : ℝ) (k : ℕ) :
    x ^ (2 * k) ≤ (2 * k).factorial * (Real.exp x + Real.exp (-x)) := by
  have h := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) (2 * k)
  rw [div_le_iff₀ (by positivity), pow_mul, sq_abs, ← pow_mul, mul_comm (Real.exp |x|)] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases abs_choice x with h | h <;> rw [h] <;> linarith [Real.exp_pos x, Real.exp_pos (-x)]

theorem p176_exp_two : Real.exp (5/16) ≤ 2 := by
  have h := Real.exp_bound_div_one_sub_of_interval (x := 5/16) (by norm_num) (by norm_num)
  refine h.trans (by norm_num)

/-- normalised diagonal case -/
theorem p176_diag_norm (n k : ℕ) (l : Fin n → ℝ)
    (h : 2 * ∑ i, l i ^ 2 + (∑ i, l i) ^ 2 ≤ 1/16) :
    ∫ w, (∑ i, l i * w i ^ 2) ^ (2 * k) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)
      ≤ (2 * k).factorial * 4 := by
  have hq : 0 ≤ ∑ i, l i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hs := abs_le_of_sq_le_sq' (a := ∑ i, l i) (b := 1/4) (by nlinarith) (by norm_num)
  have hl : ∀ i, |l i| ≤ 1/4 := by
    intro i
    have h1 : l i ^ 2 ≤ ∑ i, l i ^ 2 :=
      Finset.single_le_sum (f := fun i => l i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (∑ i, l i)]) (by norm_num)
  obtain ⟨i1, b1⟩ := p176_diag_exp n l hl
  obtain ⟨i2, b2⟩ := p176_diag_exp n (fun i => -l i) (fun i => by rw [abs_neg]; exact hl i)
  simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at i2 b2
  have c1 : Real.exp (∑ i, l i + 2 * ∑ i, l i ^ 2) ≤ 2 :=
    (Real.exp_le_exp.2 (by nlinarith [sq_nonneg (∑ i, l i)])).trans p176_exp_two
  have c2 : Real.exp (-∑ i, l i + 2 * ∑ i, l i ^ 2) ≤ 2 :=
    (Real.exp_le_exp.2 (by nlinarith [sq_nonneg (∑ i, l i)])).trans p176_exp_two
  refine (integral_mono_of_nonneg (ae_of_all _ fun w => ?_) ((i1.add i2).const_mul _)
    (ae_of_all _ fun w => p176_pow_le _ k)).trans ?_
  · simp only [Pi.zero_apply]
    rw [pow_mul]
    positivity
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add i1 i2]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem p176_diag (n k : ℕ) (l : Fin n → ℝ) :
    ∫ w, (∑ i, l i * w i ^ 2) ^ (2 * k) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)
      ≤ 256 ^ k * (k : ℝ) ^ (2 * k) *
        (∫ w, (∑ i, l i * w i ^ 2) ^ 2 ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ^ k := by
  rw [p176_diag_second]
  set S := 2 * ∑ i, l i ^ 2 + (∑ i, l i) ^ 2 with hS
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hq : 0 ≤ ∑ i, l i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hS0 : 0 ≤ S := by positivity
  rcases hS0.eq_or_lt with h0 | hpos
  · have hz : ∑ i, l i ^ 2 = 0 := by nlinarith [sq_nonneg (∑ i, l i)]
    have hl : ∀ i, l i = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (l i)).1 hz i (Finset.mem_univ i)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have h2k : 2 * k ≠ 0 := by omega
    simp only [hl, zero_mul, Finset.sum_const_zero, zero_pow h2k, integral_zero]
    positivity
  · set t := (4 * Real.sqrt S)⁻¹ with ht
    have hsq : 0 < Real.sqrt S := Real.sqrt_pos.2 hpos
    have htS : t ^ 2 * S = 1/16 := by
      rw [ht, inv_pow, mul_pow, Real.sq_sqrt hS0]
      field_simp
      norm_num
    have h := p176_diag_norm n k (fun i => t * l i) (by
      simp only [mul_pow, ← Finset.mul_sum]
      rw [← htS, hS]
      apply le_of_eq
      ring)
    simp only [mul_assoc, ← Finset.mul_sum] at h
    simp only [mul_pow t] at h
    rw [integral_const_mul, pow_mul t] at h
    have ht2 : t ^ 2 = (16 * S)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      linarith
    rw [ht2, inv_pow, inv_mul_le_iff₀ (by positivity)] at h
    refine h.trans ?_
    have hf : ((2 * k).factorial : ℝ) ≤ 4 ^ k * (k : ℝ) ^ (2 * k) := by
      have := Nat.factorial_le_pow (2 * k)
      calc ((2 * k).factorial : ℝ) ≤ ((2 * k : ℕ) : ℝ) ^ (2 * k) := by exact_mod_cast this
        _ = _ := by
          push_cast
          rw [mul_pow, pow_mul 2]
          norm_num
    have h4 : (4 : ℝ) ≤ 4 ^ k := by
      calc (4 : ℝ) = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) hk
    calc (16 * S) ^ k * ((2 * k).factorial * 4)
        ≤ (16 * S) ^ k * ((4 ^ k * (k : ℝ) ^ (2 * k)) * 4 ^ k) := by gcongr
      _ = _ := by
        rw [mul_pow, show (256 : ℝ) = 16 * 4 * 4 by norm_num, mul_pow, mul_pow]
        ring

theorem p176_quad (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (w : Fin n → ℝ) :
    inner ℝ (∑ i, w i • hA.eigenvectorBasis i)
      (Matrix.toLpLin 2 2 A (∑ i, w i • hA.eigenvectorBasis i))
      = ∑ i, hA.eigenvalues i * w i ^ 2 := by
  have h : ∀ i, Matrix.toLpLin 2 2 A (hA.eigenvectorBasis i)
      = hA.eigenvalues i • hA.eigenvectorBasis i := by
    intro i
    rw [Matrix.toLpLin_apply, hA.mulVec_eigenvectorBasis]
    rfl
  simp only [map_sum, _root_.map_smul, h, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    hA.eigenvectorBasis.inner_eq_ite]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [conj_trivial]
  ring

theorem p176_law (n : ℕ) (a : Fin n → Fin n → ℝ) : ∃ l : Fin n → ℝ, ∀ m : ℕ,
    ∫ w, (∑ i, ∑ j, a i j * w i * w j) ^ m ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)
      = ∫ w, (∑ i, l i * w i ^ 2) ^ m ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (a i j + a j i) / 2
  have hA : A.IsHermitian := by
    ext i j
    simp only [A, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    ring
  have hq : ∀ w : Fin n → ℝ, ∑ i, ∑ j, a i j * w i * w j
      = inner ℝ (WithLp.toLp 2 w) (Matrix.toLpLin 2 2 A (WithLp.toLp 2 w)) := by
    intro w
    have h1 : inner ℝ (WithLp.toLp 2 w) (Matrix.toLpLin 2 2 A (WithLp.toLp 2 w))
        = ∑ i, ∑ j, (a i j + a j i) / 2 * w i * w j := by
      rw [Matrix.toLpLin_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, RCLike.inner_apply, conj_trivial,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ i, ∑ j, a j i * w i * w j = ∑ i, ∑ j, a i j * w i * w j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h3 : ∑ i, ∑ j, (a i j + a j i) / 2 * w i * w j
        = (∑ i, ∑ j, a i j * w i * w j + ∑ i, ∑ j, a j i * w i * w j) / 2 := by
      simp only [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h3, h2]
    ring
  refine ⟨hA.eigenvalues, fun m => ?_⟩
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
      (inner ℝ x (Matrix.toLpLin 2 2 A x)) ^ m :=
    (continuous_id.inner (LinearMap.continuous_of_finiteDimensional _)).pow m
  have e1 := integral_map (μ := Measure.pi fun _ : Fin n => gaussianReal 0 1)
    (φ := fun w : Fin n → ℝ => WithLp.toLp 2 w) (by fun_prop)
    (hc.aestronglyMeasurable (μ := Measure.map _ _))
  have e2 := integral_map (μ := Measure.pi fun _ : Fin n => gaussianReal 0 1)
    (φ := fun w : Fin n → ℝ => ∑ i, w i • hA.eigenvectorBasis i)
    (Measurable.aemeasurable (by fun_prop))
    (hc.aestronglyMeasurable (μ := Measure.map _ _))
  rw [← stdGaussian_eq_map_pi_orthonormalBasis hA.eigenvectorBasis] at e2
  rw [map_pi_eq_stdGaussian, e2] at e1
  simp only [p176_quad] at e1
  simp only [hq]
  exact e1.symm

end Mo381228Corrected

open OMA.S_mo_381228 Mo381228Corrected MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_381228.main := by
  refine ⟨256, fun n k a => ?_⟩
  obtain ⟨l, hl⟩ := p176_law n a
  have h : ∀ x : ℝ, |x| ^ (2 * k) = x ^ (2 * k) := fun x => by rw [pow_mul, sq_abs, ← pow_mul]
  simp only [h, sq_abs, hl]
  exact p176_diag n k l
