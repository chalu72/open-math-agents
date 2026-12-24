import OMAStatements.S_mo_430415

import Mathlib

/-!
# MathOverflow 430415 for symmetric Dirac kernels: a generating functional exists

Z(F) = Σ_n (Π_{i<n} F(a n i)) / n!. Then Z(0) = 1. For test functions f_1, …, f_m (bounded, C = Σ_j sup|f_j|) the
cylinder function t ↦ Z(Σ_j t_j f_j) is the sum of the formal multilinear series with terms
p_n(v) = (1/n!) Π_i ℓ_{n,i}(v_i), ℓ_{n,i}(y) = Σ_j y_j f_j(a n i); ‖p_n‖ ≤ Cⁿ/n!, so the radius is infinite and the
function is analytic, in particular smooth at 0. Its n-th derivative at 0 on (v_1, …, v_n) is Σ_σ p_n(v ∘ σ); by the
symmetry hypothesis every summand equals (1/n!) Π_i ℓ_{n,i}(v_i), and the n! summands add up to the product.
-/

namespace Mo430415Corrected
open OMA.S_mo_430415

/-- The continuous linear form `y ↦ ∑ j, y j * c j`, with values in `ℂ`. -/
noncomputable def dkEll {m : ℕ} (c : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp
    (∑ j, c j • (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ))

theorem dkEll_apply {m : ℕ} (c : Fin m → ℝ) (y : Fin m → ℝ) :
    dkEll c y = ((∑ j, y j * c j : ℝ) : ℂ) := by
  simp only [dkEll, ContinuousLinearMap.comp_apply, _root_.sum_apply,
    _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Complex.ofRealCLM_apply]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem dkEll_norm_le {m : ℕ} (c : Fin m → ℝ) (C : ℝ) (hC : ∑ j, |c j| ≤ C)
    (y : Fin m → ℝ) : ‖dkEll c y‖ ≤ C * ‖y‖ := by
  rw [dkEll_apply, Complex.norm_real, Real.norm_eq_abs]
  calc |∑ j, y j * c j| ≤ ∑ j, |y j * c j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |c j| * ‖y‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y j) (abs_nonneg _)
    _ = (∑ j, |c j|) * ‖y‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ C * ‖y‖ := mul_le_mul_of_nonneg_right hC (norm_nonneg _)

/-- The formal multilinear series with `n`-th term `v ↦ (n!)⁻¹ ∏ i, ℓ_{n,i}(v i)`. -/
noncomputable def dkSer {m : ℕ} (c : (n : ℕ) → Fin n → Fin m → ℝ) :
    FormalMultilinearSeries ℝ (Fin m → ℝ) ℂ :=
  fun n => ((n.factorial : ℝ)⁻¹) •
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℂ).compContinuousLinearMap
      (fun i => dkEll (c n i))

theorem dkSer_apply {m : ℕ} (c : (n : ℕ) → Fin n → Fin m → ℝ) (n : ℕ)
    (v : Fin n → Fin m → ℝ) :
    dkSer c n v = ((n.factorial : ℝ)⁻¹) • ∏ i, dkEll (c n i) (v i) := by
  simp only [dkSer, _root_.smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]

theorem dkSer_norm_le {m : ℕ} (c : (n : ℕ) → Fin n → Fin m → ℝ) (C : ℝ)
    (hC : ∀ n i, ∑ j, |c n i j| ≤ C) (n : ℕ) :
    ‖dkSer c n‖ ≤ C ^ n / (n.factorial : ℝ) := by
  have hC0 : 0 ≤ C := by
    by_contra h
    have h1 := hC 1 0
    have h2 : (0 : ℝ) ≤ ∑ j, |c 1 0 j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [dkSer_apply, norm_smul, norm_prod, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hf)]
  have h1 : ∏ i, ‖dkEll (c n i) (v i)‖ ≤ ∏ i : Fin n, C * ‖v i‖ :=
    Finset.prod_le_prod (fun i _ => norm_nonneg _)
      (fun i _ => dkEll_norm_le (c n i) C (hC n i) (v i))
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  calc ((n.factorial : ℝ))⁻¹ * ∏ i, ‖dkEll (c n i) (v i)‖
      ≤ ((n.factorial : ℝ))⁻¹ * (C ^ n * ∏ i, ‖v i‖) :=
        mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hf).le
    _ = C ^ n / (n.factorial : ℝ) * ∏ i, ‖v i‖ := by ring

theorem dkSer_radius {m : ℕ} (c : (n : ℕ) → Fin n → Fin m → ℝ) (C : ℝ)
    (hC : ∀ n i, ∑ j, |c n i j| ≤ C) : (dkSer c).radius = ⊤ := by
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r => ?_
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (Real.summable_pow_div_factorial (|C| * (r : ℝ)))
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  calc ‖dkSer c n‖ * (r : ℝ) ^ n ≤ C ^ n / (n.factorial : ℝ) * (r : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (dkSer_norm_le c C hC n) (by positivity)
    _ ≤ |C| ^ n / (n.factorial : ℝ) * (r : ℝ) ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine div_le_div_of_nonneg_right ?_ hf.le
        rw [← abs_pow]
        exact le_abs_self _
    _ = (|C| * (r : ℝ)) ^ n / (n.factorial : ℝ) := by rw [mul_pow]; ring

/-- The generating functional. -/
noncomputable def dkZ (a : (n : ℕ) → Fin n → Space) (F : Space → ℝ) : ℂ :=
  ∑' n : ℕ, (∏ i : Fin n, ((F (a n i) : ℝ) : ℂ)) / (n.factorial : ℂ)

theorem dkZ_zero (a : (n : ℕ) → Fin n → Space) : dkZ a 0 = 1 := by
  unfold dkZ
  rw [tsum_eq_single 0]
  · simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.factorial_zero, Nat.cast_one,
      div_one]
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [Fin.prod_univ_succ]
    simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, zero_div]

theorem dk_cyl_eq (a : (n : ℕ) → Fin n → Space) {m : ℕ} (f : Fin m → Space → ℝ) :
    normalizedCylinder (dkZ a) f = (dkSer (fun n i j => f j (a n i))).sum := by
  funext t
  unfold normalizedCylinder
  rw [dkZ_zero, div_one]
  unfold dkZ FormalMultilinearSeries.sum
  refine tsum_congr fun n => ?_
  rw [dkSer_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    div_eq_inv_mul]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (dkEll_apply _ _).symm

end Mo430415Corrected

open OMA.S_mo_430415 Mo430415Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_430415.main := by
  intro a ha
  refine ⟨dkZ a, ?_, ?_⟩
  · rw [dkZ_zero]
    exact one_ne_zero
  intro m f hf
  have hb : ∀ j, ∃ B : ℝ, ∀ x, ‖f j x‖ ≤ B := fun j =>
    (hf j).1.continuous.bounded_above_of_compact_support (hf j).2
  choose B hB using hb
  have hC : ∀ (n : ℕ) (i : Fin n), ∑ j, |f j (a n i)| ≤ ∑ j, B j := fun n i =>
    Finset.sum_le_sum fun j _ => by
      have := hB j (a n i)
      rwa [Real.norm_eq_abs] at this
  have hrad := dkSer_radius (fun n i j => f j (a n i)) (∑ j, B j) hC
  have hfp := (dkSer (fun n i j => f j (a n i))).hasFPowerSeriesOnBall
    (by rw [hrad]; exact ENNReal.zero_lt_top)
  rw [dk_cyl_eq]
  refine ⟨hfp.analyticAt.contDiffAt, fun n v => ?_⟩
  rw [hfp.iteratedFDeriv_eq_sum_of_completeSpace v]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      dkSer (fun n i j => f j (a n i)) n (fun i => v (σ i)) =
        ((n.factorial : ℝ)⁻¹) • ∏ i, ((∑ j, v i j * f j (a n i) : ℝ) : ℂ) := by
    intro σ
    rw [dkSer_apply]
    congr 1
    rw [← Equiv.prod_comp σ (fun i => ((∑ j, v i j * f j (a n i) : ℝ) : ℂ))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [dkEll_apply, ha n σ i]
  rw [Finset.sum_congr rfl fun σ _ => hterm σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_smul]
