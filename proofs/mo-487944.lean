import OMAStatements.S_mo_487944

import Mathlib

/-!
# mo-487944: derivative of exp(A(t)): the integral formula and the series formula

In a real Banach algebra: Duhamel's identity ∫₀¹ e((1−s)X)(Y−X)e(sY) ds = e(Y) − e(X) identifies the derivative of exp
at X in direction B as ∫₀¹ e((1−s)X) B e(sX) ds; the chain rule gives the first formula. With
e(τX) B e(−τX) = exp(τ·ad_X)(B) the integrand is exp((1−s)·ad_X)(B)·e(X), and termwise integration of the exponential
series (dominated convergence, ∫₀¹(1−s)^k ds = 1/(k+1)) gives the series formula.
-/

namespace Mo487944Corrected
open OMA.S_mo_487944

theorem p568_exp_cont (𝔸 : Type*) [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] :
    Continuous (NormedSpace.exp : 𝔸 → 𝔸) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  exact NormedSpace.exp_continuous

theorem p568_exp_add {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (x y : 𝔸) (h : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  exact NormedSpace.exp_add_of_commute h

theorem p568_duhamel_deriv {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (X Y : 𝔸) (s : ℝ) :
    HasDerivAt (fun r : ℝ => NormedSpace.exp ((1 - r) • X) * NormedSpace.exp (r • Y))
      (NormedSpace.exp ((1 - s) • X) * (Y - X) * NormedSpace.exp (s • Y)) s := by
  have h1 : HasDerivAt (fun r : ℝ => NormedSpace.exp ((1 - r) • X))
      ((-1 : ℝ) • (NormedSpace.exp ((1 - s) • X) * X)) s :=
    HasDerivAt.scomp s (hasDerivAt_exp_smul_const X (1 - s))
      (HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id s))
  have h2 : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • Y)) (Y * NormedSpace.exp (s • Y)) s :=
    hasDerivAt_exp_smul_const' Y s
  have h3 := HasDerivAt.mul h1 h2
  refine HasDerivAt.congr_deriv h3 ?_
  rw [neg_smul, one_smul]
  noncomm_ring

theorem p568_duhamel_cont {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (X Z : 𝔸) (Y : ℝ → 𝔸) (hY : Continuous Y) :
    Continuous (fun p : ℝ × ℝ => NormedSpace.exp ((1 - p.2) • X) * Z *
      NormedSpace.exp (p.2 • Y p.1)) := by
  have hc := p568_exp_cont 𝔸
  have e1 : Continuous (fun p : ℝ × ℝ => NormedSpace.exp ((1 - p.2) • X)) :=
    hc.comp (Continuous.smul (continuous_const.sub continuous_snd) continuous_const)
  have e2 : Continuous (fun p : ℝ × ℝ => NormedSpace.exp (p.2 • Y p.1)) :=
    hc.comp (Continuous.smul continuous_snd (hY.comp continuous_fst))
  exact (e1.mul continuous_const).mul e2

theorem p568_duhamel {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (X Y : 𝔸) :
    (∫ s in (0:ℝ)..1, NormedSpace.exp ((1 - s) • X) * (Y - X) * NormedSpace.exp (s • Y)) =
      NormedSpace.exp Y - NormedSpace.exp X := by
  have hc : Continuous (fun s : ℝ => NormedSpace.exp ((1 - s) • X) * (Y - X) *
      NormedSpace.exp (s • Y)) :=
    (p568_duhamel_cont X (Y - X) (fun _ => Y) continuous_const).comp
      (Continuous.prodMk (continuous_const (y := (0:ℝ))) continuous_id)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r : ℝ => NormedSpace.exp ((1 - r) • X) * NormedSpace.exp (r • Y))
    (fun s _ => p568_duhamel_deriv X Y s) (hc.intervalIntegrable 0 1)
  rw [h]
  simp only [sub_self, sub_zero, zero_smul, one_smul, NormedSpace.exp_zero, one_mul, mul_one]

theorem p568_fderiv_val {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (X B : 𝔸) (L : 𝔸 →L[ℝ] 𝔸) (hL : HasFDerivAt (NormedSpace.exp : 𝔸 → 𝔸) L X) :
    L B = ∫ s in (0:ℝ)..1, NormedSpace.exp ((1 - s) • X) * B * NormedSpace.exp (s • X) := by
  have hY : Continuous (fun u : ℝ => X + u • B) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcc := p568_duhamel_cont X B (fun u : ℝ => X + u • B) hY
  have hcont : Continuous (fun u : ℝ => ∫ s in (0:ℝ)..1,
      NormedSpace.exp ((1 - s) • X) * B * NormedSpace.exp (s • (X + u • B))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (u : ℝ) (s : ℝ) => NormedSpace.exp ((1 - s) • X) * B *
        NormedSpace.exp (s • (X + u • B))) hcc 0 1
  have hd0 : HasDerivAt (fun u : ℝ => X + u • B) B 0 := by
    have h := HasDerivAt.const_add X (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) B)
    rw [one_smul] at h
    exact h
  have hL' : HasFDerivAt (NormedSpace.exp : 𝔸 → 𝔸) L (X + (0 : ℝ) • B) := by
    rw [zero_smul, add_zero]
    exact hL
  have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (X + u • B)) (L B) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) hL' hd0
  have h2 := hasDerivAt_iff_tendsto_slope.mp h1
  have h3 : Filter.Tendsto (fun u : ℝ => ∫ s in (0:ℝ)..1,
      NormedSpace.exp ((1 - s) • X) * B * NormedSpace.exp (s • (X + u • B)))
      (nhdsWithin (0 : ℝ) {0}ᶜ)
      (nhds (∫ s in (0:ℝ)..1, NormedSpace.exp ((1 - s) • X) * B * NormedSpace.exp (s • X))) := by
    have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    simp only [zero_smul, add_zero] at h
    exact h
  have h4 : Filter.Tendsto (slope (fun u : ℝ => NormedSpace.exp (X + u • B)) 0)
      (nhdsWithin (0 : ℝ) {0}ᶜ)
      (nhds (∫ s in (0:ℝ)..1, NormedSpace.exp ((1 - s) • X) * B * NormedSpace.exp (s • X))) := by
    refine Filter.Tendsto.congr' ?_ h3
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := hu
    rw [slope_def_module, sub_zero, zero_smul, add_zero, ← p568_duhamel X (X + u • B)]
    have e : ∀ s : ℝ, NormedSpace.exp ((1 - s) • X) * (X + u • B - X) *
        NormedSpace.exp (s • (X + u • B)) =
        u • (NormedSpace.exp ((1 - s) • X) * B * NormedSpace.exp (s • (X + u • B))) := by
      intro s
      rw [add_sub_cancel_left, mul_smul_comm, smul_mul_assoc]
    simp only [e]
    rw [intervalIntegral.integral_smul, smul_smul, inv_mul_cancel₀ hu0, one_smul]
  exact tendsto_nhds_unique h2 h4

theorem p568_deriv_exp {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A : ℝ → 𝔸) (t : ℝ) (hA : DifferentiableAt ℝ A t) :
    HasDerivAt (fun u => NormedSpace.exp (A u))
      (∫ s in (0:ℝ)..1,
        NormedSpace.exp ((1 - s) • A t) * deriv A t * NormedSpace.exp (s • A t)) t := by
  have hL : HasFDerivAt (NormedSpace.exp : 𝔸 → 𝔸) (fderiv ℝ NormedSpace.exp (A t)) (A t) :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) (A t)).differentiableAt.hasFDerivAt
  rw [← p568_fderiv_val (A t) (deriv A t) _ hL]
  exact HasFDerivAt.comp_hasDerivAt t hL hA.hasDerivAt

noncomputable def p568_ad {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (X : 𝔸) : 𝔸 →L[ℝ] 𝔸 :=
  ContinuousLinearMap.mul ℝ 𝔸 X - (ContinuousLinearMap.mul ℝ 𝔸).flip X

theorem p568_ad_apply {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (X Z : 𝔸) :
    p568_ad X Z = X * Z - Z * X := rfl

theorem p568_psi_deriv {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (X B : 𝔸) (τ : ℝ) :
    HasDerivAt (fun r : ℝ => (NormedSpace.exp (r • p568_ad X)) B)
      (X * (NormedSpace.exp (τ • p568_ad X)) B - (NormedSpace.exp (τ • p568_ad X)) B * X) τ := by
  have h := HasDerivAt.clm_apply (hasDerivAt_exp_smul_const' (p568_ad X) τ)
    (hasDerivAt_const τ B)
  refine HasDerivAt.congr_deriv h ?_
  rw [map_zero, add_zero]
  rfl

theorem p568_G_deriv {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (X B : 𝔸) (τ : ℝ) :
    HasDerivAt (fun r : ℝ => NormedSpace.exp (r • (-X)) * (NormedSpace.exp (r • p568_ad X)) B *
      NormedSpace.exp (r • X)) 0 τ := by
  have h1 := hasDerivAt_exp_smul_const (-X) τ
  have h2 := p568_psi_deriv X B τ
  have h3 := hasDerivAt_exp_smul_const' X τ
  have h := HasDerivAt.mul (HasDerivAt.mul h1 h2) h3
  refine HasDerivAt.congr_deriv h ?_
  simp only [Pi.mul_apply]
  noncomm_ring

theorem p568_G_const {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (X B : 𝔸) (τ : ℝ) :
    NormedSpace.exp (τ • (-X)) * (NormedSpace.exp (τ • p568_ad X)) B * NormedSpace.exp (τ • X) = B := by
  have hd := fun r : ℝ => p568_G_deriv X B r
  have h := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) τ 0
  refine Eq.trans h ?_
  have z : (0:ℝ) • p568_ad X = 0 := zero_smul ℝ (p568_ad X)
  have z1 : (0:ℝ) • (-X) = 0 := zero_smul ℝ (-X)
  have z2 : (0:ℝ) • X = 0 := zero_smul ℝ X
  have e1 : NormedSpace.exp (0 : 𝔸 →L[ℝ] 𝔸) = 1 := NormedSpace.exp_zero
  have e2 : NormedSpace.exp (0 : 𝔸) = 1 := NormedSpace.exp_zero
  show NormedSpace.exp ((0:ℝ) • (-X)) * (NormedSpace.exp ((0:ℝ) • p568_ad X)) B *
    NormedSpace.exp ((0:ℝ) • X) = B
  rw [z, z1, z2, e1, e2, one_mul, mul_one]
  rfl

theorem p568_exp_inv {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (X : 𝔸) (τ : ℝ) :
    NormedSpace.exp (τ • X) * NormedSpace.exp (τ • (-X)) = 1 := by
  have hc : Commute (τ • X) (τ • (-X)) :=
    Commute.smul_left (Commute.smul_right (Commute.neg_right (Commute.refl X)) τ) τ
  rw [← p568_exp_add _ _ hc, smul_neg, add_neg_cancel, NormedSpace.exp_zero]

theorem p568_adj {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (X B : 𝔸) (τ : ℝ) :
    NormedSpace.exp (τ • X) * B * NormedSpace.exp (τ • (-X)) = (NormedSpace.exp (τ • p568_ad X)) B := by
  have h := p568_G_const X B τ
  have i1 := p568_exp_inv X τ
  calc NormedSpace.exp (τ • X) * B * NormedSpace.exp (τ • (-X))
      = NormedSpace.exp (τ • X) * (NormedSpace.exp (τ • (-X)) * (NormedSpace.exp (τ • p568_ad X)) B *
          NormedSpace.exp (τ • X)) * NormedSpace.exp (τ • (-X)) := by rw [h]
    _ = (NormedSpace.exp (τ • X) * NormedSpace.exp (τ • (-X))) * (NormedSpace.exp (τ • p568_ad X)) B *
          (NormedSpace.exp (τ • X) * NormedSpace.exp (τ • (-X))) := by noncomm_ring
    _ = (NormedSpace.exp (τ • p568_ad X)) B := by rw [i1, one_mul, mul_one]

theorem p568_conj {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (X B : 𝔸) (s : ℝ) :
    NormedSpace.exp ((1 - s) • X) * B * NormedSpace.exp (s • X) =
      (NormedSpace.exp ((1 - s) • p568_ad X)) B * NormedSpace.exp X := by
  have hc : Commute ((1 - s) • (-X)) X :=
    Commute.smul_left (Commute.neg_left (Commute.refl X)) (1 - s)
  have e : NormedSpace.exp ((1 - s) • (-X)) * NormedSpace.exp X = NormedSpace.exp (s • X) := by
    rw [← p568_exp_add _ _ hc]
    congr 1
    rw [smul_neg, sub_smul, one_smul]
    abel
  rw [← p568_adj X B (1 - s), ← e]
  exact (mul_assoc _ _ _).symm

theorem p568_ad_pow {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (X B : 𝔸) (k : ℕ) :
    ((p568_ad X) ^ k) B = (fun Z : 𝔸 => X * Z - Z * X)^[k] B := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Function.iterate_succ_apply', ← ih]
    rfl

theorem p568_pow_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (X B : 𝔸) (τ : ℝ) (k : ℕ) :
    ((τ • p568_ad X) ^ k) B = τ ^ k • ((p568_ad X) ^ k) B := by
  induction k with
  | zero =>
    rw [pow_zero (τ • p568_ad X), pow_zero (p568_ad X), pow_zero τ, one_smul]
  | succ n ih =>
    rw [pow_succ' (τ • p568_ad X) n, pow_succ' (p568_ad X) n, pow_succ' τ n]
    show τ • (p568_ad X) (((τ • p568_ad X) ^ n) B) = (τ * τ ^ n) • (p568_ad X) (((p568_ad X) ^ n) B)
    rw [ih, map_smul, smul_smul]

theorem p568_term {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (X B : 𝔸) (k : ℕ) (τ : ℝ) :
    (ContinuousLinearMap.apply ℝ 𝔸 B) (((k.factorial : ℝ)⁻¹) • (τ • p568_ad X) ^ k) =
      τ ^ k • (((k.factorial : ℝ)⁻¹ • (p568_ad X) ^ k) B) := by
  show (k.factorial : ℝ)⁻¹ • ((τ • p568_ad X) ^ k) B = τ ^ k • ((k.factorial : ℝ)⁻¹ • ((p568_ad X) ^ k) B)
  rw [p568_pow_smul, smul_comm]

theorem p568_psi_series {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (X B : 𝔸) (τ : ℝ) :
    HasSum (fun k : ℕ => τ ^ k • (((k.factorial : ℝ)⁻¹ • (p568_ad X) ^ k) B))
      ((NormedSpace.exp (τ • p568_ad X)) B) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (τ • p568_ad X)
  have h2 := ContinuousLinearMap.hasSum (ContinuousLinearMap.apply ℝ 𝔸 B) h
  rw [← funext (fun k => p568_term X B k τ)]
  exact h2

theorem p568_int_pow (k : ℕ) : (∫ s in (0:ℝ)..1, (1 - s) ^ k) = ((k : ℝ) + 1)⁻¹ := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1) (fun x : ℝ => x ^ k) 1
  rw [h, sub_self, sub_zero, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, one_div]

theorem p568_term_int {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (X B : 𝔸) (k : ℕ) :
    (∫ s in (0:ℝ)..1, (1 - s) ^ k • (((k.factorial : ℝ)⁻¹ • (p568_ad X) ^ k) B)) =
      ((k + 1).factorial : ℝ)⁻¹ • (fun Z : 𝔸 => X * Z - Z * X)^[k] B := by
  rw [intervalIntegral.integral_smul_const, p568_int_pow, ← p568_ad_pow]
  have e : ((k.factorial : ℝ)⁻¹ • (p568_ad X) ^ k) B = (k.factorial : ℝ)⁻¹ • ((p568_ad X) ^ k) B := rfl
  rw [e, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv, Nat.cast_succ]

theorem p568_series_int {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (X B : 𝔸) :
    HasSum (fun k : ℕ => ((k + 1).factorial : ℝ)⁻¹ • (fun Z : 𝔸 => X * Z - Z * X)^[k] B)
      (∫ s in (0:ℝ)..1, (NormedSpace.exp ((1 - s) • p568_ad X)) B) := by
  have hsum : Summable (fun k : ℕ => ‖((k.factorial : ℝ)⁻¹) • (p568_ad X) ^ k‖ * ‖B‖) :=
    Summable.mul_right ‖B‖ (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (p568_ad X))
  have hDC := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := (0:ℝ)) (b := 1)
    (F := fun (k : ℕ) (s : ℝ) => (1 - s) ^ k • (((k.factorial : ℝ)⁻¹ • (p568_ad X) ^ k) B))
    (f := fun s : ℝ => (NormedSpace.exp ((1 - s) • p568_ad X)) B)
    (fun (k : ℕ) (_ : ℝ) => ‖((k.factorial : ℝ)⁻¹) • (p568_ad X) ^ k‖ * ‖B‖)
    (fun k => (Continuous.smul (Continuous.pow (continuous_const.sub continuous_id) k)
      continuous_const).aestronglyMeasurable)
    (fun k => Filter.Eventually.of_forall (fun s hs => by
      rw [Set.uIoc_of_le zero_le_one] at hs
      have habs : |1 - s| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hs.1, hs.2]
      calc ‖(1 - s) ^ k • (((k.factorial : ℝ)⁻¹ • (p568_ad X) ^ k) B)‖
          = |1 - s| ^ k * ‖((k.factorial : ℝ)⁻¹ • (p568_ad X) ^ k) B‖ := by
            rw [norm_smul, norm_pow, Real.norm_eq_abs]
        _ ≤ 1 * (‖((k.factorial : ℝ)⁻¹) • (p568_ad X) ^ k‖ * ‖B‖) :=
            mul_le_mul (pow_le_one₀ (abs_nonneg _) habs) (ContinuousLinearMap.le_opNorm _ _)
              (norm_nonneg _) zero_le_one
        _ = ‖((k.factorial : ℝ)⁻¹) • (p568_ad X) ^ k‖ * ‖B‖ := one_mul _))
    (Filter.Eventually.of_forall (fun _ _ => hsum))
    intervalIntegrable_const
    (Filter.Eventually.of_forall (fun s _ => p568_psi_series X B (1 - s)))
  rw [funext (fun k => p568_term_int X B k)] at hDC
  exact hDC

theorem p568_deriv_exp_series {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A : ℝ → 𝔸) (t : ℝ) (hA : DifferentiableAt ℝ A t) :
    HasDerivAt (fun u => NormedSpace.exp (A u))
      ((∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ •
          ((fun X : 𝔸 => A t * X - X * A t)^[k] (deriv A t))) *
        NormedSpace.exp (A t)) t := by
  have h := p568_deriv_exp A t hA
  have hs := (p568_series_int (A t) (deriv A t)).tsum_eq
  have hc : Continuous (fun s : ℝ => (NormedSpace.exp ((1 - s) • p568_ad (A t))) (deriv A t)) :=
    Continuous.clm_apply ((p568_exp_cont (𝔸 →L[ℝ] 𝔸)).comp
      (Continuous.smul (continuous_const.sub continuous_id) continuous_const)) continuous_const
  have e : (∫ s in (0:ℝ)..1,
      NormedSpace.exp ((1 - s) • A t) * deriv A t * NormedSpace.exp (s • A t)) =
      (∫ s in (0:ℝ)..1, (NormedSpace.exp ((1 - s) • p568_ad (A t))) (deriv A t)) *
        NormedSpace.exp (A t) := by
    simp only [p568_conj]
    exact ContinuousLinearMap.intervalIntegral_comp_comm
      ((ContinuousLinearMap.mul ℝ 𝔸).flip (NormedSpace.exp (A t))) (hc.intervalIntegrable 0 1)
  rw [hs, ← e]
  exact h

end Mo487944Corrected

open OMA.S_mo_487944 Mo487944Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_487944.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ _ A hA t
    exact p568_deriv_exp (𝔸 := E →L[ℝ] E) A t (hA t)
  · intro E _ _ _ A hA t
    exact p568_deriv_exp_series (𝔸 := E →L[ℝ] E) A t (hA t)
