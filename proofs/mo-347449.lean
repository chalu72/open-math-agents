import OMAStatements.S_mo_347449

import Mathlib

/-!
# Linearisation at a zero of a vector field; the differential of the flow at the fixed point

Second part. Write L for the derivative of A at P. Differentiability at P gives, for every ε > 0, a δ > 0 with
‖A(P + u) − L u‖ ≤ ε‖u‖ for ‖u‖ ≤ δ; nothing else about A is used. Fix T ≥ 0 and put K' = ‖L‖ + 2. For small v the
orbit of P + v stays within ‖v‖ e^(K' s) of P on [0, T] (a barrier argument: the bound on the derivative is
needed only where the norm touches the barrier). With v = 0 this gives g s P = P. The difference
w(s) = g s (P + v) − P − exp(sL) v satisfies ‖w'‖ ≤ (‖L‖ + 1)‖w‖ + ε‖v‖e^(K'T) and w(0) = 0, so by Gronwall's
inequality ‖w(T)‖ ≤ C ε ‖v‖, which is the derivative. Negative t follows by applying this to −A and s ↦ g(−s).
First part: the bracket formula and the properties of the exponential, directly from Mathlib.
-/

namespace Mo347449Corrected
open OMA.S_mo_347449 NormedSpace

-- MODULE 1 (real core): a priori bound, fixed point, linearisation error, little-o estimate
theorem p470_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → E) (P : E) (g : ℝ → E → E) (K δ ρ T : ℝ) (v : E)
    (hK : 0 ≤ K)
    (hA : ∀ u : E, ‖u‖ ≤ δ → ‖A (P + u)‖ ≤ K * ‖u‖)
    (hg0 : ∀ x : E, g 0 x = x)
    (hg : ∀ (x : E) (t : ℝ), HasDerivAt (fun s : ℝ => g s x) (A (g t x)) t)
    (hρ : 0 < ρ) (hρδ : ρ * Real.exp ((K + 1) * T) ≤ δ) (hv : ‖v‖ ≤ ρ) :
    ∀ s ∈ Set.Icc (0 : ℝ) T, ‖g s (P + v) - P‖ ≤ ρ * Real.exp ((K + 1) * s) := by
  have hu : ∀ t : ℝ, HasDerivAt (fun s : ℝ => g s (P + v) - P) (A (g t (P + v))) t :=
    fun t => (hg (P + v) t).sub_const P
  have hB : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ρ * Real.exp ((K + 1) * s))
      (ρ * (Real.exp ((K + 1) * t) * (K + 1))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (K + 1) * s) (K + 1) t := by
      have h0 := (hasDerivAt_id t).const_mul (K + 1)
      rw [mul_one] at h0
      exact h0
    exact (HasDerivAt.exp h1).const_mul ρ
  intro s hs
  refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (f := fun s : ℝ => g s (P + v) - P)
    (f' := fun t : ℝ => A (g t (P + v))) (B := fun s : ℝ => ρ * Real.exp ((K + 1) * s))
    (B' := fun t : ℝ => ρ * (Real.exp ((K + 1) * t) * (K + 1))) (a := 0) (b := T) ?_ ?_ ?_ ?_ ?_ ?_ hs
  · exact fun x _ => (hu x).continuousAt.continuousWithinAt
  · exact fun x _ => (hu x).hasDerivWithinAt
  · show ‖g 0 (P + v) - P‖ ≤ ρ * Real.exp ((K + 1) * 0)
    rw [hg0, add_sub_cancel_left, mul_zero, Real.exp_zero, mul_one]
    exact hv
  · exact fun x _ => (hB x).continuousAt.continuousWithinAt
  · exact fun x _ => (hB x).hasDerivWithinAt
  · intro x hx hxB
    have hxB' : ‖g x (P + v) - P‖ = ρ * Real.exp ((K + 1) * x) := hxB
    have hpos : 0 < ρ * Real.exp ((K + 1) * x) := mul_pos hρ (Real.exp_pos _)
    have hK1 : (0 : ℝ) ≤ K + 1 := by linarith
    have hle : ‖g x (P + v) - P‖ ≤ δ := by
      rw [hxB']
      exact le_trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2.le hK1)) hρ.le) hρδ
    have h2 := hA _ hle
    rw [add_sub_cancel, hxB'] at h2
    show ‖A (g x (P + v))‖ < ρ * (Real.exp ((K + 1) * x) * (K + 1))
    nlinarith

theorem p470_fix {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → E) (P : E) (g : ℝ → E → E) (K δ T : ℝ)
    (hK : 0 ≤ K) (hδ : 0 < δ)
    (hA : ∀ u : E, ‖u‖ ≤ δ → ‖A (P + u)‖ ≤ K * ‖u‖)
    (hg0 : ∀ x : E, g 0 x = x)
    (hg : ∀ (x : E) (t : ℝ), HasDerivAt (fun s : ℝ => g s x) (A (g t x)) t)
    (hT : 0 ≤ T) : g T P = P := by
  by_contra hne
  have hn : 0 < ‖g T P - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have he : 0 < Real.exp ((K + 1) * T) := Real.exp_pos _
  have hm : 0 < min (‖g T P - P‖ / 2) δ := lt_min (half_pos hn) hδ
  have hρ : 0 < min (‖g T P - P‖ / 2) δ / Real.exp ((K + 1) * T) := div_pos hm he
  have hcancel : min (‖g T P - P‖ / 2) δ / Real.exp ((K + 1) * T) * Real.exp ((K + 1) * T)
      = min (‖g T P - P‖ / 2) δ := div_mul_cancel₀ _ he.ne'
  have hb := p470_bound A P g K δ (min (‖g T P - P‖ / 2) δ / Real.exp ((K + 1) * T)) T 0 hK hA hg0 hg hρ
    (by rw [hcancel]; exact min_le_right _ _) (by rw [norm_zero]; exact hρ.le) T ⟨hT, le_refl T⟩
  rw [add_zero, hcancel] at hb
  have h3 := min_le_left (‖g T P - P‖ / 2) δ
  linarith

theorem p470_err {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → E) (P : E) (g : ℝ → E → E) (Lf : E → E) (Ψ : ℝ → E → E) (M ε δ ρ T : ℝ) (v : E)
    (hM : 0 ≤ M) (hLM : ∀ a : E, ‖Lf a‖ ≤ M * ‖a‖) (hLsub : ∀ a b : E, Lf (a - b) = Lf a - Lf b)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1)
    (hA1 : ∀ u : E, ‖u‖ ≤ δ → ‖A (P + u) - Lf u‖ ≤ ε * ‖u‖)
    (hg0 : ∀ x : E, g 0 x = x)
    (hg : ∀ (x : E) (t : ℝ), HasDerivAt (fun s : ℝ => g s x) (A (g t x)) t)
    (hΨ0 : Ψ 0 v = v)
    (hΨ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Ψ s v) (Lf (Ψ t v)) t)
    (hρ : 0 < ρ) (hρδ : ρ * Real.exp ((M + 1 + 1) * T) ≤ δ) (hv : ‖v‖ ≤ ρ) (hT : 0 ≤ T) :
    ‖g T (P + v) - P - Ψ T v‖ ≤ ε * ρ * Real.exp ((M + 1 + 1) * T) * Real.exp ((M + 1) * T) := by
  have hK : (0 : ℝ) ≤ M + 1 := by linarith
  have hAK : ∀ u : E, ‖u‖ ≤ δ → ‖A (P + u)‖ ≤ (M + 1) * ‖u‖ := by
    intro u hu
    have h1 := hA1 u hu
    have h2 := hLM u
    have h3 : ‖A (P + u)‖ ≤ ‖A (P + u) - Lf u‖ + ‖Lf u‖ := by
      have h4 := norm_add_le (A (P + u) - Lf u) (Lf u)
      rw [sub_add_cancel] at h4
      exact h4
    have h5 := norm_nonneg u
    nlinarith
  have hb := p470_bound A P g (M + 1) δ ρ T v hK hAK hg0 hg hρ hρδ hv
  have he1 : 0 < Real.exp ((M + 1 + 1) * T) := Real.exp_pos _
  have hc : 0 ≤ ε * ρ * Real.exp ((M + 1 + 1) * T) := mul_nonneg (mul_nonneg hε0 hρ.le) he1.le
  have hw : ∀ t : ℝ, HasDerivAt (fun s : ℝ => g s (P + v) - P - Ψ s v)
      (A (g t (P + v)) - Lf (Ψ t v)) t :=
    fun t => ((hg (P + v) t).sub_const P).sub (hΨ t)
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s : ℝ => g s (P + v) - P - Ψ s v)
    (f' := fun t : ℝ => A (g t (P + v)) - Lf (Ψ t v)) (δ := 0) (K := M + 1)
    (ε := ε * ρ * Real.exp ((M + 1 + 1) * T)) (a := 0) (b := T)
    (fun x _ => (hw x).continuousAt.continuousWithinAt) (fun x _ => (hw x).hasDerivWithinAt)
    (by
      show ‖g 0 (P + v) - P - Ψ 0 v‖ ≤ 0
      rw [hg0, hΨ0, add_sub_cancel_left, sub_self, norm_zero])
    (by
      intro x hx
      show ‖A (g x (P + v)) - Lf (Ψ x v)‖
        ≤ (M + 1) * ‖g x (P + v) - P - Ψ x v‖ + ε * ρ * Real.exp ((M + 1 + 1) * T)
      have hux := hb x ⟨hx.1, hx.2.le⟩
      have hmono : ρ * Real.exp ((M + 1 + 1) * x) ≤ ρ * Real.exp ((M + 1 + 1) * T) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2.le (by linarith))) hρ.le
      have huδ : ‖g x (P + v) - P‖ ≤ δ := le_trans hux (le_trans hmono hρδ)
      have h1 := hA1 _ huδ
      rw [add_sub_cancel] at h1
      have h2 := hLM (g x (P + v) - P - Ψ x v)
      have heq : A (g x (P + v)) - Lf (Ψ x v)
          = (A (g x (P + v)) - Lf (g x (P + v) - P)) + Lf (g x (P + v) - P - Ψ x v) := by
        rw [hLsub (g x (P + v) - P) (Ψ x v)]
        abel
      rw [heq]
      have h3 := norm_add_le (A (g x (P + v)) - Lf (g x (P + v) - P)) (Lf (g x (P + v) - P - Ψ x v))
      have h4 := norm_nonneg (g x (P + v) - P - Ψ x v)
      have h5 : ε * ‖g x (P + v) - P‖ ≤ ε * (ρ * Real.exp ((M + 1 + 1) * T)) :=
        mul_le_mul_of_nonneg_left (le_trans hux hmono) hε0
      nlinarith)
    T ⟨hT, le_refl T⟩
  have hgr' : ‖g T (P + v) - P - Ψ T v‖
      ≤ gronwallBound 0 (M + 1) (ε * ρ * Real.exp ((M + 1 + 1) * T)) (T - 0) := hgr
  rw [gronwallBound_of_K_ne_0 (by linarith : M + 1 ≠ 0)] at hgr'
  have hgr2 : ‖g T (P + v) - P - Ψ T v‖ ≤ 0 * Real.exp ((M + 1) * (T - 0))
      + ε * ρ * Real.exp ((M + 1 + 1) * T) / (M + 1) * (Real.exp ((M + 1) * (T - 0)) - 1) := hgr'
  rw [sub_zero, zero_mul, zero_add] at hgr2
  have hdiv : ε * ρ * Real.exp ((M + 1 + 1) * T) / (M + 1) ≤ ε * ρ * Real.exp ((M + 1 + 1) * T) :=
    div_le_self hc (by linarith)
  have hdiv0 : 0 ≤ ε * ρ * Real.exp ((M + 1 + 1) * T) / (M + 1) := div_nonneg hc hK
  have he2 : 0 < Real.exp ((M + 1) * T) := Real.exp_pos _
  have h6 : (1 : ℝ) ≤ Real.exp ((M + 1) * T) := Real.one_le_exp (mul_nonneg hK hT)
  nlinarith

theorem p470_core {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → E) (P : E) (g : ℝ → E → E) (Lf : E → E) (Ψ : ℝ → E → E) (M T c : ℝ)
    (hM : 0 ≤ M) (hLM : ∀ a : E, ‖Lf a‖ ≤ M * ‖a‖) (hLsub : ∀ a b : E, Lf (a - b) = Lf a - Lf b)
    (hA1 : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u : E, ‖u‖ ≤ δ → ‖A (P + u) - Lf u‖ ≤ ε * ‖u‖)
    (hg0 : ∀ x : E, g 0 x = x)
    (hg : ∀ (x : E) (t : ℝ), HasDerivAt (fun s : ℝ => g s x) (A (g t x)) t)
    (hΨ0 : ∀ v : E, Ψ 0 v = v)
    (hΨ : ∀ (v : E) (t : ℝ), HasDerivAt (fun s : ℝ => Ψ s v) (Lf (Ψ t v)) t)
    (hΨz : Ψ T 0 = 0)
    (hT : 0 ≤ T) (hc : 0 < c) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : E, ‖v‖ < r → ‖g T (P + v) - g T P - Ψ T v‖ ≤ c * ‖v‖ := by
  have he1 : 0 < Real.exp ((M + 1 + 1) * T) := Real.exp_pos _
  have he2 : 0 < Real.exp ((M + 1) * T) := Real.exp_pos _
  have hC : 0 < Real.exp ((M + 1 + 1) * T) * Real.exp ((M + 1) * T) := mul_pos he1 he2
  have hεpos : 0 < min 1 (c / (Real.exp ((M + 1 + 1) * T) * Real.exp ((M + 1) * T))) :=
    lt_min one_pos (div_pos hc hC)
  obtain ⟨δ, hδ, hδA⟩ := hA1 _ hεpos
  have hε1 : min 1 (c / (Real.exp ((M + 1 + 1) * T) * Real.exp ((M + 1) * T))) ≤ 1 := min_le_left _ _
  have hεc : min 1 (c / (Real.exp ((M + 1 + 1) * T) * Real.exp ((M + 1) * T)))
      * (Real.exp ((M + 1 + 1) * T) * Real.exp ((M + 1) * T)) ≤ c :=
    (le_div_iff₀ hC).mp (min_le_right _ _)
  have hAK : ∀ u : E, ‖u‖ ≤ δ → ‖A (P + u)‖ ≤ (M + 1) * ‖u‖ := by
    intro u hu
    have h1 := hδA u hu
    have h2 := hLM u
    have h3 : ‖A (P + u)‖ ≤ ‖A (P + u) - Lf u‖ + ‖Lf u‖ := by
      have h4 := norm_add_le (A (P + u) - Lf u) (Lf u)
      rw [sub_add_cancel] at h4
      exact h4
    have h5 := norm_nonneg u
    nlinarith
  have hfix : g T P = P := p470_fix A P g (M + 1) δ T (by linarith) hδ hAK hg0 hg hT
  refine ⟨δ / Real.exp ((M + 1 + 1) * T), div_pos hδ he1, ?_⟩
  intro v hv
  by_cases hv0 : v = 0
  · rw [hv0, add_zero, sub_self, hΨz, sub_zero, norm_zero, mul_zero]
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hρδ : ‖v‖ * Real.exp ((M + 1 + 1) * T) ≤ δ := ((lt_div_iff₀ he1).mp hv).le
    have herr := p470_err A P g Lf Ψ M _ δ ‖v‖ T v hM hLM hLsub hεpos.le hε1 hδA hg0 hg (hΨ0 v) (hΨ v)
      hvpos hρδ (le_refl _) hT
    rw [hfix]
    nlinarith

-- MODULE 2 (complex): the estimate from differentiability at P, the linearised flow, all real times
theorem p470_a1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E → E) (P : E) (L : E →L[ℂ] E) (hP : A P = 0) (hL : HasFDerivAt A L P) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u : E, ‖u‖ ≤ δ → ‖A (P + u) - L u‖ ≤ ε * ‖u‖ := by
  intro ε hε
  have h1 := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hL) hε
  obtain ⟨d, hd, hdA⟩ := Metric.eventually_nhds_iff.mp h1
  refine ⟨d / 2, half_pos hd, ?_⟩
  intro u hu
  have h2 : ‖A (P + u) - A P - L u‖ ≤ ε * ‖u‖ :=
    hdA (y := u) (by rw [dist_zero_right]; linarith)
  rw [hP, sub_zero] at h2
  exact h2

theorem p470_psi {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (L : E →L[ℂ] E) (v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • L) v) (L (NormedSpace.exp ((t : ℂ) • L) v)) t := by
  have h1 : HasDerivAt (fun u : ℂ => NormedSpace.exp (u • L)) (L * NormedSpace.exp ((t : ℂ) • L)) (t : ℂ) :=
    hasDerivAt_exp_smul_const' L (t : ℂ)
  have h2 : HasDerivAt (fun u : ℂ => NormedSpace.exp (u • L) v) (L (NormedSpace.exp ((t : ℂ) • L) v)) (t : ℂ) := by
    have h3 := h1.clm_apply (hasDerivAt_const (t : ℂ) v)
    rw [map_zero, add_zero] at h3
    exact h3
  have hofr : HasDerivAt (fun s : ℝ => Complex.ofRealCLM s) (Complex.ofRealCLM 1) t := Complex.ofRealCLM.hasDerivAt
  have h4 := HasFDerivAt.comp_hasDerivAt_of_eq t (h2.hasFDerivAt.restrictScalars ℝ) hofr (Complex.ofRealCLM_apply t).symm
  have e : (ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ
      (L (NormedSpace.exp ((t : ℂ) • L) v)))) (Complex.ofRealCLM 1) = L (NormedSpace.exp ((t : ℂ) • L) v) := by
    show (Complex.ofRealCLM 1 : ℂ) • L (NormedSpace.exp ((t : ℂ) • L) v) = L (NormedSpace.exp ((t : ℂ) • L) v)
    rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul]
  rw [e] at h4
  exact h4

theorem p470_pos {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E → E) (P : E) (g : ℝ → E → E) (L : E →L[ℂ] E) (hP : A P = 0) (hL : HasFDerivAt A L P)
    (hg0 : ∀ x : E, g 0 x = x)
    (hg : ∀ (x : E) (t : ℝ), HasDerivAt (fun s : ℝ => g s x) (A (g t x)) t)
    (T : ℝ) (hT : 0 ≤ T) : HasFDerivAt (g T) (NormedSpace.exp ((T : ℂ) • L)) P := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨r, hr, hrv⟩ := p470_core A P g (fun a : E => L a)
    (fun (s : ℝ) (v : E) => NormedSpace.exp ((s : ℂ) • L) v) ‖L‖ T c
    (norm_nonneg L) (fun a => L.le_opNorm a) (fun a b => map_sub L a b) (p470_a1 A P L hP hL) hg0 hg
    (fun v => by
      show NormedSpace.exp (((0 : ℝ) : ℂ) • L) v = v
      rw [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
      rfl)
    (fun v t => p470_psi L v t) (map_zero _) hT hc
  rw [Metric.eventually_nhds_iff]
  exact ⟨r, hr, fun y hy => hrv y (by rw [dist_zero_right] at hy; exact hy)⟩

theorem p470_all {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E → E) (P : E) (g : ℝ → E → E) (L : E →L[ℂ] E) (hP : A P = 0) (hL : HasFDerivAt A L P)
    (hg0 : ∀ x : E, g 0 x = x)
    (hg : ∀ (x : E) (t : ℝ), HasDerivAt (fun s : ℝ => g s x) (A (g t x)) t)
    (t : ℝ) : HasFDerivAt (g t) (NormedSpace.exp ((t : ℂ) • L)) P := by
  rcases le_total 0 t with ht | ht
  · exact p470_pos A P g L hP hL hg0 hg t ht
  · have hgn : ∀ (x : E) (s : ℝ), HasDerivAt (fun r : ℝ => g (-r) x) ((-A) (g (-s) x)) s := by
      intro x s
      have h0 := HasDerivAt.scomp (g₁ := fun r : ℝ => g r x) (h := fun r : ℝ => -r) s (hg x (-s)) (hasDerivAt_neg' s)
      rw [neg_one_smul] at h0
      exact h0
    have h := p470_pos (-A) P (fun s : ℝ => g (-s)) (-L)
      (by show -A P = 0; rw [hP, neg_zero]) hL.neg
      (fun x => by show g (-0) x = x; rw [neg_zero]; exact hg0 x) hgn (-t) (by linarith)
    have e1 : (((-t : ℝ)) : ℂ) • (-L) = (t : ℂ) • L := by rw [Complex.ofReal_neg, neg_smul_neg]
    rw [e1, neg_neg] at h
    exact h

-- MODULE 3: the first conjunct (the present statement: Lie bracket at a zero, the exponential one-parameter group)
theorem p470_first {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E → E) (P : E) (hP : A P = 0) :
    (∀ V : E → E, fderiv ℂ V P (A P) - fderiv ℂ A P (V P) = -(fderiv ℂ A P (V P))) ∧
    (∀ V₁ V₂ : E → E, V₁ P = V₂ P →
      fderiv ℂ V₁ P (A P) - fderiv ℂ A P (V₁ P) = fderiv ℂ V₂ P (A P) - fderiv ℂ A P (V₂ P)) ∧
    NormedSpace.exp ((0 : ℂ) • fderiv ℂ A P) = 1 ∧
    (∀ s t : ℂ, NormedSpace.exp ((s + t) • fderiv ℂ A P)
      = NormedSpace.exp (s • fderiv ℂ A P) * NormedSpace.exp (t • fderiv ℂ A P)) ∧
    (∀ t : ℂ, HasDerivAt (fun t : ℂ => NormedSpace.exp (t • fderiv ℂ A P))
      (fderiv ℂ A P * NormedSpace.exp (t • fderiv ℂ A P)) t) ∧
    HasDerivAt (fun t : ℂ => NormedSpace.exp (t • fderiv ℂ A P)) (fderiv ℂ A P) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V
    rw [hP, map_zero, zero_sub]
  · intro V₁ V₂ h
    rw [hP, map_zero, map_zero, h]
  · rw [zero_smul, NormedSpace.exp_zero]
  · intro s t
    let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
    rw [add_smul]
    exact NormedSpace.exp_add_of_commute (((Commute.refl (fderiv ℂ A P)).smul_left s).smul_right t)
  · intro t
    exact hasDerivAt_exp_smul_const' (fderiv ℂ A P) t
  · have h := hasDerivAt_exp_smul_const' (fderiv ℂ A P) (0 : ℂ)
    rw [zero_smul, NormedSpace.exp_zero, mul_one] at h
    exact h

end Mo347449Corrected

open OMA.S_mo_347449 Mo347449Corrected NormedSpace in
theorem OMA.solution : type_of% @OMA.S_mo_347449.main := by
  constructor
  · intro E _ _ _ A P hP
    exact p470_first A P hP
  · intro E _ _ _ A P g hP hd hg0 hg t
    exact p470_all A P g (fderiv ℂ A P) hP hd.hasFDerivAt hg0 hg t
