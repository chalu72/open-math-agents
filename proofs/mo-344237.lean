import OMAStatements.S_mo_344237

import Mathlib

/-!
# MO 344237 with the exponent −iλ_j: Hitchin's ODE claim

Work in the coordinates of the eigenbasis. μ_k = iλ_k is real. For fixed j the function y = t^(−μ_j) x solves
y_k' = ((μ_k − μ_j)/t) y_k + (σ y)_k; a solution with y → e_j at 0+ is the fixed point of an integral operator on
C([0, δ]) (integration from 0 for μ_k ≤ μ_j, from δ for μ_k > μ_j). It is continued to all of (0, ε) by solutions
of the regular linear equation on compact intervals, glued by uniqueness. Linear independence follows from
uniqueness and the asymptotics at 0.
-/

namespace Mo344237Corrected
open OMA.S_mo_344237 Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

theorem p210_lam_re {n : ℕ} (A : M n) (hA : A.conjTranspose = -A) (l : ℂ) (w : V n) (hw : w ≠ 0)
    (h : A.mulVec w = l • w) : l.re = 0 := by
  have h1 : star w ⬝ᵥ A.mulVec w = l * (star w ⬝ᵥ w) := by
    rw [h, dotProduct_smul, smul_eq_mul]
  have h2 : star (star w ⬝ᵥ A.mulVec w) = -(star w ⬝ᵥ A.mulVec w) := by
    rw [← Matrix.star_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hA,
      Matrix.neg_mulVec, dotProduct_neg]
  have hN : star (star w ⬝ᵥ w) = star w ⬝ᵥ w := (Matrix.star_dotProduct w w).symm
  have hN0 : star w ⬝ᵥ w ≠ 0 := by
    intro h0
    apply hw
    have h6 : ∑ i, Complex.normSq (w i) = 0 := by
      have h7 := congrArg Complex.re h0
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at h7
      rw [← h7]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    funext i
    have h8 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (w i)).mp h6 i
      (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp h8
  rw [h1, star_mul', hN] at h2
  have h3 : (star l + l) * (star w ⬝ᵥ w) = 0 := by rw [add_mul, h2]; ring
  have h4 : star l + l = 0 := (mul_eq_zero.mp h3).resolve_right hN0
  have h5 := congrArg Complex.re h4
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at h5
  linarith

theorem p210_mu {n : ℕ} (A : M n) (hA : A.conjTranspose = -A) (l : ℂ) (w : V n) (hw : w ≠ 0)
    (h : A.mulVec w = l • w) : Complex.I * l = (((Complex.I * l).re : ℝ) : ℂ) := by
  have h0 := p210_lam_re A hA l w hw h
  apply Complex.ext
  · exact (Complex.ofReal_re _).symm
  · rw [Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, h0]
    ring

theorem p210_cpow {t μ : ℝ} (ht : 0 < t) {l : ℂ} (hl : Complex.I * l = (μ : ℂ)) :
    (t : ℂ) ^ (-(Complex.I * l)) = ((t ^ (-μ) : ℝ) : ℂ) := by
  rw [hl, Complex.ofReal_cpow ht.le, Complex.ofReal_neg]

theorem p210_sigma_cont {n : ℕ} {ε : ℝ} (S : ℝ → M n) (hS : AnalyticOnNhd ℝ S (Ioo (-ε) ε))
    (v : Module.Basis (Fin n) ℂ (V n)) (k l : Fin n) :
    ContinuousOn (fun t => v.repr (Complex.I • (S t).mulVec (v l)) k) (Ioo (-ε) ε) := by
  have h1 : ContinuousOn S (Ioo (-ε) ε) := hS.continuousOn
  have h2 : ContinuousOn (fun t => (S t).mulVec (v l)) (Ioo (-ε) ε) := by
    refine continuousOn_pi.mpr fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    refine continuousOn_finsetSum _ fun j _ => ?_
    refine ContinuousOn.mul ?_ continuousOn_const
    exact (continuous_id.matrix_elem i j).comp_continuousOn h1
  have h3 : Continuous (fun x : V n => v.repr x k) := by
    have h4 : Continuous (v.equivFun : V n →ₗ[ℂ] (Fin n → ℂ)) :=
      LinearMap.continuous_of_finiteDimensional _
    exact (continuous_apply k).comp h4
  exact h3.comp_continuousOn (h2.const_smul Complex.I)

theorem p210_coord {n : ℕ} (A : M n) (S : ℝ → M n) (lam : Fin n → ℂ)
    (v : Module.Basis (Fin n) ℂ (V n))
    (hv : ∀ j, A.mulVec (v j) = lam j • v j) (c : ℝ → Fin n → ℂ) (t : ℝ)
    (hc : ∀ k, HasDerivAt (fun s => c s k)
      ((Complex.I * lam k / (t : ℂ)) * c t k
        + ∑ l, v.repr (Complex.I • (S t).mulVec (v l)) k * c t l) t) :
    HasDerivAt (fun s => ∑ k, c s k • v k)
      ((Complex.I / (t : ℂ)) • A.mulVec (∑ k, c t k • v k)
        + Complex.I • (S t).mulVec (∑ k, c t k • v k)) t := by
  have h1 : HasDerivAt (fun s => ∑ k, c s k • v k)
      (∑ k, ((Complex.I * lam k / (t : ℂ)) * c t k
        + ∑ l, v.repr (Complex.I • (S t).mulVec (v l)) k * c t l) • v k) t :=
    HasDerivAt.fun_sum fun k _ => (hc k).smul_const (v k)
  have hA : A.mulVec (∑ k, c t k • v k) = ∑ k, (c t k * lam k) • v k := by
    rw [← Matrix.mulVecLin_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, Matrix.mulVecLin_apply, hv, smul_smul]
  have e : ∀ l, Complex.I • (S t).mulVec (v l)
      = ∑ k, v.repr (Complex.I • (S t).mulVec (v l)) k • v k := fun l => (v.sum_repr _).symm
  have hS : Complex.I • (S t).mulVec (∑ l, c t l • v l)
      = ∑ k, (∑ l, v.repr (Complex.I • (S t).mulVec (v l)) k * c t l) • v k := by
    rw [← Matrix.mulVecLin_apply, map_sum, Finset.smul_sum]
    have e2 : ∀ l, Complex.I • (S t).mulVecLin (c t l • v l)
        = c t l • ∑ k, v.repr (Complex.I • (S t).mulVec (v l)) k • v k := by
      intro l
      rw [map_smul, Matrix.mulVecLin_apply, smul_comm]
      exact congrArg (fun z => c t l • z) (e l)
    rw [Finset.sum_congr rfl fun l _ => e2 l]
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]
  have hval : (Complex.I / (t : ℂ)) • A.mulVec (∑ k, c t k • v k)
        + Complex.I • (S t).mulVec (∑ k, c t k • v k)
      = ∑ k, ((Complex.I * lam k / (t : ℂ)) * c t k
        + ∑ l, v.repr (Complex.I • (S t).mulVec (v l)) k * c t l) • v k := by
    rw [hA, hS, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, ← add_smul]
    congr 1
    ring
  rw [hval]
  exact h1

noncomputable def p210_g {n : ℕ} (σ : ℝ → Fin n → Fin n → ℂ) (u : ℝ → Fin n → ℂ) (k : Fin n)
    (s : ℝ) : ℂ := ∑ l, σ s k l * u s l

noncomputable def p210_h {n : ℕ} (d : Fin n → ℝ) (σ : ℝ → Fin n → Fin n → ℂ) (u : ℝ → Fin n → ℂ)
    (k : Fin n) (s : ℝ) : ℂ := ((s ^ (-d k) : ℝ) : ℂ) * p210_g σ u k s

noncomputable def p210_bp {n : ℕ} (d : Fin n → ℝ) (δ : ℝ) (k : Fin n) : ℝ :=
  if d k ≤ 0 then 0 else δ

noncomputable def p210_J {n : ℕ} (d : Fin n → ℝ) (σ : ℝ → Fin n → Fin n → ℂ) (δ : ℝ)
    (u : ℝ → Fin n → ℂ) (k : Fin n) (t : ℝ) : ℂ :=
  ∫ s in (p210_bp d δ k)..t, p210_h d σ u k s

noncomputable def p210_T {n : ℕ} (d : Fin n → ℝ) (σ : ℝ → Fin n → Fin n → ℂ) (c : Fin n → ℂ)
    (δ : ℝ) (u : ℝ → Fin n → ℂ) (t : ℝ) (k : Fin n) : ℂ :=
  if t ≤ 0 then c k else c k + ((t ^ d k : ℝ) : ℂ) * p210_J d σ δ u k t

theorem p210_g_cont {n : ℕ} {α β : ℝ} (σ : ℝ → Fin n → Fin n → ℂ)
    (hσ : ∀ k l, ContinuousOn (fun t => σ t k l) (Ioo α β))
    (u : ℝ → Fin n → ℂ) (hu : Continuous u) (k : Fin n) :
    ContinuousOn (p210_g σ u k) (Ioo α β) := by
  show ContinuousOn (fun s => ∑ l, σ s k l * u s l) (Ioo α β)
  refine continuousOn_finsetSum _ fun l _ => ?_
  exact (hσ k l).mul ((continuous_apply l).comp hu).continuousOn

theorem p210_g_bound {n : ℕ} (σ : ℝ → Fin n → Fin n → ℂ) (u : ℝ → Fin n → ℂ) (k : Fin n) (s : ℝ)
    {G U : ℝ} (hG : ∀ l, ‖σ s k l‖ ≤ G) (hU : ‖u s‖ ≤ U) : ‖p210_g σ u k s‖ ≤ n * G * U := by
  show ‖∑ l, σ s k l * u s l‖ ≤ n * G * U
  calc ‖∑ l, σ s k l * u s l‖ ≤ ∑ l, ‖σ s k l * u s l‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin n, G * U := Finset.sum_le_sum fun l _ => by
        rw [norm_mul]
        exact mul_le_mul (hG l) ((norm_le_pi_norm (u s) l).trans hU) (norm_nonneg _)
          ((norm_nonneg _).trans (hG l))
    _ = n * G * U := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem p210_h_cont_pos {n : ℕ} {ε : ℝ} (hε : 0 < ε) (d : Fin n → ℝ)
    (σ : ℝ → Fin n → Fin n → ℂ) (hσ : ∀ k l, ContinuousOn (fun t => σ t k l) (Ioo (-ε) ε))
    (u : ℝ → Fin n → ℂ) (hu : Continuous u) (k : Fin n) :
    ContinuousOn (p210_h d σ u k) (Ioo 0 ε) := by
  have h1 : ContinuousOn (fun s : ℝ => ((s ^ (-d k) : ℝ) : ℂ)) (Ioo 0 ε) := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact fun s hs =>
      (Real.continuousAt_rpow_const s (-d k) (Or.inl hs.1.ne')).continuousWithinAt
  exact h1.mul ((p210_g_cont σ hσ u hu k).mono (Ioo_subset_Ioo (by linarith) le_rfl))

theorem p210_h_cont_nonpos {n : ℕ} {ε : ℝ} (d : Fin n → ℝ)
    (σ : ℝ → Fin n → Fin n → ℂ) (hσ : ∀ k l, ContinuousOn (fun t => σ t k l) (Ioo (-ε) ε))
    (u : ℝ → Fin n → ℂ) (hu : Continuous u) (k : Fin n) (hd : d k ≤ 0) :
    ContinuousOn (p210_h d σ u k) (Ioo (-ε) ε) := by
  have h1 : ContinuousOn (fun s : ℝ => ((s ^ (-d k) : ℝ) : ℂ)) (Ioo (-ε) ε) := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact fun s _ =>
      (Real.continuousAt_rpow_const s (-d k) (Or.inr (by linarith))).continuousWithinAt
  exact h1.mul (p210_g_cont σ hσ u hu k)

theorem p210_h_int {n : ℕ} {ε : ℝ} (hε : 0 < ε) (d : Fin n → ℝ)
    (σ : ℝ → Fin n → Fin n → ℂ) (hσ : ∀ k l, ContinuousOn (fun t => σ t k l) (Ioo (-ε) ε))
    (u : ℝ → Fin n → ℂ) (hu : Continuous u) (k : Fin n) {δ t : ℝ} (hδ : δ ∈ Ioo 0 ε)
    (ht : t ∈ Ioo 0 ε) :
    IntervalIntegrable (p210_h d σ u k) MeasureTheory.volume (p210_bp d δ k) t := by
  unfold p210_bp
  split_ifs with hd
  · apply ContinuousOn.intervalIntegrable
    refine (p210_h_cont_nonpos d σ hσ u hu k hd).mono ?_
    intro s hs
    rw [Set.uIcc_of_le ht.1.le] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
  · apply ContinuousOn.intervalIntegrable
    refine (p210_h_cont_pos hε d σ hσ u hu k).mono ?_
    intro s hs
    rcases Set.mem_uIcc.mp hs with h | h
    · exact ⟨by linarith [h.1, hδ.1], by linarith [h.2, ht.2]⟩
    · exact ⟨by linarith [h.1, ht.1], by linarith [h.2, hδ.2]⟩

theorem p210_h_int2 {n : ℕ} {ε : ℝ} (hε : 0 < ε) (d : Fin n → ℝ)
    (σ : ℝ → Fin n → Fin n → ℂ) (hσ : ∀ k l, ContinuousOn (fun t => σ t k l) (Ioo (-ε) ε))
    (u : ℝ → Fin n → ℂ) (hu : Continuous u) (k : Fin n) {a t : ℝ} (ha : a ∈ Ioo 0 ε)
    (ht : t ∈ Ioo 0 ε) :
    IntervalIntegrable (p210_h d σ u k) MeasureTheory.volume a t := by
  apply ContinuousOn.intervalIntegrable
  refine (p210_h_cont_pos hε d σ hσ u hu k).mono ?_
  intro s hs
  rcases Set.mem_uIcc.mp hs with h | h
  · exact ⟨by linarith [h.1, ha.1], by linarith [h.2, ht.2]⟩
  · exact ⟨by linarith [h.1, ht.1], by linarith [h.2, ha.2]⟩

theorem p210_J_deriv {n : ℕ} {ε : ℝ} (hε : 0 < ε) (d : Fin n → ℝ)
    (σ : ℝ → Fin n → Fin n → ℂ) (hσ : ∀ k l, ContinuousOn (fun t => σ t k l) (Ioo (-ε) ε))
    (u : ℝ → Fin n → ℂ) (hu : Continuous u) (k : Fin n) {δ t : ℝ} (hδ : δ ∈ Ioo 0 ε)
    (ht : t ∈ Ioo 0 ε) :
    HasDerivAt (p210_J d σ δ u k) (p210_h d σ u k t) t := by
  have hc := p210_h_cont_pos hε d σ hσ u hu k
  exact intervalIntegral.integral_hasDerivAt_right (p210_h_int hε d σ hσ u hu k hδ ht)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hc.continuousAt (isOpen_Ioo.mem_nhds ht))

theorem p210_T_deriv {n : ℕ} {ε : ℝ} (hε : 0 < ε) (d : Fin n → ℝ)
    (σ : ℝ → Fin n → Fin n → ℂ) (hσ : ∀ k l, ContinuousOn (fun t => σ t k l) (Ioo (-ε) ε))
    (c : Fin n → ℂ) (u : ℝ → Fin n → ℂ) (hu : Continuous u) (k : Fin n) {δ t : ℝ}
    (hδ : δ ∈ Ioo 0 ε) (ht : t ∈ Ioo 0 ε) :
    HasDerivAt (fun s => p210_T d σ c δ u s k)
      (((d k * t ^ (d k - 1) : ℝ) : ℂ) * p210_J d σ δ u k t
        + ((t ^ d k : ℝ) : ℂ) * p210_h d σ u k t) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((s ^ d k : ℝ) : ℂ)) ((d k * t ^ (d k - 1) : ℝ) : ℂ) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).ofReal_comp
  have h2 := (h1.mul (p210_J_deriv hε d σ hσ u hu k hδ ht)).const_add (c k)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht.1] with s hs
  unfold p210_T
  rw [if_neg (not_le.mpr hs)]
  rfl

theorem p210_est {d δ t Γ bp : ℝ} (hb : (d ≤ 0 ∧ bp = 0) ∨ (0 < d ∧ bp = δ)) (ht : t ∈ Ioc 0 δ)
    (gg : ℝ → ℂ) (hg : ∀ s ∈ Ioc 0 δ, ‖gg s‖ ≤ Γ) :
    ‖((t ^ d : ℝ) : ℂ) * ∫ s in bp..t, ((s ^ (-d) : ℝ) : ℂ) * gg s‖ ≤ Γ * δ := by
  have hΓ : 0 ≤ Γ := le_trans (norm_nonneg _) (hg t ht)
  rw [← intervalIntegral.integral_const_mul]
  have key : ∀ s ∈ Set.uIoc bp t, ‖((t ^ d : ℝ) : ℂ) * (((s ^ (-d) : ℝ) : ℂ) * gg s)‖ ≤ Γ := by
    intro s hs
    have hs' : s ∈ Ioc 0 δ ∧ t ^ d ≤ s ^ d := by
      rcases hb with ⟨hd, hbp⟩ | ⟨hd, hbp⟩
      · rw [hbp, Set.uIoc_of_le ht.1.le] at hs
        exact ⟨⟨hs.1, hs.2.trans ht.2⟩, Real.rpow_le_rpow_of_nonpos hs.1 hs.2 hd⟩
      · rw [hbp, Set.uIoc_of_ge ht.2] at hs
        exact ⟨⟨ht.1.trans hs.1, hs.2⟩, Real.rpow_le_rpow ht.1.le hs.1.le hd.le⟩
    obtain ⟨hs1, hs2⟩ := hs'
    have hpos : 0 < s ^ d := Real.rpow_pos_of_pos hs1.1 d
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le d),
      Real.norm_of_nonneg (Real.rpow_nonneg hs1.1.le _), Real.rpow_neg hs1.1.le]
    have h1 : t ^ d * ((s ^ d)⁻¹ * ‖gg s‖) = (t ^ d / s ^ d) * ‖gg s‖ := by ring
    rw [h1]
    calc (t ^ d / s ^ d) * ‖gg s‖ ≤ 1 * Γ :=
          mul_le_mul ((div_le_one hpos).mpr hs2) (hg s hs1) (norm_nonneg _) zero_le_one
      _ = Γ := one_mul Γ
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const key
  have h3 : |t - bp| ≤ δ := by
    rcases hb with ⟨_, hbp⟩ | ⟨_, hbp⟩
    · rw [hbp, sub_zero, abs_of_pos ht.1]; exact ht.2
    · rw [hbp, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 hΓ)

theorem p210_est0 {d δ Γ : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hh : ℝ → ℂ) (gg : ℝ → ℂ)
    (hhg : ∀ s, hh s = ((s ^ (-d) : ℝ) : ℂ) * gg s)
    (hint : ∀ a b, a ∈ Ioc 0 δ → b ∈ Ioc 0 δ → IntervalIntegrable hh MeasureTheory.volume a b)
    (hg : ∀ s ∈ Ioc 0 δ, ‖gg s‖ ≤ Γ) :
    Tendsto (fun t : ℝ => ((t ^ d : ℝ) : ℂ) * ∫ s in δ..t, hh s) (𝓝[>] 0) (𝓝 0) := by
  have hΓ : 0 ≤ Γ := le_trans (norm_nonneg _) (hg δ ⟨hδ, le_rfl⟩)
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ρ hρ
  set η : ℝ := min δ (ρ / (2 * (Γ + 1))) with hη
  have hη0 : 0 < η := lt_min hδ (by positivity)
  have hηδ : η ≤ δ := min_le_left _ _
  set C : ℝ := ‖∫ s in δ..η, hh s‖ with hC
  have hC0 : 0 ≤ C := norm_nonneg _
  have ev1 : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 η := Ioo_mem_nhdsGT hη0
  have ht0 : Tendsto (fun t : ℝ => t ^ d * (C + 1)) (𝓝 0) (𝓝 0) := by
    have h1 := (Real.continuousAt_rpow_const 0 d (Or.inr hd.le)).tendsto
    rw [Real.zero_rpow hd.ne'] at h1
    have h2 := h1.mul_const (C + 1)
    rwa [zero_mul] at h2
  have ev2 : ∀ᶠ t in 𝓝[>] (0:ℝ), t ^ d * (C + 1) < ρ / 2 :=
    (ht0.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by positivity))
  filter_upwards [ev1, ev2] with t ht1 ht2
  have hsplit : ∫ s in δ..t, hh s = (∫ s in δ..η, hh s) + ∫ s in η..t, hh s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint δ η ⟨hδ, le_rfl⟩ ⟨hη0, hηδ⟩) (hint η t ⟨hη0, hηδ⟩ ⟨ht1.1, ht1.2.le.trans hηδ⟩)).symm
  rw [hsplit, mul_add]
  have hA : ‖((t ^ d : ℝ) : ℂ) * ∫ s in δ..η, hh s‖ ≤ t ^ d * (C + 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht1.1.le d)]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg ht1.1.le d)
  have hB : ‖((t ^ d : ℝ) : ℂ) * ∫ s in η..t, hh s‖ ≤ Γ * η := by
    have e : ∫ s in η..t, hh s = ∫ s in η..t, ((s ^ (-d) : ℝ) : ℂ) * gg s :=
      intervalIntegral.integral_congr fun s _ => hhg s
    rw [e]
    exact p210_est (Or.inr ⟨hd, rfl⟩) ⟨ht1.1, ht1.2.le⟩ gg
      fun s hs => hg s ⟨hs.1, hs.2.trans hηδ⟩
  have hB2 : Γ * η ≤ ρ / 2 := by
    calc Γ * η ≤ (Γ + 1) * (ρ / (2 * (Γ + 1))) :=
          mul_le_mul (by linarith) (min_le_right _ _) hη0.le (by linarith)
      _ = ρ / 2 := by field_simp
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  linarith

theorem p210_T_tendsto0 {n : ℕ} {ε : ℝ} (hε : 0 < ε) (d : Fin n → ℝ)
    (σ : ℝ → Fin n → Fin n → ℂ) (hσ : ∀ k l, ContinuousOn (fun t => σ t k l) (Ioo (-ε) ε))
    (c : Fin n → ℂ) (u : ℝ → Fin n → ℂ) (hu : Continuous u) (k : Fin n) {δ : ℝ}
    (hδ : δ ∈ Ioo 0 ε) :
    Tendsto (fun t => p210_T d σ c δ u t k) (𝓝[>] 0) (𝓝 (c k)) := by
  have hgc : ContinuousOn (p210_g σ u k) (Icc 0 δ) :=
    (p210_g_cont σ hσ u hu k).mono (fun s hs => ⟨by linarith [hs.1, hδ.1], by linarith [hs.2, hδ.2]⟩)
  obtain ⟨Γ, hΓ⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  have hΓ' : ∀ s ∈ Ioc 0 δ, ‖p210_g σ u k s‖ ≤ Γ := fun s hs => hΓ s ⟨hs.1.le, hs.2⟩
  have key : Tendsto (fun t : ℝ => ((t ^ d k : ℝ) : ℂ) * p210_J d σ δ u k t) (𝓝[>] 0) (𝓝 0) := by
    by_cases hd : d k ≤ 0
    · have hlim : Tendsto (fun t : ℝ => Γ * t) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => Γ * t) (𝓝 0) (𝓝 (Γ * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [Ioo_mem_nhdsGT hδ.1] with t ht
      have hbp : p210_bp d δ k = 0 := if_pos hd
      unfold p210_J
      rw [hbp]
      exact p210_est (Or.inl ⟨hd, rfl⟩) ⟨ht.1, le_rfl⟩ (p210_g σ u k)
        fun s hs => hΓ' s ⟨hs.1, hs.2.trans ht.2.le⟩
    · have hd' : 0 < d k := not_le.mp hd
      have hbp : p210_bp d δ k = δ := if_neg hd
      have h1 := p210_est0 hd' hδ.1 (p210_h d σ u k) (p210_g σ u k) (fun s => rfl)
        (fun a b ha hb => p210_h_int2 hε d σ hσ u hu k ⟨ha.1, lt_of_le_of_lt ha.2 hδ.2⟩
          ⟨hb.1, lt_of_le_of_lt hb.2 hδ.2⟩) hΓ'
      unfold p210_J
      rw [hbp]
      exact h1
  have h2 : Tendsto (fun t : ℝ => c k + ((t ^ d k : ℝ) : ℂ) * p210_J d σ δ u k t) (𝓝[>] 0)
      (𝓝 (c k)) := by
    have h3 := key.const_add (c k)
    rwa [add_zero] at h3
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  unfold p210_T
  rw [if_neg (not_le.mpr ht)]

theorem p210_T_contOn {n : ℕ} {ε : ℝ} (hε : 0 < ε) (d : Fin n → ℝ)
    (σ : ℝ → Fin n → Fin n → ℂ) (hσ : ∀ k l, ContinuousOn (fun t => σ t k l) (Ioo (-ε) ε))
    (c : Fin n → ℂ) (u : ℝ → Fin n → ℂ) (hu : Continuous u) {δ : ℝ} (hδ : δ ∈ Ioo 0 ε) :
    ContinuousOn (p210_T d σ c δ u) (Icc 0 δ) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · subst h0
    refine ContinuousWithinAt.mono ?_ Icc_subset_Ici_self
    rw [← continuousWithinAt_Ioi_iff_Ici]
    refine continuousWithinAt_pi.mpr fun k => ?_
    have h1 := p210_T_tendsto0 hε d σ hσ c u hu k hδ
    have h2 : p210_T d σ c δ u 0 k = c k := by unfold p210_T; rw [if_pos le_rfl]
    show Tendsto (fun t => p210_T d σ c δ u t k) (𝓝[>] 0) (𝓝 (p210_T d σ c δ u 0 k))
    rw [h2]
    exact h1
  · have ht' : t ∈ Ioo 0 ε := ⟨hpos, lt_of_le_of_lt ht.2 hδ.2⟩
    exact (continuousAt_pi.mpr fun k =>
      (p210_T_deriv hε d σ hσ c u hu k hδ ht').continuousAt).continuousWithinAt

noncomputable def p210_ext {n : ℕ} {a b : ℝ} (hab : a ≤ b) (y : C(Icc a b, Fin n → ℂ)) (t : ℝ) :
    Fin n → ℂ := y (Set.projIcc a b hab t)

theorem p210_ext_cont {n : ℕ} {a b : ℝ} (hab : a ≤ b) (y : C(Icc a b, Fin n → ℂ)) :
    Continuous (p210_ext hab y) := y.continuous.comp continuous_projIcc

theorem p210_ext_of_mem {n : ℕ} {a b : ℝ} (hab : a ≤ b) (y : C(Icc a b, Fin n → ℂ)) {t : ℝ}
    (ht : t ∈ Icc a b) : p210_ext hab y t = y ⟨t, ht⟩ := by
  unfold p210_ext
  rw [Set.projIcc_of_mem hab ht]

theorem p210_ext_norm {n : ℕ} {a b : ℝ} (hab : a ≤ b) (y : C(Icc a b, Fin n → ℂ)) (t : ℝ) :
    ‖p210_ext hab y t‖ ≤ ‖y‖ := y.norm_coe_le_norm _

theorem p210_g_sub {n : ℕ} {a b : ℝ} (hab : a ≤ b) (σ : ℝ → Fin n → Fin n → ℂ)
    (y z : C(Icc a b, Fin n → ℂ)) (k : Fin n) (s : ℝ) :
    p210_g σ (p210_ext hab y) k s - p210_g σ (p210_ext hab z) k s
      = p210_g σ (p210_ext hab (y - z)) k s := by
  unfold p210_g p210_ext
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ContinuousMap.sub_apply, Pi.sub_apply]
  ring

noncomputable def p210_F {n : ℕ} {ε : ℝ} (hε : 0 < ε) (d : Fin n → ℝ)
    (σ : ℝ → Fin n → Fin n → ℂ) (hσ : ∀ k l, ContinuousOn (fun t => σ t k l) (Ioo (-ε) ε))
    (c : Fin n → ℂ) {δ : ℝ} (hδ : δ ∈ Ioo 0 ε) (y : C(Icc (0:ℝ) δ, Fin n → ℂ)) :
    C(Icc (0:ℝ) δ, Fin n → ℂ) :=
  ⟨(Icc (0:ℝ) δ).domRestrict (p210_T d σ c δ (p210_ext hδ.1.le y)),
    continuousOn_iff_continuous_domRestrict.mp
      (p210_T_contOn hε d σ hσ c _ (p210_ext_cont _ _) hδ)⟩

theorem p210_F_apply {n : ℕ} {ε : ℝ} (hε : 0 < ε) (d : Fin n → ℝ)
    (σ : ℝ → Fin n → Fin n → ℂ) (hσ : ∀ k l, ContinuousOn (fun t => σ t k l) (Ioo (-ε) ε))
    (c : Fin n → ℂ) {δ : ℝ} (hδ : δ ∈ Ioo 0 ε) (y : C(Icc (0:ℝ) δ, Fin n → ℂ))
    (t : Icc (0:ℝ) δ) :
    p210_F hε d σ hσ c hδ y t = p210_T d σ c δ (p210_ext hδ.1.le y) t.1 := rfl

theorem p210_F_dist {n : ℕ} {ε : ℝ} (hε : 0 < ε) (d : Fin n → ℝ)
    (σ : ℝ → Fin n → Fin n → ℂ) (hσ : ∀ k l, ContinuousOn (fun t => σ t k l) (Ioo (-ε) ε))
    (c : Fin n → ℂ) {δ : ℝ} (hδ : δ ∈ Ioo 0 ε) {G : ℝ}
    (hG : ∀ s ∈ Icc 0 δ, ∀ k l, ‖σ s k l‖ ≤ G) (hG0 : 0 ≤ G)
    (y z : C(Icc (0:ℝ) δ, Fin n → ℂ)) :
    dist (p210_F hε d σ hσ c hδ y) (p210_F hε d σ hσ c hδ z) ≤ (n * G * δ) * dist y z := by
  have hr : 0 ≤ (n * G * δ) * dist y z := by
    have h1 := hδ.1
    positivity
  rw [ContinuousMap.dist_le hr]
  intro t
  rw [dist_pi_le_iff hr]
  intro k
  rw [p210_F_apply, p210_F_apply]
  obtain ⟨t, ht⟩ := t
  show dist (p210_T d σ c δ (p210_ext hδ.1.le y) t k) (p210_T d σ c δ (p210_ext hδ.1.le z) t k)
    ≤ _
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · subst h0
    unfold p210_T
    rw [if_pos le_rfl, if_pos le_rfl, dist_self]
    exact hr
  · have ht' : t ∈ Ioo 0 ε := ⟨hpos, lt_of_le_of_lt ht.2 hδ.2⟩
    have e1 : p210_J d σ δ (p210_ext hδ.1.le y) k t - p210_J d σ δ (p210_ext hδ.1.le z) k t
        = ∫ s in (p210_bp d δ k)..t,
            ((s ^ (-d k) : ℝ) : ℂ) * p210_g σ (p210_ext hδ.1.le (y - z)) k s := by
      unfold p210_J
      rw [← intervalIntegral.integral_sub
        (p210_h_int hε d σ hσ _ (p210_ext_cont _ _) k hδ ht')
        (p210_h_int hε d σ hσ _ (p210_ext_cont _ _) k hδ ht')]
      refine intervalIntegral.integral_congr fun s _ => ?_
      unfold p210_h
      rw [← mul_sub, p210_g_sub]
    have e2 : p210_T d σ c δ (p210_ext hδ.1.le y) t k - p210_T d σ c δ (p210_ext hδ.1.le z) t k
        = ((t ^ d k : ℝ) : ℂ) * ∫ s in (p210_bp d δ k)..t,
            ((s ^ (-d k) : ℝ) : ℂ) * p210_g σ (p210_ext hδ.1.le (y - z)) k s := by
      unfold p210_T
      rw [if_neg (not_le.mpr hpos), if_neg (not_le.mpr hpos), ← e1]
      ring
    rw [dist_eq_norm, e2]
    have hb : (d k ≤ 0 ∧ p210_bp d δ k = 0) ∨ (0 < d k ∧ p210_bp d δ k = δ) := by
      unfold p210_bp
      by_cases hd : d k ≤ 0
      · exact Or.inl ⟨hd, if_pos hd⟩
      · exact Or.inr ⟨not_le.mp hd, if_neg hd⟩
    have h3 := p210_est hb ⟨hpos, ht.2⟩ (p210_g σ (p210_ext hδ.1.le (y - z)) k)
      (Γ := n * G * dist y z) (fun s hs => by
        rw [dist_eq_norm]
        exact p210_g_bound σ _ k s (fun l => hG s ⟨hs.1.le, hs.2⟩ k l) (p210_ext_norm _ _ _))
    calc _ ≤ n * G * dist y z * δ := h3
      _ = n * G * δ * dist y z := by ring

theorem p210_sing {n : ℕ} {ε : ℝ} (hε : 0 < ε) (d : Fin n → ℝ) (σ : ℝ → Fin n → Fin n → ℂ)
    (hσ : ∀ k l, ContinuousOn (fun t => σ t k l) (Ioo (-ε) ε)) (c : Fin n → ℂ)
    (hc : ∀ k, d k ≠ 0 → c k = 0) :
    ∃ δ, 0 < δ ∧ δ < ε ∧ ∃ y : ℝ → Fin n → ℂ, Tendsto y (𝓝[>] 0) (𝓝 c) ∧
      ∀ t ∈ Ioo 0 δ, ∀ k, HasDerivAt (fun s => y s k)
        (((d k / t : ℝ) : ℂ) * y t k + ∑ l, σ t k l * y t l) t := by
  have hsub : Icc 0 (ε / 2) ⊆ Ioo (-ε) ε := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hσc : ContinuousOn (fun t => σ t) (Icc 0 (ε / 2)) :=
    continuousOn_pi.mpr fun k => continuousOn_pi.mpr fun l => (hσ k l).mono hsub
  obtain ⟨G0, hG0⟩ := isCompact_Icc.exists_bound_of_continuousOn hσc
  have hGnn : 0 ≤ |G0| := abs_nonneg _
  have hG : ∀ s ∈ Icc 0 (ε / 2), ∀ k l, ‖σ s k l‖ ≤ |G0| := fun s hs k l =>
    ((norm_le_pi_norm (σ s k) l).trans ((norm_le_pi_norm (σ s) k).trans (hG0 s hs))).trans
      (le_abs_self _)
  have hΛ : 0 < 2 * ((n:ℝ) * |G0| + 1) := by positivity
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (ε / 2) (1 / (2 * ((n:ℝ) * |G0| + 1))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min (by linarith) (by positivity)
  have hδ1 : δ ≤ ε / 2 := by rw [hδdef]; exact min_le_left _ _
  have hδ2 : δ ≤ 1 / (2 * ((n:ℝ) * |G0| + 1)) := by rw [hδdef]; exact min_le_right _ _
  have hδ : δ ∈ Ioo 0 ε := ⟨hδ0, by linarith⟩
  have hcontr : (n:ℝ) * |G0| * δ ≤ 1 / 2 := by
    calc (n:ℝ) * |G0| * δ ≤ ((n:ℝ) * |G0| + 1) * (1 / (2 * ((n:ℝ) * |G0| + 1))) :=
          mul_le_mul (by linarith) hδ2 hδ0.le (by positivity)
      _ = 1 / 2 := by field_simp
  have hGδ : ∀ s ∈ Icc 0 δ, ∀ k l, ‖σ s k l‖ ≤ |G0| := fun s hs =>
    hG s ⟨hs.1, hs.2.trans hδ1⟩
  have hF : ContractingWith (1 / 2 : NNReal) (p210_F hε d σ hσ c hδ) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
    have h1 := p210_F_dist hε d σ hσ c hδ hGδ hGnn y z
    have h2 : (((1 / 2 : NNReal) : ℝ)) = 1 / 2 := by
      rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [h2]
    exact h1.trans (mul_le_mul_of_nonneg_right hcontr dist_nonneg)
  obtain ⟨y, hy⟩ : ∃ y, p210_F hε d σ hσ c hδ y = y := ⟨_, hF.fixedPoint_isFixedPt⟩
  have hucont : Continuous (p210_ext hδ0.le y) := p210_ext_cont _ _
  have hfix : ∀ t ∈ Icc 0 δ, p210_ext hδ0.le y t = p210_T d σ c δ (p210_ext hδ0.le y) t := by
    intro t ht
    have h1 := congrArg (fun f : C(Icc (0:ℝ) δ, Fin n → ℂ) => f ⟨t, ht⟩) hy
    exact (p210_ext_of_mem hδ0.le y ht).trans h1.symm
  refine ⟨δ, hδ0, hδ.2, p210_ext hδ0.le y, ?_, ?_⟩
  · have h0 : p210_ext hδ0.le y 0 = c := by
      rw [hfix 0 ⟨le_rfl, hδ0.le⟩]
      funext k
      unfold p210_T
      rw [if_pos le_rfl]
    have h1 := (hucont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [h0] at h1
  · intro t ht k
    have ht' : t ∈ Ioo 0 ε := ⟨ht.1, ht.2.trans hδ.2⟩
    have hd := p210_T_deriv hε d σ hσ c (p210_ext hδ0.le y) hucont k hδ ht'
    have hev : (fun s => p210_ext hδ0.le y s k)
        =ᶠ[𝓝 t] (fun s => p210_T d σ c δ (p210_ext hδ0.le y) s k) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact congrFun (hfix s ⟨hs.1.le, hs.2.le⟩) k
    have hd2 := hd.congr_of_eventuallyEq hev
    have hT : p210_ext hδ0.le y t k
        = c k + ((t ^ d k : ℝ) : ℂ) * p210_J d σ δ (p210_ext hδ0.le y) k t := by
      have h1 := congrFun (hfix t ⟨ht.1.le, ht.2.le⟩) k
      rw [h1]
      unfold p210_T
      rw [if_neg (not_le.mpr ht.1)]
    have hck : ((d k / t : ℝ) : ℂ) * c k = 0 := by
      by_cases h0 : d k = 0
      · rw [h0, zero_div, Complex.ofReal_zero, zero_mul]
      · rw [hc k h0, mul_zero]
    have hpow : ((d k * t ^ (d k - 1) : ℝ) : ℂ) = ((d k / t : ℝ) : ℂ) * ((t ^ d k : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.rpow_sub_one ht.1.ne']
      congr 1
      ring
    have hone : ((t ^ d k : ℝ) : ℂ) * ((t ^ (-d k) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero,
        Complex.ofReal_one]
    have hh : p210_h d σ (p210_ext hδ0.le y) k t
        = ((t ^ (-d k) : ℝ) : ℂ) * ∑ l, σ t k l * p210_ext hδ0.le y t l := rfl
    have hval : ((d k / t : ℝ) : ℂ) * p210_ext hδ0.le y t k
          + ∑ l, σ t k l * p210_ext hδ0.le y t l
        = ((d k * t ^ (d k - 1) : ℝ) : ℂ) * p210_J d σ δ (p210_ext hδ0.le y) k t
          + ((t ^ d k : ℝ) : ℂ) * p210_h d σ (p210_ext hδ0.le y) k t := by
      rw [hpow, hh]
      generalize (∑ l, σ t k l * p210_ext hδ0.le y t l) = gsum
      rw [hT]
      linear_combination hck - gsum * hone
    rw [hval]
    exact hd2

noncomputable def p210_R {n : ℕ} (m : ℝ → Fin n → Fin n → ℂ) (K a : ℝ) (u : ℝ → Fin n → ℂ)
    (k : Fin n) (t : ℝ) : ℂ :=
  ∫ s in a..t, ((Real.exp (K * (s - a)) : ℝ) : ℂ) * p210_g m u k s

noncomputable def p210_W {n : ℕ} (m : ℝ → Fin n → Fin n → ℂ) (K a : ℝ) (c0 : Fin n → ℂ)
    (u : ℝ → Fin n → ℂ) (t : ℝ) (k : Fin n) : ℂ :=
  ((Real.exp (-(K * (t - a))) : ℝ) : ℂ) * (c0 k + p210_R m K a u k t)

theorem p210_rint_cont {n : ℕ} {α β : ℝ} (m : ℝ → Fin n → Fin n → ℂ)
    (hm : ∀ k l, ContinuousOn (fun t => m t k l) (Ioo α β)) (K a : ℝ)
    (u : ℝ → Fin n → ℂ) (hu : Continuous u) (k : Fin n) :
    ContinuousOn (fun s => ((Real.exp (K * (s - a)) : ℝ) : ℂ) * p210_g m u k s) (Ioo α β) := by
  have h1 : Continuous (fun s : ℝ => ((Real.exp (K * (s - a)) : ℝ) : ℂ)) := by fun_prop
  exact h1.continuousOn.mul (p210_g_cont m hm u hu k)

theorem p210_R_deriv {n : ℕ} {α β : ℝ} (m : ℝ → Fin n → Fin n → ℂ)
    (hm : ∀ k l, ContinuousOn (fun t => m t k l) (Ioo α β)) (K : ℝ) {a : ℝ} (ha : a ∈ Ioo α β)
    (u : ℝ → Fin n → ℂ) (hu : Continuous u) (k : Fin n) {t : ℝ} (ht : t ∈ Ioo α β) :
    HasDerivAt (p210_R m K a u k) (((Real.exp (K * (t - a)) : ℝ) : ℂ) * p210_g m u k t) t := by
  have hc := p210_rint_cont m hm K a u hu k
  have hint : IntervalIntegrable
      (fun s => ((Real.exp (K * (s - a)) : ℝ) : ℂ) * p210_g m u k s) MeasureTheory.volume a t :=
    (hc.mono (Set.ordConnected_Ioo.uIcc_subset ha ht)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hc.continuousAt (isOpen_Ioo.mem_nhds ht))

theorem p210_R_int {n : ℕ} {α β : ℝ} (m : ℝ → Fin n → Fin n → ℂ)
    (hm : ∀ k l, ContinuousOn (fun t => m t k l) (Ioo α β)) (K : ℝ) {a : ℝ} (ha : a ∈ Ioo α β)
    (u : ℝ → Fin n → ℂ) (hu : Continuous u) (k : Fin n) {t : ℝ} (ht : t ∈ Ioo α β) :
    IntervalIntegrable
      (fun s => ((Real.exp (K * (s - a)) : ℝ) : ℂ) * p210_g m u k s) MeasureTheory.volume a t :=
  ((p210_rint_cont m hm K a u hu k).mono
    (Set.ordConnected_Ioo.uIcc_subset ha ht)).intervalIntegrable

theorem p210_W_contOn {n : ℕ} {a b α β : ℝ} (hα : α < a) (hab : a ≤ b) (hβ : b < β)
    (m : ℝ → Fin n → Fin n → ℂ) (hm : ∀ k l, ContinuousOn (fun t => m t k l) (Ioo α β))
    (K : ℝ) (c0 : Fin n → ℂ) (u : ℝ → Fin n → ℂ) (hu : Continuous u) :
    ContinuousOn (p210_W m K a c0 u) (Icc a b) := by
  intro t ht
  have ha : a ∈ Ioo α β := ⟨hα, lt_of_le_of_lt hab hβ⟩
  have ht' : t ∈ Ioo α β := ⟨lt_of_lt_of_le hα ht.1, lt_of_le_of_lt ht.2 hβ⟩
  refine (continuousAt_pi.mpr fun k => ?_).continuousWithinAt
  have h1 : Continuous (fun s : ℝ => ((Real.exp (-(K * (s - a))) : ℝ) : ℂ)) := by fun_prop
  exact h1.continuousAt.mul
    (continuousAt_const.add (p210_R_deriv m hm K ha u hu k ht').continuousAt)

theorem p210_expest {a t K Γ : ℝ} (hat : a ≤ t) (hK : 0 < K) (hΓ : 0 ≤ Γ) (gg : ℝ → ℂ)
    (hg : ∀ s ∈ Ioc a t, ‖gg s‖ ≤ Γ) :
    ‖((Real.exp (-(K * (t - a))) : ℝ) : ℂ)
      * ∫ s in a..t, ((Real.exp (K * (s - a)) : ℝ) : ℂ) * gg s‖ ≤ Γ / K := by
  have hcont : Continuous (fun s : ℝ => Γ * Real.exp (K * (s - a))) := by fun_prop
  have h1 : ‖∫ s in a..t, ((Real.exp (K * (s - a)) : ℝ) : ℂ) * gg s‖
      ≤ ∫ s in a..t, Γ * Real.exp (K * (s - a)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hat
      (Filter.Eventually.of_forall fun s hs => ?_) (hcont.intervalIntegrable _ _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hg s hs) (Real.exp_pos _).le
  have h2 : ∫ s in a..t, Γ * Real.exp (K * (s - a))
      = Γ * Real.exp (K * (t - a)) / K - Γ / K := by
    have hd : ∀ s ∈ Set.uIcc a t, HasDerivAt (fun s : ℝ => Γ * Real.exp (K * (s - a)) / K)
        (Γ * Real.exp (K * (s - a))) s := by
      intro s _
      have h3 : HasDerivAt (fun s : ℝ => K * (s - a)) K s := by
        have h4 := ((hasDerivAt_id' s).sub_const a).const_mul K
        rwa [mul_one] at h4
      have h5 := (h3.exp.const_mul Γ).div_const K
      have h6 : Γ * (Real.exp (K * (s - a)) * K) / K = Γ * Real.exp (K * (s - a)) := by
        field_simp
      rw [h6] at h5
      exact h5
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  have he : Real.exp (-(K * (t - a))) * Real.exp (K * (t - a)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hepos : 0 < Real.exp (-(K * (t - a))) := Real.exp_pos _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hepos.le]
  calc Real.exp (-(K * (t - a))) * ‖∫ s in a..t, ((Real.exp (K * (s - a)) : ℝ) : ℂ) * gg s‖
      ≤ Real.exp (-(K * (t - a))) * (Γ * Real.exp (K * (t - a)) / K - Γ / K) :=
        mul_le_mul_of_nonneg_left (h1.trans h2.le) hepos.le
    _ = Γ / K * (Real.exp (-(K * (t - a))) * Real.exp (K * (t - a)))
          - Real.exp (-(K * (t - a))) * (Γ / K) := by ring
    _ ≤ Γ / K := by
        rw [he, mul_one]
        have h7 : 0 ≤ Real.exp (-(K * (t - a))) * (Γ / K) := by positivity
        linarith

noncomputable def p210_Phi {n : ℕ} {a b α β : ℝ} (hα : α < a) (hab : a ≤ b) (hβ : b < β)
    (m : ℝ → Fin n → Fin n → ℂ) (hm : ∀ k l, ContinuousOn (fun t => m t k l) (Ioo α β))
    (K : ℝ) (c0 : Fin n → ℂ) (y : C(Icc a b, Fin n → ℂ)) : C(Icc a b, Fin n → ℂ) :=
  ⟨(Icc a b).domRestrict (p210_W m K a c0 (p210_ext hab y)),
    continuousOn_iff_continuous_domRestrict.mp
      (p210_W_contOn hα hab hβ m hm K c0 _ (p210_ext_cont _ _))⟩

theorem p210_Phi_apply {n : ℕ} {a b α β : ℝ} (hα : α < a) (hab : a ≤ b) (hβ : b < β)
    (m : ℝ → Fin n → Fin n → ℂ) (hm : ∀ k l, ContinuousOn (fun t => m t k l) (Ioo α β))
    (K : ℝ) (c0 : Fin n → ℂ) (y : C(Icc a b, Fin n → ℂ)) (t : Icc a b) :
    p210_Phi hα hab hβ m hm K c0 y t = p210_W m K a c0 (p210_ext hab y) t.1 := rfl

theorem p210_Phi_dist {n : ℕ} {a b α β : ℝ} (hα : α < a) (hab : a ≤ b) (hβ : b < β)
    (m : ℝ → Fin n → Fin n → ℂ) (hm : ∀ k l, ContinuousOn (fun t => m t k l) (Ioo α β))
    {K : ℝ} (hK : 0 < K) (c0 : Fin n → ℂ) {G : ℝ}
    (hG : ∀ s ∈ Icc a b, ∀ k l, ‖m s k l‖ ≤ G) (hG0 : 0 ≤ G)
    (y z : C(Icc a b, Fin n → ℂ)) :
    dist (p210_Phi hα hab hβ m hm K c0 y) (p210_Phi hα hab hβ m hm K c0 z)
      ≤ (n * G / K) * dist y z := by
  have hr : 0 ≤ (n * G / K) * dist y z := by positivity
  have ha : a ∈ Ioo α β := ⟨hα, lt_of_le_of_lt hab hβ⟩
  rw [ContinuousMap.dist_le hr]
  intro t
  rw [dist_pi_le_iff hr]
  intro k
  rw [p210_Phi_apply, p210_Phi_apply]
  obtain ⟨t, ht⟩ := t
  have ht' : t ∈ Ioo α β := ⟨lt_of_lt_of_le hα ht.1, lt_of_le_of_lt ht.2 hβ⟩
  show dist (p210_W m K a c0 (p210_ext hab y) t k) (p210_W m K a c0 (p210_ext hab z) t k) ≤ _
  have e1 : p210_R m K a (p210_ext hab y) k t - p210_R m K a (p210_ext hab z) k t
      = ∫ s in a..t, ((Real.exp (K * (s - a)) : ℝ) : ℂ) * p210_g m (p210_ext hab (y - z)) k s := by
    unfold p210_R
    rw [← intervalIntegral.integral_sub
      (p210_R_int m hm K ha _ (p210_ext_cont _ _) k ht')
      (p210_R_int m hm K ha _ (p210_ext_cont _ _) k ht')]
    refine intervalIntegral.integral_congr fun s _ => ?_
    show _ * _ - _ * _ = _
    rw [← mul_sub, p210_g_sub]
  have e2 : p210_W m K a c0 (p210_ext hab y) t k - p210_W m K a c0 (p210_ext hab z) t k
      = ((Real.exp (-(K * (t - a))) : ℝ) : ℂ) * ∫ s in a..t,
          ((Real.exp (K * (s - a)) : ℝ) : ℂ) * p210_g m (p210_ext hab (y - z)) k s := by
    unfold p210_W
    rw [← e1]
    ring
  rw [dist_eq_norm, e2]
  have h3 := p210_expest ht.1 hK (Γ := n * G * dist y z) (by positivity)
    (p210_g m (p210_ext hab (y - z)) k) (fun s hs => by
      rw [dist_eq_norm]
      exact p210_g_bound m _ k s (fun l => hG s ⟨hs.1.le, hs.2.trans ht.2⟩ k l)
        (p210_ext_norm _ _ _))
  calc _ ≤ n * G * dist y z / K := h3
    _ = n * G / K * dist y z := by ring

theorem p210_reg {n : ℕ} {a b α β : ℝ} (hα : α < a) (hab : a ≤ b) (hβ : b < β)
    (m : ℝ → Fin n → Fin n → ℂ) (hm : ∀ k l, ContinuousOn (fun t => m t k l) (Ioo α β))
    (c0 : Fin n → ℂ) :
    ∃ c : ℝ → Fin n → ℂ, c a = c0 ∧
      ∀ t ∈ Icc a b, ∀ k, HasDerivAt (fun s => c s k) (∑ l, m t k l * c t l) t := by
  have hsub : Icc a b ⊆ Ioo α β := fun s hs =>
    ⟨lt_of_lt_of_le hα hs.1, lt_of_le_of_lt hs.2 hβ⟩
  have ha : a ∈ Ioo α β := hsub ⟨le_rfl, hab⟩
  have hmc : ContinuousOn (fun t => m t) (Icc a b) :=
    continuousOn_pi.mpr fun k => continuousOn_pi.mpr fun l => (hm k l).mono hsub
  obtain ⟨G0, hG0⟩ := isCompact_Icc.exists_bound_of_continuousOn hmc
  have hGnn : 0 ≤ |G0| := abs_nonneg _
  have hG : ∀ s ∈ Icc a b, ∀ k l, ‖m s k l‖ ≤ |G0| := fun s hs k l =>
    ((norm_le_pi_norm (m s k) l).trans ((norm_le_pi_norm (m s) k).trans (hG0 s hs))).trans
      (le_abs_self _)
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 2 * ((n:ℝ) * |G0|) + 1 := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hKdef]; positivity
  have hcontr : (n:ℝ) * |G0| / K ≤ 1 / 2 := by
    rw [div_le_iff₀ hK, hKdef]
    have h1 : 0 ≤ (n:ℝ) * |G0| := by positivity
    linarith
  have hF : ContractingWith (1 / 2 : NNReal) (p210_Phi hα hab hβ m hm K c0) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
    have h1 := p210_Phi_dist hα hab hβ m hm hK c0 hG hGnn y z
    have h2 : (((1 / 2 : NNReal) : ℝ)) = 1 / 2 := by
      rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [h2]
    exact h1.trans (mul_le_mul_of_nonneg_right hcontr dist_nonneg)
  obtain ⟨y, hy⟩ : ∃ y, p210_Phi hα hab hβ m hm K c0 y = y := ⟨_, hF.fixedPoint_isFixedPt⟩
  have hucont : Continuous (p210_ext hab y) := p210_ext_cont _ _
  have hfix : ∀ t ∈ Icc a b, ∀ k, p210_ext hab y t k
      = ((Real.exp (-(K * (t - a))) : ℝ) : ℂ) * (c0 k + p210_R m K a (p210_ext hab y) k t) := by
    intro t ht k
    have h1 := congrArg (fun f : C(Icc a b, Fin n → ℂ) => f ⟨t, ht⟩) hy
    exact congrFun ((p210_ext_of_mem hab y ht).trans h1.symm) k
  have hc : ∀ t ∈ Icc a b, ∀ k, c0 k + p210_R m K a (p210_ext hab y) k t
      = ((Real.exp (K * (t - a)) : ℝ) : ℂ) * p210_ext hab y t k := by
    intro t ht k
    have he : ((Real.exp (K * (t - a)) : ℝ) : ℂ) * ((Real.exp (-(K * (t - a))) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    rw [hfix t ht k, ← mul_assoc, he, one_mul]
  refine ⟨fun t k => c0 k + p210_R m K a (p210_ext hab y) k t, ?_, ?_⟩
  · funext k
    show c0 k + p210_R m K a (p210_ext hab y) k a = c0 k
    unfold p210_R
    rw [intervalIntegral.integral_same, add_zero]
  · intro t ht k
    have hd := (p210_R_deriv m hm K ha (p210_ext hab y) hucont k (hsub ht)).const_add (c0 k)
    have hval : ∑ l, m t k l * (c0 l + p210_R m K a (p210_ext hab y) l t)
        = ((Real.exp (K * (t - a)) : ℝ) : ℂ) * p210_g m (p210_ext hab y) k t := by
      show _ = _ * ∑ l, m t k l * p210_ext hab y t l
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hc t ht l]
      ring
    show HasDerivAt (fun s => c0 k + p210_R m K a (p210_ext hab y) k s)
      (∑ l, m t k l * (c0 l + p210_R m K a (p210_ext hab y) l t)) t
    rw [hval]
    exact hd

theorem p210_uniq {n : ℕ} {a b α β t0 : ℝ} (hα : α < a) (hβ : b < β)
    (m : ℝ → Fin n → Fin n → ℂ) (hm : ∀ k l, ContinuousOn (fun t => m t k l) (Ioo α β))
    (c1 c2 : ℝ → Fin n → ℂ)
    (h1 : ∀ t ∈ Icc a b, ∀ k, HasDerivAt (fun s => c1 s k) (∑ l, m t k l * c1 t l) t)
    (h2 : ∀ t ∈ Icc a b, ∀ k, HasDerivAt (fun s => c2 s k) (∑ l, m t k l * c2 t l) t)
    (ht0 : t0 ∈ Icc a b) (h0 : c1 t0 = c2 t0) : ∀ t ∈ Icc a b, c1 t = c2 t := by
  have hsub : Icc a b ⊆ Ioo α β := fun s hs =>
    ⟨lt_of_lt_of_le hα hs.1, lt_of_le_of_lt hs.2 hβ⟩
  have hmc : ContinuousOn (fun t => m t) (Icc a b) :=
    continuousOn_pi.mpr fun k => continuousOn_pi.mpr fun l => (hm k l).mono hsub
  obtain ⟨G0, hG0⟩ := isCompact_Icc.exists_bound_of_continuousOn hmc
  have hG : ∀ s ∈ Icc a b, ∀ k l, ‖m s k l‖ ≤ |G0| := fun s hs k l =>
    ((norm_le_pi_norm (m s k) l).trans ((norm_le_pi_norm (m s) k).trans (hG0 s hs))).trans
      (le_abs_self _)
  have hKnn : 0 ≤ (n:ℝ) * |G0| := by positivity
  obtain ⟨v, hvdef⟩ : ∃ v : ℝ → (Fin n → ℂ) → (Fin n → ℂ),
      v = fun t x k => ∑ l, m t k l * x l := ⟨_, rfl⟩
  have hv : ∀ t ∈ Icc a b, LipschitzOnWith ⟨(n:ℝ) * |G0|, hKnn⟩ (v t) Set.univ := by
    intro t ht
    refine (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith
    have hr : 0 ≤ (n:ℝ) * |G0| * dist x y := by positivity
    show dist (v t x) (v t y) ≤ (n:ℝ) * |G0| * dist x y
    rw [dist_pi_le_iff hr]
    intro k
    have e : v t x k - v t y k = p210_g m (fun _ => x - y) k t := by
      rw [hvdef]
      show ∑ l, m t k l * x l - ∑ l, m t k l * y l = ∑ l, m t k l * (x - y) l
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Pi.sub_apply]
      ring
    rw [dist_eq_norm, e]
    exact p210_g_bound m _ k t (fun l => hG t ht k l) (by rw [dist_eq_norm])
  have hd1 : ∀ t ∈ Icc a b, HasDerivAt c1 (v t (c1 t)) t := fun t ht => by
    rw [hvdef]; exact hasDerivAt_pi.mpr (h1 t ht)
  have hd2 : ∀ t ∈ Icc a b, HasDerivAt c2 (v t (c2 t)) t := fun t ht => by
    rw [hvdef]; exact hasDerivAt_pi.mpr (h2 t ht)
  intro t ht
  rcases le_total t t0 with hle | hle
  · have hss : Icc t t0 ⊆ Icc a b := Icc_subset_Icc ht.1 ht0.2
    have hss' : Ioc t t0 ⊆ Icc a b := Ioc_subset_Icc_self.trans hss
    exact ODE_solution_unique_of_mem_Icc_left (s := fun _ => Set.univ)
      (fun s hs => hv s (hss' hs))
      (fun s hs => (hd1 s (hss hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hd1 s (hss' hs)).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
      (fun s hs => (hd2 s (hss hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hd2 s (hss' hs)).hasDerivWithinAt) (fun _ _ => Set.mem_univ _) h0
      ⟨le_rfl, hle⟩
  · have hss : Icc t0 t ⊆ Icc a b := Icc_subset_Icc ht0.1 ht.2
    have hss' : Ico t0 t ⊆ Icc a b := Ico_subset_Icc_self.trans hss
    exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => Set.univ)
      (fun s hs => hv s (hss' hs))
      (fun s hs => (hd1 s (hss hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hd1 s (hss' hs)).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
      (fun s hs => (hd2 s (hss hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hd2 s (hss' hs)).hasDerivWithinAt) (fun _ _ => Set.mem_univ _) h0
      ⟨hle, le_rfl⟩

noncomputable def p210_m {n : ℕ} (μ : Fin n → ℝ) (σ : ℝ → Fin n → Fin n → ℂ) (t : ℝ)
    (k l : Fin n) : ℂ := (if k = l then ((μ k / t : ℝ) : ℂ) else 0) + σ t k l

theorem p210_m_cont {n : ℕ} {ε : ℝ} (hε : 0 < ε) (μ : Fin n → ℝ) (σ : ℝ → Fin n → Fin n → ℂ)
    (hσ : ∀ k l, ContinuousOn (fun t => σ t k l) (Ioo (-ε) ε)) (k l : Fin n) :
    ContinuousOn (fun t => p210_m μ σ t k l) (Ioo 0 ε) := by
  unfold p210_m
  refine ContinuousOn.add ?_ ((hσ k l).mono (Ioo_subset_Ioo (by linarith) le_rfl))
  by_cases h : k = l
  · simp only [if_pos h]
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact continuousOn_const.div continuousOn_id fun t ht => ht.1.ne'
  · simp only [if_neg h]
    exact continuousOn_const

theorem p210_m_sum {n : ℕ} (μ : Fin n → ℝ) (σ : ℝ → Fin n → Fin n → ℂ) (t : ℝ) (k : Fin n)
    (x : Fin n → ℂ) :
    ∑ l, p210_m μ σ t k l * x l = ((μ k / t : ℝ) : ℂ) * x k + ∑ l, σ t k l * x l := by
  unfold p210_m
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

noncomputable def p210_cl {n : ℕ} (e : ℝ) (y : ℝ → Fin n → ℂ) (t : ℝ) (k : Fin n) : ℂ :=
  ((t ^ e : ℝ) : ℂ) * y t k

theorem p210_cl_deriv {n : ℕ} (μ : Fin n → ℝ) (σ : ℝ → Fin n → Fin n → ℂ) (j : Fin n)
    (y : ℝ → Fin n → ℂ) {t : ℝ} (ht : 0 < t)
    (hy : ∀ k, HasDerivAt (fun s => y s k)
      ((((μ k - μ j) / t : ℝ) : ℂ) * y t k + ∑ l, σ t k l * y t l) t) (k : Fin n) :
    HasDerivAt (fun s => p210_cl (μ j) y s k) (∑ l, p210_m μ σ t k l * p210_cl (μ j) y t l) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((s ^ μ j : ℝ) : ℂ)) ((μ j * t ^ (μ j - 1) : ℝ) : ℂ) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).ofReal_comp
  have h2 := h1.mul (hy k)
  have hpow : ((μ j * t ^ (μ j - 1) : ℝ) : ℂ) = ((μ j / t : ℝ) : ℂ) * ((t ^ μ j : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.rpow_sub_one ht.ne']
    congr 1
    ring
  have hsum : ∑ l, σ t k l * p210_cl (μ j) y t l
      = ((t ^ μ j : ℝ) : ℂ) * ∑ l, σ t k l * y t l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold p210_cl
    ring
  have hsplit : (((μ k - μ j) / t : ℝ) : ℂ) = ((μ k / t : ℝ) : ℂ) - ((μ j / t : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub]
    congr 1
    ring
  have hval : ∑ l, p210_m μ σ t k l * p210_cl (μ j) y t l
      = ((μ j * t ^ (μ j - 1) : ℝ) : ℂ) * y t k + ((t ^ μ j : ℝ) : ℂ)
          * ((((μ k - μ j) / t : ℝ) : ℂ) * y t k + ∑ l, σ t k l * y t l) := by
    rw [p210_m_sum, hsum, hpow, hsplit]
    unfold p210_cl
    ring
  rw [hval]
  exact h2

theorem p210_global {n : ℕ} {ε : ℝ} (hε : 0 < ε) (μ : Fin n → ℝ) (σ : ℝ → Fin n → Fin n → ℂ)
    (hσ : ∀ k l, ContinuousOn (fun t => σ t k l) (Ioo (-ε) ε)) (j : Fin n) :
    ∃ c : ℝ → Fin n → ℂ,
      (∀ t ∈ Ioo 0 ε, ∀ k, HasDerivAt (fun s => c s k) (∑ l, p210_m μ σ t k l * c t l) t) ∧
      Tendsto (fun t : ℝ => ((t ^ (-μ j) : ℝ) : ℂ) • c t) (𝓝[>] 0) (𝓝 (Pi.single j 1)) := by
  have hcs : ∀ k, μ k - μ j ≠ 0 → (Pi.single j (1:ℂ) : Fin n → ℂ) k = 0 := by
    intro k hk
    have hkj : k ≠ j := fun h => hk (by rw [h, sub_self])
    exact Pi.single_eq_of_ne hkj 1
  obtain ⟨δ, hδ0, hδε, y, hylim, hyd⟩ :=
    p210_sing hε (fun k => μ k - μ j) σ hσ (Pi.single j 1) hcs
  have hm := p210_m_cont hε μ σ hσ
  obtain ⟨t0, ht0def⟩ : ∃ t0 : ℝ, t0 = δ / 2 := ⟨_, rfl⟩
  have ht0 : 0 < t0 := by rw [ht0def]; linarith
  have ht0δ : t0 < δ := by rw [ht0def]; linarith
  have hcl : ∀ t ∈ Ioo 0 δ, ∀ k, HasDerivAt (fun s => p210_cl (μ j) y s k)
      (∑ l, p210_m μ σ t k l * p210_cl (μ j) y t l) t :=
    fun t ht k => p210_cl_deriv μ σ j y ht.1 (hyd t ht) k
  have H : ∀ b : ℝ, ∃ c : ℝ → Fin n → ℂ, b ∈ Ico t0 ε → (c t0 = p210_cl (μ j) y t0 ∧
      ∀ t ∈ Icc t0 b, ∀ k, HasDerivAt (fun s => c s k) (∑ l, p210_m μ σ t k l * c t l) t) := by
    intro b
    by_cases hb : b ∈ Ico t0 ε
    · obtain ⟨c, hc1, hc2⟩ := p210_reg ht0 hb.1 hb.2 (p210_m μ σ) hm (p210_cl (μ j) y t0)
      exact ⟨c, fun _ => ⟨hc1, hc2⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hb⟩
  choose Z hZ using H
  have hi : ∀ b ∈ Ico t0 ε, ∀ t ∈ Icc t0 b, t < δ → Z b t = p210_cl (μ j) y t := by
    intro b hb t ht htδ
    exact p210_uniq (a := t0) (b := t) (α := 0) (β := ε) ht0 (lt_of_le_of_lt ht.2 hb.2)
      (p210_m μ σ) hm (Z b) (p210_cl (μ j) y)
      (fun s hs => (hZ b hb).2 s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs => hcl s ⟨lt_of_lt_of_le ht0 hs.1, lt_of_le_of_lt hs.2 htδ⟩)
      ⟨le_rfl, ht.1⟩ (hZ b hb).1 t ⟨ht.1, le_rfl⟩
  have hii : ∀ b ∈ Ico t0 ε, ∀ b' ∈ Ico t0 ε, ∀ t ∈ Icc t0 b, t ≤ b' → Z b t = Z b' t := by
    intro b hb b' hb' t ht htb'
    exact p210_uniq (a := t0) (b := t) (α := 0) (β := ε) ht0 (lt_of_le_of_lt ht.2 hb.2)
      (p210_m μ σ) hm (Z b) (Z b')
      (fun s hs => (hZ b hb).2 s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs => (hZ b' hb').2 s ⟨hs.1, hs.2.trans htb'⟩)
      ⟨le_rfl, ht.1⟩ ((hZ b hb).1.trans (hZ b' hb').1.symm) t ⟨ht.1, le_rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ → Fin n → ℂ,
      c = fun t => if t ≤ t0 then p210_cl (μ j) y t else Z ((t + ε) / 2) t := ⟨_, rfl⟩
  have hc_small : ∀ t ∈ Ioo 0 δ, c t = p210_cl (μ j) y t := by
    intro t ht
    rw [hcdef]
    by_cases h : t ≤ t0
    · simp only [if_pos h]
    · simp only [if_neg h]
      have htε : t < ε := ht.2.trans hδε
      exact hi _ ⟨by linarith [not_le.mp h], by linarith⟩ t ⟨(not_le.mp h).le, by linarith⟩ ht.2
  have hc_big : ∀ t, t0 < t → t < ε → ∀ b ∈ Ico t0 ε, t ≤ b → c t = Z b t := by
    intro t h1 h2 b hb htb
    rw [hcdef]
    simp only [if_neg (not_le.mpr h1)]
    exact hii _ ⟨by linarith, by linarith⟩ b hb t ⟨h1.le, by linarith⟩ htb
  refine ⟨c, ?_, ?_⟩
  · intro t ht k
    by_cases htδ : t < δ
    · have hev : (fun s => c s k) =ᶠ[𝓝 t] (fun s => p210_cl (μ j) y s k) := by
        filter_upwards [Ioo_mem_nhds ht.1 htδ] with s hs
        rw [hc_small s hs]
      rw [hc_small t ⟨ht.1, htδ⟩]
      exact (hcl t ⟨ht.1, htδ⟩ k).congr_of_eventuallyEq hev
    · have ht0t : t0 < t := lt_of_lt_of_le ht0δ (not_lt.mp htδ)
      obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = (t + ε) / 2 := ⟨_, rfl⟩
      have hb : b ∈ Ico t0 ε := by
        rw [hbdef]
        exact ⟨by linarith [ht.2], by linarith [ht.2]⟩
      have htb : t < b := by rw [hbdef]; linarith [ht.2]
      have hev : (fun s => c s k) =ᶠ[𝓝 t] (fun s => Z b s k) := by
        filter_upwards [Ioo_mem_nhds ht0t htb] with s hs
        rw [hc_big s hs.1 (hs.2.trans hb.2) b hb hs.2.le]
      rw [hc_big t ht0t ht.2 b hb htb.le]
      exact ((hZ b hb).2 t ⟨ht0t.le, htb.le⟩ k).congr_of_eventuallyEq hev
  · have hev : (fun t : ℝ => ((t ^ (-μ j) : ℝ) : ℂ) • c t) =ᶠ[𝓝[>] 0] y := by
      filter_upwards [Ioo_mem_nhdsGT hδ0] with t ht
      rw [hc_small t ht]
      funext k
      show ((t ^ (-μ j) : ℝ) : ℂ) * (((t ^ μ j : ℝ) : ℂ) * y t k) = y t k
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add ht.1, neg_add_cancel,
        Real.rpow_zero, Complex.ofReal_one, one_mul]
    exact hylim.congr' hev.symm

theorem p210_indep {n : ℕ} {ε : ℝ} (hε : 0 < ε) (μ : Fin n → ℝ) (hμ : Function.Injective μ)
    (σ : ℝ → Fin n → Fin n → ℂ) (hσ : ∀ k l, ContinuousOn (fun t => σ t k l) (Ioo (-ε) ε))
    (c : Fin n → ℝ → Fin n → ℂ)
    (hc : ∀ j, ∀ t ∈ Ioo 0 ε, ∀ k,
      HasDerivAt (fun s => c j s k) (∑ l, p210_m μ σ t k l * c j t l) t)
    (hlim : ∀ j, Tendsto (fun t : ℝ => ((t ^ (-μ j) : ℝ) : ℂ) • c j t) (𝓝[>] 0)
      (𝓝 (Pi.single j 1)))
    {t1 : ℝ} (ht1 : t1 ∈ Ioo 0 ε) (a : Fin n → ℂ) (ha : ∑ j, a j • c j t1 = 0) :
    ∀ j, a j = 0 := by
  by_contra hne
  obtain ⟨j1, hj1⟩ := not_forall.mp hne
  have hSne : (Finset.univ.filter fun j => a j ≠ 0).Nonempty :=
    ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ j1, hj1⟩⟩
  obtain ⟨j0, hj0mem, hj0min⟩ := Finset.exists_min_image _ μ hSne
  have hj0 : a j0 ≠ 0 := (Finset.mem_filter.mp hj0mem).2
  have hmin : ∀ j, a j ≠ 0 → μ j0 ≤ μ j := fun j hj =>
    hj0min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  have hm := p210_m_cont hε μ σ hσ
  have hz : ∀ t ∈ Ioo 0 ε, ∀ k, HasDerivAt (fun s => (∑ j, a j • c j s) k)
      (∑ l, p210_m μ σ t k l * (∑ j, a j • c j t) l) t := by
    intro t ht k
    have h1 : HasDerivAt (fun s => ∑ j, a j * c j s k)
        (∑ j, a j * ∑ l, p210_m μ σ t k l * c j t l) t :=
      HasDerivAt.fun_sum fun j _ => (hc j t ht k).const_mul (a j)
    have e1 : (fun s => (∑ j, a j • c j s) k) = fun s => ∑ j, a j * c j s k := by
      funext s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have e2 : ∑ l, p210_m μ σ t k l * (∑ j, a j • c j t) l
        = ∑ j, a j * ∑ l, p210_m μ σ t k l * c j t l := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    rw [e1, e2]
    exact h1
  have hzero : ∀ t ∈ Ioc 0 t1, ∑ j, a j • c j t = 0 := by
    intro t ht
    exact p210_uniq (a := t) (b := t1) (α := 0) (β := ε) ht.1 ht1.2 (p210_m μ σ) hm
      (fun s => ∑ j, a j • c j s) (fun _ => (0 : Fin n → ℂ))
      (fun s hs => hz s ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 ht1.2⟩)
      (fun s hs k => by
        have h9 : ∑ l, p210_m μ σ s k l * (0 : Fin n → ℂ) l = 0 := by
          simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
        show HasDerivAt (fun _ : ℝ => (0:ℂ)) (∑ l, p210_m μ σ s k l * (0 : Fin n → ℂ) l) s
        rw [h9]
        exact hasDerivAt_const s 0)
      ⟨ht.2, le_rfl⟩ ha t ⟨le_rfl, ht.2⟩
  have hterm : ∀ j, Tendsto (fun t : ℝ => a j * (((t ^ (μ j - μ j0) : ℝ) : ℂ)
      * (((t ^ (-μ j) : ℝ) : ℂ) * c j t j0))) (𝓝[>] 0) (𝓝 (if j = j0 then a j0 else 0)) := by
    intro j
    have hw : Tendsto (fun t : ℝ => ((t ^ (-μ j) : ℝ) : ℂ) * c j t j0) (𝓝[>] 0)
        (𝓝 ((Pi.single j (1:ℂ) : Fin n → ℂ) j0)) :=
      ((continuous_apply j0).tendsto _).comp (hlim j)
    by_cases hjj : j = j0
    · rw [if_pos hjj]
      have h1 : (Pi.single j (1:ℂ) : Fin n → ℂ) j0 = 1 := by
        rw [hjj]
        exact Pi.single_eq_same j0 1
      rw [h1] at hw
      have h2 : (fun t : ℝ => a j * (((t ^ (μ j - μ j0) : ℝ) : ℂ)
          * (((t ^ (-μ j) : ℝ) : ℂ) * c j t j0)))
          = fun t : ℝ => a j0 * (((t ^ (-μ j) : ℝ) : ℂ) * c j t j0) := by
        funext t
        rw [hjj, sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul]
      rw [h2]
      have h3 := hw.const_mul (a j0)
      rwa [mul_one] at h3
    · rw [if_neg hjj]
      by_cases haj : a j = 0
      · have h2 : (fun t : ℝ => a j * (((t ^ (μ j - μ j0) : ℝ) : ℂ)
            * (((t ^ (-μ j) : ℝ) : ℂ) * c j t j0))) = fun _ => 0 := by
          funext t
          rw [haj, zero_mul]
        rw [h2]
        exact tendsto_const_nhds
      · have hlt : μ j0 < μ j := lt_of_le_of_ne (hmin j haj) (fun h => hjj (hμ h.symm))
        have h1 : (Pi.single j (1:ℂ) : Fin n → ℂ) j0 = 0 := Pi.single_eq_of_ne (Ne.symm hjj) 1
        rw [h1] at hw
        have hp : Tendsto (fun t : ℝ => ((t ^ (μ j - μ j0) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
          have h3 := (Real.continuousAt_rpow_const 0 (μ j - μ j0) (Or.inr (by linarith))).tendsto
          rw [Real.zero_rpow (by linarith)] at h3
          have h4 : Tendsto (fun t : ℝ => ((t ^ (μ j - μ j0) : ℝ) : ℂ)) (𝓝[>] 0)
              (𝓝 (((0:ℝ) : ℂ))) :=
            (Complex.continuous_ofReal.tendsto 0).comp (h3.mono_left nhdsWithin_le_nhds)
          rwa [Complex.ofReal_zero] at h4
        have h6 := (hp.mul hw).const_mul (a j)
        rwa [mul_zero, mul_zero] at h6
  have hsum : Tendsto (fun t : ℝ => ∑ j, a j * (((t ^ (μ j - μ j0) : ℝ) : ℂ)
      * (((t ^ (-μ j) : ℝ) : ℂ) * c j t j0))) (𝓝[>] 0) (𝓝 (∑ j, if j = j0 then a j0 else 0)) :=
    tendsto_finsetSum _ fun j _ => hterm j
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
  have hev : (fun t : ℝ => ∑ j, a j * (((t ^ (μ j - μ j0) : ℝ) : ℂ)
      * (((t ^ (-μ j) : ℝ) : ℂ) * c j t j0))) =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsGT ht1.1] with t ht
    have hz0 := congrFun (hzero t ⟨ht.1, ht.2.le⟩) j0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hz0
    have e : ∀ j, a j * (((t ^ (μ j - μ j0) : ℝ) : ℂ) * (((t ^ (-μ j) : ℝ) : ℂ) * c j t j0))
        = ((t ^ (-μ j0) : ℝ) : ℂ) * (a j * c j t j0) := by
      intro j
      have h5 : ((t ^ (μ j - μ j0) : ℝ) : ℂ) * ((t ^ (-μ j) : ℝ) : ℂ)
          = ((t ^ (-μ j0) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add ht.1]
        congr 2
        ring
      rw [← h5]
      ring
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, hz0, mul_zero]
  have h0 : a j0 = 0 := tendsto_nhds_unique hsum (tendsto_const_nhds.congr' hev.symm)
  exact hj0 h0

end Mo344237Corrected

open scoped Matrix.Norms.Frobenius in
open OMA.S_mo_344237 Mo344237Corrected Set Filter Topology Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_344237.main := by
  intro n ε hε A S hA _ hS lam v hinj hv
  obtain ⟨μ, hμdef⟩ : ∃ μ : Fin n → ℝ, μ = fun k => (Complex.I * lam k).re := ⟨_, rfl⟩
  have hμ : ∀ k, Complex.I * lam k = ((μ k : ℝ) : ℂ) := fun k => by
    rw [hμdef]
    exact p210_mu A hA (lam k) (v k) (v.ne_zero k) (hv k)
  have hμinj : Function.Injective μ := by
    intro j j' h
    apply hinj
    have h1 : Complex.I * lam j = Complex.I * lam j' := by rw [hμ j, hμ j', h]
    exact mul_left_cancel₀ Complex.I_ne_zero h1
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ → Fin n → Fin n → ℂ,
      σ = fun t k l => v.repr (Complex.I • (S t).mulVec (v l)) k := ⟨_, rfl⟩
  have hσ : ∀ k l, ContinuousOn (fun t => σ t k l) (Ioo (-ε) ε) := fun k l => by
    rw [hσdef]
    exact p210_sigma_cont S hS v k l
  choose c hc hlim using fun j => p210_global hε μ σ hσ j
  refine ⟨fun j t => ∑ k, c j t k • v k, ?_, ?_, ?_⟩
  · intro t ht
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have h1 : ∑ j, a j • c j t = 0 := by
      have h2 : v.equivFun.symm (∑ j, a j • c j t) = 0 := by
        rw [map_sum]
        refine Eq.trans ?_ ha
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, Module.Basis.equivFun_symm_apply]
      exact (LinearEquiv.map_eq_zero_iff _).mp h2
    exact p210_indep hε μ hμinj σ hσ c hc hlim ht a h1
  · intro j t ht
    refine p210_coord A S lam v hv (c j) t fun k => ?_
    have h1 := hc j t ht k
    rw [p210_m_sum] at h1
    have h2 : ((μ k / t : ℝ) : ℂ) = Complex.I * lam k / (t : ℂ) := by
      rw [Complex.ofReal_div, ← hμ k]
    rw [h2, hσdef] at h1
    exact h1
  · intro j
    have hP : Continuous (fun w : Fin n → ℂ => ∑ k, w k • v k) := by
      refine continuous_finsetSum _ fun k _ => ?_
      exact (continuous_apply k).smul continuous_const
    have h1 : Tendsto (fun t : ℝ => ∑ k, (((t ^ (-μ j) : ℝ) : ℂ) • c j t) k • v k) (𝓝[>] 0)
        (𝓝 (∑ k, (Pi.single j (1:ℂ) : Fin n → ℂ) k • v k)) :=
      (hP.tendsto (Pi.single j 1)).comp (hlim j)
    have h2 : ∑ k, (Pi.single j (1:ℂ) : Fin n → ℂ) k • v k = v j := by
      rw [Finset.sum_eq_single j]
      · rw [Pi.single_eq_same, one_smul]
      · intro k _ hk
        rw [Pi.single_eq_of_ne hk, zero_smul]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    show ∑ k, (((t ^ (-μ j) : ℝ) : ℂ) • c j t) k • v k
      = (t : ℂ) ^ (-(Complex.I * lam j)) • ∑ k, c j t k • v k
    rw [p210_cpow ht (hμ j), Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_smul]
