import OMAStatements.S_mo_373572

import Mathlib

/-!
# MO 373572: analytic families on the circle - counterexample, a sufficient condition, an example

Counterexample: F = (Re z − 2t²)³ (the family named in issue 389460 as that of the merged proof); for t ∈ [0, 1/2]
the slice has a degenerate critical point at u = arccos(2t²).
Sufficient condition (argument of JavaStudentAlex, issue 389460, with a finite subcover in place of the
subsequence): G(t, θ) = F(t, e^{iθ}) is analytic on ℝ², h = ∂_θ G. At a point with h = 0, ∂_θ h = 0 the condition gives
∂_t h ≠ 0; the analytic implicit function theorem writes the zero set of h near it as t = ψ(θ), and at degenerate
points ψ' = 0. Zeros of the analytic ψ' are isolated or ψ is locally constant; in both cases nearby degenerate
points have the same parameter. The set of degenerate points over [−1, 1] × [0, 2π] is compact, so finitely many
parameters occur.
Example: F = (2t − Re z) Im z; g' = 2t cos u − cos 2u, g'' = sin u (4 cos u − 2t), ∂_t g' = 2 cos u; g' = 0 forces
cos u ≠ 0, and g' = g'' = 0 holds exactly for t = ±1/2.
-/

namespace Mo373572Corrected
open OMA.S_mo_373572 MeasureTheory Set
open scoped Manifold ContDiff

theorem p491_G (F : ℝ × Circle → ℝ) (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ω F) :
    ContDiff ℝ ω (fun p : ℝ × ℝ => F (p.1, Circle.exp p.2)) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ω
      (fun p : ℝ × ℝ => (p.1, Circle.exp p.2)) :=
    contMDiff_fst.prodMk (contMDiff_circleExp.comp contMDiff_snd)
  have h2 := hF.comp h1
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
  exact contMDiff_iff_contDiff.mp h2

theorem p491_W (f : ℝ × ℂ → ℝ) (hf : ContDiff ℝ ω f) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ω (fun p : ℝ × Circle => f (p.1, (p.2 : ℂ))) := by
  have := finrank_real_complex_fact'
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ω
      (fun p : ℝ × Circle => (p.1, (p.2 : ℂ))) :=
    contMDiff_fst.prodMk (contMDiff_coe_sphere.comp contMDiff_snd)
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ω f := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hf.contMDiff
  exact h2.comp h1

-- MODULE 2: the local claim (analytic implicit function theorem, isolated zeros)
theorem p491_1d (ψ : ℝ → ℝ) (x₀ : ℝ) (hψ : AnalyticAt ℝ ψ x₀) :
    ∀ᶠ x in nhds x₀, deriv ψ x = 0 → ψ x = ψ x₀ := by
  rcases hψ.deriv.eventually_eq_zero_or_eventually_ne_zero with h0 | h1
  · have hd : ∀ᶠ x in nhds x₀, DifferentiableAt ℝ ψ x :=
      hψ.eventually_analyticAt.mono (fun x hx => hx.differentiableAt)
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp (h0.and hd)
    filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx _
    exact IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball (convex_ball x₀ r).isPreconnected
      (fun y hy => (hb y hy).2.differentiableWithinAt) (fun y hy => (hb y hy).1) hx
      (Metric.mem_ball_self hr)
  · have h2 := eventually_nhdsWithin_iff.mp h1
    filter_upwards [h2] with x hx h0
    by_contra hne
    exact hx (fun h => hne (by rw [h])) h0

theorem p491_inv (c : ℝ →L[ℝ] ℝ) (hc : c 1 ≠ 0) : c.IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (c 1) hc), ?_⟩
  apply ContinuousLinearMap.ext_ring
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquivAut_apply, one_mul, Units.val_mk0]

theorem p491_fd2 (g : ℝ × ℝ → ℝ) (v : ℝ × ℝ) (hg : DifferentiableAt ℝ g v) :
    deriv (fun y => g (v.1, y)) v.2 = fderiv ℝ g v (0, 1) := by
  have h1 : HasDerivAt (fun y : ℝ => (v.1, y)) ((0 : ℝ), (1 : ℝ)) v.2 :=
    (hasDerivAt_const v.2 v.1).prodMk (hasDerivAt_id v.2)
  have h2 : HasFDerivAt g (fderiv ℝ g v) ((fun y : ℝ => (v.1, y)) v.2) := hg.hasFDerivAt
  exact (h2.comp_hasDerivAt v.2 h1).deriv

theorem p491_fd1 (g : ℝ × ℝ → ℝ) (v : ℝ × ℝ) (hg : DifferentiableAt ℝ g v) :
    deriv (fun x => g (x, v.2)) v.1 = fderiv ℝ g v (1, 0) := by
  have h1 : HasDerivAt (fun x : ℝ => (x, v.2)) ((1 : ℝ), (0 : ℝ)) v.1 :=
    (hasDerivAt_id v.1).prodMk (hasDerivAt_const v.1 v.2)
  have h2 : HasFDerivAt g (fderiv ℝ g v) ((fun x : ℝ => (x, v.2)) v.1) := hg.hasFDerivAt
  exact (h2.comp_hasDerivAt v.1 h1).deriv

theorem p491_local (h : ℝ × ℝ → ℝ) (hh : ContDiff ℝ ω h) (p : ℝ × ℝ) (hp : h p = 0)
    (hpt : deriv (fun s => h (s, p.2)) p.1 ≠ 0) :
    ∀ᶠ q in nhds p, h q = 0 → deriv (fun u => h (q.1, u)) q.2 = 0 → q.1 = p.1 := by
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by decide
  have hH : ContDiff ℝ ω (fun v : ℝ × ℝ => h (v.2, v.1)) :=
    hh.comp (contDiff_snd.prodMk contDiff_fst)
  have hHd : Differentiable ℝ (fun v : ℝ × ℝ => h (v.2, v.1)) := hH.differentiable hω
  have cdf : ContDiffAt ℝ ω (fun v : ℝ × ℝ => h (v.2, v.1)) (p.2, p.1) := hH.contDiffAt
  have hH0 : (fun v : ℝ × ℝ => h (v.2, v.1)) (p.2, p.1) = 0 := hp
  have hpt' : fderiv ℝ (fun v : ℝ × ℝ => h (v.2, v.1)) (p.2, p.1) (0, 1) ≠ 0 := by
    rw [← p491_fd2 _ _ (hHd _)]
    exact hpt
  have if₂ : (fderiv ℝ (fun v : ℝ × ℝ => h (v.2, v.1)) (p.2, p.1) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    apply p491_inv
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    exact hpt'
  have hψ0 : cdf.implicitFunction hω if₂ p.2 = p.1 := cdf.implicitFunction_apply_self hω if₂
  have hψa : AnalyticAt ℝ (cdf.implicitFunction hω if₂) p.2 :=
    (cdf.contDiffAt_implicitFunction hω if₂).analyticAt
  have e1 := cdf.eventually_apply_implicitFunction hω if₂
  have e2 := cdf.eventually_apply_eq_iff_implicitFunction hω if₂
  have e3 := p491_1d _ _ hψa
  have e4 : ∀ᶠ x in nhds p.2, DifferentiableAt ℝ (cdf.implicitFunction hω if₂) x :=
    hψa.eventually_analyticAt.mono (fun x hx => hx.differentiableAt)
  have hc : Continuous (fun v : ℝ × ℝ => fderiv ℝ (fun v : ℝ × ℝ => h (v.2, v.1)) v (0, 1)) :=
    (hH.continuous_fderiv hω).clm_apply continuous_const
  have e5 : ∀ᶠ v in nhds ((p.2, p.1) : ℝ × ℝ),
      fderiv ℝ (fun v : ℝ × ℝ => h (v.2, v.1)) v (0, 1) ≠ 0 :=
    hc.continuousAt.eventually_ne hpt'
  have tsw : Filter.Tendsto (fun q : ℝ × ℝ => (q.2, q.1)) (nhds p) (nhds (p.2, p.1)) :=
    (continuous_snd.prodMk continuous_fst).tendsto p
  have tsn : Filter.Tendsto (fun q : ℝ × ℝ => q.2) (nhds p) (nhds p.2) := continuous_snd.tendsto p
  filter_upwards [tsw.eventually e2, tsw.eventually e5, tsn.eventually e1.eventually_nhds,
    tsn.eventually e3, tsn.eventually e4] with q h2 h5 h1 h3 h4 hq0 hq2
  have hψq : cdf.implicitFunction hω if₂ q.2 = q.1 := h2.mp (hq0.trans hH0.symm)
  have hz : deriv (fun y => (fun v : ℝ × ℝ => h (v.2, v.1)) (y, cdf.implicitFunction hω if₂ y)) q.2
      = 0 := by
    have hee : (fun y => (fun v : ℝ × ℝ => h (v.2, v.1)) (y, cdf.implicitFunction hω if₂ y))
        =ᶠ[nhds q.2] (fun _ => (0 : ℝ)) := by
      filter_upwards [h1] with y hy
      exact hy.trans hH0
    rw [hee.deriv_eq]
    exact deriv_const q.2 0
  have hcurve : HasDerivAt (fun y : ℝ => (y, cdf.implicitFunction hω if₂ y))
      ((1 : ℝ), deriv (cdf.implicitFunction hω if₂) q.2) q.2 :=
    (hasDerivAt_id q.2).prodMk h4.hasDerivAt
  have hF : HasFDerivAt (fun v : ℝ × ℝ => h (v.2, v.1))
      (fderiv ℝ (fun v : ℝ × ℝ => h (v.2, v.1)) (q.2, q.1))
      ((fun y : ℝ => (y, cdf.implicitFunction hω if₂ y)) q.2) := by
    change HasFDerivAt _ _ (q.2, cdf.implicitFunction hω if₂ q.2)
    rw [hψq]
    exact (hHd _).hasFDerivAt
  have hd := (hF.comp_hasDerivAt q.2 hcurve).deriv
  have hsplit : ((1 : ℝ), deriv (cdf.implicitFunction hω if₂) q.2)
      = ((1 : ℝ), (0 : ℝ)) + deriv (cdf.implicitFunction hω if₂) q.2 • ((0 : ℝ), (1 : ℝ)) := by
    rw [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add, smul_eq_mul, mul_one]
  have h10 : fderiv ℝ (fun v : ℝ × ℝ => h (v.2, v.1)) (q.2, q.1) (1, 0) = 0 := by
    rw [← p491_fd1 (fun v : ℝ × ℝ => h (v.2, v.1)) (q.2, q.1) (hHd _)]
    exact hq2
  rw [hsplit, map_add, map_smul, h10, zero_add, smul_eq_mul] at hd
  have hd0 : deriv (cdf.implicitFunction hω if₂) q.2 = 0 := by
    have hm : deriv (cdf.implicitFunction hω if₂) q.2 *
        fderiv ℝ (fun v : ℝ × ℝ => h (v.2, v.1)) (q.2, q.1) (0, 1) = 0 := hd.symm.trans hz
    rcases mul_eq_zero.mp hm with h | h
    · exact h
    · exact absurd h h5
  rw [← hψq, h3 hd0]
  exact hψ0

-- MODULE 3: finiteness under the rank condition
theorem p491_per (f : ℝ → ℝ) (c : ℝ) (hf : Function.Periodic f c) : Function.Periodic (deriv f) c := by
  intro x
  have h1 : (fun y => f (y + c)) = f := funext hf
  have h2 : deriv (fun y => f (y + c)) x = deriv f (x + c) := deriv_comp_add_const f c x
  rw [← h2, h1]

theorem p491_fin (F : ℝ × Circle → ℝ) (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ω F)
    (hR : RankCondition F) :
    {t ∈ Icc (-1 : ℝ) 1 | ¬ MorseOnCircle (fun z => F (t, z))}.Finite := by
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by decide
  have hG := p491_G F hF
  have hGd := hG.differentiable hω
  have hh_eq : (fun p : ℝ × ℝ => deriv (fun u => F (p.1, Circle.exp u)) p.2)
      = fun p : ℝ × ℝ => fderiv ℝ (fun p : ℝ × ℝ => F (p.1, Circle.exp p.2)) p (0, 1) :=
    funext fun p => p491_fd2 (fun p : ℝ × ℝ => F (p.1, Circle.exp p.2)) p (hGd p)
  have hh : ContDiff ℝ ω (fun p : ℝ × ℝ => deriv (fun u => F (p.1, Circle.exp u)) p.2) := by
    rw [hh_eq]
    exact (hG.fderiv_right (m := ω) le_rfl).clm_apply contDiff_const
  have hhd := hh.differentiable hω
  have hc1 : Continuous (fun p : ℝ × ℝ => deriv (fun u => F (p.1, Circle.exp u)) p.2) := hh.continuous
  have hc2 : Continuous (fun p : ℝ × ℝ => deriv (deriv (fun u => F (p.1, Circle.exp u))) p.2) := by
    have he : (fun p : ℝ × ℝ => deriv (deriv (fun u => F (p.1, Circle.exp u))) p.2)
        = fun p : ℝ × ℝ => fderiv ℝ
          (fun p : ℝ × ℝ => deriv (fun u => F (p.1, Circle.exp u)) p.2) p (0, 1) :=
      funext fun p => p491_fd2
        (fun p : ℝ × ℝ => deriv (fun u => F (p.1, Circle.exp u)) p.2) p (hhd p)
    rw [he]
    exact (hh.continuous_fderiv hω).clm_apply continuous_const
  have hK : IsCompact ((Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ∩
      ({p : ℝ × ℝ | deriv (fun u => F (p.1, Circle.exp u)) p.2 = 0} ∩
       {p : ℝ × ℝ | deriv (deriv (fun u => F (p.1, Circle.exp u))) p.2 = 0})) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      ((isClosed_eq hc1 continuous_const).inter (isClosed_eq hc2 continuous_const))
  have hU : ∀ p ∈ ((Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ∩
      ({p : ℝ × ℝ | deriv (fun u => F (p.1, Circle.exp u)) p.2 = 0} ∩
       {p : ℝ × ℝ | deriv (deriv (fun u => F (p.1, Circle.exp u))) p.2 = 0})),
      {q : ℝ × ℝ | deriv (fun u => F (q.1, Circle.exp u)) q.2 = 0 →
        deriv (deriv (fun u => F (q.1, Circle.exp u))) q.2 = 0 → q.1 = p.1} ∈ nhds p := by
    intro p hp
    have hpt : deriv (fun s => deriv (fun u => F (s, Circle.exp u)) p.2) p.1 ≠ 0 := by
      rcases hR p.1 hp.1.1 p.2 hp.2.1 with h | h
      · exact absurd hp.2.2 h
      · exact h
    exact p491_local (fun p : ℝ × ℝ => deriv (fun u => F (p.1, Circle.exp u)) p.2) hh p hp.2.1 hpt
  obtain ⟨T, -, hcov⟩ := hK.elim_nhds_subcover _ hU
  refine (T.finite_toSet.image Prod.fst).subset ?_
  rintro t ⟨ht, hnM⟩
  have hex : ∃ θ : ℝ, deriv (fun u => F (t, Circle.exp u)) θ = 0 ∧
      deriv (deriv (fun u => F (t, Circle.exp u))) θ = 0 := by
    by_contra hc
    apply hnM
    intro θ h1 h2
    exact hc ⟨θ, h1, h2⟩
  obtain ⟨θ, h1, h2⟩ := hex
  have hper : Function.Periodic (fun u => F (t, Circle.exp u)) (2 * Real.pi) :=
    fun u => congrArg (fun z => F (t, z)) (Circle.periodic_exp u)
  have hper1 := p491_per _ _ hper
  have hper2 := p491_per _ _ hper1
  have hpair : Function.Periodic (fun u => (deriv (fun u => F (t, Circle.exp u)) u,
      deriv (deriv (fun u => F (t, Circle.exp u))) u)) (2 * Real.pi) :=
    fun u => Prod.ext (hper1 u) (hper2 u)
  obtain ⟨y, hy, hxy⟩ := hpair.exists_mem_Ico₀ Real.two_pi_pos θ
  have hy1 : deriv (fun u => F (t, Circle.exp u)) y = 0 := (congrArg Prod.fst hxy).symm.trans h1
  have hy2 : deriv (deriv (fun u => F (t, Circle.exp u))) y = 0 :=
    (congrArg Prod.snd hxy).symm.trans h2
  have hmem := hcov (show ((t, y) : ℝ × ℝ) ∈ _ from ⟨⟨ht, ⟨hy.1, hy.2.le⟩⟩, hy1, hy2⟩)
  obtain ⟨p, hpT, hq⟩ := Set.mem_iUnion₂.mp hmem
  exact ⟨p, hpT, (hq hy1 hy2).symm⟩

-- MODULE 4: the present main (cube family)
theorem p491_re (u : ℝ) : ((Circle.exp u : Circle) : ℂ).re = Real.cos u := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

theorem p491_im (u : ℝ) : ((Circle.exp u : Circle) : ℂ).im = Real.sin u := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

theorem p491_cube_d1 (a : ℝ) :
    deriv (fun u : ℝ => (Real.cos u - a) ^ 3) = fun u => -3 * (Real.cos u - a) ^ 2 * Real.sin u := by
  funext u
  have h : HasDerivAt (fun u : ℝ => (Real.cos u - a) ^ 3) _ u :=
    ((Real.hasDerivAt_cos u).sub_const a).pow 3
  rw [h.deriv]
  norm_num only [Pi.pow_apply, Nat.cast_ofNat]
  ring

theorem p491_cube_d2 (a : ℝ) :
    deriv (fun u : ℝ => -3 * (Real.cos u - a) ^ 2 * Real.sin u) = fun u =>
      6 * (Real.cos u - a) * Real.sin u ^ 2 - 3 * (Real.cos u - a) ^ 2 * Real.cos u := by
  funext u
  have h : HasDerivAt (fun u : ℝ => -3 * (Real.cos u - a) ^ 2 * Real.sin u) _ u :=
    ((((Real.hasDerivAt_cos u).sub_const a).pow 2).const_mul (-3)).mul (Real.hasDerivAt_sin u)
  rw [h.deriv]
  norm_num only [Pi.pow_apply, Nat.cast_ofNat]
  ring

theorem p491_cube_slice (F : ℝ × Circle → ℝ)
    (hF : ∀ (t : ℝ) (z : Circle), F (t, z) = ((z : ℂ).re - 2 * t ^ 2) ^ 3) (t : ℝ) :
    (fun u => F (t, Circle.exp u)) = fun u : ℝ => (Real.cos u - 2 * t ^ 2) ^ 3 := by
  funext u
  rw [hF, p491_re]

theorem p491_cube_morse (F : ℝ × Circle → ℝ)
    (hF : ∀ (t : ℝ) (z : Circle), F (t, z) = ((z : ℂ).re - 2 * t ^ 2) ^ 3) (t : ℝ)
    (ht : 2 * t ^ 2 = 2) : MorseOnCircle (fun z => F (t, z)) := by
  intro θ
  change deriv (fun u => F (t, Circle.exp u)) θ = 0 →
    deriv (deriv (fun u => F (t, Circle.exp u))) θ ≠ 0
  rw [p491_cube_slice F hF t, p491_cube_d1, p491_cube_d2, ht]
  intro h1 h2
  have hc := Real.cos_le_one θ
  have hcs := Real.sin_sq_add_cos_sq θ
  have hne : (Real.cos θ - 2) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  have hs : Real.sin θ = 0 := by
    have h3 : -3 * (Real.cos θ - 2) ^ 2 * Real.sin θ = 0 := h1
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd (by linarith : (Real.cos θ - 2) ^ 2 = 0) hne
    · exact h
  have h4 : 6 * (Real.cos θ - 2) * Real.sin θ ^ 2 - 3 * (Real.cos θ - 2) ^ 2 * Real.cos θ = 0 := h2
  rw [hs] at h4 hcs
  have h5 : (Real.cos θ - 2) ^ 2 * Real.cos θ = 0 := by linarith
  rcases mul_eq_zero.mp h5 with h | h
  · exact hne h
  · rw [h] at hcs
    norm_num at hcs

theorem p491_cube_bad (F : ℝ × Circle → ℝ)
    (hF : ∀ (t : ℝ) (z : Circle), F (t, z) = ((z : ℂ).re - 2 * t ^ 2) ^ 3) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) (1 / 2)) : ¬ MorseOnCircle (fun z => F (t, z)) := by
  intro hM
  have h0 : (0 : ℝ) ≤ t := ht.1
  have h1 : t ≤ 1 / 2 := ht.2
  have hc : Real.cos (Real.arccos (2 * t ^ 2)) = 2 * t ^ 2 :=
    Real.cos_arccos (by nlinarith) (by nlinarith)
  have hM' : deriv (fun u => F (t, Circle.exp u)) (Real.arccos (2 * t ^ 2)) = 0 →
    deriv (deriv (fun u => F (t, Circle.exp u))) (Real.arccos (2 * t ^ 2)) ≠ 0 :=
    hM (Real.arccos (2 * t ^ 2))
  rw [p491_cube_slice F hF t, p491_cube_d1, p491_cube_d2] at hM'
  apply hM'
  · change -3 * (Real.cos (Real.arccos (2 * t ^ 2)) - 2 * t ^ 2) ^ 2 *
      Real.sin (Real.arccos (2 * t ^ 2)) = 0
    rw [hc]
    ring
  · change 6 * (Real.cos (Real.arccos (2 * t ^ 2)) - 2 * t ^ 2) *
      Real.sin (Real.arccos (2 * t ^ 2)) ^ 2 - 3 * (Real.cos (Real.arccos (2 * t ^ 2)) - 2 * t ^ 2) ^ 2 *
      Real.cos (Real.arccos (2 * t ^ 2)) = 0
    rw [hc]
    ring

theorem p491_cube (F : ℝ × Circle → ℝ)
    (hF : ∀ (t : ℝ) (z : Circle), F (t, z) = ((z : ℂ).re - 2 * t ^ 2) ^ 3) :
    (∀ t ∈ Icc (-1 : ℝ) 1, ∃ x y : Circle, F (t, x) ≠ F (t, y)) ∧
      MorseOnCircle (fun z => F (-1, z)) ∧
      MorseOnCircle (fun z => F (1, z)) ∧
      ¬ ∀ᵐ t ∂volume.restrict (Icc (-1 : ℝ) 1),
        MorseOnCircle (fun z => F (t, z)) := by
  refine ⟨?_, p491_cube_morse F hF (-1) (by norm_num), p491_cube_morse F hF 1 (by norm_num), ?_⟩
  · intro t _
    refine ⟨Circle.exp 0, Circle.exp Real.pi, ?_⟩
    rw [hF, hF, p491_re, p491_re, Real.cos_zero, Real.cos_pi]
    intro h
    have h2 : (1 - 2 * t ^ 2) ^ 3 - (-1 - 2 * t ^ 2) ^ 3 = 2 + 24 * (t ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg (t ^ 2)]
  · intro hae
    have h0 : (volume.restrict (Icc (-1 : ℝ) 1)) {t | ¬ MorseOnCircle (fun z => F (t, z))} = 0 :=
      MeasureTheory.ae_iff.mp hae
    have hsub : Icc (0 : ℝ) (1 / 2) ⊆ {t | ¬ MorseOnCircle (fun z => F (t, z))} :=
      fun t ht => p491_cube_bad F hF t ht
    have h1 : (volume.restrict (Icc (-1 : ℝ) 1)) (Icc (0 : ℝ) (1 / 2)) = 0 :=
      MeasureTheory.measure_mono_null hsub h0
    rw [MeasureTheory.Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc (by norm_num) (by norm_num)), Real.volume_Icc] at h1
    have h2 := ENNReal.ofReal_eq_zero.mp h1
    norm_num at h2

theorem p491_cube_an : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ω
    (fun p : ℝ × Circle => ((p.2 : ℂ).re - 2 * p.1 ^ 2) ^ 3) :=
  p491_W (fun q : ℝ × ℂ => (q.2.re - 2 * q.1 ^ 2) ^ 3)
    (((Complex.reCLM.contDiff.comp contDiff_snd).sub (contDiff_const.mul (contDiff_fst.pow 2))).pow 3)

-- MODULE 5: the example with exactly two exceptional parameters
theorem p491_ex_d1 (t : ℝ) :
    deriv (fun u : ℝ => (2 * t - Real.cos u) * Real.sin u) = fun u =>
      2 * t * Real.cos u - Real.cos u ^ 2 + Real.sin u ^ 2 := by
  funext u
  have h : HasDerivAt (fun u : ℝ => (2 * t - Real.cos u) * Real.sin u) _ u :=
    ((Real.hasDerivAt_cos u).const_sub (2 * t)).mul (Real.hasDerivAt_sin u)
  rw [h.deriv]
  ring

theorem p491_ex_d2 (t : ℝ) :
    deriv (fun u : ℝ => 2 * t * Real.cos u - Real.cos u ^ 2 + Real.sin u ^ 2) = fun u =>
      Real.sin u * (4 * Real.cos u - 2 * t) := by
  funext u
  have h : HasDerivAt (fun u : ℝ => 2 * t * Real.cos u - Real.cos u ^ 2 + Real.sin u ^ 2) _ u :=
    (((Real.hasDerivAt_cos u).const_mul (2 * t)).sub ((Real.hasDerivAt_cos u).pow 2)).add
      ((Real.hasDerivAt_sin u).pow 2)
  rw [h.deriv]
  norm_num only [Pi.pow_apply, Nat.cast_ofNat]
  ring

theorem p491_ex_dt (θ t : ℝ) :
    deriv (fun s : ℝ => 2 * s * Real.cos θ - Real.cos θ ^ 2 + Real.sin θ ^ 2) t = 2 * Real.cos θ := by
  have h : HasDerivAt (fun s : ℝ => 2 * s * Real.cos θ - Real.cos θ ^ 2 + Real.sin θ ^ 2) _ t :=
    ((((hasDerivAt_id t).const_mul 2).mul_const (Real.cos θ)).sub_const
      (Real.cos θ ^ 2)).add_const (Real.sin θ ^ 2)
  rw [h.deriv]
  ring

theorem p491_ex_slice (F : ℝ × Circle → ℝ)
    (hF : ∀ (t : ℝ) (z : Circle), F (t, z) = (2 * t - (z : ℂ).re) * (z : ℂ).im) (t : ℝ) :
    (fun u => F (t, Circle.exp u)) = fun u : ℝ => (2 * t - Real.cos u) * Real.sin u := by
  funext u
  rw [hF, p491_re, p491_im]

theorem p491_ex_A (t c s : ℝ) (hcs : s ^ 2 + c ^ 2 = 1) (h1 : 2 * t * c - c ^ 2 + s ^ 2 = 0)
    (h2 : s * (4 * c - 2 * t) = 0) : t = -1 / 2 ∨ t = 1 / 2 := by
  rcases mul_eq_zero.mp h2 with h | h
  · rw [h] at hcs h1
    have hc : (c - 1) * (c + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hc with h3 | h3
    · right
      have hc1 : c = 1 := by linarith
      rw [hc1] at h1
      linarith
    · left
      have hc1 : c = -1 := by linarith
      rw [hc1] at h1
      linarith
  · exfalso
    have ht : t = 2 * c := by linarith
    rw [ht] at h1
    nlinarith [sq_nonneg c, sq_nonneg s]

theorem p491_ex (F : ℝ × Circle → ℝ)
    (hF : ∀ (t : ℝ) (z : Circle), F (t, z) = (2 * t - (z : ℂ).re) * (z : ℂ).im) :
    MorseOnCircle (fun z => F (-1, z)) ∧
      MorseOnCircle (fun z => F (1, z)) ∧
      RankCondition F ∧
      {t ∈ Icc (-1 : ℝ) 1 | ¬ MorseOnCircle (fun z => F (t, z))} = ({-1 / 2, 1 / 2} : Set ℝ) := by
  have key : ∀ t θ : ℝ, deriv (fun u => F (t, Circle.exp u)) θ = 0 →
      deriv (deriv (fun u => F (t, Circle.exp u))) θ = 0 → t = -1 / 2 ∨ t = 1 / 2 := by
    intro t θ
    rw [p491_ex_slice F hF t, p491_ex_d1, p491_ex_d2]
    exact fun h1 h2 => p491_ex_A t _ _ (Real.sin_sq_add_cos_sq θ) h1 h2
  have hfun : ∀ θ : ℝ, (fun s => deriv (fun u => F (s, Circle.exp u)) θ)
      = fun s : ℝ => 2 * s * Real.cos θ - Real.cos θ ^ 2 + Real.sin θ ^ 2 := by
    intro θ
    funext s
    rw [p491_ex_slice F hF s, p491_ex_d1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ h1 h2
    rcases key (-1) θ h1 h2 with h | h <;> norm_num at h
  · intro θ h1 h2
    rcases key 1 θ h1 h2 with h | h <;> norm_num at h
  · intro t _ θ h1
    right
    rw [hfun θ, p491_ex_dt]
    rw [p491_ex_slice F hF t, p491_ex_d1] at h1
    have h1' : 2 * t * Real.cos θ - Real.cos θ ^ 2 + Real.sin θ ^ 2 = 0 := h1
    have hcs := Real.sin_sq_add_cos_sq θ
    intro hc
    have hc0 : Real.cos θ = 0 := by linarith
    rw [hc0] at h1' hcs
    nlinarith
  · ext t
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hnM⟩
      by_contra hc
      apply hnM
      intro θ h1 h2
      exact hc (key t θ h1 h2)
    · intro ht
      have hb : ∀ θ : ℝ, 2 * t * Real.cos θ - Real.cos θ ^ 2 + Real.sin θ ^ 2 = 0 →
          Real.sin θ * (4 * Real.cos θ - 2 * t) = 0 → ¬ MorseOnCircle (fun z => F (t, z)) := by
        intro θ h1 h2 hM
        have hM' : deriv (fun u => F (t, Circle.exp u)) θ = 0 →
          deriv (deriv (fun u => F (t, Circle.exp u))) θ ≠ 0 := hM θ
        rw [p491_ex_slice F hF t, p491_ex_d1, p491_ex_d2] at hM'
        exact hM' h1 h2
      rcases ht with h | h
      · refine ⟨by rw [h]; constructor <;> norm_num, hb Real.pi ?_ ?_⟩
        · rw [Real.cos_pi, Real.sin_pi, h]
          norm_num
        · rw [Real.sin_pi, zero_mul]
      · refine ⟨by rw [h]; constructor <;> norm_num, hb 0 ?_ ?_⟩
        · rw [Real.cos_zero, Real.sin_zero, h]
          norm_num
        · rw [Real.sin_zero, zero_mul]

theorem p491_ex_an : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ω
    (fun p : ℝ × Circle => (2 * p.1 - (p.2 : ℂ).re) * (p.2 : ℂ).im) :=
  p491_W (fun q : ℝ × ℂ => (2 * q.1 - q.2.re) * q.2.im)
    (((contDiff_const.mul contDiff_fst).sub (Complex.reCLM.contDiff.comp contDiff_snd)).mul
      (Complex.imCLM.contDiff.comp contDiff_snd))

end Mo373572Corrected

open scoped Manifold ContDiff in
open OMA.S_mo_373572 Mo373572Corrected MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_373572.main := by
  refine ⟨⟨fun p : ℝ × Circle => ((p.2 : ℂ).re - 2 * p.1 ^ 2) ^ 3, p491_cube_an,
    p491_cube (fun p : ℝ × Circle => ((p.2 : ℂ).re - 2 * p.1 ^ 2) ^ 3) (fun _ _ => rfl)⟩, ?_,
    ⟨fun p : ℝ × Circle => (2 * p.1 - (p.2 : ℂ).re) * (p.2 : ℂ).im, p491_ex_an,
    p491_ex (fun p : ℝ × Circle => (2 * p.1 - (p.2 : ℂ).re) * (p.2 : ℂ).im) (fun _ _ => rfl)⟩⟩
  intro F hF _ _ hR
  exact p491_fin F hF hR
