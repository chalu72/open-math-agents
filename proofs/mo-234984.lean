import OMAStatements.S_mo_234984

import Mathlib

/-!
# A nonzero solution of f' = f ∘ f on the whole real line

The construction follows the paper argument posted by Cameron-Lyons in issue 237196 (fixed point p = -1/4,
contraction T f (x) = p + ∫_p^x f(f(t)) dt on 1/2-Lipschitz maps, then extension to the zero r, to +∞ and to -∞).
Local solution: Banach fixed point of T (with x clamped to [-3/5, 1/10]) on bounded continuous maps into [-1/2, 0];
it satisfies f' = f ∘ f on (-3/5, 1/10), f(p) = p, f < 0.
Extensions: for F continuous and negative put G(y) = p + ∫_p^y dt / F(t); G is strictly decreasing with derivative
1/F, and its inverse has derivative F(y) at G(y). Three applications: the global inverse of G_f (zero at
r = G_f(0)); then on (r, ∞) with values in (r, 0]; then on (-∞, p) with values in [p, ∞). Where the equation
already holds the inverse agrees with the old function, so the pieces glue.
First conjunct: if f > 0 everywhere then f' = f ∘ f > 0, so f is increasing and f'(x) = f(f(x)) > f(0); the mean
value theorem on [-1, 0] gives f(-1) < 0.
-/

namespace Mo234984Corrected
open OMA.S_mo_234984

-- MODULE 1: no everywhere positive solution (the old main)
theorem p440_nopos (f : ℝ → ℝ) (hf : Differentiable ℝ f) (hd : ∀ x, deriv f x = f (f x)) :
    ¬ ∀ x, 0 < f x := by
  intro hpos
  have hmono : StrictMono f := strictMono_of_deriv_pos (fun x => by rw [hd x]; exact hpos (f x))
  obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f (show (-1 : ℝ) < 0 by norm_num)
    hf.continuous.continuousOn hf.differentiableOn
  have h1 : f 0 < deriv f c := by
    rw [hd c]
    exact hmono (hpos c)
  rw [hc] at h1
  have h3 : (f 0 - f (-1)) / (0 - (-1) : ℝ) = f 0 - f (-1) := by ring
  rw [h3] at h1
  have h2 := hpos (-1)
  linarith

-- MODULE 2: a local solution by the Banach fixed point theorem
noncomputable def p440_c (x : ℝ) : ℝ := max (-3/5) (min x (1/10))

theorem p440_c_bd (x : ℝ) : |p440_c x - (-1/4)| ≤ 7/20 := by
  unfold p440_c
  have h1 := le_max_left (-3/5 : ℝ) (min x (1/10))
  have h2 : max (-3/5 : ℝ) (min x (1/10)) ≤ 1/10 := max_le (by norm_num) (min_le_right _ _)
  rw [abs_le]
  constructor <;> linarith

theorem p440_c_lip (x y : ℝ) : |p440_c x - p440_c y| ≤ |x - y| := by
  unfold p440_c
  rw [max_comm (-3/5 : ℝ), max_comm (-3/5 : ℝ)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  exact max_le le_rfl (abs_nonneg _)

theorem p440_c_id (x : ℝ) (h1 : -3/5 ≤ x) (h2 : x ≤ 1/10) : p440_c x = x := by
  unfold p440_c
  rw [min_eq_left h2, max_eq_right h1]

theorem p440_c_cont : Continuous p440_c :=
  show Continuous fun x : ℝ => max (-3/5 : ℝ) (min x (1/10)) from
    continuous_const.max (continuous_id.min continuous_const)

theorem p440_ff_cont (f : BoundedContinuousFunction ℝ ℝ) : Continuous fun t => f (f t) :=
  f.continuous.comp f.continuous

theorem p440_int_bd (g : ℝ → ℝ) (C : ℝ) (hg : ∀ t, |g t| ≤ C) (a b : ℝ) :
    |∫ t in a..b, g t| ≤ C * |b - a| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := C) (f := g)
    (fun t _ => by rw [Real.norm_eq_abs]; exact hg t)
  rwa [Real.norm_eq_abs] at h

theorem p440_T_bd (f : BoundedContinuousFunction ℝ ℝ) (x : ℝ) :
    ‖-1/4 + ∫ t in (-1/4 : ℝ)..(p440_c x), f (f t)‖ ≤ 1/4 + ‖f‖ * (7/20) := by
  have h1 := p440_int_bd (fun t => f (f t)) ‖f‖
    (fun t => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm (f t)) (-1/4) (p440_c x)
  have h3 : ‖f‖ * |p440_c x - (-1/4)| ≤ ‖f‖ * (7/20) :=
    mul_le_mul_of_nonneg_left (p440_c_bd x) (norm_nonneg f)
  obtain ⟨l, u⟩ := abs_le.mp (h1.trans h3)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

noncomputable def p440_T (f : BoundedContinuousFunction ℝ ℝ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => -1/4 + ∫ t in (-1/4 : ℝ)..(p440_c x), f (f t))
    (continuous_const.add ((intervalIntegral.continuous_primitive
      (fun a b => (p440_ff_cont f).intervalIntegrable a b) (-1/4)).comp p440_c_cont))
    (1/4 + ‖f‖ * (7/20)) (p440_T_bd f)

theorem p440_T_apply (f : BoundedContinuousFunction ℝ ℝ) (x : ℝ) :
    p440_T f x = -1/4 + ∫ t in (-1/4 : ℝ)..(p440_c x), f (f t) := rfl

def p440_s : Set (BoundedContinuousFunction ℝ ℝ) :=
  (⋂ x : ℝ, {f | f x ∈ Set.Icc (-1/2 : ℝ) 0}) ∩
    ⋂ x : ℝ, ⋂ y : ℝ, {f | |f x - f y| ≤ 1/2 * |x - y|}

theorem p440_s_mem (f : BoundedContinuousFunction ℝ ℝ) :
    f ∈ p440_s ↔ (∀ x, -1/2 ≤ f x ∧ f x ≤ 0) ∧ ∀ x y, |f x - f y| ≤ 1/2 * |x - y| := by
  unfold p440_s
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_Icc]

theorem p440_s_closed : IsClosed p440_s := by
  unfold p440_s
  refine IsClosed.inter (isClosed_iInter fun x => ?_)
    (isClosed_iInter fun x => isClosed_iInter fun y => ?_)
  · exact isClosed_Icc.preimage (BoundedContinuousFunction.lipschitz_eval_const x).continuous
  · exact isClosed_le (continuous_abs.comp
      (((BoundedContinuousFunction.lipschitz_eval_const x).continuous).sub
        ((BoundedContinuousFunction.lipschitz_eval_const y).continuous))) continuous_const

theorem p440_T_maps : Set.MapsTo p440_T p440_s p440_s := by
  intro f hf
  rw [p440_s_mem] at hf ⊢
  obtain ⟨hr, hl⟩ := hf
  have hb : ∀ t, |f (f t)| ≤ 1/2 := fun t => by
    rw [abs_le]
    constructor <;> linarith [(hr (f t)).1, (hr (f t)).2]
  constructor
  · intro x
    rw [p440_T_apply]
    have h1 := p440_int_bd (fun t => f (f t)) (1/2) hb (-1/4) (p440_c x)
    have h2 := p440_c_bd x
    obtain ⟨l, u⟩ := abs_le.mp h1
    constructor <;> linarith
  · intro x y
    rw [p440_T_apply, p440_T_apply]
    have hi : ∀ a b : ℝ, IntervalIntegrable (fun t => f (f t)) MeasureTheory.volume a b :=
      fun a b => (p440_ff_cont f).intervalIntegrable a b
    have e : (-1/4 + ∫ t in (-1/4 : ℝ)..(p440_c x), f (f t))
        - (-1/4 + ∫ t in (-1/4 : ℝ)..(p440_c y), f (f t))
        = ∫ t in (p440_c y)..(p440_c x), f (f t) := by
      rw [← intervalIntegral.integral_interval_sub_left (hi (-1/4) (p440_c x))
        (hi (-1/4) (p440_c y))]
      ring
    rw [e]
    have h1 := p440_int_bd (fun t => f (f t)) (1/2) hb (p440_c y) (p440_c x)
    have h2 := p440_c_lip x y
    linarith

theorem p440_T_contr (f g : BoundedContinuousFunction ℝ ℝ) (hf : f ∈ p440_s) :
    dist (p440_T f) (p440_T g) ≤ 21/40 * dist f g := by
  rw [p440_s_mem] at hf
  have hd : 0 ≤ dist f g := dist_nonneg
  refine (BoundedContinuousFunction.dist_le (mul_nonneg (by norm_num) hd)).mpr (fun x => ?_)
  rw [p440_T_apply, p440_T_apply, Real.dist_eq]
  have e : (-1/4 + ∫ t in (-1/4 : ℝ)..(p440_c x), f (f t))
      - (-1/4 + ∫ t in (-1/4 : ℝ)..(p440_c x), g (g t))
      = ∫ t in (-1/4 : ℝ)..(p440_c x), (f (f t) - g (g t)) := by
    rw [intervalIntegral.integral_sub ((p440_ff_cont f).intervalIntegrable _ _)
      ((p440_ff_cont g).intervalIntegrable _ _)]
    ring
  rw [e]
  have hb : ∀ t, |f (f t) - g (g t)| ≤ 3/2 * dist f g := by
    intro t
    have h1 := hf.2 (f t) (g t)
    have h2 : |f t - g t| ≤ dist f g := by
      rw [← Real.dist_eq]
      exact BoundedContinuousFunction.dist_coe_le_dist t
    have h3 : |f (g t) - g (g t)| ≤ dist f g := by
      rw [← Real.dist_eq]
      exact BoundedContinuousFunction.dist_coe_le_dist (g t)
    have h4 : f (f t) - g (g t) = (f (f t) - f (g t)) + (f (g t) - g (g t)) := by ring
    rw [h4]
    exact (abs_add_le _ _).trans (by linarith)
  have h1 := p440_int_bd (fun t => f (f t) - g (g t)) (3/2 * dist f g) hb (-1/4) (p440_c x)
  have h3 := mul_le_mul_of_nonneg_left (p440_c_bd x) hd
  linarith

theorem p440_local : ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, -1/2 ≤ f x ∧ f x ≤ -3/40) ∧
    f (-1/4) = -1/4 ∧ ∀ x, -3/5 < x → x < 1/10 → HasDerivAt f (f (f x)) x := by
  have e : ((21/40 : NNReal) : ℝ) = 21/40 := by norm_num
  have hK : ContractingWith (21/40 : NNReal)
      (p440_T_maps.restrict p440_T p440_s p440_s) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    · rw [← NNReal.coe_lt_coe, e, NNReal.coe_one]
      norm_num
    · rw [e]
      exact p440_T_contr a.1 b.1 a.2
  have h0 : (0 : BoundedContinuousFunction ℝ ℝ) ∈ p440_s := by
    rw [p440_s_mem]
    refine ⟨fun x => ?_, fun x y => ?_⟩
    · show -1/2 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0
      norm_num
    · show |(0 : ℝ) - 0| ≤ 1/2 * |x - y|
      rw [sub_zero, abs_zero]
      positivity
  obtain ⟨f, hfs, hfix, -⟩ := ContractingWith.exists_fixedPoint' p440_s_closed.isComplete
    p440_T_maps hK h0 (edist_ne_top _ _)
  have hfx : ∀ x, f x = -1/4 + ∫ t in (-1/4 : ℝ)..(p440_c x), f (f t) := fun x => by
    have h := congrArg (fun g : BoundedContinuousFunction ℝ ℝ => g x) hfix
    exact h.symm
  rw [p440_s_mem] at hfs
  have hb : ∀ t, |f (f t)| ≤ 1/2 := fun t => by
    rw [abs_le]
    constructor <;> linarith [(hfs.1 (f t)).1, (hfs.1 (f t)).2]
  have hffc : Continuous fun t => f (f t) := p440_ff_cont f
  refine ⟨f, f.continuous, fun x => ?_, ?_, fun x h1 h2 => ?_⟩
  · have h1 := p440_int_bd (fun t => f (f t)) (1/2) hb (-1/4) (p440_c x)
    have h2 := p440_c_bd x
    obtain ⟨l, u⟩ := abs_le.mp h1
    rw [hfx x]
    constructor <;> linarith
  · rw [hfx (-1/4), p440_c_id (-1/4) (by norm_num) (by norm_num), intervalIntegral.integral_same,
      add_zero]
  · have hder : HasDerivAt (fun y => -1/4 + ∫ t in (-1/4 : ℝ)..y, f (f t)) (f (f x)) x :=
      ((intervalIntegral.integral_hasStrictDerivAt_right (hffc.intervalIntegrable _ _)
        (hffc.stronglyMeasurableAtFilter _ _) hffc.continuousAt).hasDerivAt).const_add (-1/4)
    refine hder.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h1 h2] with y hy
    rw [hfx y, p440_c_id y hy.1.le hy.2.le]

-- MODULE 3: inverse quadrature and the general extension lemmas
noncomputable def p440_G (F : ℝ → ℝ) (y : ℝ) : ℝ := -1/4 + ∫ t in (-1/4 : ℝ)..y, (F t)⁻¹

open Classical in
noncomputable def p440_ext (F : ℝ → ℝ) (J : Set ℝ) (x : ℝ) : ℝ :=
  if h : ∃ y, y ∈ J ∧ p440_G F y = x then Classical.choose h else F x

structure p440_H (F : ℝ → ℝ) (U : Set ℝ) : Prop where
  op : IsOpen U
  oc : U.OrdConnected
  mem : (-1/4 : ℝ) ∈ U
  cont : ContinuousOn F U
  neg : ∀ y ∈ U, F y < 0

theorem p440_G_p (F : ℝ → ℝ) : p440_G F (-1/4) = -1/4 := by
  unfold p440_G
  rw [intervalIntegral.integral_same, add_zero]

theorem p440_G_deriv {F : ℝ → ℝ} {U : Set ℝ} (H : p440_H F U) (y : ℝ) (hy : y ∈ U) :
    HasStrictDerivAt (p440_G F) (F y)⁻¹ y := by
  have hc : ContinuousOn (fun t => (F t)⁻¹) U := H.cont.inv₀ (fun t ht => (H.neg t ht).ne)
  have h1 : IntervalIntegrable (fun t => (F t)⁻¹) MeasureTheory.volume (-1/4) y :=
    (hc.mono (H.oc.uIcc_subset H.mem hy)).intervalIntegrable
  have h2 := intervalIntegral.integral_hasStrictDerivAt_right h1
    (ContinuousOn.stronglyMeasurableAtFilter H.op hc y hy) (hc.continuousAt (H.op.mem_nhds hy))
  exact h2.const_add (-1/4)

theorem p440_G_anti {F : ℝ → ℝ} {U : Set ℝ} (H : p440_H F U) : StrictAntiOn (p440_G F) U := by
  refine strictAntiOn_of_deriv_neg H.oc.convex
    (fun y hy => ((p440_G_deriv H y hy).hasDerivAt.continuousAt).continuousWithinAt)
    (fun y hy => ?_)
  rw [(p440_G_deriv H y (interior_subset hy)).hasDerivAt.deriv]
  exact inv_lt_zero.mpr (H.neg y (interior_subset hy))

theorem p440_ext_inv {F : ℝ → ℝ} {U : Set ℝ} (H : p440_H F U) (J : Set ℝ) (hJ : J ⊆ U)
    (y : ℝ) (hy : y ∈ J) : p440_ext F J (p440_G F y) = y := by
  have h : ∃ z, z ∈ J ∧ p440_G F z = p440_G F y := ⟨y, hy, rfl⟩
  unfold p440_ext
  rw [dif_pos h]
  exact (p440_G_anti H).injOn (hJ (Classical.choose_spec h).1) (hJ hy) (Classical.choose_spec h).2

theorem p440_ext_out (F : ℝ → ℝ) (J : Set ℝ) (x : ℝ) (h : ∀ y ∈ J, p440_G F y ≠ x) :
    p440_ext F J x = F x := by
  unfold p440_ext
  rw [dif_neg]
  rintro ⟨y, hy, hx⟩
  exact h y hy hx

theorem p440_ext_deriv {F : ℝ → ℝ} {U : Set ℝ} (H : p440_H F U) (J : Set ℝ) (hJ : J ⊆ U)
    (y y₁ y₂ : ℝ) (h1 : y₁ < y) (h2 : y < y₂) (hsub : Set.Icc y₁ y₂ ⊆ J) :
    HasDerivAt (p440_ext F J) (F y) (p440_G F y) := by
  have hyJ : y ∈ J := hsub ⟨h1.le, h2.le⟩
  have h := (p440_G_deriv H y (hJ hyJ)).to_local_left_inverse
    (inv_ne_zero (H.neg y (hJ hyJ)).ne) (g := p440_ext F J)
    (by
      filter_upwards [Icc_mem_nhds h1 h2] with z hz
      exact p440_ext_inv H J hJ z (hsub hz))
  rw [inv_inv] at h
  exact h.hasDerivAt

theorem p440_ext_eq {F : ℝ → ℝ} {U : Set ℝ} (H : p440_H F U) (J : Set ℝ) (hJ : J ⊆ U)
    (D : Set ℝ) (hD : D.OrdConnected) (hpD : (-1/4 : ℝ) ∈ D) (hFp : F (-1/4) = -1/4)
    (hmap : ∀ x ∈ D, F x ∈ J) (hder : ∀ x ∈ D, HasDerivAt F (F (F x)) x)
    (x : ℝ) (hx : x ∈ D) : p440_G F (F x) = x ∧ p440_ext F J x = F x := by
  have hk : ∀ z ∈ D, HasDerivWithinAt (fun z => p440_G F (F z) - z) ((fun _ => (0 : ℝ)) z) D z := by
    intro z hz
    have hne : F (F z) ≠ 0 := (H.neg _ (hJ (hmap z hz))).ne
    have h1 := ((p440_G_deriv H (F z) (hJ (hmap z hz))).hasDerivAt.comp z (hder z hz)).sub
      (hasDerivAt_id' z)
    rw [inv_mul_cancel₀ hne, sub_self] at h1
    exact h1.hasDerivWithinAt
  have h2 : ‖(p440_G F (F x) - x) - (p440_G F (F (-1/4)) - (-1/4))‖ ≤ 0 * ‖x - (-1/4)‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hk (fun z _ => by rw [norm_zero])
      hD.convex hpD hx
  rw [zero_mul, norm_le_zero_iff, hFp, p440_G_p, sub_self, sub_zero, sub_eq_zero] at h2
  refine ⟨h2, ?_⟩
  have h3 := p440_ext_inv H J hJ (F x) (hmap x hx)
  rwa [h2] at h3

-- MODULE 4: stage 1, the global inverse of the first quadrature
theorem p440_stage1 : ∃ (F : ℝ → ℝ) (r : ℝ), r ≤ -3/4 ∧ F r = 0 ∧ F (-1/4) = -1/4 ∧
    StrictAnti F ∧ Continuous F ∧
    (∀ x, r < x → x ≤ 0 → -1/2 < F x ∧ HasDerivAt F (F (F x)) x) ∧
    (∀ x, r ≤ x → -2 * F x ≤ x - r) ∧ p440_G F 0 = r := by
  obtain ⟨f, hfc, hfr, hfp, hfd⟩ := p440_local
  have H : p440_H f Set.univ := ⟨isOpen_univ, Set.ordConnected_univ, Set.mem_univ _,
    hfc.continuousOn, fun y _ => by linarith [(hfr y).2]⟩
  have hGd : ∀ y, HasDerivAt (p440_G f) (f y)⁻¹ y :=
    fun y => (p440_G_deriv H y (Set.mem_univ y)).hasDerivAt
  have hanti : StrictAnti (p440_G f) :=
    fun a b hab => p440_G_anti H (Set.mem_univ a) (Set.mem_univ b) hab
  have hφd : ∀ y, HasDerivAt (fun y => p440_G f y + 2 * y) ((f y)⁻¹ + 2 * 1) y :=
    fun y => (hGd y).add ((hasDerivAt_id' y).const_mul 2)
  have hφ : Antitone (fun y => p440_G f y + 2 * y) := by
    refine antitone_of_deriv_nonpos (fun y => (hφd y).differentiableAt) (fun y => ?_)
    rw [(hφd y).deriv]
    have h1 := (hfr y).1
    have h2 := (hfr y).2
    have h3 : (f y)⁻¹ ≤ (-1/2 : ℝ)⁻¹ := (inv_le_inv_of_neg (by linarith) (by norm_num)).mpr h1
    have e : (-1/2 : ℝ)⁻¹ = -2 := by norm_num
    rw [e] at h3
    linarith
  have hsurj : ∀ x, ∃ y, p440_G f y = x := by
    intro x
    have hY : (0 : ℝ) ≤ (|x| + |p440_G f 0|) / 2 + 1 := by positivity
    have h1 : p440_G f ((|x| + |p440_G f 0|) / 2 + 1) + 2 * ((|x| + |p440_G f 0|) / 2 + 1)
        ≤ p440_G f 0 + 2 * 0 := hφ hY
    have h2 : p440_G f 0 + 2 * 0 ≤ p440_G f (-((|x| + |p440_G f 0|) / 2 + 1))
        + 2 * (-((|x| + |p440_G f 0|) / 2 + 1)) := hφ (neg_nonpos.mpr hY)
    have h3 := intermediate_value_Icc'
      (show -((|x| + |p440_G f 0|) / 2 + 1) ≤ (|x| + |p440_G f 0|) / 2 + 1 by linarith)
      (f := p440_G f) (fun y _ => (hGd y).continuousAt.continuousWithinAt)
    have h4 : x ∈ Set.Icc (p440_G f ((|x| + |p440_G f 0|) / 2 + 1))
        (p440_G f (-((|x| + |p440_G f 0|) / 2 + 1))) := by
      have a1 := le_abs_self x
      have a2 := neg_abs_le x
      have a3 := le_abs_self (p440_G f 0)
      have a4 := neg_abs_le (p440_G f 0)
      constructor <;> linarith
    obtain ⟨y, _, hy⟩ := h3 h4
    exact ⟨y, hy⟩
  have hinv : ∀ y, p440_ext f Set.univ (p440_G f y) = y :=
    fun y => p440_ext_inv H Set.univ (Set.subset_univ _) y (Set.mem_univ y)
  have hGF : ∀ x, p440_G f (p440_ext f Set.univ x) = x := by
    intro x
    obtain ⟨y, hy⟩ := hsurj x
    rw [← hy, hinv y]
  have hFanti : StrictAnti (p440_ext f Set.univ) := by
    intro a b hab
    by_contra hcon
    have h1 : p440_ext f Set.univ a ≤ p440_ext f Set.univ b := not_lt.mp hcon
    have h2 := hanti.antitone h1
    rw [hGF, hGF] at h2
    linarith
  have hFd : ∀ x, HasDerivAt (p440_ext f Set.univ) (f (p440_ext f Set.univ x)) x := by
    intro x
    have h := p440_ext_deriv H Set.univ (Set.subset_univ _) (p440_ext f Set.univ x)
      (p440_ext f Set.univ x - 1) (p440_ext f Set.univ x + 1) (by linarith) (by linarith)
      (Set.subset_univ _)
    rwa [hGF] at h
  have hFf : ∀ x, -1/2 ≤ x → x ≤ 0 → p440_ext f Set.univ x = f x := by
    intro x h1 h2
    exact (p440_ext_eq H Set.univ (Set.subset_univ _) (Set.Icc (-1/2 : ℝ) 0) Set.ordConnected_Icc
      ⟨by norm_num, by norm_num⟩ hfp (fun z _ => Set.mem_univ _)
      (fun z hz => hfd z (by linarith [hz.1]) (by linarith [hz.2])) x ⟨h1, h2⟩).2
  have hs : (1/4 : ℝ) ≤ p440_G f (-1/2) := by
    have h : p440_G f (-1/4) + 2 * (-1/4) ≤ p440_G f (-1/2) + 2 * (-1/2) :=
      hφ (by norm_num : (-1/2 : ℝ) ≤ -1/4)
    rw [p440_G_p] at h
    linarith
  refine ⟨p440_ext f Set.univ, p440_G f 0, ?_, hinv 0, ?_, hFanti,
    continuous_iff_continuousAt.mpr (fun x => (hFd x).continuousAt), ?_, ?_, ?_⟩
  · have h : p440_G f 0 + 2 * 0 ≤ p440_G f (-1/4) + 2 * (-1/4) :=
      hφ (by norm_num : (-1/4 : ℝ) ≤ 0)
    rw [p440_G_p] at h
    linarith
  · rw [hFf (-1/4) (by norm_num) (by norm_num)]
    exact hfp
  · intro x hx1 hx2
    have hneg : p440_ext f Set.univ x < 0 := by
      have h := hFanti hx1
      rwa [hinv 0] at h
    have hlow : -1/2 < p440_ext f Set.univ x := by
      have h2 := hFanti (show x < p440_G f (-1/2) by linarith)
      rwa [hinv] at h2
    refine ⟨hlow, ?_⟩
    have h := hFd x
    rwa [← hFf (p440_ext f Set.univ x) hlow.le hneg.le] at h
  · intro x hx
    have h0 : p440_ext f Set.univ x ≤ 0 := by
      have h := hFanti.antitone hx
      rwa [hinv 0] at h
    have h : p440_G f 0 + 2 * 0 ≤ p440_G f (p440_ext f Set.univ x) + 2 * p440_ext f Set.univ x :=
      hφ h0
    rw [hGF] at h
    linarith
  · unfold p440_G
    congr 1
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    show (p440_ext f Set.univ t)⁻¹ = (f t)⁻¹
    rw [hFf t (by linarith [ht.1]) ht.2]

-- MODULE 5: stage 2, the solution on the half-line to the right of its zero r
theorem p440_stage2 : ∃ (F : ℝ → ℝ) (r : ℝ), r ≤ -3/4 ∧ F (-1/4) = -1/4 ∧
    (∀ x, r < x → r < F x ∧ F x < 0 ∧ HasDerivAt F (F (F x)) x) ∧
    (∀ x, r < x → x ≤ -1/4 → -1/4 ≤ F x) := by
  obtain ⟨F, r, hr, hFr, hFp, hanti, hcont, hcore, hlip, hG0⟩ := p440_stage1
  have hneg : ∀ y, r < y → F y < 0 := fun y hy => by
    have h := hanti hy
    rwa [hFr] at h
  have H : p440_H F (Set.Ioi r) := ⟨isOpen_Ioi, Set.ordConnected_Ioi,
    show r < -1/4 by linarith, hcont.continuousOn, fun y hy => hneg y hy⟩
  have hJ : Set.Ioc r 0 ⊆ Set.Ioi r := fun y hy => hy.1
  have hD1 : ∀ x, r < x → x ≤ 0 → p440_ext F (Set.Ioc r 0) x = F x := fun x h1 h2 =>
    (p440_ext_eq H (Set.Ioc r 0) hJ (Set.Ioc r 0) Set.ordConnected_Ioc
      ⟨by linarith, by norm_num⟩ hFp
      (fun z hz => ⟨by linarith [(hcore z hz.1 hz.2).1], (hneg z hz.1).le⟩)
      (fun z hz => (hcore z hz.1 hz.2).2) x ⟨h1, h2⟩).2
  have hGd : ∀ y, r < y → HasDerivAt (p440_G F) (F y)⁻¹ y :=
    fun y hy => (p440_G_deriv H y hy).hasDerivAt
  have hkd : ∀ y, r < y → HasDerivAt (fun y => p440_G F y + 2 * Real.log (y - r))
      ((F y)⁻¹ + 2 * (1 / (y - r))) y := by
    intro y hy
    have h1 : HasDerivAt (fun y => y - r) 1 y := (hasDerivAt_id' y).sub_const r
    have h2 := h1.log (sub_pos.mpr hy).ne'
    exact (hGd y hy).add (h2.const_mul 2)
  have hk : AntitoneOn (fun y => p440_G F y + 2 * Real.log (y - r)) (Set.Ioi r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi r)
      (fun y hy => (hkd y hy).continuousAt.continuousWithinAt) (fun y hy => ?_) (fun y hy => ?_)
    · rw [interior_Ioi] at hy
      exact (hkd y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi] at hy
      rw [(hkd y hy).deriv]
      have h1 := hlip y (le_of_lt hy)
      have h2 := hneg y hy
      have h3 : 0 < y - r := sub_pos.mpr hy
      have h5 : 2 / (y - r) ≤ 1 / (-F y) := by
        rw [div_le_div_iff₀ h3 (by linarith)]
        linarith
      have h6 : (F y)⁻¹ = -(1 / (-F y)) := by rw [one_div, inv_neg, neg_neg]
      have h7 : 2 * (1 / (y - r)) = 2 / (y - r) := by ring
      rw [h6, h7]
      linarith
  have hblow : ∀ x : ℝ, ∃ y₁, r < y₁ ∧ y₁ ≤ -1/4 ∧ x ≤ p440_G F y₁ := by
    intro x
    have hpr : 0 < -1/4 - r := by linarith
    have he : 0 < Real.exp (-(|x| + 1)) := Real.exp_pos _
    have he1 : Real.exp (-(|x| + 1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := abs_nonneg x; linarith)
    have hpos := mul_pos hpr he
    have hy1 : (-1/4 - r) * Real.exp (-(|x| + 1)) ≤ (-1/4 - r) * 1 :=
      mul_le_mul_of_nonneg_left he1 hpr.le
    refine ⟨r + (-1/4 - r) * Real.exp (-(|x| + 1)), by linarith, by linarith, ?_⟩
    have h1 : p440_G F (-1/4) + 2 * Real.log (-1/4 - r)
        ≤ p440_G F (r + (-1/4 - r) * Real.exp (-(|x| + 1)))
          + 2 * Real.log (r + (-1/4 - r) * Real.exp (-(|x| + 1)) - r) :=
      hk (show r < r + (-1/4 - r) * Real.exp (-(|x| + 1)) by linarith)
        (show r < -1/4 by linarith) (by linarith)
    have h2 : r + (-1/4 - r) * Real.exp (-(|x| + 1)) - r
        = (-1/4 - r) * Real.exp (-(|x| + 1)) := by ring
    rw [h2, Real.log_mul hpr.ne' he.ne', Real.log_exp, p440_G_p] at h1
    have a1 := le_abs_self x
    have a2 := abs_nonneg x
    linarith
  have hD3 : ∀ x, r < x → ∃ y, r < y ∧ y < 0 ∧ p440_G F y = x := by
    intro x hx
    obtain ⟨y₁, h1, h2, h3⟩ := hblow x
    have hc : ContinuousOn (p440_G F) (Set.Icc y₁ 0) :=
      fun y hy => (hGd y (lt_of_lt_of_le h1 hy.1)).continuousAt.continuousWithinAt
    obtain ⟨y, hy, hyx⟩ := intermediate_value_Icc' (by linarith : y₁ ≤ 0) hc
      (show x ∈ Set.Icc (p440_G F 0) (p440_G F y₁) from ⟨by rw [hG0]; exact hx.le, h3⟩)
    refine ⟨y, lt_of_lt_of_le h1 hy.1, lt_of_le_of_ne hy.2 ?_, hyx⟩
    intro h0
    rw [h0, hG0] at hyx
    linarith
  refine ⟨p440_ext F (Set.Ioc r 0), r, hr, ?_, ?_, ?_⟩
  · rw [hD1 (-1/4) (by linarith) (by norm_num)]
    exact hFp
  · intro x hx
    obtain ⟨y, hy1, hy2, hyx⟩ := hD3 x hx
    have hFx : p440_ext F (Set.Ioc r 0) x = y := by
      rw [← hyx]
      exact p440_ext_inv H _ hJ y ⟨hy1, hy2.le⟩
    refine ⟨by rw [hFx]; exact hy1, by rw [hFx]; exact hy2, ?_⟩
    have h := p440_ext_deriv H (Set.Ioc r 0) hJ y ((r + y) / 2) (y / 2) (by linarith) (by linarith)
      (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    rw [hyx] at h
    rw [hFx, hD1 y hy1 hy2.le]
    exact h
  · intro x h1 h2
    rw [hD1 x h1 (by linarith)]
    have h := hanti.antitone h2
    rwa [hFp] at h

-- MODULE 6: stage 3, the solution on the whole real line
theorem p440_global : ∃ F : ℝ → ℝ, (∀ x, HasDerivAt F (F (F x)) x) ∧ F (-1/4) = -1/4 := by
  obtain ⟨F, r, hr, hFp, hcore, hge⟩ := p440_stage2
  have hrp : r < -1/4 := by linarith
  have hr0 : r < 0 := by linarith
  have H : p440_H F (Set.Ioi r) := ⟨isOpen_Ioi, Set.ordConnected_Ioi, hrp,
    fun y hy => (hcore y hy).2.2.continuousAt.continuousWithinAt, fun y hy => (hcore y hy).2.1⟩
  have hJ : Set.Ici (-1/4 : ℝ) ⊆ Set.Ioi r := fun y hy => lt_of_lt_of_le hrp hy
  have hGd : ∀ y, r < y → HasDerivAt (p440_G F) (F y)⁻¹ y :=
    fun y hy => (p440_G_deriv H y hy).hasDerivAt
  have hE1 : ∀ x, r < x → x ≤ -1/4 → p440_ext F (Set.Ici (-1/4)) x = F x := fun x h1 h2 =>
    (p440_ext_eq H _ hJ (Set.Ioc r (-1/4)) Set.ordConnected_Ioc ⟨hrp, le_rfl⟩ hFp
      (fun z hz => hge z hz.1 hz.2) (fun z hz => (hcore z hz.1).2.2) x ⟨h1, h2⟩).2
  have hE2 : ∀ x, -1/4 < x → p440_ext F (Set.Ici (-1/4)) x = F x := by
    intro x hx
    refine p440_ext_out F _ x (fun y hy => ?_)
    have h := (p440_G_anti H).antitoneOn (show (-1/4 : ℝ) ∈ Set.Ioi r from hrp) (hJ hy) hy
    rw [p440_G_p] at h
    exact ne_of_lt (lt_of_le_of_lt h hx)
  have hE : ∀ x, r < x → p440_ext F (Set.Ici (-1/4)) x = F x := fun x hx => by
    rcases le_or_gt x (-1/4) with h | h
    · exact hE1 x hx h
    · exact hE2 x h
  have hkd : ∀ y, r < y → HasDerivAt (fun y => p440_G F y - y / r) ((F y)⁻¹ - 1 / r) y :=
    fun y hy => (hGd y hy).sub ((hasDerivAt_id' y).div_const r)
  have hk : AntitoneOn (fun y => p440_G F y - y / r) (Set.Ioi r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi r)
      (fun y hy => (hkd y hy).continuousAt.continuousWithinAt) (fun y hy => ?_) (fun y hy => ?_)
    · rw [interior_Ioi] at hy
      exact (hkd y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi] at hy
      rw [(hkd y hy).deriv]
      have h1 := (hcore y hy).1
      have h2 := (hcore y hy).2.1
      have h3 : (F y)⁻¹ ≤ r⁻¹ := (inv_le_inv_of_neg h2 hr0).mpr h1.le
      rw [one_div]
      linarith
  have hsurj : ∀ x, x < -1/4 → ∃ y, -1/4 < y ∧ p440_G F y = x := by
    intro x hx
    have hprod : 0 < r * (x - -1/4) := mul_pos_of_neg_of_neg hr0 (by linarith)
    have hy2 : (-1/4 : ℝ) < -1/4 + r * (x - -1/4) := by linarith
    have h1 : p440_G F (-1/4 + r * (x - -1/4)) - (-1/4 + r * (x - -1/4)) / r
        ≤ p440_G F (-1/4) - (-1/4) / r :=
      hk (show r < -1/4 from hrp) (show r < -1/4 + r * (x - -1/4) by linarith) hy2.le
    have h2 : (-1/4 + r * (x - -1/4)) / r = (-1/4) / r + (x - -1/4) := by
      rw [add_div, mul_div_cancel_left₀ _ hr0.ne]
    rw [p440_G_p, h2] at h1
    have hc : ContinuousOn (p440_G F) (Set.Icc (-1/4) (-1/4 + r * (x - -1/4))) :=
      fun y hy => (hGd y (lt_of_lt_of_le hrp hy.1)).continuousAt.continuousWithinAt
    obtain ⟨y, hy, hyx⟩ := intermediate_value_Icc' hy2.le hc
      (show x ∈ Set.Icc (p440_G F (-1/4 + r * (x - -1/4))) (p440_G F (-1/4)) from
        ⟨by linarith, by rw [p440_G_p]; exact hx.le⟩)
    refine ⟨y, lt_of_le_of_ne hy.1 ?_, hyx⟩
    intro h0
    rw [← h0, p440_G_p] at hyx
    linarith
  refine ⟨p440_ext F (Set.Ici (-1/4)), fun x => ?_, by rw [hE (-1/4) hrp]; exact hFp⟩
  rcases lt_or_ge r x with hx | hx
  · have hd := (hcore x hx).2.2
    have hev : p440_ext F (Set.Ici (-1/4)) =ᶠ[nhds x] F := by
      filter_upwards [Ioi_mem_nhds hx] with z hz using hE z hz
    have h := hd.congr_of_eventuallyEq hev
    rw [hE x hx, hE (F x) (hcore x hx).1]
    exact h
  · obtain ⟨y, hy, hyx⟩ := hsurj x (by linarith)
    have hFx : p440_ext F (Set.Ici (-1/4)) x = y := by
      rw [← hyx]
      exact p440_ext_inv H _ hJ y hy.le
    have h := p440_ext_deriv H (Set.Ici (-1/4)) hJ y (-1/4) (y + 1) hy (by linarith)
      (fun z hz => hz.1)
    rw [hyx] at h
    rw [hFx, hE y (by linarith)]
    exact h

end Mo234984Corrected

open OMA.S_mo_234984 Mo234984Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_234984.main := by
  refine ⟨p440_nopos, ?_⟩
  obtain ⟨F, hF, hp⟩ := p440_global
  refine ⟨F, fun x => (hF x).differentiableAt, fun x => (hF x).deriv, -1/4, ?_⟩
  rw [hp]
  norm_num
