import OMAStatements.S_mo_357871

import Mathlib

/-!
# MO 357871: testing along C¹ curves is equivalent; the interpolation claim is false

Refutation (X = ℝ): t_n = 1/(n+1), xs_n = (−1)^n t_n → 0. A C¹ function g with g(t_n) = t_n xs_n has secant slopes
of absolute value ≥ 1 on [t_(n+1), t_n], so |g'| ≥ 1 at points tending to 0, against g'(0) = 0.
Equivalence (argument of JavaStudentAlex, issue 388421). (1) ⇒ (2): apply (1) to t_n = ±u_n and the
difference quotients of g. (2) ⇒ (1): if the quotient does not tend to A x, pick bad times s_j with
s_(j+1) < s_j/2 and directions y_j → x, and build g(t) = c + t x + Σ_j s_j b(t/s_j) (y_j − x) with a C¹ bump b
supported in [3/4, 5/4], b(1) = 1. The supports are disjoint; g is C¹ with g'(0) = x (at 0 the correction is a
bounded scalar times y_j − x → 0) and g(s_j) = c + s_j y_j, so (2) along s_j gives a contradiction.
-/

namespace Mo357871Corrected
open OMA.S_mo_357871 Filter Topology

theorem p485_bridge {X : Type} [AddCommGroup X] [TopologicalSpace X] [Module ℝ X] [ContinuousSMul ℝ X]
    (g : ℝ → X) (v : X) (s : ℝ) :
    HasDerivAt g v s ↔
      Filter.Tendsto (fun t : ℝ => (t - s)⁻¹ • (g t - g s - (t - s) • v)) (nhds s) (nhds 0) := by
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS]
  have h0 : ∀ᶠ t in nhds s, t - s = 0 → g t - g s - (ContinuousLinearMap.toSpanSingleton ℝ v) (t - s) = 0 := by
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    have hts : t = s := sub_eq_zero.mp ht
    rw [hts, sub_self, sub_self, map_zero, sub_zero]
  rw [Asymptotics.isLittleOTVS_iff_tendsto_inv_smul h0]
  have he : ∀ t : ℝ, (ContinuousLinearMap.toSpanSingleton ℝ v) (t - s) = (t - s) • v := fun t =>
    ContinuousLinearMap.toSpanSingleton_apply ℝ v (t - s)
  simp only [he]

theorem p485_slope {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [Module ℝ X]
    [ContinuousSMul ℝ X] (g : ℝ → X) (v : X) (h : HasDerivAt g v 0) :
    Filter.Tendsto (fun t : ℝ => t⁻¹ • (g t - g 0)) (nhdsWithin 0 {0}ᶜ) (nhds v) := by
  have h1 := ((p485_bridge g v 0).mp h).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h2 : Filter.Tendsto (fun t : ℝ => (t - 0)⁻¹ • (g t - g 0 - (t - 0) • v) + v) (nhdsWithin 0 {0}ᶜ)
      (nhds (0 + v)) := h1.add tendsto_const_nhds
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  rw [sub_zero, smul_sub, inv_smul_smul₀ ht0, sub_add_cancel]

theorem p485_bump : ∃ b b' : ℝ → ℝ, (∀ u, HasDerivAt b (b' u) u) ∧ Continuous b' ∧ b 1 = 1 ∧
    (∀ u, ¬ (3 / 4 ≤ u ∧ u ≤ 5 / 4) → b u = 0 ∧ b' u = 0) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u, |b u| ≤ C ∧ |b' u| ≤ C := by
  let φ : ContDiffBump (1 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hcd : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff
  have hcont : Continuous (deriv (φ : ℝ → ℝ)) := hcd.continuous_deriv le_rfl
  have hz : ∀ u : ℝ, ¬ (3 / 4 ≤ u ∧ u ≤ 5 / 4) → φ u = 0 ∧ deriv (φ : ℝ → ℝ) u = 0 := by
    intro u hu
    have hnot : u ∉ Metric.closedBall (1 : ℝ) (1 / 4) := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      intro h
      exact hu ⟨by linarith [h.1], by linarith [h.2]⟩
    have hts : u ∉ tsupport (φ : ℝ → ℝ) := by
      rw [φ.tsupport_eq]
      exact hnot
    exact ⟨image_eq_zero_of_notMem_tsupport hts, deriv_of_notMem_tsupport hts⟩
  obtain ⟨C0, hC0⟩ := (isCompact_Icc (a := (3 / 4 : ℝ)) (b := 5 / 4)).exists_bound_of_continuousOn
    hcont.continuousOn
  have h1 : (φ : ℝ → ℝ) 1 = 1 :=
    φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 8))
  refine ⟨φ, deriv φ, fun u => (hcd.differentiable one_ne_zero u).hasDerivAt, hcont, h1, hz, max C0 1,
    le_max_right _ _, fun u => ⟨?_, ?_⟩⟩
  · rw [abs_of_nonneg φ.nonneg]
    exact le_trans φ.le_one (le_max_right _ _)
  · by_cases hu : 3 / 4 ≤ u ∧ u ≤ 5 / 4
    · exact le_trans (hC0 u hu) (le_max_left _ _)
    · rw [(hz u hu).2, abs_zero]
      exact le_trans zero_le_one (le_max_right _ _)

theorem p485_refute : ¬ (∀ (X : Type) [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [Module ℝ X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [T2Space X]
    (t : ℕ → ℝ) (xs : ℕ → X) (x : X),
    Function.Injective t → (∀ n, 0 < t n) → Tendsto t atTop (𝓝 0) →
    Tendsto xs atTop (𝓝 x) →
    ∃ g g' : ℝ → X, Continuous g' ∧ (∀ s, HasDerivAt g (g' s) s) ∧
      (∀ n, g (t n) = t n • xs n) ∧ g' 0 = x) := by
  intro H
  have hpos : ∀ n : ℕ, 0 < ((n : ℝ) + 1)⁻¹ := fun n => inv_pos.mpr (by positivity)
  have hinj : Function.Injective (fun n : ℕ => ((n : ℝ) + 1)⁻¹) := by
    intro a b hab
    have hab' : ((a : ℝ) + 1)⁻¹ = ((b : ℝ) + 1)⁻¹ := hab
    exact Nat.cast_injective (add_right_cancel (inv_injective hab'))
  have htend : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simp only [one_div] at h
    exact h
  have hxs : Filter.Tendsto (fun n : ℕ => (-1 : ℝ) ^ n * ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun n => ?_) htend
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (hpos n)]
  obtain ⟨g, g', hc, hd, hg, h0⟩ := H ℝ (fun n : ℕ => ((n : ℝ) + 1)⁻¹)
    (fun n : ℕ => (-1 : ℝ) ^ n * ((n : ℝ) + 1)⁻¹) 0 hinj hpos htend hxs
  have key : ∀ n : ℕ, ∃ ξ : ℝ, 0 < ξ ∧ ξ < ((n : ℝ) + 1)⁻¹ ∧ 1 ≤ |g' ξ| := by
    intro n
    have hgb : g (((n : ℝ) + 1)⁻¹) = ((n : ℝ) + 1)⁻¹ * ((-1 : ℝ) ^ n * ((n : ℝ) + 1)⁻¹) := hg n
    have hga : g ((((n + 1 : ℕ) : ℝ) + 1)⁻¹) =
        (((n + 1 : ℕ) : ℝ) + 1)⁻¹ * ((-1 : ℝ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) + 1)⁻¹) := hg (n + 1)
    have hapos := hpos (n + 1)
    have hbpos := hpos n
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hcast : (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast] at hga hapos
    have hab : ((n : ℝ) + 2)⁻¹ < ((n : ℝ) + 1)⁻¹ := by
      apply inv_strictAnti₀ (by positivity)
      linarith
    have hprod : ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ = ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 2)⁻¹ := by
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
    obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope g g' hab
      (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => hd y)
    refine ⟨ξ, lt_trans hapos hξ.1, hξ.2, ?_⟩
    rw [hξe, hgb, hga, pow_succ, abs_div, le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hab.ne')), one_mul,
      abs_of_pos (sub_pos.mpr hab), hprod]
    generalize ((n : ℝ) + 1)⁻¹ = p at *
    generalize ((n : ℝ) + 2)⁻¹ = q at *
    rcases neg_one_pow_eq_or ℝ n with he | he
    · rw [he]
      have : p * (1 * p) - q * (1 * -1 * q) = p * p + q * q := by ring
      rw [this, abs_of_pos (by positivity)]
      nlinarith
    · rw [he]
      have : p * (-1 * p) - q * (-1 * -1 * q) = -(p * p + q * q) := by ring
      rw [this, abs_neg, abs_of_pos (by positivity)]
      nlinarith
  choose ξ hξ using key
  have hξ0 : Filter.Tendsto ξ Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend (fun n => (hξ n).1.le)
      (fun n => (hξ n).2.1.le)
  have hlim : Filter.Tendsto (fun n => |g' (ξ n)|) Filter.atTop (nhds |g' 0|) :=
    ((hc.tendsto 0).comp hξ0).abs
  have hge : (1 : ℝ) ≤ |g' 0| := ge_of_tendsto' hlim (fun n => (hξ n).2.2)
  rw [h0, abs_zero] at hge
  exact absurd hge (by norm_num)

theorem p485_fwd_seq (X : Type) [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [Module ℝ X] [ContinuousSMul ℝ X] (f : X → ℝ) (c : X) (A : X →L[ℝ] ℝ)
    (h1 : ∀ (t : ℕ → ℝ) (xs : ℕ → X) (x : X), (∀ n, 0 < t n) → Filter.Tendsto t Filter.atTop (nhds 0) →
        Filter.Tendsto xs Filter.atTop (nhds x) →
        Filter.Tendsto (fun n => (f (c + t n • xs n) - f c) / t n) Filter.atTop (nhds (A x)))
    (g : ℝ → X) (v : X) (hd : HasDerivAt g v 0) (hg0 : g 0 = c) (σ : ℝ) (hσ : σ * σ = 1) (u : ℕ → ℝ)
    (hu : Filter.Tendsto u Filter.atTop (nhds 0)) (hpos : ∀ n, 0 < σ * u n) :
    Filter.Tendsto (fun n => (f (g (u n)) - f c) / u n) Filter.atTop (nhds (A v)) := by
  have hσ0 : σ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hσ
    exact zero_ne_one hσ
  have hne : ∀ n, u n ≠ 0 := by
    intro n h
    have := hpos n
    rw [h, mul_zero] at this
    exact lt_irrefl _ this
  have hu' : Filter.Tendsto u Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, Filter.Eventually.of_forall hne⟩
  have hx : Filter.Tendsto (fun n => (u n)⁻¹ • (g (u n) - g 0)) Filter.atTop (nhds v) :=
    (p485_slope g v hd).comp hu'
  have hxs : Filter.Tendsto (fun n => σ • ((u n)⁻¹ • (g (u n) - g 0))) Filter.atTop (nhds (σ • v)) :=
    hx.const_smul σ
  have ht : Filter.Tendsto (fun n => σ * u n) Filter.atTop (nhds 0) := by
    have := hu.const_mul σ
    rw [mul_zero] at this
    exact this
  have h2 := (h1 (fun n => σ * u n) (fun n => σ • ((u n)⁻¹ • (g (u n) - g 0))) (σ • v) hpos ht hxs).const_mul σ
  have hlim : σ * A (σ • v) = A v := by
    rw [map_smul, smul_eq_mul, ← mul_assoc, hσ, one_mul]
  rw [hlim] at h2
  refine h2.congr (fun n => ?_)
  show σ * ((f (c + (σ * u n) • σ • (u n)⁻¹ • (g (u n) - g 0)) - f c) / (σ * u n)) = (f (g (u n)) - f c) / u n
  have e : σ * u n * σ * (u n)⁻¹ = 1 := by
    have : σ * u n * σ * (u n)⁻¹ = (σ * σ) * (u n * (u n)⁻¹) := by ring
    rw [this, hσ, mul_inv_cancel₀ (hne n), one_mul]
  rw [smul_smul, smul_smul, e, one_smul, hg0, add_sub_cancel, ← mul_div_assoc, mul_div_mul_left _ _ hσ0]

theorem p485_fwd (X : Type) [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [Module ℝ X] [ContinuousSMul ℝ X] (f : X → ℝ) (c : X) (A : X →L[ℝ] ℝ)
    (h1 : ∀ (t : ℕ → ℝ) (xs : ℕ → X) (x : X), (∀ n, 0 < t n) → Filter.Tendsto t Filter.atTop (nhds 0) →
        Filter.Tendsto xs Filter.atTop (nhds x) →
        Filter.Tendsto (fun n => (f (c + t n • xs n) - f c) / t n) Filter.atTop (nhds (A x)))
    (g : ℝ → X) (v : X) (hd : HasDerivAt g v 0) (hg0 : g 0 = c) :
    HasDerivAt (f ∘ g) (A v) 0 := by
  rw [hasDerivAt_iff_tendsto_slope, ← nhdsLT_sup_nhdsGT, Filter.tendsto_sup]
  constructor
  · apply Filter.tendsto_of_seq_tendsto
    intro u hu
    obtain ⟨hu0, hev⟩ := tendsto_nhdsWithin_iff.mp hu
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    have hs := p485_fwd_seq X f c A h1 g v hd hg0 (-1) (by norm_num) (fun n => u (n + N))
      ((Filter.tendsto_add_atTop_iff_nat N).mpr hu0) (fun n => by
        have h' : u (n + N) < 0 := hN (n + N) (Nat.le_add_left N n)
        linarith)
    refine (Filter.tendsto_add_atTop_iff_nat N).mp ?_
    refine hs.congr (fun n => ?_)
    rw [Function.comp_apply, slope_def_field, sub_zero, Function.comp_apply, Function.comp_apply, hg0]
  · apply Filter.tendsto_of_seq_tendsto
    intro u hu
    obtain ⟨hu0, hev⟩ := tendsto_nhdsWithin_iff.mp hu
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    have hs := p485_fwd_seq X f c A h1 g v hd hg0 1 (by norm_num) (fun n => u (n + N))
      ((Filter.tendsto_add_atTop_iff_nat N).mpr hu0) (fun n => by
        have h' : 0 < u (n + N) := hN (n + N) (Nat.le_add_left N n)
        linarith)
    refine (Filter.tendsto_add_atTop_iff_nat N).mp ?_
    refine hs.congr (fun n => ?_)
    rw [Function.comp_apply, slope_def_field, sub_zero, Function.comp_apply, Function.comp_apply, hg0]

theorem p485_gap (s : ℕ → ℝ) (hs : ∀ j, s (j + 1) < s j / 2) (hpos : ∀ j, 0 < s j) :
    ∀ j k : ℕ, j < k → 2 * s k < s j := by
  intro j k hjk
  induction k with
  | zero => exact absurd hjk (Nat.not_lt_zero j)
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with h | h
    · have h1 := ih h
      have h2 := hs k
      have h3 := hpos k
      linarith
    · rw [h]
      have h2 := hs k
      linarith

theorem p485_disj (s : ℕ → ℝ) (hs : ∀ j, s (j + 1) < s j / 2) (hpos : ∀ j, 0 < s j) (t : ℝ) (j k : ℕ)
    (hj : 3 * s j ≤ 4 * t ∧ 4 * t ≤ 5 * s j) (hk : 3 * s k ≤ 4 * t ∧ 4 * t ≤ 5 * s k) : j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exfalso
    have h1 := p485_gap s hs hpos j k h
    have h2 := hpos j
    linarith [hj.1, hk.2]
  · exact h
  · exfalso
    have h1 := p485_gap s hs hpos k j h
    have h2 := hpos k
    linarith [hk.1, hj.2]

theorem p485_local (s : ℕ → ℝ) (hs : ∀ j, s (j + 1) < s j / 2) (hpos : ∀ j, 0 < s j) (t0 : ℝ) (ht0 : t0 ≠ 0) :
    ∃ j : ℕ, ∀ᶠ t in nhds t0, ∀ k : ℕ, k ≠ j → ¬ (3 * s k ≤ 4 * t ∧ 4 * t ≤ 5 * s k) := by
  rcases lt_or_gt_of_ne ht0 with hneg | hp
  · refine ⟨0, ?_⟩
    filter_upwards [Iio_mem_nhds hneg] with t ht k _ hk
    have h1 := hpos k
    have ht' : t < 0 := ht
    linarith [hk.1]
  · by_cases hex : ∃ j : ℕ, 5 * s j < 8 * t0 ∧ 8 * t0 < 11 * s j
    · obtain ⟨j, hj1, hj2⟩ := hex
      refine ⟨j, ?_⟩
      have hmem : Set.Ioo (5 * s j / 8) (11 * s j / 8) ∈ nhds t0 :=
        Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [hmem] with t ht k hkj hk
      have ht1 : 5 * s j / 8 < t := ht.1
      have ht2 : t < 11 * s j / 8 := ht.2
      rcases lt_or_gt_of_ne hkj with h | h
      · have h1 := p485_gap s hs hpos k j h
        have h2 := hpos k
        linarith [hk.1]
      · have h1 := p485_gap s hs hpos j k h
        linarith [hk.2]
    · refine ⟨0, ?_⟩
      have hmem : Set.Ioo (10 * t0 / 11) (6 * t0 / 5) ∈ nhds t0 :=
        Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [hmem] with t ht k _ hk
      have ht1 : 10 * t0 / 11 < t := ht.1
      have ht2 : t < 6 * t0 / 5 := ht.2
      exact hex ⟨k, by linarith [hk.1], by linarith [hk.2]⟩

theorem p485_small {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [Module ℝ X]
    [ContinuousSMul ℝ X] (s : ℕ → ℝ) (hs : ∀ j, s (j + 1) < s j / 2) (hpos : ∀ j, 0 < s j) (w : ℕ → X)
    (hw : Filter.Tendsto w Filter.atTop (nhds 0)) (K : ℝ) (P : ℝ → X)
    (hP : ∀ t, P t = 0 ∨ ∃ (j : ℕ) (lam : ℝ), 3 * s j ≤ 4 * t ∧ |lam| ≤ K ∧ P t = lam • w j) :
    Filter.Tendsto P (nhds 0) (nhds 0) := by
  rw [(nhds_basis_balanced ℝ X).tendsto_right_iff]
  rintro V ⟨hV, hVb⟩
  have hK' : 0 < max K 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hw' : Filter.Tendsto (fun j => max K 1 • w j) Filter.atTop (nhds 0) := by
    have := hw.const_smul (max K 1)
    rw [smul_zero] at this
    exact this
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hw'.eventually_mem hV)
  have hmem : Set.Ioo (-(3 * s N / 4)) (3 * s N / 4) ∈ nhds (0 : ℝ) :=
    Ioo_mem_nhds (by linarith [hpos N]) (by linarith [hpos N])
  filter_upwards [hmem] with t ht
  show P t ∈ V
  have ht2 : t < 3 * s N / 4 := ht.2
  rcases hP t with h0 | ⟨j, lam, h1, h2, h3⟩
  · rw [h0]
    exact mem_of_mem_nhds hV
  · have hjN : N ≤ j := by
      by_contra hlt
      have h4 := p485_gap s hs hpos j N (not_le.mp hlt)
      linarith [hpos N]
    rw [h3]
    refine hVb.smul_mem_mono (hN j hjN) ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hK']
    exact le_trans h2 (le_max_left _ _)

theorem p485_extract (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (ht0 : Filter.Tendsto t Filter.atTop (nhds 0))
    (q : ℕ → ℝ) (a : ℝ) (hq : ¬ Filter.Tendsto q Filter.atTop (nhds a)) :
    ∃ (ε : ℝ) (φ : ℕ → ℕ), 0 < ε ∧ StrictMono φ ∧ (∀ j, ε ≤ |q (φ j) - a|) ∧
      ∀ j, t (φ (j + 1)) < t (φ j) / 2 := by
  rw [Metric.tendsto_atTop] at hq
  push Not at hq
  obtain ⟨ε, hε, hbad⟩ := hq
  have key : ∀ m : ℕ, ∃ n : ℕ, m < n ∧ ε ≤ |q n - a| ∧ t n < t m / 2 := by
    intro m
    obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp ht0) (t m / 2) (by linarith [ht m])
    obtain ⟨n, hn, hd⟩ := hbad (max N1 (m + 1))
    refine ⟨n, lt_of_lt_of_le (Nat.lt_succ_self m) (le_trans (le_max_right _ _) hn), ?_, ?_⟩
    · rw [← Real.dist_eq]
      exact hd
    · have h := hN1 n (le_trans (le_max_left _ _) hn)
      rw [Real.dist_eq, sub_zero, abs_of_pos (ht n)] at h
      exact h
  choose F hF using key
  refine ⟨ε, fun j => Nat.rec (motive := fun _ => ℕ) (F 0) (fun _ r => F r) j, hε,
    strictMono_nat_of_lt_succ (fun j => (hF _).1), ?_, fun j => (hF _).2.2⟩
  intro j
  cases j with
  | zero => exact (hF 0).2.1
  | succ j => exact (hF _).2.1

theorem p485_single {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [Module ℝ X]
    [ContinuousSMul ℝ X] (s : ℕ → ℝ) (w : ℕ → X) (L : ℕ → ℝ → ℝ)
    (hL : ∀ k t, ¬ (3 * s k ≤ 4 * t ∧ 4 * t ≤ 5 * s k) → L k t = 0) (t : ℝ) (j : ℕ)
    (h : ∀ k : ℕ, k ≠ j → ¬ (3 * s k ≤ 4 * t ∧ 4 * t ≤ 5 * s k)) :
    ∑' k, L k t • w k = L j t • w j :=
  tsum_eq_single j (fun k hk => by rw [hL k t (h k hk), zero_smul])

theorem p485_cases (s : ℕ → ℝ) (hs : ∀ j, s (j + 1) < s j / 2) (hpos : ∀ j, 0 < s j) (t : ℝ) :
    ∃ j : ℕ, ∀ k : ℕ, k ≠ j → ¬ (3 * s k ≤ 4 * t ∧ 4 * t ≤ 5 * s k) := by
  by_cases hex : ∃ j : ℕ, 3 * s j ≤ 4 * t ∧ 4 * t ≤ 5 * s j
  · obtain ⟨j, hj⟩ := hex
    exact ⟨j, fun k hk h => hk (p485_disj s hs hpos t k j h hj)⟩
  · exact ⟨0, fun k _ h => hex ⟨k, h⟩⟩

theorem p485_beta (b b' : ℝ → ℝ) (hb : ∀ u, HasDerivAt b (b' u) u) (σ : ℝ) (hσ : 0 < σ) (r : ℝ) :
    HasDerivAt (fun t : ℝ => σ * b (t / σ)) (b' (r / σ)) r := by
  have h1 : HasDerivAt (fun t : ℝ => t / σ) (1 / σ) r := (hasDerivAt_id r).div_const σ
  have h3 : HasDerivAt (fun t : ℝ => σ * b (t / σ)) (σ * (b' (r / σ) * (1 / σ))) r :=
    ((hb (r / σ)).comp r h1).const_mul σ
  have e : σ * (b' (r / σ) * (1 / σ)) = b' (r / σ) := by
    field_simp
  rw [e] at h3
  exact h3

theorem p485_deriv_local {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [Module ℝ X]
    [ContinuousSMul ℝ X] (Ψ : ℝ → X) (β : ℝ → ℝ) (β' : ℝ) (wj : X) (r : ℝ)
    (hβ : HasDerivAt β β' r) (heq : ∀ᶠ t in nhds r, Ψ t = β t • wj) : HasDerivAt Ψ (β' • wj) r := by
  rw [p485_bridge]
  have h2 := ((p485_bridge β β' r).mp hβ).smul_const wj
  rw [zero_smul] at h2
  refine h2.congr' ?_
  have e0 : Ψ r = β r • wj := heq.self_of_nhds
  filter_upwards [heq] with t ht
  rw [ht, e0, smul_smul (t - r) β' wj, ← sub_smul, ← sub_smul, smul_smul]
  simp only [smul_eq_mul]

theorem p485_deriv_add {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [Module ℝ X]
    [ContinuousSMul ℝ X] (c x : X) (Ψ : ℝ → X) (v : X) (r : ℝ)
    (h : HasDerivAt Ψ v r) : HasDerivAt (fun t : ℝ => c + t • x + Ψ t) (x + v) r := by
  rw [p485_bridge] at h ⊢
  refine h.congr (fun t => ?_)
  congr 1
  simp only [smul_add, sub_smul]
  abel

theorem p485_deriv_zero {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [Module ℝ X]
    [ContinuousSMul ℝ X] (Ψ : ℝ → X) (h0 : Ψ 0 = 0)
    (hT : Filter.Tendsto (fun t : ℝ => t⁻¹ • Ψ t) (nhds 0) (nhds 0)) : HasDerivAt Ψ 0 0 := by
  rw [p485_bridge]
  refine hT.congr (fun t => ?_)
  rw [sub_zero, h0, sub_zero, smul_zero, sub_zero]

theorem p485_curve (X : Type) [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [Module ℝ X]
    [ContinuousSMul ℝ X] (c x : X) (s : ℕ → ℝ) (hs : ∀ j, s (j + 1) < s j / 2) (hpos : ∀ j, 0 < s j) (w : ℕ → X)
    (hw : Filter.Tendsto w Filter.atTop (nhds 0)) :
    ∃ g g' : ℝ → X, Continuous g' ∧ (∀ r, HasDerivAt g (g' r) r) ∧ g 0 = c ∧ g' 0 = x ∧
      ∀ j, g (s j) = c + s j • (x + w j) := by
  obtain ⟨b, b', hb, hb'c, hb1, hbz, C, hC1, hCb⟩ := p485_bump
  have hAct : ∀ (k : ℕ) (t : ℝ), ¬ (3 * s k ≤ 4 * t ∧ 4 * t ≤ 5 * s k) →
      ¬ (3 / 4 ≤ t / s k ∧ t / s k ≤ 5 / 4) := by
    intro k t h h'
    apply h
    rw [le_div_iff₀ (hpos k), div_le_iff₀ (hpos k)] at h'
    constructor <;> linarith [h'.1, h'.2]
  have hL1 : ∀ (k : ℕ) (t : ℝ), ¬ (3 * s k ≤ 4 * t ∧ 4 * t ≤ 5 * s k) → s k * b (t / s k) = 0 := by
    intro k t h
    rw [(hbz _ (hAct k t h)).1, mul_zero]
  have hL2 : ∀ (k : ℕ) (t : ℝ), ¬ (3 * s k ≤ 4 * t ∧ 4 * t ≤ 5 * s k) → b' (t / s k) = 0 :=
    fun k t h => (hbz _ (hAct k t h)).2
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : ℝ → X, ∀ t, Ψ t = ∑' k, (s k * b (t / s k)) • w k := ⟨_, fun _ => rfl⟩
  obtain ⟨Ψ', hΨ'def⟩ : ∃ Ψ' : ℝ → X, ∀ t, Ψ' t = ∑' k, b' (t / s k) • w k := ⟨_, fun _ => rfl⟩
  have hΨ : ∀ (t : ℝ) (j : ℕ), (∀ k : ℕ, k ≠ j → ¬ (3 * s k ≤ 4 * t ∧ 4 * t ≤ 5 * s k)) →
      Ψ t = (s j * b (t / s j)) • w j := by
    intro t j h
    rw [hΨdef]
    exact p485_single s w (fun k t => s k * b (t / s k)) hL1 t j h
  have hΨ' : ∀ (t : ℝ) (j : ℕ), (∀ k : ℕ, k ≠ j → ¬ (3 * s k ≤ 4 * t ∧ 4 * t ≤ 5 * s k)) →
      Ψ' t = b' (t / s j) • w j := by
    intro t j h
    rw [hΨ'def]
    exact p485_single s w (fun k t => b' (t / s k)) hL2 t j h
  have hcase := p485_cases s hs hpos
  have hno0 : ∀ k : ℕ, ¬ (3 * s k ≤ 4 * (0 : ℝ) ∧ 4 * (0 : ℝ) ≤ 5 * s k) := by
    intro k h
    linarith [hpos k, h.1]
  have hΨ0 : Ψ 0 = 0 := by
    rw [hΨ 0 0 (fun k _ => hno0 k), hL1 0 0 (hno0 0), zero_smul]
  have hΨ'0 : Ψ' 0 = 0 := by
    rw [hΨ' 0 0 (fun k _ => hno0 k), hL2 0 0 (hno0 0), zero_smul]
  have hT : Filter.Tendsto (fun t : ℝ => t⁻¹ • Ψ t) (nhds 0) (nhds 0) := by
    refine p485_small s hs hpos w hw (2 * C) _ (fun t => ?_)
    obtain ⟨j, hj⟩ := hcase t
    by_cases ha : 3 * s j ≤ 4 * t ∧ 4 * t ≤ 5 * s j
    · right
      refine ⟨j, t⁻¹ * (s j * b (t / s j)), ha.1, ?_, ?_⟩
      · have htpos : 0 < t := by linarith [hpos j, ha.1]
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr htpos), abs_of_pos (hpos j)]
        have h1 : t⁻¹ * s j ≤ 4 / 3 := by
          rw [inv_mul_le_iff₀ htpos]
          linarith [ha.1]
        have h2 := (hCb (t / s j)).1
        have h3 : 0 ≤ |b (t / s j)| := abs_nonneg _
        calc t⁻¹ * (s j * |b (t / s j)|) = (t⁻¹ * s j) * |b (t / s j)| := by ring
          _ ≤ 4 / 3 * C := mul_le_mul h1 h2 h3 (by norm_num)
          _ ≤ 2 * C := by linarith
      · show t⁻¹ • Ψ t = (t⁻¹ * (s j * b (t / s j))) • w j
        rw [hΨ t j hj, smul_smul]
    · left
      show t⁻¹ • Ψ t = 0
      rw [hΨ t j hj, hL1 j t ha, zero_smul, smul_zero]
  have hT' : Filter.Tendsto Ψ' (nhds 0) (nhds 0) := by
    refine p485_small s hs hpos w hw C _ (fun t => ?_)
    obtain ⟨j, hj⟩ := hcase t
    by_cases ha : 3 * s j ≤ 4 * t ∧ 4 * t ≤ 5 * s j
    · right
      exact ⟨j, b' (t / s j), ha.1, (hCb (t / s j)).2, hΨ' t j hj⟩
    · left
      rw [hΨ' t j hj, hL2 j t ha, zero_smul]
  refine ⟨fun t => c + t • x + Ψ t, fun t => x + Ψ' t, ?_, ?_, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro r
    by_cases hr : r = 0
    · rw [hr]
      have h1 : Filter.Tendsto (fun t : ℝ => x + Ψ' t) (nhds 0) (nhds (x + 0)) := tendsto_const_nhds.add hT'
      rw [← hΨ'0] at h1
      exact h1
    · obtain ⟨j, hj⟩ := p485_local s hs hpos r hr
      have hc1 : ContinuousAt (fun t : ℝ => x + b' (t / s j) • w j) r :=
        (continuous_const.add ((hb'c.comp (continuous_id.div_const (s j))).smul continuous_const)).continuousAt
      refine hc1.congr (hj.mono (fun t ht => ?_))
      show x + b' (t / s j) • w j = x + Ψ' t
      rw [hΨ' t j ht]
  · intro r
    by_cases hr : r = 0
    · rw [hr]
      have h1 : HasDerivAt Ψ (Ψ' 0) 0 := by
        rw [hΨ'0]
        exact p485_deriv_zero Ψ hΨ0 hT
      exact p485_deriv_add c x Ψ (Ψ' 0) 0 h1
    · obtain ⟨j, hj⟩ := p485_local s hs hpos r hr
      have hloc : ∀ᶠ t in nhds r, Ψ t = (s j * b (t / s j)) • w j := hj.mono (fun t ht => hΨ t j ht)
      have h1 := p485_deriv_local Ψ (fun t => s j * b (t / s j)) (b' (r / s j)) (w j) r
        (p485_beta b b' hb (s j) (hpos j) r) hloc
      have h2 : Ψ' r = b' (r / s j) • w j := hΨ' r j hj.self_of_nhds
      rw [← h2] at h1
      exact p485_deriv_add c x Ψ (Ψ' r) r h1
  · show c + (0 : ℝ) • x + Ψ 0 = c
    rw [hΨ0, zero_smul, add_zero, add_zero]
  · show x + Ψ' 0 = x
    rw [hΨ'0, add_zero]
  · intro j
    show c + s j • x + Ψ (s j) = c + s j • (x + w j)
    have hj : ∀ k : ℕ, k ≠ j → ¬ (3 * s k ≤ 4 * s j ∧ 4 * s j ≤ 5 * s k) := fun k hk h =>
      hk (p485_disj s hs hpos (s j) k j h ⟨by linarith [hpos j], by linarith [hpos j]⟩)
    rw [hΨ (s j) j hj, div_self (hpos j).ne', hb1, mul_one, smul_add, add_assoc]

theorem p485_bwd (X : Type) [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [Module ℝ X] [ContinuousSMul ℝ X] (f : X → ℝ) (c : X) (A : X →L[ℝ] ℝ)
    (h2 : ∀ g g' : ℝ → X, Continuous g' → (∀ s, HasDerivAt g (g' s) s) → g 0 = c →
        HasDerivAt (f ∘ g) (A (g' 0)) 0)
    (t : ℕ → ℝ) (xs : ℕ → X) (x : X) (ht : ∀ n, 0 < t n) (ht0 : Filter.Tendsto t Filter.atTop (nhds 0))
    (hxs : Filter.Tendsto xs Filter.atTop (nhds x)) :
    Filter.Tendsto (fun n => (f (c + t n • xs n) - f c) / t n) Filter.atTop (nhds (A x)) := by
  by_contra hq
  obtain ⟨ε, φ, hε, hφ, hbad, hhalf⟩ := p485_extract t ht ht0 _ (A x) hq
  have hφt : Filter.Tendsto φ Filter.atTop Filter.atTop := hφ.tendsto_atTop
  have hw : Filter.Tendsto (fun j => xs (φ j) - x) Filter.atTop (nhds 0) := by
    have h := (hxs.comp hφt).sub_const x
    rw [sub_self] at h
    exact h
  obtain ⟨g, g', hc, hd, hg0, hg'0, hint⟩ := p485_curve X c x (fun j => t (φ j)) hhalf (fun j => ht (φ j))
    (fun j => xs (φ j) - x) hw
  have hD := h2 g g' hc hd hg0
  rw [hg'0, hasDerivAt_iff_tendsto_slope] at hD
  have hs0 : Filter.Tendsto (fun j => t (φ j)) Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht0.comp hφt, Filter.Eventually.of_forall (fun j => (ht (φ j)).ne')⟩
  have hlim := hD.comp hs0
  have habs : Filter.Tendsto (fun j => |(f (c + t (φ j) • xs (φ j)) - f c) / t (φ j) - A x|) Filter.atTop
      (nhds 0) := by
    have h3 := (hlim.sub_const (A x)).abs
    rw [sub_self, abs_zero] at h3
    refine h3.congr (fun j => ?_)
    show |slope (f ∘ g) 0 (t (φ j)) - A x| = _
    have h : g (t (φ j)) = c + t (φ j) • (x + (xs (φ j) - x)) := hint j
    rw [add_sub_cancel] at h
    rw [slope_def_field, sub_zero, Function.comp_apply, Function.comp_apply, hg0, h]
  have hle : ε ≤ 0 := ge_of_tendsto' habs hbad
  linarith

theorem p485_equiv : ∀ (X : Type) [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [Module ℝ X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [T2Space X]
    (f : X → ℝ) (c : X) (A : X →L[ℝ] ℝ),
    (∀ (t : ℕ → ℝ) (xs : ℕ → X) (x : X), (∀ n, 0 < t n) → Filter.Tendsto t Filter.atTop (nhds 0) →
        Filter.Tendsto xs Filter.atTop (nhds x) →
        Filter.Tendsto (fun n => (f (c + t n • xs n) - f c) / t n) Filter.atTop (nhds (A x))) ↔
    (∀ g g' : ℝ → X, Continuous g' → (∀ s, HasDerivAt g (g' s) s) → g 0 = c →
        HasDerivAt (f ∘ g) (A (g' 0)) 0) := by
  intro X _ _ _ _ _ _ _ f c A
  constructor
  · intro h1 g g' _ hd hg0
    exact p485_fwd X f c A h1 g (g' 0) (hd 0) hg0
  · intro h2 t xs x ht ht0 hxs
    exact p485_bwd X f c A h2 t xs x ht ht0 hxs

end Mo357871Corrected

open OMA.S_mo_357871 Mo357871Corrected Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_357871.main := by
  exact ⟨p485_refute, p485_equiv⟩
