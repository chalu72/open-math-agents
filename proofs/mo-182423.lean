import OMAStatements.S_mo_182423

import Mathlib

/-!
# Baire supersmooth functions are local polynomials; Lebesgue supersmooth functions need not be

First conjunct. Enumerate the rational intervals I_k inside (c, d) and choose weights a_n so large that, whenever
f^(n) has a nonzero point in some I_k with k ≤ n, |a_n f^(n)| > 1 somewhere in I_k. Let S be the open set of the
conclusion and U_N = {x | ∃ n ≥ N, |a_n f^(n) x| > 1}. Each U_N ∪ S is open and dense (in I_k either some f^(n),
n ≥ max N k, is nonzero, or f^(max N k) vanishes on I_k and f is a polynomial there). By the Baire category
theorem the intersection of these sets with the residual set of the hypothesis is dense, and it lies in S.

Second conjunct. H is the fixed point of (T H)(x) = (1/3) ∫_{4x-3}^{4x} H among continuous profiles that are 0
on (-∞, 0] and 1 on [1, ∞). Then H is smooth with H^(n) = K_n, K_{n+1}(x) = (4^{n+1}/3)(K_n(4x) - K_n(4x - 3)),
and K_{n+1} vanishes outside a set of measure at most 2^{-n}, while K_n(4^{-n}) ≥ 1. Put
f(x) = Σ_m 2^{-m} s_m^m H((x - q_m)/s_m) with (q_m) dense and s_m decreasing very fast. The series may be
differentiated termwise. By Borel-Cantelli, for almost every x all derivatives of high order vanish at x, so
a_n f^(n)(x) → 0 for every sequence a. On the other hand, if f were a polynomial of degree < m on an interval,
pick m with q_m in it and s_m small; the m-th derivative of the m-th term differs by at least 2^{-m} between
q_m and q_m + s_m 4^{-m}, and the other terms cannot compensate.
-/

namespace Mo182423Corrected
open OMA.S_mo_182423
open scoped Topology ContDiff

/-- Every real polynomial has an antiderivative. -/
theorem p408_antider (q : Polynomial ℝ) : ∃ P : Polynomial ℝ, Polynomial.derivative P = q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P + Q, by rw [Polynomial.derivative_add, hP, hQ]⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial (n + 1) (a / ((n : ℝ) + 1)), ?_⟩
    rw [Polynomial.derivative_monomial_succ]
    congr 1
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp

/-- A function whose `N`-th derivative vanishes on an open interval is a polynomial there. -/
theorem p408_poly (a b : ℝ) : ∀ (N : ℕ) (D : ℕ → ℝ → ℝ),
    (∀ n, ∀ x ∈ Set.Ioo a b, HasDerivAt (D n) (D (n + 1) x) x) →
    (∀ x ∈ Set.Ioo a b, D N x = 0) →
    ∃ p : Polynomial ℝ, Set.EqOn (D 0) (fun x => Polynomial.eval x p) (Set.Ioo a b) := by
  intro N
  induction N with
  | zero =>
    intro D _ h0
    refine ⟨0, fun x hx => ?_⟩
    simp only [Polynomial.eval_zero]
    exact h0 x hx
  | succ N ih =>
    intro D hD h0
    obtain ⟨q, hq⟩ := ih (fun n => D (n + 1)) (fun n x hx => hD (n + 1) x hx) h0
    obtain ⟨P, hP⟩ := p408_antider q
    have hd1 : DifferentiableOn ℝ (D 0) (Set.Ioo a b) :=
      fun x hx => (hD 0 x hx).differentiableAt.differentiableWithinAt
    have hd2 : DifferentiableOn ℝ (fun x => Polynomial.eval x P) (Set.Ioo a b) :=
      fun x _ => (Polynomial.hasDerivAt P x).differentiableAt.differentiableWithinAt
    have hde : Set.EqOn (deriv (D 0)) (deriv (fun x => Polynomial.eval x P)) (Set.Ioo a b) := by
      intro x hx
      rw [(hD 0 x hx).deriv, (Polynomial.hasDerivAt P x).deriv, hP]
      exact hq hx
    obtain ⟨c, hc⟩ := IsOpen.exists_eq_add_of_deriv_eq isOpen_Ioo
      (convex_Ioo a b).isPreconnected hd1 hd2 hde
    refine ⟨P + Polynomial.C c, fun x hx => ?_⟩
    rw [hc hx]
    simp only [Polynomial.eval_add, Polynomial.eval_C]

/-- The Baire-category statement. -/
theorem p408_baire : ∀ (c d : ℝ) (f : ℝ → ℝ), c < d →
    ContDiffOn ℝ ∞ f (Set.Ioo c d) →
    (∀ a : ℕ → ℝ, ∀ᶠ x : Set.Ioo c d in residual (Set.Ioo c d),
      Filter.Tendsto (fun n => a n * iteratedDerivWithin n f (Set.Ioo c d) x) Filter.atTop (𝓝 0)) →
    Dense {x : Set.Ioo c d | ∃ (a b : ℝ) (p : Polynomial ℝ),
      (x : ℝ) ∈ Set.Ioo a b ∧ Set.Ioo a b ⊆ Set.Ioo c d ∧
        Set.EqOn f (fun y => Polynomial.eval y p) (Set.Ioo a b)} := by
  intro c d f _ hf hres
  have : BaireSpace (Set.Ioo c d) := (isOpen_Ioo : IsOpen (Set.Ioo c d)).baireSpace
  set D : ℕ → ℝ → ℝ := fun n => iteratedDerivWithin n f (Set.Ioo c d) with hDdef
  set S : Set (Set.Ioo c d) := {x : Set.Ioo c d | ∃ (a b : ℝ) (p : Polynomial ℝ),
      (x : ℝ) ∈ Set.Ioo a b ∧ Set.Ioo a b ⊆ Set.Ioo c d ∧
        Set.EqOn f (fun y => Polynomial.eval y p) (Set.Ioo a b)} with hSdef
  -- derivatives
  have hDder : ∀ n, ∀ x ∈ Set.Ioo c d, HasDerivAt (D n) (D (n + 1) x) x := by
    intro n x hx
    have h1 : DifferentiableOn ℝ (D n) (Set.Ioo c d) :=
      hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast ENat.natCast_lt_top n)
        (uniqueDiffOn_Ioo c d)
    have h2 : DifferentiableAt ℝ (D n) x := (h1 x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)
    have h3 : D (n + 1) x = deriv (D n) x := by
      simp only [hDdef]
      rw [iteratedDerivWithin_succ, derivWithin_of_isOpen isOpen_Ioo hx]
    rw [h3]
    exact h2.hasDerivAt
  have hDcont : ∀ n, Continuous (fun x : Set.Ioo c d => D n x) := by
    intro n
    have h1 : ContinuousOn (D n) (Set.Ioo c d) :=
      hf.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top) (uniqueDiffOn_Ioo c d)
    exact continuousOn_iff_continuous_domRestrict.1 h1
  -- enumeration of rational intervals
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℚ)
  set I : ℕ → Set ℝ := fun k => Set.Ioo (((e k).1 : ℚ) : ℝ) (((e k).2 : ℚ) : ℝ) with hIdef
  have hw : ∀ n k, ∃ w : ℝ, 0 ≤ w ∧ ((∃ x ∈ I k, D n x ≠ 0) → ∃ y ∈ I k, 1 < w * |D n y|) := by
    intro n k
    by_cases h : ∃ x ∈ I k, D n x ≠ 0
    · obtain ⟨x, hx, hx0⟩ := h
      have hpos : 0 < |D n x| := abs_pos.2 hx0
      refine ⟨2 / |D n x|, by positivity, fun _ => ⟨x, hx, ?_⟩⟩
      rw [div_mul_cancel₀ _ hpos.ne']
      norm_num
    · exact ⟨0, le_refl 0, fun h' => absurd h' h⟩
  choose w hw0 hw1 using hw
  set a : ℕ → ℝ := fun n => ∑ k ∈ Finset.range (n + 1), w n k with hadef
  have ha0 : ∀ n, 0 ≤ a n := fun n => Finset.sum_nonneg (fun k _ => hw0 n k)
  have hale : ∀ n k, k ≤ n → w n k ≤ a n := by
    intro n k hk
    exact Finset.single_le_sum (f := fun k => w n k) (fun i _ => hw0 n i)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  set U : ℕ → Set (Set.Ioo c d) := fun N => {x | ∃ n, N ≤ n ∧ 1 < |a n * D n x|} with hUdef
  have hUopen : ∀ N, IsOpen (U N) := by
    intro N
    have : U N = ⋃ n, ⋃ (_ : N ≤ n), (fun x : Set.Ioo c d => |a n * D n x|) ⁻¹' Set.Ioi 1 := by
      ext x
      simp only [hUdef, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_Ioi,
        exists_prop]
    rw [this]
    refine isOpen_iUnion (fun n => isOpen_iUnion (fun _ => ?_))
    exact isOpen_Ioi.preimage ((continuous_const.mul (hDcont n)).abs)
  have hSopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨a', b', p, hx, hsub, heq⟩
    have h1 : (Subtype.val : Set.Ioo c d → ℝ) ⁻¹' Set.Ioo a' b' ∈ 𝓝 x :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hx)
    exact Filter.mem_of_superset h1 (fun y hy => ⟨a', b', p, hy, hsub, heq⟩)
  have hdense : ∀ N, Dense (U N ∪ S) := by
    intro N
    rw [dense_iff_inter_open]
    rintro O hO ⟨x0, hx0⟩
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hO
    have hnh : V ∩ Set.Ioo c d ∈ 𝓝 (x0 : ℝ) :=
      (hV.inter isOpen_Ioo).mem_nhds ⟨hx0, x0.2⟩
    obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hnh
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hlu.1
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlu.2
    obtain ⟨k, hk⟩ := he (p, q)
    have hIk : I k = Set.Ioo (p : ℝ) (q : ℝ) := by
      simp only [hIdef, hk]
    have hIsub : I k ⊆ V ∩ Set.Ioo c d := by
      rw [hIk]
      exact fun y hy => hsub ⟨lt_trans hp1 hy.1, lt_trans hy.2 hq2⟩
    have hx0I : (x0 : ℝ) ∈ I k := by
      rw [hIk]
      exact ⟨hp2, hq1⟩
    by_cases hcase : ∃ n, max N k ≤ n ∧ ∃ x ∈ I k, D n x ≠ 0
    · obtain ⟨n, hn, hex⟩ := hcase
      obtain ⟨y, hy, hy1⟩ := hw1 n k hex
      have hyV := hIsub hy
      refine ⟨⟨y, hyV.2⟩, hyV.1, Or.inl ⟨n, le_trans (le_max_left N k) hn, ?_⟩⟩
      show 1 < |a n * D n y|
      rw [abs_mul, abs_of_nonneg (ha0 n)]
      have := hale n k (le_trans (le_max_right N k) hn)
      nlinarith [abs_nonneg (D n y)]
    · have hzero : ∀ x ∈ I k, D (max N k) x = 0 := by
        intro x hx
        by_contra hne
        exact hcase ⟨max N k, le_refl _, x, hx, hne⟩
      have hIc : I k ⊆ Set.Ioo c d := fun y hy => (hIsub hy).2
      rw [hIk] at hzero hIc hx0I
      obtain ⟨P, hP⟩ := p408_poly (p : ℝ) (q : ℝ) (max N k) D
        (fun n x hx => hDder n x (hIc hx)) hzero
      refine ⟨x0, hx0, Or.inr ⟨(p : ℝ), (q : ℝ), P, hx0I, hIc, ?_⟩⟩
      intro y hy
      have := hP hy
      simp only [hDdef, iteratedDerivWithin_zero] at this
      exact this
  have hmem : (⋂ N, (U N ∪ S)) ∈ residual (Set.Ioo c d) :=
    countable_iInter_mem.2 (fun N => residual_of_dense_open ((hUopen N).union hSopen) (hdense N))
  have hT := hres a
  have hsub : {x : Set.Ioo c d | Filter.Tendsto (fun n => a n * D n x) Filter.atTop (𝓝 0)} ∩
      (⋂ N, (U N ∪ S)) ⊆ S := by
    rintro x ⟨hx1, hx2⟩
    by_contra hxS
    rw [Set.mem_ofPred_eq, Metric.tendsto_atTop] at hx1
    obtain ⟨N, hN⟩ := hx1 1 one_pos
    have hxU := Set.mem_iInter.1 hx2 N
    rcases hxU with hxU | hxU
    · obtain ⟨n, hn, hn1⟩ := hxU
      have := hN n hn
      rw [Real.dist_eq, sub_zero] at this
      exact absurd hn1 (not_lt.2 this.le)
    · exact hxS hxU
  exact dense_of_mem_residual (Filter.mem_of_superset (Filter.inter_mem hT hmem) hsub)

/-- The primitive of a continuous function that vanishes outside the unit interval is bounded
by the bound of the function. -/
theorem p408_prim_bound (E : ℝ → ℝ) (d : ℝ) (hE : Continuous E) (h0 : ∀ x, x ≤ 0 → E x = 0)
    (h1 : ∀ x, 1 ≤ x → E x = 0) (hd : ∀ x, |E x| ≤ d) (y : ℝ) :
    |∫ s in (0 : ℝ)..y, E s| ≤ d := by
  have hd0 : 0 ≤ d := le_trans (abs_nonneg _) (hd 0)
  have hb : ∀ u v : ℝ, |∫ s in u..v, E s| ≤ d * |v - u| := by
    intro u v
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (C := d)
      (f := E) (fun x _ => by rw [Real.norm_eq_abs]; exact hd x)
    rwa [Real.norm_eq_abs] at this
  rcases le_total y 0 with hy | hy
  · have : ∫ s in (0 : ℝ)..y, E s = ∫ _ in (0 : ℝ)..y, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_ge hy] at hs
      exact h0 s hs.2
    rw [this, intervalIntegral.integral_zero, abs_zero]
    exact hd0
  · rcases le_total y 1 with hy1 | hy1
    · have := hb 0 y
      rw [sub_zero, abs_of_nonneg hy] at this
      nlinarith
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hE.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
        (hE.intervalIntegrable (μ := MeasureTheory.volume) 1 y)
      have hz : ∫ s in (1 : ℝ)..y, E s = ∫ _ in (1 : ℝ)..y, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le hy1] at hs
        exact h1 s hs.1
      rw [hz, intervalIntegral.integral_zero, add_zero] at hsplit
      rw [← hsplit]
      have := hb 0 1
      rw [sub_zero, abs_one, mul_one] at this
      exact this

/-- The averaging operator `H ↦ (x ↦ (1/3) ∫_{4x-3}^{4x} H)` on plain functions. -/
noncomputable def p408_Tfun (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 / 3 * ((∫ s in (0 : ℝ)..(4 * x), H s) - ∫ s in (0 : ℝ)..(4 * x - 3), H s)

theorem p408_Tfun_eq (H : ℝ → ℝ) (hH : Continuous H) (x : ℝ) :
    p408_Tfun H x = 1 / 3 * ∫ s in (4 * x - 3)..(4 * x), H s := by
  unfold p408_Tfun
  rw [intervalIntegral.integral_interval_sub_left (hH.intervalIntegrable _ _)
    (hH.intervalIntegrable _ _)]

theorem p408_Tfun_hasDerivAt (H : ℝ → ℝ) (hH : Continuous H) (x : ℝ) :
    HasDerivAt (p408_Tfun H) (4 / 3 * (H (4 * x) - H (4 * x - 3))) x := by
  have hP : ∀ y, HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, H s) (H y) y :=
    fun y => (hH.integral_hasStrictDerivAt 0 y).hasDerivAt
  have h4 : HasDerivAt (fun x : ℝ => 4 * x) 4 x := hasDerivAt_const_mul 4
  have h43 : HasDerivAt (fun x : ℝ => 4 * x - 3) 4 x := h4.sub_const 3
  have e1 : HasDerivAt (fun x : ℝ => ∫ s in (0 : ℝ)..(4 * x), H s) (H (4 * x) * 4) x := by
    have h := HasDerivAt.comp x (hP (4 * x)) h4
    exact h
  have e2 : HasDerivAt (fun x : ℝ => ∫ s in (0 : ℝ)..(4 * x - 3), H s)
      (H (4 * x - 3) * 4) x := by
    have h := HasDerivAt.comp x (hP (4 * x - 3)) h43
    exact h
  have e3 := (e1.sub e2).const_mul (1 / 3 : ℝ)
  have hval : 1 / 3 * (H (4 * x) * 4 - H (4 * x - 3) * 4) = 4 / 3 * (H (4 * x) - H (4 * x - 3)) := by
    ring
  rw [← hval]
  exact e3

theorem p408_Tfun_bound (H : ℝ → ℝ) (hH : Continuous H) (C : ℝ) (hC : ∀ x, |H x| ≤ C) (x : ℝ) :
    |p408_Tfun H x| ≤ C := by
  rw [p408_Tfun_eq H hH]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 4 * x - 3) (b := 4 * x) (C := C)
    (f := H) (fun x _ => by rw [Real.norm_eq_abs]; exact hC x)
  rw [Real.norm_eq_abs] at this
  have h3 : |4 * x - (4 * x - 3)| = 3 := by
    rw [show 4 * x - (4 * x - 3) = 3 by ring]
    exact abs_of_pos (by norm_num)
  rw [h3] at this
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
  linarith

/-- The averaging operator on bounded continuous functions. -/
noncomputable def p408_T (H : BoundedContinuousFunction ℝ ℝ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (p408_Tfun H)
    (continuous_iff_continuousAt.2
      (fun x => (p408_Tfun_hasDerivAt H H.continuous x).continuousAt)) ‖H‖
    (fun x => by
      rw [Real.norm_eq_abs]
      exact p408_Tfun_bound H H.continuous ‖H‖
        (fun y => by rw [← Real.norm_eq_abs]; exact H.norm_coe_le_norm y) x)

/-- The closed set of step profiles. -/
def p408_M : Set (BoundedContinuousFunction ℝ ℝ) :=
  {H | (∀ x, x ≤ 0 → H x = 0) ∧ (∀ x, 1 ≤ x → H x = 1) ∧ ∀ x, 0 ≤ H x ∧ H x ≤ 1}

theorem p408_M_closed : IsClosed p408_M := by
  have h1 : p408_M = (⋂ x : ℝ, {H : BoundedContinuousFunction ℝ ℝ | x ≤ 0 → H x = 0}) ∩
      ((⋂ x : ℝ, {H : BoundedContinuousFunction ℝ ℝ | 1 ≤ x → H x = 1}) ∩
      ((⋂ x : ℝ, {H : BoundedContinuousFunction ℝ ℝ | 0 ≤ H x}) ∩
        (⋂ x : ℝ, {H : BoundedContinuousFunction ℝ ℝ | H x ≤ 1}))) := by
    ext H
    simp only [p408_M, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨a, b, c⟩
      exact ⟨a, b, fun x => (c x).1, fun x => (c x).2⟩
    · rintro ⟨a, b, c, d⟩
      exact ⟨a, b, fun x => ⟨c x, d x⟩⟩
  rw [h1]
  have hev : ∀ x : ℝ, Continuous (fun H : BoundedContinuousFunction ℝ ℝ => H x) :=
    fun x => (continuous_apply x).comp BoundedContinuousFunction.continuous_coe
  refine IsClosed.inter (isClosed_iInter fun x => ?_) (IsClosed.inter (isClosed_iInter fun x => ?_)
    (IsClosed.inter (isClosed_iInter fun x => ?_) (isClosed_iInter fun x => ?_)))
  · by_cases hx : x ≤ 0
    · simp only [hx, forall_true_left]
      exact isClosed_eq (hev x) continuous_const
    · simp only [hx, IsEmpty.forall_iff, Set.ofPred_true, isClosed_univ]
  · by_cases hx : 1 ≤ x
    · simp only [hx, forall_true_left]
      exact isClosed_eq (hev x) continuous_const
    · simp only [hx, IsEmpty.forall_iff, Set.ofPred_true, isClosed_univ]
  · exact isClosed_le continuous_const (hev x)
  · exact isClosed_le (hev x) continuous_const

theorem p408_T_maps : Set.MapsTo p408_T p408_M p408_M := by
  intro H hH
  obtain ⟨h0, h1, h01⟩ := hH
  have hval : ∀ x, p408_T H x = 1 / 3 * ∫ s in (4 * x - 3)..(4 * x), H s :=
    fun x => p408_Tfun_eq H H.continuous x
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x => ⟨?_, ?_⟩⟩
  · rw [hval]
    have : ∫ s in (4 * x - 3)..(4 * x), H s = ∫ _ in (4 * x - 3)..(4 * x), (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le (by linarith)] at hs
      exact h0 s (by linarith [hs.2])
    rw [this, intervalIntegral.integral_zero, mul_zero]
  · rw [hval]
    have : ∫ s in (4 * x - 3)..(4 * x), H s = ∫ _ in (4 * x - 3)..(4 * x), (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le (by linarith)] at hs
      exact h1 s (by linarith [hs.1])
    rw [this, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · rw [hval]
    have : 0 ≤ ∫ s in (4 * x - 3)..(4 * x), H s :=
      intervalIntegral.integral_nonneg (by linarith) (fun u _ => (h01 u).1)
    linarith
  · rw [hval]
    have : ∫ s in (4 * x - 3)..(4 * x), H s ≤ ∫ _ in (4 * x - 3)..(4 * x), (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith) (H.continuous.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun u _ => (h01 u).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith

theorem p408_T_dist (H1 H2 : BoundedContinuousFunction ℝ ℝ) (h1 : H1 ∈ p408_M) (h2 : H2 ∈ p408_M) :
    dist (p408_T H1) (p408_T H2) ≤ 2 / 3 * dist H1 H2 := by
  rw [BoundedContinuousFunction.dist_le (by positivity)]
  intro x
  set E : ℝ → ℝ := fun s => H1 s - H2 s with hEdef
  have hEc : Continuous E := H1.continuous.sub H2.continuous
  have hE0 : ∀ x, x ≤ 0 → E x = 0 := fun x hx => by
    simp only [hEdef, h1.1 x hx, h2.1 x hx, sub_self]
  have hE1 : ∀ x, 1 ≤ x → E x = 0 := fun x hx => by
    simp only [hEdef, h1.2.1 x hx, h2.2.1 x hx, sub_self]
  have hEd : ∀ x, |E x| ≤ dist H1 H2 := fun x => by
    have := BoundedContinuousFunction.dist_coe_le_dist (f := H1) (g := H2) x
    rwa [Real.dist_eq] at this
  have hP := p408_prim_bound E (dist H1 H2) hEc hE0 hE1 hEd
  have hsub : ∀ y : ℝ, ∫ s in (0 : ℝ)..y, E s =
      (∫ s in (0 : ℝ)..y, H1 s) - ∫ s in (0 : ℝ)..y, H2 s := fun y =>
    intervalIntegral.integral_sub (H1.continuous.intervalIntegrable _ _)
      (H2.continuous.intervalIntegrable _ _)
  have ha := hP (4 * x)
  have hb := hP (4 * x - 3)
  rw [hsub] at ha hb
  rw [Real.dist_eq]
  show |p408_Tfun H1 x - p408_Tfun H2 x| ≤ 2 / 3 * dist H1 H2
  unfold p408_Tfun
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- The clamp, a point of `p408_M`. -/
noncomputable def p408_clamp : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ => max 0 (min 1 x))
    (continuous_const.max (continuous_const.min continuous_id)) 1
    (fun x => by
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [le_max_left (0 : ℝ) (min 1 x)]
      · exact max_le (by norm_num) (min_le_left 1 x))

theorem p408_clamp_mem : p408_clamp ∈ p408_M := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x => ⟨?_, ?_⟩⟩
  · show max 0 (min 1 x) = 0
    rw [min_eq_right (by linarith), max_eq_left hx]
  · show max 0 (min 1 x) = 1
    rw [min_eq_left hx, max_eq_right (by norm_num)]
  · exact le_max_left 0 (min 1 x)
  · exact max_le (by norm_num) (min_le_left 1 x)

/-- A fixed point of the averaging operator among step profiles. -/
theorem p408_fixed : ∃ H : BoundedContinuousFunction ℝ ℝ, H ∈ p408_M ∧ p408_T H = H := by
  have hc : ContractingWith (2 / 3 : NNReal) (p408_T_maps.restrict p408_T p408_M p408_M) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul (fun a b => ?_)⟩
    · rw [← NNReal.coe_lt_coe]
      push_cast
      norm_num
    · rw [Subtype.dist_eq, Subtype.dist_eq]
      simp only [Set.MapsTo.val_restrict_apply]
      have := p408_T_dist a.1 b.1 a.2 b.2
      push_cast
      exact this
  obtain ⟨H, hH, hfix, _⟩ := ContractingWith.exists_fixedPoint' (f := p408_T)
    p408_M_closed.isComplete p408_T_maps hc p408_clamp_mem (edist_ne_top _ _)
  exact ⟨H, hH, hfix⟩

/-- The derivatives of the step, defined by the functional equation. -/
noncomputable def p408_K (H : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => H
  | (n + 1) => fun x => (4 : ℝ) ^ (n + 1) / 3 * (p408_K H n (4 * x) - p408_K H n (4 * x - 3))

/-- Existence of a smooth step whose derivatives satisfy the functional equation. -/
theorem p408_step : ∃ K : ℕ → ℝ → ℝ,
    (∀ n x, HasDerivAt (K n) (K (n + 1) x) x) ∧ (∀ x, x ≤ 0 → K 0 x = 0) ∧
    (∀ x, 1 ≤ x → K 0 x = 1) ∧ (∀ x, |K 0 x| ≤ 1) ∧
    (∀ n x, K (n + 1) x = (4 : ℝ) ^ (n + 1) / 3 * (K n (4 * x) - K n (4 * x - 3))) := by
  obtain ⟨H, hH, hfix⟩ := p408_fixed
  have hfun : (fun x => H x) = p408_Tfun (fun x => H x) := by
    funext x
    have := congrArg (fun G : BoundedContinuousFunction ℝ ℝ => G x) hfix
    exact this.symm
  refine ⟨p408_K (fun x => H x), ?_, hH.1, hH.2.1, ?_, fun n x => rfl⟩
  · intro n
    induction n with
    | zero =>
      intro x
      have h := p408_Tfun_hasDerivAt (fun x => H x) H.continuous x
      rw [← hfun] at h
      have hv : p408_K (fun x => H x) (0 + 1) x = 4 / 3 * (H (4 * x) - H (4 * x - 3)) := by
        show (4 : ℝ) ^ (0 + 1) / 3 * (H (4 * x) - H (4 * x - 3)) = _
        norm_num
      rw [hv]
      exact h
    | succ n ih =>
      intro x
      have h4 : HasDerivAt (fun x : ℝ => 4 * x) 4 x := hasDerivAt_const_mul 4
      have h43 : HasDerivAt (fun x : ℝ => 4 * x - 3) 4 x := h4.sub_const 3
      have e1 : HasDerivAt (fun x : ℝ => p408_K (fun x => H x) n (4 * x))
          (p408_K (fun x => H x) (n + 1) (4 * x) * 4) x := by
        have h := HasDerivAt.comp x (ih (4 * x)) h4
        exact h
      have e2 : HasDerivAt (fun x : ℝ => p408_K (fun x => H x) n (4 * x - 3))
          (p408_K (fun x => H x) (n + 1) (4 * x - 3) * 4) x := by
        have h := HasDerivAt.comp x (ih (4 * x - 3)) h43
        exact h
      have e3 := (e1.sub e2).const_mul ((4 : ℝ) ^ (n + 1) / 3)
      have hv : p408_K (fun x => H x) (n + 1 + 1) x = (4 : ℝ) ^ (n + 1) / 3 *
          (p408_K (fun x => H x) (n + 1) (4 * x) * 4 -
            p408_K (fun x => H x) (n + 1) (4 * x - 3) * 4) := by
        show (4 : ℝ) ^ (n + 1 + 1) / 3 * (p408_K (fun x => H x) (n + 1) (4 * x) -
          p408_K (fun x => H x) (n + 1) (4 * x - 3)) = _
        ring
      rw [hv]
      exact e3
  · intro x
    show |H x| ≤ 1
    rw [abs_le]
    exact ⟨by linarith [(hH.2.2 x).1], (hH.2.2 x).2⟩

/-- The properties of the family of derivatives of the smooth step. -/
def p408_IsStep (K : ℕ → ℝ → ℝ) : Prop :=
  (∀ n x, HasDerivAt (K n) (K (n + 1) x) x) ∧ (∀ x, x ≤ 0 → K 0 x = 0) ∧
  (∀ x, 1 ≤ x → K 0 x = 1) ∧ (∀ x, |K 0 x| ≤ 1) ∧
  (∀ n x, K (n + 1) x = (4 : ℝ) ^ (n + 1) / 3 * (K n (4 * x) - K n (4 * x - 3)))

/-- Bounds for the derivatives of the step. -/
noncomputable def p408_B : ℕ → ℝ
  | 0 => 1
  | (n + 1) => 2 * (4 : ℝ) ^ (n + 1) / 3 * p408_B n

theorem p408_B_zero : p408_B 0 = 1 := rfl

theorem p408_B_succ (n : ℕ) : p408_B (n + 1) = 2 * (4 : ℝ) ^ (n + 1) / 3 * p408_B n := rfl

theorem p408_B_ge (n : ℕ) : 1 ≤ p408_B n := by
  induction n with
  | zero => exact le_of_eq p408_B_zero.symm
  | succ n ih =>
    rw [p408_B_succ]
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (n + 1) := by
      rw [pow_succ]
      linarith
    exact le_trans ih (le_mul_of_one_le_left (by linarith) (by linarith))

theorem p408_B_mono (n : ℕ) : p408_B n ≤ p408_B (n + 1) := by
  rw [p408_B_succ]
  have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (n + 1) := by
    rw [pow_succ]
    linarith
  have := p408_B_ge n
  exact le_mul_of_one_le_left (by linarith) (by linarith)

theorem p408_K_bound {K : ℕ → ℝ → ℝ} (hK : p408_IsStep K) : ∀ n x, |K n x| ≤ p408_B n := by
  intro n
  induction n with
  | zero => intro x; rw [p408_B_zero]; exact hK.2.2.2.1 x
  | succ n ih =>
    intro x
    rw [hK.2.2.2.2 n x, p408_B_succ, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ (n + 1) / 3)]
    have h1 := abs_sub (K n (4 * x)) (K n (4 * x - 3))
    have h2 := ih (4 * x)
    have h3 := ih (4 * x - 3)
    calc (4 : ℝ) ^ (n + 1) / 3 * |K n (4 * x) - K n (4 * x - 3)|
        ≤ (4 : ℝ) ^ (n + 1) / 3 * (2 * p408_B n) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * (4 : ℝ) ^ (n + 1) / 3 * p408_B n := by ring

theorem p408_K_zero {K : ℕ → ℝ → ℝ} (hK : p408_IsStep K) : ∀ n x, x ≤ 0 → K n x = 0 := by
  intro n
  induction n with
  | zero => exact hK.2.1
  | succ n ih =>
    intro x hx
    rw [hK.2.2.2.2 n x, ih (4 * x) (by linarith), ih (4 * x - 3) (by linarith), sub_zero, mul_zero]

theorem p408_K_one {K : ℕ → ℝ → ℝ} (hK : p408_IsStep K) : ∀ n x, 1 ≤ x → K (n + 1) x = 0 := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [hK.2.2.2.2 0 x, hK.2.2.1 (4 * x) (by linarith), hK.2.2.1 (4 * x - 3) (by linarith),
      sub_self, mul_zero]
  | succ n ih =>
    intro x hx
    rw [hK.2.2.2.2 (n + 1) x, ih (4 * x) (by linarith), ih (4 * x - 3) (by linarith),
      sub_zero, mul_zero]

/-- The sets outside which the higher derivatives of the step vanish. -/
def p408_C : ℕ → Set ℝ
  | 0 => Set.Icc 0 1
  | (n + 1) => {x | 4 * x + 0 ∈ p408_C n} ∪ {x | 4 * x + (-3) ∈ p408_C n}

theorem p408_C_zero : p408_C 0 = Set.Icc 0 1 := rfl

theorem p408_C_succ (n : ℕ) :
    p408_C (n + 1) = {x | 4 * x + 0 ∈ p408_C n} ∪ {x | 4 * x + (-3) ∈ p408_C n} := rfl

theorem p408_K_supp {K : ℕ → ℝ → ℝ} (hK : p408_IsStep K) :
    ∀ n x, K (n + 1) x ≠ 0 → x ∈ p408_C n := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [p408_C_zero]
    by_contra hmem
    rw [Set.mem_Icc, not_and_or, _root_.not_le, _root_.not_le] at hmem
    rcases hmem with h | h
    · exact hx (p408_K_zero hK 1 x h.le)
    · exact hx (p408_K_one hK 0 x h.le)
  | succ n ih =>
    intro x hx
    rw [p408_C_succ]
    rw [hK.2.2.2.2 (n + 1) x] at hx
    by_cases h1 : K (n + 1) (4 * x) = 0
    · have h2 : K (n + 1) (4 * x - 3) ≠ 0 := by
        intro h2
        rw [h1, h2, sub_zero, mul_zero] at hx
        exact hx rfl
      right
      show 4 * x + (-3) ∈ p408_C n
      rw [← sub_eq_add_neg]
      exact ih _ h2
    · left
      show 4 * x + 0 ∈ p408_C n
      rw [add_zero]
      exact ih _ h1

theorem p408_K_val {K : ℕ → ℝ → ℝ} (hK : p408_IsStep K) :
    ∀ n : ℕ, ∃ c : ℝ, 1 ≤ c ∧ ∀ y, 0 ≤ y → y ≤ 1 → K n (y / (4 : ℝ) ^ n) = c * K 0 y := by
  intro n
  induction n with
  | zero => exact ⟨1, le_refl 1, fun y _ _ => by rw [pow_zero, div_one, one_mul]⟩
  | succ n ih =>
    obtain ⟨c, hc, h⟩ := ih
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    refine ⟨(4 : ℝ) ^ (n + 1) / 3 * c, ?_, fun y hy0 hy1 => ?_⟩
    · have h5 : (4 : ℝ) ^ (n + 1) = 4 ^ n * 4 := pow_succ 4 n
      rw [h5]
      nlinarith
    · have e : 4 * (y / (4 : ℝ) ^ (n + 1)) = y / (4 : ℝ) ^ n := by
        rw [pow_succ]
        ring
      have hle : y / (4 : ℝ) ^ n ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      rw [hK.2.2.2.2 n, e, h y hy0 hy1, p408_K_zero hK n (y / (4 : ℝ) ^ n - 3) (by linarith),
        sub_zero]
      ring

theorem p408_K_lip {K : ℕ → ℝ → ℝ} (hK : p408_IsStep K) (n : ℕ) (x y : ℝ) :
    |K n x - K n y| ≤ p408_B (n + 1) * |x - y| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := K n) (f' := K (n + 1))
    (s := Set.univ) (x := y) (y := x) (C := p408_B (n + 1))
    (fun z _ => (hK.1 n z).hasDerivWithinAt)
    (fun z _ => by rw [Real.norm_eq_abs]; exact p408_K_bound hK (n + 1) z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs] at this

/-- The scales. -/
noncomputable def p408_s : ℕ → ℝ
  | 0 => 1 / 4
  | (m + 1) => (p408_s m) ^ (m + 2) / (8 * p408_B (m + 2))

theorem p408_s_zero : p408_s 0 = 1 / 4 := rfl

theorem p408_s_succ (m : ℕ) : p408_s (m + 1) = (p408_s m) ^ (m + 2) / (8 * p408_B (m + 2)) := rfl

theorem p408_s_pos_le (m : ℕ) : 0 < p408_s m ∧ p408_s m ≤ 1 / 4 := by
  induction m with
  | zero => rw [p408_s_zero]; norm_num
  | succ m ih =>
    obtain ⟨h0, h1⟩ := ih
    have hB := p408_B_ge (m + 2)
    have hp : (p408_s m) ^ (m + 2) ≤ p408_s m :=
      pow_le_of_le_one h0.le (by linarith) (by omega)
    rw [p408_s_succ]
    constructor
    · exact div_pos (pow_pos h0 _) (by linarith)
    · rw [div_le_iff₀ (by linarith)]
      nlinarith

theorem p408_s_pos (m : ℕ) : 0 < p408_s m := (p408_s_pos_le m).1

theorem p408_s_le (m : ℕ) : p408_s m ≤ 1 / 4 := (p408_s_pos_le m).2

theorem p408_s_step (m : ℕ) : p408_s (m + 1) ≤ p408_s m / 8 := by
  have h0 := p408_s_pos m
  have h1 := p408_s_le m
  have hB := p408_B_ge (m + 2)
  have hp : (p408_s m) ^ (m + 2) ≤ p408_s m :=
    pow_le_of_le_one h0.le (by linarith) (by omega)
  rw [p408_s_succ, div_le_iff₀ (by linarith)]
  nlinarith

theorem p408_s_anti : Antitone p408_s :=
  antitone_nat_of_succ_le (fun m => by
    have := p408_s_step m
    have := p408_s_pos m
    linarith)

theorem p408_s_geom (m : ℕ) : p408_s m ≤ ((1 : ℝ) / 2) ^ m := by
  induction m with
  | zero => rw [p408_s_zero]; norm_num
  | succ m ih =>
    have h1 := p408_s_step m
    have h2 := p408_s_pos m
    rw [pow_succ]
    linarith

theorem p408_s_summable : Summable p408_s :=
  Summable.of_nonneg_of_le (fun m => (p408_s_pos m).le) p408_s_geom summable_geometric_two

/-- The `i`-th derivative of the `m`-th term of the series. -/
noncomputable def p408_G (K : ℕ → ℝ → ℝ) (q : ℕ → ℝ) (m i : ℕ) (x : ℝ) : ℝ :=
  ((1 : ℝ) / 2) ^ m * (p408_s m) ^ m / (p408_s m) ^ i * K i ((x - q m) / p408_s m)

/-- The `i`-th derivative of the sum of the series. -/
noncomputable def p408_F (K : ℕ → ℝ → ℝ) (q : ℕ → ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  ∑' m, p408_G K q m i x

/-- The summable bounds. -/
noncomputable def p408_u (i m : ℕ) : ℝ :=
  ((1 : ℝ) / 2) ^ m * (p408_s m) ^ m / (p408_s m) ^ i * p408_B i

theorem p408_G_hasDeriv {K : ℕ → ℝ → ℝ} (hK : p408_IsStep K) (q : ℕ → ℝ) (m i : ℕ) (x : ℝ) :
    HasDerivAt (p408_G K q m i) (p408_G K q m (i + 1) x) x := by
  have hs := p408_s_pos m
  have hin : HasDerivAt (fun x : ℝ => (x - q m) / p408_s m) (1 / p408_s m) x :=
    ((hasDerivAt_id x).sub_const (q m)).div_const (p408_s m)
  have h1 : HasDerivAt (fun x : ℝ => K i ((x - q m) / p408_s m))
      (K (i + 1) ((x - q m) / p408_s m) * (1 / p408_s m)) x :=
    (hK.1 i ((x - q m) / p408_s m)).comp x hin
  have h2 := h1.const_mul (((1 : ℝ) / 2) ^ m * (p408_s m) ^ m / (p408_s m) ^ i)
  have hv : p408_G K q m (i + 1) x = ((1 : ℝ) / 2) ^ m * (p408_s m) ^ m / (p408_s m) ^ i *
      (K (i + 1) ((x - q m) / p408_s m) * (1 / p408_s m)) := by
    unfold p408_G
    rw [pow_succ]
    ring
  rw [hv]
  exact h2

theorem p408_G_bound {K : ℕ → ℝ → ℝ} (hK : p408_IsStep K) (q : ℕ → ℝ) (m i : ℕ) (x : ℝ) :
    |p408_G K q m i x| ≤ p408_u i m := by
  have hs := p408_s_pos m
  have hc : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ m * (p408_s m) ^ m / (p408_s m) ^ i :=
    div_nonneg (mul_nonneg (by positivity) (pow_pos hs m).le) (pow_pos hs i).le
  unfold p408_G p408_u
  rw [abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (p408_K_bound hK i _) hc

theorem p408_u_summable (i : ℕ) : Summable (p408_u i) := by
  rw [← summable_nat_add_iff i]
  have hB := p408_B_ge i
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_)
    (summable_geometric_two.mul_right (p408_B i))
  · have hs := p408_s_pos (m + i)
    unfold p408_u
    exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) (pow_pos hs _).le)
      (pow_pos hs i).le) (by linarith)
  · have hs := p408_s_pos (m + i)
    have hs1 := p408_s_le (m + i)
    have e : p408_u i (m + i) =
        (((1 : ℝ) / 2) ^ m * p408_B i) * (((1 : ℝ) / 2) ^ i * (p408_s (m + i)) ^ m) := by
      unfold p408_u
      rw [pow_add, pow_add, div_mul_eq_mul_div, div_eq_iff (pow_pos hs i).ne']
      ring
    have h1 : ((1 : ℝ) / 2) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (p408_s (m + i)) ^ m ≤ 1 := pow_le_one₀ hs.le (by linarith)
    have h3 : ((1 : ℝ) / 2) ^ i * (p408_s (m + i)) ^ m ≤ 1 := mul_le_one₀ h1 (pow_pos hs m).le h2
    rw [e]
    calc (((1 : ℝ) / 2) ^ m * p408_B i) * (((1 : ℝ) / 2) ^ i * (p408_s (m + i)) ^ m)
        ≤ (((1 : ℝ) / 2) ^ m * p408_B i) * 1 :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg (by positivity) (by linarith))
      _ = ((1 : ℝ) / 2) ^ m * p408_B i := mul_one _

theorem p408_G_summable {K : ℕ → ℝ → ℝ} (hK : p408_IsStep K) (q : ℕ → ℝ) (i : ℕ) (x : ℝ) :
    Summable (fun m => p408_G K q m i x) :=
  Summable.of_norm_bounded (p408_u_summable i)
    (fun m => by rw [Real.norm_eq_abs]; exact p408_G_bound hK q m i x)

theorem p408_F_hasDeriv {K : ℕ → ℝ → ℝ} (hK : p408_IsStep K) (q : ℕ → ℝ) (i : ℕ) (x : ℝ) :
    HasDerivAt (p408_F K q i) (p408_F K q (i + 1) x) x :=
  hasDerivAt_tsum (u := p408_u (i + 1)) (g := fun m => p408_G K q m i)
    (g' := fun m => p408_G K q m (i + 1)) (y₀ := 0) (p408_u_summable (i + 1))
    (fun m y => p408_G_hasDeriv hK q m i y)
    (fun m y => by rw [Real.norm_eq_abs]; exact p408_G_bound hK q m (i + 1) y)
    (p408_G_summable hK q i 0) x

/-- A chain of derivatives computes the iterated derivatives. -/
theorem p408_iter (F : ℕ → ℝ → ℝ) (h : ∀ i x, HasDerivAt (F i) (F (i + 1) x) x) :
    ∀ i, iteratedDeriv i (F 0) = F i := by
  intro i
  induction i with
  | zero => exact iteratedDeriv_zero
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (h i x).deriv

theorem p408_smooth (F : ℕ → ℝ → ℝ) (h : ∀ i x, HasDerivAt (F i) (F (i + 1) x) x) :
    ContDiff ℝ ∞ (F 0) :=
  contDiff_of_differentiable_iteratedDeriv (fun m _ => by
    rw [p408_iter F h m]
    exact fun x => (h m x).differentiableAt)

theorem p408_polyder (p : Polynomial ℝ) (i : ℕ) :
    iteratedDeriv i (fun y => Polynomial.eval y p) =
      fun y => Polynomial.eval y (Polynomial.derivative^[i] p) :=
  p408_iter (fun i y => Polynomial.eval y (Polynomial.derivative^[i] p))
    (fun i x => by
      show HasDerivAt (fun y => Polynomial.eval y (Polynomial.derivative^[i] p))
        (Polynomial.eval x (Polynomial.derivative^[i + 1] p)) x
      rw [Function.iterate_succ_apply']
      exact Polynomial.hasDerivAt _ x) i

/-- Lebesgue measure of an affine preimage. -/
theorem p408_aff (a b : ℝ) (ha : a ≠ 0) (S : Set ℝ) :
    MeasureTheory.volume {x : ℝ | a * x + b ∈ S} =
      ENNReal.ofReal |a⁻¹| * MeasureTheory.volume S := by
  have h : {x : ℝ | a * x + b ∈ S} = (fun x => a * x) ⁻¹' ((fun h => h + b) ⁻¹' S) := rfl
  rw [h, Real.volume_preimage_mul_left ha, MeasureTheory.measure_preimage_add_right]

theorem p408_C_vol (n : ℕ) :
    MeasureTheory.volume (p408_C n) ≤ ENNReal.ofReal (((1 : ℝ) / 2) ^ n) := by
  induction n with
  | zero =>
    rw [p408_C_zero, Real.volume_Icc, sub_zero, pow_zero]
  | succ n ih =>
    rw [p408_C_succ]
    refine le_trans (MeasureTheory.measure_union_le _ _) ?_
    rw [p408_aff 4 0 (by norm_num), p408_aff 4 (-3) (by norm_num)]
    have h4 : |(4 : ℝ)⁻¹| = 1 / 4 := by
      rw [abs_of_pos (by norm_num)]
      norm_num
    rw [h4]
    have e : ENNReal.ofReal (((1 : ℝ) / 2) ^ (n + 1)) =
        ENNReal.ofReal (1 / 4) * ENNReal.ofReal (((1 : ℝ) / 2) ^ n) +
          ENNReal.ofReal (1 / 4) * ENNReal.ofReal (((1 : ℝ) / 2) ^ n) := by
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      rw [pow_succ]
      ring
    rw [e]
    exact add_le_add (mul_le_mul' le_rfl ih) (mul_le_mul' le_rfl ih)

/-- The exceptional sets. -/
def p408_Bad (q : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  ⋃ m, {x : ℝ | (p408_s m)⁻¹ * x + (-(p408_s m)⁻¹ * q m) ∈ p408_C n}

theorem p408_Bad_vol (q : ℕ → ℝ) (n : ℕ) :
    MeasureTheory.volume (p408_Bad q n) ≤
      ENNReal.ofReal ((∑' m, p408_s m) * ((1 : ℝ) / 2) ^ n) := by
  have hsum : Summable (fun m => p408_s m * ((1 : ℝ) / 2) ^ n) := p408_s_summable.mul_right _
  unfold p408_Bad
  rw [← p408_s_summable.tsum_mul_right,
    ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (p408_s_pos m).le (by positivity)) hsum]
  refine le_trans (MeasureTheory.measure_iUnion_le _) (ENNReal.tsum_le_tsum fun m => ?_)
  have hs := p408_s_pos m
  rw [p408_aff _ _ (inv_ne_zero hs.ne'), inv_inv, abs_of_pos hs, ENNReal.ofReal_mul hs.le]
  exact mul_le_mul' le_rfl (p408_C_vol n)

theorem p408_ae (q : ℕ → ℝ) :
    ∀ᶠ x in MeasureTheory.ae (MeasureTheory.volume : MeasureTheory.Measure ℝ),
      ∀ᶠ n in Filter.atTop, x ∉ p408_Bad q n := by
  have hS : 0 ≤ ∑' m, p408_s m := tsum_nonneg (fun m => (p408_s_pos m).le)
  have hsum : Summable (fun n : ℕ => (∑' m, p408_s m) * ((1 : ℝ) / 2) ^ n) :=
    summable_geometric_two.mul_left _
  refine MeasureTheory.ae_eventually_notMem (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (le_trans (ENNReal.tsum_le_tsum (p408_Bad_vol q)) (le_of_eq
      (ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hS (by positivity)) hsum).symm)))

theorem p408_F_zero {K : ℕ → ℝ → ℝ} (hK : p408_IsStep K) (q : ℕ → ℝ) (n : ℕ) (x : ℝ)
    (hx : x ∉ p408_Bad q n) : p408_F K q (n + 1) x = 0 := by
  have h0 : ∀ m, p408_G K q m (n + 1) x = 0 := by
    intro m
    have hmem : ¬ ((p408_s m)⁻¹ * x + (-(p408_s m)⁻¹ * q m) ∈ p408_C n) :=
      fun h => hx (Set.mem_iUnion.2 ⟨m, h⟩)
    have e : (x - q m) / p408_s m = (p408_s m)⁻¹ * x + (-(p408_s m)⁻¹ * q m) := by ring
    have hk : K (n + 1) ((x - q m) / p408_s m) = 0 := by
      by_contra h
      rw [e] at h
      exact hmem (p408_K_supp hK n _ h)
    unfold p408_G
    rw [hk, mul_zero]
  unfold p408_F
  rw [show (fun m => p408_G K q m (n + 1) x) = fun _ => (0 : ℝ) from funext h0, tsum_zero]

/-- Lower terms: the difference is controlled by the Lipschitz bound. -/
theorem p408_dlow {K : ℕ → ℝ → ℝ} (hK : p408_IsStep K) (q : ℕ → ℝ) (k j : ℕ) (hj : j ≤ k)
    (x1 x2 : ℝ) (hx : |x1 - x2| ≤ p408_s (k + 1) / (4 : ℝ) ^ (k + 1)) :
    |p408_G K q j (k + 1) x1 - p408_G K q j (k + 1) x2| ≤
      ((1 : ℝ) / 2) ^ j * (((1 : ℝ) / 2) ^ (k + 1) / 8) := by
  have hsj := p408_s_pos j
  have hsj1 := p408_s_le j
  have hsk := p408_s_pos k
  have hskj : p408_s k ≤ p408_s j := p408_s_anti hj
  have hB := p408_B_ge (k + 2)
  have hBs : p408_B (k + 2) * p408_s (k + 1) = (p408_s k) ^ (k + 2) / 8 := by
    rw [p408_s_succ, mul_div_assoc', div_eq_div_iff (by linarith) (by norm_num)]
    ring
  have hlip := p408_K_lip hK (k + 1) ((x1 - q j) / p408_s j) ((x2 - q j) / p408_s j)
  have hyy : (x1 - q j) / p408_s j - (x2 - q j) / p408_s j = (x1 - x2) / p408_s j := by ring
  rw [hyy, abs_div, abs_of_pos hsj] at hlip
  have hc : (0 : ℝ) ≤ (p408_s j) ^ j / (p408_s j) ^ (k + 1) :=
    div_nonneg (pow_pos hsj j).le (pow_pos hsj _).le
  have hd : p408_G K q j (k + 1) x1 - p408_G K q j (k + 1) x2 =
      ((1 : ℝ) / 2) ^ j * ((p408_s j) ^ j / (p408_s j) ^ (k + 1) *
        (K (k + 1) ((x1 - q j) / p408_s j) - K (k + 1) ((x2 - q j) / p408_s j))) := by
    unfold p408_G
    ring
  rw [hd, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ j), abs_mul,
    abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : |K (k + 1) ((x1 - q j) / p408_s j) - K (k + 1) ((x2 - q j) / p408_s j)| ≤
      p408_B (k + 2) * (p408_s (k + 1) / (4 : ℝ) ^ (k + 1) / p408_s j) :=
    le_trans hlip (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hx hsj.le) (by linarith))
  refine le_trans (mul_le_mul_of_nonneg_left h1 hc) ?_
  have hA : (p408_s j) ^ j / (p408_s j) ^ (k + 1) *
      (p408_B (k + 2) * (p408_s (k + 1) / (4 : ℝ) ^ (k + 1) / p408_s j)) =
      (p408_s j) ^ j * (p408_B (k + 2) * p408_s (k + 1)) /
        ((4 : ℝ) ^ (k + 1) * (p408_s j) ^ (k + 2)) := by
    ring
  rw [hA, hBs, div_le_iff₀ (mul_pos (by positivity) (pow_pos hsj _))]
  have h2 : (p408_s j) ^ j ≤ 1 := pow_le_one₀ hsj.le (by linarith)
  have h3 : (p408_s k) ^ (k + 2) ≤ (p408_s j) ^ (k + 2) := pow_le_pow_left₀ hsk.le hskj _
  have h4 : (1 : ℝ) ≤ ((1 : ℝ) / 2) ^ (k + 1) * (4 : ℝ) ^ (k + 1) := by
    rw [← mul_pow]
    have : (1 : ℝ) / 2 * 4 = 2 := by norm_num
    rw [this]
    exact one_le_pow₀ (by norm_num)
  calc (p408_s j) ^ j * ((p408_s k) ^ (k + 2) / 8)
      ≤ 1 * ((p408_s j) ^ (k + 2) / 8) :=
        mul_le_mul h2 (by linarith) (div_nonneg (pow_pos hsk _).le (by norm_num)) zero_le_one
    _ ≤ (((1 : ℝ) / 2) ^ (k + 1) * (4 : ℝ) ^ (k + 1)) * ((p408_s j) ^ (k + 2) / 8) :=
        mul_le_mul_of_nonneg_right h4 (div_nonneg (pow_pos hsj _).le (by norm_num))
    _ = ((1 : ℝ) / 2) ^ (k + 1) / 8 * ((4 : ℝ) ^ (k + 1) * (p408_s j) ^ (k + 2)) := by ring

/-- Higher terms are uniformly small. -/
theorem p408_dhigh {K : ℕ → ℝ → ℝ} (hK : p408_IsStep K) (q : ℕ → ℝ) (m j : ℕ) (hj : m < j)
    (x : ℝ) : |p408_G K q j m x| ≤ ((1 : ℝ) / 2) ^ j * (((1 : ℝ) / 2) ^ m / 16) := by
  obtain ⟨e, rfl⟩ : ∃ e, j = m + (e + 1) := ⟨j - m - 1, by omega⟩
  have hsj := p408_s_pos (m + (e + 1))
  have hsj1 := p408_s_le (m + (e + 1))
  have hsm := p408_s_pos m
  have hsm1 := p408_s_le m
  have hBm := p408_B_ge m
  have hB2 := p408_B_ge (m + 2)
  have hBB : p408_B m ≤ p408_B (m + 2) := le_trans (p408_B_mono m) (p408_B_mono (m + 1))
  refine le_trans (p408_G_bound hK q _ m x) ?_
  have e1 : p408_u m (m + (e + 1)) = ((1 : ℝ) / 2) ^ (m + (e + 1)) *
      ((p408_s (m + (e + 1))) ^ (e + 1) * p408_B m) := by
    unfold p408_u
    rw [pow_add (p408_s (m + (e + 1))) m (e + 1), div_mul_eq_mul_div,
      div_eq_iff (pow_pos hsj m).ne']
    ring
  rw [e1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : (p408_s (m + (e + 1))) ^ (e + 1) ≤ p408_s (m + (e + 1)) :=
    pow_le_of_le_one hsj.le (by linarith) (Nat.succ_ne_zero e)
  have h2 : p408_s (m + (e + 1)) ≤ p408_s (m + 1) := p408_s_anti (by omega)
  have hpow : (p408_s m) ^ (m + 2) ≤ ((1 : ℝ) / 4) ^ (m + 2) := pow_le_pow_left₀ hsm.le hsm1 _
  have h3 : p408_s (m + 1) * p408_B m ≤ ((1 : ℝ) / 4) ^ (m + 2) / 8 := by
    rw [p408_s_succ, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    have := mul_le_mul hpow hBB (by linarith) (by positivity)
    linarith
  have h4 : ((1 : ℝ) / 4) ^ (m + 2) ≤ ((1 : ℝ) / 2) ^ m / 2 := by
    have e2 : ((1 : ℝ) / 4) ^ (m + 2) = ((1 : ℝ) / 4) ^ m * (1 / 16) := by
      rw [pow_add]
      norm_num
    have h5 : ((1 : ℝ) / 4) ^ m ≤ ((1 : ℝ) / 2) ^ m :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have h6 : (0 : ℝ) < ((1 : ℝ) / 4) ^ m := by positivity
    rw [e2]
    linarith
  calc (p408_s (m + (e + 1))) ^ (e + 1) * p408_B m
      ≤ p408_s (m + 1) * p408_B m :=
        mul_le_mul_of_nonneg_right (le_trans h1 h2) (by linarith)
    _ ≤ ((1 : ℝ) / 4) ^ (m + 2) / 8 := h3
    _ ≤ ((1 : ℝ) / 2) ^ m / 16 := by linarith

/-- The sum of the series is a polynomial on no interval. -/
theorem p408_notpoly {K : ℕ → ℝ → ℝ} (hK : p408_IsStep K) (q : ℕ → ℝ) (hq : DenseRange q)
    (a b : ℝ) (hab : a < b) (m0 : ℕ) :
    ∃ m, m0 ≤ m ∧ ∃ x ∈ Set.Ioo a b, p408_F K q m x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one (by linarith : (0 : ℝ) < (b - a) / 2)
    (by norm_num : (1 : ℝ) / 2 < 1)
  set N := max m0 (max N0 1) with hNdef
  have hOne : ∃ y ∈ Set.Ioo a ((a + b) / 2), y ∉ (Finset.range N).image q :=
    (Set.Ioo_infinite (by linarith)).exists_notMem_finset _
  have hOopen : IsOpen (Set.Ioo a ((a + b) / 2) ∩
      (((Finset.range N).image q : Finset ℝ) : Set ℝ)ᶜ) :=
    isOpen_Ioo.inter (Finset.finite_toSet _).isClosed.isOpen_compl
  obtain ⟨y, hy1, hy2⟩ := hOne
  obtain ⟨m, hm1, hm2⟩ := hq.exists_mem_open hOopen
    ⟨y, hy1, fun hmem => hy2 (Finset.mem_coe.1 hmem)⟩
  have hmN : N ≤ m := by
    by_contra hlt
    exact hm2 (Finset.mem_coe.2 (Finset.mem_image.2 ⟨m, Finset.mem_range.2 (_root_.not_le.1 hlt), rfl⟩))
  have hm0 : m0 ≤ m := le_trans (le_max_left _ _) hmN
  have hmN0 : N0 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hmN
  have hm1' : 1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hmN
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hs := p408_s_pos (k + 1)
  have hssmall : p408_s (k + 1) < (b - a) / 2 :=
    lt_of_le_of_lt (le_trans (p408_s_geom (k + 1))
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmN0)) hN0
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
  have hdiv : p408_s (k + 1) / (4 : ℝ) ^ (k + 1) ≤ p408_s (k + 1) := div_le_self hs.le h4
  have hdivpos : 0 < p408_s (k + 1) / (4 : ℝ) ^ (k + 1) := div_pos hs (by positivity)
  obtain ⟨x2, hx2⟩ : ∃ x2 : ℝ, x2 = q (k + 1) := ⟨_, rfl⟩
  obtain ⟨x1, hx1⟩ : ∃ x1 : ℝ, x1 = q (k + 1) + p408_s (k + 1) / (4 : ℝ) ^ (k + 1) := ⟨_, rfl⟩
  have hqa := hm1.1
  have hqb := hm1.2
  have hx2I : x2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hx1I : x1 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hF1 := hcon (k + 1) hm0 x1 hx1I
  have hF2 := hcon (k + 1) hm0 x2 hx2I
  have hS1 := p408_G_summable hK q (k + 1) x1
  have hS2 := p408_G_summable hK q (k + 1) x2
  set t : ℕ → ℝ := fun j => ((1 : ℝ) / 2) ^ j * (((1 : ℝ) / 2) ^ (k + 1) / 8) with htdef
  have ht : Summable t := summable_geometric_two.mul_right _
  have htsum : ∑' j, t j = 2 * (((1 : ℝ) / 2) ^ (k + 1) / 8) := by
    show ∑' j : ℕ, ((1 : ℝ) / 2) ^ j * (((1 : ℝ) / 2) ^ (k + 1) / 8) = _
    rw [summable_geometric_two.tsum_mul_right, tsum_geometric_two]
  have hdsum : ∑' j, (p408_G K q j (k + 1) x1 - p408_G K q j (k + 1) x2) = 0 := by
    rw [hS1.tsum_sub hS2]
    have e1 : ∑' j, p408_G K q j (k + 1) x1 = p408_F K q (k + 1) x1 := rfl
    have e2 : ∑' j, p408_G K q j (k + 1) x2 = p408_F K q (k + 1) x2 := rfl
    rw [e1, e2, hF1, hF2, sub_zero]
  have htot : ∑' j, ((p408_G K q j (k + 1) x1 - p408_G K q j (k + 1) x2) + t j) =
      2 * (((1 : ℝ) / 2) ^ (k + 1) / 8) := by
    rw [(hS1.sub hS2).tsum_add ht, hdsum, htsum, zero_add]
  have hxx : |x1 - x2| ≤ p408_s (k + 1) / (4 : ℝ) ^ (k + 1) := by
    rw [hx1, hx2, add_sub_cancel_left, abs_of_pos hdivpos]
  have hnonneg : ∀ j, j ≠ k + 1 →
      0 ≤ (p408_G K q j (k + 1) x1 - p408_G K q j (k + 1) x2) + t j := by
    intro j hj
    rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
    · have := p408_dlow hK q k j (by omega) x1 x2 hxx
      rw [abs_le] at this
      simp only [htdef]
      linarith [this.1]
    · have ha1 := p408_dhigh hK q (k + 1) j hgt x1
      have ha2 := p408_dhigh hK q (k + 1) j hgt x2
      rw [abs_le] at ha1 ha2
      simp only [htdef]
      have hp : (0 : ℝ) < ((1 : ℝ) / 2) ^ j * (((1 : ℝ) / 2) ^ (k + 1) / 16) := by positivity
      have he : ((1 : ℝ) / 2) ^ j * (((1 : ℝ) / 2) ^ (k + 1) / 8) =
          2 * (((1 : ℝ) / 2) ^ j * (((1 : ℝ) / 2) ^ (k + 1) / 16)) := by ring
      linarith [ha1.1, ha1.2, ha2.1, ha2.2]
  have hle : (p408_G K q (k + 1) (k + 1) x1 - p408_G K q (k + 1) (k + 1) x2) + t (k + 1) ≤
      2 * (((1 : ℝ) / 2) ^ (k + 1) / 8) := by
    have hle0 := ((hS1.sub hS2).add ht).le_tsum (k + 1) (fun j hj => hnonneg j hj)
    rw [htot] at hle0
    exact hle0
  -- the main term
  obtain ⟨c, hc, hval⟩ := p408_K_val hK (k + 1)
  have hv1 := hval 1 zero_le_one le_rfl
  rw [hK.2.2.1 1 le_rfl, mul_one] at hv1
  have hpp : (p408_s (k + 1)) ^ (k + 1) / (p408_s (k + 1)) ^ (k + 1) = 1 :=
    div_self (pow_pos hs _).ne'
  have hg1 : p408_G K q (k + 1) (k + 1) x1 = ((1 : ℝ) / 2) ^ (k + 1) * c := by
    have e1 : (x1 - q (k + 1)) / p408_s (k + 1) = 1 / (4 : ℝ) ^ (k + 1) := by
      rw [hx1, add_sub_cancel_left, div_right_comm, div_self hs.ne']
    unfold p408_G
    rw [e1, hv1, mul_div_assoc, hpp, mul_one]
  have hg2 : p408_G K q (k + 1) (k + 1) x2 = 0 := by
    have e2 : (x2 - q (k + 1)) / p408_s (k + 1) = 0 := by
      rw [hx2, sub_self, zero_div]
    unfold p408_G
    rw [e2, p408_K_zero hK (k + 1) 0 le_rfl, mul_zero]
  rw [hg1, hg2, sub_zero] at hle
  have hpos : (0 : ℝ) < ((1 : ℝ) / 2) ^ (k + 1) := by positivity
  have htk : (0 : ℝ) ≤ t (k + 1) := by
    simp only [htdef]
    positivity
  have h9 := mul_le_mul_of_nonneg_left hc hpos.le
  linarith

/-- The measure version of the statement fails. -/
theorem p408_counter {K : ℕ → ℝ → ℝ} (hK : p408_IsStep K) :
    ¬ (∀ (c d : ℝ) (f : ℝ → ℝ), c < d →
    ContDiffOn ℝ ∞ f (Set.Ioo c d) →
    (∀ a : ℕ → ℝ, ∀ᶠ x : Set.Ioo c d in MeasureTheory.ae
        (MeasureTheory.Measure.comap (Subtype.val : Set.Ioo c d → ℝ) MeasureTheory.volume),
      Filter.Tendsto (fun n => a n * iteratedDerivWithin n f (Set.Ioo c d) x) Filter.atTop (𝓝 0)) →
    Dense {x : Set.Ioo c d | ∃ (a b : ℝ) (p : Polynomial ℝ),
      (x : ℝ) ∈ Set.Ioo a b ∧ Set.Ioo a b ⊆ Set.Ioo c d ∧
        Set.EqOn f (fun y => Polynomial.eval y p) (Set.Ioo a b)}) := by
  intro h
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq ℝ
  have hF := p408_F_hasDeriv hK q
  have hiter := p408_iter (p408_F K q) hF
  have hsm : ContDiff ℝ ∞ (p408_F K q 0) := p408_smooth (p408_F K q) hF
  have hae : ∀ a : ℕ → ℝ, ∀ᶠ x : Set.Ioo (0 : ℝ) 1 in MeasureTheory.ae
      (MeasureTheory.Measure.comap (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) MeasureTheory.volume),
      Filter.Tendsto (fun n => a n * iteratedDerivWithin n (p408_F K q 0) (Set.Ioo 0 1) x)
        Filter.atTop (𝓝 0) := by
    intro a
    have h1 : ∀ᶠ x in MeasureTheory.ae ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict
        (Set.Ioo (0 : ℝ) 1)),
        Filter.Tendsto (fun n => a n * iteratedDerivWithin n (p408_F K q 0) (Set.Ioo 0 1) x)
          Filter.atTop (𝓝 0) := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [p408_ae q] with x hx hxI
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hx
      refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Filter.eventually_ge_atTop (N + 1)] with n hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hxI, hiter,
        p408_F_zero hK q k x (hN k (by omega)), mul_zero]
    exact (ae_restrict_iff_subtype measurableSet_Ioo).1 h1
  have hD := h 0 1 (p408_F K q 0) zero_lt_one hsm.contDiffOn hae
  have : _root_.Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  obtain ⟨x, a, b, p, hx, _, heq⟩ := hD.nonempty
  have hab : a < b := lt_trans hx.1 hx.2
  obtain ⟨m, hm, y, hy, hne⟩ := p408_notpoly hK q hq a b hab (p.natDegree + 1)
  apply hne
  rw [← hiter m]
  have hev : p408_F K q 0 =ᶠ[𝓝 y] (fun y => Polynomial.eval y p) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy) heq
  rw [hev.iteratedDeriv_eq m, p408_polyder,
    Polynomial.iterate_derivative_eq_zero (by omega : p.natDegree < m)]
  exact Polynomial.eval_zero

end Mo182423Corrected

open scoped Topology ContDiff in
open OMA.S_mo_182423 Mo182423Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_182423.main := by
  obtain ⟨K, hK⟩ := p408_step
  exact ⟨p408_baire, p408_counter hK⟩
