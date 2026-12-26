import OMAStatements.S_mo_258384

import Mathlib

/-!
# Existence and uniqueness for a strongly monotone variational inequality (no fixed-point theorem)

Uniqueness: ⟨x₁ - x₂, F x₁ - F x₂⟩ = -⟨F x₁, x₂ - x₁⟩ - ⟨F x₂, x₁ - x₂⟩ ≤ 0, so α ‖x₁ - x₂‖² ≤ 0.
Existence: take x0 ∈ K and C = K ∩ closedBall x0 (‖F x0‖/α + 1), compact, convex, nonempty.
1. Finite step: for x_1, ..., x_m ∈ C there is a ∈ C with ⟨F x_i, a - x_i⟩ ≤ 0 for all i. Sion's minimax
   theorem on C × simplex for f(a, μ) = Σ μ_i ⟨F x_i, a - x_i⟩ gives a saddle point; at the barycentre
   Σ μ_j x_j the payoff is ≤ 0 by symmetrisation and monotonicity.
2. The closed sets {a ∈ C : ⟨F x, a - x⟩ ≤ 0}, x ∈ C, have the finite intersection property, so they have a
   common point a (compactness).
3. Minty's trick: t ↦ ⟨F(a + t(z - a)), z - a⟩ is continuous on [0, 1] and ≥ 0 on (0, 1], hence ≥ 0 at 0;
   so ⟨F a, z - a⟩ ≥ 0 for z ∈ C.
4. Strong monotonicity gives ‖a - x0‖ ≤ ‖F x0‖/α, so a is interior to the ball; for z ∈ K the point
   a + t(z - a) with small t lies in C, which extends the inequality to all of K.
-/

namespace Mo258384Corrected
open OMA.S_mo_258384

/-! ### Uniqueness (the original `main`) -/

theorem p382_inner_swap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v p q : E) :
    inner ℝ p (v - u) + inner ℝ q (u - v) = -inner ℝ (u - v) (p - q) := by
  rw [← neg_sub u v, inner_neg_right, inner_sub_right (u - v) p q, real_inner_comm (u - v) p,
    real_inner_comm (u - v) q]
  ring

theorem p382_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (F : E → E) (α : ℝ) (hα : 0 < α)
    (hmono : ∀ x ∈ K, ∀ y ∈ K, α * ‖x - y‖ ^ 2 ≤ inner ℝ (x - y) (F x - F y))
    (x₁ : E) (h₁ : x₁ ∈ K) (x₂ : E) (h₂ : x₂ ∈ K)
    (hv₁ : ∀ x ∈ K, 0 ≤ inner ℝ (F x₁) (x - x₁))
    (hv₂ : ∀ x ∈ K, 0 ≤ inner ℝ (F x₂) (x - x₂)) : x₁ = x₂ := by
  have e := p382_inner_swap x₁ x₂ (F x₁) (F x₂)
  have a1 := hv₁ x₂ h₂
  have a2 := hv₂ x₁ h₁
  have a3 := hmono x₁ h₁ x₂ h₂
  have hsq : ‖x₁ - x₂‖ ^ 2 ≤ 0 := by
    by_contra hc
    have hp := mul_pos hα (not_le.mp hc)
    linarith
  have hn : ‖x₁ - x₂‖ = 0 :=
    (pow_eq_zero_iff two_ne_zero).mp (le_antisymm hsq (sq_nonneg ‖x₁ - x₂‖))
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-! ### The finite step: Sion's minimax on `C × stdSimplex` -/

/-- For fixed weights the payoff is affine, hence convex, in the point `a`. -/
theorem p382_convexOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (C : Set E) (hconv : Convex ℝ C) (F : E → E) (x : ι → E)
    (μ : ι → ℝ) :
    ConvexOn ℝ C (fun a : E => ∑ i, μ i * inner ℝ (F (x i)) (a - x i)) := by
  refine ⟨hconv, fun p _ q _ s t _ _ hst => le_of_eq ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hxi : s • p + t • q - x i = s • (p - x i) + t • (q - x i) := by
    have h1 : x i = s • x i + t • x i := by rw [← add_smul, hst, one_smul]
    rw [smul_sub, smul_sub]
    nth_rewrite 1 [h1]
    abel
  rw [hxi, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring

/-- For a fixed point the payoff is linear, hence concave, in the weights. -/
theorem p382_concaveOn {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    ConcaveOn ℝ (stdSimplex ℝ ι) (fun μ : ι → ℝ => ∑ i, μ i * c i) := by
  refine ⟨convex_stdSimplex ℝ ι, fun p _ q _ s t _ _ _ => le_of_eq ?_⟩
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- The payoff at the barycentre `∑ b j • x j` with the weights `b` is nonpositive, by monotonicity. -/
theorem p382_value {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (F : E → E) (x : ι → E) (b : ι → ℝ) (hb : b ∈ stdSimplex ℝ ι)
    (hmono : ∀ i j, 0 ≤ inner ℝ (x i - x j) (F (x i) - F (x j))) :
    (∑ i, b i * inner ℝ (F (x i)) ((∑ j, b j • x j) - x i)) ≤ 0 := by
  have hT : (∑ i, b i * inner ℝ (F (x i)) ((∑ j, b j • x j) - x i)) =
      ∑ i, ∑ j, b i * b j * inner ℝ (F (x i)) (x j - x i) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hw : (∑ j, b j • x j) - x i = ∑ j, b j • (x j - x i) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hb.2, one_smul]
    rw [hw, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [real_inner_smul_right, mul_assoc]
  have h2 : (∑ i, ∑ j, b i * b j * inner ℝ (F (x i)) (x j - x i)) +
      (∑ i, ∑ j, b i * b j * inner ℝ (F (x i)) (x j - x i)) =
      ∑ i, ∑ j, b i * b j *
        (inner ℝ (F (x i)) (x j - x i) + inner ℝ (F (x j)) (x i - x j)) := by
    nth_rewrite 2 [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have h3 : (∑ i, ∑ j, b i * b j *
      (inner ℝ (F (x i)) (x j - x i) + inner ℝ (F (x j)) (x i - x j))) ≤ 0 := by
    refine Finset.sum_nonpos (fun i _ => Finset.sum_nonpos (fun j _ => ?_))
    rw [p382_inner_swap (x i) (x j) (F (x i)) (F (x j))]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hb.1 i) (hb.1 j))
      (neg_nonpos.mpr (hmono i j))
  rw [hT]
  linarith

/-- Finite step: for finitely many points `x i` of a compact convex set `C` on which `F` is
monotone there is `a ∈ C` with `⟪F (x i), a - x i⟫ ≤ 0` for all `i`. -/
theorem p382_finite {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (C : Set E) (hne : C.Nonempty) (hconv : Convex ℝ C)
    (hcomp : IsCompact C) (F : E → E)
    (hmono : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ inner ℝ (x - y) (F x - F y))
    (x : ι → E) (hx : ∀ i, x i ∈ C) :
    ∃ a ∈ C, ∀ i, inner ℝ (F (x i)) (a - x i) ≤ 0 := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨a, ha⟩ := hne
    exact ⟨a, ha, fun i => isEmptyElim i⟩
  obtain ⟨i0⟩ := hι
  obtain ⟨a, ha, b, hb, hsad⟩ := Sion.exists_isSaddlePointOn (X := C) (Y := stdSimplex ℝ ι)
    (f := fun (a : E) (μ : ι → ℝ) => ∑ i, μ i * inner ℝ (F (x i)) (a - x i))
    hne hconv hcomp
    (fun μ _ => (Continuous.lowerSemicontinuous (by fun_prop)).lowerSemicontinuousOn C)
    (fun μ _ => (p382_convexOn C hconv F x μ).quasiconvexOn)
    (convex_stdSimplex ℝ ι) ⟨Pi.single i0 1, single_mem_stdSimplex ℝ i0⟩
    (isCompact_stdSimplex ℝ ι)
    (fun a _ => (Continuous.upperSemicontinuous (by fun_prop)).upperSemicontinuousOn _)
    (fun a _ => (p382_concaveOn (fun i => inner ℝ (F (x i)) (a - x i))).quasiconcaveOn)
  have hw : (∑ j, b j • x j) ∈ C :=
    hconv.sum_mem (fun j _ => hb.1 j) hb.2 (fun j _ => hx j)
  have hval := p382_value F x b hb (fun i j => hmono (x i) (hx i) (x j) (hx j))
  refine ⟨a, ha, fun i => ?_⟩
  have h1 : (∑ k, (Pi.single i (1 : ℝ) : ι → ℝ) k * inner ℝ (F (x k)) (a - x k)) ≤
      ∑ i, b i * inner ℝ (F (x i)) ((∑ j, b j • x j) - x i) :=
    hsad _ hw _ (single_mem_stdSimplex ℝ i)
  have h2 : (∑ k, (Pi.single i (1 : ℝ) : ι → ℝ) k * inner ℝ (F (x k)) (a - x k)) =
      inner ℝ (F (x i)) (a - x i) := by
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, one_mul]
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [h2] at h1
  exact h1.trans hval

/-! ### Finite intersection property: a Minty point of `C` -/

theorem p382_minty_point {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (hne : C.Nonempty) (hconv : Convex ℝ C) (hcomp : IsCompact C) (F : E → E)
    (hmono : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ inner ℝ (x - y) (F x - F y)) :
    ∃ a ∈ C, ∀ x ∈ C, inner ℝ (F x) (a - x) ≤ 0 := by
  classical
  have htc : ∀ x : E, IsClosed {a : E | x ∈ C → inner ℝ (F x) (a - x) ≤ 0} := by
    intro x
    by_cases hx : x ∈ C
    · have h : {a : E | x ∈ C → inner ℝ (F x) (a - x) ≤ 0} =
          {a : E | inner ℝ (F x) (a - x) ≤ 0} := by
        ext a
        exact ⟨fun h => h hx, fun h _ => h⟩
      rw [h]
      exact isClosed_le (by fun_prop) continuous_const
    · have h : {a : E | x ∈ C → inner ℝ (F x) (a - x) ≤ 0} = Set.univ := by
        ext a
        exact ⟨fun _ => Set.mem_univ a, fun _ h => absurd h hx⟩
      rw [h]
      exact isClosed_univ
  have hst : ∀ u : Finset E,
      (C ∩ ⋂ x ∈ u, {a : E | x ∈ C → inner ℝ (F x) (a - x) ≤ 0}).Nonempty := by
    intro u
    obtain ⟨a, ha, h⟩ := p382_finite C hne hconv hcomp F hmono
      (fun i : {y // y ∈ u.filter (fun y => y ∈ C)} => i.1)
      (fun i => (Finset.mem_filter.mp i.2).2)
    exact ⟨a, ha, Set.mem_iInter₂.mpr
      (fun y hy hyC => h ⟨y, Finset.mem_filter.mpr ⟨hy, hyC⟩⟩)⟩
  obtain ⟨a, haC, ha⟩ := hcomp.inter_iInter_nonempty _ htc hst
  exact ⟨a, haC, fun x hx => Set.mem_iInter.mp ha x hx⟩

/-! ### Minty's trick -/

theorem p382_minty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (hconv : Convex ℝ C) (F : E → E) (hF : ContinuousOn F C) (a : E) (ha : a ∈ C)
    (h : ∀ x ∈ C, inner ℝ (F x) (a - x) ≤ 0) :
    ∀ z ∈ C, 0 ≤ inner ℝ (F a) (z - a) := by
  intro z hz
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, a + t • (z - a) ∈ C :=
    fun t ht => hconv.add_smul_sub_mem ha hz ht
  have hcont : ContinuousOn (fun t : ℝ => inner ℝ (F (a + t • (z - a))) (z - a))
      (Set.Icc 0 1) :=
    (hF.comp (Continuous.continuousOn (by fun_prop)) hg).inner continuousOn_const
  have hpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (fun _ : ℝ => (0 : ℝ)) t ≤ (fun t : ℝ => inner ℝ (F (a + t • (z - a))) (z - a)) t := by
    intro t ht
    have h1 := h _ (hg t ⟨ht.1.le, ht.2⟩)
    have h2 : a - (a + t • (z - a)) = -(t • (z - a)) := by abel
    rw [h2, inner_neg_right, real_inner_smul_right] at h1
    have h3 : 0 ≤ t * inner ℝ (F (a + t • (z - a))) (z - a) := by linarith
    exact (mul_nonneg_iff_of_pos_left ht.1).mp h3
  have hcl : closure (Set.Ioc (0 : ℝ) 1) = Set.Icc 0 1 := closure_Ioc zero_ne_one
  have h0 := le_on_closure hpos (by rw [hcl]; exact continuousOn_const)
    (by rw [hcl]; exact hcont) (x := 0) (by rw [hcl]; exact Set.left_mem_Icc.mpr zero_le_one)
  simpa only [zero_smul, add_zero] using h0

/-! ### Existence -/

theorem p382_exists {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (K : Set E) (F : E → E) (α : ℝ) (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (hF : ContinuousOn F K) (hα : 0 < α)
    (hmono : ∀ x ∈ K, ∀ y ∈ K, α * ‖x - y‖ ^ 2 ≤ inner ℝ (x - y) (F x - F y)) :
    ∃ a ∈ K, ∀ z ∈ K, 0 ≤ inner ℝ (F a) (z - a) := by
  obtain ⟨x0, hx0⟩ := hne
  have hR : 0 ≤ ‖F x0‖ / α + 1 := by positivity
  have hCk : IsCompact (K ∩ Metric.closedBall x0 (‖F x0‖ / α + 1)) :=
    (ProperSpace.isCompact_closedBall x0 _).inter_left hcl
  have hCc : Convex ℝ (K ∩ Metric.closedBall x0 (‖F x0‖ / α + 1)) :=
    hconv.inter (convex_closedBall x0 _)
  have hx0C : x0 ∈ K ∩ Metric.closedBall x0 (‖F x0‖ / α + 1) :=
    ⟨hx0, Metric.mem_closedBall_self hR⟩
  have hmonoC : ∀ x ∈ K ∩ Metric.closedBall x0 (‖F x0‖ / α + 1),
      ∀ y ∈ K ∩ Metric.closedBall x0 (‖F x0‖ / α + 1), 0 ≤ inner ℝ (x - y) (F x - F y) :=
    fun x hx y hy => le_trans (mul_nonneg hα.le (sq_nonneg _)) (hmono x hx.1 y hy.1)
  obtain ⟨a, haC, ha⟩ := p382_minty_point _ ⟨x0, hx0C⟩ hCc hCk F hmonoC
  have hvi := p382_minty _ hCc F (hF.mono Set.inter_subset_left) a haC ha
  have h1 := hvi x0 hx0C
  have h2 := hmono a haC.1 x0 hx0
  have h3 : inner ℝ (a - x0) (F a - F x0) ≤ ‖a - x0‖ * ‖F x0‖ := by
    have e := p382_inner_swap a x0 (F a) (F x0)
    have e2 : -inner ℝ (F x0) (a - x0) ≤ ‖F x0‖ * ‖a - x0‖ := by
      have e3 := real_inner_le_norm (-F x0) (a - x0)
      rwa [inner_neg_left, norm_neg] at e3
    linarith
  have h4 : ‖a - x0‖ ≤ ‖F x0‖ / α := by
    rw [le_div_iff₀ hα]
    rcases (norm_nonneg (a - x0)).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      exact norm_nonneg _
    · have h5 : ‖a - x0‖ * (‖a - x0‖ * α) ≤ ‖a - x0‖ * ‖F x0‖ := by linarith
      exact le_of_mul_le_mul_left h5 hpos
  refine ⟨a, haC.1, fun z hz => ?_⟩
  have hden : 0 < 1 + ‖z - a‖ := by positivity
  have ht0 : 0 < 1 / (1 + ‖z - a‖) := by positivity
  have ht1 : 1 / (1 + ‖z - a‖) ≤ 1 := by
    rw [div_le_one hden]
    linarith [norm_nonneg (z - a)]
  have ht2 : 1 / (1 + ‖z - a‖) * ‖z - a‖ ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ hden]
    linarith
  have hwK : a + (1 / (1 + ‖z - a‖)) • (z - a) ∈ K :=
    hconv.add_smul_sub_mem haC.1 hz ⟨ht0.le, ht1⟩
  have hwB : a + (1 / (1 + ‖z - a‖)) • (z - a) ∈ Metric.closedBall x0 (‖F x0‖ / α + 1) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have e : a + (1 / (1 + ‖z - a‖)) • (z - a) - x0 =
        (a - x0) + (1 / (1 + ‖z - a‖)) • (z - a) := by abel
    rw [e]
    have e2 := norm_add_le (a - x0) ((1 / (1 + ‖z - a‖)) • (z - a))
    rw [norm_smul, Real.norm_of_nonneg ht0.le] at e2
    linarith
  have h6 := hvi _ ⟨hwK, hwB⟩
  rw [add_sub_cancel_left, real_inner_smul_right] at h6
  exact (mul_nonneg_iff_of_pos_left ht0).mp h6

end Mo258384Corrected

open OMA.S_mo_258384 Mo258384Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_258384.main := by
  intro n K F α hne hcl hconv hF hα hmono
  obtain ⟨a, haK, ha⟩ := p382_exists K F α hne hcl hconv hF hα hmono
  exact ⟨a, ⟨haK, ha⟩, fun y hy => p382_unique K F α hα hmono y hy.1 a haK hy.2 ha⟩
