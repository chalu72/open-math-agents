import OMAStatements.S_mo_203788

import Mathlib

/-!
# Order-two decay of the normal component of the residual (MathOverflow 203788)

Let g(x) = ⟨residual(x), ∇d(x)⟩. On the collar U, |∇d| = 1, so g = ⟨∇φ, ∇d⟩ − |∇φ| ≤ 0 by Cauchy–Schwarz. g is C² on the
open set U and vanishes on the boundary, so every boundary point is a local maximum of g and Dg = 0 there. The boundary
is compact, so a closed thickening of it is compact and lies in U; the second derivative of g is bounded there by M. For
x near the boundary and a nearest boundary point y, the mean value inequality applied to Dg and then to g on the ball
around y gives |g(x)| ≤ (|M|+1)·dist(x, ∂Ω)². The Hopf lemma and the eigenvalue equation are not used.
-/

namespace Mo203788Sharpened
open OMA.S_mo_203788

-- A C^2 function which is nonpositive on an open set U and zero on a compact K inside U
-- is bounded by a multiple of the squared distance to K, uniformly near K.
theorem p179_quadratic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {K U : Set E} {g : E → ℝ} (hK : IsCompact K) (hne : K.Nonempty) (hU : IsOpen U)
    (hKU : K ⊆ U) (hg : ContDiffOn ℝ 2 g U) (hle : ∀ x ∈ U, g x ≤ 0) (hz : ∀ x ∈ K, g x = 0) :
    ∃ C > (0 : ℝ), ∃ r > (0 : ℝ), ∀ x, Metric.infDist x K < r →
      |g x| ≤ C * (Metric.infDist x K) ^ 2 := by
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hat : ∀ x ∈ U, ContDiffAt ℝ 2 g x := fun x hx => hg.contDiffAt (hU.mem_nhds hx)
  have hd1 : ∀ x ∈ U, ContDiffAt ℝ 1 (fderiv ℝ g) x := fun x hx =>
    (hat x hx).fderiv_right (by norm_num)
  have hd2 : ContinuousOn (fderiv ℝ (fderiv ℝ g)) (Metric.cthickening r K) := fun x hx =>
    (((hd1 x (hrU hx)).fderiv_right (m := 0) (by norm_num)).continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := (hK.cthickening (r := r)).exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ g)) hd2
  have hC : 0 < |M| + 1 := by positivity
  refine ⟨|M| + 1, hC, r, hr, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hK.exists_infDist_eq_dist hne x
  have hball : Metric.closedBall y (dist x y) ⊆ Metric.cthickening r K :=
    (Metric.closedBall_subset_closedBall (by rw [← hxy]; exact hx.le)).trans
      (Metric.closedBall_subset_cthickening hy r)
  have hyb : y ∈ Metric.closedBall y (dist x y) := Metric.mem_closedBall_self dist_nonneg
  have hxb : x ∈ Metric.closedBall y (dist x y) := Metric.mem_closedBall.2 le_rfl
  have hconv : Convex ℝ (Metric.closedBall y (dist x y)) := convex_closedBall y _
  have hmax : IsLocalMax g y := by
    filter_upwards [hU.mem_nhds (hKU hy)] with z hzU
    rw [hz y hy]
    exact hle z hzU
  have h0 : fderiv ℝ g y = 0 := hmax.fderiv_eq_zero
  have h1 : ∀ z ∈ Metric.closedBall y (dist x y), ‖fderiv ℝ g z‖ ≤ (|M| + 1) * dist x y := by
    intro z hzb
    have h := hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ g)
      (C := |M| + 1)
      (fun w hw => (hd1 w (hrU (hball hw))).differentiableAt (by norm_num))
      (fun w hw => (hM w (hball hw)).trans ((le_abs_self M).trans (by linarith))) hyb hzb
    rw [h0, sub_zero, ← dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.1 hzb) hC.le)
  have h2 := hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g)
    (fun w hw => (hat w (hrU (hball hw))).differentiableAt (by norm_num)) h1 hyb hxb
  rw [hz y hy, sub_zero, ← dist_eq_norm, Real.norm_eq_abs] at h2
  rw [hxy]
  calc |g x| ≤ (|M| + 1) * dist x y * dist x y := h2
    _ = (|M| + 1) * dist x y ^ 2 := by ring

-- By Cauchy-Schwarz the normal component of the residual is nonpositive where d has unit gradient.
theorem p179_nonpos {n : ℕ} (φ d : Space n → ℝ) (x : Space n) (h : ‖gradient d x‖ = 1) :
    inner ℝ (gradient φ x - ‖gradient φ x‖ • gradient d x) (gradient d x) ≤ 0 := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h]
  have := real_inner_le_norm (gradient φ x) (gradient d x)
  rw [h] at this
  linarith

theorem p179_contDiffOn_gradient {n : ℕ} {U : Set (Space n)} {d : Space n → ℝ} (hU : IsOpen U)
    (hd : ContDiffOn ℝ (⊤ : ℕ∞) d U) : ContDiffOn ℝ 2 (gradient d) U := by
  have h3 : ((2 : WithTop ℕ∞) + 1) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    have h4 : ((3 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
    refine le_trans (le_of_eq ?_) h4
    norm_num
  have h : ContDiffOn ℝ 2 (fderiv ℝ d) U := hd.fderiv_of_isOpen hU h3
  exact (InnerProductSpace.toDual ℝ (Space n)).symm.contDiff.comp_contDiffOn h

theorem p179_frontier_nonempty {n : ℕ} (hn : 0 < n) {Ω : Set (Space n)}
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) : (frontier Ω).Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (Space n) := inferInstance
  have : NoncompactSpace (Space n) := NormedSpace.noncompactSpace ℝ (Space n)
  refine nonempty_frontier_iff.2 ⟨hne, fun h => ?_⟩
  rw [h] at hb
  exact noncompact_univ (Space n) (Metric.isCompact_of_isClosed_isBounded isClosed_univ hb)

end Mo203788Sharpened

open OMA.S_mo_203788 Mo203788Sharpened in
theorem OMA.solution : type_of% @OMA.S_mo_203788.main := by
  intro n hn Ω U φ d H
  rcases Ω.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, 1, one_pos, fun x hx => ?_⟩
    rw [he] at hx
    exact absurd hx (Set.notMem_empty x)
  have hK : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (H.domain_bounded.closure.subset frontier_subset_closure)
  have hs : ContDiffOn ℝ 2 (fun x => gradient φ x - ‖gradient φ x‖ • gradient d x) U :=
    H.smooth_residual
  have hz : ∀ x ∈ frontier Ω, gradient φ x - ‖gradient φ x‖ • gradient d x = 0 :=
    fun x hx => (H.boundary_values x hx).2
  obtain ⟨C, hC, r, hr, h⟩ := p179_quadratic
    (g := fun x => inner ℝ (gradient φ x - ‖gradient φ x‖ • gradient d x) (gradient d x)) hK
    (p179_frontier_nonempty hn H.domain_bounded hne) H.collar_open H.collar_contains
    (hs.inner ℝ (p179_contDiffOn_gradient H.collar_open H.smooth_distance))
    (fun x hx => p179_nonpos φ d x (H.unit_normal x hx))
    (fun x hx => by
      show inner ℝ (gradient φ x - ‖gradient φ x‖ • gradient d x) (gradient d x) = 0
      rw [hz x hx, inner_zero_left])
  exact ⟨C, hC, r, hr, fun x _ hx => h x hx⟩
