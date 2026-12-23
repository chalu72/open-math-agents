import OMAStatements.S_arxiv_2406_05635

import Mathlib

/-!
# arXiv 2406.05635, Lemma 4.1 with inequality (3) read as ρ(ξ)(ξ·ξ_min) ≤ ρ(ξ_min)

Let R be the largest norm of a point of Ω and r = ρ(ξ_min). Then max h = R = max ρ, and a point of Ω on which
⟨x_max, ·⟩ is largest equals R·x_max, which gives (2). The closed ball of radius r lies in Ω, and every y in Ω has
⟨ξ_min, y⟩ ≤ r: otherwise a convex combination of y and a point of the ball is c·ξ_min with c > r. Hence min h = r,
attained at ξ_min, and (3) follows for y = ρ(ξ)·ξ.
-/

namespace Arxiv240605635Corrected
open OMA.S_arxiv_2406_05635

theorem radial_basic {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hc : IsCompact Ω)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior Ω)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ = 1) :
    0 < radialFn Ω ξ ∧ radialFn Ω ξ • ξ ∈ Ω ∧
      ∀ c : ℝ, 0 < c → c • ξ ∈ Ω → c ≤ radialFn Ω ξ := by
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  have hbdd : BddAbove {c : ℝ | 0 < c ∧ c • ξ ∈ Ω} := by
    refine ⟨R, ?_⟩
    rintro c ⟨hc0, hcm⟩
    have h := hR _ hcm
    rwa [norm_smul, hξ, mul_one, Real.norm_eq_abs, abs_of_pos hc0] at h
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hmem : δ / 2 ∈ {c : ℝ | 0 < c ∧ c • ξ ∈ Ω} := by
    refine ⟨by linarith, hball ?_⟩
    rw [mem_ball_zero_iff, norm_smul, hξ, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hle : ∀ c : ℝ, 0 < c → c • ξ ∈ Ω → c ≤ radialFn Ω ξ :=
    fun c h1 h2 => le_csSup hbdd ⟨h1, h2⟩
  have hclosed : IsClosed {c : ℝ | c • ξ ∈ Ω} :=
    hc.isClosed.preimage (continuous_id.smul continuous_const)
  have hcl : radialFn Ω ξ ∈ closure {c : ℝ | 0 < c ∧ c • ξ ∈ Ω} :=
    csSup_mem_closure ⟨_, hmem⟩ hbdd
  have hin : radialFn Ω ξ ∈ {c : ℝ | c • ξ ∈ Ω} :=
    closure_minimal (fun c h => h.2) hclosed hcl
  exact ⟨lt_of_lt_of_le hmem.1 (hle _ hmem.1 hmem.2), hin, hle⟩

theorem support_basic {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hc : IsCompact Ω)
    (hne : Ω.Nonempty) (x : EuclideanSpace ℝ (Fin n)) :
    (∃ y ∈ Ω, supportFn Ω x = inner ℝ x y) ∧ ∀ y ∈ Ω, inner ℝ x y ≤ supportFn Ω x := by
  obtain ⟨y, hy, hmax⟩ := hc.exists_isMaxOn hne
    (f := fun y => (inner ℝ x y : ℝ)) (continuous_const.inner continuous_id).continuousOn
  have hg : IsGreatest {r : ℝ | ∃ y ∈ Ω, r = inner ℝ x y} (inner ℝ x y) := by
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    rintro r ⟨z, hz, rfl⟩
    exact hmax hz
  have he : supportFn Ω x = inner ℝ x y := hg.csSup_eq
  refine ⟨⟨y, hy, he⟩, fun z hz => ?_⟩
  rw [he]
  exact hmax hz

theorem ball_sub {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hc : IsCompact Ω)
    (hconv : Convex ℝ Ω) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior Ω) {r : ℝ}
    (hr : ∀ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ = 1 → r ≤ radialFn Ω ξ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ ≤ r) : z ∈ Ω := by
  by_cases hz0 : z = 0
  · rw [hz0]; exact interior_subset h0
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hu : ‖(‖z‖⁻¹ • z)‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hz0
  obtain ⟨hp, hm, -⟩ := radial_basic hc h0 hu
  have h1 := hr _ hu
  set ρ := radialFn Ω (‖z‖⁻¹ • z) with hρ
  have h2 : (‖z‖ / ρ) • (ρ • (‖z‖⁻¹ • z)) ∈ Ω :=
    hconv.smul_mem_of_zero_mem (interior_subset h0) hm
      ⟨by positivity, (div_le_one hp).mpr (hz.trans h1)⟩
  have h3 : (‖z‖ / ρ) • (ρ • (‖z‖⁻¹ • z)) = z := by
    rw [smul_smul, smul_smul]
    have : ‖z‖ / ρ * ρ * ‖z‖⁻¹ = 1 := by field_simp
    rw [this, one_smul]
  rwa [h3] at h2

theorem slab {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hconv : Convex ℝ Ω) {r : ℝ}
    (hr : 0 < r) (hball : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ r → z ∈ Ω)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ = 1)
    (hmax : ∀ c : ℝ, 0 < c → c • ξ ∈ Ω → c ≤ r)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) : inner ℝ ξ y ≤ r := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = inner ℝ ξ y - r := ⟨_, rfl⟩
  have ha : (inner ℝ ξ y : ℝ) = r + d := by linarith
  have hd0 : 0 < d := by linarith
  have hrd : 0 < r * d := mul_pos hr hd0
  have hY : 0 < ‖y‖ := by
    have := real_inner_le_norm ξ y
    rw [hξ, one_mul] at this
    linarith
  have hden : 0 < ‖y‖ ^ 2 + r * d := by positivity
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = r * d / (‖y‖ ^ 2 + r * d) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  have hemul : e * (‖y‖ ^ 2 + r * d) = r * d := by rw [he]; field_simp
  have he1 : 0 < 1 - e := by
    have : e < 1 := by
      rw [he, div_lt_one hden]
      have : 0 < ‖y‖ ^ 2 := by positivity
      linarith
    linarith
  have heY : e * ‖y‖ ^ 2 ≤ r * d := by nlinarith [mul_pos he0 hrd]
  have hc0 : 0 < r + e * d / 2 := by positivity
  have hsq : ‖(r + e * d / 2) • ξ - e • y‖ ^ 2 ≤ ((1 - e) * r) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hξ,
      ha, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    have k1 : e * (e * ‖y‖ ^ 2) ≤ e * (r * d) := mul_le_mul_of_nonneg_left heY he0.le
    have k2 : 0 ≤ e ^ 2 * (r * d) := by positivity
    have k3 : 0 ≤ e ^ 2 * d ^ 2 := by positivity
    have k4 : 0 ≤ e ^ 2 * r ^ 2 := by positivity
    nlinarith
  have hn : ‖(r + e * d / 2) • ξ - e • y‖ ≤ (1 - e) * r :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hz : (1 - e)⁻¹ • ((r + e * d / 2) • ξ - e • y) ∈ Ω := by
    apply hball
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he1), inv_mul_le_iff₀ he1]
    exact hn
  have hcomb := hconv hy hz he0.le he1.le (by ring)
  rw [smul_smul, mul_inv_cancel₀ he1.ne', one_smul, add_sub_cancel] at hcomb
  have := hmax _ hc0 hcomb
  have : 0 < e * d := mul_pos he0 hd0
  linarith

end Arxiv240605635Corrected

open OMA.S_arxiv_2406_05635 Arxiv240605635Corrected in
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_05635.main := by
  intro n _ Ω hc hconv h0 x_max ξ_min hx hξ hmax hmin
  have h0Ω : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω := interior_subset h0
  have hne : Ω.Nonempty := ⟨0, h0Ω⟩
  obtain ⟨hr, hrm, hrle⟩ := radial_basic hc h0 hξ
  have hball : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ radialFn Ω ξ_min → z ∈ Ω :=
    fun z hz => ball_sub hc hconv h0 hmin hz
  have hslab : ∀ y ∈ Ω, inner ℝ ξ_min y ≤ radialFn Ω ξ_min :=
    fun y hy => slab hconv hr hball hξ hrle hy
  obtain ⟨y₀, hy₀, hy₀max⟩ := hc.exists_isMaxOn hne continuous_norm.continuousOn
  have hR : ∀ y ∈ Ω, ‖y‖ ≤ ‖y₀‖ := fun y hy => hy₀max hy
  have hnorm : ∀ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ = 1 → ‖radialFn Ω ξ • ξ‖ = radialFn Ω ξ := by
    intro ξ h
    rw [norm_smul, h, mul_one, Real.norm_eq_abs, abs_of_pos (radial_basic hc h0 h).1]
  have hRpos : 0 < ‖y₀‖ := by
    have h := hR _ hrm
    rw [hnorm _ hξ] at h
    linarith
  have hy₀ne : y₀ ≠ 0 := norm_pos_iff.mp hRpos
  have hu : ‖(‖y₀‖⁻¹ • y₀)‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hy₀ne
  have hρR : ∀ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ = 1 → radialFn Ω ξ ≤ ‖y₀‖ := by
    intro ξ h
    rw [← hnorm ξ h]
    exact hR _ (radial_basic hc h0 h).2.1
  have hρu : radialFn Ω (‖y₀‖⁻¹ • y₀) = ‖y₀‖ := by
    refine le_antisymm (hρR _ hu) ((radial_basic hc h0 hu).2.2 _ hRpos ?_)
    rw [smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul]
    exact hy₀
  obtain ⟨⟨ys, hys, hyse⟩, -⟩ := support_basic hc hne x_max
  have hle : supportFn Ω x_max ≤ ‖y₀‖ := by
    rw [hyse]
    have h := real_inner_le_norm x_max ys
    rw [hx, one_mul] at h
    exact h.trans (hR _ hys)
  have hge : ‖y₀‖ ≤ supportFn Ω x_max := by
    refine le_trans ?_ (hmax _ hu)
    refine le_trans (le_of_eq ?_) ((support_basic hc hne (‖y₀‖⁻¹ • y₀)).2 _ hy₀)
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hhR : supportFn Ω x_max = ‖y₀‖ := le_antisymm hle hge
  have hyseq : ys = ‖y₀‖ • x_max := by
    have h1 : ‖ys - ‖y₀‖ • x_max‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, real_inner_comm, ← hyse, hhR, hx,
        norm_norm]
      have h2 : ‖ys‖ ^ 2 ≤ ‖y₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR _ hys) 2
      nlinarith
    have h3 : ‖ys - ‖y₀‖ • x_max‖ = 0 :=
      pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h1 (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp h3)
  have hξh : supportFn Ω ξ_min = radialFn Ω ξ_min := by
    obtain ⟨⟨y, hy, hye⟩, hub⟩ := support_basic hc hne ξ_min
    refine le_antisymm (hye ▸ hslab y hy) ?_
    have h := hub _ hrm
    rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, hξ, one_pow, mul_one] at h
  refine ⟨⟨‖y₀‖⁻¹ • y₀, hu, fun ξ h => ?_, ?_⟩, ⟨ξ_min, hξ, fun x h => ?_, hξh⟩,
    fun x _ => ?_, fun ξ h => ?_⟩
  · rw [hρu]; exact hρR ξ h
  · rw [hρu, hhR]
  · rw [hξh]
    have h1 : radialFn Ω ξ_min • x ∈ Ω := by
      apply hball
      rw [norm_smul, h, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    have h2 := (support_basic hc hne x).2 _ h1
    rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, h, one_pow, mul_one] at h2
  · have h1 := (support_basic hc hne x).2 _ hys
    rw [hyseq, real_inner_smul_right] at h1
    rw [hhR, mul_comm]
    exact h1
  · have h1 := hslab _ (radial_basic hc h0 h).2.1
    rwa [real_inner_smul_right, real_inner_comm] at h1
