import OMAStatements.S_mo_419300

import Mathlib

/-!
# MathOverflow 419300, radial case with the solution regular at the centre: |u′| ≤ (R/(N+γ))·sup|f|

Put a = (N − 1)/(1 + γ) > 0 and H(s) = s^a·(v(s) − M·s/(N + γ)). The equation gives
H′(s) = s^a·(f(s) − M)/(1 + γ) ≤ 0 on (0, R), so H is antitone there. Since v is continuous at 0 and s^a → 0,
H(s) → 0 as s → 0+, hence H ≤ 0 on (0, R), that is v(r) ≤ M·r/(N + γ). The same argument for −v, −w, −f gives the
lower bound, so |v(r)| ≤ M·r/(N + γ) ≤ (R/(N + γ))·M. The constant is attained in the limit r → R by
u = k(r² − R²). The hypotheses on u (continuity on [0, R], u(R) = 0) and the continuity of w are not used.
-/

namespace Mo419300Corrected
open OMA.S_mo_419300

theorem p265_upper {R c b M : ℝ} (hR : 0 < R) (hc : 0 < c) (hb : 0 < b) {v w f : ℝ → ℝ}
    (hv : ContinuousOn v (Set.Ico 0 R))
    (hd : ∀ r ∈ Set.Ioo 0 R, HasDerivAt v (w r) r ∧ c * w r + b * v r / r = f r)
    (hf : ∀ r ∈ Set.Ioo 0 R, f r ≤ M) :
    ∀ r ∈ Set.Ioo 0 R, v r ≤ M * r / (b + c) := by
  have hbc : 0 < b + c := add_pos hb hc
  have ha : 0 < b / c := div_pos hb hc
  have hH : ∀ r ∈ Set.Ioo (0 : ℝ) R,
      HasDerivAt (fun s : ℝ => s ^ (b / c) * (v s - M / (b + c) * s))
        (r ^ (b / c) * ((f r - M) / c)) r := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr.1
    have h1 : HasDerivAt (fun s : ℝ => s ^ (b / c)) (b / c * r ^ (b / c - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr0)
    have h2 : HasDerivAt (fun s : ℝ => v s - M / (b + c) * s) (w r - M / (b + c) * 1) r :=
      (hd r hr).1.sub ((hasDerivAt_id' r).const_mul (M / (b + c)))
    have he : b / c * r ^ (b / c - 1) * (v r - M / (b + c) * r)
        + r ^ (b / c) * (w r - M / (b + c) * 1) = r ^ (b / c) * ((f r - M) / c) := by
      rw [Real.rpow_sub_one hr0, ← (hd r hr).2]
      field_simp
      ring
    exact (h1.mul h2).congr_deriv he
  have hanti : AntitoneOn (fun s : ℝ => s ^ (b / c) * (v s - M / (b + c) * s)) (Set.Ioo 0 R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 R)
    · intro r hr
      exact (hH r hr).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      intro r hr
      exact (hH r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro r hr
      rw [(hH r hr).deriv]
      have hp : 0 < r ^ (b / c) := Real.rpow_pos_of_pos hr.1 _
      have hq : (f r - M) / c ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf r hr)) (le_of_lt hc)
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hp) hq
  have hlim : Filter.Tendsto (fun s : ℝ => s ^ (b / c) * (v s - M / (b + c) * s))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hv0 : Filter.Tendsto v (nhdsWithin 0 (Set.Ioi 0)) (nhds (v 0)) := by
      have h : ContinuousWithinAt v (Set.Ico 0 R) 0 := hv 0 ⟨le_refl 0, hR⟩
      rw [← nhdsWithin_Ioo_eq_nhdsGT hR]
      exact Filter.Tendsto.mono_left h (nhdsWithin_mono 0 Set.Ioo_subset_Ico_self)
    have hp : Filter.Tendsto (fun s : ℝ => s ^ (b / c)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h := (Real.continuousAt_rpow_const 0 (b / c) (Or.inr (le_of_lt ha))).tendsto
      rw [Real.zero_rpow (ne_of_gt ha)] at h
      exact Filter.Tendsto.mono_left h nhdsWithin_le_nhds
    have hid : Filter.Tendsto (fun s : ℝ => s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      Filter.Tendsto.mono_left Filter.tendsto_id nhdsWithin_le_nhds
    have h := hp.mul (hv0.sub (hid.const_mul (M / (b + c))))
    simpa only [zero_mul] using h
  intro r hr
  have hle : r ^ (b / c) * (v r - M / (b + c) * r) ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    have hmem : Set.Ioo 0 r ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT hr.1
    filter_upwards [hmem] with s hs
    exact hanti ⟨hs.1, lt_trans hs.2 hr.2⟩ hr (le_of_lt hs.2)
  have hpos : 0 < r ^ (b / c) := Real.rpow_pos_of_pos hr.1 _
  have h2 : v r - M / (b + c) * r ≤ 0 := by
    by_contra hcon
    exact absurd hle (not_le.mpr (mul_pos hpos (not_le.mp hcon)))
  have h3 : M * r / (b + c) = M / (b + c) * r := by ring
  linarith

end Mo419300Corrected

open OMA.S_mo_419300 Mo419300Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_419300.main := by
  intro N hN R hR γ hγ
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hb : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hNg : (0 : ℝ) < (N : ℝ) + γ := by linarith
  refine ⟨R / ((N : ℝ) + γ), le_of_lt (div_pos hR hNg), ?_⟩
  intro u v w f _ _ hv _ hd M hM hf r hr
  have hmem : ∀ s ∈ Set.Ioo (0 : ℝ) R, s ∈ Set.Icc (0 : ℝ) R :=
    fun s hs => ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  have h1 : v r ≤ M * r / (((N : ℝ) - 1) + (1 + γ)) :=
    p265_upper hR hγ hb hv (fun s hs => ⟨(hd s hs).2.1, (hd s hs).2.2⟩)
      (fun s hs => le_trans (le_abs_self _) (hf s (hmem s hs))) r hr
  have hd' : ∀ s ∈ Set.Ioo (0 : ℝ) R, HasDerivAt (fun t : ℝ => -v t) (-w s) s ∧
      (1 + γ) * (-w s) + ((N : ℝ) - 1) * (-v s) / s = -f s := by
    intro s hs
    refine ⟨(hd s hs).2.1.neg, ?_⟩
    rw [← (hd s hs).2.2]
    ring
  have h2 : -v r ≤ M * r / (((N : ℝ) - 1) + (1 + γ)) :=
    p265_upper (v := fun t : ℝ => -v t) (w := fun t : ℝ => -w t) (f := fun t : ℝ => -f t)
      hR hγ hb hv.neg hd'
      (fun s hs => le_trans (neg_le_abs _) (hf s (hmem s hs))) r hr
  have e : ((N : ℝ) - 1) + (1 + γ) = (N : ℝ) + γ := by ring
  rw [e] at h1 h2
  have h3 : M * r / ((N : ℝ) + γ) ≤ R / ((N : ℝ) + γ) * M := by
    rw [div_mul_eq_mul_div, mul_comm R M]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_lt hr.2) hM) (le_of_lt hNg)
  exact abs_le.mpr ⟨by linarith, by linarith⟩
