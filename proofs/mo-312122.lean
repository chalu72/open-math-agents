import OMAStatements.S_mo_312122

import Mathlib

/-!
# MathOverflow 312122: lower bound m / C for the bottom of the Dirichlet form with smooth test functions

For a smooth compactly supported u the energy with coefficient a >= m is at least m times the Dirichlet energy.
-/

namespace MO312122Corrected
open OMA.S_mo_312122 MeasureTheory Set

theorem p127_grad_sq_integrable {d : ℕ} (u : Space d → ℝ) (hu : Test u) :
    Continuous (fun x => ‖fderiv ℝ u x‖ ^ 2) ∧
      Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) := by
  have hc : Continuous (fderiv ℝ u) := hu.1.continuous_fderiv (by simp)
  have hgc : Continuous (fun x => ‖fderiv ℝ u x‖ ^ 2) := (hc.norm).pow 2
  have hs : HasCompactSupport (fderiv ℝ u) := hu.2.1.fderiv (𝕜 := ℝ)
  have hs2 : HasCompactSupport (fun x => ‖fderiv ℝ u x‖ ^ 2) :=
    hs.comp_left (g := fun v : (Space d →L[ℝ] ℝ) => ‖v‖ ^ 2) (by simp)
  exact ⟨hgc, hgc.integrable_of_hasCompactSupport hs2⟩

theorem p127_energy_lower {d : ℕ} (a : Space d → ℝ) (m M : ℝ) (hm : 0 < m)
    (ha : Measurable a) (hae : ∀ᵐ x ∂volume.restrict (Ball d), m ≤ a x ∧ a x ≤ M)
    (u : Space d → ℝ) (hu : Test u) :
    m * energy (fun _ : Space d => 1) u ≤ energy a u := by
  obtain ⟨hgc, hgi⟩ := p127_grad_sq_integrable u hu
  have hgi' : Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) (volume.restrict (Ball d)) :=
    hgi.restrict
  have hai : Integrable (fun x => a x * ‖fderiv ℝ u x‖ ^ 2) (volume.restrict (Ball d)) := by
    refine Integrable.mono' (hgi'.const_mul M)
      (ha.aestronglyMeasurable.mul hgc.aestronglyMeasurable) ?_
    filter_upwards [hae] with x hx
    have h0 : 0 ≤ ‖fderiv ℝ u x‖ ^ 2 := by positivity
    have ha0 : 0 ≤ a x := le_trans hm.le hx.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha0, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right hx.2 h0
  unfold energy
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono_ae ?_ hai ?_
  · exact (hgi'.const_mul m).congr (Filter.Eventually.of_forall fun x => by simp)
  · filter_upwards [hae] with x hx
    have h0 : 0 ≤ ‖fderiv ℝ u x‖ ^ 2 := by positivity
    simp only [one_mul]
    exact mul_le_mul_of_nonneg_right hx.1 h0

end MO312122Corrected

open OMA.S_mo_312122 MO312122Corrected MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_312122.main := by
  intro d _ a m M C hm hC ha hae hP hex
  refine ⟨div_pos hm hC, ?_⟩
  apply le_csInf
  · obtain ⟨u, hu⟩ := hex
    exact ⟨_, u, hu, rfl⟩
  · rintro r ⟨u, hu, rfl⟩
    have h1 := hP u hu
    have h2 := p127_energy_lower a m M hm ha hae u hu
    have h3 : 1 / C ≤ energy (fun _ : Space d => 1) u := by
      rw [div_le_iff₀ hC]; linarith
    calc m / C = m * (1 / C) := by ring
      _ ≤ m * energy (fun _ : Space d => 1) u := mul_le_mul_of_nonneg_left h3 hm.le
      _ ≤ energy a u := h2
