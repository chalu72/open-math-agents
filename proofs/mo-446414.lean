import OMAStatements.S_mo_446414

import Mathlib

/-!
# MathOverflow 446414: the derivative at 0 of s ↦ exp(iλsξ_j)·φ in L² is iλξ_j·φ

The difference quotients converge to v in L², so a subsequence converges almost everywhere; pointwise the quotients
converge to iλξ_j·φ(ξ); limits are unique.
-/

namespace MO446414Corrected
open OMA.S_mo_446414 MeasureTheory

-- The step sizes 1/(k+1) tend to 0 through nonzero values.
theorem p95_steps :
    Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Filter.Eventually.of_forall fun k => ?_⟩
  exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (by positivity))

-- The scalar multiplier t ↦ exp(i λ t c) has derivative i λ c at t = 0.
theorem p95_exp_deriv (lam c : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ) * (c : ℂ)))
      (Complex.I * (lam : ℂ) * (c : ℂ)) 0 := by
  have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 :=
    (HasDerivAt.ofReal_comp (hasDerivAt_id (0 : ℝ))).congr_deriv Complex.ofReal_one
  have h1 := ((h0.const_mul (Complex.I * (lam : ℂ))).mul_const (c : ℂ)).cexp
  exact h1.congr_deriv (by simp)

end MO446414Corrected

open OMA.S_mo_446414 MO446414Corrected MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_446414.main := by
  intro n j lam μ φ u v hu hd
  have hF : Filter.Tendsto (fun k : ℕ => slope u 0 (1 / ((k : ℝ) + 1))) Filter.atTop (nhds v) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).comp p95_steps
  obtain ⟨ns, hns, hae⟩ := (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  have hval : ∀ᵐ ξ ∂μ, ∀ k : ℕ, (slope u 0 (1 / ((k : ℝ) + 1))) ξ =
      slope (fun t : ℝ => Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ) * (ξ j : ℂ))) 0
        (1 / ((k : ℝ) + 1)) * φ ξ := by
    rw [MeasureTheory.ae_all_iff]
    intro k
    filter_upwards [MeasureTheory.Lp.coeFn_smul ((1 / ((k : ℝ) + 1) - 0)⁻¹)
        (u (1 / ((k : ℝ) + 1)) - u 0),
      MeasureTheory.Lp.coeFn_sub (u (1 / ((k : ℝ) + 1))) (u 0),
      hu (1 / ((k : ℝ) + 1)), hu 0] with ξ h1 h2 h3 h4
    rw [slope_def_module, h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4, slope_def_module,
      ← sub_mul, smul_mul_assoc]
  filter_upwards [hae, hval] with ξ h1 h2
  refine tendsto_nhds_unique h1 ?_
  have h3 := (((hasDerivAt_iff_tendsto_slope.mp (p95_exp_deriv lam (ξ j))).comp p95_steps).mul_const
    (φ ξ)).comp hns.tendsto_atTop
  refine h3.congr fun i => ?_
  exact (h2 (ns i)).symm
