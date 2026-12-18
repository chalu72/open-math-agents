import OMAStatements.S_mo_363801

import Mathlib

/-!
# MathOverflow 363801: no smooth factorization V = W(X) when F p differs from the range of DV(p)

At a point p of M the product rule gives DV(p) = W(p) ∘ DX(p), so the range of DV(p) lies in F p.
-/

namespace MO363801Corrected
open OMA.S_mo_363801

theorem p132_finrank_range {a b : ℕ} (f : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin b))
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin a))) (hK : f.ker = K) :
    Module.finrank ℝ f.range + Module.finrank ℝ K = a := by
  have h := LinearMap.finrank_range_add_finrank_ker (f : EuclideanSpace ℝ (Fin a) →ₗ[ℝ] EuclideanSpace ℝ (Fin b))
  rw [finrank_euclideanSpace_fin] at h
  rw [← hK]
  exact h

end MO363801Corrected

open OMA.S_mo_363801 MO363801Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_363801.main := by
  intro n k _ hkn M T F V hReg _ _ hVT p hp hFne ⟨U, W, X, hU, hpU, hW, hX, hVWX, hMU⟩
  have h1 : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hUn : U ∈ nhds p := hU.mem_nhds hpU
  have hWd : DifferentiableAt ℝ W p := (hW.contDiffAt hUn).differentiableAt h1
  have hXd : DifferentiableAt ℝ X p := (hX.contDiffAt hUn).differentiableAt h1
  obtain ⟨hX0, -, hWF⟩ := hMU p ⟨hp, hpU⟩
  have hev : V =ᶠ[nhds p] fun q => W q (X q) :=
    Filter.eventually_of_mem hUn (fun q hq => (hVWX q hq).1)
  have hD : fderiv ℝ V p = (W p).comp (fderiv ℝ X p) := by
    rw [hev.fderiv_eq, fderiv_clm_apply hWd hXd, hX0, map_zero, add_zero]
  have hle : (fderiv ℝ V p).range ≤ F p := by
    rw [hD, ← hWF]
    exact LinearMap.range_comp_le_range _ _
  obtain ⟨hTker, -, hTF⟩ := hVT p hp
  obtain ⟨U', g, -, -, -, -, hgs, hgker⟩ := hReg p hp
  have hg : Module.finrank ℝ (fderiv ℝ g p).range + Module.finrank ℝ (T p) = n :=
    p132_finrank_range (fderiv ℝ g p) (T p) hgker
  have hgr : (fderiv ℝ g p).range = ⊤ := LinearMap.range_eq_top.mpr hgs
  have hr : Module.finrank ℝ (fderiv ℝ g p).range = n - k := by
    rw [hgr, finrank_top, finrank_euclideanSpace_fin]
  have hv : Module.finrank ℝ (fderiv ℝ V p).range + Module.finrank ℝ (T p) = n :=
    p132_finrank_range (fderiv ℝ V p) (T p) hTker
  have hf : Module.finrank ℝ (T p) + Module.finrank ℝ (F p) = n := by
    have h := Submodule.finrank_add_eq_of_isCompl hTF
    rw [finrank_euclideanSpace_fin] at h
    exact h
  exact hFne (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
