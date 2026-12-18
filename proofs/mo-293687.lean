import OMAStatements.S_mo_293687

import Mathlib

/-!
# MathOverflow 293687: the pointwise-in-time extension operator, with smooth test functions

E u = A ∘ u; a bounded linear map commutes with the Bochner integral, so weak time derivatives are preserved.
-/

namespace MO293687Corrected
open OMA.S_mo_293687 MeasureTheory Set
open scoped ENNReal NNReal

theorem p127_smul_comp {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : X →L[ℝ] Y) (μ : Measure ℝ) (c : ℝ → ℝ) (f : ℝ → X)
    (hi : Integrable (fun t => c t • f t) μ) :
    Integrable (fun t => c t • A (f t)) μ ∧
      (∫ t, c t • A (f t) ∂μ) = A (∫ t, c t • f t ∂μ) := by
  have he : (fun t => A (c t • f t)) = (fun t => c t • A (f t)) := by
    funext t
    exact A.map_smul (c t) (f t)
  have h1 : Integrable (fun t => A (c t • f t)) μ := A.integrable_comp hi
  rw [he] at h1
  refine ⟨h1, ?_⟩
  rw [← he]
  exact ContinuousLinearMap.integral_comp_comm A hi

theorem p127_eLpNorm_comp {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (μ : Measure ℝ) (f : ℝ → X) (p : ℝ≥0∞) :
    eLpNorm (fun t => A (f t)) p μ ≤ (‖A‖₊ : ℝ≥0∞) * eLpNorm f p μ := by
  have h := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (μ := μ) (f := fun t => A (f t))
    (g := f) (c := ‖A‖₊) (Filter.Eventually.of_forall fun t => A.le_opNNNorm (f t)) p
  simpa [ENNReal.smul_def] using h

end MO293687Corrected

open scoped ENNReal NNReal in
open OMA.S_mo_293687 MO293687Corrected MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_293687.main := by
  intro X Y _ _ _ _ _ _ R A hRA
  refine ⟨‖A‖₊ + 1, by positivity, ?_⟩
  intro T r s _ _ _
  let E : (Fin (r + 1) → ℝ → X) →ₗ[ℝ] (Fin (r + 1) → ℝ → Y) :=
    { toFun := fun u j t => A (u j t)
      map_add' := by
        intro u v
        funext j t
        simp only [Pi.add_apply, map_add]
      map_smul' := by
        intro c u
        funext j t
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply] }
  refine ⟨E, fun u j t => rfl, ?_⟩
  intro u hu
  obtain ⟨hmem, hder⟩ := hu
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro j
    exact A.comp_memLp' (hmem j)
  · intro j φ hφ hφs hφT
    obtain ⟨i1, i2, heq⟩ := hder j φ hφ hφs hφT
    obtain ⟨k1, e1⟩ := p127_smul_comp A (volume.restrict (Ioo 0 T)) (deriv φ) (u j.castSucc) i1
    obtain ⟨k2, e2⟩ := p127_smul_comp A (volume.restrict (Ioo 0 T)) φ (u j.succ) i2
    refine ⟨k1, k2, ?_⟩
    change (∫ t, deriv φ t • A (u j.castSucc t) ∂(volume.restrict (Ioo 0 T))) =
      -(∫ t, φ t • A (u j.succ t) ∂(volume.restrict (Ioo 0 T)))
    rw [e1, e2, heq, map_neg]
  · exact Filter.Eventually.of_forall fun t j => hRA (u j t)
  · calc (∑ j, eLpNorm (E u j) (s : ℝ≥0∞) (volume.restrict (Ioo 0 T)))
          ≤ ∑ j, (‖A‖₊ : ℝ≥0∞) * eLpNorm (u j) (s : ℝ≥0∞) (volume.restrict (Ioo 0 T)) :=
            Finset.sum_le_sum fun j _ => p127_eLpNorm_comp A _ (u j) _
      _ = (‖A‖₊ : ℝ≥0∞) * ∑ j, eLpNorm (u j) (s : ℝ≥0∞) (volume.restrict (Ioo 0 T)) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ ((‖A‖₊ + 1 : ℝ≥0) : ℝ≥0∞) * ∑ j, eLpNorm (u j) (s : ℝ≥0∞) (volume.restrict (Ioo 0 T)) := by
            gcongr
            exact_mod_cast le_self_add
