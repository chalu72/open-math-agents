import OMAStatements.S_mo_450033

import Mathlib

/-!
# MathOverflow 450033 on a connected manifold of positive dimension: a trivial infinite jet does not force the identity

On the plane ℝ × ℝ let F(x, y) = (x, y + g(x)), where g is the smooth function that is 0 for x ≤ 0 and exp(−1/x) for
x > 0. F is a diffeomorphism with inverse (x, y) ↦ (x, y − g(x)). It is the identity on the open half-plane x < 0, so at
p = (−1, 0) it fixes p and all its derivatives agree with those of the identity; but F(1, 0) = (1, g(1)) ≠ (1, 0).
-/

namespace Mo450033Corrected
open OMA.S_mo_450033
open scoped Manifold ContDiff

/-- The shear `(x, y) ↦ (x, y + g x)` of the plane, `g = expNegInvGlue`, with the explicit
inverse `(x, y) ↦ (x, y - g x)`. -/
noncomputable def planeShear450033 :
    Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞ where
  toFun v := (v.1, v.2 + expNegInvGlue v.1)
  invFun v := (v.1, v.2 - expNegInvGlue v.1)
  left_inv v := by
    refine Prod.ext rfl ?_
    show v.2 + expNegInvGlue v.1 - expNegInvGlue v.1 = v.2
    ring
  right_inv v := by
    refine Prod.ext rfl ?_
    show v.2 - expNegInvGlue v.1 + expNegInvGlue v.1 = v.2
    ring
  contMDiff_toFun := contMDiff_iff_contDiff.2
    (contDiff_fst.prodMk (contDiff_snd.add (expNegInvGlue.contDiff.comp contDiff_fst)))
  contMDiff_invFun := contMDiff_iff_contDiff.2
    (contDiff_fst.prodMk (contDiff_snd.sub (expNegInvGlue.contDiff.comp contDiff_fst)))

theorem planeShear450033_apply (v : ℝ × ℝ) :
    planeShear450033 v = (v.1, v.2 + expNegInvGlue v.1) := rfl

/-- The shear is the identity on the open half-plane `x < 0`, a neighbourhood of `(-1, 0)`. -/
theorem planeShear450033_eventuallyEq :
    (fun v : ℝ × ℝ => planeShear450033 v) =ᶠ[nhds ((-1 : ℝ), (0 : ℝ))] id := by
  have hopen : IsOpen {v : ℝ × ℝ | v.1 < 0} := isOpen_lt continuous_fst continuous_const
  have hmem : ((-1 : ℝ), (0 : ℝ)) ∈ {v : ℝ × ℝ | v.1 < 0} := by
    show (-1 : ℝ) < 0
    norm_num
  filter_upwards [hopen.mem_nhds hmem] with v hv
  rw [planeShear450033_apply, expNegInvGlue.zero_of_nonpos (le_of_lt hv), add_zero]
  rfl

/-- All iterated derivatives of the shear at `(-1, 0)` agree with those of the identity. -/
theorem planeShear450033_jets (n : ℕ) :
    iteratedFDeriv ℝ n (writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ((-1 : ℝ), (0 : ℝ))
        planeShear450033) (extChartAt 𝓘(ℝ, ℝ × ℝ) ((-1 : ℝ), (0 : ℝ)) ((-1 : ℝ), (0 : ℝ))) =
      iteratedFDeriv ℝ n (writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ((-1 : ℝ), (0 : ℝ)) id)
        (extChartAt 𝓘(ℝ, ℝ × ℝ) ((-1 : ℝ), (0 : ℝ)) ((-1 : ℝ), (0 : ℝ))) := by
  rw [writtenInExtChartAt_model_space, writtenInExtChartAt_model_space,
    extChartAt_model_space_eq_id]
  exact (Filter.EventuallyEq.iteratedFDeriv ℝ planeShear450033_eventuallyEq n).eq_of_nhds

/-- The shear moves the point `(1, 0)`. -/
theorem planeShear450033_ne : planeShear450033 ((1 : ℝ), (0 : ℝ)) ≠ ((1 : ℝ), (0 : ℝ)) := by
  intro h
  rw [planeShear450033_apply] at h
  have h2 : (0 : ℝ) + expNegInvGlue 1 = 0 := congrArg Prod.snd h
  have hpos : (0 : ℝ) < expNegInvGlue 1 := expNegInvGlue.pos_of_pos one_pos
  linarith

theorem planeShear450033_finrank : 0 < Module.finrank ℝ (ℝ × ℝ) := by
  rw [Module.finrank_prod, Module.finrank_self]
  norm_num

end Mo450033Corrected

open scoped Manifold ContDiff in
open OMA.S_mo_450033 Mo450033Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_450033.main := by
  intro h
  have hfix : planeShear450033 ((-1 : ℝ), (0 : ℝ)) = ((-1 : ℝ), (0 : ℝ)) := by
    rw [planeShear450033_apply,
      expNegInvGlue.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num), add_zero]
  exact planeShear450033_ne
    (h (ℝ × ℝ) (ℝ × ℝ) ((-1 : ℝ), (0 : ℝ)) planeShear450033 planeShear450033_finrank hfix
      planeShear450033_jets ((1 : ℝ), (0 : ℝ)))
