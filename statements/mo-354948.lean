import Mathlib

/- Source: https://mathoverflow.net/questions/354948

Corrected statement, following issue 225453 and the open pull request 221014: the test functions are smooth,
`ContDiff ℝ (↑(⊤ : ℕ∞)) φ`, instead of analytic (`ContDiff ℝ ⊤ φ` with `⊤ : WithTop ℕ∞`). The changed line is the one
of pull request 221014; nothing else is changed.
-/

namespace OMA.S_mo_354948

abbrev Plane := ℝ × ℝ
def Domain : Set Plane := Set.Ioo 0 2 ×ˢ (Set.univ : Set ℝ)
noncomputable def coeff (z : Plane) : ℝ :=
  (if z.1 = 1 then 1 else z.1^2 * (z.1-1)^2) * Real.exp (-(z.2^2))
noncomputable def forcing : Plane → ℝ :=
  (Set.Ioo (1/4 : ℝ) (1/2) ×ˢ Set.Ioo (0 : ℝ) 1).indicator (fun _ => 1)

theorem main :
    let μ := MeasureTheory.volume.restrict Domain
(∀ z ∈ Domain, 0 < coeff z) ∧ MeasureTheory.MemLp coeff 2 μ ∧
MeasureTheory.MemLp forcing 2 μ ∧ HasCompactSupport forcing ∧
¬ ∃ ut ux : Plane → ℝ,
  MeasureTheory.MemLp ut 2 μ ∧ MeasureTheory.MemLp ux 2 μ ∧
  ∀ φ : Plane → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
    tsupport φ ⊆ Domain →
    (∫ z, coeff z * (-ut z * (fderiv ℝ φ z) (1,0) +
                                  ux z * (fderiv ℝ φ z) (0,1)) + forcing z * φ z ∂μ) = 0 := by
  sorry

end OMA.S_mo_354948
