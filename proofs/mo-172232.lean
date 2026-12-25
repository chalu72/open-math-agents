import OMAStatements.S_mo_172232

import Mathlib

/-!
# MathOverflow 172232 with a continuous coefficient: zero Cauchy data give the zero solution for t ≥ 0

Fix x and put f(r) = u(r, x), w = f′. Since the transport coefficient is 0, the equation in `Sol` reads
w′(s) = −a(s, x)·w(s) for every s, and the Cauchy data give f(0) = 0, w(0) = 0. For t ≥ 0 the continuous function
s ↦ a(s, x) is bounded by some K on [0, t], so |w′| ≤ K·|w| there and w = 0 on [0, t] by the Gronwall-type lemma
`eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right` (`p323_gronwall`); the same lemma with constant 0 gives
f = 0 on [0, t] (`p323_zero`). So two solutions with zero Cauchy data agree at every t > 0.
Only the continuity of s ↦ a(s, x) for each fixed x is used.
-/

namespace Mo172232Corrected
open OMA.S_mo_172232

/-- Gronwall-type uniqueness: a differentiable function on the line that vanishes at `0` and
satisfies `‖g'‖ ≤ K ‖g‖` on `[0, T)` vanishes on `[0, T]`. -/
theorem p323_gronwall {g : ℝ → ℝ} (hg : Differentiable ℝ g) (h0 : g 0 = 0) {K T : ℝ}
    (hb : ∀ s ∈ Set.Ico (0 : ℝ) T, ‖deriv g s‖ ≤ K * ‖g s‖) :
    ∀ s ∈ Set.Icc (0 : ℝ) T, g s = 0 :=
  eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f' := deriv g)
    hg.continuous.continuousOn (fun s _ => (hg s).hasDerivAt.hasDerivWithinAt) h0 hb

/-- With a continuous coefficient `a` (and `b = 0`), a solution with zero Cauchy data at `t = 0`
vanishes for all `t ≥ 0`. -/
theorem p323_zero {a u : ℝ → ℝ → ℝ} (ha : Continuous (fun p : ℝ × ℝ => a p.1 p.2))
    (hu : OMA.S_mo_172232.Sol a (fun _ _ => 0) u) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : u t x = 0 := by
  obtain ⟨hsm, heq, hinit⟩ := hu
  -- regularity of the section `r ↦ u r x`
  have hf : ContDiff ℝ ⊤ (fun r : ℝ => u r x) :=
    ContDiff.comp (g := fun p : ℝ × ℝ => u p.1 p.2) (f := fun r : ℝ => (r, x)) hsm
      (contDiff_prodMk_left x)
  have hf2 : ContDiff ℝ 2 (fun r : ℝ => u r x) := hf.of_le le_top
  have hw : Differentiable ℝ (deriv (fun r : ℝ => u r x)) := hf2.differentiable_deriv_two
  have hfd : Differentiable ℝ (fun r : ℝ => u r x) := hf2.differentiable two_ne_zero
  -- the coefficient is bounded on `[0, t]` along the line through `x`
  have hac : Continuous (fun s : ℝ => a s x) :=
    Continuous.comp (g := fun p : ℝ × ℝ => a p.1 p.2) (f := fun s : ℝ => (s, x)) ha
      (Continuous.prodMk_left x)
  obtain ⟨K, hK⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_Icc (a := (0 : ℝ)) (b := t)) hac.continuousOn
  -- the time derivative vanishes on `[0, t]`
  have hw0 : ∀ s ∈ Set.Icc (0 : ℝ) t, deriv (fun r : ℝ => u r x) s = 0 := by
    refine p323_gronwall hw (hinit x).2 (K := K) ?_
    intro s hs
    have h1 := heq s x
    have h2 : deriv (deriv (fun r : ℝ => u r x)) s
        = -(a s x * deriv (fun r : ℝ => u r x) s) := by
      have h3 : deriv (fun s => deriv (fun r => u r x) s) s
          = deriv (deriv (fun r : ℝ => u r x)) s := rfl
      rw [h3] at h1
      simp only [zero_mul, add_zero] at h1
      linarith
    rw [h2, norm_neg, norm_mul]
    exact mul_le_mul_of_nonneg_right (hK s ⟨hs.1, hs.2.le⟩) (norm_nonneg _)
  -- hence the function itself vanishes on `[0, t]`
  have hu0 : ∀ s ∈ Set.Icc (0 : ℝ) t, (fun r : ℝ => u r x) s = 0 := by
    refine p323_gronwall hfd (hinit x).1 (K := 0) ?_
    intro s hs
    rw [hw0 s ⟨hs.1, hs.2.le⟩, norm_zero, zero_mul]
  exact hu0 t ⟨ht, le_refl t⟩

end Mo172232Corrected

open OMA.S_mo_172232 Mo172232Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_172232.main) := by
  rintro ⟨a, u, v, ha, hu, hv, t, ht, x, hne⟩
  exact hne ((p323_zero ha hu ht.le x).trans (p323_zero ha hv ht.le x).symm)
