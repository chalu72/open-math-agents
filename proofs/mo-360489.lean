import OMAStatements.S_mo_360489

import Mathlib

/-!
# MathOverflow 360489: no nonzero linear form is invariant under O(q) for g ≥ 2

For q(u) = 1 the transvection v ↦ v + B(u, v) u is an isometry, so an invariant form vanishes at u; for g ≥ 2 the
vectors with q = 1 span the space.
-/

namespace MO360489Corrected
open OMA.S_mo_360489

section P104

variable {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]

theorem p104_Qadd (Q : QuadraticForm (ZMod 2) M) (x y : M) :
    Q (x + y) = Q x + Q y + QuadraticMap.polar Q x y := by
  unfold QuadraticMap.polar
  ring

/-- The transvection along `u`: `v ↦ v + B(u, v) u`. -/
noncomputable def p104tm (Q : QuadraticForm (ZMod 2) M) (u : M) : M →ₗ[ZMod 2] M :=
  LinearMap.id + (QuadraticMap.polarBilin Q u).smulRight u

theorem p104tm_apply (Q : QuadraticForm (ZMod 2) M) (u v : M) :
    p104tm Q u v = v + QuadraticMap.polar Q u v • u := by
  simp only [p104tm, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    QuadraticMap.polarBilin_apply_apply]

theorem p104_iso (Q : QuadraticForm (ZMod 2) M) (u : M) (hu : Q u = 1) (v : M) :
    Q (p104tm Q u v) = Q v := by
  rw [p104tm_apply, p104_Qadd, QuadraticMap.map_smul, hu, QuadraticMap.polar_smul_right,
    QuadraticMap.polar_comm Q v u]
  generalize QuadraticMap.polar Q u v = c
  generalize Q v = q
  revert c q
  decide

theorem p104_inv (Q : QuadraticForm (ZMod 2) M) (u : M) (hu : Q u = 1) :
    Function.Involutive (p104tm Q u) := by
  intro v
  rw [p104tm_apply, p104tm_apply, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
    QuadraticMap.polar_self, hu, add_assoc, ← add_smul]
  have hc : ∀ c : ZMod 2, c + (c + c • (2 • (1 : ZMod 2))) = 0 := by decide
  rw [hc, zero_smul, add_zero]

/-- The transvection as an isometry of `Q`. -/
noncomputable def p104tv (Q : QuadraticForm (ZMod 2) M) (u : M) (hu : Q u = 1) :
    Q.IsometryEquiv Q :=
  { LinearEquiv.ofInvolutive (p104tm Q u) (p104_inv Q u hu) with
    map_app' := fun m => p104_iso Q u hu m }

theorem p104tv_apply (Q : QuadraticForm (ZMod 2) M) (u : M) (hu : Q u = 1) (v : M) :
    p104tv Q u hu v = p104tm Q u v := rfl

theorem p104_nonsing (Q : QuadraticForm (ZMod 2) M)
    (hB : (QuadraticMap.polarBilin Q).SeparatingLeft) (l : Module.Dual (ZMod 2) M)
    (hl : ∀ (f : Q.IsometryEquiv Q) (v : M), l (f v) = l v) (u : M) (hu : Q u = 1) :
    l u = 0 := by
  by_contra h
  have h1 : l u = 1 := (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ h
  have hu0 : u = 0 := hB u (fun v => by
    have hv := hl (p104tv Q u hu) v
    rw [p104tv_apply, p104tm_apply, map_add, map_smul, h1, smul_eq_mul, mul_one] at hv
    rw [QuadraticMap.polarBilin_apply_apply]
    linear_combination hv)
  rw [hu0, QuadraticMap.map_zero] at hu
  exact absurd hu (by decide)

end P104

theorem p104_exists (g : ℕ) (hg : 1 < g) (Q : QuadraticForm (ZMod 2) (Fin (2 * g) → ZMod 2))
    (hB : (QuadraticMap.polarBilin Q).Nondegenerate) (x : Fin (2 * g) → ZMod 2) (hx : x ≠ 0) :
    ∃ y, QuadraticMap.polar Q x y = 0 ∧ Q y = 1 := by
  by_contra hne
  push Not at hne
  have hz : ∀ y, QuadraticMap.polar Q x y = 0 → Q y = 0 := fun y hy =>
    (show ∀ a : ZMod 2, a ≠ 1 → a = 0 by decide) _ (hne y hy)
  obtain ⟨K, hKdef⟩ : ∃ K, K = LinearMap.BilinForm.orthogonal (QuadraticMap.polarBilin Q)
      (Submodule.span (ZMod 2) {x}) := ⟨_, rfl⟩
  have hK : ∀ y ∈ K, QuadraticMap.polar Q x y = 0 := by
    intro y hy
    rw [hKdef] at hy
    have h0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp hy) x
      (Submodule.mem_span_singleton_self x)
    rw [QuadraticMap.polarBilin_apply_apply] at h0
    exact h0
  have hKK : K ≤ LinearMap.BilinForm.orthogonal (QuadraticMap.polarBilin Q) K := by
    intro a ha
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro b hb
    rw [QuadraticMap.polarBilin_apply_apply]
    unfold QuadraticMap.polar
    rw [hz _ (hK _ (K.add_mem hb ha)), hz _ (hK _ hb), hz _ (hK _ ha)]
    all_goals simp
  have h1 := LinearMap.BilinForm.finrank_orthogonal hB (Submodule.span (ZMod 2) {x})
  have h2 := LinearMap.BilinForm.finrank_orthogonal hB K
  have h3 := Submodule.finrank_mono hKK
  rw [← hKdef, finrank_span_singleton hx, Module.finrank_fin_fun] at h1
  rw [Module.finrank_fin_fun] at h2
  omega

end MO360489Corrected

open OMA.S_mo_360489 MO360489Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_360489.main := by
  intro g hg Q hB l hl
  have hnon := p104_nonsing Q hB.1 l hl
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.zero_apply]
  by_cases hx : x = 0
  · rw [hx, map_zero]
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (Q x) with hq | hq
  · obtain ⟨y, hxy, hy⟩ := p104_exists g hg Q hB x hx
    have hxy1 : Q (x + y) = 1 := by
      rw [p104_Qadd, hq, hy, hxy]
      all_goals decide
    have hsplit : l x = l (x + y) - l y := by
      rw [map_add]
      ring
    rw [hsplit, hnon _ hxy1, hnon _ hy, sub_zero]
  · exact hnon x hq
