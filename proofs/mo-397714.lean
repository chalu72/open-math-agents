import OMAStatements.S_mo_397714

import Mathlib

/-!
# MathOverflow 397714 with positive dimension and nonempty boundary: uniqueness still fails

E = M = ℝ with the standard metric, ρ(x) = x² − x, so the domain is [0, 1] with boundary {0, 1}; k = 1 and f = 0.
With s = sin(πx) let u = π + 2·arctan s and a = π²(3 − s²)/((π + 2·arctan s)(1 + s²)), a smooth positive coefficient.
Then u″ = −2π²s(3 − s²)/(1 + s²)² and sin u = −2s/(1 + s²), so −u″ + a·u·sin u = 0 on ℝ, and u(0) = u(1) = π.
The constant π is a solution with the same boundary values, and u(1/2) = 3π/2 ≠ π. So for the boundary datum f = 0,
which is smaller than every ε, the solution is not unique.
-/

namespace Mo397714Changed
open OMA.S_mo_397714

noncomputable def p242_b : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ

noncomputable def p242_g : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ := fun _ => ContinuousLinearMap.mul ℝ ℝ

noncomputable def p242_rho : ℝ → ℝ := fun x => x ^ 2 - x

noncomputable def p242_u : ℝ → ℝ :=
  fun x => Real.pi + 2 * Real.arctan (Real.sin (Real.pi * x))

noncomputable def p242_a : ℝ → ℝ := fun x =>
  Real.pi ^ 2 * (3 - Real.sin (Real.pi * x) ^ 2) /
    ((Real.pi + 2 * Real.arctan (Real.sin (Real.pi * x))) * (1 + Real.sin (Real.pi * x) ^ 2))

noncomputable def p242_P : Fin 1 → ℝ × Set ℝ := fun _ => (0, Set.Icc (-1) 2)

lemma p242_inChart (x : ℝ) (u : ℝ → ℝ) : inChart x u = u := rfl

lemma p242_metric (x z : ℝ) : metricMatrix p242_b p242_g x z = 1 := by
  have hJ : fderiv ℝ ((chartAt ℝ ((chartAt ℝ x).symm z)) ∘ (chartAt ℝ x).symm) z
      = ContinuousLinearMap.id ℝ ℝ := by
    have h : ((chartAt ℝ ((chartAt ℝ x).symm z)) ∘ (chartAt ℝ x).symm : ℝ → ℝ) = id := rfl
    rw [h]
    exact fderiv_id
  ext i j
  simp only [metricMatrix, hJ, p242_b, p242_g, Module.Basis.singleton_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.mul_apply', mul_one, Matrix.one_apply_eq]

lemma p242_laplace (u : ℝ → ℝ) (x : ℝ) :
    laplace p242_b p242_g u x = deriv (deriv u) x := by
  have hx : chartAt ℝ x x = x := rfl
  unfold laplace
  simp only [p242_metric, p242_inChart, hx, Matrix.det_one, Real.sqrt_one, one_mul, div_one,
    inv_one, Finset.univ_unique, Finset.sum_singleton, Matrix.one_apply_eq]
  simp only [p242_b, Module.Basis.singleton_apply]
  rfl

lemma p242_K : {x : ℝ | p242_rho x ≤ 0} = Set.Icc (0 : ℝ) 1 := by
  ext x
  rw [Set.mem_Icc]
  show x ^ 2 - x ≤ 0 ↔ _
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg x]
  · rintro ⟨h0, h1⟩
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

lemma p242_regular (u : ℝ → ℝ) (hu : ContDiff ℝ 3 u) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    Regular (E := ℝ) {x : ℝ | p242_rho x ≤ 0} α u := by
  have h3 : ContDiff ℝ 1 (iteratedFDeriv ℝ 2 u) :=
    hu.iteratedFDeriv_right (by norm_num)
  obtain ⟨K, hK⟩ := (h3.contDiffOn (s := Set.Icc (-1 : ℝ) 2)).exists_lipschitzOnWith
    one_ne_zero (convex_Icc _ _) isCompact_Icc
  intro x hx
  rw [p242_K] at hx
  refine ⟨Metric.ball x (1 / 2), Metric.isOpen_ball, Metric.mem_ball_self (by norm_num),
    fun y _ => Set.mem_univ y, ?_, (K : ℝ), K.coe_nonneg, ?_⟩
  · rw [p242_inChart]
    exact (hu.of_le (by norm_num)).contDiffOn
  · rw [p242_inChart]
    intro y hy z hz
    rw [Metric.mem_ball, Real.dist_eq] at hy hz
    have hy' := abs_lt.mp hy
    have hz' := abs_lt.mp hz
    have hyI : y ∈ Set.Icc (-1 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hzI : z ∈ Set.Icc (-1 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hd1 : dist y z ≤ 1 := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
    have hpow : dist y z ≤ dist y z ^ α := by
      have h := Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd1 h0.le h1.le
      rwa [Real.rpow_one] at h
    have hl := hK.dist_le_mul y hyI z hzI
    rw [dist_eq_norm] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left hpow K.coe_nonneg)

lemma p242_sin_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.sin (Real.pi * y)) (Real.cos (Real.pi * x) * Real.pi) x := by
  have h : HasDerivAt (fun y : ℝ => Real.pi * y) Real.pi x := by
    have h' : HasDerivAt (fun y : ℝ => Real.pi * y) (Real.pi * 1) x :=
      (hasDerivAt_id x).const_mul Real.pi
    rw [mul_one] at h'
    exact h'
  exact h.sin

lemma p242_cos_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.cos (Real.pi * y)) (-Real.sin (Real.pi * x) * Real.pi) x := by
  have h : HasDerivAt (fun y : ℝ => Real.pi * y) Real.pi x := by
    have h' : HasDerivAt (fun y : ℝ => Real.pi * y) (Real.pi * 1) x :=
      (hasDerivAt_id x).const_mul Real.pi
    rw [mul_one] at h'
    exact h'
  exact h.cos

lemma p242_deriv_u : deriv p242_u = fun x : ℝ =>
    2 * Real.pi * Real.cos (Real.pi * x) / (1 + Real.sin (Real.pi * x) ^ 2) := by
  funext x
  have h : HasDerivAt p242_u
      (2 * (1 / (1 + Real.sin (Real.pi * x) ^ 2) * (Real.cos (Real.pi * x) * Real.pi))) x :=
    ((p242_sin_hasDerivAt x).arctan.const_mul 2).const_add Real.pi
  rw [h.deriv]
  ring

lemma p242_deriv2_u (x : ℝ) : deriv (deriv p242_u) x =
    -(2 * Real.pi ^ 2 * Real.sin (Real.pi * x) * (3 - Real.sin (Real.pi * x) ^ 2)) /
      (1 + Real.sin (Real.pi * x) ^ 2) ^ 2 := by
  have hs := p242_sin_hasDerivAt x
  have hnum : HasDerivAt (fun y : ℝ => 2 * Real.pi * Real.cos (Real.pi * y))
      (2 * Real.pi * (-Real.sin (Real.pi * x) * Real.pi)) x :=
    (p242_cos_hasDerivAt x).const_mul (2 * Real.pi)
  have hden : HasDerivAt (fun y : ℝ => 1 + Real.sin (Real.pi * y) ^ 2)
      (2 * Real.sin (Real.pi * x) * (Real.cos (Real.pi * x) * Real.pi)) x := by
    have h : HasDerivAt (fun y : ℝ => 1 + Real.sin (Real.pi * y) * Real.sin (Real.pi * y))
        (Real.cos (Real.pi * x) * Real.pi * Real.sin (Real.pi * x)
          + Real.sin (Real.pi * x) * (Real.cos (Real.pi * x) * Real.pi)) x :=
      (hs.mul hs).const_add 1
    have hf : (fun y : ℝ => 1 + Real.sin (Real.pi * y) ^ 2)
        = fun y : ℝ => 1 + Real.sin (Real.pi * y) * Real.sin (Real.pi * y) := by
      funext y
      ring
    rw [hf]
    exact h.congr_deriv (by ring)
  have hq : (1 + Real.sin (Real.pi * x) ^ 2) ≠ 0 := by positivity
  have hdiv : HasDerivAt
      (fun y : ℝ => 2 * Real.pi * Real.cos (Real.pi * y) / (1 + Real.sin (Real.pi * y) ^ 2))
      ((2 * Real.pi * (-Real.sin (Real.pi * x) * Real.pi) * (1 + Real.sin (Real.pi * x) ^ 2)
        - 2 * Real.pi * Real.cos (Real.pi * x)
          * (2 * Real.sin (Real.pi * x) * (Real.cos (Real.pi * x) * Real.pi)))
        / (1 + Real.sin (Real.pi * x) ^ 2) ^ 2) x :=
    hnum.div hden hq
  rw [p242_deriv_u, hdiv.deriv]
  congr 1
  linear_combination (-4 * Real.pi ^ 2 * Real.sin (Real.pi * x)) *
    Real.sin_sq_add_cos_sq (Real.pi * x)

lemma p242_sin_u (x : ℝ) : Real.sin (p242_u x) =
    -(2 * Real.sin (Real.pi * x)) / (1 + Real.sin (Real.pi * x) ^ 2) := by
  have key : ∀ s r C : ℝ, 0 < r → r * r = 1 + s ^ 2 →
      0 * C + -1 * (2 * (s / r) * (1 / r)) = -(2 * s) / (1 + s ^ 2) := by
    intro s r C hr h
    rw [← h]
    field_simp
    ring
  have hq : (0 : ℝ) < 1 + Real.sin (Real.pi * x) ^ 2 := by positivity
  show Real.sin (Real.pi + 2 * Real.arctan (Real.sin (Real.pi * x))) = _
  rw [Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  exact key _ _ _ (Real.sqrt_pos.mpr hq) (Real.mul_self_sqrt hq.le)

lemma p242_u_pos (x : ℝ) : 0 < Real.pi + 2 * Real.arctan (Real.sin (Real.pi * x)) := by
  linarith [Real.neg_pi_div_two_lt_arctan (Real.sin (Real.pi * x))]

lemma p242_ode (x : ℝ) :
    -(deriv (deriv p242_u) x) + p242_a x * p242_u x * Real.sin (p242_u x) = 0 := by
  rw [p242_deriv2_u, p242_sin_u]
  have hpos := p242_u_pos x
  have hq : (0 : ℝ) < 1 + Real.sin (Real.pi * x) ^ 2 := by positivity
  simp only [p242_a, p242_u]
  field_simp
  ring

lemma p242_sin_contDiff (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ => Real.sin (Real.pi * x)) :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

lemma p242_u_contDiff (n : WithTop ℕ∞) : ContDiff ℝ n p242_u :=
  contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp (p242_sin_contDiff n)))

lemma p242_a_contDiff (n : WithTop ℕ∞) : ContDiff ℝ n p242_a := by
  have hs := p242_sin_contDiff n
  refine ContDiff.div ?_ ?_ ?_
  · exact contDiff_const.mul (contDiff_const.sub (hs.pow 2))
  · exact (contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp hs))).mul (contDiff_const.add (hs.pow 2))
  · intro x
    exact mul_ne_zero (p242_u_pos x).ne' (by positivity)

lemma p242_rho_contDiff (n : WithTop ℕ∞) : ContDiff ℝ n p242_rho :=
  (contDiff_id.pow 2).sub contDiff_id

lemma p242_rho_fderiv (x : ℝ) (hx : p242_rho x = 0) :
    fderiv ℝ (inChart x p242_rho) (chartAt ℝ x x) ≠ 0 := by
  rw [p242_inChart]
  have hd : HasDerivAt p242_rho (2 * x - 1) x := by
    have h : HasDerivAt (fun y : ℝ => y * y - y) (1 * x + x * 1 - 1) x :=
      ((hasDerivAt_id x).mul (hasDerivAt_id x)).sub (hasDerivAt_id x)
    have hf : p242_rho = fun y : ℝ => y * y - y := by
      funext y
      show y ^ 2 - y = y * y - y
      ring
    rw [hf]
    exact h.congr_deriv (by ring)
  intro h0
  have h1 : deriv p242_rho x = 0 := by
    show fderiv ℝ p242_rho x 1 = 0
    have h2 : fderiv ℝ p242_rho x = 0 := h0
    rw [h2]
    rfl
  rw [hd.deriv] at h1
  have hx2 : x = 1 / 2 := by linarith
  have hx3 : x ^ 2 - x = 0 := hx
  rw [hx2] at hx3
  norm_num at hx3

lemma p242_smoothMetric : SmoothMetric p242_b p242_g := by
  refine ⟨fun x v w => ?_, fun x v hv => ?_, fun x i j => ?_⟩
  · simp only [p242_g, ContinuousLinearMap.mul_apply']
    exact mul_comm v w
  · simp only [p242_g, ContinuousLinearMap.mul_apply']
    exact mul_self_pos.mpr hv
  · simp only [p242_metric]
    exact contDiffOn_const

lemma p242_cover : Cover (E := ℝ) {x : ℝ | p242_rho x ≤ 0} p242_P := by
  refine ⟨fun i => ⟨isCompact_Icc, fun y _ => Set.mem_univ y⟩, fun x hx => ⟨0, ?_⟩⟩
  rw [p242_K] at hx
  show x ∈ interior (Set.Icc (-1 : ℝ) 2)
  rw [interior_Icc]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma p242_small (ε : ℝ) (hε : 0 < ε) (α : ℝ) :
    Small (E := ℝ) {x : ℝ | p242_rho x ≤ 0} p242_P α ε (0 : ℝ → ℝ) := by
  intro i
  have h0 : inChart (p242_P i).1 (0 : ℝ → ℝ) = fun _ : ℝ => (0 : ℝ) := rfl
  have h2 : ∀ z : ℝ, iteratedFDeriv ℝ 2 (fun _ : ℝ => (0 : ℝ)) z = 0 := fun z => by
    rw [iteratedFDeriv_fun_zero]
    rfl
  simp only [h0]
  refine ⟨fun z _ => ⟨?_, ?_, ?_⟩, fun y _ z _ => ?_⟩
  · rw [abs_zero]
    exact hε.le
  · rw [fderiv_fun_const]
    simp only [Pi.zero_apply, norm_zero]
    exact hε.le
  · rw [h2, norm_zero]
    exact hε.le
  · rw [h2, h2, sub_zero, norm_zero]
    positivity

lemma p242_solves_const (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    Solves p242_b p242_g p242_rho p242_a 1 α (0 : ℝ → ℝ) (fun _ : ℝ => Real.pi) := by
  refine ⟨p242_regular _ contDiff_const α h0 h1, fun x _ => ?_, fun x _ => ?_⟩
  · rw [p242_laplace]
    have hd : deriv (fun _ : ℝ => Real.pi) = fun _ : ℝ => (0 : ℝ) := by
      funext y
      exact deriv_const y Real.pi
    rw [hd, deriv_const, Real.sin_pi]
    ring
  · simp only [Int.cast_one, one_mul, Pi.zero_apply, add_zero]

lemma p242_solves_u (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    Solves p242_b p242_g p242_rho p242_a 1 α (0 : ℝ → ℝ) p242_u := by
  refine ⟨p242_regular _ (p242_u_contDiff 3) α h0 h1, fun x _ => ?_, fun x hx => ?_⟩
  · rw [p242_laplace]
    exact p242_ode x
  · have hx' : x = 0 ∨ x = 1 := by
      have h : x * (x - 1) = 0 := by
        have h' : x ^ 2 - x = 0 := hx
        linear_combination h'
      rcases mul_eq_zero.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    simp only [Int.cast_one, one_mul, Pi.zero_apply, add_zero]
    show Real.pi + 2 * Real.arctan (Real.sin (Real.pi * x)) = Real.pi
    rcases hx' with rfl | rfl
    · rw [mul_zero, Real.sin_zero, Real.arctan_zero]
      ring
    · rw [mul_one, Real.sin_pi, Real.arctan_zero]
      ring

lemma p242_u_half : p242_u (1 / 2) = Real.pi + Real.pi / 2 := by
  show Real.pi + 2 * Real.arctan (Real.sin (Real.pi * (1 / 2))) = _
  rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two, Real.arctan_one]
  ring

end Mo397714Changed

open OMA.S_mo_397714 Mo397714Changed in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397714.main) := by
  intro h
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hfin : 0 < Module.finrank ℝ ℝ := by
    rw [Module.finrank_self]
    exact Nat.one_pos
  have hne : {x : ℝ | p242_rho x = 0}.Nonempty :=
    ⟨0, by show (0 : ℝ) ^ 2 - 0 = 0; ring⟩
  have hcomp : IsCompact {x : ℝ | p242_rho x ≤ 0} := by
    rw [p242_K]
    exact isCompact_Icc
  obtain ⟨ε, hε, H⟩ := h ℝ ℝ Unit p242_b p242_g p242_rho p242_a hfin hne p242_smoothMetric
    (contMDiff_iff_contDiff.mpr (p242_rho_contDiff _)) p242_rho_fderiv hcomp
    (contMDiff_iff_contDiff.mpr (p242_a_contDiff _)) 1 p242_P p242_cover 1 (1 / 2) hα0 hα1
  obtain ⟨u₀, -, hu⟩ := H 0 (p242_regular _ contDiff_const _ hα0 hα1) (p242_small ε hε _)
  have hmem : (1 / 2 : ℝ) ∈ {x : ℝ | p242_rho x ≤ 0} := by
    rw [p242_K]
    constructor <;> norm_num
  have e1 : u₀ (1 / 2) = Real.pi := hu _ (p242_solves_const _ hα0 hα1) hmem
  have e2 : u₀ (1 / 2) = p242_u (1 / 2) := hu _ (p242_solves_u _ hα0 hα1) hmem
  rw [e1, p242_u_half] at e2
  linarith [Real.pi_pos]
