import OMAStatements.S_mo_471803

import Mathlib

/-!
# MathOverflow 471803 with smooth m and p

Take σ(x) = 1 + |x|, which is 1-Lipschitz and at least 1. If m·p·σ² = 2 everywhere, then m·p never vanishes and
2/(m·p) = (1 + |x|)². If m and p are differentiable at 0, then so is sqrt(2/(m·p)) − 1 = |x|, a contradiction. Only
differentiability of m and p at 0 is used.
-/

namespace Mo471803Corrected
open OMA.S_mo_471803

theorem p159_lipschitz : LipschitzWith 1 (fun x : ℝ => 1 + |x|) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub]
  exact abs_abs_sub_abs_le x y

theorem p159_no_pair (m p : ℝ → ℝ) (hm : DifferentiableAt ℝ m 0) (hp : DifferentiableAt ℝ p 0)
    (h : ∀ x, m x * p x * (1 + |x|) ^ 2 = 2) : False := by
  have hpos : ∀ x : ℝ, 0 < 1 + |x| := fun x => by linarith [abs_nonneg x]
  have hne : ∀ x, m x * p x ≠ 0 := by
    intro x h0
    have hx := h x
    rw [h0, zero_mul] at hx
    exact two_ne_zero hx.symm
  have hq : ∀ x, 2 / (m x * p x) = (1 + |x|) ^ 2 := by
    intro x
    rw [div_eq_iff (hne x), mul_comm]
    exact (h x).symm
  have hd : DifferentiableAt ℝ (fun x => 2 / (m x * p x)) 0 :=
    DifferentiableAt.div (differentiableAt_const (2 : ℝ)) (hm.mul hp) (hne 0)
  have hs : DifferentiableAt ℝ (fun x => Real.sqrt (2 / (m x * p x)) - 1) 0 :=
    (hd.sqrt (div_ne_zero two_ne_zero (hne 0))).sub_const 1
  have he : (fun x => Real.sqrt (2 / (m x * p x)) - 1) = (abs : ℝ → ℝ) := by
    funext x
    rw [hq x, Real.sqrt_sq (hpos x).le, add_sub_cancel_left]
  rw [he] at hs
  exact not_differentiableAt_abs_zero hs

end Mo471803Corrected

open OMA.S_mo_471803 Mo471803Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_471803.main := by
  refine ⟨fun x => 1 + |x|, p159_lipschitz, fun x => le_add_of_nonneg_right (abs_nonneg x), ?_⟩
  rintro ⟨m, p, hm, hp, h⟩
  have h0 : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by decide
  exact p159_no_pair m p (hm.differentiable h0 0) (hp.differentiable h0 0) h
