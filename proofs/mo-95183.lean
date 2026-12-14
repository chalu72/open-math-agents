import OMAStatements.S_mo_95183

import Mathlib

/-!
# MathOverflow 95183: a nonzero polynomial solution of the scalar Knizhnik-Zamolodchikov equation for m ≥ 0

A transposition acts on a one-dimensional representation by a scalar c = ±1; the product of the factors
(X - a_i)^(m (1 + c_i)) solves the equation by the product rule.
-/

namespace MO95183Corrected
open OMA.S_mo_95183 Polynomial

theorem mo95183_pow_eval (a z : ℂ) (k : ℕ) (hz : z ≠ a) :
    (Polynomial.derivative ((Polynomial.X - Polynomial.C a) ^ k)).eval z = (k : ℂ) * (z - a)⁻¹ * ((Polynomial.X - Polynomial.C a) ^ k).eval z := by
  rw [Polynomial.derivative_X_sub_C_pow]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
  have hza : z - a ≠ 0 := sub_ne_zero.mpr hz
  rcases k with _ | k
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    field_simp

theorem mo95183_log {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℂ) (k : ι → ℕ)
    (z : ℂ) (hz : ∀ i, z ≠ a i) :
    (Polynomial.derivative (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i)) ^ k i)).eval z =
      (∑ i ∈ s, (k i : ℂ) * (z - a i)⁻¹) * (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i)) ^ k i).eval z := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, ih, mo95183_pow_eval _ _ _ (hz j), Polynomial.eval_mul]
    ring

theorem mo95183_lin (V : Type*) [Group V] (π : Representation ℂ V ℂ) (g : V) (x : ℂ) :
    π g x = x * π g 1 := by
  have h := (π g).map_smul x 1
  rw [smul_eq_mul, mul_one, smul_eq_mul] at h
  exact h

theorem mo95183_sq (V : Type*) [Group V] (π : Representation ℂ V ℂ) (g : V) (hg : g * g = 1) :
    π g 1 = 1 ∨ π g 1 = -1 := by
  have h : π g 1 * π g 1 = 1 := by
    have h1 : π (g * g) 1 = 1 := by rw [hg, π.map_one]; rfl
    rw [π.map_mul, Module.End.mul_apply, mo95183_lin V π g (π g 1)] at h1
    exact h1
  exact mul_self_eq_one_iff.mp h

end MO95183Corrected

open OMA.S_mo_95183 MO95183Corrected Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_95183.main := by
  intro n π a m
  classical
  let c : {i : Fin (n + 1) // i ≠ 0} → ℂ := fun i => π (Equiv.swap 0 i.val) 1
  let e : {i : Fin (n + 1) // i ≠ 0} → ℕ := fun i => if c i = 1 then 2 else 0
  have he : ∀ i, (e i : ℂ) = 1 + c i := by
    intro i
    rcases mo95183_sq _ π (Equiv.swap 0 i.val) (Equiv.swap_mul_self 0 i.val) with h | h
    · have h' : c i = 1 := h
      simp only [e, if_pos h', h']
      norm_num
    · have h' : c i = -1 := h
      have h1 : ¬ c i = 1 := by rw [h']; norm_num
      simp only [e, if_neg h1, h']
      norm_num
  refine ⟨∏ i, (Polynomial.X - Polynomial.C (a i)) ^ (m * e i), ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    exact pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (a i))
  · intro z hz
    rw [mo95183_log Finset.univ a (fun i => m * e i) z hz, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mo95183_lin _ π (Equiv.swap 0 i.val)]
    have hc : π (Equiv.swap 0 i.val) 1 = c i := rfl
    rw [hc]
    push_cast
    rw [he i]
    ring
