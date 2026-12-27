import OMAStatements.S_mo_186728

import Mathlib

/-!
# The two-sided McDiarmid bound fails in a normed space

n = 1, X = Fin 4 with the uniform probability measure, M = Fin 4 → ℝ with the supremum norm,
f x = e_(x 0) - 1/4 (the unit vector at the coordinate x 0, minus the constant 1/4), c = 1, t = 74/100.
All coordinates of f x - f y lie in {-1, 0, 1}, so the bounded-difference condition holds with c = 1. The mean
of f is 0. For every x, ‖f x‖ ≥ 3/4 > t, so the event has probability 1, while
2 * exp(-2 t²) < 1 because exp(2 t²) ≥ 1 + 2 t² > 2.
-/

namespace Mo186728Corrected
open OMA.S_mo_186728 MeasureTheory

noncomputable def p422_f (x : Fin 1 → Fin 4) : Fin 4 → ℝ :=
  fun j => (if x 0 = j then (1 : ℝ) else 0) - 1 / 4

noncomputable def p422_mu : Fin 1 → MeasureTheory.Measure (Fin 4) :=
  fun _ => (PMF.uniformOfFintype (Fin 4)).toMeasure

theorem p422_prob : ∀ i, MeasureTheory.IsProbabilityMeasure (p422_mu i) := by
  intro i
  unfold p422_mu
  infer_instance

theorem p422_single (x : Fin 1 → Fin 4) :
    (MeasureTheory.Measure.pi p422_mu).real {x} = 1 / 4 := by
  have := p422_prob
  rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.pi_singleton, Fin.prod_univ_one]
  unfold p422_mu
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), PMF.uniformOfFintype_apply]
  simp only [Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

theorem p422_mean : ∫ z, p422_f z ∂(MeasureTheory.Measure.pi p422_mu) = 0 := by
  have := p422_prob
  rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4))
    (fun x => (MeasureTheory.Measure.pi p422_mu).real {x} • p422_f x)
    (fun y => (1 / 4 : ℝ) • p422_f (fun _ => y))
    (fun x => by
      rw [p422_single]
      congr 2
      funext i
      rw [Subsingleton.elim i default]
      rfl)]
  rw [Fin.sum_univ_four]
  funext j
  fin_cases j <;>
    simp only [one_div, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply,
      Pi.smul_apply, p422_f, ↓reduceIte, smul_eq_mul, one_ne_zero, zero_ne_one, zero_sub, mul_neg,
      Fin.reduceEq, Pi.zero_apply] <;> norm_num

theorem p422_norm (x : Fin 1 → Fin 4) : (74 / 100 : ℝ) < ‖p422_f x‖ := by
  have h := norm_le_pi_norm (p422_f x) (x 0)
  have h2 : p422_f x (x 0) = 3 / 4 := by
    unfold p422_f
    rw [if_pos rfl]
    norm_num
  rw [h2] at h
  have h3 : ‖(3 / 4 : ℝ)‖ = 3 / 4 := by
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]
  rw [h3] at h
  linarith

theorem p422_diff (x : Fin 1 → Fin 4) (i : Fin 1) (y : Fin 4) :
    ‖p422_f x - p422_f (Function.update x i y)‖ ≤ (1 : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  rw [Real.norm_eq_abs, abs_le]
  simp only [Pi.sub_apply, p422_f]
  constructor <;> split_ifs <;> norm_num

theorem p422_exp : 2 * Real.exp (-2 * (74 / 100 : ℝ) ^ 2 / ∑ _i : Fin 1, (1 : ℝ) ^ 2) < 1 := by
  have h1 : (∑ _i : Fin 1, (1 : ℝ) ^ 2) = 1 := by
    rw [Fin.sum_univ_one]; norm_num
  rw [h1, div_one]
  have h2 := Real.add_one_le_exp (2 * (74 / 100 : ℝ) ^ 2)
  have h3 : Real.exp (-2 * (74 / 100 : ℝ) ^ 2) = (Real.exp (2 * (74 / 100 : ℝ) ^ 2))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [h3]
  have hpos : (0 : ℝ) < Real.exp (2 * (74 / 100 : ℝ) ^ 2) := Real.exp_pos _
  rw [← div_eq_mul_inv, div_lt_one hpos]
  norm_num at h2 ⊢
  linarith

end Mo186728Corrected

open OMA.S_mo_186728 Mo186728Corrected MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186728.main) := by
  intro h
  have := p422_prob
  have h1 := h 1 (Fin 4) p422_mu p422_prob (Fin 4 → ℝ) p422_f (fun _ => (1 : ℝ))
    MeasureTheory.StronglyMeasurable.of_discrete p422_diff (74 / 100) (by norm_num)
  have h2 : {x : Fin 1 → Fin 4 | (74 / 100 : ℝ) <
      ‖p422_f x - ∫ z, p422_f z ∂(MeasureTheory.Measure.pi p422_mu)‖} = Set.univ := by
    rw [p422_mean]
    apply Set.eq_univ_of_forall
    intro x
    rw [Set.mem_ofPred_eq, sub_zero]
    exact p422_norm x
  rw [h2, MeasureTheory.measure_univ, ENNReal.one_le_ofReal] at h1
  exact absurd h1 (not_le.mpr p422_exp)
