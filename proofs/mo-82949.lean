import OMAStatements.S_mo_82949

import Mathlib

/-!
# MathOverflow 82949: the Iwahori indicator descends to the product twisted over the Iwahori subgroup

The Iwahori subgroup is closed under products and inverses, so both relations preserve the predicate.
-/

namespace MO82949Corrected
open OMA.S_mo_82949 Matrix

theorem p139_mul {g g' : Matrix.GeneralLinearGroup (Fin 2) (LaurentSeries ℂ)}
    (hg : base g) (hg' : base g') : base (g * g') := by
  obtain ⟨a, rfl, ha⟩ := hg
  obtain ⟨b, rfl, hb⟩ := hg'
  refine ⟨a * b, map_mul inc a b, ?_⟩
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, map_mul, ha, hb,
    zero_mul, mul_zero, add_zero]

theorem p139_inv {g : Matrix.GeneralLinearGroup (Fin 2) (LaurentSeries ℂ)}
    (hg : base g) : base g⁻¹ := by
  obtain ⟨a, rfl, ha⟩ := hg
  refine ⟨a⁻¹, map_inv inc a, ?_⟩
  have h := Units.inv_mul a
  have h10 := congrArg
    (fun m : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ) => PowerSeries.constantCoeff (m 1 0)) h
  have h00 := congrArg
    (fun m : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ) => PowerSeries.constantCoeff (m 0 0)) h
  simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), map_one, map_zero, ha, mul_zero,
    add_zero] at h10 h00
  have hne : PowerSeries.constantCoeff (a.val 0 0) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h00
    exact zero_ne_one h00
  exact (mul_eq_zero.mp h10).resolve_right hne

theorem p139_right {x i : Matrix.GeneralLinearGroup (Fin 2) (LaurentSeries ℂ)}
    (hi : base i) : base (x * i) ↔ base x := by
  constructor
  · intro h
    have := p139_mul h (p139_inv hi)
    rwa [mul_inv_cancel_right] at this
  · intro h
    exact p139_mul h hi

theorem p139_left {x i : Matrix.GeneralLinearGroup (Fin 2) (LaurentSeries ℂ)}
    (hi : base i) : base (i * x) ↔ base x := by
  constructor
  · intro h
    have := p139_mul (p139_inv hi) h
    rwa [inv_mul_cancel_left] at this
  · intro h
    exact p139_mul hi h

end MO82949Corrected

open OMA.S_mo_82949 MO82949Corrected Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_82949.main := by
  refine ⟨{q | Quot.lift (fun p => base p.1 ∧ base p.2) ?_ q}, fun g x => Iff.rfl⟩
  intro a b r
  cases r with
  | flag g x i hi => exact propext (and_congr Iff.rfl (p139_right hi))
  | balance g x h hh => exact propext (and_congr (p139_right hh) (p139_left hh).symm)
