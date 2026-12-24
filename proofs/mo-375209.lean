import OMAStatements.S_mo_375209

import Mathlib

/-!
# A coarsening of a henselian valuation ring is henselian (MathOverflow 375209, simple-root form)

The proof formalises the rescaling argument given by ckpxgfnksd-max in a comment on issue 236049.

Let V ≤ W, P with coefficients in W, a ∈ W, P(a) a W-nonunit, P'(a) of W-valuation 1. If P(a) = 0 take b = a.
Otherwise let t = P(a)/P'(a), a W-nonunit, and G(Y) = P(a + tY)/P(a) = 1 + Y + R(Y). The coefficients of R in
degrees 0 and 1 vanish and the coefficient in degree k + 2 is t times an element of W (`p315_scaled`), so all
of them are W-nonunits, hence V-nonunits (V ≤ W). Thus G has coefficients in V, G(-1) = R(-1) is a V-nonunit
and G'(-1) = 1 + R'(-1) has V-valuation 1. `HasLift V` at -1 ∈ V gives y with G(y) = 0 and -1 - y a V-nonunit,
so y ∈ V ⊆ W; then b = a + t·y is a root of P and a - b = -t·y is a W-nonunit.
-/

namespace Mo375209Corrected
open OMA.S_mo_375209

/-- A nonunit times an element of the valuation ring is a nonunit. -/
theorem p315_nonunit_mul {K : Type*} [Field K] (V : ValuationSubring K) {x y : K}
    (hx : x ∈ V.nonunits) (hy : y ∈ V) : x * y ∈ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hx ⊢
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff y).2 hy)) hx

/-- Evaluation at a point of the valuation ring of a polynomial over the valuation ring. -/
theorem p315_eval_mem {K : Type*} [Field K] (V : ValuationSubring K) {P : Polynomial K}
    (hP : ∀ i, P.coeff i ∈ V) {x : K} (hx : x ∈ V) : Polynomial.eval x P ∈ V := by
  rw [Polynomial.eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hP i) (pow_mem hx i)

/-- The same for a polynomial whose coefficients are all nonunits. -/
theorem p315_eval_nonunit {K : Type*} [Field K] (V : ValuationSubring K) {P : Polynomial K}
    (hP : ∀ i, P.coeff i ∈ V.nonunits) {x : K} (hx : x ∈ V) :
    Polynomial.eval x P ∈ V.nonunits := by
  rw [Polynomial.eval_eq_sum_range]
  exact sum_mem fun i _ => p315_nonunit_mul V (hP i) (pow_mem hx i)

/-- Taylor coefficients at a point of the valuation ring stay in the valuation ring. -/
theorem p315_taylor_mem {K : Type*} [Field K] (V : ValuationSubring K) {P : Polynomial K}
    (hP : ∀ i, P.coeff i ∈ V) {a : K} (ha : a ∈ V) (n : ℕ) :
    (Polynomial.taylor a P).coeff n ∈ V := by
  rw [Polynomial.taylor_coeff]
  refine p315_eval_mem V (fun i => ?_) ha
  rw [Polynomial.hasseDeriv_coeff]
  exact mul_mem (natCast_mem V _) (hP _)

/-- The inverse of an element of valuation one lies in the valuation ring. -/
theorem p315_inv_mem {K : Type*} [Field K] (V : ValuationSubring K) {d : K}
    (hd : V.valuation d = 1) : d⁻¹ ∈ V := by
  rw [← V.valuation_le_one_iff, map_inv₀, hd, inv_one]

/-- The rescaled polynomial `P(a + tY) / P(a)`, with `t = P(a) / P'(a)`, is `1 + Y` up to a
polynomial with nonunit coefficients. -/
theorem p315_scaled {K : Type*} [Field K] (W : ValuationSubring K) {P : Polynomial K}
    (hP : ∀ i, P.coeff i ∈ W) {a : K} (ha : a ∈ W) (h0 : Polynomial.eval a P ≠ 0)
    (hd : W.valuation (Polynomial.eval a (Polynomial.derivative P)) = 1) {t : K}
    (ht : t = Polynomial.eval a P * (Polynomial.eval a (Polynomial.derivative P))⁻¹)
    (htn : t ∈ W.nonunits) (i : ℕ) :
    (Polynomial.C (Polynomial.eval a P)⁻¹ *
      (Polynomial.taylor a P).comp (Polynomial.C t * Polynomial.X) - 1 - Polynomial.X).coeff i
      ∈ W.nonunits := by
  have hd0 : Polynomial.eval a (Polynomial.derivative P) ≠ 0 := by
    intro h
    rw [h, map_zero] at hd
    exact zero_ne_one hd
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_one, Polynomial.coeff_X]
  match i with
  | 0 =>
    rw [Polynomial.taylor_coeff_zero, if_pos (rfl : (0 : ℕ) = 0),
      if_neg (by omega : ¬ (1 : ℕ) = 0), pow_zero, mul_one, inv_mul_cancel₀ h0, sub_self,
      sub_zero]
    exact W.nonunits.zero_mem
  | 1 =>
    have h1 : (Polynomial.eval a P)⁻¹ *
        (Polynomial.eval a (Polynomial.derivative P) * t) = 1 := by
      calc (Polynomial.eval a P)⁻¹ * (Polynomial.eval a (Polynomial.derivative P) * t)
          = ((Polynomial.eval a P)⁻¹ * Polynomial.eval a P) *
            (Polynomial.eval a (Polynomial.derivative P) *
              (Polynomial.eval a (Polynomial.derivative P))⁻¹) := by rw [ht]; ring
        _ = 1 := by rw [inv_mul_cancel₀ h0, mul_inv_cancel₀ hd0, mul_one]
    rw [Polynomial.taylor_coeff_one, if_neg (by omega : ¬ (1 : ℕ) = 0),
      if_pos (rfl : (1 : ℕ) = 1), pow_one, h1, sub_zero, sub_self]
    exact W.nonunits.zero_mem
  | k + 2 =>
    have h2 : (Polynomial.eval a P)⁻¹ * t
        = (Polynomial.eval a (Polynomial.derivative P))⁻¹ := by
      rw [ht, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
    have h3 : (Polynomial.eval a P)⁻¹ * ((Polynomial.taylor a P).coeff (k + 2) * t ^ (k + 2))
        = t * ((Polynomial.taylor a P).coeff (k + 2) * t ^ k *
          (Polynomial.eval a (Polynomial.derivative P))⁻¹) := by
      rw [← h2]; ring
    rw [if_neg (by omega : ¬ k + 2 = 0), if_neg (by omega : ¬ 1 = k + 2), sub_zero, sub_zero, h3]
    exact p315_nonunit_mul W htn (mul_mem (mul_mem (p315_taylor_mem W hP ha _)
      (pow_mem (ValuationSubring.nonunits_subset htn) k)) (p315_inv_mem W hd))

end Mo375209Corrected

open OMA.S_mo_375209 Mo375209Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_375209.main := by
  intro K _ V W hVW hV P hP a ha hPa hd
  by_cases h0 : Polynomial.eval a P = 0
  · exact ⟨a, by rw [sub_self]; exact W.nonunits.zero_mem, h0⟩
  obtain ⟨t, ht⟩ : ∃ t : K,
      t = Polynomial.eval a P * (Polynomial.eval a (Polynomial.derivative P))⁻¹ := ⟨_, rfl⟩
  have htn : t ∈ W.nonunits := by
    rw [ht]
    exact p315_nonunit_mul W hPa (p315_inv_mem W hd)
  obtain ⟨R, hRdef⟩ : ∃ R : Polynomial K, R = Polynomial.C (Polynomial.eval a P)⁻¹ *
      (Polynomial.taylor a P).comp (Polynomial.C t * Polynomial.X) - 1 - Polynomial.X :=
    ⟨_, rfl⟩
  have hR : ∀ i, R.coeff i ∈ V.nonunits := by
    intro i
    rw [hRdef]
    exact ValuationSubring.nonunits_le_nonunits.2 hVW (p315_scaled W hP ha h0 hd ht htn i)
  have hm : (-1 : K) ∈ V := neg_mem (one_mem V)
  obtain ⟨y, hy, hGy⟩ := hV (1 + Polynomial.X + R)
    (by
      intro i
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
      refine add_mem (add_mem ?_ ?_) (ValuationSubring.nonunits_subset (hR i))
      · split_ifs
        · exact one_mem V
        · exact zero_mem V
      · split_ifs
        · exact one_mem V
        · exact zero_mem V)
    (-1) hm
    (by
      rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
        add_neg_cancel, zero_add]
      exact p315_eval_nonunit V hR hm)
    (by
      rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_one,
        Polynomial.derivative_X, zero_add, Polynomial.eval_add, Polynomial.eval_one]
      refine Valuation.map_one_add_of_lt _ ((V.mem_nonunits_iff).1 (p315_eval_nonunit V ?_ hm))
      intro i
      rw [Polynomial.coeff_derivative]
      exact p315_nonunit_mul V (hR _) (add_mem (natCast_mem V i) (one_mem V)))
  have hyV : y ∈ V := by
    have h := sub_mem hm (ValuationSubring.nonunits_subset hy)
    rwa [sub_sub_cancel] at h
  have hG : 1 + Polynomial.X + R = Polynomial.C (Polynomial.eval a P)⁻¹ *
      (Polynomial.taylor a P).comp (Polynomial.C t * Polynomial.X) := by
    rw [hRdef]; ring
  rw [hG, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.taylor_eval] at hGy
  refine ⟨t * y + a, ?_, (mul_eq_zero.1 hGy).resolve_left (inv_ne_zero h0)⟩
  have h4 : a - (t * y + a) = t * (-y) := by ring
  rw [h4]
  exact p315_nonunit_mul W htn (neg_mem (hVW hyV))
