import OMAStatements.S_mo_213098

import Mathlib

/-!
# A multiplicative involutive linear operator on functions on the plane is a pullback on smooth functions

T 1 = 1: T 1 = (T 1)² pointwise, and T 1 p = 0 would give T (T 1) p = T (T 1 * 1) p = 0 against T (T 1) = 1.
Hence T (f - c) p = T f p - c. Fix a smooth f and a point p; put c = T f p, a = T fst p, b = T snd p and
w = (f - c)² + (fst - a)² + (snd - b)². Then T w p = 0. If f (a, b) ≠ c, then w has no zero, 1/w is smooth and
1 = T (w * (1/w)) p = T w p * T (1/w) p = 0. So T f p = f (T fst p, T snd p). The bracket condition is not used.
-/

namespace Mo213098Corrected
open OMA.S_mo_213098
open scoped ContDiff

/-- A multiplicative involution of the function algebra fixes the constant one. -/
theorem p417_one (T : OMA.S_mo_213098.F → OMA.S_mo_213098.F)
    (hsm : ∀ f, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (T f))
    (hinv : ∀ f, T (T f) = f)
    (hmul : ∀ f g, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → T (f * g) = T f * T g)
    (p : OMA.S_mo_213098.P) : T 1 p = 1 := by
  have h1s : ContDiff ℝ ∞ (1 : OMA.S_mo_213098.F) := contDiff_const
  by_contra hne
  have hsq : T 1 p = T 1 p * T 1 p := by
    have h := congrFun (hmul 1 1 h1s h1s) p
    rw [one_mul] at h
    exact h
  have h0 : T 1 p = 0 := by
    have h2 : T 1 p * (T 1 p - 1) = 0 := by linear_combination -hsq
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd (sub_eq_zero.mp h3) hne
  have h4 := congrFun (hmul (T 1) 1 (hsm 1 h1s) h1s) p
  rw [mul_one, hinv 1, Pi.mul_apply, h0, mul_zero, Pi.one_apply] at h4
  exact one_ne_zero h4

/-- Subtracting a constant commutes with `T` at a point. -/
theorem p417_shift (T : OMA.S_mo_213098.F → OMA.S_mo_213098.F)
    (hadd : ∀ f g, T (f+g) = T f + T g)
    (hsmul : ∀ (a : ℝ) f, T (a • f) = a • T f)
    (p : OMA.S_mo_213098.P) (h1 : T 1 p = 1) (f : OMA.S_mo_213098.F) (c : ℝ) :
    T (f + (-c) • (1 : OMA.S_mo_213098.F)) p = T f p - c := by
  rw [hadd, hsmul, Pi.add_apply, Pi.smul_apply, h1, smul_eq_mul]
  ring

theorem p417_shift_smooth (f : OMA.S_mo_213098.F) (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ContDiff ℝ ∞ (f + (-c) • (1 : OMA.S_mo_213098.F)) :=
  ContDiff.add hf (ContDiff.const_smul (-c) contDiff_const)

end Mo213098Corrected

open scoped ContDiff in
open OMA.S_mo_213098 Mo213098Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_213098.main) := by
  rintro ⟨T, hsm, hinv, hadd, hsmul, hmul, -, hno⟩
  apply hno
  refine ⟨fun p => (T Prod.fst p, T Prod.snd p), fun f hf => ?_⟩
  funext p
  by_contra hne
  have h1 : T 1 p = 1 := p417_one T hsm hinv hmul p
  have hus := p417_shift_smooth f hf (T f p)
  have hvs := p417_shift_smooth Prod.fst contDiff_fst (T Prod.fst p)
  have hzs := p417_shift_smooth Prod.snd contDiff_snd (T Prod.snd p)
  have hu := p417_shift T hadd hsmul p h1 f (T f p)
  have hv := p417_shift T hadd hsmul p h1 Prod.fst (T Prod.fst p)
  have hz := p417_shift T hadd hsmul p h1 Prod.snd (T Prod.snd p)
  rw [sub_self] at hu hv hz
  generalize hudef : f + (-(T f p)) • (1 : OMA.S_mo_213098.F) = u at hus hu
  generalize hvdef : (Prod.fst : OMA.S_mo_213098.F) + (-(T Prod.fst p)) • (1 : OMA.S_mo_213098.F) = v
    at hvs hv
  generalize hzdef : (Prod.snd : OMA.S_mo_213098.F) + (-(T Prod.snd p)) • (1 : OMA.S_mo_213098.F) = z
    at hzs hz
  have hws : ContDiff ℝ ∞ (u * u + v * v + z * z) :=
    ContDiff.add (ContDiff.add (ContDiff.mul hus hus) (ContDiff.mul hvs hvs)) (ContDiff.mul hzs hzs)
  have hw0 : T (u * u + v * v + z * z) p = 0 := by
    rw [hadd, hadd, hmul u u hus hus, hmul v v hvs hvs, hmul z z hzs hzs]
    simp only [Pi.add_apply, Pi.mul_apply, hu, hv, hz, mul_zero, add_zero]
  have hpos : ∀ r, (u * u + v * v + z * z) r ≠ 0 := by
    intro r hr
    simp only [Pi.add_apply, Pi.mul_apply] at hr
    have hur : u r = 0 := by nlinarith [mul_self_nonneg (u r), mul_self_nonneg (v r), mul_self_nonneg (z r)]
    have hvr : v r = 0 := by nlinarith [mul_self_nonneg (u r), mul_self_nonneg (v r), mul_self_nonneg (z r)]
    have hzr : z r = 0 := by nlinarith [mul_self_nonneg (u r), mul_self_nonneg (v r), mul_self_nonneg (z r)]
    rw [← hudef] at hur
    rw [← hvdef] at hvr
    rw [← hzdef] at hzr
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hur hvr hzr
    apply hne
    have hr1 : r = (T Prod.fst p, T Prod.snd p) := Prod.ext (by linarith) (by linarith)
    rw [Function.comp_apply, ← hr1]
    linarith
  have hinvs : ContDiff ℝ ∞ (u * u + v * v + z * z)⁻¹ := ContDiff.inv hws hpos
  have hprod : (u * u + v * v + z * z) * (u * u + v * v + z * z)⁻¹ = 1 := by
    funext r
    rw [Pi.mul_apply, Pi.inv_apply, Pi.one_apply]
    exact mul_inv_cancel₀ (hpos r)
  have h5 := congrFun (hmul _ _ hws hinvs) p
  rw [hprod, Pi.mul_apply, hw0, zero_mul, h1] at h5
  exact one_ne_zero h5
