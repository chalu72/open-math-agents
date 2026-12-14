import OMAStatements.S_mo_416702

import Mathlib

/-!
# MathOverflow 416702: with the section divisor normalised by 1/m the global threshold on the projective line is positive

Every coefficient of the divisor of a section of O(m) is at most m, so the normalised boundary has coefficients
at most 1 + c, and every threshold is at least 1/(1+c).
-/

namespace MO416702Corrected
open OMA.S_mo_416702

theorem p94_div_le (m : ℕ) (s : Polynomial ℂ) (hd : s.natDegree ≤ m)
    (z : ProjectiveLine) : sectionDivisor m s z ≤ m := by
  cases z with
  | none =>
    show m - s.natDegree ≤ m
    omega
  | some w =>
    show s.rootMultiplicity w ≤ m
    rw [← Polynomial.count_roots]
    exact (Multiset.count_le_card _ _).trans ((Polynomial.card_roots' s).trans hd)

theorem p94_bnd (c : ℝ) (hc : 0 < c) (m : ℕ) (s : Polynomial ℂ) (hm : 0 < m)
    (hd : s.natDegree ≤ m) (z : ProjectiveLine) :
    0 ≤ boundary c m s z ∧ boundary c m s z ≤ 1 + c := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1 : (sectionDivisor m s z : ℝ) / (m : ℝ) ≤ 1 := by
    rw [div_le_one hm']
    exact_mod_cast p94_div_le m s hd z
  have h0 : 0 ≤ (sectionDivisor m s z : ℝ) / (m : ℝ) := by positivity
  unfold boundary
  split_ifs <;> constructor <;> linarith

theorem p94_thr (c : ℝ) (hc : 0 < c) (m : ℕ) (s : Polynomial ℂ) (hm : 0 < m)
    (hd : s.natDegree ≤ m) : 1 / (1 + c) ≤ threshold (boundary c m s) := by
  unfold threshold
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  apply le_csSup
  · refine ⟨1 / c, fun t ht => ?_⟩
    have h := ht.2 (some 0)
    have hb : c ≤ boundary c m s (some 0) := by
      unfold boundary
      rw [if_pos rfl]
      have : 0 ≤ (sectionDivisor m s (some 0) : ℝ) / (m : ℝ) := by positivity
      linarith
    rw [le_div_iff₀ hc]
    nlinarith [ht.1]
  · refine ⟨by positivity, fun z => ?_⟩
    have h := (p94_bnd c hc m s hm hd z).2
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]
    exact h

end MO416702Corrected

open OMA.S_mo_416702 MO416702Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_416702.main := by
  intro c hc _
  have hne : (thresholds c).Nonempty :=
    ⟨_, 1, 1, one_pos, one_ne_zero, by rw [Polynomial.natDegree_one]; exact zero_le_one, rfl⟩
  have h : 1 / (1 + c) ≤ sInf (thresholds c) := by
    apply le_csInf hne
    rintro t ⟨m, s, hm, _, hd, rfl⟩
    exact p94_thr c hc m s hm hd
  have : 0 < 1 / (1 + c) := by positivity
  linarith
