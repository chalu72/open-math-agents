import OMAStatements.S_mo_234889

import Mathlib

/-!
# The sharp upper bound for 3 by 3 tables

Upper bound: with E1 = c0 - r0 + r2, E2 = c0 - r0 + c1 (= r2 - c2 + r1), E4 = r2 - c2 + c0, the differences
E1 - Δ = p20 + p22 + p12, E2 - Δ = p11 + p01 + p12, E4 - Δ = p20 + p00 + p01 are nonnegative, and the formula
is min(E1, E2, E4).
Attainment: according to which of E1, E2, E4 is least, an explicit table with the given margins (two per case,
six in all) has delta3 equal to it.
The J = 2 identity is a direct computation.
-/

namespace Mo234889Corrected
open OMA.S_mo_234889

-- MODULE 1: the upper bound (three linear identities with nonnegative slack)
theorem p443_upper (r c : Fin 3 → ℝ) (P : Fin 3 → Fin 3 → ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j = r i) (hc : ∀ j, ∑ i, P i j = c j) :
    (P 1 0 + P 2 0 + P 2 1) - (P 0 1 + P 0 2 + P 1 2) ≤
      min (c 0 - r 0 + min (r 2) (c 1)) (r 2 - c 2 + min (r 1) (c 0)) := by
  have r0 := hr 0
  have r1 := hr 1
  have r2 := hr 2
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  rw [Fin.sum_univ_three] at r0 r1 r2 c0 c1 c2
  have p00 := hP 0 0
  have p01 := hP 0 1
  have p11 := hP 1 1
  have p12 := hP 1 2
  have p20 := hP 2 0
  have p22 := hP 2 2
  rcases min_choice (r 2) (c 1) with h | h <;> rcases min_choice (r 1) (c 0) with h' | h' <;>
    rw [h, h'] <;> refine le_min ?_ ?_ <;> linarith

-- MODULE 2: attainment by explicit tables
theorem p443_tab (r c : Fin 3 → ℝ) (v a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ)
    (h00 : 0 ≤ a00) (h01 : 0 ≤ a01) (h02 : 0 ≤ a02) (h10 : 0 ≤ a10) (h11 : 0 ≤ a11) (h12 : 0 ≤ a12)
    (h20 : 0 ≤ a20) (h21 : 0 ≤ a21) (h22 : 0 ≤ a22)
    (hr0 : a00 + a01 + a02 = r 0) (hr1 : a10 + a11 + a12 = r 1) (hr2 : a20 + a21 + a22 = r 2)
    (hc0 : a00 + a10 + a20 = c 0) (hc1 : a01 + a11 + a21 = c 1) (hc2 : a02 + a12 + a22 = c 2)
    (hv : v = (a10 + a20 + a21) - (a01 + a02 + a12)) :
    ∃ P : Fin 3 → Fin 3 → ℝ, (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = r i) ∧
      (∀ j, ∑ i, P i j = c j) ∧ v = (P 1 0 + P 2 0 + P 2 1) - (P 0 1 + P 0 2 + P 1 2) := by
  refine ⟨fun i j => ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]] i j, ?_, ?_, ?_, hv⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> assumption
  · intro i
    rw [Fin.sum_univ_three]
    fin_cases i <;> assumption
  · intro j
    rw [Fin.sum_univ_three]
    fin_cases j <;> assumption

theorem p443_attain (r c : Fin 3 → ℝ) (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j)
    (hr1 : r 0 + r 1 + r 2 = 1) (hc1 : c 0 + c 1 + c 2 = 1) :
    ∃ P : Fin 3 → Fin 3 → ℝ, (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = r i) ∧ (∀ j, ∑ i, P i j = c j) ∧
      min (c 0 - r 0 + min (r 2) (c 1)) (r 2 - c 2 + min (r 1) (c 0)) =
        (P 1 0 + P 2 0 + P 2 1) - (P 0 1 + P 0 2 + P 1 2) := by
  have a0 := hr 0
  have a1 := hr 1
  have a2 := hr 2
  have b0 := hc 0
  have b1 := hc 1
  have b2 := hc 2
  have caseA : r 2 ≤ c 1 → c 2 ≤ r 0 → ∃ P : Fin 3 → Fin 3 → ℝ, (∀ i j, 0 ≤ P i j) ∧
      (∀ i, ∑ j, P i j = r i) ∧ (∀ j, ∑ i, P i j = c j) ∧
      min (c 0 - r 0 + min (r 2) (c 1)) (r 2 - c 2 + min (r 1) (c 0)) =
        (P 1 0 + P 2 0 + P 2 1) - (P 0 1 + P 0 2 + P 1 2) := by
    intro h1 h2
    have hv : min (c 0 - r 0 + min (r 2) (c 1)) (r 2 - c 2 + min (r 1) (c 0)) = c 0 - r 0 + r 2 := by
      rw [min_eq_left h1]
      rcases min_choice (r 1) (c 0) with h | h <;> rw [h] <;> apply min_eq_left <;> linarith
    rw [hv]
    rcases le_total (r 0 - c 2) (c 0) with h | h
    · refine p443_tab r c _ (r 0 - c 2) 0 (c 2) (c 0 - r 0 + c 2) (c 1 - r 2) 0 0 (r 2) 0
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith
    · refine p443_tab r c _ (c 0) (r 0 - c 2 - c 0) (c 2) 0 (r 1) 0 0 (r 2) 0
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith
  have caseB : c 1 ≤ r 2 → r 1 ≤ c 0 → ∃ P : Fin 3 → Fin 3 → ℝ, (∀ i j, 0 ≤ P i j) ∧
      (∀ i, ∑ j, P i j = r i) ∧ (∀ j, ∑ i, P i j = c j) ∧
      min (c 0 - r 0 + min (r 2) (c 1)) (r 2 - c 2 + min (r 1) (c 0)) =
        (P 1 0 + P 2 0 + P 2 1) - (P 0 1 + P 0 2 + P 1 2) := by
    intro h1 h2
    have hv : min (c 0 - r 0 + min (r 2) (c 1)) (r 2 - c 2 + min (r 1) (c 0)) = c 0 - r 0 + c 1 := by
      rw [min_eq_right h1, min_eq_left h2]
      apply min_eq_left
      linarith
    rw [hv]
    rcases le_total (r 0) (c 0 - r 1) with h | h
    · refine p443_tab r c _ (r 0) 0 0 (r 1) 0 0 (c 0 - r 1 - r 0) (c 1) (c 2)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith
    · refine p443_tab r c _ (c 0 - r 1) 0 (r 0 - c 0 + r 1) (r 1) 0 0 0 (c 1) (r 2 - c 1)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith
  have caseC : c 0 ≤ r 1 → r 0 ≤ c 2 → ∃ P : Fin 3 → Fin 3 → ℝ, (∀ i j, 0 ≤ P i j) ∧
      (∀ i, ∑ j, P i j = r i) ∧ (∀ j, ∑ i, P i j = c j) ∧
      min (c 0 - r 0 + min (r 2) (c 1)) (r 2 - c 2 + min (r 1) (c 0)) =
        (P 1 0 + P 2 0 + P 2 1) - (P 0 1 + P 0 2 + P 1 2) := by
    intro h1 h2
    have hv : min (c 0 - r 0 + min (r 2) (c 1)) (r 2 - c 2 + min (r 1) (c 0)) = r 2 - c 2 + c 0 := by
      rw [min_eq_right h1]
      rcases min_choice (r 2) (c 1) with h | h <;> rw [h] <;> apply min_eq_right <;> linarith
    rw [hv]
    rcases le_total (r 1 - c 0) (c 1) with h | h
    · refine p443_tab r c _ 0 0 (r 0) (c 0) (r 1 - c 0) 0 0 (c 1 - r 1 + c 0) (c 2 - r 0)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith
    · refine p443_tab r c _ 0 0 (r 0) (c 0) (c 1) (r 1 - c 0 - c 1) 0 0 (r 2)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith
  rcases le_total (r 2) (c 1) with h1 | h1 <;> rcases le_total (c 2) (r 0) with h2 | h2 <;>
    rcases le_total (r 1) (c 0) with h3 | h3
  · exact caseA h1 h2
  · exact caseA h1 h2
  · exact caseA h1 (by linarith)
  · exact caseC h3 h2
  · exact caseB h1 h3
  · exact caseA (by linarith) h2
  · exact caseB h1 h3
  · exact caseC h3 h2

end Mo234889Corrected

open OMA.S_mo_234889 Mo234889Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_234889.main := by
  refine ⟨?_, ?_⟩
  · intro P _
    have h1 : OMA.S_mo_234889.delta P = OMA.S_mo_234889.colSum P 0 - OMA.S_mo_234889.rowSum P 0 := by
      unfold OMA.S_mo_234889.delta OMA.S_mo_234889.colSum OMA.S_mo_234889.rowSum
      ring
    have h2 : OMA.S_mo_234889.delta P = OMA.S_mo_234889.rowSum P 1 - OMA.S_mo_234889.colSum P 1 := by
      unfold OMA.S_mo_234889.delta OMA.S_mo_234889.colSum OMA.S_mo_234889.rowSum
      ring
    refine ⟨h1, h2, ?_⟩
    rw [← h1, ← h2, min_self]
  · intro r c hr hc hr1 hc1
    rw [Fin.sum_univ_three] at hr1 hc1
    refine ⟨?_, ?_⟩
    · obtain ⟨P, h1, h2, h3, h4⟩ := p443_attain r c hr hc hr1 hc1
      exact ⟨P, h1, h2, h3, h4⟩
    · rintro d ⟨P, h1, h2, h3, rfl⟩
      exact p443_upper r c P h1 h2 h3
