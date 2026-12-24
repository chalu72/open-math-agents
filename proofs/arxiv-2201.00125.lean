import OMAStatements.S_arxiv_2201_00125

import Mathlib

/-!
# arXiv:2201.00125, Conjecture 2.38 with c ≤ a·b added: still false (c = 0)

If ∑ f_j(x) v_j = c₀ x for all x in a space of dimension d, taking traces gives ∑ f_j(v_j) = c₀ d. So if every
f_j(v_j) is 0, then c₀ = 0 and the family is not a tight frame. Instance: real scalars, E = ℝ², n = d = 2,
a = b = (1, 1), c = (0, 0). The three balance conditions hold with p = q = r = 1.
-/

namespace Arxiv220100125Changed
open OMA.S_arxiv_2201_00125 OMA.S_arxiv_2201_00125
open scoped BigOperators

-- Trace argument: if the frame operator x ↦ ∑ j, f j x • v j equals c₀ • id on a finite free
-- module of rank d, then ∑ j, f j (v j) = c₀ * d.
theorem p204_trace {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
    [Module.Finite R M] {n d : ℕ} (hd : Module.finrank R M = d) (f : Fin n → M →ₗ[R] R)
    (v : Fin n → M) (c₀ : R) (h : ∀ x : M, ∑ j, (f j x) • v j = c₀ • x) :
    ∑ j, f j (v j) = c₀ * (d : R) := by
  have hmap : ∑ j, (f j).smulRight (v j) = c₀ • (LinearMap.id : M →ₗ[R] M) := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      LinearMap.id_apply]
    exact h x
  have ht := congrArg (LinearMap.trace R M) hmap
  rw [map_sum, map_smul, LinearMap.trace_id, hd] at ht
  simp only [LinearMap.trace_smulRight, smul_eq_mul] at ht
  exact ht

theorem p204_bal_one : balanced 2 (fun _ : Fin 2 => (1 : ℝ)) 1 := by
  intro i
  simp only [Real.rpow_one, Fin.sum_univ_two]
  norm_num

theorem p204_bal_zero : balanced 2 (fun _ : Fin 2 => (0 : ℝ)) 1 := by
  intro i
  simp only [Real.rpow_one, Fin.sum_univ_two]
  norm_num

end Arxiv220100125Changed

open scoped BigOperators in
open OMA.S_arxiv_2201_00125 Arxiv220100125Changed OMA.S_arxiv_2201_00125 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2201_00125.main) := by
  intro H
  have hfr : Module.finrank ℝ (Fin 2 → ℝ) = 2 := Module.finrank_fin_fun ℝ
  have h := H ℝ (Fin 2 → ℝ) 2 2 hfr (by norm_num) le_rfl (fun _ => 1) (fun _ => 1) (fun _ => 0)
    (fun _ => ⟨zero_le_one, zero_le_one, le_rfl⟩) (fun _ => by norm_num)
  obtain ⟨f, v, c₀, hc, hsum, hn⟩ := h.mpr
    ⟨1, 1, 1, one_pos, one_pos, one_pos, p204_bal_one, p204_bal_one, p204_bal_zero⟩
  have h0 : ∀ j, f j (v j) = 0 := fun j => norm_eq_zero.mp (hn j).2.2
  have ht := p204_trace hfr (fun j => (f j).toLinearMap) v c₀ hsum
  simp only [ContinuousLinearMap.coe_coe, h0, Finset.sum_const_zero] at ht
  have h2 : c₀ * ((2 : ℕ) : ℝ) = 0 := ht.symm
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact hc h3
  · norm_num at h3
