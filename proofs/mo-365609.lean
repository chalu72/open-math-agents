import OMAStatements.S_mo_365609

import Mathlib

/-!
# MathOverflow 365609 for pairs ordered alike by every maximiser: four points on a line

Points 0, 1/16, 3/16, 1 (d = 1, n = 4). With W = 16·(1 − distance), 16·score is an integer. The maximisers are the
identity and the exchange of positions 0 and 1 (16·score = 57); every permutation placing point 2 before point 0 has
16·score ≤ 56. So every maximiser places point 0 before point 2. But the 12 permutations with point 0 before point 2
have total 16·score = 358, the 12 others 378.
-/

namespace Mo365609Changed
open OMA.S_mo_365609 OMA.S_mo_365609

/-- Coordinates of the four points on the line: 0, 1/16, 3/16, 1. -/
noncomputable def cexCoord : Fin 4 → ℝ := ![0, 1 / 16, 3 / 16, 1]

/-- The four points in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def cexPts : Fin 4 → EuclideanSpace ℝ (Fin 1) :=
  fun i => EuclideanSpace.single (0 : Fin 1) (cexCoord i)

/-- Integer weight table: `cexW i j = 16 * (1 - |x i - x j|)`. -/
def cexW : Fin 4 → Fin 4 → ℤ :=
  ![![16, 15, 13, 0], ![15, 16, 14, 1], ![13, 14, 16, 3], ![0, 1, 3, 16]]

lemma cexW_spec (i j : Fin 4) :
    1 - dist (cexPts i) (cexPts j) = ((cexW i j : ℤ) : ℝ) / 16 := by
  unfold cexPts
  rw [PiLp.dist_single_same, Real.dist_eq]
  fin_cases i <;> fin_cases j <;> norm_num [cexCoord, cexW]

lemma cex_score (p : Equiv.Perm (Fin 4)) :
    score cexPts p = ((tripleScore cexW p : ℤ) : ℝ) / 16 := by
  unfold score tripleScore
  rw [Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · exact cexW_spec i j
  · simp only [Int.cast_zero, zero_div]

lemma cexW_diag : ∀ i j : Fin 4, cexW i j = 16 → i = j := by decide +kernel

lemma cexW_nonneg : ∀ i j : Fin 4, 0 ≤ cexW i j := by decide +kernel

lemma cex_notmax : ∀ q : Equiv.Perm (Fin 4), ¬ q 0 < q 2 →
    tripleScore cexW q < tripleScore cexW 1 := by decide +kernel

lemma cex_sum02 : ∑ p ∈ preceding (0 : Fin 4) 2, tripleScore cexW p = 358 := by
  decide +kernel

lemma cex_sum20 : ∑ p ∈ preceding (2 : Fin 4) 0, tripleScore cexW p = 378 := by
  decide +kernel

lemma cex_card02 : (preceding (0 : Fin 4) 2).card = 12 := by decide +kernel

lemma cex_card20 : (preceding (2 : Fin 4) 0).card = 12 := by decide +kernel

lemma cex_inj : Function.Injective cexPts := by
  intro i j hij
  apply cexW_diag
  have h := cexW_spec i j
  rw [hij, dist_self] at h
  have h2 : ((cexW i j : ℤ) : ℝ) = ((16 : ℤ) : ℝ) := by
    rw [Int.cast_ofNat]; linarith
  exact Int.cast_injective h2

lemma cex_le (i j : Fin 4) : dist (cexPts i) (cexPts j) ≤ 1 := by
  have h := cexW_spec i j
  have h2 : (0 : ℝ) ≤ ((cexW i j : ℤ) : ℝ) := by
    exact_mod_cast cexW_nonneg i j
  linarith [div_nonneg h2 (by norm_num : (0 : ℝ) ≤ 16)]

lemma cex_eq : ∃ i j, dist (cexPts i) (cexPts j) = 1 := by
  refine ⟨0, 3, ?_⟩
  have h := cexW_spec 0 3
  have h2 : cexW 0 3 = 0 := by decide +kernel
  rw [h2, Int.cast_zero, zero_div] at h
  linarith

lemma cex_max (p : Equiv.Perm (Fin 4))
    (hp : ∀ q, score cexPts q ≤ score cexPts p) : p 0 < p 2 := by
  by_contra hlt
  have h1 := cex_notmax p hlt
  have h2 := hp 1
  rw [cex_score, cex_score] at h2
  have h3 : ((tripleScore cexW p : ℤ) : ℝ) < ((tripleScore cexW 1 : ℤ) : ℝ) :=
    Int.cast_lt.mpr h1
  linarith [div_lt_div_of_pos_right h3 (by norm_num : (0 : ℝ) < 16)]

lemma cex_mean02 : meanBefore (score cexPts) 0 2 = 358 / 16 / 12 := by
  unfold meanBefore
  rw [cex_card02, Finset.sum_congr rfl (fun p _ => cex_score p), ← Finset.sum_div,
    ← Int.cast_sum, cex_sum02]
  norm_num

lemma cex_mean20 : meanBefore (score cexPts) 2 0 = 378 / 16 / 12 := by
  unfold meanBefore
  rw [cex_card20, Finset.sum_congr rfl (fun p _ => cex_score p), ← Finset.sum_div,
    ← Int.cast_sum, cex_sum20]
  norm_num

end Mo365609Changed

open OMA.S_mo_365609 Mo365609Changed OMA.S_mo_365609 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365609.main) := by
  intro h
  have h1 := h 1 4 cexPts cex_inj cex_le cex_eq 0 2 cex_max
  rw [cex_mean20, cex_mean02] at h1
  norm_num at h1
