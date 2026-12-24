import OMAStatements.S_mo_225395

import Mathlib

/-!
# MathOverflow 225395: explicit orthogonal matrices (Householder reflections)

k = ⌊αm⌋, m = k + d + 1 with k ≥ 3 and d ≥ 1 for m large. Let v_i = √(2/k) for i < k, v_i = √(1/d) for k ≤ i < k + d and
v_(m−1) = 1, so that Σ v_i² = 4 and Σ_(j ≥ k) v_j² = 2, and T = 1 − (1/2)·v vᵀ. Then TᵀT = 1; the diagonal entries are
1 − v_i²/2 ≥ 1/2 and the others −v_i v_j/2 < 0; for a row i ≥ k the tail sum of squares is 1 − v_i²/2, which is 1/2 for the
last row and at least 1/2 for the others. For a < k ≤ b the tails of rows a and b differ in column b: T a b < 0 < T b b, and
T a b = −T b b would give v_a v_b = 2 − v_b² ≥ 1, while v_a v_b < 1.
-/

namespace Mo225395Corrected
open OMA.S_mo_225395

/-- The Householder matrix `1 - (1/2) v vᵀ` (a reflection when `∑ v i ^ 2 = 4`). -/
noncomputable def hhMat225 {m : ℕ} (v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) - v i * v j / 2

theorem hhMat225_apply {m : ℕ} (v : Fin m → ℝ) (i j : Fin m) :
    hhMat225 v i j = (if i = j then (1 : ℝ) else 0) - v i * v j / 2 := rfl

theorem hhMat225_orth {m : ℕ} (v : Fin m → ℝ) (hs : ∑ i : Fin m, v i ^ 2 = 4) :
    (hhMat225 v).transpose * hhMat225 v = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, hhMat225_apply]
  have key : ∀ r : Fin m,
      ((if r = i then (1 : ℝ) else 0) - v r * v i / 2) * ((if r = j then (1 : ℝ) else 0) - v r * v j / 2)
        = (if r = i then (if i = j then (1 : ℝ) else 0) else 0) - (if r = i then v i * v j / 2 else 0)
          - (if r = j then v i * v j / 2 else 0) + v i * v j / 4 * v r ^ 2 := by
    intro r
    by_cases h1 : r = i
    · subst h1
      by_cases h2 : r = j
      · subst h2
        simp only [if_true]
        ring
      · simp only [if_true, if_neg h2]
        ring
    · by_cases h2 : r = j
      · subst h2
        simp only [if_true, if_neg h1]
        ring
      · simp only [if_neg h1, if_neg h2]
        ring
  rw [Finset.sum_congr rfl (fun r _ => key r), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq',
    ← Finset.mul_sum, hs, Matrix.one_apply]
  simp only [Finset.mem_univ, if_true]
  ring

theorem hhMat225_tail {m : ℕ} (v : Fin m → ℝ) (k : ℕ)
    (ht : ∑ j : Fin m, (if k ≤ j.val then v j ^ 2 else 0) = 2) (i : Fin m) (hi : k ≤ i.val) :
    tailNormSq (hhMat225 v) k i = 1 - v i ^ 2 / 2 := by
  unfold tailNormSq
  simp only [hhMat225_apply]
  have key : ∀ j : Fin m,
      (if k ≤ j.val then ((if i = j then (1 : ℝ) else 0) - v i * v j / 2) ^ 2 else 0)
        = (if i = j then 1 - v i ^ 2 else 0) + v i ^ 2 / 4 * (if k ≤ j.val then v j ^ 2 else 0) := by
    intro j
    by_cases h1 : i = j
    · subst h1
      simp only [if_true, if_pos hi]
      ring
    · by_cases h2 : k ≤ j.val
      · simp only [if_pos h2, if_neg h1]
        ring
      · simp only [if_neg h2, if_neg h1]
        ring
  rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_add_distrib, Finset.sum_ite_eq,
    ← Finset.mul_sum, ht]
  simp only [Finset.mem_univ, if_true]
  ring

/-- The abstract statement: everything the matrix needs from the vector `v`. -/
theorem hhMat225_key {m : ℕ} (k : ℕ) (v : Fin m → ℝ)
    (hpos : ∀ i, 0 < v i) (hle : ∀ i, v i ≤ 1) (hlt : ∀ i : Fin m, i.val < k → v i < 1)
    (hs : ∑ i : Fin m, v i ^ 2 = 4)
    (ht : ∑ j : Fin m, (if k ≤ j.val then v j ^ 2 else 0) = 2)
    (i0 : Fin m) (hi0 : k ≤ i0.val) (hv0 : v i0 = 1) (α ε : ℝ) (hε : ε ≤ 1 / 2) :
    ∃ T : Matrix (Fin m) (Fin m) ℝ,
      T.transpose * T = 1 ∧
      (∀ i j : Fin m, i ≤ j → T i j ≠ 0) ∧
      ((∃ i : Fin m, k ≤ i.val ∧ ε ≤ tailNormSq T k i ∧
          tailNormSq T k i ≤ 1 - ε ∧
          (∀ r : Fin m, k ≤ r.val → tailNormSq T k i ≤ tailNormSq T k r)) ∧
        tailRowsDistinct T k α) := by
  have hsq : ∀ i, v i * v i ≤ 1 := by
    intro i
    have h1 := hpos i
    have h2 := hle i
    nlinarith
  refine ⟨hhMat225 v, hhMat225_orth v hs, ?_, ⟨i0, hi0, ?_, ?_, ?_⟩, ?_⟩
  · intro i j _
    rw [hhMat225_apply]
    by_cases h : i = j
    · subst h
      rw [if_pos rfl]
      have h1 := hsq i
      have h2 : 0 < 1 - v i * v i / 2 := by linarith
      exact h2.ne'
    · rw [if_neg h]
      have h1 := mul_pos (hpos i) (hpos j)
      have h2 : 0 - v i * v j / 2 < 0 := by linarith
      exact h2.ne
  · rw [hhMat225_tail v k ht i0 hi0, hv0]
    linarith
  · rw [hhMat225_tail v k ht i0 hi0, hv0]
    linarith
  · intro r hr
    rw [hhMat225_tail v k ht i0 hi0, hhMat225_tail v k ht r hr, hv0]
    have h1 := hsq r
    nlinarith
  · intro β _ _ hβ g h _ _ hg hh
    have i : Fin ⌊β * (m : ℝ)⌋₊ := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hβ⟩
    have hne : g i ≠ h i := by
      intro c
      have h1 := hg i
      have h2 := hh i
      rw [c] at h1
      omega
    have hab := mul_pos (hpos (g i)) (hpos (h i))
    have hbb := hsq (h i)
    have hab1 : v (g i) * v (h i) < 1 := by
      have h1 := hlt (g i) (hg i)
      have h2 := hle (h i)
      have h3 := hpos (h i)
      have h4 := hpos (g i)
      nlinarith
    constructor
    · intro H
      have e := H i (h i) (hh i)
      rw [hhMat225_apply, hhMat225_apply, if_neg hne, if_pos rfl] at e
      linarith
    · intro H
      have e := H i (h i) (hh i)
      rw [hhMat225_apply, hhMat225_apply, if_neg hne, if_pos rfl] at e
      linarith

/-- Squares of the entries of the vector: `2/k` (`k` times), `1/d` (`d` times), `1` (once). -/
noncomputable def hhW225 (k d : ℕ) (i : ℕ) : ℝ :=
  if i < k then 2 / (k : ℝ) else if i < k + d then 1 / (d : ℝ) else 1

noncomputable def hhV225 (k d : ℕ) (i : ℕ) : ℝ := Real.sqrt (hhW225 k d i)

theorem hhW225_pos (k d : ℕ) (hk : 3 ≤ k) (hd : 1 ≤ d) (i : ℕ) : 0 < hhW225 k d i := by
  have h1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h2 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  unfold hhW225
  split_ifs
  · exact div_pos (by norm_num) h1
  · exact div_pos (by norm_num) h2
  · exact one_pos

theorem hhW225_le_one (k d : ℕ) (hk : 3 ≤ k) (hd : 1 ≤ d) (i : ℕ) : hhW225 k d i ≤ 1 := by
  have h1 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold hhW225
  split_ifs
  · rw [div_le_iff₀ (by linarith)]
    linarith
  · rw [div_le_iff₀ (by linarith)]
    linarith
  · exact le_refl 1

theorem hhW225_lt_one (k d : ℕ) (hk : 3 ≤ k) (i : ℕ) (hi : i < k) : hhW225 k d i < 1 := by
  have h1 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  unfold hhW225
  rw [if_pos hi, div_lt_iff₀ (by linarith)]
  linarith

theorem hhV225_sq (k d : ℕ) (hk : 3 ≤ k) (hd : 1 ≤ d) (i : ℕ) : hhV225 k d i ^ 2 = hhW225 k d i :=
  Real.sq_sqrt (hhW225_pos k d hk hd i).le

theorem hhV225_pos (k d : ℕ) (hk : 3 ≤ k) (hd : 1 ≤ d) (i : ℕ) : 0 < hhV225 k d i :=
  Real.sqrt_pos.2 (hhW225_pos k d hk hd i)

theorem hhV225_le_one (k d : ℕ) (hk : 3 ≤ k) (hd : 1 ≤ d) (i : ℕ) : hhV225 k d i ≤ 1 := by
  have h1 := hhV225_sq k d hk hd i
  have h2 := hhV225_pos k d hk hd i
  have h3 := hhW225_le_one k d hk hd i
  nlinarith

theorem hhV225_lt_one (k d : ℕ) (hk : 3 ≤ k) (hd : 1 ≤ d) (i : ℕ) (hi : i < k) :
    hhV225 k d i < 1 := by
  have h1 := hhV225_sq k d hk hd i
  have h2 := hhV225_pos k d hk hd i
  have h3 := hhW225_lt_one k d hk i hi
  nlinarith

theorem hhW225_sum_low (k d : ℕ) (hk : 3 ≤ k) : ∑ i ∈ Finset.range k, hhW225 k d i = 2 := by
  have h1 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2 : ∀ i ∈ Finset.range k, hhW225 k d i = 2 / (k : ℝ) := by
    intro i hi
    unfold hhW225
    rw [if_pos (Finset.mem_range.1 hi)]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

theorem hhW225_sum_mid (k d : ℕ) (hd : 1 ≤ d) : ∑ i ∈ Finset.range d, hhW225 k d (k + i) = 1 := by
  have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2 : ∀ i ∈ Finset.range d, hhW225 k d (k + i) = 1 / (d : ℝ) := by
    intro i hi
    have h3 := Finset.mem_range.1 hi
    unfold hhW225
    rw [if_neg (by omega), if_pos (by omega)]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

theorem hhW225_last (k d : ℕ) : hhW225 k d (k + d) = 1 := by
  unfold hhW225
  rw [if_neg (by omega), if_neg (by omega)]

theorem hhW225_sum (k d : ℕ) (hk : 3 ≤ k) (hd : 1 ≤ d) :
    ∑ i ∈ Finset.range (k + d + 1), hhW225 k d i = 4 := by
  rw [Finset.sum_range_succ, Finset.sum_range_add, hhW225_sum_low k d hk, hhW225_sum_mid k d hd,
    hhW225_last]
  norm_num

theorem hhW225_tail (k d : ℕ) (hd : 1 ≤ d) :
    ∑ i ∈ Finset.range (k + d + 1), (if k ≤ i then hhW225 k d i else 0) = 2 := by
  have h1 : ∑ i ∈ Finset.range k, (if k ≤ i then hhW225 k d i else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have h3 := Finset.mem_range.1 hi
    rw [if_neg (by omega)]
  have h2 : ∑ i ∈ Finset.range d, (if k ≤ k + i then hhW225 k d (k + i) else 0) = 1 := by
    rw [← hhW225_sum_mid k d hd]
    apply Finset.sum_congr rfl
    intro i _
    rw [if_pos (by omega)]
  rw [Finset.sum_range_succ, Finset.sum_range_add, h1, h2, if_pos (by omega), hhW225_last]
  norm_num

theorem hhMat225_exists (m k d : ℕ) (hm : m = k + d + 1) (hk : 3 ≤ k) (hd : 1 ≤ d)
    (α ε : ℝ) (hε : ε ≤ 1 / 2) :
    ∃ T : Matrix (Fin m) (Fin m) ℝ,
      T.transpose * T = 1 ∧
      (∀ i j : Fin m, i ≤ j → T i j ≠ 0) ∧
      ((∃ i : Fin m, k ≤ i.val ∧ ε ≤ tailNormSq T k i ∧
          tailNormSq T k i ≤ 1 - ε ∧
          (∀ r : Fin m, k ≤ r.val → tailNormSq T k i ≤ tailNormSq T k r)) ∧
        tailRowsDistinct T k α) := by
  subst hm
  have hs : ∑ i : Fin (k + d + 1), hhV225 k d i.val ^ 2 = 4 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => hhV225 k d i ^ 2) (k + d + 1),
      Finset.sum_congr rfl (fun i _ => hhV225_sq k d hk hd i)]
    exact hhW225_sum k d hk hd
  have ht : ∑ j : Fin (k + d + 1), (if k ≤ j.val then hhV225 k d j.val ^ 2 else 0) = 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if k ≤ i then hhV225 k d i ^ 2 else 0) (k + d + 1),
      Finset.sum_congr rfl (fun i _ => by rw [hhV225_sq k d hk hd i])]
    exact hhW225_tail k d hd
  have hv0 : hhV225 k d (k + d) = 1 := by
    unfold hhV225
    rw [hhW225_last, Real.sqrt_one]
  exact hhMat225_key k (fun i : Fin (k + d + 1) => hhV225 k d i.val)
    (fun i => hhV225_pos k d hk hd i.val) (fun i => hhV225_le_one k d hk hd i.val)
    (fun i hi => hhV225_lt_one k d hk hd i.val hi) hs ht
    ⟨k + d, Nat.lt_succ_self (k + d)⟩ (Nat.le_add_right k d) hv0 α ε hε

end Mo225395Corrected

open OMA.S_mo_225395 Mo225395Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_225395.main := by
  intro ε α hε hα
  obtain ⟨_, hε1⟩ := hε
  obtain ⟨hα0, hα1⟩ := hα
  refine ⟨⌈3 / α⌉₊ + ⌈2 / (1 - α)⌉₊, fun m hN _ _ => ?_⟩
  have hα2 : 0 < 1 - α := by linarith
  have h1 : 3 / α ≤ (m : ℝ) := by
    have e1 := Nat.le_ceil (3 / α)
    have e2 : ((⌈3 / α⌉₊ : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : ⌈3 / α⌉₊ ≤ m)
    linarith
  have h2 : 2 / (1 - α) ≤ (m : ℝ) := by
    have e1 := Nat.le_ceil (2 / (1 - α))
    have e2 : ((⌈2 / (1 - α)⌉₊ : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (by omega : ⌈2 / (1 - α)⌉₊ ≤ m)
    linarith
  have h3 : (3 : ℝ) ≤ α * (m : ℝ) := (div_le_iff₀' hα0).1 h1
  have h4 : (2 : ℝ) ≤ (m : ℝ) * (1 - α) := (div_le_iff₀ hα2).1 h2
  have hk : 3 ≤ ⌊α * (m : ℝ)⌋₊ := by
    apply Nat.le_floor
    exact_mod_cast h3
  have hk2 : ⌊α * (m : ℝ)⌋₊ + 2 ≤ m := by
    have e1 : ((⌊α * (m : ℝ)⌋₊ : ℕ) : ℝ) ≤ α * (m : ℝ) := Nat.floor_le (by linarith)
    have e2 : ((⌊α * (m : ℝ)⌋₊ : ℕ) : ℝ) + 2 ≤ (m : ℝ) := by linarith
    exact_mod_cast e2
  obtain ⟨d, hd1, hd2⟩ : ∃ d : ℕ, m = ⌊α * (m : ℝ)⌋₊ + d + 1 ∧ 1 ≤ d :=
    ⟨m - ⌊α * (m : ℝ)⌋₊ - 1, by omega, by omega⟩
  exact hhMat225_exists m ⌊α * (m : ℝ)⌋₊ d hd1 hk hd2 α ε hε1
