import OMAStatements.S_arxiv_2207_09757

import Mathlib

/-!
# arXiv:2207.09757, lemma `lem-conv2`: the coefficients `|L_{ij}|` peak at `j* = ⌊(i + 1 + N)/2⌋`

For j < i: L_{i,j+1} (j+1)(j+1-γ) = L_{ij} (i-j)(i-j+γ), γ = N + 1/2. The absolute values do not decrease up to j* and
do not increase after it.
-/

namespace Arxiv220709757Corrected
open OMA.S_arxiv_2207_09757

lemma p67_ne (N k : ℕ) : (k : ℚ) + 1 - ((N : ℚ) + 1 / 2) ≠ 0 := by
  intro h
  have h2 : ((2 * k + 1 : ℕ) : ℚ) = ((2 * N : ℕ) : ℚ) := by push_cast; linarith
  have h3 : 2 * k + 1 = 2 * N := by exact_mod_cast h2
  omega

lemma p67_rec (N i j : ℕ) (hj : j < i) :
    L ((N : ℚ) + 1 / 2) i (j + 1) * (((j : ℚ) + 1) * ((j : ℚ) + 1 - ((N : ℚ) + 1 / 2))) =
      L ((N : ℚ) + 1 / 2) i j * (((i : ℚ) - j) * ((i : ℚ) - j + ((N : ℚ) + 1 / 2))) := by
  unfold L
  rw [Finset.prod_range_succ, Finset.prod_range_succ]
  have hc := Nat.choose_succ_right_eq i j
  have hc' : (i.choose (j + 1) : ℚ) * ((j : ℚ) + 1) = (i.choose j : ℚ) * ((i : ℚ) - j) := by
    have := congrArg (Nat.cast (R := ℚ)) hc
    push_cast [Nat.cast_sub hj.le] at this
    linarith
  have hQ : (∏ k ∈ Finset.range j, ((k : ℚ) + 1 - ((N : ℚ) + 1 / 2))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => p67_ne N k)
  have hf := p67_ne N j
  set P := ∏ k ∈ Finset.range j, ((i : ℚ) - k + ((N : ℚ) + 1 / 2))
  set Q := ∏ k ∈ Finset.range j, ((k : ℚ) + 1 - ((N : ℚ) + 1 / 2))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hQ hf) hQ]
  linear_combination (P * ((i : ℚ) - j + ((N : ℚ) + 1 / 2)) * ((j : ℚ) + 1 - ((N : ℚ) + 1 / 2)) * Q) * hc'

lemma p67_absrec (N i j : ℕ) (hj : j < i) :
    |L ((N : ℚ) + 1 / 2) i (j + 1)| * (((j : ℚ) + 1) * |(j : ℚ) + 1 - ((N : ℚ) + 1 / 2)|) =
      |L ((N : ℚ) + 1 / 2) i j| * (((i : ℚ) - j) * ((i : ℚ) - j + ((N : ℚ) + 1 / 2))) := by
  have h := congrArg abs (p67_rec N i j hj)
  simp only [abs_mul] at h
  have hj' : (j : ℚ) + 1 ≤ i := by exact_mod_cast hj
  have hN : (0 : ℚ) ≤ N := Nat.cast_nonneg N
  have hj0 : (0 : ℚ) ≤ j := Nat.cast_nonneg j
  rw [abs_of_pos (by linarith : (0 : ℚ) < (j : ℚ) + 1),
    abs_of_pos (by linarith : (0 : ℚ) < (i : ℚ) - j),
    abs_of_pos (by linarith : (0 : ℚ) < (i : ℚ) - j + ((N : ℚ) + 1 / 2))] at h
  exact h

lemma p67_den_pos (N j : ℕ) :
    (0 : ℚ) < ((j : ℚ) + 1) * |(j : ℚ) + 1 - ((N : ℚ) + 1 / 2)| := by
  have hj0 : (0 : ℚ) ≤ j := Nat.cast_nonneg j
  exact mul_pos (by linarith) (abs_pos.mpr (p67_ne N j))

lemma p67_up (N i j : ℕ) (hi : 2 * N + 1 < i) (hj : j < (i + 1 + N) / 2) :
    |L ((N : ℚ) + 1 / 2) i j| ≤ |L ((N : ℚ) + 1 / 2) i (j + 1)| := by
  have hji : j < i := by omega
  have h := p67_absrec N i j hji
  have hD := p67_den_pos N j
  have hle : ((j : ℚ) + 1) * |(j : ℚ) + 1 - ((N : ℚ) + 1 / 2)| ≤
      ((i : ℚ) - j) * ((i : ℚ) - j + ((N : ℚ) + 1 / 2)) := by
    have hN : (0 : ℚ) ≤ N := Nat.cast_nonneg N
    have hj0 : (0 : ℚ) ≤ j := Nat.cast_nonneg j
    have h2 : ((2 * j + 1 : ℕ) : ℚ) ≤ ((i + N : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 * j + 1 ≤ i + N)
    push_cast at h2
    rcases le_or_gt N j with hNj | hNj
    · have hNj' : (N : ℚ) ≤ j := by exact_mod_cast hNj
      rw [abs_of_pos (by linarith : (0 : ℚ) < (j : ℚ) + 1 - ((N : ℚ) + 1 / 2))]
      have hi0 : (0 : ℚ) ≤ i := Nat.cast_nonneg i
      nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (i : ℚ) + 1)
        (by linarith : (0 : ℚ) ≤ 2 * (i : ℚ) + 2 * N - 1 - 4 * j)]
    · have hNj' : (j : ℚ) + 1 ≤ N := by exact_mod_cast hNj
      have hij : ((2 * j + 2 : ℕ) : ℚ) ≤ (i : ℚ) := by exact_mod_cast (by omega : 2 * j + 2 ≤ i)
      push_cast at hij
      rw [abs_of_neg (by linarith : (j : ℚ) + 1 - ((N : ℚ) + 1 / 2) < 0)]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  apply le_of_mul_le_mul_right _ hD
  rw [h]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

lemma p67_down (N i j : ℕ) (hj : (i + 1 + N) / 2 ≤ j) (hji : j < i) :
    |L ((N : ℚ) + 1 / 2) i (j + 1)| ≤ |L ((N : ℚ) + 1 / 2) i j| := by
  have h := p67_absrec N i j hji
  have hD := p67_den_pos N j
  have hle : ((i : ℚ) - j) * ((i : ℚ) - j + ((N : ℚ) + 1 / 2)) ≤
      ((j : ℚ) + 1) * |(j : ℚ) + 1 - ((N : ℚ) + 1 / 2)| := by
    have hN : (0 : ℚ) ≤ N := Nat.cast_nonneg N
    have hj0 : (0 : ℚ) ≤ j := Nat.cast_nonneg j
    have hi0 : (0 : ℚ) ≤ i := Nat.cast_nonneg i
    have h2 : ((i + N : ℕ) : ℚ) ≤ ((2 * j : ℕ) : ℚ) := by exact_mod_cast (by omega : i + N ≤ 2 * j)
    push_cast at h2
    have hNj' : ((N + 1 : ℕ) : ℚ) ≤ j := by exact_mod_cast (by omega : N + 1 ≤ j)
    push_cast at hNj'
    rw [abs_of_pos (by linarith : (0 : ℚ) < (j : ℚ) + 1 - ((N : ℚ) + 1 / 2))]
    nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (i : ℚ) + 1)
      (by linarith : (0 : ℚ) ≤ 4 * (j : ℚ) + 1 - 2 * i - 2 * N)]
  apply le_of_mul_le_mul_right _ hD
  rw [h]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

lemma p67_left (N i : ℕ) (hi : 2 * N + 1 < i) :
    ∀ k j : ℕ, j + k = (i + 1 + N) / 2 →
      |L ((N : ℚ) + 1 / 2) i j| ≤ |L ((N : ℚ) + 1 / 2) i ((i + 1 + N) / 2)| := by
  intro k
  induction k with
  | zero => intro j hj; rw [← hj]; simp
  | succ k ih =>
    intro j hj
    exact le_trans (p67_up N i j hi (by omega)) (ih (j + 1) (by omega))

lemma p67_right (N i : ℕ) (hi : 2 * N + 1 < i) :
    ∀ k : ℕ, (i + 1 + N) / 2 + k ≤ i →
      |L ((N : ℚ) + 1 / 2) i ((i + 1 + N) / 2 + k)| ≤ |L ((N : ℚ) + 1 / 2) i ((i + 1 + N) / 2)| := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    exact le_trans (p67_down N i ((i + 1 + N) / 2 + k) (by omega) (by omega)) (ih (by omega))

end Arxiv220709757Corrected

open OMA.S_arxiv_2207_09757 Arxiv220709757Corrected in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_09757.main := by
  intro N i hi j hj
  rcases le_or_gt j ((i + 1 + N) / 2) with h | h
  · exact p67_left N i hi ((i + 1 + N) / 2 - j) j (by omega)
  · have := p67_right N i hi (j - (i + 1 + N) / 2) (by omega)
    rwa [show (i + 1 + N) / 2 + (j - (i + 1 + N) / 2) = j by omega] at this
