import OMAStatements.S_oeis_a330700

import Mathlib

/-!
# OEIS A330700: |e2(M(n))| = a(n - 1) for n > 1

The sum of principal 2 × 2 minors is turned into a double sum over `range n` (`e2_eq`). Passing from
`n` to `n + 1` adds the minors that involve the last index (`S_succ`); for the last index `m + 3`
(1-based) they are `-(m + 1)^2` and `-4 (m + 1)^2` for the first two rows and `-4 (m - k)^2` for
row `k + 3` (`T_eq`). Summing squares gives `6 e2(M(m + 2)) = -m (m + 1) (2 m^2 + 8 m + 5)`
(`S_closed`), which is `-6 a(m + 1)`.
-/

namespace A330700Corrected
open OMA.S_oeis_a330700

open Finset

/-- The entries of `M`, as a function of natural indices. -/
def mm (i j : ℕ) : ℤ :=
  if i + 1 < 3 ∨ j + 1 < 3 then ((i : ℤ) + 1) * ((j : ℤ) + 1)
  else 2 * (((i : ℤ) + 1) + ((j : ℤ) + 1)) - 4

def S (n : ℕ) : ℤ :=
  ∑ i ∈ range n, ∑ j ∈ range n, if i < j then mm i i * mm j j - mm i j * mm j i else 0

lemma e2_eq (n : ℕ) : e2 (M n) = S n := by
  unfold e2 S
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => ∑ j ∈ range n, if i < j then mm i i * mm j j - mm i j * mm j i else 0) n]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range
    (fun j => if i.val < j then mm i i * mm j j - mm i j * mm j i else 0) n]
  apply Finset.sum_congr rfl
  intro j _
  simp only [M, Matrix.of_apply, mm, Fin.lt_def]

lemma S_succ (n : ℕ) :
    S (n + 1) = S n + ∑ i ∈ range n, (mm i i * mm n n - mm i n * mm n i) := by
  unfold S
  rw [Finset.sum_range_succ]
  have h0 : ∑ j ∈ range (n + 1), (if n < j then mm n n * mm j j - mm n j * mm j n else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have := Finset.mem_range.mp hj
    rw [if_neg (by omega)]
  rw [h0, add_zero, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_range_succ, if_pos (Finset.mem_range.mp hi)]

lemma mm_big (i j : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j) :
    mm i j = 2 * (((i : ℤ) + 1) + ((j : ℤ) + 1)) - 4 := by
  unfold mm
  rw [if_neg (by omega)]

lemma mm_left (i j : ℕ) (hi : i < 2) : mm i j = ((i : ℤ) + 1) * ((j : ℤ) + 1) := by
  unfold mm
  rw [if_pos (by omega)]

lemma mm_right (i j : ℕ) (hj : j < 2) : mm i j = ((i : ℤ) + 1) * ((j : ℤ) + 1) := by
  unfold mm
  rw [if_pos (by omega)]

lemma Qsum (m : ℕ) : 6 * ∑ k ∈ range m, ((k : ℤ) + 1) ^ 2 = (m : ℤ) * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

lemma Qrefl (m : ℕ) : ∑ k ∈ range m, ((m : ℤ) - k) ^ 2 = ∑ k ∈ range m, ((k : ℤ) + 1) ^ 2 := by
  rw [← Finset.sum_range_reflect (fun k => ((k : ℤ) + 1) ^ 2) m]
  apply Finset.sum_congr rfl
  intro k hk
  have h := Finset.mem_range.mp hk
  have e : ((m - 1 - k : ℕ) : ℤ) = (m : ℤ) - 1 - k := by omega
  rw [e]
  ring

/-- The principal 2 × 2 minors that involve the last index `m + 2`. -/
lemma T_eq (m : ℕ) :
    ∑ i ∈ range (m + 2), (mm i i * mm (m + 2) (m + 2) - mm i (m + 2) * mm (m + 2) i) =
      -5 * ((m : ℤ) + 1) ^ 2 - 4 * ∑ k ∈ range m, ((m : ℤ) - k) ^ 2 := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hk : ∀ k ∈ range m, (mm (k + 1 + 1) (k + 1 + 1) * mm (m + 2) (m + 2) -
      mm (k + 1 + 1) (m + 2) * mm (m + 2) (k + 1 + 1)) = -4 * ((m : ℤ) - k) ^ 2 := by
    intro k _
    rw [mm_big _ _ (by omega) (by omega), mm_big _ _ (by omega) (by omega),
      mm_big _ _ (by omega) (by omega), mm_big _ _ (by omega) (by omega)]
    push_cast
    ring
  rw [Finset.sum_congr rfl hk, ← Finset.mul_sum, mm_left 0 0 (by omega),
    mm_big (m + 2) (m + 2) (by omega) (by omega), mm_left 0 (m + 2) (by omega),
    mm_right (m + 2) 0 (by omega), mm_left (0 + 1) (0 + 1) (by omega),
    mm_left (0 + 1) (m + 2) (by omega), mm_right (m + 2) (0 + 1) (by omega)]
  push_cast
  ring

lemma S_closed (m : ℕ) :
    6 * S (m + 2) = -((m : ℤ) * (m + 1) * (2 * (m : ℤ) ^ 2 + 8 * m + 5)) := by
  induction m with
  | zero =>
    have h : S 2 = 0 := by decide
    rw [h]
    simp
  | succ m ih =>
    have e : m + 1 + 2 = (m + 2) + 1 := by ring
    rw [e, S_succ, T_eq, Qrefl, mul_add, ih]
    have hq := Qsum m
    push_cast
    linear_combination (-4 : ℤ) * hq

end A330700Corrected

open OMA.S_oeis_a330700 A330700Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a330700.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e : m + 2 - 1 = m + 1 := by omega
  rw [e, e2_eq]
  have h := S_closed m
  have hpos : (0 : ℤ) ≤ (m : ℤ) * (m + 1) * (2 * (m : ℤ) ^ 2 + 8 * m + 5) := by positivity
  have hS : S (m + 2) ≤ 0 := by linarith
  rw [abs_of_nonpos hS]
  unfold a
  have hN : (((m + 1 : ℕ) : ℤ) - 1) * ((m + 1 : ℕ) : ℤ) *
      (2 * ((m + 1 : ℕ) : ℤ) ^ 2 + 4 * ((m + 1 : ℕ) : ℤ) - 1) = 6 * (-S (m + 2)) := by
    push_cast
    linear_combination h
  rw [hN, Int.mul_ediv_cancel_left _ (by norm_num)]

