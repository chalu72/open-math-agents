import OMAStatements.S_oeis_a114646

import Mathlib

/-!
# OEIS A114646 (trace of M(n)^(-4), M = min(i, j)): g.f. and recurrence for n ≥ 4

The inverse of `M n` is the tridiagonal matrix `Tm n` with diagonal 2, ..., 2, 1 and off-diagonal
entries -1 (`M_mul_T`, via `tri_sum`). The entries of its square are `u n i j` (`TT_entry`), so
`a n = S n = ∑ i j, u n i j * u n j i` (`a_eq`). Removing the first row and column (`peel`) and
using `u (n + 1) (i + 1) (j + 1) = u n i j` except at `i = j = 0` (`u_shift`) gives
`S (m + 3) = S (m + 2) + 70` (`S_succ`), hence `a n = 70 n - 93` for `n ≥ 2`, with `a 0 = 0` and
`a 1 = 1`. The generating function and the recurrence for `n ≥ 4` follow.
-/

namespace A114646Corrected
open OMA.S_oeis_a114646 PowerSeries

open Finset

/-- The diagonal of the inverse of `M n`: 2, except for the last entry, which is 1. -/
def dg (n j : ℕ) : ℚ := if j + 1 = n then 1 else 2

/-- The entries of the inverse of `M n` (a tridiagonal matrix), with natural indices. -/
def t (n i j : ℕ) : ℚ := if i = j then dg n j else if i + 1 = j ∨ j + 1 = i then -1 else 0

/-- The inverse of `M n`. -/
def Tm (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => t n i j

/-- The entries of the square of the inverse. -/
def u (n i j : ℕ) : ℚ :=
  dg n j * t n i j - (if 1 ≤ j then t n i (j - 1) else 0) - (if j + 1 < n then t n i (j + 1) else 0)

def S (n : ℕ) : ℚ := ∑ i ∈ range n, ∑ j ∈ range n, u n i j * u n j i

/-- Multiplying a row vector by column `j` of the tridiagonal matrix. -/
lemma tri_sum (g : ℕ → ℚ) (n j : ℕ) (hj : j < n) :
    ∑ l ∈ range n, g l * t n l j =
      dg n j * g j - (if 1 ≤ j then g (j - 1) else 0) - (if j + 1 < n then g (j + 1) else 0) := by
  have ht : ∀ l, g l * t n l j = (if l = j then g l * dg n j else 0) +
      (if l + 1 = j then -g l else 0) + (if l = j + 1 then -g l else 0) := by
    intro l
    unfold t
    split_ifs <;> first | omega | ring
  have s1 : ∑ l ∈ range n, (if l = j then g l * dg n j else 0) = g j * dg n j := by
    rw [sum_ite_eq', if_pos (mem_range.mpr hj)]
  have s3 : ∑ l ∈ range n, (if l = j + 1 then -g l else 0) =
      if j + 1 < n then -g (j + 1) else 0 := by
    rw [sum_ite_eq']
    simp only [mem_range]
  have s2 : ∑ l ∈ range n, (if l + 1 = j then -g l else 0) = if 1 ≤ j then -g (j - 1) else 0 := by
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · simp
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_right_cancel_iff]
      rw [sum_ite_eq', if_pos (mem_range.mpr (by omega)), if_pos (by omega)]
      simp
  simp only [ht, sum_add_distrib]
  rw [s1, s2, s3]
  split_ifs <;> ring

lemma MT_entry (n i k : ℕ) (hi : i < n) (hk : k < n) :
    ∑ l ∈ range n, ((min (i + 1) (l + 1) : ℕ) : ℚ) * t n l k = if i = k then 1 else 0 := by
  have key := tri_sum (fun l => ((min (i + 1) (l + 1) : ℕ) : ℚ)) n k hk
  beta_reduce at key
  rw [key]
  unfold dg
  rcases lt_trichotomy i k with h | h | h
  · have e1 : min (i + 1) (k + 1) = i + 1 := min_eq_left (by omega)
    have e2 : min (i + 1) (k - 1 + 1) = i + 1 := min_eq_left (by omega)
    have e3 : min (i + 1) (k + 1 + 1) = i + 1 := min_eq_left (by omega)
    have c1 : ¬ i = k := by omega
    have c2 : 1 ≤ k := by omega
    simp only [e1, e2, e3, if_neg c1, if_pos c2]
    split_ifs <;> first | omega | (push_cast; ring)
  · subst h
    have e1 : min (i + 1) (i + 1) = i + 1 := min_self _
    have e3 : min (i + 1) (i + 1 + 1) = i + 1 := min_eq_left (by omega)
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have c2 : ¬ 1 ≤ 0 := by omega
      simp only [if_neg c2]
      split_ifs <;> first | omega | norm_num
    · have e2 : min (i + 1) (i - 1 + 1) = i := by
        rw [Nat.sub_add_cancel hpos]
        exact min_eq_right (by omega)
      have c2 : 1 ≤ i := hpos
      simp only [e1, e2, e3, if_pos c2]
      split_ifs <;> first | omega | (push_cast; ring)
  · have e1 : min (i + 1) (k + 1) = k + 1 := min_eq_right (by omega)
    have e3 : min (i + 1) (k + 1 + 1) = k + 1 + 1 := min_eq_right (by omega)
    have c1 : ¬ i = k := by omega
    have c3 : k + 1 < n := by omega
    have c4 : ¬ k + 1 = n := by omega
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · have c2 : ¬ 1 ≤ 0 := by omega
      simp only [e1, e3, if_neg c1, if_pos c3, if_neg c4, if_neg c2]
      norm_num
    · have e2 : min (i + 1) (k - 1 + 1) = k := by
        rw [Nat.sub_add_cancel hpos]
        exact min_eq_right (by omega)
      have c2 : 1 ≤ k := hpos
      simp only [e1, e2, e3, if_neg c1, if_pos c3, if_neg c4, if_pos c2]
      push_cast
      ring

lemma M_mul_T (n : ℕ) : M n * Tm n = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h := MT_entry n i k i.isLt k.isLt
  rw [← Fin.sum_univ_eq_sum_range (fun l => ((min (i.val + 1) (l + 1) : ℕ) : ℚ) * t n l k) n] at h
  simp only [M, Tm, Matrix.of_apply]
  rw [h]
  simp only [Fin.ext_iff]

lemma TT_entry (n : ℕ) (i j : Fin n) : ∑ l : Fin n, Tm n i l * Tm n l j = u n i j := by
  simp only [Tm, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun l => t n i l * t n l j) n,
    tri_sum (fun l => t n i l) n j j.isLt]
  rfl

lemma a_eq (n : ℕ) : a n = S n := by
  unfold a S
  rw [Matrix.inv_eq_right_inv (M_mul_T n), show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two,
    Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, u n i j * u n j i) n]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range (fun j => u n i j * u n j i) n]
  apply Finset.sum_congr rfl
  intro j _
  rw [TT_entry, TT_entry]

lemma t_self (n j : ℕ) : t n j j = dg n j := by
  unfold t
  rw [if_pos rfl]

lemma t_up (n i : ℕ) : t n i (i + 1) = -1 := by
  unfold t
  rw [if_neg (by omega), if_pos (Or.inl rfl)]

lemma t_down (n i : ℕ) : t n (i + 1) i = -1 := by
  unfold t
  rw [if_neg (by omega), if_pos (Or.inr rfl)]

lemma t_far (n i j : ℕ) (h : i + 2 ≤ j ∨ j + 2 ≤ i) : t n i j = 0 := by
  unfold t
  rw [if_neg (by omega), if_neg (by omega)]

lemma dg_two (n j : ℕ) (h : j + 1 ≠ n) : dg n j = 2 := if_neg h

lemma dg_shift (n j : ℕ) : dg (n + 1) (j + 1) = dg n j := by
  unfold dg
  simp only [Nat.add_right_cancel_iff]

lemma t_shift (n i j : ℕ) : t (n + 1) (i + 1) (j + 1) = t n i j := by
  unfold t
  rw [dg_shift]
  simp only [Nat.add_right_cancel_iff]

lemma t_succ_zero (n i : ℕ) : t (n + 1) (i + 1) 0 = if i = 0 then -1 else 0 := by
  unfold t
  rw [if_neg (by omega)]
  by_cases h : i = 0
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

lemma u_shift (n i j : ℕ) :
    u (n + 1) (i + 1) (j + 1) = u n i j + (if i = 0 ∧ j = 0 then 1 else 0) := by
  unfold u
  rw [dg_shift, t_shift, if_pos (by omega), Nat.add_sub_cancel, t_shift]
  have e : (j + 1 + 1 < n + 1) ↔ (j + 1 < n) := by omega
  simp only [e]
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · rw [t_succ_zero, if_neg (show ¬ 1 ≤ 0 by omega)]
    by_cases h : i = 0
    · rw [if_pos h, if_pos (show i = 0 ∧ 0 = 0 from ⟨h, rfl⟩)]
      ring
    · rw [if_neg h, if_neg (show ¬ (i = 0 ∧ 0 = 0) from fun hh => h hh.1)]
      ring
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [t_shift, if_pos (show 1 ≤ k + 1 by omega), Nat.add_sub_cancel,
      if_neg (show ¬ (i = 0 ∧ k + 1 = 0) by omega)]
    ring

lemma u00 (n : ℕ) (hn : 2 ≤ n) : u n 0 0 = 5 := by
  unfold u
  rw [t_self, dg_two n 0 (by omega), if_neg (by omega), if_pos (by omega), t_up]
  norm_num

lemma u01 (m : ℕ) : u (m + 3) 0 1 = -4 := by
  unfold u
  have h1 : t (m + 3) 0 1 = -1 := t_up (m + 3) 0
  have h0 : t (m + 3) 0 (1 - 1) = dg (m + 3) 0 := t_self (m + 3) 0
  have h2 : t (m + 3) 0 (1 + 1) = 0 := t_far _ _ _ (by omega)
  rw [h1, h0, h2, dg_two _ 1 (by omega), dg_two _ 0 (by omega), if_pos le_rfl]
  split_ifs <;> norm_num

lemma u10 (m : ℕ) : u (m + 3) 1 0 = -4 := by
  unfold u
  have h1 : t (m + 3) 1 0 = -1 := t_down (m + 3) 0
  have h2 : t (m + 3) 1 (0 + 1) = dg (m + 3) 1 := t_self (m + 3) 1
  rw [h1, h2, dg_two _ 1 (by omega), dg_two _ 0 (by omega), if_neg (by omega), if_pos (by omega)]
  norm_num

lemma u02 (m : ℕ) : u (m + 3) 0 2 = 1 := by
  unfold u
  have h1 : t (m + 3) 0 2 = 0 := t_far _ _ _ (by omega)
  have h0 : t (m + 3) 0 (2 - 1) = -1 := t_up (m + 3) 0
  have h2 : t (m + 3) 0 (2 + 1) = 0 := t_far _ _ _ (by omega)
  rw [h1, h0, h2, if_pos (by omega)]
  split_ifs <;> norm_num

lemma u20 (m : ℕ) : u (m + 3) 2 0 = 1 := by
  unfold u
  have h1 : t (m + 3) 2 0 = 0 := t_far _ _ _ (by omega)
  have h2 : t (m + 3) 2 (0 + 1) = -1 := t_down (m + 3) 1
  rw [h1, h2, if_neg (by omega), if_pos (by omega)]
  norm_num

lemma u_row_far (n j : ℕ) : u n 0 (j + 2 + 1) = 0 := by
  unfold u
  rw [t_far n 0 (j + 2 + 1) (by omega), t_far n 0 (j + 2 + 1 - 1) (by omega),
    t_far n 0 (j + 2 + 1 + 1) (by omega)]
  split_ifs <;> ring

lemma u_col_far (n i : ℕ) : u n (i + 2 + 1) 0 = 0 := by
  unfold u
  rw [t_far n (i + 2 + 1) 0 (by omega), t_far n (i + 2 + 1) (0 + 1) (by omega),
    if_neg (by omega)]
  split_ifs <;> ring

lemma sum_first_two (f : ℕ → ℚ) (m : ℕ) (h : ∀ i, f (i + 2) = 0) :
    ∑ i ∈ range (m + 2), f i = f 0 + f 1 := by
  induction m with
  | zero => simp [sum_range_succ]
  | succ m ih => rw [sum_range_succ, ih, h m, add_zero]

lemma peel (w : ℕ → ℕ → ℚ) (n : ℕ) :
    ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), w i j =
      ∑ i ∈ range n, ∑ j ∈ range n, w (i + 1) (j + 1) + ∑ i ∈ range n, w (i + 1) 0 +
        ∑ j ∈ range n, w 0 (j + 1) + w 0 0 := by
  have h : ∀ i, ∑ j ∈ range (n + 1), w i j = ∑ j ∈ range n, w i (j + 1) + w i 0 :=
    fun i => sum_range_succ' _ _
  rw [sum_range_succ']
  simp only [h]
  rw [sum_add_distrib]
  ring

lemma S_succ (m : ℕ) : S (m + 3) = S (m + 2) + 70 := by
  unfold S
  rw [peel (fun i j => u (m + 3) i j * u (m + 3) j i) (m + 2)]
  have hpt : ∀ i j, u (m + 3) (i + 1) (j + 1) * u (m + 3) (j + 1) (i + 1) =
      u (m + 2) i j * u (m + 2) j i + (if i = 0 ∧ j = 0 then 11 else 0) := by
    intro i j
    rw [u_shift (m + 2) i j, u_shift (m + 2) j i]
    by_cases h : i = 0 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := h
      rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, u00 (m + 2) (by omega)]
      norm_num
    · rw [if_neg h, if_neg (fun hh => h ⟨hh.2, hh.1⟩), if_neg h]
      ring
  have hI : ∑ i ∈ range (m + 2), ∑ j ∈ range (m + 2), (if i = 0 ∧ j = 0 then (11 : ℚ) else 0) =
      11 := by
    rw [sum_eq_single 0, sum_eq_single 0]
    · simp
    · intro j _ hj
      rw [if_neg (fun hh => hj hh.2)]
    · intro h
      exact absurd (mem_range.mpr (by omega)) h
    · intro i _ hi
      apply sum_eq_zero
      intro j _
      rw [if_neg (fun hh => hi hh.1)]
    · intro h
      exact absurd (mem_range.mpr (by omega)) h
  have hA : ∑ i ∈ range (m + 2), ∑ j ∈ range (m + 2),
      u (m + 3) (i + 1) (j + 1) * u (m + 3) (j + 1) (i + 1) =
      ∑ i ∈ range (m + 2), ∑ j ∈ range (m + 2), u (m + 2) i j * u (m + 2) j i + 11 := by
    simp only [hpt, sum_add_distrib]
    rw [hI]
  have hB : ∑ i ∈ range (m + 2), u (m + 3) (i + 1) 0 * u (m + 3) 0 (i + 1) = 17 := by
    rw [sum_first_two (fun i => u (m + 3) (i + 1) 0 * u (m + 3) 0 (i + 1)) m
      (fun i => by rw [u_col_far, zero_mul])]
    show u (m + 3) 1 0 * u (m + 3) 0 1 + u (m + 3) 2 0 * u (m + 3) 0 2 = 17
    rw [u10, u01, u20, u02]
    norm_num
  have hC : ∑ j ∈ range (m + 2), u (m + 3) 0 (j + 1) * u (m + 3) (j + 1) 0 = 17 := by
    rw [sum_first_two (fun j => u (m + 3) 0 (j + 1) * u (m + 3) (j + 1) 0) m
      (fun j => by rw [u_row_far, zero_mul])]
    show u (m + 3) 0 1 * u (m + 3) 1 0 + u (m + 3) 0 2 * u (m + 3) 2 0 = 17
    rw [u10, u01, u20, u02]
    norm_num
  rw [hA, hB, hC, u00 (m + 3) (by omega)]
  ring

lemma S0 : S 0 = 0 := by simp [S]
lemma S1 : S 1 = 1 := by norm_num [S, u, t, dg]
lemma S2 : S 2 = 47 := by norm_num [S, sum_range_succ, u, t, dg]

lemma S_closed (m : ℕ) : S (m + 2) = 70 * (m : ℚ) + 47 := by
  induction m with
  | zero => simp [S2]
  | succ m ih =>
    rw [show m + 1 + 2 = m + 3 from rfl, S_succ, ih]
    push_cast
    ring

lemma a0 : a 0 = 0 := by rw [a_eq, S0]
lemma a1 : a 1 = 1 := by rw [a_eq, S1]
lemma a2 : a 2 = 47 := by rw [a_eq, S2]
lemma a3 : a 3 = 117 := by
  rw [a_eq, S_closed 1]
  norm_num

lemma rec_big (m : ℕ) : a (m + 4) = 2 * a (m + 3) - a (m + 2) := by
  rw [a_eq, a_eq, a_eq, S_closed (m + 2), S_closed (m + 1), S_closed m]
  push_cast
  ring

end A114646Corrected

open OMA.S_oeis_a114646 A114646Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a114646.main := by
  refine ⟨?_, a1, a2, ?_⟩
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) ^ 2 : ℚ⟦X⟧) = 1 - C 2 * X ^ 1 + X ^ 2 := by
      rw [← hC 2]
      ring
    have h2 : (X * (1 + 45 * X + 24 * X ^ 2) : ℚ⟦X⟧) = X ^ 1 + C 45 * X ^ 2 + C 24 * X ^ 3 := by
      rw [← hC 45, ← hC 24]
      ring
    rw [h1, h2, mul_add, mul_sub, mul_one, mul_left_comm (mk a) (C 2) (X ^ 1)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_X_pow, coeff_mk]
    rcases Nat.lt_or_ge n 4 with h | h
    · interval_cases n <;> simp [a0, a1, a2, a3] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have e1 : m + 4 - 1 = m + 3 := by omega
      have e2 : m + 4 - 2 = m + 2 := by omega
      simp only [e1, e2]
      rw [rec_big m]
      simp
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have e1 : m + 4 - 1 = m + 3 := by omega
    have e2 : m + 4 - 2 = m + 2 := by omega
    rw [e1, e2]
    exact rec_big m

