import OMAStatements.S_oeis_a266839

import Mathlib

/-!
# OEIS A266839 (Rule 67, rows read in base 2): recurrence, g.f. and the two closed forms

`R n` is row `n` of Rule 67 on the whole line; the list `row n` is the list of its cells
`-n, ..., n` (`row_eq`, via `scan_nat` and `cone`), so `a n` is the sum of `2 ^ (2 n - i)` over
the ON cells (`a_sum`). Rows 1 to 3 are computed directly; from row 4 on the rows alternate
between two shapes that move one cell to the left every two rows (`rows`): row `2j + 4` is ON
exactly at `-j-2, -j, -j+1, -j+2`, and row `2j + 5` is ON except at
`-j-2, -j-1, -j, -j+1, -j+3`. Hence `a (2j + 4) = 92 * 8 ^ j` and
`a (2j + 5) = 2 ^ (4j + 11) - 244 * 8 ^ j - 1`, and `a 0, ..., a 3 = 1, 4, 10, 97`.
-/

namespace A266839Corrected
open OMA.S_oeis_a266839 PowerSeries

/-- Row `n` of Rule 67 on the whole line, started from a single ON cell at position 0. -/
def R : ℕ → ℤ → Bool
  | 0, i => decide (i = 0)
  | n + 1, i => update (R n (i - 1)) (R n i) (R n (i + 1))

/-- Row 0: only the cell 0 is ON. -/
def s0 (y : ℤ) : Bool := decide (y = 0)
/-- Row 1: all cells ON except 0, 1. -/
def s1 (y : ℤ) : Bool := decide (y ≠ 0 ∧ y ≠ 1)
/-- Row 2: ON exactly at -1, 1. -/
def s2 (y : ℤ) : Bool := decide (y = -1 ∨ y = 1)
/-- Row 3: all cells ON except -1, 0, 1, 2. -/
def s3 (y : ℤ) : Bool := decide (y ≠ -1 ∧ y ≠ 0 ∧ y ≠ 1 ∧ y ≠ 2)
/-- Even rows `2j`, `j ≥ 2`, in the coordinate `y = x + j`: ON exactly at 0, 2, 3, 4. -/
def sE (y : ℤ) : Bool := decide (y = 0 ∨ y = 2 ∨ y = 3 ∨ y = 4)
/-- Odd rows `2j + 1`, `j ≥ 2`, in the coordinate `y = x + j`: all cells ON except 0, 1, 2, 3, 5. -/
def sO (y : ℤ) : Bool := decide (y ≠ 0 ∧ y ≠ 1 ∧ y ≠ 2 ∧ y ≠ 3 ∧ y ≠ 5)

lemma step01 (y : ℤ) : update (s0 (y - 1)) (s0 y) (s0 (y + 1)) = s1 y := by
  rcases (by omega : (y ≤ -9 ∨ 11 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 10)) with h | ⟨h1, h2⟩
  · rw [show s0 (y - 1) = false from decide_eq_false (by omega),
      show s0 y = false from decide_eq_false (by omega),
      show s0 (y + 1) = false from decide_eq_false (by omega),
      show s1 y = true from decide_eq_true (by omega)]
    decide
  · interval_cases y <;> decide

lemma step12 (y : ℤ) : update (s1 (y - 1)) (s1 y) (s1 (y + 1)) = s2 y := by
  rcases (by omega : (y ≤ -9 ∨ 11 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 10)) with h | ⟨h1, h2⟩
  · rw [show s1 (y - 1) = true from decide_eq_true (by omega),
      show s1 y = true from decide_eq_true (by omega),
      show s1 (y + 1) = true from decide_eq_true (by omega),
      show s2 y = false from decide_eq_false (by omega)]
    decide
  · interval_cases y <;> decide

lemma step23 (y : ℤ) : update (s2 (y - 1)) (s2 y) (s2 (y + 1)) = s3 y := by
  rcases (by omega : (y ≤ -9 ∨ 11 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 10)) with h | ⟨h1, h2⟩
  · rw [show s2 (y - 1) = false from decide_eq_false (by omega),
      show s2 y = false from decide_eq_false (by omega),
      show s2 (y + 1) = false from decide_eq_false (by omega),
      show s3 y = true from decide_eq_true (by omega)]
    decide
  · interval_cases y <;> decide

lemma step3E (y : ℤ) : update (s3 (y - 1)) (s3 y) (s3 (y + 1)) = sE (y + 2) := by
  rcases (by omega : (y ≤ -9 ∨ 11 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 10)) with h | ⟨h1, h2⟩
  · rw [show s3 (y - 1) = true from decide_eq_true (by omega),
      show s3 y = true from decide_eq_true (by omega),
      show s3 (y + 1) = true from decide_eq_true (by omega),
      show sE (y + 2) = false from decide_eq_false (by omega)]
    decide
  · interval_cases y <;> decide

lemma stepEO (y : ℤ) : update (sE (y - 1)) (sE y) (sE (y + 1)) = sO y := by
  rcases (by omega : (y ≤ -9 ∨ 11 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 10)) with h | ⟨h1, h2⟩
  · rw [show sE (y - 1) = false from decide_eq_false (by omega),
      show sE y = false from decide_eq_false (by omega),
      show sE (y + 1) = false from decide_eq_false (by omega),
      show sO y = true from decide_eq_true (by omega)]
    decide
  · interval_cases y <;> decide

lemma stepOE (y : ℤ) : update (sO (y - 1)) (sO y) (sO (y + 1)) = sE (y + 1) := by
  rcases (by omega : (y ≤ -9 ∨ 11 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 10)) with h | ⟨h1, h2⟩
  · rw [show sO (y - 1) = true from decide_eq_true (by omega),
      show sO y = true from decide_eq_true (by omega),
      show sO (y + 1) = true from decide_eq_true (by omega),
      show sE (y + 1) = false from decide_eq_false (by omega)]
    decide
  · interval_cases y <;> decide

lemma R_succ (n : ℕ) (x : ℤ) :
    R (n + 1) x = update (R n (x - 1)) (R n x) (R n (x + 1)) := rfl

lemma R0 : R 0 = s0 := rfl

lemma R1 : R 1 = s1 := by
  funext x
  rw [R_succ, R0]
  exact step01 x

lemma R2 : R 2 = s2 := by
  funext x
  rw [R_succ, R1]
  exact step12 x

lemma R3 : R 3 = s3 := by
  funext x
  rw [R_succ, R2]
  exact step23 x

/-- From row 4 on the rows alternate between two shapes that move one cell to the left every two
rows. -/
lemma rows (j : ℕ) : (∀ x : ℤ, R (2 * j + 4) x = sE (x + j + 2)) ∧
    (∀ x : ℤ, R (2 * j + 5) x = sO (x + j + 2)) := by
  induction j with
  | zero =>
    have h4 : ∀ x : ℤ, R (2 * 0 + 4) x = sE (x + ((0 : ℕ) : ℤ) + 2) := by
      intro x
      show R (3 + 1) x = _
      rw [R_succ, R3]
      have e : x + ((0 : ℕ) : ℤ) + 2 = x + 2 := by simp
      rw [e]
      exact step3E x
    refine ⟨h4, ?_⟩
    intro x
    show R (2 * 0 + 4 + 1) x = _
    rw [R_succ, h4, h4, h4]
    have e1 : x - 1 + ((0 : ℕ) : ℤ) + 2 = (x + 2) - 1 := by simp; ring
    have e2 : x + ((0 : ℕ) : ℤ) + 2 = x + 2 := by simp
    have e3 : x + 1 + ((0 : ℕ) : ℤ) + 2 = (x + 2) + 1 := by simp; ring
    rw [e1, e2, e3]
    exact stepEO (x + 2)
  | succ j ih =>
    have hE : ∀ x : ℤ, R (2 * (j + 1) + 4) x = sE (x + ((j + 1 : ℕ) : ℤ) + 2) := by
      intro x
      have e : 2 * (j + 1) + 4 = (2 * j + 5) + 1 := by ring
      rw [e, R_succ, ih.2, ih.2, ih.2]
      have e1 : x - 1 + (j : ℤ) + 2 = (x + j + 2) - 1 := by ring
      have e3 : x + 1 + (j : ℤ) + 2 = (x + j + 2) + 1 := by ring
      have e4 : x + ((j + 1 : ℕ) : ℤ) + 2 = (x + j + 2) + 1 := by push_cast; ring
      rw [e1, e3, e4]
      exact stepOE (x + j + 2)
    refine ⟨hE, ?_⟩
    intro x
    have e : 2 * (j + 1) + 5 = (2 * (j + 1) + 4) + 1 := by ring
    rw [e, R_succ, hE, hE, hE]
    have e1 : x - 1 + ((j + 1 : ℕ) : ℤ) + 2 = (x + ((j + 1 : ℕ) : ℤ) + 2) - 1 := by ring
    have e3 : x + 1 + ((j + 1 : ℕ) : ℤ) + 2 = (x + ((j + 1 : ℕ) : ℤ) + 2) + 1 := by ring
    rw [e1, e3]
    exact stepEO _

/-- Outside the light cone the cells have the background value. -/
lemma cone (n : ℕ) : ∀ x : ℤ, (x < -(n : ℤ) ∨ (n : ℤ) < x) → R n x = background n := by
  induction n with
  | zero =>
    intro x hx
    show decide (x = 0) = false
    exact decide_eq_false (by omega)
  | succ n ih =>
    intro x hx
    rw [R_succ, ih (x - 1) (by omega), ih x (by omega), ih (x + 1) (by omega)]
    rfl

lemma scan_nat (g : ℕ → Bool) : ∀ (m k : ℕ),
    scan (g k) (g (k + 1)) ((List.range m).map (fun i => g (k + 2 + i))) =
      (List.range m).map (fun i => update (g (k + i)) (g (k + i + 1)) (g (k + i + 2))) := by
  intro m
  induction m with
  | zero => intro k; rfl
  | succ m ih =>
    intro k
    have h := ih (k + 1)
    have e1 : (List.range (m + 1)).map (fun i => g (k + 2 + i)) =
        g (k + 2) :: (List.range m).map (fun i => g (k + 1 + 2 + i)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      show g (k + 2 + (i + 1)) = g (k + 1 + 2 + i)
      congr 1
      omega
    have e2 : (List.range (m + 1)).map
        (fun i => update (g (k + i)) (g (k + i + 1)) (g (k + i + 2))) =
        update (g k) (g (k + 1)) (g (k + 2)) :: (List.range m).map
          (fun i => update (g (k + 1 + i)) (g (k + 1 + i + 1)) (g (k + 1 + i + 2))) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      show update (g (k + (i + 1))) (g (k + (i + 1) + 1)) (g (k + (i + 1) + 2)) = _
      have a1 : k + (i + 1) = k + 1 + i := by omega
      rw [a1]
    rw [e1, e2]
    show update (g k) (g (k + 1)) (g (k + 2)) ::
      scan (g (k + 1)) (g (k + 1 + 1)) ((List.range m).map (fun i => g (k + 1 + 2 + i))) = _
    rw [h]

/-- The list of row `n`: the cells `-n, ..., n` of `R n`. -/
def L (n : ℕ) : List Bool := (List.range (2 * n + 1)).map (fun i : ℕ => R n ((i : ℤ) - n))

lemma row_eq (n : ℕ) : row n = L n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hr : row (n + 1) =
        scan (background n) (background n) (L n ++ [background n, background n]) := by
      rw [row, ih]
    rw [hr]
    let g : ℕ → Bool := fun i => R n ((i : ℤ) - n - 2)
    have g0 : g 0 = background n := cone n _ (by left; push_cast; omega)
    have g1 : g (0 + 1) = background n := cone n _ (by left; push_cast; omega)
    have hin : L n ++ [background n, background n] =
        (List.range (2 * n + 1 + 1 + 1)).map (fun i => g (0 + 2 + i)) := by
      rw [List.range_succ, List.range_succ, List.map_append, List.map_append]
      have t1 : (List.range (2 * n + 1)).map (fun i => g (0 + 2 + i)) = L n := by
        unfold L
        apply List.map_congr_left
        intro i _
        show R n (((0 + 2 + i : ℕ) : ℤ) - n - 2) = R n ((i : ℤ) - n)
        congr 1
        push_cast
        ring
      have t2 : g (0 + 2 + (2 * n + 1)) = background n :=
        cone n _ (by right; push_cast; omega)
      have t3 : g (0 + 2 + (2 * n + 1 + 1)) = background n :=
        cone n _ (by right; push_cast; omega)
      rw [t1]
      simp only [List.map_cons, List.map_nil, t2, t3, List.append_assoc, List.cons_append,
        List.nil_append]
    have hsw := scan_nat g (2 * n + 1 + 1 + 1) 0
    rw [g0, g1] at hsw
    rw [hin, hsw]
    unfold L
    have e : 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 := by ring
    rw [e]
    apply List.map_congr_left
    intro i _
    show update (R n (((0 + i : ℕ) : ℤ) - n - 2)) (R n (((0 + i + 1 : ℕ) : ℤ) - n - 2))
      (R n (((0 + i + 2 : ℕ) : ℤ) - n - 2)) = R (n + 1) ((i : ℤ) - ((n + 1 : ℕ) : ℤ))
    rw [R_succ]
    have a1 : (((0 + i : ℕ) : ℤ) - n - 2) = (i : ℤ) - ((n + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
    have a2 : (((0 + i + 1 : ℕ) : ℤ) - n - 2) = (i : ℤ) - ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    have a3 : (((0 + i + 2 : ℕ) : ℤ) - n - 2) = (i : ℤ) - ((n + 1 : ℕ) : ℤ) + 1 := by
      push_cast; ring
    rw [a1, a2, a3]

/-- Reading a list of digits, most significant first. -/
lemma ofDigits_rev (g : ℕ → ℕ) (m : ℕ) :
    Nat.ofDigits 2 (((List.range m).map g).reverse) =
      ∑ i ∈ Finset.range m, g i * 2 ^ (m - 1 - i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.reverse_append, List.map_cons, List.map_nil,
      List.reverse_singleton, List.singleton_append, Nat.ofDigits_cons, ih,
      Finset.sum_range_succ, Finset.mul_sum]
    have e : m + 1 - 1 - m = 0 := by omega
    rw [e, pow_zero, mul_one, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    have e2 : m + 1 - 1 - i = (m - 1 - i) + 1 := by omega
    rw [e2, pow_succ]
    ring

lemma a_sum (n : ℕ) : a n = ∑ i ∈ Finset.range (2 * n + 1),
    (if R n ((i : ℤ) - n) = true then 2 ^ (2 * n - i) else 0) := by
  unfold a
  rw [row_eq]
  unfold L
  rw [List.map_map, ofDigits_rev]
  apply Finset.sum_congr rfl
  intro i _
  have e : 2 * n + 1 - 1 - i = 2 * n - i := by omega
  show (R n ((i : ℤ) - n)).toNat * 2 ^ (2 * n + 1 - 1 - i) = _
  rw [e]
  cases R n ((i : ℤ) - n) <;> simp

lemma geo (N : ℕ) : ∑ k ∈ Finset.range N, 2 ^ k + 1 = 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

lemma geo_rev (N : ℕ) : ∑ i ∈ Finset.range (N + 1), 2 ^ (N - i) + 1 = 2 ^ (N + 1) := by
  have h : ∑ i ∈ Finset.range (N + 1), 2 ^ (N - i) = ∑ k ∈ Finset.range (N + 1), 2 ^ k := by
    rw [← Finset.sum_range_reflect (fun k => 2 ^ k) (N + 1)]
    rfl
  rw [h]
  exact geo (N + 1)

lemma eight (j : ℕ) : (8 : ℕ) ^ j = 2 ^ (3 * j) := by
  rw [pow_mul]
  norm_num

/-- Even rows: `a (2 j + 4) = 92 * 8 ^ j`. -/
lemma a_even (j : ℕ) : a (2 * j + 4) = 92 * 8 ^ j := by
  rw [a_sum]
  have e : ∀ i ∈ Finset.range (2 * (2 * j + 4) + 1),
      (if R (2 * j + 4) ((i : ℤ) - ((2 * j + 4 : ℕ) : ℤ)) = true
        then 2 ^ (2 * (2 * j + 4) - i) else 0) =
      (if i ∈ ({j + 2, j + 4, j + 5, j + 6} : Finset ℕ) then 2 ^ (2 * (2 * j + 4) - i) else 0) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [(rows j).1]
    have hc : (sE ((i : ℤ) - ((2 * j + 4 : ℕ) : ℤ) + j + 2) = true) ↔
        i ∈ ({j + 2, j + 4, j + 5, j + 6} : Finset ℕ) := by
      unfold sE
      rw [decide_eq_true_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    simp only [hc]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_mem]
  have hsub : Finset.range (2 * (2 * j + 4) + 1) ∩ ({j + 2, j + 4, j + 5, j + 6} : Finset ℕ) =
      {j + 2, j + 4, j + 5, j + 6} := by
    apply Finset.inter_eq_right.mpr
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]
    omega
  rw [hsub, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_pair (by omega)]
  have x1 : 2 * (2 * j + 4) - (j + 2) = 3 * j + 6 := by omega
  have x2 : 2 * (2 * j + 4) - (j + 4) = 3 * j + 4 := by omega
  have x3 : 2 * (2 * j + 4) - (j + 5) = 3 * j + 3 := by omega
  have x4 : 2 * (2 * j + 4) - (j + 6) = 3 * j + 2 := by omega
  rw [x1, x2, x3, x4, eight]
  ring

/-- Odd rows: `a (2 j + 5) + 244 * 8 ^ j + 1 = 2 ^ (4 j + 11)`. -/
lemma a_odd (j : ℕ) : a (2 * j + 5) + 244 * 8 ^ j + 1 = 2 ^ (4 * j + 11) := by
  rw [a_sum]
  have e : ∀ i ∈ Finset.range (2 * (2 * j + 5) + 1),
      (if R (2 * j + 5) ((i : ℤ) - ((2 * j + 5 : ℕ) : ℤ)) = true
        then 2 ^ (2 * (2 * j + 5) - i) else 0) +
      (if i ∈ ({j + 3, j + 4, j + 5, j + 6, j + 8} : Finset ℕ)
        then 2 ^ (2 * (2 * j + 5) - i) else 0) = 2 ^ (2 * (2 * j + 5) - i) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [(rows j).2]
    have hc : (sO ((i : ℤ) - ((2 * j + 5 : ℕ) : ℤ) + j + 2) = true) ↔
        ¬ i ∈ ({j + 3, j + 4, j + 5, j + 6, j + 8} : Finset ℕ) := by
      unfold sO
      rw [decide_eq_true_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    by_cases hm : i ∈ ({j + 3, j + 4, j + 5, j + 6, j + 8} : Finset ℕ)
    · rw [if_neg (fun hh => (hc.mp hh) hm), if_pos hm, zero_add]
    · rw [if_pos (hc.mpr hm), if_neg hm, add_zero]
  have hsplit : ∑ i ∈ Finset.range (2 * (2 * j + 5) + 1),
      (if R (2 * j + 5) ((i : ℤ) - ((2 * j + 5 : ℕ) : ℤ)) = true
        then 2 ^ (2 * (2 * j + 5) - i) else 0) +
      ∑ i ∈ Finset.range (2 * (2 * j + 5) + 1),
        (if i ∈ ({j + 3, j + 4, j + 5, j + 6, j + 8} : Finset ℕ)
          then 2 ^ (2 * (2 * j + 5) - i) else 0) =
      ∑ i ∈ Finset.range (2 * (2 * j + 5) + 1), 2 ^ (2 * (2 * j + 5) - i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl e
  have hoff : ∑ i ∈ Finset.range (2 * (2 * j + 5) + 1),
      (if i ∈ ({j + 3, j + 4, j + 5, j + 6, j + 8} : Finset ℕ)
        then 2 ^ (2 * (2 * j + 5) - i) else 0) = 244 * 8 ^ j := by
    rw [Finset.sum_ite_mem]
    have hsub : Finset.range (2 * (2 * j + 5) + 1) ∩
        ({j + 3, j + 4, j + 5, j + 6, j + 8} : Finset ℕ) =
        {j + 3, j + 4, j + 5, j + 6, j + 8} := by
      apply Finset.inter_eq_right.mpr
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_range]
      omega
    rw [hsub, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_pair (by omega)]
    have x1 : 2 * (2 * j + 5) - (j + 3) = 3 * j + 7 := by omega
    have x2 : 2 * (2 * j + 5) - (j + 4) = 3 * j + 6 := by omega
    have x3 : 2 * (2 * j + 5) - (j + 5) = 3 * j + 5 := by omega
    have x4 : 2 * (2 * j + 5) - (j + 6) = 3 * j + 4 := by omega
    have x5 : 2 * (2 * j + 5) - (j + 8) = 3 * j + 2 := by omega
    rw [x1, x2, x3, x4, x5, eight]
    ring
  have hall := geo_rev (2 * (2 * j + 5))
  have e11 : 2 * (2 * j + 5) + 1 = 4 * j + 11 := by ring
  rw [hoff] at hsplit
  rw [e11] at hall hsplit ⊢
  omega

lemma a0 : a 0 = 1 := by decide
lemma a1 : a 1 = 4 := by decide
lemma a2 : a 2 = 10 := by decide
lemma a3 : a 3 = 97 := by decide
lemma a4 : a 4 = 92 := by decide
lemma a5 : a 5 = 1803 := by decide
lemma a6 : a 6 = 736 := by decide
lemma a7 : a 7 = 30815 := by decide
lemma a8 : a 8 = 5888 := by decide
lemma a9 : a 9 = 508671 := by decide

lemma a_evenQ (j : ℕ) : (a (2 * j + 4) : ℚ) = 92 * 8 ^ j := by
  rw [a_even]
  push_cast
  ring

lemma a_oddQ (j : ℕ) : (a (2 * j + 5) : ℚ) = 2 ^ (4 * j + 11) - 244 * 8 ^ j - 1 := by
  have h := a_odd j
  have h' : ((a (2 * j + 5) + 244 * 8 ^ j + 1 : ℕ) : ℚ) = ((2 ^ (4 * j + 11) : ℕ) : ℚ) := by
    rw [h]
  push_cast at h'
  linarith

lemma rec_big (m : ℕ) :
    (a (m + 10) : ℚ) = 25 * a (m + 8) - 152 * a (m + 6) + 128 * a (m + 4) := by
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · have h1 : (a (2 * i + 10) : ℚ) = 92 * 8 ^ (i + 3) := a_evenQ (i + 3)
    have h2 : (a (2 * i + 8) : ℚ) = 92 * 8 ^ (i + 2) := a_evenQ (i + 2)
    have h3 : (a (2 * i + 6) : ℚ) = 92 * 8 ^ (i + 1) := a_evenQ (i + 1)
    have h4 : (a (2 * i + 4) : ℚ) = 92 * 8 ^ i := a_evenQ i
    rw [h1, h2, h3, h4]
    ring
  · have h1 : (a (2 * i + 1 + 10) : ℚ) = 2 ^ (4 * (i + 3) + 11) - 244 * 8 ^ (i + 3) - 1 :=
      a_oddQ (i + 3)
    have h2 : (a (2 * i + 1 + 8) : ℚ) = 2 ^ (4 * (i + 2) + 11) - 244 * 8 ^ (i + 2) - 1 :=
      a_oddQ (i + 2)
    have h3 : (a (2 * i + 1 + 6) : ℚ) = 2 ^ (4 * (i + 1) + 11) - 244 * 8 ^ (i + 1) - 1 :=
      a_oddQ (i + 1)
    have h4 : (a (2 * i + 1 + 4) : ℚ) = 2 ^ (4 * i + 11) - 244 * 8 ^ i - 1 := a_oddQ i
    rw [h1, h2, h3, h4]
    ring

end A266839Corrected

open OMA.S_oeis_a266839 A266839Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266839.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    have e1 : m + 10 - 2 = m + 8 := by omega
    have e2 : m + 10 - 4 = m + 6 := by omega
    have e3 : m + 10 - 6 = m + 4 := by omega
    rw [e1, e2, e3]
    exact rec_big m
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X) * (1 - 8 * X ^ 2) : ℚ⟦X⟧) =
        1 - C 25 * X ^ 2 + C 152 * X ^ 4 - C 128 * X ^ 6 := by
      rw [← hC 25, ← hC 152, ← hC 128]
      ring
    have h2 : (1 + 4 * X - 15 * X ^ 2 - 3 * X ^ 3 - 6 * X ^ 4 - 14 * X ^ 5 - 172 * X ^ 6 -
        28 * X ^ 7 + 192 * X ^ 8 - 64 * X ^ 9 : ℚ⟦X⟧) =
        1 + C 4 * X ^ 1 - C 15 * X ^ 2 - C 3 * X ^ 3 - C 6 * X ^ 4 - C 14 * X ^ 5 - C 172 * X ^ 6 -
          C 28 * X ^ 7 + C 192 * X ^ 8 - C 64 * X ^ 9 := by
      rw [← hC 4, ← hC 15, ← hC 3, ← hC 6, ← hC 14, ← hC 172, ← hC 28, ← hC 192, ← hC 64]
      ring
    rw [h1, h2, mul_sub, mul_add, mul_sub, mul_one,
      mul_left_comm (mk fun n => (a n : ℚ)) (C 25) (X ^ 2),
      mul_left_comm (mk fun n => (a n : ℚ)) (C 152) (X ^ 4),
      mul_left_comm (mk fun n => (a n : ℚ)) (C 128) (X ^ 6)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk]
    rcases Nat.lt_or_ge n 10 with h | h
    · interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
      have e1 : m + 10 - 2 = m + 8 := by omega
      have e2 : m + 10 - 4 = m + 6 := by omega
      have e3 : m + 10 - 6 = m + 4 := by omega
      simp only [e1, e2, e3]
      have hr := rec_big m
      have c2 : 2 ≤ m + 10 := by omega
      have c4 : 4 ≤ m + 10 := by omega
      have c6 : 6 ≤ m + 10 := by omega
      have n0 : ¬ m + 10 = 0 := by omega
      have z1 : ¬ m + 10 - 1 = 0 := by omega
      have z3 : ¬ m + 10 - 3 = 0 := by omega
      have z5 : ¬ m + 10 - 5 = 0 := by omega
      have z7 : ¬ m + 10 - 7 = 0 := by omega
      have z8 : ¬ m + 10 - 8 = 0 := by omega
      have z9 : ¬ m + 10 - 9 = 0 := by omega
      have y8 : ¬ m + 8 = 0 := by omega
      have y6 : ¬ m + 6 = 0 := by omega
      have y4 : ¬ m + 4 = 0 := by omega
      simp only [if_pos c2, if_pos c4, if_pos c6, if_neg n0, coeff_C, if_neg z1, if_neg z3,
        if_neg z5, if_neg z7, if_neg z8, if_neg z9, if_neg y8, if_neg y6, if_neg y4, ite_self]
      linarith
  · intro n hn hodd
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 5 := ⟨k - 2, by omega⟩
    have hf : ⌊(((2 * j + 5 : ℕ) : ℚ)) / 2⌋ = ((j + 2 : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hf, Int.toNat_natCast, a_oddQ]
    have e4 : (4 : ℚ) ^ (2 * j + 5) = 2 ^ (4 * j + 10) := by
      rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
      congr 1
      ring
    rw [e4]
    ring
  · intro n hn heven
    obtain ⟨k, hk⟩ := heven
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 4 := ⟨k - 2, by omega⟩
    have e : (2 * j + 4) / 2 = j + 2 := by omega
    rw [e, a_evenQ]
    ring

