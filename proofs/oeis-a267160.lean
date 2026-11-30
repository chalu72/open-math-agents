import OMAStatements.S_oeis_a267160

import Mathlib

/-!
# OEIS A267160 (Rule 107, number of OFF cells): recurrence for n > 12 and g.f.

`R n` is row `n` of Rule 107 on the whole line and `bg n` its value outside the light cone
(`cone`). The list of `row n` is the list of the cells `-n, ..., n` of `R n` (`row_eq`, via
`sweep_nat`), so `a n` is the number of OFF cells of `R n` among them (`a_card`). Rows 1 to 6
are computed directly; from row 7 on the pattern has period 4 and moves four cells to the right
in each period (`rows`). Hence `a (4k + 7) = 2`, `a (4k + 8) = 8k + 11`, `a (4k + 9) = 4`,
`a (4k + 10) = 8k + 13`, and `a 0, ..., a 6 = 0, 2, 2, 2, 3, 3, 6`.
-/

namespace A267160Corrected
open OMA.S_oeis_a267160 PowerSeries

/-- Row `n` of Rule 107 on the whole line, started from a single ON cell at position 0. -/
def R : ℕ → ℤ → Bool
  | 0, i => decide (i = 0)
  | n + 1, i => update (R n (i - 1)) (R n i) (R n (i + 1))

/-- The value of the cells outside the light cone in row `n`. -/
def bg : ℕ → Bool
  | 0 => false
  | n + 1 => update (bg n) (bg n) (bg n)

/-- Row 0: only the cell 0 is ON. -/
def s0 (y : ℤ) : Bool := decide (y = 0)
/-- Row 1: all cells ON except 0, 1. -/
def s1 (y : ℤ) : Bool := decide (y ≠ 0 ∧ y ≠ 1)
/-- Row 2: ON exactly at -1, 1, 2. -/
def s2 (y : ℤ) : Bool := decide (y = -1 ∨ y = 1 ∨ y = 2)
/-- Row 3: all cells ON except -1, 3. -/
def s3 (y : ℤ) : Bool := decide (y ≠ -1 ∧ y ≠ 3)
/-- Row 4: ON exactly at -2, -1, 0, 2, 3, 4. -/
def s4 (y : ℤ) : Bool := decide (y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 2 ∨ y = 3 ∨ y = 4)
/-- Row 5: all cells ON except -1, 3, 5. -/
def s5 (y : ℤ) : Bool := decide (y ≠ -1 ∧ y ≠ 3 ∧ y ≠ 5)
/-- Row 6: ON exactly at -2, -1, 0, 2, 3, 5, 6. -/
def s6 (y : ℤ) : Bool := decide (y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 2 ∨ y = 3 ∨ y = 5 ∨ y = 6)
/-- Rows `t = 4k + 7`, in the coordinate `y = x - t`: all cells ON except -8, 0. -/
def p3 (y : ℤ) : Bool := decide (y ≠ -8 ∧ y ≠ 0)
/-- Rows `t = 4k + 8`, `y = x - t`: ON exactly at -10, -9, -8, -2, -1, 0. -/
def p0 (y : ℤ) : Bool := decide (y = -10 ∨ y = -9 ∨ y = -8 ∨ y = -2 ∨ y = -1 ∨ y = 0)
/-- Rows `t = 4k + 9`, `y = x - t`: all cells ON except -10, -8, -2, 0. -/
def p1 (y : ℤ) : Bool := decide (y ≠ -10 ∧ y ≠ -8 ∧ y ≠ -2 ∧ y ≠ 0)
/-- Rows `t = 4k + 10`, `y = x - t`: ON exactly at -12, -11, -9, -8, -4, -3, -1, 0. -/
def p2 (y : ℤ) : Bool := decide (y = -12 ∨ y = -11 ∨ y = -9 ∨ y = -8 ∨ y = -4 ∨ y = -3 ∨ y = -1 ∨ y = 0)

lemma step01 (y : ℤ) : update (s0 (y - 1)) (s0 y) (s0 (y + 1)) = s1 y := by
  rcases (by omega : (y ≤ -9 ∨ 13 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 12)) with h | ⟨h1, h2⟩
  · rw [show s0 (y - 1) = false from decide_eq_false (by omega),
      show s0 y = false from decide_eq_false (by omega),
      show s0 (y + 1) = false from decide_eq_false (by omega),
      show s1 y = true from decide_eq_true (by omega)]
    decide
  · interval_cases y <;> decide

lemma step12 (y : ℤ) : update (s1 (y - 1)) (s1 y) (s1 (y + 1)) = s2 y := by
  rcases (by omega : (y ≤ -9 ∨ 13 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 12)) with h | ⟨h1, h2⟩
  · rw [show s1 (y - 1) = true from decide_eq_true (by omega),
      show s1 y = true from decide_eq_true (by omega),
      show s1 (y + 1) = true from decide_eq_true (by omega),
      show s2 y = false from decide_eq_false (by omega)]
    decide
  · interval_cases y <;> decide

lemma step23 (y : ℤ) : update (s2 (y - 1)) (s2 y) (s2 (y + 1)) = s3 y := by
  rcases (by omega : (y ≤ -9 ∨ 13 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 12)) with h | ⟨h1, h2⟩
  · rw [show s2 (y - 1) = false from decide_eq_false (by omega),
      show s2 y = false from decide_eq_false (by omega),
      show s2 (y + 1) = false from decide_eq_false (by omega),
      show s3 y = true from decide_eq_true (by omega)]
    decide
  · interval_cases y <;> decide

lemma step34 (y : ℤ) : update (s3 (y - 1)) (s3 y) (s3 (y + 1)) = s4 y := by
  rcases (by omega : (y ≤ -9 ∨ 13 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 12)) with h | ⟨h1, h2⟩
  · rw [show s3 (y - 1) = true from decide_eq_true (by omega),
      show s3 y = true from decide_eq_true (by omega),
      show s3 (y + 1) = true from decide_eq_true (by omega),
      show s4 y = false from decide_eq_false (by omega)]
    decide
  · interval_cases y <;> decide

lemma step45 (y : ℤ) : update (s4 (y - 1)) (s4 y) (s4 (y + 1)) = s5 y := by
  rcases (by omega : (y ≤ -9 ∨ 13 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 12)) with h | ⟨h1, h2⟩
  · rw [show s4 (y - 1) = false from decide_eq_false (by omega),
      show s4 y = false from decide_eq_false (by omega),
      show s4 (y + 1) = false from decide_eq_false (by omega),
      show s5 y = true from decide_eq_true (by omega)]
    decide
  · interval_cases y <;> decide

lemma step56 (y : ℤ) : update (s5 (y - 1)) (s5 y) (s5 (y + 1)) = s6 y := by
  rcases (by omega : (y ≤ -9 ∨ 13 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 12)) with h | ⟨h1, h2⟩
  · rw [show s5 (y - 1) = true from decide_eq_true (by omega),
      show s5 y = true from decide_eq_true (by omega),
      show s5 (y + 1) = true from decide_eq_true (by omega),
      show s6 y = false from decide_eq_false (by omega)]
    decide
  · interval_cases y <;> decide

lemma step6p (y : ℤ) : update (s6 (y - 1)) (s6 y) (s6 (y + 1)) = p3 (y - 7) := by
  rcases (by omega : (y ≤ -9 ∨ 15 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 14)) with h | ⟨h1, h2⟩
  · rw [show s6 (y - 1) = false from decide_eq_false (by omega),
      show s6 y = false from decide_eq_false (by omega),
      show s6 (y + 1) = false from decide_eq_false (by omega),
      show p3 (y - 7) = true from decide_eq_true (by omega)]
    decide
  · interval_cases y <;> decide

lemma stepp3 (y : ℤ) : update (p3 (y - 1)) (p3 y) (p3 (y + 1)) = p0 (y - 1) := by
  rcases (by omega : (y ≤ -17 ∨ 5 ≤ y) ∨ (-16 ≤ y ∧ y ≤ 4)) with h | ⟨h1, h2⟩
  · rw [show p3 (y - 1) = true from decide_eq_true (by omega),
      show p3 y = true from decide_eq_true (by omega),
      show p3 (y + 1) = true from decide_eq_true (by omega),
      show p0 (y - 1) = false from decide_eq_false (by omega)]
    decide
  · interval_cases y <;> decide

lemma stepp0 (y : ℤ) : update (p0 (y - 1)) (p0 y) (p0 (y + 1)) = p1 (y - 1) := by
  rcases (by omega : (y ≤ -17 ∨ 5 ≤ y) ∨ (-16 ≤ y ∧ y ≤ 4)) with h | ⟨h1, h2⟩
  · rw [show p0 (y - 1) = false from decide_eq_false (by omega),
      show p0 y = false from decide_eq_false (by omega),
      show p0 (y + 1) = false from decide_eq_false (by omega),
      show p1 (y - 1) = true from decide_eq_true (by omega)]
    decide
  · interval_cases y <;> decide

lemma stepp1 (y : ℤ) : update (p1 (y - 1)) (p1 y) (p1 (y + 1)) = p2 (y - 1) := by
  rcases (by omega : (y ≤ -17 ∨ 5 ≤ y) ∨ (-16 ≤ y ∧ y ≤ 4)) with h | ⟨h1, h2⟩
  · rw [show p1 (y - 1) = true from decide_eq_true (by omega),
      show p1 y = true from decide_eq_true (by omega),
      show p1 (y + 1) = true from decide_eq_true (by omega),
      show p2 (y - 1) = false from decide_eq_false (by omega)]
    decide
  · interval_cases y <;> decide

lemma stepp2 (y : ℤ) : update (p2 (y - 1)) (p2 y) (p2 (y + 1)) = p3 (y - 1) := by
  rcases (by omega : (y ≤ -17 ∨ 5 ≤ y) ∨ (-16 ≤ y ∧ y ≤ 4)) with h | ⟨h1, h2⟩
  · rw [show p2 (y - 1) = false from decide_eq_false (by omega),
      show p2 y = false from decide_eq_false (by omega),
      show p2 (y + 1) = false from decide_eq_false (by omega),
      show p3 (y - 1) = true from decide_eq_true (by omega)]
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

lemma R4 : R 4 = s4 := by
  funext x
  rw [R_succ, R3]
  exact step34 x

lemma R5 : R 5 = s5 := by
  funext x
  rw [R_succ, R4]
  exact step45 x

lemma R6 : R 6 = s6 := by
  funext x
  rw [R_succ, R5]
  exact step56 x

lemma shift_step (P Q : ℤ → Bool)
    (h : ∀ y, update (P (y - 1)) (P y) (P (y + 1)) = Q (y - 1)) (t : ℕ)
    (ht : ∀ x : ℤ, R t x = P (x - (t : ℤ))) :
    ∀ x : ℤ, R (t + 1) x = Q (x - ((t + 1 : ℕ) : ℤ)) := by
  intro x
  rw [R_succ, ht, ht, ht]
  have e1 : x - 1 - (t : ℤ) = (x - t) - 1 := by ring
  have e3 : x + 1 - (t : ℤ) = (x - t) + 1 := by ring
  have e4 : x - ((t + 1 : ℕ) : ℤ) = (x - t) - 1 := by push_cast; ring
  rw [e1, e3, e4]
  exact h _

lemma R7 : ∀ x : ℤ, R 7 x = p3 (x - ((7 : ℕ) : ℤ)) := by
  intro x
  show R (6 + 1) x = p3 (x - 7)
  rw [R_succ, R6]
  exact step6p x

/-- From row 7 on the pattern has period 4 and moves four cells to the right in each period. -/
lemma rows (k : ℕ) : (∀ x : ℤ, R (4 * k + 7) x = p3 (x - ((4 * k + 7 : ℕ) : ℤ))) ∧
    (∀ x : ℤ, R (4 * k + 7 + 1) x = p0 (x - ((4 * k + 7 + 1 : ℕ) : ℤ))) ∧
    (∀ x : ℤ, R (4 * k + 7 + 1 + 1) x = p1 (x - ((4 * k + 7 + 1 + 1 : ℕ) : ℤ))) ∧
    (∀ x : ℤ, R (4 * k + 7 + 1 + 1 + 1) x = p2 (x - ((4 * k + 7 + 1 + 1 + 1 : ℕ) : ℤ))) := by
  have chain : ∀ t : ℕ, (∀ x : ℤ, R t x = p3 (x - (t : ℤ))) →
      (∀ x : ℤ, R (t + 1) x = p0 (x - ((t + 1 : ℕ) : ℤ))) ∧
      (∀ x : ℤ, R (t + 1 + 1) x = p1 (x - ((t + 1 + 1 : ℕ) : ℤ))) ∧
      (∀ x : ℤ, R (t + 1 + 1 + 1) x = p2 (x - ((t + 1 + 1 + 1 : ℕ) : ℤ))) ∧
      (∀ x : ℤ, R (t + 1 + 1 + 1 + 1) x = p3 (x - ((t + 1 + 1 + 1 + 1 : ℕ) : ℤ))) := by
    intro t ht
    have h0 := shift_step p3 p0 stepp3 t ht
    have h1 := shift_step p0 p1 stepp0 (t + 1) h0
    have h2 := shift_step p1 p2 stepp1 (t + 1 + 1) h1
    have h3 := shift_step p2 p3 stepp2 (t + 1 + 1 + 1) h2
    exact ⟨h0, h1, h2, h3⟩
  have base : ∀ k : ℕ, ∀ x : ℤ, R (4 * k + 7) x = p3 (x - ((4 * k + 7 : ℕ) : ℤ)) := by
    intro k
    induction k with
    | zero => exact R7
    | succ k ih => exact (chain (4 * k + 7) ih).2.2.2
  obtain ⟨h0, h1, h2, _⟩ := chain (4 * k + 7) (base k)
  exact ⟨base k, h0, h1, h2⟩

/-- Outside the light cone the cells have the background value. -/
lemma cone (n : ℕ) : ∀ x : ℤ, (x < -(n : ℤ) ∨ (n : ℤ) < x) → R n x = bg n := by
  induction n with
  | zero =>
    intro x hx
    show decide (x = 0) = false
    exact decide_eq_false (by omega)
  | succ n ih =>
    intro x hx
    rw [R_succ, ih (x - 1) (by omega), ih x (by omega), ih (x + 1) (by omega)]
    rfl

lemma sweep_nat (g : ℕ → Bool) : ∀ (m k : ℕ),
    sweep (g k) (g (k + 1)) ((List.range m).map (fun i => g (k + 2 + i))) =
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
      sweep (g (k + 1)) (g (k + 1 + 1)) ((List.range m).map (fun i => g (k + 1 + 2 + i))) = _
    rw [h]

/-- The list of row `n`: the cells `-n, ..., n` of `R n`. -/
def L (n : ℕ) : List Bool := (List.range (2 * n + 1)).map (fun i : ℕ => R n ((i : ℤ) - n))

lemma row_eq (n : ℕ) : row n = (bg n, L n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hr : row (n + 1) = (update (bg n) (bg n) (bg n),
        sweep (bg n) (bg n) (L n ++ [bg n, bg n])) := by
      rw [row, ih]
    rw [hr]
    have hbg : update (bg n) (bg n) (bg n) = bg (n + 1) := rfl
    rw [hbg]
    congr 1
    -- the list part
    let g : ℕ → Bool := fun i => R n ((i : ℤ) - n - 2)
    have g0 : g 0 = bg n := cone n _ (by left; push_cast; omega)
    have g1 : g (0 + 1) = bg n := cone n _ (by left; push_cast; omega)
    have hin : L n ++ [bg n, bg n] = (List.range (2 * n + 1 + 1 + 1)).map (fun i => g (0 + 2 + i)) := by
      rw [List.range_succ, List.range_succ, List.map_append, List.map_append]
      have t1 : (List.range (2 * n + 1)).map (fun i => g (0 + 2 + i)) = L n := by
        unfold L
        apply List.map_congr_left
        intro i _
        show R n (((0 + 2 + i : ℕ) : ℤ) - n - 2) = R n ((i : ℤ) - n)
        congr 1
        push_cast
        ring
      have t2 : g (0 + 2 + (2 * n + 1)) = bg n := cone n _ (by right; push_cast; omega)
      have t3 : g (0 + 2 + (2 * n + 1 + 1)) = bg n := cone n _ (by right; push_cast; omega)
      rw [t1]
      simp only [List.map_cons, List.map_nil, t2, t3, List.append_assoc, List.cons_append,
        List.nil_append]
    have hsw := sweep_nat g (2 * n + 1 + 1 + 1) 0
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

lemma count_range (g : ℕ → Bool) (m : ℕ) :
    ((List.range m).map g).count false =
      ((Finset.range m).filter (fun i => g i = false)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    cases h : g m <;> simp [h]

lemma a_card (n : ℕ) : a n =
    ((Finset.range (2 * n + 1)).filter (fun i : ℕ => R n ((i : ℤ) - n) = false)).card := by
  unfold a
  rw [row_eq]
  exact count_range _ _

lemma a_p3 (k : ℕ) : a (4 * k + 7) = 2 := by
  rw [a_card]
  have e : (Finset.range (2 * (4 * k + 7) + 1)).filter
      (fun i : ℕ => R (4 * k + 7) ((i : ℤ) - ((4 * k + 7 : ℕ) : ℤ)) = false) =
      {8 * k + 6, 8 * k + 14} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    rw [(rows k).1]
    unfold p3
    rw [decide_eq_false_iff_not]
    omega
  rw [e, Finset.card_pair (by omega)]

lemma a_p0 (k : ℕ) : a (4 * k + 7 + 1) = 8 * k + 11 := by
  rw [a_card]
  have e : (Finset.range (2 * (4 * k + 7 + 1) + 1)).filter
      (fun i : ℕ => R (4 * k + 7 + 1) ((i : ℤ) - ((4 * k + 7 + 1 : ℕ) : ℤ)) = false) =
      Finset.range (8 * k + 6) ∪ Finset.Icc (8 * k + 9) (8 * k + 13) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    rw [(rows k).2.1]
    unfold p0
    rw [decide_eq_false_iff_not]
    omega
  have hd : Disjoint (Finset.range (8 * k + 6)) (Finset.Icc (8 * k + 9) (8 * k + 13)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    rw [Finset.mem_range] at h1
    rw [Finset.mem_Icc] at h2
    omega
  rw [e, Finset.card_union_of_disjoint hd, Finset.card_range, Nat.card_Icc]
  omega

lemma a_p1 (k : ℕ) : a (4 * k + 7 + 1 + 1) = 4 := by
  rw [a_card]
  have e : (Finset.range (2 * (4 * k + 7 + 1 + 1) + 1)).filter
      (fun i : ℕ => R (4 * k + 7 + 1 + 1) ((i : ℤ) - ((4 * k + 7 + 1 + 1 : ℕ) : ℤ)) = false) =
      {8 * k + 8, 8 * k + 10} ∪ {8 * k + 16, 8 * k + 18} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    rw [(rows k).2.2.1]
    unfold p1
    rw [decide_eq_false_iff_not]
    omega
  have hd : Disjoint ({8 * k + 8, 8 * k + 10} : Finset ℕ) {8 * k + 16, 8 * k + 18} := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    rw [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    omega
  rw [e, Finset.card_union_of_disjoint hd, Finset.card_pair (by omega),
    Finset.card_pair (by omega)]

lemma a_p2 (k : ℕ) : a (4 * k + 7 + 1 + 1 + 1) = 8 * k + 13 := by
  rw [a_card]
  have e : (Finset.range (2 * (4 * k + 7 + 1 + 1 + 1) + 1)).filter
      (fun i : ℕ => R (4 * k + 7 + 1 + 1 + 1) ((i : ℤ) - ((4 * k + 7 + 1 + 1 + 1 : ℕ) : ℤ)) =
        false) =
      Finset.range (8 * k + 8) ∪ (Finset.Icc (8 * k + 13) (8 * k + 15) ∪
        {8 * k + 10, 8 * k + 18}) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Icc,
      Finset.mem_insert, Finset.mem_singleton]
    rw [(rows k).2.2.2]
    unfold p2
    rw [decide_eq_false_iff_not]
    omega
  have hd1 : Disjoint (Finset.Icc (8 * k + 13) (8 * k + 15))
      ({8 * k + 10, 8 * k + 18} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    rw [Finset.mem_Icc] at h1
    rw [Finset.mem_insert, Finset.mem_singleton] at h2
    omega
  have hd2 : Disjoint (Finset.range (8 * k + 8)) (Finset.Icc (8 * k + 13) (8 * k + 15) ∪
      ({8 * k + 10, 8 * k + 18} : Finset ℕ)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    rw [Finset.mem_range] at h1
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at h2
    omega
  rw [e, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_range, Nat.card_Icc, Finset.card_pair (by omega)]
  omega

lemma a0 : a 0 = 0 := by decide
lemma a1 : a 1 = 2 := by decide
lemma a2 : a 2 = 2 := by decide
lemma a3 : a 3 = 2 := by decide
lemma a4 : a 4 = 3 := by decide
lemma a5 : a 5 = 3 := by decide
lemma a6 : a 6 = 6 := by decide
lemma a7 : a 7 = 2 := a_p3 0
lemma a8 : a 8 = 11 := a_p0 0
lemma a9 : a 9 = 4 := a_p1 0
lemma a10 : a 10 = 13 := a_p2 0
lemma a11 : a 11 = 2 := a_p3 1
lemma a12 : a 12 = 19 := a_p0 1

lemma rec_big (m : ℕ) : (a (m + 13) : ℚ) = a (m + 11) + a (m + 9) - a (m + 7) := by
  obtain ⟨k, q, hq, rfl⟩ : ∃ k q, q < 4 ∧ m = 4 * k + q :=
    ⟨m / 4, m % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases q
  · have h1 : a (4 * k + 0 + 13) = 4 := a_p1 (k + 1)
    have h2 : a (4 * k + 0 + 11) = 2 := a_p3 (k + 1)
    have h3 : a (4 * k + 0 + 9) = 4 := a_p1 k
    have h4 : a (4 * k + 0 + 7) = 2 := a_p3 k
    rw [h1, h2, h3, h4]
    norm_num
  · have h1 : a (4 * k + 1 + 13) = 8 * (k + 1) + 13 := a_p2 (k + 1)
    have h2 : a (4 * k + 1 + 11) = 8 * (k + 1) + 11 := a_p0 (k + 1)
    have h3 : a (4 * k + 1 + 9) = 8 * k + 13 := a_p2 k
    have h4 : a (4 * k + 1 + 7) = 8 * k + 11 := a_p0 k
    rw [h1, h2, h3, h4]
    push_cast
    ring
  · have h1 : a (4 * k + 2 + 13) = 2 := a_p3 (k + 2)
    have h2 : a (4 * k + 2 + 11) = 4 := a_p1 (k + 1)
    have h3 : a (4 * k + 2 + 9) = 2 := a_p3 (k + 1)
    have h4 : a (4 * k + 2 + 7) = 4 := a_p1 k
    rw [h1, h2, h3, h4]
    norm_num
  · have h1 : a (4 * k + 3 + 13) = 8 * (k + 2) + 11 := a_p0 (k + 2)
    have h2 : a (4 * k + 3 + 11) = 8 * (k + 1) + 13 := a_p2 (k + 1)
    have h3 : a (4 * k + 3 + 9) = 8 * (k + 1) + 11 := a_p0 (k + 1)
    have h4 : a (4 * k + 3 + 7) = 8 * k + 13 := a_p2 k
    rw [h1, h2, h3, h4]
    push_cast
    ring

end A267160Corrected

open OMA.S_oeis_a267160 A267160Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267160.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    have e1 : m + 13 - 2 = m + 11 := by omega
    have e2 : m + 13 - 4 = m + 9 := by omega
    have e3 : m + 13 - 6 = m + 7 := by omega
    rw [e1, e2, e3]
    exact rec_big m
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 + X ^ 2) : ℚ⟦X⟧) = 1 - X ^ 2 - X ^ 4 + X ^ 6 := by
      ring
    have h2 : (X * (2 + 2 * X + X ^ 3 - X ^ 4 + X ^ 5 - X ^ 6 + 4 * X ^ 7 + X ^ 8 - X ^ 9 -
        X ^ 10 + X ^ 11) : ℚ⟦X⟧) =
        C 2 * X ^ 1 + C 2 * X ^ 2 + X ^ 4 - X ^ 5 + X ^ 6 - X ^ 7 + C 4 * X ^ 8 + X ^ 9 -
          X ^ 10 - X ^ 11 + X ^ 12 := by
      rw [← hC 2, ← hC 4]
      ring
    rw [h1, h2, mul_add, mul_sub, mul_sub, mul_one]
    ext n
    simp only [map_add, map_sub, coeff_mul_X_pow', coeff_C, coeff_X_pow, coeff_mk]
    rcases Nat.lt_or_ge n 13 with h | h
    · interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
      have e1 : m + 13 - 2 = m + 11 := by omega
      have e2 : m + 13 - 4 = m + 9 := by omega
      have e3 : m + 13 - 6 = m + 7 := by omega
      simp only [e1, e2, e3]
      have hr := rec_big m
      have c1 : 1 ≤ m + 13 := by omega
      have c2 : 2 ≤ m + 13 := by omega
      have c4 : 4 ≤ m + 13 := by omega
      have c6 : 6 ≤ m + 13 := by omega
      have c8 : 8 ≤ m + 13 := by omega
      have n1 : ¬ m + 13 - 1 = 0 := by omega
      have n2 : ¬ m + 11 = 0 := by omega
      have n4 : ¬ m + 13 = 4 := by omega
      have n5 : ¬ m + 13 = 5 := by omega
      have n6 : ¬ m + 13 = 6 := by omega
      have n7 : ¬ m + 13 = 7 := by omega
      have n8 : ¬ m + 13 - 8 = 0 := by omega
      have n9 : ¬ m + 13 = 9 := by omega
      have n10 : ¬ m + 13 = 10 := by omega
      have n11 : ¬ m + 13 = 11 := by omega
      have n12 : ¬ m + 13 = 12 := by omega
      simp only [if_pos c1, if_pos c2, if_pos c4, if_pos c6, if_pos c8, if_neg n1, if_neg n2,
        if_neg n4, if_neg n5, if_neg n6, if_neg n7, if_neg n8, if_neg n9, if_neg n10, if_neg n11,
        if_neg n12]
      linarith

