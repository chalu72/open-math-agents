import OMAStatements.S_oeis_a284175

import Mathlib

/-!
# OEIS A284175 (2D Rule 809, x-axis): g.f. and recurrence for n > 17

Strip invariant along the x-axis (rows 0..3 periodic behind a 15-cell tip of period 16 in time); the tip and early steps are
checked by a small checker proved sound once and evaluated by `decide`.
-/

namespace A284175Corrected
open OMA.S_oeis_a284175 PowerSeries

/-- The local rule: bit `c + 2 s` of 809, where `s` is the number of ON neighbours. -/
def nx (c l r d u : Bool) : Bool :=
  Nat.testBit 809 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma q_succ (n : ℕ) (x y : ℤ) : state (n + 1) x y =
    nx (state n x y) (state n (x - 1) y) (state n (x + 1) y) (state n x (y - 1))
      (state n x (y + 1)) := rfl

lemma q_zero (x y : ℤ) : state 0 x y = decide (x = 0 ∧ y = 0) := rfl

lemma q_far1 (n : ℕ) : ∀ x y : ℤ,
    ((n : ℤ) + 1 < x + y ∨ (n : ℤ) + 1 < x - y ∨ (n : ℤ) + 1 < y - x ∨ (n : ℤ) + 1 < -x - y) →
    state (n + 1) x y = true := by
  induction n with
  | zero =>
    intro x y h
    have h1 : state 0 x y = false := by
      rw [q_zero]
      exact decide_eq_false (by omega)
    have h2 : state 0 (x - 1) y = false := by
      rw [q_zero]
      exact decide_eq_false (by omega)
    have h3 : state 0 (x + 1) y = false := by
      rw [q_zero]
      exact decide_eq_false (by omega)
    have h4 : state 0 x (y - 1) = false := by
      rw [q_zero]
      exact decide_eq_false (by omega)
    have h5 : state 0 x (y + 1) = false := by
      rw [q_zero]
      exact decide_eq_false (by omega)
    rw [q_succ, h1, h2, h3, h4, h5]
    decide
  | succ n ih =>
    intro x y h
    rw [q_succ, ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
      ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    decide

/-- Light cone: from stage 1 on, every cell outside the diamond `|x| + |y| ≤ n` is ON (the background). -/
lemma q_far (n : ℕ) (hn : 1 ≤ n) (x y : ℤ)
    (h : (n : ℤ) < x + y ∨ (n : ℤ) < x - y ∨ (n : ℤ) < y - x ∨ (n : ℤ) < -x - y) :
    state n x y = true := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact q_far1 m x y (by omega)

/-- The pattern is symmetric under the reflection `y ↦ -y`. -/
lemma q_symY (n : ℕ) : ∀ x y : ℤ, state n x (-y) = state n x y := by
  induction n with
  | zero =>
    intro x y
    rw [q_zero, q_zero, decide_eq_decide]
    omega
  | succ n ih =>
    intro x y
    have h1 : state n x (-y - 1) = state n x (y + 1) := by
      rw [show -y - 1 = -(y + 1) by ring]
      exact ih x (y + 1)
    have h2 : state n x (-y + 1) = state n x (y - 1) := by
      rw [show -y + 1 = -(y - 1) by ring]
      exact ih x (y - 1)
    rw [q_succ, q_succ, ih x y, ih (x - 1) y, ih (x + 1) y, h1, h2]
    unfold nx
    congr 1
    omega

/-- The pattern is symmetric under the reflection `x ↦ -x`. -/
lemma q_symX (n : ℕ) : ∀ x y : ℤ, state n (-x) y = state n x y := by
  induction n with
  | zero =>
    intro x y
    rw [q_zero, q_zero, decide_eq_decide]
    omega
  | succ n ih =>
    intro x y
    have h1 : state n (-x - 1) y = state n (x + 1) y := by
      rw [show -x - 1 = -(x + 1) by ring]
      exact ih (x + 1) y
    have h2 : state n (-x + 1) y = state n (x - 1) y := by
      rw [show -x + 1 = -(x - 1) by ring]
      exact ih (x - 1) y
    rw [q_succ, q_succ, ih x y, ih x (y - 1), ih x (y + 1), h1, h2]
    unfold nx
    congr 1
    omega

/-- One step at an axis cell: the two vertical neighbours are equal. -/
lemma q_loc0 (t : ℕ) (x : ℤ) (c l r u : Bool) (hc : state t x 0 = c)
    (hl : state t (x - 1) 0 = l) (hr : state t (x + 1) 0 = r) (hu : state t x 1 = u) :
    state (t + 1) x 0 = nx c l r u u := by
  have h : state t x (0 - 1) = state t x (0 + 1) := by
    rw [show (0 : ℤ) - 1 = -(0 + 1) by norm_num]
    exact q_symY t x (0 + 1)
  rw [q_succ, h, show (0 : ℤ) + 1 = 1 by norm_num, hc, hl, hr, hu]

/-- One step at a cell of the row `y = 1`. -/
lemma q_loc1 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 1 = c)
    (hl : state t (x - 1) 1 = l) (hr : state t (x + 1) 1 = r) (hd : state t x 0 = d)
    (hu : state t x 2 = u) : state (t + 1) x 1 = nx c l r d u := by
  rw [q_succ, show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num, hc, hl, hr,
    hd, hu]

/-- One step at a cell of the row `y = 2`. -/
lemma q_loc2 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 2 = c)
    (hl : state t (x - 1) 2 = l) (hr : state t (x + 1) 2 = r) (hd : state t x 1 = d)
    (hu : state t x 3 = u) : state (t + 1) x 2 = nx c l r d u := by
  rw [q_succ, show (2 : ℤ) - 1 = 1 by norm_num, show (2 : ℤ) + 1 = 3 by norm_num, hc, hl, hr,
    hd, hu]

/-- One step at a cell of the row `y = 3`. -/
lemma q_loc3 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 3 = c)
    (hl : state t (x - 1) 3 = l) (hr : state t (x + 1) 3 = r) (hd : state t x 2 = d)
    (hu : state t x 4 = u) : state (t + 1) x 3 = nx c l r d u := by
  rw [q_succ, show (3 : ℤ) - 1 = 2 by norm_num, show (3 : ℤ) + 1 = 4 by norm_num, hc, hl, hr,
    hd, hu]

/-- One step at a cell of the row `y = 4`. -/
lemma q_loc4 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 4 = c)
    (hl : state t (x - 1) 4 = l) (hr : state t (x + 1) 4 = r) (hd : state t x 3 = d)
    (hu : state t x 5 = u) : state (t + 1) x 4 = nx c l r d u := by
  rw [q_succ, show (4 : ℤ) - 1 = 3 by norm_num, show (4 : ℤ) + 1 = 5 by norm_num, hc, hl, hr,
    hd, hu]

/-- One step at a cell of the row `y = 5`. -/
lemma q_loc5 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 5 = c)
    (hl : state t (x - 1) 5 = l) (hr : state t (x + 1) 5 = r) (hd : state t x 4 = d)
    (hu : state t x 6 = u) : state (t + 1) x 5 = nx c l r d u := by
  rw [q_succ, show (5 : ℤ) - 1 = 4 by norm_num, show (5 : ℤ) + 1 = 6 by norm_num, hc, hl, hr,
    hd, hu]

/-- One step at a cell of the row `y = 6`. -/
lemma q_loc6 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 6 = c)
    (hl : state t (x - 1) 6 = l) (hr : state t (x + 1) 6 = r) (hd : state t x 5 = d)
    (hu : state t x 7 = u) : state (t + 1) x 6 = nx c l r d u := by
  rw [q_succ, show (6 : ℤ) - 1 = 5 by norm_num, show (6 : ℤ) + 1 = 7 by norm_num, hc, hl, hr,
    hd, hu]

/-- One step at a cell of the row `y = 7`. -/
lemma q_loc7 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 7 = c)
    (hl : state t (x - 1) 7 = l) (hr : state t (x + 1) 7 = r) (hd : state t x 6 = d)
    (hu : state t x 8 = u) : state (t + 1) x 7 = nx c l r d u := by
  rw [q_succ, show (7 : ℤ) - 1 = 6 by norm_num, show (7 : ℤ) + 1 = 8 by norm_num, hc, hl, hr,
    hd, hu]

/-- One step at a cell of the row `y = 8`. -/
lemma q_loc8 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 8 = c)
    (hl : state t (x - 1) 8 = l) (hr : state t (x + 1) 8 = r) (hd : state t x 7 = d)
    (hu : state t x 9 = u) : state (t + 1) x 8 = nx c l r d u := by
  rw [q_succ, show (8 : ℤ) - 1 = 7 by norm_num, show (8 : ℤ) + 1 = 9 by norm_num, hc, hl, hr,
    hd, hu]

/-- One step at a cell of the row `y = 9`. -/
lemma q_loc9 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 9 = c)
    (hl : state t (x - 1) 9 = l) (hr : state t (x + 1) 9 = r) (hd : state t x 8 = d)
    (hu : state t x 10 = u) : state (t + 1) x 9 = nx c l r d u := by
  rw [q_succ, show (9 : ℤ) - 1 = 8 by norm_num, show (9 : ℤ) + 1 = 10 by norm_num, hc, hl, hr,
    hd, hu]

/-- One step at a cell of the row `y = 10`. -/
lemma q_loc10 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 10 = c)
    (hl : state t (x - 1) 10 = l) (hr : state t (x + 1) 10 = r) (hd : state t x 9 = d)
    (hu : state t x 11 = u) : state (t + 1) x 10 = nx c l r d u := by
  rw [q_succ, show (10 : ℤ) - 1 = 9 by norm_num, show (10 : ℤ) + 1 = 11 by norm_num, hc, hl, hr,
    hd, hu]

/-- Stage 1: the origin and its four neighbours are OFF, all other cells are ON. -/
lemma q_s1 (t : ℕ) (ht : t = 0) (x y : ℤ) : state (t + 1) x y =
    !decide ((x = 0 ∧ y = 0) ∨ (x - 1 = 0 ∧ y = 0) ∨ (x + 1 = 0 ∧ y = 0) ∨ (x = 0 ∧ y - 1 = 0) ∨ (x = 0 ∧ y + 1 = 0)) := by
  subst ht
  rw [q_succ, q_zero, q_zero, q_zero, q_zero, q_zero]
  by_cases h0 : x = 0 ∧ y = 0
  · rw [decide_eq_true h0, decide_eq_false (show ¬ (x - 1 = 0 ∧ y = 0) by omega), decide_eq_false (show ¬ (x + 1 = 0 ∧ y = 0) by omega), decide_eq_false (show ¬ (x = 0 ∧ y - 1 = 0) by omega), decide_eq_false (show ¬ (x = 0 ∧ y + 1 = 0) by omega), decide_eq_true (show (x = 0 ∧ y = 0) ∨ (x - 1 = 0 ∧ y = 0) ∨ (x + 1 = 0 ∧ y = 0) ∨ (x = 0 ∧ y - 1 = 0) ∨ (x = 0 ∧ y + 1 = 0) by omega)]
    decide
  by_cases h1 : x - 1 = 0 ∧ y = 0
  · rw [decide_eq_false (show ¬ (x = 0 ∧ y = 0) by omega), decide_eq_true h1, decide_eq_false (show ¬ (x + 1 = 0 ∧ y = 0) by omega), decide_eq_false (show ¬ (x = 0 ∧ y - 1 = 0) by omega), decide_eq_false (show ¬ (x = 0 ∧ y + 1 = 0) by omega), decide_eq_true (show (x = 0 ∧ y = 0) ∨ (x - 1 = 0 ∧ y = 0) ∨ (x + 1 = 0 ∧ y = 0) ∨ (x = 0 ∧ y - 1 = 0) ∨ (x = 0 ∧ y + 1 = 0) by omega)]
    decide
  by_cases h2 : x + 1 = 0 ∧ y = 0
  · rw [decide_eq_false (show ¬ (x = 0 ∧ y = 0) by omega), decide_eq_false (show ¬ (x - 1 = 0 ∧ y = 0) by omega), decide_eq_true h2, decide_eq_false (show ¬ (x = 0 ∧ y - 1 = 0) by omega), decide_eq_false (show ¬ (x = 0 ∧ y + 1 = 0) by omega), decide_eq_true (show (x = 0 ∧ y = 0) ∨ (x - 1 = 0 ∧ y = 0) ∨ (x + 1 = 0 ∧ y = 0) ∨ (x = 0 ∧ y - 1 = 0) ∨ (x = 0 ∧ y + 1 = 0) by omega)]
    decide
  by_cases h3 : x = 0 ∧ y - 1 = 0
  · rw [decide_eq_false (show ¬ (x = 0 ∧ y = 0) by omega), decide_eq_false (show ¬ (x - 1 = 0 ∧ y = 0) by omega), decide_eq_false (show ¬ (x + 1 = 0 ∧ y = 0) by omega), decide_eq_true h3, decide_eq_false (show ¬ (x = 0 ∧ y + 1 = 0) by omega), decide_eq_true (show (x = 0 ∧ y = 0) ∨ (x - 1 = 0 ∧ y = 0) ∨ (x + 1 = 0 ∧ y = 0) ∨ (x = 0 ∧ y - 1 = 0) ∨ (x = 0 ∧ y + 1 = 0) by omega)]
    decide
  by_cases h4 : x = 0 ∧ y + 1 = 0
  · rw [decide_eq_false (show ¬ (x = 0 ∧ y = 0) by omega), decide_eq_false (show ¬ (x - 1 = 0 ∧ y = 0) by omega), decide_eq_false (show ¬ (x + 1 = 0 ∧ y = 0) by omega), decide_eq_false (show ¬ (x = 0 ∧ y - 1 = 0) by omega), decide_eq_true h4, decide_eq_true (show (x = 0 ∧ y = 0) ∨ (x - 1 = 0 ∧ y = 0) ∨ (x + 1 = 0 ∧ y = 0) ∨ (x = 0 ∧ y - 1 = 0) ∨ (x = 0 ∧ y + 1 = 0) by omega)]
    decide
  rw [decide_eq_false h0, decide_eq_false h1, decide_eq_false h2, decide_eq_false h3, decide_eq_false h4, decide_eq_false (show ¬ ((x = 0 ∧ y = 0) ∨ (x - 1 = 0 ∧ y = 0) ∨ (x + 1 = 0 ∧ y = 0) ∨ (x = 0 ∧ y - 1 = 0) ∨ (x = 0 ∧ y + 1 = 0)) by omega)]
  decide

/-- Entry `k` of a row. -/
def qnth : List (Option Bool) → ℕ → Option Bool
  | [], _ => none
  | a :: _, 0 => a
  | _ :: L, n + 1 => qnth L n

/-- Row `y` of a table. -/
def qrow : List (List (Option Bool)) → ℕ → List (Option Bool)
  | [], _ => []
  | a :: _, 0 => a
  | _ :: L, n + 1 => qrow L n

/-- A table lists cells in tip coordinates: entry `k` of row `y` is the value of the cell `(t - k, y)`, if listed. -/
def qlook (T : List (List (Option Bool))) (k y : ℕ) : Option Bool := qnth (qrow T y) k

/-- All cells listed in the table `T` have the listed values at time `t`. -/
def QH (t : ℕ) (T : List (List (Option Bool))) : Prop :=
  ∀ k y : ℕ, ∀ v : Bool, k < 20 → y < 11 → qlook T k y = some v →
    state t ((t : ℤ) - (k : ℤ)) (y : ℤ) = v

lemma q_get (t : ℕ) (T : List (List (Option Bool))) (H : QH t T) (k y : ℕ) (v : Bool) (hk : k < 20) (hy : y < 11)
    (h : qlook T k y = some v) (k' y' : ℤ) (ek : k' = (k : ℤ)) (ey : y' = (y : ℤ)) :
    ∀ x : ℤ, x = (t : ℤ) - k' → state t x y' = v := by
  intro x hx
  subst hx
  subst ek
  subst ey
  exact H k y v hk hy h

/-- What a table says about the cell `(t - k, y)`: cells beyond the edge of the light cone are ON. -/
def qsrc (T : List (List (Option Bool))) (k y : ℕ) : Option Bool :=
  if k < y then some true else if k < 20 ∧ y < 11 then qlook T k y else none

lemma qsrc_ok (t : ℕ) (ht : 1 ≤ t) (T : List (List (Option Bool))) (H : QH t T) (k y : ℕ) (b : Bool)
    (h : qsrc T k y = some b) : state t ((t : ℤ) - (k : ℤ)) (y : ℤ) = b := by
  unfold qsrc at h
  by_cases h1 : k < y
  · rw [if_pos h1] at h
    cases h
    exact q_far t ht _ _ (by omega)
  · rw [if_neg h1] at h
    by_cases h2 : k < 20 ∧ y < 11
    · rw [if_pos h2] at h
      exact H k y b h2.1 h2.2 h
    · rw [if_neg h2] at h
      cases h

/-- The cell `(t + 1 - k, y)`. -/
def qs1 (T : List (List (Option Bool))) (k y : ℕ) : Option Bool :=
  if k = 0 then some true else qsrc T (k - 1) y

lemma qs1_ok (t : ℕ) (ht : 1 ≤ t) (T : List (List (Option Bool))) (H : QH t T) (k y : ℕ) (b : Bool)
    (h : qs1 T k y = some b) : state t ((t : ℤ) + 1 - (k : ℤ)) (y : ℤ) = b := by
  unfold qs1 at h
  by_cases h1 : k = 0
  · rw [if_pos h1] at h
    cases h
    exact q_far t ht _ _ (by omega)
  · rw [if_neg h1] at h
    rw [show (t : ℤ) + 1 - (k : ℤ) = (t : ℤ) - ((k - 1 : ℕ) : ℤ) by omega]
    exact qsrc_ok t ht T H (k - 1) y b h

/-- The cell `(t + 2 - k, y)`. -/
def qs2 (T : List (List (Option Bool))) (k y : ℕ) : Option Bool :=
  if k < 2 then some true else qsrc T (k - 2) y

lemma qs2_ok (t : ℕ) (ht : 1 ≤ t) (T : List (List (Option Bool))) (H : QH t T) (k y : ℕ) (b : Bool)
    (h : qs2 T k y = some b) : state t ((t : ℤ) + 2 - (k : ℤ)) (y : ℤ) = b := by
  unfold qs2 at h
  by_cases h1 : k < 2
  · rw [if_pos h1] at h
    cases h
    exact q_far t ht _ _ (by omega)
  · rw [if_neg h1] at h
    rw [show (t : ℤ) + 2 - (k : ℤ) = (t : ℤ) - ((k - 2 : ℕ) : ℤ) by omega]
    exact qsrc_ok t ht T H (k - 2) y b h

/-- The possible values of a cell. -/
def qcand : Option Bool → List Bool
  | none => [false, true]
  | some b => [b]

lemma qcand_mem (o : Option Bool) (b : Bool) (h : ∀ b' : Bool, o = some b' → b = b') : b ∈ qcand o := by
  cases o with
  | none => cases b <;> simp [qcand]
  | some c =>
    rw [h c rfl]
    simp [qcand]

/-- The new value is `v` whatever the unknown cells are (cell off the axis). -/
def qf5 (c l r d u : Option Bool) (v : Bool) : Bool :=
  (qcand c).all fun c' => (qcand l).all fun l' => (qcand r).all fun r' => (qcand d).all fun d' =>
    (qcand u).all fun u' => nx c' l' r' d' u' == v

/-- The new value is `v` whatever the unknown cells are (axis cell: the two vertical neighbours are equal). -/
def qf4 (c l r u : Option Bool) (v : Bool) : Bool :=
  (qcand c).all fun c' => (qcand l).all fun l' => (qcand r).all fun r' =>
    (qcand u).all fun u' => nx c' l' r' u' u' == v

lemma qf5_ok (c l r d u : Option Bool) (v : Bool) (C L R D U : Bool)
    (hc : ∀ b : Bool, c = some b → C = b) (hl : ∀ b : Bool, l = some b → L = b)
    (hr : ∀ b : Bool, r = some b → R = b) (hd : ∀ b : Bool, d = some b → D = b)
    (hu : ∀ b : Bool, u = some b → U = b) (h : qf5 c l r d u v = true) : nx C L R D U = v := by
  unfold qf5 at h
  have h1 := List.all_eq_true.mp h C (qcand_mem c C hc)
  have h2 := List.all_eq_true.mp h1 L (qcand_mem l L hl)
  have h3 := List.all_eq_true.mp h2 R (qcand_mem r R hr)
  have h4 := List.all_eq_true.mp h3 D (qcand_mem d D hd)
  have h5 := List.all_eq_true.mp h4 U (qcand_mem u U hu)
  exact eq_of_beq h5

lemma qf4_ok (c l r u : Option Bool) (v : Bool) (C L R U : Bool)
    (hc : ∀ b : Bool, c = some b → C = b) (hl : ∀ b : Bool, l = some b → L = b)
    (hr : ∀ b : Bool, r = some b → R = b)
    (hu : ∀ b : Bool, u = some b → U = b) (h : qf4 c l r u v = true) : nx C L R U U = v := by
  unfold qf4 at h
  have h1 := List.all_eq_true.mp h C (qcand_mem c C hc)
  have h2 := List.all_eq_true.mp h1 L (qcand_mem l L hl)
  have h3 := List.all_eq_true.mp h2 R (qcand_mem r R hr)
  have h5 := List.all_eq_true.mp h3 U (qcand_mem u U hu)
  exact eq_of_beq h5

/-- The table `T` at time `t` forces the value `v` of the cell `(t + 1 - k, y)` at time `t + 1`. -/
def qok (T : List (List (Option Bool))) (k y : ℕ) (v : Bool) : Bool :=
  if y = 0 then qf4 (qs1 T k 0) (qsrc T k 0) (qs2 T k 0) (qs1 T k 1) v
  else qf5 (qs1 T k y) (qsrc T k y) (qs2 T k y) (qs1 T k (y - 1)) (qs1 T k (y + 1)) v

lemma qok_ok (t : ℕ) (ht : 1 ≤ t) (T : List (List (Option Bool))) (H : QH t T) (k y : ℕ) (v : Bool)
    (h : qok T k y v = true) : state (t + 1) (((t + 1 : ℕ) : ℤ) - (k : ℤ)) (y : ℤ) = v := by
  have e1 : ((t + 1 : ℕ) : ℤ) - (k : ℤ) = (t : ℤ) + 1 - (k : ℤ) := by push_cast; ring
  have e2 : (t : ℤ) + 1 - (k : ℤ) - 1 = (t : ℤ) - (k : ℤ) := by ring
  have e3 : (t : ℤ) + 1 - (k : ℤ) + 1 = (t : ℤ) + 2 - (k : ℤ) := by ring
  rw [q_succ, e1, e2, e3]
  unfold qok at h
  by_cases hy : y = 0
  · rw [if_pos hy] at h
    have hD : ∀ X : ℤ, state t X ((y : ℤ) - 1) = state t X ((1 : ℕ) : ℤ) := by
      intro X
      rw [show (y : ℤ) - 1 = -((1 : ℕ) : ℤ) by omega]
      exact q_symY t X _
    have hU : (y : ℤ) + 1 = ((1 : ℕ) : ℤ) := by omega
    have hY : (y : ℤ) = ((0 : ℕ) : ℤ) := by omega
    rw [hD, hU, hY]
    exact qf4_ok _ _ _ _ v _ _ _ _ (fun b hb => (qs1_ok t ht T H k 0 b hb))
      (fun b hb => (qsrc_ok t ht T H k 0 b hb)) (fun b hb => (qs2_ok t ht T H k 0 b hb))
      (fun b hb => (qs1_ok t ht T H k 1 b hb)) h
  · rw [if_neg hy] at h
    have hD : (y : ℤ) - 1 = ((y - 1 : ℕ) : ℤ) := by omega
    have hU : (y : ℤ) + 1 = ((y + 1 : ℕ) : ℤ) := by omega
    rw [hD, hU]
    exact qf5_ok _ _ _ _ _ v _ _ _ _ _ (fun b hb => (qs1_ok t ht T H k y b hb))
      (fun b hb => (qsrc_ok t ht T H k y b hb)) (fun b hb => (qs2_ok t ht T H k y b hb))
      (fun b hb => (qs1_ok t ht T H k (y - 1) b hb)) (fun b hb => (qs1_ok t ht T H k (y + 1) b hb)) h

/-- `p k` holds for all `k < n`. -/
def qall (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => p n && qall p n

lemma qall_ok (p : ℕ → Bool) (n : ℕ) (h : qall p n = true) : ∀ k : ℕ, k < n → p k = true := by
  induction n with
  | zero =>
    intro k hk
    omega
  | succ n ih =>
    intro k hk
    have h' : (p n && qall p n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases (by omega : k = n ∨ k < n) with h2 | h2
    · rw [h2]
      exact h'.1
    · exact ih h'.2 k h2

def qm (T : List (List (Option Bool))) (k y : ℕ) : Option Bool → Bool
  | some v => qok T k y v
  | none => true

/-- Every cell listed in `T'` is forced by the table `T` one step earlier. -/
def qchk (T T' : List (List (Option Bool))) : Bool :=
  qall (fun y => qall (fun k => qm T k y (qlook T' k y)) 20) 11

/-- The step: a table at time `t` forces a table at time `t + 1`, whatever the cells not listed are. -/
lemma q_step (t : ℕ) (ht : 1 ≤ t) (T T' : List (List (Option Bool))) (H : QH t T) (h : qchk T T' = true) :
    QH (t + 1) T' := by
  intro k y v hk hy hl
  have h0 : qall (fun k => qm T k y (qlook T' k y)) 20 = true := qall_ok _ _ h y hy
  have h1 : qm T k y (qlook T' k y) = true := qall_ok _ _ h0 k hk
  rw [hl] at h1
  exact qok_ok t ht T H k y v h1

/-- Stage 1 in tip coordinates. -/
def q1v (k y : ℕ) : Bool := !decide ((y = 0 ∧ k ≤ 2) ∨ (y = 1 ∧ k = 1))

def qm1 (k y : ℕ) : Option Bool → Bool
  | some v => v == q1v k y
  | none => true

lemma q_H1 (T : List (List (Option Bool)))
    (h : qall (fun y => qall (fun k => qm1 k y (qlook T k y)) 20) 11 = true) : QH (0 + 1) T := by
  intro k y v hk hy hl
  have h0 : qall (fun k => qm1 k y (qlook T k y)) 20 = true := qall_ok _ _ h y hy
  have h1 : qm1 k y (qlook T k y) = true := qall_ok _ _ h0 k hk
  rw [hl] at h1
  have h2 : v = q1v k y := eq_of_beq h1
  rw [h2, q_s1 0 rfl]
  unfold q1v
  congr 1
  exact decide_eq_decide.mpr (by push_cast; omega)

/-- The tip at times `t ≡ 0 (mod 16)`, `t ≥ 19`: entry `k` of row `y` is the cell `(t - k, y)`. -/
def Tip0L : List (List (Option Bool)) :=
  [[some false, some false, some true, some false, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false, some false, some false],
   [none, some true, some false, some false, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false, some false, some false],
   [none, none, some true, some false, some true, some false, some false, some true, some false, some true, none, some false, some false, some false, some true, some true, some false],
   [none, none, none, some true, some false, some false, some false, some false, some false, some false, none, some true, some false, some false, some false],
   [none, none, none, none, some true, some false, some true, some false, some true, some false, none, none, none, some false, some true, some false],
   [none, none, none, none, none, some true, some false, some false, some false, some false, some false, none, none, none, some false],
   [none, none, none, none, none, none, some true, some false, some true, some false],
   [none, none, none, none, none, none, none, some true, some false, some false],
   [none, none, none, none, none, none, none, none, some true]]

def Tip0 (t : ℕ) : Prop := QH t Tip0L

/-- The tip at times `t ≡ 1 (mod 16)`, `t ≥ 19`: entry `k` of row `y` is the cell `(t - k, y)`. -/
def Tip1L : List (List (Option Bool)) :=
  [[some false, some false, some false, some false, some false, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true],
   [none, some false, some true, some false, some true, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false, some false],
   [none, none, some true, some true, some false, some false, some false, some false, some false, some false, some true, none, some false, some true, some false, some true, some true],
   [none, none, none, some true, some true, some false, some true, some false, some false, some false, some false, none, none, some false, some true, some false],
   [none, none, none, none, some true, some true, some false, some false, some false, some false, some false, none, none, none, some false, some false],
   [none, none, none, none, none, some true, some true, some false, some true, some false, some true],
   [none, none, none, none, none, none, some true, some true, some false, some false, some false],
   [none, none, none, none, none, none, none, some true, some true, some false],
   [none, none, none, none, none, none, none, none, some true]]

def Tip1 (t : ℕ) : Prop := QH t Tip1L

/-- The tip at times `t ≡ 2 (mod 16)`, `t ≥ 19`: entry `k` of row `y` is the cell `(t - k, y)`. -/
def Tip2L : List (List (Option Bool)) :=
  [[some false, some false, some true, some false, some true, some false, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false],
   [none, some true, some false, some true, some false, some false, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false],
   [none, none, some false, some true, some true, some false, some true, some false, some true, some true, some false, none, none, none, some false, some true, some true],
   [none, none, none, some true, some true, some true, some false, some false, some false, some true, some true, some false, none, none, none, some false, some false],
   [none, none, none, none, some true, some true, some true, some false, some true, some false, some true],
   [none, none, none, none, none, some true, some true, some true, some false, some false, some false],
   [none, none, none, none, none, none, some true, some true, some true, some false, some true, some false],
   [none, none, none, none, none, none, none, some true, some true, none, some false],
   [none, none, none, none, none, none, none, none, some true]]

def Tip2 (t : ℕ) : Prop := QH t Tip2L

/-- The tip at times `t ≡ 3 (mod 16)`, `t ≥ 19`: entry `k` of row `y` is the cell `(t - k, y)`. -/
def Tip3L : List (List (Option Bool)) :=
  [[some false, some false, some false, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true],
   [none, some false, some true, some false, some true, some false, some true, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true],
   [none, none, some false, some false, some false, some true, some false, some false, some false, some true, some true, some false, none, none, none, some false, some true],
   [none, none, none, some false, some true, some true, some true, some false, some true, some false, some true, some true, none, none, none, none, some false],
   [none, none, none, none, some true, some true, some true, some true, some false, some false, some false, some true],
   [none, none, none, none, none, some true, some true, some true, some true, some false, some true, some false],
   [none, none, none, none, none, none, some true, some true, some true, some true, some false, some false],
   [none, none, none, none, none, none, none, some true, some true],
   [none, none, none, none, none, none, none, none, some true]]

def Tip3 (t : ℕ) : Prop := QH t Tip3L

/-- The tip at times `t ≡ 4 (mod 16)`, `t ≥ 19`: entry `k` of row `y` is the cell `(t - k, y)`. -/
def Tip4L : List (List (Option Bool)) :=
  [[some false, some false, some true, some false, some false, some true, some false, some false, some false, some true, some false, some false, some false, some true, some false, some true, some false],
   [none, some true, some false, some false, some false, some true, some false, some false, some false, some true, some false, some false, some false, some true, some false, some true, some false],
   [none, none, some true, some false, some true, some false, some true, some false, some true, some false, some true, some true, some false, none, none, none, some false],
   [none, none, none, some true, some false, some true, some true, some true, some false, some false, some false, some true],
   [none, none, none, none, some false, some true, some true, some true, some true, some false, some true, some false, some true],
   [none, none, none, none, none, some true, some true, some true, some true, some true, some false, some false, some false],
   [none, none, none, none, none, none, some true, some true, some true, some true, some true, some false],
   [none, none, none, none, none, none, none, some true, some true],
   [none, none, none, none, none, none, none, none, some true]]

def Tip4 (t : ℕ) : Prop := QH t Tip4L

/-- The tip at times `t ≡ 5 (mod 16)`, `t ≥ 19`: entry `k` of row `y` is the cell `(t - k, y)`. -/
def Tip5L : List (List (Option Bool)) :=
  [[some false, some false, some false, some false, some false, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true],
   [none, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some false, some false, some true, some false, some true],
   [none, none, some true, some true, some false, some false, some true, some true, some false, some false, some false, some true, some true, some false],
   [none, none, none, some true, some true, some false, some true, some true, some true, some false, some true, some false, some true],
   [none, none, none, none, some false, some false, some false, some true, some true, some true, some false, some false, some false],
   [none, none, none, none, none, some false, some true, some true, some true, some true, some true, some false, some true, some false],
   [none, none, none, none, none, none, some true, some true, some true, some true, none, none, some false],
   [none, none, none, none, none, none, none, some true],
   [none, none, none, none, none, none, none, none, some true]]

def Tip5 (t : ℕ) : Prop := QH t Tip5L

/-- The tip at times `t ≡ 6 (mod 16)`, `t ≥ 19`: entry `k` of row `y` is the cell `(t - k, y)`. -/
def Tip6L : List (List (Option Bool)) :=
  [[some false, some false, some true, some false, some true, some false, some false, some true, some false, some true, some false, some true, some false, some false, some false, some true, some false],
   [none, some true, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false, some false, some false, some true, some false],
   [none, none, some false, some true, some true, some false, some false, some false, some true, some false, some true, some false, some true, some true, some false],
   [none, none, none, some true, some true, some true, some false, some true, some true, some true, some false, some false, some false, some true],
   [none, none, none, none, some false, some false, some true, some false, some false, none, none, some false, some true, some false],
   [none, none, none, none, none, some true, some false, some true, some true, some true, some true, some true, some false, some false],
   [none, none, none, none, none, none, some false, none, some true],
   [none, none, none, none, none, none, none, some true],
   [none, none, none, none, none, none, none, none, some true]]

def Tip6 (t : ℕ) : Prop := QH t Tip6L

/-- The tip at times `t ≡ 7 (mod 16)`, `t ≥ 19`: entry `k` of row `y` is the cell `(t - k, y)`. -/
def Tip7L : List (List (Option Bool)) :=
  [[some false, some false, some false, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true],
   [none, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some false, some false, some true],
   [none, none, some false, some false, some false, some true, some false, some true, some false, some true, some true, some false, some false, some true, some true, some false],
   [none, none, none, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true],
   [none, none, none, none, some false, some false, some false, some false, some false, some false, none, none, some false, some false, some false],
   [none, none, none, none, none, some false, some true, some false, some true, some false, none, none, some true, some false],
   [none, none, none, none, none, none, some false, some false, some false],
   [none, none, none, none, none, none, none, some false],
   [none, none, none, none, none, none, none, none, some true]]

def Tip7 (t : ℕ) : Prop := QH t Tip7L

/-- The tip at times `t ≡ 8 (mod 16)`, `t ≥ 19`: entry `k` of row `y` is the cell `(t - k, y)`. -/
def Tip8L : List (List (Option Bool)) :=
  [[some false, some false, some true, some false, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false, some false, some false],
   [none, some true, some false, some false, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false, some false, some false],
   [none, none, some true, some false, some true, some false, some false, some true, some false, some true, none, some false, some false, some false, some true, some true, some false],
   [none, none, none, some true, some false, some false, some false, some false, some false, some false, none, some true, some false, some false, some false],
   [none, none, none, none, some true, some false, some true, some false, some true, some false, none, none, none, some false, some true, some false],
   [none, none, none, none, none, some true, some false, some false, some false, some false, some false, none, none, none, some false],
   [none, none, none, none, none, none, some true, some false, some true, some false],
   [none, none, none, none, none, none, none, some true, some false],
   [none, none, none, none, none, none, none, none, some false]]

def Tip8 (t : ℕ) : Prop := QH t Tip8L

/-- The tip at times `t ≡ 9 (mod 16)`, `t ≥ 19`: entry `k` of row `y` is the cell `(t - k, y)`. -/
def Tip9L : List (List (Option Bool)) :=
  [[some false, some false, some false, some false, some false, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true],
   [none, some false, some true, some false, some true, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false, some false],
   [none, none, some true, some true, some false, some false, some false, some false, some false, some false, some true, none, some false, some true, some false, some true, some true],
   [none, none, none, some true, some true, some false, some true, some false, some false, some false, some false, none, none, some false, some true, some false],
   [none, none, none, none, some true, some true, some false, some false, some false, some false, some false, none, none, none, some false, some false],
   [none, none, none, none, none, some true, some true, some false, some true, some false, some true],
   [none, none, none, none, none, none, some true, some true, some false, some false, some false],
   [none, none, none, none, none, none, none, some true, some true, some false],
   [none, none, none, none, none, none, none, none, some false]]

def Tip9 (t : ℕ) : Prop := QH t Tip9L

/-- The tip at times `t ≡ 10 (mod 16)`, `t ≥ 19`: entry `k` of row `y` is the cell `(t - k, y)`. -/
def Tip10L : List (List (Option Bool)) :=
  [[some false, some false, some true, some false, some true, some false, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false],
   [none, some true, some false, some true, some false, some false, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false],
   [none, none, some false, some true, some true, some false, some true, some false, some true, some true, some false, none, none, none, some false, some true, some true],
   [none, none, none, some true, some true, some true, some false, some false, some false, some true, some true, some false, none, none, none, some false, some false],
   [none, none, none, none, some true, some true, some true, some false, some true, some false, some true],
   [none, none, none, none, none, some true, some true, some true, some false, some false, some false],
   [none, none, none, none, none, none, some true, some true, some true, some false, some true, some false],
   [none, none, none, none, none, none, none, some true, some true, some true, some false],
   [none, none, none, none, none, none, none, none, some false]]

def Tip10 (t : ℕ) : Prop := QH t Tip10L

/-- The tip at times `t ≡ 11 (mod 16)`, `t ≥ 19`: entry `k` of row `y` is the cell `(t - k, y)`. -/
def Tip11L : List (List (Option Bool)) :=
  [[some false, some false, some false, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true],
   [none, some false, some true, some false, some true, some false, some true, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true],
   [none, none, some false, some false, some false, some true, some false, some false, some false, some true, some true, some false, none, none, none, some false, some true],
   [none, none, none, some false, some true, some true, some true, some false, some true, some false, some true, some true, none, none, none, none, some false],
   [none, none, none, none, some true, some true, some true, some true, some false, some false, some false, some true],
   [none, none, none, none, none, some true, some true, some true, some true, some false, some true, some false],
   [none, none, none, none, none, none, some true, some true, some true, some true, some false, some false],
   [none, none, none, none, none, none, none, some true, some true, some false],
   [none, none, none, none, none, none, none, none, some false]]

def Tip11 (t : ℕ) : Prop := QH t Tip11L

/-- The tip at times `t ≡ 12 (mod 16)`, `t ≥ 19`: entry `k` of row `y` is the cell `(t - k, y)`. -/
def Tip12L : List (List (Option Bool)) :=
  [[some false, some false, some true, some false, some false, some true, some false, some false, some false, some true, some false, some false, some false, some true, some false, some true, some false],
   [none, some true, some false, some false, some false, some true, some false, some false, some false, some true, some false, some false, some false, some true, some false, some true, some false],
   [none, none, some true, some false, some true, some false, some true, some false, some true, some false, some true, some true, some false, none, none, none, some false],
   [none, none, none, some true, some false, some true, some true, some true, some false, some false, some false, some true],
   [none, none, none, none, some false, some true, some true, some true, some true, some false, some true, some false, some true],
   [none, none, none, none, none, some true, some true, some true, some true, some true, some false, some false, some false],
   [none, none, none, none, none, none, some true, some true, some true, some true, some true, some false],
   [none, none, none, none, none, none, none, some true, some true, some true],
   [none, none, none, none, none, none, none, none, some false]]

def Tip12 (t : ℕ) : Prop := QH t Tip12L

/-- The tip at times `t ≡ 13 (mod 16)`, `t ≥ 19`: entry `k` of row `y` is the cell `(t - k, y)`. -/
def Tip13L : List (List (Option Bool)) :=
  [[some false, some false, some false, some false, some false, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true],
   [none, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some false, some false, some true, some false, some true],
   [none, none, some true, some true, some false, some false, some true, some true, some false, some false, some false, some true, some true, some false],
   [none, none, none, some true, some true, some false, some true, some true, some true, some false, some true, some false, some true],
   [none, none, none, none, some false, some false, some false, some true, some true, some true, some false, some false, some false],
   [none, none, none, none, none, some false, some true, some true, some true, some true, some true, some false, some true, some false],
   [none, none, none, none, none, none, some true, some true, some true, some true, none, none, some false],
   [none, none, none, none, none, none, none, some true, some true, some false],
   [none, none, none, none, none, none, none, none, some false]]

def Tip13 (t : ℕ) : Prop := QH t Tip13L

/-- The tip at times `t ≡ 14 (mod 16)`, `t ≥ 19`: entry `k` of row `y` is the cell `(t - k, y)`. -/
def Tip14L : List (List (Option Bool)) :=
  [[some false, some false, some true, some false, some true, some false, some false, some true, some false, some true, some false, some true, some false, some false, some false, some true, some false],
   [none, some true, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false, some false, some false, some true, some false],
   [none, none, some false, some true, some true, some false, some false, some false, some true, some false, some true, some false, some true, some true, some false],
   [none, none, none, some true, some true, some true, some false, some true, some true, some true, some false, some false, some false, some true],
   [none, none, none, none, some false, some false, some true, some false, some false, none, none, some false, some true, some false],
   [none, none, none, none, none, some true, some false, some true, none, some true, some true, some true, some false, some false],
   [none, none, none, none, none, none, some false, some true, some true],
   [none, none, none, none, none, none, none, some true, some true, some true],
   [none, none, none, none, none, none, none, none, some false]]

def Tip14 (t : ℕ) : Prop := QH t Tip14L

/-- The tip at times `t ≡ 15 (mod 16)`, `t ≥ 19`: entry `k` of row `y` is the cell `(t - k, y)`. -/
def Tip15L : List (List (Option Bool)) :=
  [[some false, some false, some false, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true],
   [none, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some false, some false, some true],
   [none, none, some false, some false, some false, some true, some false, some true, some false, some true, some true, some false, some false, some true, some true, some false],
   [none, none, none, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true],
   [none, none, none, none, some false, some false, some false, some false, some false, some false, none, none, some false, some false, some false],
   [none, none, none, none, none, some false, some true, some false, some true, some false, none, none, some true, some false],
   [none, none, none, none, none, none, some false, some false, some false],
   [none, none, none, none, none, none, none, some false, some true, some false],
   [none, none, none, none, none, none, none, none, some false]]

def Tip15 (t : ℕ) : Prop := QH t Tip15L

/-- The tip at `t ≡ 0` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip0 (t : ℕ) (hp : 1 ≤ t) (H : Tip0 t) : Tip1 (t + 1) :=
  q_step t hp Tip0L Tip1L H (by decide)

/-- The tip at `t ≡ 1` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip1 (t : ℕ) (hp : 1 ≤ t) (H : Tip1 t) : Tip2 (t + 1) :=
  q_step t hp Tip1L Tip2L H (by decide)

/-- The tip at `t ≡ 2` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip2 (t : ℕ) (hp : 1 ≤ t) (H : Tip2 t) : Tip3 (t + 1) :=
  q_step t hp Tip2L Tip3L H (by decide)

/-- The tip at `t ≡ 3` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip3 (t : ℕ) (hp : 1 ≤ t) (H : Tip3 t) : Tip4 (t + 1) :=
  q_step t hp Tip3L Tip4L H (by decide)

/-- The tip at `t ≡ 4` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip4 (t : ℕ) (hp : 1 ≤ t) (H : Tip4 t) : Tip5 (t + 1) :=
  q_step t hp Tip4L Tip5L H (by decide)

/-- The tip at `t ≡ 5` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip5 (t : ℕ) (hp : 1 ≤ t) (H : Tip5 t) : Tip6 (t + 1) :=
  q_step t hp Tip5L Tip6L H (by decide)

/-- The tip at `t ≡ 6` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip6 (t : ℕ) (hp : 1 ≤ t) (H : Tip6 t) : Tip7 (t + 1) :=
  q_step t hp Tip6L Tip7L H (by decide)

/-- The tip at `t ≡ 7` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip7 (t : ℕ) (hp : 1 ≤ t) (H : Tip7 t) : Tip8 (t + 1) :=
  q_step t hp Tip7L Tip8L H (by decide)

/-- The tip at `t ≡ 8` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip8 (t : ℕ) (hp : 1 ≤ t) (H : Tip8 t) : Tip9 (t + 1) :=
  q_step t hp Tip8L Tip9L H (by decide)

/-- The tip at `t ≡ 9` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip9 (t : ℕ) (hp : 1 ≤ t) (H : Tip9 t) : Tip10 (t + 1) :=
  q_step t hp Tip9L Tip10L H (by decide)

/-- The tip at `t ≡ 10` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip10 (t : ℕ) (hp : 1 ≤ t) (H : Tip10 t) : Tip11 (t + 1) :=
  q_step t hp Tip10L Tip11L H (by decide)

/-- The tip at `t ≡ 11` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip11 (t : ℕ) (hp : 1 ≤ t) (H : Tip11 t) : Tip12 (t + 1) :=
  q_step t hp Tip11L Tip12L H (by decide)

/-- The tip at `t ≡ 12` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip12 (t : ℕ) (hp : 1 ≤ t) (H : Tip12 t) : Tip13 (t + 1) :=
  q_step t hp Tip12L Tip13L H (by decide)

/-- The tip at `t ≡ 13` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip13 (t : ℕ) (hp : 1 ≤ t) (H : Tip13 t) : Tip14 (t + 1) :=
  q_step t hp Tip13L Tip14L H (by decide)

/-- The tip at `t ≡ 14` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip14 (t : ℕ) (hp : 1 ≤ t) (H : Tip14 t) : Tip15 (t + 1) :=
  q_step t hp Tip14L Tip15L H (by decide)

/-- The tip at `t ≡ 15` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip15 (t : ℕ) (hp : 1 ≤ t) (H : Tip15 t) : Tip0 (t + 1) :=
  q_step t hp Tip15L Tip0L H (by decide)

/-- The rows `y = 0, 1, 2` behind the tip at even times: the cell `(x, y)` with `x + w ≤ t` has a value that depends only on `x mod 8` (only the classes that force themselves are listed). -/
def InE (t : ℕ) (w : ℤ) : Prop :=
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 0 → state t x 0 = false) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 1 → state t x 0 = false) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 2 → state t x 0 = false) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 3 → state t x 0 = true) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 4 → state t x 0 = false) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 5 → state t x 0 = true) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 6 → state t x 0 = false) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 7 → state t x 0 = true) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 0 → state t x 1 = false) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 1 → state t x 1 = false) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 2 → state t x 1 = false) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 3 → state t x 1 = true) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 4 → state t x 1 = false) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 5 → state t x 1 = true) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 6 → state t x 1 = false) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 7 → state t x 1 = true) ∧
  (∀ x : ℤ, 5 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 0 → state t x 2 = false) ∧
  (∀ x : ℤ, 5 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 1 → state t x 2 = true) ∧
  (∀ x : ℤ, 5 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 2 → state t x 2 = true) ∧
  (∀ x : ℤ, 5 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 3 → state t x 2 = true) ∧
  (∀ x : ℤ, 5 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 4 → state t x 2 = false) ∧
  (∀ x : ℤ, 5 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 2 → state t x 3 = false) ∧
  (∀ x : ℤ, 5 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 3 → state t x 3 = false)

/-- The cells at the origin at even times. -/
def OrE (t : ℕ) : Prop :=
  state t 0 0 = true ∧
  state t 1 0 = false ∧
  state t 2 0 = false ∧
  state t 3 0 = true ∧
  state t 0 1 = false ∧
  state t 1 1 = false ∧
  state t 2 1 = false ∧
  state t 3 1 = true ∧
  state t 0 2 = false ∧
  state t 1 2 = false ∧
  state t 0 3 = true ∧
  state t 1 3 = true ∧
  state t 0 4 = false ∧
  state t 1 4 = false

/-- The rows `y = 0, 1, 2` behind the tip at odd times: the cell `(x, y)` with `x + w ≤ t` has a value that depends only on `x mod 8` (only the classes that force themselves are listed). -/
def InO (t : ℕ) (w : ℤ) : Prop :=
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 0 → state t x 0 = false) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 1 → state t x 0 = true) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 2 → state t x 0 = false) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 3 → state t x 0 = true) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 4 → state t x 0 = false) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 5 → state t x 0 = true) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 6 → state t x 0 = false) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 7 → state t x 0 = true) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 0 → state t x 1 = false) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 1 → state t x 1 = false) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 2 → state t x 1 = false) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 3 → state t x 1 = true) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 4 → state t x 1 = false) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 5 → state t x 1 = true) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 6 → state t x 1 = false) ∧
  (∀ x : ℤ, 4 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 7 → state t x 1 = true) ∧
  (∀ x : ℤ, 5 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 0 → state t x 2 = false) ∧
  (∀ x : ℤ, 5 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 1 → state t x 2 = true) ∧
  (∀ x : ℤ, 5 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 2 → state t x 2 = true) ∧
  (∀ x : ℤ, 5 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 3 → state t x 2 = true) ∧
  (∀ x : ℤ, 5 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 4 → state t x 2 = false) ∧
  (∀ x : ℤ, 5 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 2 → state t x 3 = false) ∧
  (∀ x : ℤ, 5 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 3 → state t x 3 = false)

/-- The cells at the origin at odd times. -/
def OrO (t : ℕ) : Prop :=
  state t 0 0 = false ∧
  state t 1 0 = false ∧
  state t 2 0 = false ∧
  state t 3 0 = true ∧
  state t 0 1 = false ∧
  state t 1 1 = true ∧
  state t 2 1 = false ∧
  state t 3 1 = true ∧
  state t 0 2 = false ∧
  state t 1 2 = false ∧
  state t 0 3 = true ∧
  state t 1 3 = true ∧
  state t 0 4 = false ∧
  state t 1 4 = false

/-- Times `t ≡ 0 (mod 16)`: with the tip table the periodic rows reach up to `x = t - 15`. -/
lemma q_A0 (t : ℕ) (ht : t % 16 = 0) (H : Tip0 t) (hI : InE t 17) : InE t 15 := by
  have h0_16 := q_get _ Tip0L H 16 0 false (by decide) (by decide) rfl 16 0 rfl rfl
  have h0_15 := q_get _ Tip0L H 15 0 false (by decide) (by decide) rfl 15 0 rfl rfl
  have h1_16 := q_get _ Tip0L H 16 1 false (by decide) (by decide) rfl 16 1 rfl rfl
  have h1_15 := q_get _ Tip0L H 15 1 false (by decide) (by decide) rfl 15 1 rfl rfl
  have h2_16 := q_get _ Tip0L H 16 2 false (by decide) (by decide) rfl 16 2 rfl rfl
  have h2_15 := q_get _ Tip0L H 15 2 true (by decide) (by decide) rfl 15 2 rfl rfl
  unfold InE at hI ⊢
  have a0_0 := hI.1
  have a0_1 := hI.2.1
  have a0_2 := hI.2.2.1
  have a0_3 := hI.2.2.2.1
  have a0_4 := hI.2.2.2.2.1
  have a0_5 := hI.2.2.2.2.2.1
  have a0_6 := hI.2.2.2.2.2.2.1
  have a0_7 := hI.2.2.2.2.2.2.2.1
  have a1_0 := hI.2.2.2.2.2.2.2.2.1
  have a1_1 := hI.2.2.2.2.2.2.2.2.2.1
  have a1_2 := hI.2.2.2.2.2.2.2.2.2.2.1
  have a1_3 := hI.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_5 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_6 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_7 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_0 x hlo h hm
    · exact h0_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_1 x hlo h hm
    · exfalso
      omega
    · exact h0_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_0 x hlo h hm
    · exact h1_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_1 x hlo h hm
    · exfalso
      omega
    · exact h1_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_0 x hlo h hm
    · exact h2_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_1 x hlo h hm
    · exfalso
      omega
    · exact h2_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega

/-- Times `t ≡ 1 (mod 16)`: with the tip table the periodic rows reach up to `x = t - 15`. -/
lemma q_A1 (t : ℕ) (ht : t % 16 = 1) (H : Tip1 t) (hI : InO t 17) : InO t 15 := by
  have h0_16 := q_get _ Tip1L H 16 0 true (by decide) (by decide) rfl 16 0 rfl rfl
  have h0_15 := q_get _ Tip1L H 15 0 false (by decide) (by decide) rfl 15 0 rfl rfl
  have h1_16 := q_get _ Tip1L H 16 1 false (by decide) (by decide) rfl 16 1 rfl rfl
  have h1_15 := q_get _ Tip1L H 15 1 false (by decide) (by decide) rfl 15 1 rfl rfl
  have h2_16 := q_get _ Tip1L H 16 2 true (by decide) (by decide) rfl 16 2 rfl rfl
  have h2_15 := q_get _ Tip1L H 15 2 true (by decide) (by decide) rfl 15 2 rfl rfl
  have h3_15 := q_get _ Tip1L H 15 3 false (by decide) (by decide) rfl 15 3 rfl rfl
  unfold InO at hI ⊢
  have a0_0 := hI.1
  have a0_1 := hI.2.1
  have a0_2 := hI.2.2.1
  have a0_3 := hI.2.2.2.1
  have a0_4 := hI.2.2.2.2.1
  have a0_5 := hI.2.2.2.2.2.1
  have a0_6 := hI.2.2.2.2.2.2.1
  have a0_7 := hI.2.2.2.2.2.2.2.1
  have a1_0 := hI.2.2.2.2.2.2.2.2.1
  have a1_1 := hI.2.2.2.2.2.2.2.2.2.1
  have a1_2 := hI.2.2.2.2.2.2.2.2.2.2.1
  have a1_3 := hI.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_5 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_6 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_7 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_1 x hlo h hm
    · exact h0_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_2 x hlo h hm
    · exfalso
      omega
    · exact h0_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_1 x hlo h hm
    · exact h1_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_2 x hlo h hm
    · exfalso
      omega
    · exact h1_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_1 x hlo h hm
    · exact h2_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_2 x hlo h hm
    · exfalso
      omega
    · exact h2_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_2 x hlo h hm
    · exfalso
      omega
    · exact h3_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega

/-- Times `t ≡ 2 (mod 16)`: with the tip table the periodic rows reach up to `x = t - 15`. -/
lemma q_A2 (t : ℕ) (ht : t % 16 = 2) (H : Tip2 t) (hI : InE t 17) : InE t 15 := by
  have h0_16 := q_get _ Tip2L H 16 0 false (by decide) (by decide) rfl 16 0 rfl rfl
  have h0_15 := q_get _ Tip2L H 15 0 true (by decide) (by decide) rfl 15 0 rfl rfl
  have h1_16 := q_get _ Tip2L H 16 1 false (by decide) (by decide) rfl 16 1 rfl rfl
  have h1_15 := q_get _ Tip2L H 15 1 true (by decide) (by decide) rfl 15 1 rfl rfl
  have h2_16 := q_get _ Tip2L H 16 2 true (by decide) (by decide) rfl 16 2 rfl rfl
  have h2_15 := q_get _ Tip2L H 15 2 true (by decide) (by decide) rfl 15 2 rfl rfl
  have h3_16 := q_get _ Tip2L H 16 3 false (by decide) (by decide) rfl 16 3 rfl rfl
  have h3_15 := q_get _ Tip2L H 15 3 false (by decide) (by decide) rfl 15 3 rfl rfl
  unfold InE at hI ⊢
  have a0_0 := hI.1
  have a0_1 := hI.2.1
  have a0_2 := hI.2.2.1
  have a0_3 := hI.2.2.2.1
  have a0_4 := hI.2.2.2.2.1
  have a0_5 := hI.2.2.2.2.2.1
  have a0_6 := hI.2.2.2.2.2.2.1
  have a0_7 := hI.2.2.2.2.2.2.2.1
  have a1_0 := hI.2.2.2.2.2.2.2.2.1
  have a1_1 := hI.2.2.2.2.2.2.2.2.2.1
  have a1_2 := hI.2.2.2.2.2.2.2.2.2.2.1
  have a1_3 := hI.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_5 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_6 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_7 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_2 x hlo h hm
    · exact h0_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_3 x hlo h hm
    · exfalso
      omega
    · exact h0_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_2 x hlo h hm
    · exact h1_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_3 x hlo h hm
    · exfalso
      omega
    · exact h1_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_2 x hlo h hm
    · exact h2_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_3 x hlo h hm
    · exfalso
      omega
    · exact h2_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_2 x hlo h hm
    · exact h3_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_3 x hlo h hm
    · exfalso
      omega
    · exact h3_15 x h

/-- Times `t ≡ 3 (mod 16)`: with the tip table the periodic rows reach up to `x = t - 15`. -/
lemma q_A3 (t : ℕ) (ht : t % 16 = 3) (H : Tip3 t) (hI : InO t 17) : InO t 15 := by
  have h0_16 := q_get _ Tip3L H 16 0 true (by decide) (by decide) rfl 16 0 rfl rfl
  have h0_15 := q_get _ Tip3L H 15 0 false (by decide) (by decide) rfl 15 0 rfl rfl
  have h1_16 := q_get _ Tip3L H 16 1 true (by decide) (by decide) rfl 16 1 rfl rfl
  have h1_15 := q_get _ Tip3L H 15 1 false (by decide) (by decide) rfl 15 1 rfl rfl
  have h2_16 := q_get _ Tip3L H 16 2 true (by decide) (by decide) rfl 16 2 rfl rfl
  have h2_15 := q_get _ Tip3L H 15 2 false (by decide) (by decide) rfl 15 2 rfl rfl
  have h3_16 := q_get _ Tip3L H 16 3 false (by decide) (by decide) rfl 16 3 rfl rfl
  unfold InO at hI ⊢
  have a0_0 := hI.1
  have a0_1 := hI.2.1
  have a0_2 := hI.2.2.1
  have a0_3 := hI.2.2.2.1
  have a0_4 := hI.2.2.2.2.1
  have a0_5 := hI.2.2.2.2.2.1
  have a0_6 := hI.2.2.2.2.2.2.1
  have a0_7 := hI.2.2.2.2.2.2.2.1
  have a1_0 := hI.2.2.2.2.2.2.2.2.1
  have a1_1 := hI.2.2.2.2.2.2.2.2.2.1
  have a1_2 := hI.2.2.2.2.2.2.2.2.2.2.1
  have a1_3 := hI.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_5 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_6 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_7 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_3 x hlo h hm
    · exact h0_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_4 x hlo h hm
    · exfalso
      omega
    · exact h0_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_3 x hlo h hm
    · exact h1_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_4 x hlo h hm
    · exfalso
      omega
    · exact h1_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_3 x hlo h hm
    · exact h2_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_4 x hlo h hm
    · exfalso
      omega
    · exact h2_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_3 x hlo h hm
    · exact h3_16 x h
    · exfalso
      omega

/-- Times `t ≡ 4 (mod 16)`: with the tip table the periodic rows reach up to `x = t - 15`. -/
lemma q_A4 (t : ℕ) (ht : t % 16 = 4) (H : Tip4 t) (hI : InE t 17) : InE t 15 := by
  have h0_16 := q_get _ Tip4L H 16 0 false (by decide) (by decide) rfl 16 0 rfl rfl
  have h0_15 := q_get _ Tip4L H 15 0 true (by decide) (by decide) rfl 15 0 rfl rfl
  have h1_16 := q_get _ Tip4L H 16 1 false (by decide) (by decide) rfl 16 1 rfl rfl
  have h1_15 := q_get _ Tip4L H 15 1 true (by decide) (by decide) rfl 15 1 rfl rfl
  have h2_16 := q_get _ Tip4L H 16 2 false (by decide) (by decide) rfl 16 2 rfl rfl
  unfold InE at hI ⊢
  have a0_0 := hI.1
  have a0_1 := hI.2.1
  have a0_2 := hI.2.2.1
  have a0_3 := hI.2.2.2.1
  have a0_4 := hI.2.2.2.2.1
  have a0_5 := hI.2.2.2.2.2.1
  have a0_6 := hI.2.2.2.2.2.2.1
  have a0_7 := hI.2.2.2.2.2.2.2.1
  have a1_0 := hI.2.2.2.2.2.2.2.2.1
  have a1_1 := hI.2.2.2.2.2.2.2.2.2.1
  have a1_2 := hI.2.2.2.2.2.2.2.2.2.2.1
  have a1_3 := hI.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_5 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_6 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_7 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_4 x hlo h hm
    · exact h0_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_5 x hlo h hm
    · exfalso
      omega
    · exact h0_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_4 x hlo h hm
    · exact h1_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_5 x hlo h hm
    · exfalso
      omega
    · exact h1_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_4 x hlo h hm
    · exact h2_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega

/-- Times `t ≡ 5 (mod 16)`: with the tip table the periodic rows reach up to `x = t - 15`. -/
lemma q_A5 (t : ℕ) (ht : t % 16 = 5) (H : Tip5 t) (hI : InO t 17) : InO t 15 := by
  have h0_16 := q_get _ Tip5L H 16 0 true (by decide) (by decide) rfl 16 0 rfl rfl
  have h0_15 := q_get _ Tip5L H 15 0 false (by decide) (by decide) rfl 15 0 rfl rfl
  have h1_16 := q_get _ Tip5L H 16 1 true (by decide) (by decide) rfl 16 1 rfl rfl
  have h1_15 := q_get _ Tip5L H 15 1 false (by decide) (by decide) rfl 15 1 rfl rfl
  unfold InO at hI ⊢
  have a0_0 := hI.1
  have a0_1 := hI.2.1
  have a0_2 := hI.2.2.1
  have a0_3 := hI.2.2.2.1
  have a0_4 := hI.2.2.2.2.1
  have a0_5 := hI.2.2.2.2.2.1
  have a0_6 := hI.2.2.2.2.2.2.1
  have a0_7 := hI.2.2.2.2.2.2.2.1
  have a1_0 := hI.2.2.2.2.2.2.2.2.1
  have a1_1 := hI.2.2.2.2.2.2.2.2.2.1
  have a1_2 := hI.2.2.2.2.2.2.2.2.2.2.1
  have a1_3 := hI.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_5 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_6 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_7 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_5 x hlo h hm
    · exact h0_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_6 x hlo h hm
    · exfalso
      omega
    · exact h0_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_5 x hlo h hm
    · exact h1_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_6 x hlo h hm
    · exfalso
      omega
    · exact h1_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega

/-- Times `t ≡ 6 (mod 16)`: with the tip table the periodic rows reach up to `x = t - 15`. -/
lemma q_A6 (t : ℕ) (ht : t % 16 = 6) (H : Tip6 t) (hI : InE t 17) : InE t 15 := by
  have h0_16 := q_get _ Tip6L H 16 0 false (by decide) (by decide) rfl 16 0 rfl rfl
  have h0_15 := q_get _ Tip6L H 15 0 true (by decide) (by decide) rfl 15 0 rfl rfl
  have h1_16 := q_get _ Tip6L H 16 1 false (by decide) (by decide) rfl 16 1 rfl rfl
  have h1_15 := q_get _ Tip6L H 15 1 true (by decide) (by decide) rfl 15 1 rfl rfl
  unfold InE at hI ⊢
  have a0_0 := hI.1
  have a0_1 := hI.2.1
  have a0_2 := hI.2.2.1
  have a0_3 := hI.2.2.2.1
  have a0_4 := hI.2.2.2.2.1
  have a0_5 := hI.2.2.2.2.2.1
  have a0_6 := hI.2.2.2.2.2.2.1
  have a0_7 := hI.2.2.2.2.2.2.2.1
  have a1_0 := hI.2.2.2.2.2.2.2.2.1
  have a1_1 := hI.2.2.2.2.2.2.2.2.2.1
  have a1_2 := hI.2.2.2.2.2.2.2.2.2.2.1
  have a1_3 := hI.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_5 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_6 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_7 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_6 x hlo h hm
    · exact h0_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_7 x hlo h hm
    · exfalso
      omega
    · exact h0_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_6 x hlo h hm
    · exact h1_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_7 x hlo h hm
    · exfalso
      omega
    · exact h1_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega

/-- Times `t ≡ 7 (mod 16)`: with the tip table the periodic rows reach up to `x = t - 15`. -/
lemma q_A7 (t : ℕ) (ht : t % 16 = 7) (H : Tip7 t) (hI : InO t 17) : InO t 15 := by
  have h0_16 := q_get _ Tip7L H 16 0 true (by decide) (by decide) rfl 16 0 rfl rfl
  have h0_15 := q_get _ Tip7L H 15 0 false (by decide) (by decide) rfl 15 0 rfl rfl
  have h1_16 := q_get _ Tip7L H 16 1 true (by decide) (by decide) rfl 16 1 rfl rfl
  have h1_15 := q_get _ Tip7L H 15 1 false (by decide) (by decide) rfl 15 1 rfl rfl
  have h2_15 := q_get _ Tip7L H 15 2 false (by decide) (by decide) rfl 15 2 rfl rfl
  unfold InO at hI ⊢
  have a0_0 := hI.1
  have a0_1 := hI.2.1
  have a0_2 := hI.2.2.1
  have a0_3 := hI.2.2.2.1
  have a0_4 := hI.2.2.2.2.1
  have a0_5 := hI.2.2.2.2.2.1
  have a0_6 := hI.2.2.2.2.2.2.1
  have a0_7 := hI.2.2.2.2.2.2.2.1
  have a1_0 := hI.2.2.2.2.2.2.2.2.1
  have a1_1 := hI.2.2.2.2.2.2.2.2.2.1
  have a1_2 := hI.2.2.2.2.2.2.2.2.2.2.1
  have a1_3 := hI.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_5 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_6 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_7 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_0 x hlo h hm
    · exfalso
      omega
    · exact h0_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_7 x hlo h hm
    · exact h0_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_0 x hlo h hm
    · exfalso
      omega
    · exact h1_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_7 x hlo h hm
    · exact h1_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_0 x hlo h hm
    · exfalso
      omega
    · exact h2_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega

/-- Times `t ≡ 8 (mod 16)`: with the tip table the periodic rows reach up to `x = t - 15`. -/
lemma q_A8 (t : ℕ) (ht : t % 16 = 8) (H : Tip8 t) (hI : InE t 17) : InE t 15 := by
  have h0_16 := q_get _ Tip8L H 16 0 false (by decide) (by decide) rfl 16 0 rfl rfl
  have h0_15 := q_get _ Tip8L H 15 0 false (by decide) (by decide) rfl 15 0 rfl rfl
  have h1_16 := q_get _ Tip8L H 16 1 false (by decide) (by decide) rfl 16 1 rfl rfl
  have h1_15 := q_get _ Tip8L H 15 1 false (by decide) (by decide) rfl 15 1 rfl rfl
  have h2_16 := q_get _ Tip8L H 16 2 false (by decide) (by decide) rfl 16 2 rfl rfl
  have h2_15 := q_get _ Tip8L H 15 2 true (by decide) (by decide) rfl 15 2 rfl rfl
  unfold InE at hI ⊢
  have a0_0 := hI.1
  have a0_1 := hI.2.1
  have a0_2 := hI.2.2.1
  have a0_3 := hI.2.2.2.1
  have a0_4 := hI.2.2.2.2.1
  have a0_5 := hI.2.2.2.2.2.1
  have a0_6 := hI.2.2.2.2.2.2.1
  have a0_7 := hI.2.2.2.2.2.2.2.1
  have a1_0 := hI.2.2.2.2.2.2.2.2.1
  have a1_1 := hI.2.2.2.2.2.2.2.2.2.1
  have a1_2 := hI.2.2.2.2.2.2.2.2.2.2.1
  have a1_3 := hI.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_5 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_6 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_7 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_0 x hlo h hm
    · exact h0_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_1 x hlo h hm
    · exfalso
      omega
    · exact h0_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_0 x hlo h hm
    · exact h1_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_1 x hlo h hm
    · exfalso
      omega
    · exact h1_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_0 x hlo h hm
    · exact h2_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_1 x hlo h hm
    · exfalso
      omega
    · exact h2_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega

/-- Times `t ≡ 9 (mod 16)`: with the tip table the periodic rows reach up to `x = t - 15`. -/
lemma q_A9 (t : ℕ) (ht : t % 16 = 9) (H : Tip9 t) (hI : InO t 17) : InO t 15 := by
  have h0_16 := q_get _ Tip9L H 16 0 true (by decide) (by decide) rfl 16 0 rfl rfl
  have h0_15 := q_get _ Tip9L H 15 0 false (by decide) (by decide) rfl 15 0 rfl rfl
  have h1_16 := q_get _ Tip9L H 16 1 false (by decide) (by decide) rfl 16 1 rfl rfl
  have h1_15 := q_get _ Tip9L H 15 1 false (by decide) (by decide) rfl 15 1 rfl rfl
  have h2_16 := q_get _ Tip9L H 16 2 true (by decide) (by decide) rfl 16 2 rfl rfl
  have h2_15 := q_get _ Tip9L H 15 2 true (by decide) (by decide) rfl 15 2 rfl rfl
  have h3_15 := q_get _ Tip9L H 15 3 false (by decide) (by decide) rfl 15 3 rfl rfl
  unfold InO at hI ⊢
  have a0_0 := hI.1
  have a0_1 := hI.2.1
  have a0_2 := hI.2.2.1
  have a0_3 := hI.2.2.2.1
  have a0_4 := hI.2.2.2.2.1
  have a0_5 := hI.2.2.2.2.2.1
  have a0_6 := hI.2.2.2.2.2.2.1
  have a0_7 := hI.2.2.2.2.2.2.2.1
  have a1_0 := hI.2.2.2.2.2.2.2.2.1
  have a1_1 := hI.2.2.2.2.2.2.2.2.2.1
  have a1_2 := hI.2.2.2.2.2.2.2.2.2.2.1
  have a1_3 := hI.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_5 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_6 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_7 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_1 x hlo h hm
    · exact h0_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_2 x hlo h hm
    · exfalso
      omega
    · exact h0_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_1 x hlo h hm
    · exact h1_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_2 x hlo h hm
    · exfalso
      omega
    · exact h1_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_1 x hlo h hm
    · exact h2_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_2 x hlo h hm
    · exfalso
      omega
    · exact h2_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_2 x hlo h hm
    · exfalso
      omega
    · exact h3_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega

/-- Times `t ≡ 10 (mod 16)`: with the tip table the periodic rows reach up to `x = t - 15`. -/
lemma q_A10 (t : ℕ) (ht : t % 16 = 10) (H : Tip10 t) (hI : InE t 17) : InE t 15 := by
  have h0_16 := q_get _ Tip10L H 16 0 false (by decide) (by decide) rfl 16 0 rfl rfl
  have h0_15 := q_get _ Tip10L H 15 0 true (by decide) (by decide) rfl 15 0 rfl rfl
  have h1_16 := q_get _ Tip10L H 16 1 false (by decide) (by decide) rfl 16 1 rfl rfl
  have h1_15 := q_get _ Tip10L H 15 1 true (by decide) (by decide) rfl 15 1 rfl rfl
  have h2_16 := q_get _ Tip10L H 16 2 true (by decide) (by decide) rfl 16 2 rfl rfl
  have h2_15 := q_get _ Tip10L H 15 2 true (by decide) (by decide) rfl 15 2 rfl rfl
  have h3_16 := q_get _ Tip10L H 16 3 false (by decide) (by decide) rfl 16 3 rfl rfl
  have h3_15 := q_get _ Tip10L H 15 3 false (by decide) (by decide) rfl 15 3 rfl rfl
  unfold InE at hI ⊢
  have a0_0 := hI.1
  have a0_1 := hI.2.1
  have a0_2 := hI.2.2.1
  have a0_3 := hI.2.2.2.1
  have a0_4 := hI.2.2.2.2.1
  have a0_5 := hI.2.2.2.2.2.1
  have a0_6 := hI.2.2.2.2.2.2.1
  have a0_7 := hI.2.2.2.2.2.2.2.1
  have a1_0 := hI.2.2.2.2.2.2.2.2.1
  have a1_1 := hI.2.2.2.2.2.2.2.2.2.1
  have a1_2 := hI.2.2.2.2.2.2.2.2.2.2.1
  have a1_3 := hI.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_5 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_6 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_7 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_2 x hlo h hm
    · exact h0_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_3 x hlo h hm
    · exfalso
      omega
    · exact h0_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_2 x hlo h hm
    · exact h1_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_3 x hlo h hm
    · exfalso
      omega
    · exact h1_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_2 x hlo h hm
    · exact h2_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_3 x hlo h hm
    · exfalso
      omega
    · exact h2_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_2 x hlo h hm
    · exact h3_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_3 x hlo h hm
    · exfalso
      omega
    · exact h3_15 x h

/-- Times `t ≡ 11 (mod 16)`: with the tip table the periodic rows reach up to `x = t - 15`. -/
lemma q_A11 (t : ℕ) (ht : t % 16 = 11) (H : Tip11 t) (hI : InO t 17) : InO t 15 := by
  have h0_16 := q_get _ Tip11L H 16 0 true (by decide) (by decide) rfl 16 0 rfl rfl
  have h0_15 := q_get _ Tip11L H 15 0 false (by decide) (by decide) rfl 15 0 rfl rfl
  have h1_16 := q_get _ Tip11L H 16 1 true (by decide) (by decide) rfl 16 1 rfl rfl
  have h1_15 := q_get _ Tip11L H 15 1 false (by decide) (by decide) rfl 15 1 rfl rfl
  have h2_16 := q_get _ Tip11L H 16 2 true (by decide) (by decide) rfl 16 2 rfl rfl
  have h2_15 := q_get _ Tip11L H 15 2 false (by decide) (by decide) rfl 15 2 rfl rfl
  have h3_16 := q_get _ Tip11L H 16 3 false (by decide) (by decide) rfl 16 3 rfl rfl
  unfold InO at hI ⊢
  have a0_0 := hI.1
  have a0_1 := hI.2.1
  have a0_2 := hI.2.2.1
  have a0_3 := hI.2.2.2.1
  have a0_4 := hI.2.2.2.2.1
  have a0_5 := hI.2.2.2.2.2.1
  have a0_6 := hI.2.2.2.2.2.2.1
  have a0_7 := hI.2.2.2.2.2.2.2.1
  have a1_0 := hI.2.2.2.2.2.2.2.2.1
  have a1_1 := hI.2.2.2.2.2.2.2.2.2.1
  have a1_2 := hI.2.2.2.2.2.2.2.2.2.2.1
  have a1_3 := hI.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_5 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_6 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_7 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_3 x hlo h hm
    · exact h0_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_4 x hlo h hm
    · exfalso
      omega
    · exact h0_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_3 x hlo h hm
    · exact h1_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_4 x hlo h hm
    · exfalso
      omega
    · exact h1_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_3 x hlo h hm
    · exact h2_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_4 x hlo h hm
    · exfalso
      omega
    · exact h2_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_3 x hlo h hm
    · exact h3_16 x h
    · exfalso
      omega

/-- Times `t ≡ 12 (mod 16)`: with the tip table the periodic rows reach up to `x = t - 15`. -/
lemma q_A12 (t : ℕ) (ht : t % 16 = 12) (H : Tip12 t) (hI : InE t 17) : InE t 15 := by
  have h0_16 := q_get _ Tip12L H 16 0 false (by decide) (by decide) rfl 16 0 rfl rfl
  have h0_15 := q_get _ Tip12L H 15 0 true (by decide) (by decide) rfl 15 0 rfl rfl
  have h1_16 := q_get _ Tip12L H 16 1 false (by decide) (by decide) rfl 16 1 rfl rfl
  have h1_15 := q_get _ Tip12L H 15 1 true (by decide) (by decide) rfl 15 1 rfl rfl
  have h2_16 := q_get _ Tip12L H 16 2 false (by decide) (by decide) rfl 16 2 rfl rfl
  unfold InE at hI ⊢
  have a0_0 := hI.1
  have a0_1 := hI.2.1
  have a0_2 := hI.2.2.1
  have a0_3 := hI.2.2.2.1
  have a0_4 := hI.2.2.2.2.1
  have a0_5 := hI.2.2.2.2.2.1
  have a0_6 := hI.2.2.2.2.2.2.1
  have a0_7 := hI.2.2.2.2.2.2.2.1
  have a1_0 := hI.2.2.2.2.2.2.2.2.1
  have a1_1 := hI.2.2.2.2.2.2.2.2.2.1
  have a1_2 := hI.2.2.2.2.2.2.2.2.2.2.1
  have a1_3 := hI.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_5 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_6 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_7 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_4 x hlo h hm
    · exact h0_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_5 x hlo h hm
    · exfalso
      omega
    · exact h0_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_4 x hlo h hm
    · exact h1_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_5 x hlo h hm
    · exfalso
      omega
    · exact h1_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_4 x hlo h hm
    · exact h2_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega

/-- Times `t ≡ 13 (mod 16)`: with the tip table the periodic rows reach up to `x = t - 15`. -/
lemma q_A13 (t : ℕ) (ht : t % 16 = 13) (H : Tip13 t) (hI : InO t 17) : InO t 15 := by
  have h0_16 := q_get _ Tip13L H 16 0 true (by decide) (by decide) rfl 16 0 rfl rfl
  have h0_15 := q_get _ Tip13L H 15 0 false (by decide) (by decide) rfl 15 0 rfl rfl
  have h1_16 := q_get _ Tip13L H 16 1 true (by decide) (by decide) rfl 16 1 rfl rfl
  have h1_15 := q_get _ Tip13L H 15 1 false (by decide) (by decide) rfl 15 1 rfl rfl
  unfold InO at hI ⊢
  have a0_0 := hI.1
  have a0_1 := hI.2.1
  have a0_2 := hI.2.2.1
  have a0_3 := hI.2.2.2.1
  have a0_4 := hI.2.2.2.2.1
  have a0_5 := hI.2.2.2.2.2.1
  have a0_6 := hI.2.2.2.2.2.2.1
  have a0_7 := hI.2.2.2.2.2.2.2.1
  have a1_0 := hI.2.2.2.2.2.2.2.2.1
  have a1_1 := hI.2.2.2.2.2.2.2.2.2.1
  have a1_2 := hI.2.2.2.2.2.2.2.2.2.2.1
  have a1_3 := hI.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_5 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_6 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_7 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_5 x hlo h hm
    · exact h0_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_6 x hlo h hm
    · exfalso
      omega
    · exact h0_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_5 x hlo h hm
    · exact h1_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_6 x hlo h hm
    · exfalso
      omega
    · exact h1_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega

/-- Times `t ≡ 14 (mod 16)`: with the tip table the periodic rows reach up to `x = t - 15`. -/
lemma q_A14 (t : ℕ) (ht : t % 16 = 14) (H : Tip14 t) (hI : InE t 17) : InE t 15 := by
  have h0_16 := q_get _ Tip14L H 16 0 false (by decide) (by decide) rfl 16 0 rfl rfl
  have h0_15 := q_get _ Tip14L H 15 0 true (by decide) (by decide) rfl 15 0 rfl rfl
  have h1_16 := q_get _ Tip14L H 16 1 false (by decide) (by decide) rfl 16 1 rfl rfl
  have h1_15 := q_get _ Tip14L H 15 1 true (by decide) (by decide) rfl 15 1 rfl rfl
  unfold InE at hI ⊢
  have a0_0 := hI.1
  have a0_1 := hI.2.1
  have a0_2 := hI.2.2.1
  have a0_3 := hI.2.2.2.1
  have a0_4 := hI.2.2.2.2.1
  have a0_5 := hI.2.2.2.2.2.1
  have a0_6 := hI.2.2.2.2.2.2.1
  have a0_7 := hI.2.2.2.2.2.2.2.1
  have a1_0 := hI.2.2.2.2.2.2.2.2.1
  have a1_1 := hI.2.2.2.2.2.2.2.2.2.1
  have a1_2 := hI.2.2.2.2.2.2.2.2.2.2.1
  have a1_3 := hI.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_5 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_6 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_7 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_6 x hlo h hm
    · exact h0_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_7 x hlo h hm
    · exfalso
      omega
    · exact h0_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_6 x hlo h hm
    · exact h1_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_7 x hlo h hm
    · exfalso
      omega
    · exact h1_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega

/-- Times `t ≡ 15 (mod 16)`: with the tip table the periodic rows reach up to `x = t - 15`. -/
lemma q_A15 (t : ℕ) (ht : t % 16 = 15) (H : Tip15 t) (hI : InO t 17) : InO t 15 := by
  have h0_16 := q_get _ Tip15L H 16 0 true (by decide) (by decide) rfl 16 0 rfl rfl
  have h0_15 := q_get _ Tip15L H 15 0 false (by decide) (by decide) rfl 15 0 rfl rfl
  have h1_16 := q_get _ Tip15L H 16 1 true (by decide) (by decide) rfl 16 1 rfl rfl
  have h1_15 := q_get _ Tip15L H 15 1 false (by decide) (by decide) rfl 15 1 rfl rfl
  have h2_15 := q_get _ Tip15L H 15 2 false (by decide) (by decide) rfl 15 2 rfl rfl
  unfold InO at hI ⊢
  have a0_0 := hI.1
  have a0_1 := hI.2.1
  have a0_2 := hI.2.2.1
  have a0_3 := hI.2.2.2.1
  have a0_4 := hI.2.2.2.2.1
  have a0_5 := hI.2.2.2.2.2.1
  have a0_6 := hI.2.2.2.2.2.2.1
  have a0_7 := hI.2.2.2.2.2.2.2.1
  have a1_0 := hI.2.2.2.2.2.2.2.2.1
  have a1_1 := hI.2.2.2.2.2.2.2.2.2.1
  have a1_2 := hI.2.2.2.2.2.2.2.2.2.2.1
  have a1_3 := hI.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_5 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_6 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_7 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_4 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_0 x hlo h hm
    · exfalso
      omega
    · exact h0_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a0_7 x hlo h hm
    · exact h0_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_0 x hlo h hm
    · exfalso
      omega
    · exact h1_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a1_7 x hlo h hm
    · exact h1_16 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_0 x hlo h hm
    · exfalso
      omega
    · exact h2_15 x h
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a2_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 17 ≤ (t : ℤ) ∨ x = (t : ℤ) - 16 ∨ x = (t : ℤ) - 15) with h | h | h
    · exact a3_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega

lemma q_inE_c0 (t : ℕ) (hT : 19 ≤ t) (A : InE t 15) (O : OrE t) :
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 0 → state (t + 1) x 0 = false) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 1 → state (t + 1) x 0 = true) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 2 → state (t + 1) x 0 = false) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 3 → state (t + 1) x 0 = true) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 4 → state (t + 1) x 0 = false) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 5 → state (t + 1) x 0 = true) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 6 → state (t + 1) x 0 = false) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 7 → state (t + 1) x 0 = true) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 0 → state (t + 1) x 1 = false) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 1 → state (t + 1) x 1 = false) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 2 → state (t + 1) x 1 = false) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 3 → state (t + 1) x 1 = true) := by
  unfold InE at A
  unfold OrE at O
  have a0_0 := A.1
  have a0_1 := A.2.1
  have a0_2 := A.2.2.1
  have a0_3 := A.2.2.2.1
  have a0_4 := A.2.2.2.2.1
  have a0_5 := A.2.2.2.2.2.1
  have a0_6 := A.2.2.2.2.2.2.1
  have a0_7 := A.2.2.2.2.2.2.2.1
  have a1_0 := A.2.2.2.2.2.2.2.2.1
  have a1_1 := A.2.2.2.2.2.2.2.2.2.1
  have a1_2 := A.2.2.2.2.2.2.2.2.2.2.1
  have a1_3 := A.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_4 := A.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_5 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_6 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_7 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_0 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_1 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_2 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_3 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_4 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_2 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_3 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have o0_0 := O.1
  have o0_1 := O.2.1
  have o0_2 := O.2.2.1
  have o0_3 := O.2.2.2.1
  have o1_0 := O.2.2.2.2.1
  have o1_1 := O.2.2.2.2.2.1
  have o1_2 := O.2.2.2.2.2.2.1
  have o1_3 := O.2.2.2.2.2.2.2.1
  have o2_0 := O.2.2.2.2.2.2.2.2.1
  have o2_1 := O.2.2.2.2.2.2.2.2.2.1
  have o3_0 := O.2.2.2.2.2.2.2.2.2.2.1
  have o3_1 := O.2.2.2.2.2.2.2.2.2.2.2.1
  have o4_0 := O.2.2.2.2.2.2.2.2.2.2.2.2.1
  have o4_1 := O.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_0 x (by omega) (by omega) (by omega)) (a0_7 (x - 1) (by omega) (by omega) (by omega)) (a0_1 (x + 1) (by omega) (by omega) (by omega)) (a1_0 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_1 x (by omega) (by omega) (by omega)) (a0_0 (x - 1) (by omega) (by omega) (by omega)) (a0_2 (x + 1) (by omega) (by omega) (by omega)) (a1_1 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_2 x (by omega) (by omega) (by omega)) (a0_1 (x - 1) (by omega) (by omega) (by omega)) (a0_3 (x + 1) (by omega) (by omega) (by omega)) (a1_2 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_3 x (by omega) (by omega) (by omega)) (a0_2 (x - 1) (by omega) (by omega) (by omega)) (a0_4 (x + 1) (by omega) (by omega) (by omega)) (a1_3 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_4 x (by omega) (by omega) (by omega)) rfl (a0_5 (x + 1) (by omega) (by omega) (by omega)) (a1_4 x (by omega) (by omega) (by omega))]
    generalize state t (x - 1) 0 = u0
    cases u0 <;> decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_5 x (by omega) (by omega) (by omega)) (a0_4 (x - 1) (by omega) (by omega) (by omega)) (a0_6 (x + 1) (by omega) (by omega) (by omega)) (a1_5 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_6 x (by omega) (by omega) (by omega)) (a0_5 (x - 1) (by omega) (by omega) (by omega)) (a0_7 (x + 1) (by omega) (by omega) (by omega)) (a1_6 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_7 x (by omega) (by omega) (by omega)) (a0_6 (x - 1) (by omega) (by omega) (by omega)) (a0_0 (x + 1) (by omega) (by omega) (by omega)) (a1_7 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_0 x (by omega) (by omega) (by omega)) (a1_7 (x - 1) (by omega) (by omega) (by omega)) (a1_1 (x + 1) (by omega) (by omega) (by omega)) (a0_0 x (by omega) (by omega) (by omega)) (a2_0 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_1 x (by omega) (by omega) (by omega)) (a1_0 (x - 1) (by omega) (by omega) (by omega)) (a1_2 (x + 1) (by omega) (by omega) (by omega)) (a0_1 x (by omega) (by omega) (by omega)) (a2_1 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_2 x (by omega) (by omega) (by omega)) (a1_1 (x - 1) (by omega) (by omega) (by omega)) (a1_3 (x + 1) (by omega) (by omega) (by omega)) (a0_2 x (by omega) (by omega) (by omega)) (a2_2 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_3 x (by omega) (by omega) (by omega)) (a1_2 (x - 1) (by omega) (by omega) (by omega)) (a1_4 (x + 1) (by omega) (by omega) (by omega)) (a0_3 x (by omega) (by omega) (by omega)) (a2_3 x (by omega) (by omega) (by omega))]
    decide

lemma q_inE_c1 (t : ℕ) (hT : 19 ≤ t) (A : InE t 15) (O : OrE t) :
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 4 → state (t + 1) x 1 = false) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 5 → state (t + 1) x 1 = true) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 6 → state (t + 1) x 1 = false) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 7 → state (t + 1) x 1 = true) ∧
    (∀ x : ℤ, 5 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 0 → state (t + 1) x 2 = false) ∧
    (∀ x : ℤ, 5 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 1 → state (t + 1) x 2 = true) ∧
    (∀ x : ℤ, 5 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 2 → state (t + 1) x 2 = true) ∧
    (∀ x : ℤ, 5 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 3 → state (t + 1) x 2 = true) ∧
    (∀ x : ℤ, 5 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 4 → state (t + 1) x 2 = false) ∧
    (∀ x : ℤ, 5 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 2 → state (t + 1) x 3 = false) ∧
    (∀ x : ℤ, 5 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 3 → state (t + 1) x 3 = false) ∧
    state (t + 1) 0 0 = false := by
  unfold InE at A
  unfold OrE at O
  have a0_0 := A.1
  have a0_1 := A.2.1
  have a0_2 := A.2.2.1
  have a0_3 := A.2.2.2.1
  have a0_4 := A.2.2.2.2.1
  have a0_5 := A.2.2.2.2.2.1
  have a0_6 := A.2.2.2.2.2.2.1
  have a0_7 := A.2.2.2.2.2.2.2.1
  have a1_0 := A.2.2.2.2.2.2.2.2.1
  have a1_1 := A.2.2.2.2.2.2.2.2.2.1
  have a1_2 := A.2.2.2.2.2.2.2.2.2.2.1
  have a1_3 := A.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_4 := A.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_5 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_6 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_7 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_0 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_1 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_2 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_3 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_4 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_2 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_3 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have o0_0 := O.1
  have o0_1 := O.2.1
  have o0_2 := O.2.2.1
  have o0_3 := O.2.2.2.1
  have o1_0 := O.2.2.2.2.1
  have o1_1 := O.2.2.2.2.2.1
  have o1_2 := O.2.2.2.2.2.2.1
  have o1_3 := O.2.2.2.2.2.2.2.1
  have o2_0 := O.2.2.2.2.2.2.2.2.1
  have o2_1 := O.2.2.2.2.2.2.2.2.2.1
  have o3_0 := O.2.2.2.2.2.2.2.2.2.2.1
  have o3_1 := O.2.2.2.2.2.2.2.2.2.2.2.1
  have o4_0 := O.2.2.2.2.2.2.2.2.2.2.2.2.1
  have o4_1 := O.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_4 x (by omega) (by omega) (by omega)) rfl (a1_5 (x + 1) (by omega) (by omega) (by omega)) (a0_4 x (by omega) (by omega) (by omega)) rfl]
    generalize state t (x - 1) 1 = u0
    generalize state t x 2 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_5 x (by omega) (by omega) (by omega)) (a1_4 (x - 1) (by omega) (by omega) (by omega)) (a1_6 (x + 1) (by omega) (by omega) (by omega)) (a0_5 x (by omega) (by omega) (by omega)) rfl]
    generalize state t x 2 = u0
    cases u0 <;> decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_6 x (by omega) (by omega) (by omega)) (a1_5 (x - 1) (by omega) (by omega) (by omega)) (a1_7 (x + 1) (by omega) (by omega) (by omega)) (a0_6 x (by omega) (by omega) (by omega)) rfl]
    generalize state t x 2 = u0
    cases u0 <;> decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_7 x (by omega) (by omega) (by omega)) (a1_6 (x - 1) (by omega) (by omega) (by omega)) (a1_0 (x + 1) (by omega) (by omega) (by omega)) (a0_7 x (by omega) (by omega) (by omega)) rfl]
    generalize state t x 2 = u0
    cases u0 <;> decide
  · intro x hlo hx hm
    rw [q_loc2 t x _ _ _ _ _ (a2_0 x (by omega) (by omega) (by omega)) rfl (a2_1 (x + 1) (by omega) (by omega) (by omega)) (a1_0 x (by omega) (by omega) (by omega)) rfl]
    generalize state t (x - 1) 2 = u0
    generalize state t x 3 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hlo hx hm
    rw [q_loc2 t x _ _ _ _ _ (a2_1 x (by omega) (by omega) (by omega)) (a2_0 (x - 1) (by omega) (by omega) (by omega)) (a2_2 (x + 1) (by omega) (by omega) (by omega)) (a1_1 x (by omega) (by omega) (by omega)) rfl]
    generalize state t x 3 = u0
    cases u0 <;> decide
  · intro x hlo hx hm
    rw [q_loc2 t x _ _ _ _ _ (a2_2 x (by omega) (by omega) (by omega)) (a2_1 (x - 1) (by omega) (by omega) (by omega)) (a2_3 (x + 1) (by omega) (by omega) (by omega)) (a1_2 x (by omega) (by omega) (by omega)) (a3_2 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc2 t x _ _ _ _ _ (a2_3 x (by omega) (by omega) (by omega)) (a2_2 (x - 1) (by omega) (by omega) (by omega)) (a2_4 (x + 1) (by omega) (by omega) (by omega)) (a1_3 x (by omega) (by omega) (by omega)) (a3_3 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc2 t x _ _ _ _ _ (a2_4 x (by omega) (by omega) (by omega)) (a2_3 (x - 1) (by omega) (by omega) (by omega)) rfl (a1_4 x (by omega) (by omega) (by omega)) rfl]
    generalize state t (x + 1) 2 = u0
    generalize state t x 3 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hlo hx hm
    rw [q_loc3 t x _ _ _ _ _ (a3_2 x (by omega) (by omega) (by omega)) rfl (a3_3 (x + 1) (by omega) (by omega) (by omega)) (a2_2 x (by omega) (by omega) (by omega)) rfl]
    generalize state t (x - 1) 3 = u0
    generalize state t x 4 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hlo hx hm
    rw [q_loc3 t x _ _ _ _ _ (a3_3 x (by omega) (by omega) (by omega)) (a3_2 (x - 1) (by omega) (by omega) (by omega)) rfl (a2_3 x (by omega) (by omega) (by omega)) rfl]
    generalize state t (x + 1) 3 = u0
    generalize state t x 4 = u1
    cases u0 <;> cases u1 <;> decide
  · have hc : state t 0 0 = true := o0_0
    have hl : state t (0 - 1) 0 = false := by
      rw [show ((0 : ℤ) - 1) = -1 by norm_num]
      rw [q_symX t 1 0]
      exact o0_1
    have hr : state t (0 + 1) 0 = false := by
      rw [show ((0 : ℤ) + 1) = 1 by norm_num]
      exact o0_1
    have hu : state t 0 1 = false := o1_0
    rw [q_loc0 t 0 _ _ _ _ hc hl hr hu]
    decide

lemma q_inE_c2 (t : ℕ) (hT : 19 ≤ t) (A : InE t 15) (O : OrE t) :
    state (t + 1) 1 0 = false ∧
    state (t + 1) 2 0 = false ∧
    state (t + 1) 3 0 = true ∧
    state (t + 1) 0 1 = false ∧
    state (t + 1) 1 1 = true ∧
    state (t + 1) 2 1 = false ∧
    state (t + 1) 3 1 = true ∧
    state (t + 1) 0 2 = false ∧
    state (t + 1) 1 2 = false ∧
    state (t + 1) 0 3 = true ∧
    state (t + 1) 1 3 = true ∧
    state (t + 1) 0 4 = false := by
  unfold InE at A
  unfold OrE at O
  have a0_0 := A.1
  have a0_1 := A.2.1
  have a0_2 := A.2.2.1
  have a0_3 := A.2.2.2.1
  have a0_4 := A.2.2.2.2.1
  have a0_5 := A.2.2.2.2.2.1
  have a0_6 := A.2.2.2.2.2.2.1
  have a0_7 := A.2.2.2.2.2.2.2.1
  have a1_0 := A.2.2.2.2.2.2.2.2.1
  have a1_1 := A.2.2.2.2.2.2.2.2.2.1
  have a1_2 := A.2.2.2.2.2.2.2.2.2.2.1
  have a1_3 := A.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_4 := A.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_5 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_6 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_7 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_0 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_1 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_2 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_3 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_4 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_2 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_3 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have o0_0 := O.1
  have o0_1 := O.2.1
  have o0_2 := O.2.2.1
  have o0_3 := O.2.2.2.1
  have o1_0 := O.2.2.2.2.1
  have o1_1 := O.2.2.2.2.2.1
  have o1_2 := O.2.2.2.2.2.2.1
  have o1_3 := O.2.2.2.2.2.2.2.1
  have o2_0 := O.2.2.2.2.2.2.2.2.1
  have o2_1 := O.2.2.2.2.2.2.2.2.2.1
  have o3_0 := O.2.2.2.2.2.2.2.2.2.2.1
  have o3_1 := O.2.2.2.2.2.2.2.2.2.2.2.1
  have o4_0 := O.2.2.2.2.2.2.2.2.2.2.2.2.1
  have o4_1 := O.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hc : state t 1 0 = false := o0_1
    have hl : state t (1 - 1) 0 = true := by
      rw [show ((1 : ℤ) - 1) = 0 by norm_num]
      exact o0_0
    have hr : state t (1 + 1) 0 = false := by
      rw [show ((1 : ℤ) + 1) = 2 by norm_num]
      exact o0_2
    have hu : state t 1 1 = false := o1_1
    rw [q_loc0 t 1 _ _ _ _ hc hl hr hu]
    decide
  · have hc : state t 2 0 = false := o0_2
    have hl : state t (2 - 1) 0 = false := by
      rw [show ((2 : ℤ) - 1) = 1 by norm_num]
      exact o0_1
    have hr : state t (2 + 1) 0 = true := by
      rw [show ((2 : ℤ) + 1) = 3 by norm_num]
      exact o0_3
    have hu : state t 2 1 = false := o1_2
    rw [q_loc0 t 2 _ _ _ _ hc hl hr hu]
    decide
  · have hc : state t 3 0 = true := o0_3
    have hl : state t (3 - 1) 0 = false := by
      rw [show ((3 : ℤ) - 1) = 2 by norm_num]
      exact o0_2
    have hr : state t (3 + 1) 0 = false := by
      rw [show ((3 : ℤ) + 1) = 4 by norm_num]
      exact a0_4 4 (by omega) (by omega) (by omega)
    have hu : state t 3 1 = true := o1_3
    rw [q_loc0 t 3 _ _ _ _ hc hl hr hu]
    decide
  · have hc : state t 0 1 = false := o1_0
    have hl : state t (0 - 1) 1 = false := by
      rw [show ((0 : ℤ) - 1) = -1 by norm_num]
      rw [q_symX t 1 1]
      exact o1_1
    have hr : state t (0 + 1) 1 = false := by
      rw [show ((0 : ℤ) + 1) = 1 by norm_num]
      exact o1_1
    have hd : state t 0 0 = true := o0_0
    have hu : state t 0 2 = false := o2_0
    rw [q_loc1 t 0 _ _ _ _ _ hc hl hr hd hu]
    decide
  · have hc : state t 1 1 = false := o1_1
    have hl : state t (1 - 1) 1 = false := by
      rw [show ((1 : ℤ) - 1) = 0 by norm_num]
      exact o1_0
    have hr : state t (1 + 1) 1 = false := by
      rw [show ((1 : ℤ) + 1) = 2 by norm_num]
      exact o1_2
    have hd : state t 1 0 = false := o0_1
    have hu : state t 1 2 = false := o2_1
    rw [q_loc1 t 1 _ _ _ _ _ hc hl hr hd hu]
    decide
  · have hc : state t 2 1 = false := o1_2
    have hl : state t (2 - 1) 1 = false := by
      rw [show ((2 : ℤ) - 1) = 1 by norm_num]
      exact o1_1
    have hr : state t (2 + 1) 1 = true := by
      rw [show ((2 : ℤ) + 1) = 3 by norm_num]
      exact o1_3
    have hd : state t 2 0 = false := o0_2
    rw [q_loc1 t 2 _ _ _ _ _ hc hl hr hd rfl]
    generalize state t 2 2 = u0
    cases u0 <;> decide
  · have hc : state t 3 1 = true := o1_3
    have hl : state t (3 - 1) 1 = false := by
      rw [show ((3 : ℤ) - 1) = 2 by norm_num]
      exact o1_2
    have hr : state t (3 + 1) 1 = false := by
      rw [show ((3 : ℤ) + 1) = 4 by norm_num]
      exact a1_4 4 (by omega) (by omega) (by omega)
    have hd : state t 3 0 = true := o0_3
    rw [q_loc1 t 3 _ _ _ _ _ hc hl hr hd rfl]
    generalize state t 3 2 = u0
    cases u0 <;> decide
  · have hc : state t 0 2 = false := o2_0
    have hl : state t (0 - 1) 2 = false := by
      rw [show ((0 : ℤ) - 1) = -1 by norm_num]
      rw [q_symX t 1 2]
      exact o2_1
    have hr : state t (0 + 1) 2 = false := by
      rw [show ((0 : ℤ) + 1) = 1 by norm_num]
      exact o2_1
    have hd : state t 0 1 = false := o1_0
    have hu : state t 0 3 = true := o3_0
    rw [q_loc2 t 0 _ _ _ _ _ hc hl hr hd hu]
    decide
  · have hc : state t 1 2 = false := o2_1
    have hl : state t (1 - 1) 2 = false := by
      rw [show ((1 : ℤ) - 1) = 0 by norm_num]
      exact o2_0
    have hd : state t 1 1 = false := o1_1
    have hu : state t 1 3 = true := o3_1
    rw [q_loc2 t 1 _ _ _ _ _ hc hl rfl hd hu]
    generalize state t (1 + 1) 2 = u0
    cases u0 <;> decide
  · have hc : state t 0 3 = true := o3_0
    have hl : state t (0 - 1) 3 = true := by
      rw [show ((0 : ℤ) - 1) = -1 by norm_num]
      rw [q_symX t 1 3]
      exact o3_1
    have hr : state t (0 + 1) 3 = true := by
      rw [show ((0 : ℤ) + 1) = 1 by norm_num]
      exact o3_1
    have hd : state t 0 2 = false := o2_0
    have hu : state t 0 4 = false := o4_0
    rw [q_loc3 t 0 _ _ _ _ _ hc hl hr hd hu]
    decide
  · have hc : state t 1 3 = true := o3_1
    have hl : state t (1 - 1) 3 = true := by
      rw [show ((1 : ℤ) - 1) = 0 by norm_num]
      exact o3_0
    have hd : state t 1 2 = false := o2_1
    have hu : state t 1 4 = false := o4_1
    rw [q_loc3 t 1 _ _ _ _ _ hc hl rfl hd hu]
    generalize state t (1 + 1) 3 = u0
    cases u0 <;> decide
  · have hc : state t 0 4 = false := o4_0
    have hl : state t (0 - 1) 4 = false := by
      rw [show ((0 : ℤ) - 1) = -1 by norm_num]
      rw [q_symX t 1 4]
      exact o4_1
    have hr : state t (0 + 1) 4 = false := by
      rw [show ((0 : ℤ) + 1) = 1 by norm_num]
      exact o4_1
    have hd : state t 0 3 = true := o3_0
    rw [q_loc4 t 0 _ _ _ _ _ hc hl hr hd rfl]
    generalize state t 0 5 = u0
    cases u0 <;> decide

lemma q_inE_c3 (t : ℕ) (hT : 19 ≤ t) (A : InE t 15) (O : OrE t) :
    state (t + 1) 1 4 = false := by
  unfold InE at A
  unfold OrE at O
  have a0_0 := A.1
  have a0_1 := A.2.1
  have a0_2 := A.2.2.1
  have a0_3 := A.2.2.2.1
  have a0_4 := A.2.2.2.2.1
  have a0_5 := A.2.2.2.2.2.1
  have a0_6 := A.2.2.2.2.2.2.1
  have a0_7 := A.2.2.2.2.2.2.2.1
  have a1_0 := A.2.2.2.2.2.2.2.2.1
  have a1_1 := A.2.2.2.2.2.2.2.2.2.1
  have a1_2 := A.2.2.2.2.2.2.2.2.2.2.1
  have a1_3 := A.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_4 := A.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_5 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_6 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_7 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_0 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_1 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_2 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_3 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_4 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_2 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_3 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have o0_0 := O.1
  have o0_1 := O.2.1
  have o0_2 := O.2.2.1
  have o0_3 := O.2.2.2.1
  have o1_0 := O.2.2.2.2.1
  have o1_1 := O.2.2.2.2.2.1
  have o1_2 := O.2.2.2.2.2.2.1
  have o1_3 := O.2.2.2.2.2.2.2.1
  have o2_0 := O.2.2.2.2.2.2.2.2.1
  have o2_1 := O.2.2.2.2.2.2.2.2.2.1
  have o3_0 := O.2.2.2.2.2.2.2.2.2.2.1
  have o3_1 := O.2.2.2.2.2.2.2.2.2.2.2.1
  have o4_0 := O.2.2.2.2.2.2.2.2.2.2.2.2.1
  have o4_1 := O.2.2.2.2.2.2.2.2.2.2.2.2.2
  · have hc : state t 1 4 = false := o4_1
    have hl : state t (1 - 1) 4 = false := by
      rw [show ((1 : ℤ) - 1) = 0 by norm_num]
      exact o4_0
    have hd : state t 1 3 = true := o3_1
    rw [q_loc4 t 1 _ _ _ _ _ hc hl rfl hd rfl]
    generalize state t (1 + 1) 4 = u0
    generalize state t 1 5 = u1
    cases u0 <;> cases u1 <;> decide

-- The periodic rows and the origin force themselves (even time `t`).
lemma q_inE (t : ℕ) (hT : 19 ≤ t) (A : InE t 15) (O : OrE t) :
    InO (t + 1) 17 ∧ OrO (t + 1) := by
  unfold InO OrO
  have q_tmp1 := q_inE_c0 t hT A O
  have c0 := q_tmp1.1
  have c1 := q_tmp1.2.1
  have c2 := q_tmp1.2.2.1
  have c3 := q_tmp1.2.2.2.1
  have c4 := q_tmp1.2.2.2.2.1
  have c5 := q_tmp1.2.2.2.2.2.1
  have c6 := q_tmp1.2.2.2.2.2.2.1
  have c7 := q_tmp1.2.2.2.2.2.2.2.1
  have c8 := q_tmp1.2.2.2.2.2.2.2.2.1
  have c9 := q_tmp1.2.2.2.2.2.2.2.2.2.1
  have c10 := q_tmp1.2.2.2.2.2.2.2.2.2.2.1
  have c11 := q_tmp1.2.2.2.2.2.2.2.2.2.2.2
  have q_tmp2 := q_inE_c1 t hT A O
  have c12 := q_tmp2.1
  have c13 := q_tmp2.2.1
  have c14 := q_tmp2.2.2.1
  have c15 := q_tmp2.2.2.2.1
  have c16 := q_tmp2.2.2.2.2.1
  have c17 := q_tmp2.2.2.2.2.2.1
  have c18 := q_tmp2.2.2.2.2.2.2.1
  have c19 := q_tmp2.2.2.2.2.2.2.2.1
  have c20 := q_tmp2.2.2.2.2.2.2.2.2.1
  have c21 := q_tmp2.2.2.2.2.2.2.2.2.2.1
  have c22 := q_tmp2.2.2.2.2.2.2.2.2.2.2.1
  have c23 := q_tmp2.2.2.2.2.2.2.2.2.2.2.2
  have q_tmp3 := q_inE_c2 t hT A O
  have c24 := q_tmp3.1
  have c25 := q_tmp3.2.1
  have c26 := q_tmp3.2.2.1
  have c27 := q_tmp3.2.2.2.1
  have c28 := q_tmp3.2.2.2.2.1
  have c29 := q_tmp3.2.2.2.2.2.1
  have c30 := q_tmp3.2.2.2.2.2.2.1
  have c31 := q_tmp3.2.2.2.2.2.2.2.1
  have c32 := q_tmp3.2.2.2.2.2.2.2.2.1
  have c33 := q_tmp3.2.2.2.2.2.2.2.2.2.1
  have c34 := q_tmp3.2.2.2.2.2.2.2.2.2.2.1
  have c35 := q_tmp3.2.2.2.2.2.2.2.2.2.2.2
  have c36 := q_inE_c3 t hT A O
  exact ⟨⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22⟩, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36⟩

lemma q_inO_c0 (t : ℕ) (hT : 19 ≤ t) (A : InO t 15) (O : OrO t) :
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 0 → state (t + 1) x 0 = false) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 1 → state (t + 1) x 0 = false) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 2 → state (t + 1) x 0 = false) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 3 → state (t + 1) x 0 = true) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 4 → state (t + 1) x 0 = false) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 5 → state (t + 1) x 0 = true) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 6 → state (t + 1) x 0 = false) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 7 → state (t + 1) x 0 = true) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 0 → state (t + 1) x 1 = false) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 1 → state (t + 1) x 1 = false) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 2 → state (t + 1) x 1 = false) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 3 → state (t + 1) x 1 = true) := by
  unfold InO at A
  unfold OrO at O
  have a0_0 := A.1
  have a0_1 := A.2.1
  have a0_2 := A.2.2.1
  have a0_3 := A.2.2.2.1
  have a0_4 := A.2.2.2.2.1
  have a0_5 := A.2.2.2.2.2.1
  have a0_6 := A.2.2.2.2.2.2.1
  have a0_7 := A.2.2.2.2.2.2.2.1
  have a1_0 := A.2.2.2.2.2.2.2.2.1
  have a1_1 := A.2.2.2.2.2.2.2.2.2.1
  have a1_2 := A.2.2.2.2.2.2.2.2.2.2.1
  have a1_3 := A.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_4 := A.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_5 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_6 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_7 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_0 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_1 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_2 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_3 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_4 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_2 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_3 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have o0_0 := O.1
  have o0_1 := O.2.1
  have o0_2 := O.2.2.1
  have o0_3 := O.2.2.2.1
  have o1_0 := O.2.2.2.2.1
  have o1_1 := O.2.2.2.2.2.1
  have o1_2 := O.2.2.2.2.2.2.1
  have o1_3 := O.2.2.2.2.2.2.2.1
  have o2_0 := O.2.2.2.2.2.2.2.2.1
  have o2_1 := O.2.2.2.2.2.2.2.2.2.1
  have o3_0 := O.2.2.2.2.2.2.2.2.2.2.1
  have o3_1 := O.2.2.2.2.2.2.2.2.2.2.2.1
  have o4_0 := O.2.2.2.2.2.2.2.2.2.2.2.2.1
  have o4_1 := O.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_0 x (by omega) (by omega) (by omega)) (a0_7 (x - 1) (by omega) (by omega) (by omega)) (a0_1 (x + 1) (by omega) (by omega) (by omega)) (a1_0 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_1 x (by omega) (by omega) (by omega)) (a0_0 (x - 1) (by omega) (by omega) (by omega)) (a0_2 (x + 1) (by omega) (by omega) (by omega)) (a1_1 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_2 x (by omega) (by omega) (by omega)) (a0_1 (x - 1) (by omega) (by omega) (by omega)) (a0_3 (x + 1) (by omega) (by omega) (by omega)) (a1_2 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_3 x (by omega) (by omega) (by omega)) (a0_2 (x - 1) (by omega) (by omega) (by omega)) (a0_4 (x + 1) (by omega) (by omega) (by omega)) (a1_3 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_4 x (by omega) (by omega) (by omega)) rfl (a0_5 (x + 1) (by omega) (by omega) (by omega)) (a1_4 x (by omega) (by omega) (by omega))]
    generalize state t (x - 1) 0 = u0
    cases u0 <;> decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_5 x (by omega) (by omega) (by omega)) (a0_4 (x - 1) (by omega) (by omega) (by omega)) (a0_6 (x + 1) (by omega) (by omega) (by omega)) (a1_5 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_6 x (by omega) (by omega) (by omega)) (a0_5 (x - 1) (by omega) (by omega) (by omega)) (a0_7 (x + 1) (by omega) (by omega) (by omega)) (a1_6 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_7 x (by omega) (by omega) (by omega)) (a0_6 (x - 1) (by omega) (by omega) (by omega)) (a0_0 (x + 1) (by omega) (by omega) (by omega)) (a1_7 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_0 x (by omega) (by omega) (by omega)) (a1_7 (x - 1) (by omega) (by omega) (by omega)) (a1_1 (x + 1) (by omega) (by omega) (by omega)) (a0_0 x (by omega) (by omega) (by omega)) (a2_0 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_1 x (by omega) (by omega) (by omega)) (a1_0 (x - 1) (by omega) (by omega) (by omega)) (a1_2 (x + 1) (by omega) (by omega) (by omega)) (a0_1 x (by omega) (by omega) (by omega)) (a2_1 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_2 x (by omega) (by omega) (by omega)) (a1_1 (x - 1) (by omega) (by omega) (by omega)) (a1_3 (x + 1) (by omega) (by omega) (by omega)) (a0_2 x (by omega) (by omega) (by omega)) (a2_2 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_3 x (by omega) (by omega) (by omega)) (a1_2 (x - 1) (by omega) (by omega) (by omega)) (a1_4 (x + 1) (by omega) (by omega) (by omega)) (a0_3 x (by omega) (by omega) (by omega)) (a2_3 x (by omega) (by omega) (by omega))]
    decide

lemma q_inO_c1 (t : ℕ) (hT : 19 ≤ t) (A : InO t 15) (O : OrO t) :
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 4 → state (t + 1) x 1 = false) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 5 → state (t + 1) x 1 = true) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 6 → state (t + 1) x 1 = false) ∧
    (∀ x : ℤ, 4 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 7 → state (t + 1) x 1 = true) ∧
    (∀ x : ℤ, 5 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 0 → state (t + 1) x 2 = false) ∧
    (∀ x : ℤ, 5 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 1 → state (t + 1) x 2 = true) ∧
    (∀ x : ℤ, 5 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 2 → state (t + 1) x 2 = true) ∧
    (∀ x : ℤ, 5 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 3 → state (t + 1) x 2 = true) ∧
    (∀ x : ℤ, 5 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 4 → state (t + 1) x 2 = false) ∧
    (∀ x : ℤ, 5 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 2 → state (t + 1) x 3 = false) ∧
    (∀ x : ℤ, 5 ≤ x → x + 17 ≤ ((t + 1 : ℕ) : ℤ) → x % 8 = 3 → state (t + 1) x 3 = false) ∧
    state (t + 1) 0 0 = true := by
  unfold InO at A
  unfold OrO at O
  have a0_0 := A.1
  have a0_1 := A.2.1
  have a0_2 := A.2.2.1
  have a0_3 := A.2.2.2.1
  have a0_4 := A.2.2.2.2.1
  have a0_5 := A.2.2.2.2.2.1
  have a0_6 := A.2.2.2.2.2.2.1
  have a0_7 := A.2.2.2.2.2.2.2.1
  have a1_0 := A.2.2.2.2.2.2.2.2.1
  have a1_1 := A.2.2.2.2.2.2.2.2.2.1
  have a1_2 := A.2.2.2.2.2.2.2.2.2.2.1
  have a1_3 := A.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_4 := A.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_5 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_6 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_7 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_0 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_1 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_2 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_3 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_4 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_2 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_3 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have o0_0 := O.1
  have o0_1 := O.2.1
  have o0_2 := O.2.2.1
  have o0_3 := O.2.2.2.1
  have o1_0 := O.2.2.2.2.1
  have o1_1 := O.2.2.2.2.2.1
  have o1_2 := O.2.2.2.2.2.2.1
  have o1_3 := O.2.2.2.2.2.2.2.1
  have o2_0 := O.2.2.2.2.2.2.2.2.1
  have o2_1 := O.2.2.2.2.2.2.2.2.2.1
  have o3_0 := O.2.2.2.2.2.2.2.2.2.2.1
  have o3_1 := O.2.2.2.2.2.2.2.2.2.2.2.1
  have o4_0 := O.2.2.2.2.2.2.2.2.2.2.2.2.1
  have o4_1 := O.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_4 x (by omega) (by omega) (by omega)) rfl (a1_5 (x + 1) (by omega) (by omega) (by omega)) (a0_4 x (by omega) (by omega) (by omega)) rfl]
    generalize state t (x - 1) 1 = u0
    generalize state t x 2 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_5 x (by omega) (by omega) (by omega)) (a1_4 (x - 1) (by omega) (by omega) (by omega)) (a1_6 (x + 1) (by omega) (by omega) (by omega)) (a0_5 x (by omega) (by omega) (by omega)) rfl]
    generalize state t x 2 = u0
    cases u0 <;> decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_6 x (by omega) (by omega) (by omega)) (a1_5 (x - 1) (by omega) (by omega) (by omega)) (a1_7 (x + 1) (by omega) (by omega) (by omega)) (a0_6 x (by omega) (by omega) (by omega)) rfl]
    generalize state t x 2 = u0
    cases u0 <;> decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_7 x (by omega) (by omega) (by omega)) (a1_6 (x - 1) (by omega) (by omega) (by omega)) (a1_0 (x + 1) (by omega) (by omega) (by omega)) (a0_7 x (by omega) (by omega) (by omega)) rfl]
    generalize state t x 2 = u0
    cases u0 <;> decide
  · intro x hlo hx hm
    rw [q_loc2 t x _ _ _ _ _ (a2_0 x (by omega) (by omega) (by omega)) rfl (a2_1 (x + 1) (by omega) (by omega) (by omega)) (a1_0 x (by omega) (by omega) (by omega)) rfl]
    generalize state t (x - 1) 2 = u0
    generalize state t x 3 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hlo hx hm
    rw [q_loc2 t x _ _ _ _ _ (a2_1 x (by omega) (by omega) (by omega)) (a2_0 (x - 1) (by omega) (by omega) (by omega)) (a2_2 (x + 1) (by omega) (by omega) (by omega)) (a1_1 x (by omega) (by omega) (by omega)) rfl]
    generalize state t x 3 = u0
    cases u0 <;> decide
  · intro x hlo hx hm
    rw [q_loc2 t x _ _ _ _ _ (a2_2 x (by omega) (by omega) (by omega)) (a2_1 (x - 1) (by omega) (by omega) (by omega)) (a2_3 (x + 1) (by omega) (by omega) (by omega)) (a1_2 x (by omega) (by omega) (by omega)) (a3_2 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc2 t x _ _ _ _ _ (a2_3 x (by omega) (by omega) (by omega)) (a2_2 (x - 1) (by omega) (by omega) (by omega)) (a2_4 (x + 1) (by omega) (by omega) (by omega)) (a1_3 x (by omega) (by omega) (by omega)) (a3_3 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc2 t x _ _ _ _ _ (a2_4 x (by omega) (by omega) (by omega)) (a2_3 (x - 1) (by omega) (by omega) (by omega)) rfl (a1_4 x (by omega) (by omega) (by omega)) rfl]
    generalize state t (x + 1) 2 = u0
    generalize state t x 3 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hlo hx hm
    rw [q_loc3 t x _ _ _ _ _ (a3_2 x (by omega) (by omega) (by omega)) rfl (a3_3 (x + 1) (by omega) (by omega) (by omega)) (a2_2 x (by omega) (by omega) (by omega)) rfl]
    generalize state t (x - 1) 3 = u0
    generalize state t x 4 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hlo hx hm
    rw [q_loc3 t x _ _ _ _ _ (a3_3 x (by omega) (by omega) (by omega)) (a3_2 (x - 1) (by omega) (by omega) (by omega)) rfl (a2_3 x (by omega) (by omega) (by omega)) rfl]
    generalize state t (x + 1) 3 = u0
    generalize state t x 4 = u1
    cases u0 <;> cases u1 <;> decide
  · have hc : state t 0 0 = false := o0_0
    have hl : state t (0 - 1) 0 = false := by
      rw [show ((0 : ℤ) - 1) = -1 by norm_num]
      rw [q_symX t 1 0]
      exact o0_1
    have hr : state t (0 + 1) 0 = false := by
      rw [show ((0 : ℤ) + 1) = 1 by norm_num]
      exact o0_1
    have hu : state t 0 1 = false := o1_0
    rw [q_loc0 t 0 _ _ _ _ hc hl hr hu]
    decide

lemma q_inO_c2 (t : ℕ) (hT : 19 ≤ t) (A : InO t 15) (O : OrO t) :
    state (t + 1) 1 0 = false ∧
    state (t + 1) 2 0 = false ∧
    state (t + 1) 3 0 = true ∧
    state (t + 1) 0 1 = false ∧
    state (t + 1) 1 1 = false ∧
    state (t + 1) 2 1 = false ∧
    state (t + 1) 3 1 = true ∧
    state (t + 1) 0 2 = false ∧
    state (t + 1) 1 2 = false ∧
    state (t + 1) 0 3 = true ∧
    state (t + 1) 1 3 = true ∧
    state (t + 1) 0 4 = false := by
  unfold InO at A
  unfold OrO at O
  have a0_0 := A.1
  have a0_1 := A.2.1
  have a0_2 := A.2.2.1
  have a0_3 := A.2.2.2.1
  have a0_4 := A.2.2.2.2.1
  have a0_5 := A.2.2.2.2.2.1
  have a0_6 := A.2.2.2.2.2.2.1
  have a0_7 := A.2.2.2.2.2.2.2.1
  have a1_0 := A.2.2.2.2.2.2.2.2.1
  have a1_1 := A.2.2.2.2.2.2.2.2.2.1
  have a1_2 := A.2.2.2.2.2.2.2.2.2.2.1
  have a1_3 := A.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_4 := A.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_5 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_6 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_7 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_0 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_1 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_2 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_3 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_4 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_2 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_3 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have o0_0 := O.1
  have o0_1 := O.2.1
  have o0_2 := O.2.2.1
  have o0_3 := O.2.2.2.1
  have o1_0 := O.2.2.2.2.1
  have o1_1 := O.2.2.2.2.2.1
  have o1_2 := O.2.2.2.2.2.2.1
  have o1_3 := O.2.2.2.2.2.2.2.1
  have o2_0 := O.2.2.2.2.2.2.2.2.1
  have o2_1 := O.2.2.2.2.2.2.2.2.2.1
  have o3_0 := O.2.2.2.2.2.2.2.2.2.2.1
  have o3_1 := O.2.2.2.2.2.2.2.2.2.2.2.1
  have o4_0 := O.2.2.2.2.2.2.2.2.2.2.2.2.1
  have o4_1 := O.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hc : state t 1 0 = false := o0_1
    have hl : state t (1 - 1) 0 = false := by
      rw [show ((1 : ℤ) - 1) = 0 by norm_num]
      exact o0_0
    have hr : state t (1 + 1) 0 = false := by
      rw [show ((1 : ℤ) + 1) = 2 by norm_num]
      exact o0_2
    have hu : state t 1 1 = true := o1_1
    rw [q_loc0 t 1 _ _ _ _ hc hl hr hu]
    decide
  · have hc : state t 2 0 = false := o0_2
    have hl : state t (2 - 1) 0 = false := by
      rw [show ((2 : ℤ) - 1) = 1 by norm_num]
      exact o0_1
    have hr : state t (2 + 1) 0 = true := by
      rw [show ((2 : ℤ) + 1) = 3 by norm_num]
      exact o0_3
    have hu : state t 2 1 = false := o1_2
    rw [q_loc0 t 2 _ _ _ _ hc hl hr hu]
    decide
  · have hc : state t 3 0 = true := o0_3
    have hl : state t (3 - 1) 0 = false := by
      rw [show ((3 : ℤ) - 1) = 2 by norm_num]
      exact o0_2
    have hr : state t (3 + 1) 0 = false := by
      rw [show ((3 : ℤ) + 1) = 4 by norm_num]
      exact a0_4 4 (by omega) (by omega) (by omega)
    have hu : state t 3 1 = true := o1_3
    rw [q_loc0 t 3 _ _ _ _ hc hl hr hu]
    decide
  · have hc : state t 0 1 = false := o1_0
    have hl : state t (0 - 1) 1 = true := by
      rw [show ((0 : ℤ) - 1) = -1 by norm_num]
      rw [q_symX t 1 1]
      exact o1_1
    have hr : state t (0 + 1) 1 = true := by
      rw [show ((0 : ℤ) + 1) = 1 by norm_num]
      exact o1_1
    have hd : state t 0 0 = false := o0_0
    have hu : state t 0 2 = false := o2_0
    rw [q_loc1 t 0 _ _ _ _ _ hc hl hr hd hu]
    decide
  · have hc : state t 1 1 = true := o1_1
    have hl : state t (1 - 1) 1 = false := by
      rw [show ((1 : ℤ) - 1) = 0 by norm_num]
      exact o1_0
    have hr : state t (1 + 1) 1 = false := by
      rw [show ((1 : ℤ) + 1) = 2 by norm_num]
      exact o1_2
    have hd : state t 1 0 = false := o0_1
    have hu : state t 1 2 = false := o2_1
    rw [q_loc1 t 1 _ _ _ _ _ hc hl hr hd hu]
    decide
  · have hc : state t 2 1 = false := o1_2
    have hl : state t (2 - 1) 1 = true := by
      rw [show ((2 : ℤ) - 1) = 1 by norm_num]
      exact o1_1
    have hr : state t (2 + 1) 1 = true := by
      rw [show ((2 : ℤ) + 1) = 3 by norm_num]
      exact o1_3
    have hd : state t 2 0 = false := o0_2
    rw [q_loc1 t 2 _ _ _ _ _ hc hl hr hd rfl]
    generalize state t 2 2 = u0
    cases u0 <;> decide
  · have hc : state t 3 1 = true := o1_3
    have hl : state t (3 - 1) 1 = false := by
      rw [show ((3 : ℤ) - 1) = 2 by norm_num]
      exact o1_2
    have hr : state t (3 + 1) 1 = false := by
      rw [show ((3 : ℤ) + 1) = 4 by norm_num]
      exact a1_4 4 (by omega) (by omega) (by omega)
    have hd : state t 3 0 = true := o0_3
    rw [q_loc1 t 3 _ _ _ _ _ hc hl hr hd rfl]
    generalize state t 3 2 = u0
    cases u0 <;> decide
  · have hc : state t 0 2 = false := o2_0
    have hl : state t (0 - 1) 2 = false := by
      rw [show ((0 : ℤ) - 1) = -1 by norm_num]
      rw [q_symX t 1 2]
      exact o2_1
    have hr : state t (0 + 1) 2 = false := by
      rw [show ((0 : ℤ) + 1) = 1 by norm_num]
      exact o2_1
    have hd : state t 0 1 = false := o1_0
    have hu : state t 0 3 = true := o3_0
    rw [q_loc2 t 0 _ _ _ _ _ hc hl hr hd hu]
    decide
  · have hc : state t 1 2 = false := o2_1
    have hl : state t (1 - 1) 2 = false := by
      rw [show ((1 : ℤ) - 1) = 0 by norm_num]
      exact o2_0
    have hd : state t 1 1 = true := o1_1
    have hu : state t 1 3 = true := o3_1
    rw [q_loc2 t 1 _ _ _ _ _ hc hl rfl hd hu]
    generalize state t (1 + 1) 2 = u0
    cases u0 <;> decide
  · have hc : state t 0 3 = true := o3_0
    have hl : state t (0 - 1) 3 = true := by
      rw [show ((0 : ℤ) - 1) = -1 by norm_num]
      rw [q_symX t 1 3]
      exact o3_1
    have hr : state t (0 + 1) 3 = true := by
      rw [show ((0 : ℤ) + 1) = 1 by norm_num]
      exact o3_1
    have hd : state t 0 2 = false := o2_0
    have hu : state t 0 4 = false := o4_0
    rw [q_loc3 t 0 _ _ _ _ _ hc hl hr hd hu]
    decide
  · have hc : state t 1 3 = true := o3_1
    have hl : state t (1 - 1) 3 = true := by
      rw [show ((1 : ℤ) - 1) = 0 by norm_num]
      exact o3_0
    have hd : state t 1 2 = false := o2_1
    have hu : state t 1 4 = false := o4_1
    rw [q_loc3 t 1 _ _ _ _ _ hc hl rfl hd hu]
    generalize state t (1 + 1) 3 = u0
    cases u0 <;> decide
  · have hc : state t 0 4 = false := o4_0
    have hl : state t (0 - 1) 4 = false := by
      rw [show ((0 : ℤ) - 1) = -1 by norm_num]
      rw [q_symX t 1 4]
      exact o4_1
    have hr : state t (0 + 1) 4 = false := by
      rw [show ((0 : ℤ) + 1) = 1 by norm_num]
      exact o4_1
    have hd : state t 0 3 = true := o3_0
    rw [q_loc4 t 0 _ _ _ _ _ hc hl hr hd rfl]
    generalize state t 0 5 = u0
    cases u0 <;> decide

lemma q_inO_c3 (t : ℕ) (hT : 19 ≤ t) (A : InO t 15) (O : OrO t) :
    state (t + 1) 1 4 = false := by
  unfold InO at A
  unfold OrO at O
  have a0_0 := A.1
  have a0_1 := A.2.1
  have a0_2 := A.2.2.1
  have a0_3 := A.2.2.2.1
  have a0_4 := A.2.2.2.2.1
  have a0_5 := A.2.2.2.2.2.1
  have a0_6 := A.2.2.2.2.2.2.1
  have a0_7 := A.2.2.2.2.2.2.2.1
  have a1_0 := A.2.2.2.2.2.2.2.2.1
  have a1_1 := A.2.2.2.2.2.2.2.2.2.1
  have a1_2 := A.2.2.2.2.2.2.2.2.2.2.1
  have a1_3 := A.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_4 := A.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_5 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_6 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a1_7 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_0 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_1 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_2 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_3 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a2_4 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_2 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a3_3 := A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have o0_0 := O.1
  have o0_1 := O.2.1
  have o0_2 := O.2.2.1
  have o0_3 := O.2.2.2.1
  have o1_0 := O.2.2.2.2.1
  have o1_1 := O.2.2.2.2.2.1
  have o1_2 := O.2.2.2.2.2.2.1
  have o1_3 := O.2.2.2.2.2.2.2.1
  have o2_0 := O.2.2.2.2.2.2.2.2.1
  have o2_1 := O.2.2.2.2.2.2.2.2.2.1
  have o3_0 := O.2.2.2.2.2.2.2.2.2.2.1
  have o3_1 := O.2.2.2.2.2.2.2.2.2.2.2.1
  have o4_0 := O.2.2.2.2.2.2.2.2.2.2.2.2.1
  have o4_1 := O.2.2.2.2.2.2.2.2.2.2.2.2.2
  · have hc : state t 1 4 = false := o4_1
    have hl : state t (1 - 1) 4 = false := by
      rw [show ((1 : ℤ) - 1) = 0 by norm_num]
      exact o4_0
    have hd : state t 1 3 = true := o3_1
    rw [q_loc4 t 1 _ _ _ _ _ hc hl rfl hd rfl]
    generalize state t (1 + 1) 4 = u0
    generalize state t 1 5 = u1
    cases u0 <;> cases u1 <;> decide

-- The periodic rows and the origin force themselves (odd time `t`).
lemma q_inO (t : ℕ) (hT : 19 ≤ t) (A : InO t 15) (O : OrO t) :
    InE (t + 1) 17 ∧ OrE (t + 1) := by
  unfold InE OrE
  have q_tmp4 := q_inO_c0 t hT A O
  have c0 := q_tmp4.1
  have c1 := q_tmp4.2.1
  have c2 := q_tmp4.2.2.1
  have c3 := q_tmp4.2.2.2.1
  have c4 := q_tmp4.2.2.2.2.1
  have c5 := q_tmp4.2.2.2.2.2.1
  have c6 := q_tmp4.2.2.2.2.2.2.1
  have c7 := q_tmp4.2.2.2.2.2.2.2.1
  have c8 := q_tmp4.2.2.2.2.2.2.2.2.1
  have c9 := q_tmp4.2.2.2.2.2.2.2.2.2.1
  have c10 := q_tmp4.2.2.2.2.2.2.2.2.2.2.1
  have c11 := q_tmp4.2.2.2.2.2.2.2.2.2.2.2
  have q_tmp5 := q_inO_c1 t hT A O
  have c12 := q_tmp5.1
  have c13 := q_tmp5.2.1
  have c14 := q_tmp5.2.2.1
  have c15 := q_tmp5.2.2.2.1
  have c16 := q_tmp5.2.2.2.2.1
  have c17 := q_tmp5.2.2.2.2.2.1
  have c18 := q_tmp5.2.2.2.2.2.2.1
  have c19 := q_tmp5.2.2.2.2.2.2.2.1
  have c20 := q_tmp5.2.2.2.2.2.2.2.2.1
  have c21 := q_tmp5.2.2.2.2.2.2.2.2.2.1
  have c22 := q_tmp5.2.2.2.2.2.2.2.2.2.2.1
  have c23 := q_tmp5.2.2.2.2.2.2.2.2.2.2.2
  have q_tmp6 := q_inO_c2 t hT A O
  have c24 := q_tmp6.1
  have c25 := q_tmp6.2.1
  have c26 := q_tmp6.2.2.1
  have c27 := q_tmp6.2.2.2.1
  have c28 := q_tmp6.2.2.2.2.1
  have c29 := q_tmp6.2.2.2.2.2.1
  have c30 := q_tmp6.2.2.2.2.2.2.1
  have c31 := q_tmp6.2.2.2.2.2.2.2.1
  have c32 := q_tmp6.2.2.2.2.2.2.2.2.1
  have c33 := q_tmp6.2.2.2.2.2.2.2.2.2.1
  have c34 := q_tmp6.2.2.2.2.2.2.2.2.2.2.1
  have c35 := q_tmp6.2.2.2.2.2.2.2.2.2.2.2
  have c36 := q_inO_c3 t hT A O
  exact ⟨⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22⟩, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36⟩

lemma q_full0 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 0) (H : (Tip0 t ∧ InE t 17 ∧ OrE t)) :
    (Tip1 (t + 1) ∧ InO (t + 1) 17 ∧ OrO (t + 1)) := by
  obtain ⟨H, hI, hO⟩ := H
  exact ⟨q_tip0 t (by omega) H, q_inE t hT (q_A0 t ht H hI) hO⟩

lemma q_full1 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 1) (H : (Tip1 t ∧ InO t 17 ∧ OrO t)) :
    (Tip2 (t + 1) ∧ InE (t + 1) 17 ∧ OrE (t + 1)) := by
  obtain ⟨H, hI, hO⟩ := H
  exact ⟨q_tip1 t (by omega) H, q_inO t hT (q_A1 t ht H hI) hO⟩

lemma q_full2 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 2) (H : (Tip2 t ∧ InE t 17 ∧ OrE t)) :
    (Tip3 (t + 1) ∧ InO (t + 1) 17 ∧ OrO (t + 1)) := by
  obtain ⟨H, hI, hO⟩ := H
  exact ⟨q_tip2 t (by omega) H, q_inE t hT (q_A2 t ht H hI) hO⟩

lemma q_full3 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 3) (H : (Tip3 t ∧ InO t 17 ∧ OrO t)) :
    (Tip4 (t + 1) ∧ InE (t + 1) 17 ∧ OrE (t + 1)) := by
  obtain ⟨H, hI, hO⟩ := H
  exact ⟨q_tip3 t (by omega) H, q_inO t hT (q_A3 t ht H hI) hO⟩

lemma q_full4 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 4) (H : (Tip4 t ∧ InE t 17 ∧ OrE t)) :
    (Tip5 (t + 1) ∧ InO (t + 1) 17 ∧ OrO (t + 1)) := by
  obtain ⟨H, hI, hO⟩ := H
  exact ⟨q_tip4 t (by omega) H, q_inE t hT (q_A4 t ht H hI) hO⟩

lemma q_full5 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 5) (H : (Tip5 t ∧ InO t 17 ∧ OrO t)) :
    (Tip6 (t + 1) ∧ InE (t + 1) 17 ∧ OrE (t + 1)) := by
  obtain ⟨H, hI, hO⟩ := H
  exact ⟨q_tip5 t (by omega) H, q_inO t hT (q_A5 t ht H hI) hO⟩

lemma q_full6 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 6) (H : (Tip6 t ∧ InE t 17 ∧ OrE t)) :
    (Tip7 (t + 1) ∧ InO (t + 1) 17 ∧ OrO (t + 1)) := by
  obtain ⟨H, hI, hO⟩ := H
  exact ⟨q_tip6 t (by omega) H, q_inE t hT (q_A6 t ht H hI) hO⟩

lemma q_full7 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 7) (H : (Tip7 t ∧ InO t 17 ∧ OrO t)) :
    (Tip8 (t + 1) ∧ InE (t + 1) 17 ∧ OrE (t + 1)) := by
  obtain ⟨H, hI, hO⟩ := H
  exact ⟨q_tip7 t (by omega) H, q_inO t hT (q_A7 t ht H hI) hO⟩

lemma q_full8 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 8) (H : (Tip8 t ∧ InE t 17 ∧ OrE t)) :
    (Tip9 (t + 1) ∧ InO (t + 1) 17 ∧ OrO (t + 1)) := by
  obtain ⟨H, hI, hO⟩ := H
  exact ⟨q_tip8 t (by omega) H, q_inE t hT (q_A8 t ht H hI) hO⟩

lemma q_full9 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 9) (H : (Tip9 t ∧ InO t 17 ∧ OrO t)) :
    (Tip10 (t + 1) ∧ InE (t + 1) 17 ∧ OrE (t + 1)) := by
  obtain ⟨H, hI, hO⟩ := H
  exact ⟨q_tip9 t (by omega) H, q_inO t hT (q_A9 t ht H hI) hO⟩

lemma q_full10 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 10) (H : (Tip10 t ∧ InE t 17 ∧ OrE t)) :
    (Tip11 (t + 1) ∧ InO (t + 1) 17 ∧ OrO (t + 1)) := by
  obtain ⟨H, hI, hO⟩ := H
  exact ⟨q_tip10 t (by omega) H, q_inE t hT (q_A10 t ht H hI) hO⟩

lemma q_full11 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 11) (H : (Tip11 t ∧ InO t 17 ∧ OrO t)) :
    (Tip12 (t + 1) ∧ InE (t + 1) 17 ∧ OrE (t + 1)) := by
  obtain ⟨H, hI, hO⟩ := H
  exact ⟨q_tip11 t (by omega) H, q_inO t hT (q_A11 t ht H hI) hO⟩

lemma q_full12 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 12) (H : (Tip12 t ∧ InE t 17 ∧ OrE t)) :
    (Tip13 (t + 1) ∧ InO (t + 1) 17 ∧ OrO (t + 1)) := by
  obtain ⟨H, hI, hO⟩ := H
  exact ⟨q_tip12 t (by omega) H, q_inE t hT (q_A12 t ht H hI) hO⟩

lemma q_full13 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 13) (H : (Tip13 t ∧ InO t 17 ∧ OrO t)) :
    (Tip14 (t + 1) ∧ InE (t + 1) 17 ∧ OrE (t + 1)) := by
  obtain ⟨H, hI, hO⟩ := H
  exact ⟨q_tip13 t (by omega) H, q_inO t hT (q_A13 t ht H hI) hO⟩

lemma q_full14 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 14) (H : (Tip14 t ∧ InE t 17 ∧ OrE t)) :
    (Tip15 (t + 1) ∧ InO (t + 1) 17 ∧ OrO (t + 1)) := by
  obtain ⟨H, hI, hO⟩ := H
  exact ⟨q_tip14 t (by omega) H, q_inE t hT (q_A14 t ht H hI) hO⟩

lemma q_full15 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 15) (H : (Tip15 t ∧ InO t 17 ∧ OrO t)) :
    (Tip0 (t + 1) ∧ InE (t + 1) 17 ∧ OrE (t + 1)) := by
  obtain ⟨H, hI, hO⟩ := H
  exact ⟨q_tip15 t (by omega) H, q_inO t hT (q_A15 t ht H hI) hO⟩

/-- Cells known at time 1: entry `k` of row `y` is the cell `(t - k, y)`. -/
def E1L : List (List (Option Bool)) :=
  [[some false, some false, some false, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, some false, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, none, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, none, none, some true, some true, some true],
   [none, none, none, none, none, none, none, none, none, none, some true]]

def E1 (t : ℕ) : Prop := QH t E1L

/-- Cells known at time 2: entry `k` of row `y` is the cell `(t - k, y)`. -/
def E2L : List (List (Option Bool)) :=
  [[some false, some false, some true, some false, some false, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, some true, some false, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, some false, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, none, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, none, none, some true, some true, some true],
   [none, none, none, none, none, none, none, none, none, none, some true]]

def E2 (t : ℕ) : Prop := QH t E2L

/-- Cells known at time 3: entry `k` of row `y` is the cell `(t - k, y)`. -/
def E3L : List (List (Option Bool)) :=
  [[some false, some false, some false, some false, some false, some false, some false, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, some false, some true, some false, some true, some false, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, some false, some false, some false, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, some false, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, none, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, none, none, some true, some true, some true],
   [none, none, none, none, none, none, none, none, none, none, some true]]

def E3 (t : ℕ) : Prop := QH t E3L

/-- Cells known at time 4: entry `k` of row `y` is the cell `(t - k, y)`. -/
def E4L : List (List (Option Bool)) :=
  [[some false, some false, some true, some false, some true, some false, some true, some false, some false, some true, some true, some true, some true, some true, some true],
   [none, some true, some false, some false, some false, some false, some false, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, some true, some false, some true, some false, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, some true, some false, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, some false, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, some true, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, none, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, none, none, some true, some true, some true],
   [none, none, none, none, none, none, none, none, none, none, some true]]

def E4 (t : ℕ) : Prop := QH t E4L

/-- Cells known at time 5: entry `k` of row `y` is the cell `(t - k, y)`. -/
def E5L : List (List (Option Bool)) :=
  [[some false, some false, some false, some false, some false, some false, some false, some false, some false, some false, some false, some true, some true, some true, some true],
   [none, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some true, some true, some true, some true],
   [none, none, some true, some true, some false, some false, some false, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, some true, some true, some false, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, some false, some false, some false, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, some false, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, some true, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, none, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, none, none, some true, some true, some true],
   [none, none, none, none, none, none, none, none, none, none, some true]]

def E5 (t : ℕ) : Prop := QH t E5L

/-- Cells known at time 6: entry `k` of row `y` is the cell `(t - k, y)`. -/
def E6L : List (List (Option Bool)) :=
  [[some false, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some false, some true, some true],
   [none, some true, some false, some true, some false, some false, some false, some false, some false, some true, some false, some true, some true, some true, some true],
   [none, none, some false, some true, some true, some false, some true, some false, some true, some true, some false, some true, some true, some true, some true],
   [none, none, none, some true, some true, some true, some false, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, some false, some false, some true, some false, some false, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, some true, some false, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, some false, some true, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, some true, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, none, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, none, none, some true, some true, some true],
   [none, none, none, none, none, none, none, none, none, none, some true]]

def E6 (t : ℕ) : Prop := QH t E6L

/-- Cells known at time 7: entry `k` of row `y` is the cell `(t - k, y)`. -/
def E7L : List (List (Option Bool)) :=
  [[some false, some false, some false, some false, some true, some false, some false, some false, some false, some false, some true, some false, some false, some false, some false],
   [none, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true],
   [none, none, some false, some false, some false, some true, some false, some false, some false, some true, some false, some false, some false, some true, some true],
   [none, none, none, some false, some true, some false, some true, some true, some true, some false, some true, some false, some true, some true, some true],
   [none, none, none, none, some false, some false, some false, some false, some false, some false, some false, some true, some true, some true, some true, some true],
   [none, none, none, none, none, some false, some true, some false, some true, some false, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, some false, some false, some false, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, some false, some true, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, none, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, none, none, some true, some true, some true],
   [none, none, none, none, none, none, none, none, none, none, some true]]

def E7 (t : ℕ) : Prop := QH t E7L

/-- Cells known at time 8: entry `k` of row `y` is the cell `(t - k, y)`. -/
def E8L : List (List (Option Bool)) :=
  [[some false, some false, some true, some false, some false, some true, some false, some false, some true, some false, some false, some true, some false, some false, some true],
   [none, some true, some false, some false, some false, some true, some false, some false, some false, some false, some false, some true, some false, some false, some false, some true],
   [none, none, some true, some false, some true, some false, some false, some false, some false, some false, some false, some false, some true, some false, some true],
   [none, none, none, some true, some false, some false, some false, some true, some true, some true, some false, some false, some false, some true, some true],
   [none, none, none, none, some true, some false, some true, some false, some false, some false, some true, some false, some true, some true, some true, some true],
   [none, none, none, none, none, some true, some false, some false, some false, some false, some false, some true, some true, some true, some true],
   [none, none, none, none, none, none, some true, some false, some true, some false, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, some true, some false, some true, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, none, some false, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, none, none, some true, some true, some true]]

def E8 (t : ℕ) : Prop := QH t E8L

/-- Cells known at time 9: entry `k` of row `y` is the cell `(t - k, y)`. -/
def E9L : List (List (Option Bool)) :=
  [[some false, some false, some false, some false, some false, some false, some true, some false, some false, some false, some false, some false, some true, some false, some false],
   [none, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false],
   [none, none, some true, some true, some false, some false, some false, some true, some false, some false, some false, some true, some false, some false, some false],
   [none, none, none, some true, some true, some false, some true, some false, some true, some true, some true, some false, some true, some false, some true],
   [none, none, none, none, some true, some true, some false, some false, some false, some false, some false, some false, some false, some true, some true, some true],
   [none, none, none, none, none, some true, some true, some false, some true, some false, some true, some false, some true, some true, some true],
   [none, none, none, none, none, none, some true, some true, some false, some false, some false, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, some true, some true, some false, some true, some true, some true, some true],
   [none, none, none, none, none, none, none, none, some false, some false, some false, some true, some true],
   [none, none, none, none, none, none, none, none, none, some false, some true]]

def E9 (t : ℕ) : Prop := QH t E9L

/-- Cells known at time 10: entry `k` of row `y` is the cell `(t - k, y)`. -/
def E10L : List (List (Option Bool)) :=
  [[some false, some false, some true, some false, some true, some false, some false, some true, some false, some false, some true, some false, some false, some true, some false],
   [none, some true, some false, some true, some false, some false, some false, some true, some false, some false, some false, some false, some false, some true, some false, some false],
   [none, none, some false, some true, some true, some false, some true, some false, some false, some false, some false, some false, some false, some false, some true, some false],
   [none, none, none, some true, some true, some true, some false, some false, some false, some true, some true, some true, some false, some false, some false, some true],
   [none, none, none, none, some true, some true, some true, some false, some true, some false, some false, some false, some true, some false, none, some true],
   [none, none, none, none, none, some true, some true, some true, some false, some false, some false, some false, some false, some true],
   [none, none, none, none, none, none, some true, some true, some true, some false, some true, some false, some true, some true, some true],
   [none, none, none, none, none, none, none, some true, some true, some true, some false, some true, some true, some true],
   [none, none, none, none, none, none, none, none, some false, some false, some true, some false],
   [none, none, none, none, none, none, none, none, none, some true, some false]]

def E10 (t : ℕ) : Prop := QH t E10L

/-- Cells known at time 11: entry `k` of row `y` is the cell `(t - k, y)`. -/
def E11L : List (List (Option Bool)) :=
  [[some false, some false, some false, some false, some true, some false, some false, some false, some true, some false, some false, some false, some false, some false, some true, some false],
   [none, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false],
   [none, none, some false, some false, some false, some true, some false, some false, some false, some true, some false, some false, some false, some true, some false, some false, some false],
   [none, none, none, some false, some true, some true, some true, some false, some true, some false, some true, some true, some true, some false, some true, some false, some true],
   [none, none, none, none, some true, some true, some true, some true, some false, some false, some false, some false, some false, some false, some false],
   [none, none, none, none, none, some true, some true, some true, some true, some false, some true, some false, some true, some false, some true],
   [none, none, none, none, none, none, some true, some true, some true, some true, some false, some false, some false, none, some true],
   [none, none, none, none, none, none, none, some true, some true, some false, some true, some true, some true],
   [none, none, none, none, none, none, none, none, some false, some false, some false, some false],
   [none, none, none, none, none, none, none, none, none, some false]]

def E11 (t : ℕ) : Prop := QH t E11L

/-- Cells known at time 12: entry `k` of row `y` is the cell `(t - k, y)`. -/
def E12L : List (List (Option Bool)) :=
  [[some false, some false, some true, some false, some false, some true, some false, some false, some false, some true, some false, some false, some true, some false, some false, some true, some false],
   [none, some true, some false, some false, some false, some true, some false, some false, some false, some true, some false, some false, some false, some false, some false, some true, some false],
   [none, none, some true, some false, some true, some false, some true, some false, some true, some false, some false, some false, some false, some false, some false, some false, some true, some false],
   [none, none, none, some true, some false, some true, some true, some true, some false, some false, some false, some true, some true, some true, some false, some false, some false],
   [none, none, none, none, some false, some true, some true, some true, some true, some false, some true, some false, some false, some false, some true, some false],
   [none, none, none, none, none, some true, some true, some true, some true, some true, some false, some false, some false, some false, some false, some true],
   [none, none, none, none, none, none, some true, some true, some true, some true, some true, some false, some false, some false],
   [none, none, none, none, none, none, none, some true, some true, some true, some false, some true, some true],
   [none, none, none, none, none, none, none, none, some false, some false, some true, some false],
   [none, none, none, none, none, none, none, none, none, none, some false]]

def E12 (t : ℕ) : Prop := QH t E12L

/-- Cells known at time 13: entry `k` of row `y` is the cell `(t - k, y)`. -/
def E13L : List (List (Option Bool)) :=
  [[some false, some false, some false, some false, some false, some false, some true, some false, some true, some false, some true, some false, some false, some false, some false, some false, some true, some false],
   [none, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true],
   [none, none, some true, some true, some false, some false, some true, some true, some false, some false, some false, some true, some false, some false, some false, some true, some false, some false],
   [none, none, none, some true, some true, some false, some true, some true, some true, some false, some true, some false, some true, some true, some true, some false],
   [none, none, none, none, some false, some false, some false, some true, some true, some true, some false, some false, some false, some false, some false, some false, some false],
   [none, none, none, none, none, some false, some true, some true, none, some true, some true, some false, some true, some true, some true, some false],
   [none, none, none, none, none, none, some true, some true, some true, some true, some true, some true, some false, some false],
   [none, none, none, none, none, none, none, some true, some true, some false, some true, some true, some true],
   [none, none, none, none, none, none, none, none, some false, some false, some false, some false]]

def E13 (t : ℕ) : Prop := QH t E13L

/-- Cells known at time 14: entry `k` of row `y` is the cell `(t - k, y)`. -/
def E14L : List (List (Option Bool)) :=
  [[some false, some false, some true, some false, some true, some false, some false, some true, some false, some true, some false, some true, some false, some false, some true, some false, some false, some true],
   [none, some true, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false, some false, some false, some false, some false, some true],
   [none, none, some false, some true, some true, some false, some false, some false, some true, some false, some true, some false, some false, some false, some false, some false, some false, some false],
   [none, none, none, some true, some true, some true, some false, some true, some true, some true, some false, some false, some false, some true, some true, some true, some false],
   [none, none, none, none, some false, some false, some true, some false, some false, none, some true, some false, some true, some false, some false, some false, some true],
   [none, none, none, none, none, some true, some false, some true, none, some true, none, some true, some false, some true, some true, some true],
   [none, none, none, none, none, none, some false, some true, some true, none, some false, some true, some true],
   [none, none, none, none, none, none, none, some true, some true, some true, some false, some true, some false],
   [none, none, none, none, none, none, none, none, some false, some false]]

def E14 (t : ℕ) : Prop := QH t E14L

/-- Cells known at time 15: entry `k` of row `y` is the cell `(t - k, y)`. -/
def E15L : List (List (Option Bool)) :=
  [[some false, some false, some false, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false, some false, some false, some false, some false],
   [none, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true],
   [none, none, some false, some false, some false, some true, some false, some true, some false, some true, some true, some false, some false, some true, some false, some false, some false, some true],
   [none, none, none, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some true, some true],
   [none, none, none, none, some false, some false, some false, some false, some false, none, some false, none, some false, some false, some false, some false, some false],
   [none, none, none, none, none, some false, some true, some false, some true, some false, none, some false, some true, some true, some true],
   [none, none, none, none, none, none, some false, some false, some false, none, none, some false, some false, some true],
   [none, none, none, none, none, none, none, some false, some true, some false, some true],
   [none, none, none, none, none, none, none, none, some false, some false]]

def E15 (t : ℕ) : Prop := QH t E15L

/-- Cells known at time 16: entry `k` of row `y` is the cell `(t - k, y)`. -/
def E16L : List (List (Option Bool)) :=
  [[some false, some false, some true, some false, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false, some false, some true, some false],
   [none, some true, some false, some false, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false, some false, some false, some false, some false],
   [none, none, some true, some false, some true, some false, some false, some true, some false, some true, none, some false, some false, some false, some false, some false, some false, some false],
   [none, none, none, some true, some false, some false, some false, some false, some false, some false, none, some true, some false, some false, some false, some true, some true, some true],
   [none, none, none, none, some true, some false, some true, some false, some true, some false, none, none, none, some false, none, some false, some false, some false],
   [none, none, none, none, none, some true, some false, some false, some false, some false, none, none, some false, some true, some false],
   [none, none, none, none, none, none, some true, some false, some true, some false, none, none, none, some false],
   [none, none, none, none, none, none, none, some true, some false, some false, some false],
   [none, none, none, none, none, none, none, none, some true, some false]]

def E16 (t : ℕ) : Prop := QH t E16L

/-- Cells known at time 17: entry `k` of row `y` is the cell `(t - k, y)`. -/
def E17L : List (List (Option Bool)) :=
  [[some false, some false, some false, some false, some false, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some false, some false, some false],
   [none, some false, some true, some false, some true, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true],
   [none, none, some true, some true, some false, some false, some false, some false, some false, some false, some true, none, some false, some true, some false, some true, some false, some false],
   [none, none, none, some true, some true, some false, some true, some false, some false, some false, some false, none, none, some false, some true, some false, some true, some true, some true],
   [none, none, none, none, some true, some true, some false, some false, some false, some false, some false, none, none, none, some false, none, some false, some false, some false],
   [none, none, none, none, none, some true, some true, some false, some true, some false, none, none, none, none, some false],
   [none, none, none, none, none, none, some true, some true, some false, some false, some false],
   [none, none, none, none, none, none, none, some true, some true, some false, some true],
   [none, none, none, none, none, none, none, none, some true]]

def E17 (t : ℕ) : Prop := QH t E17L

/-- Cells known at time 18: entry `k` of row `y` is the cell `(t - k, y)`. -/
def E18L : List (List (Option Bool)) :=
  [[some false, some false, some true, some false, some true, some false, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false, some false, some true, some false],
   [none, some true, some false, some true, some false, some false, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false, some false, some false],
   [none, none, some false, some true, some true, some false, some true, some false, some true, some true, some false, some true, none, none, some false, some true, some false, some false, some false],
   [none, none, none, some true, some true, some true, some false, some false, some false, some true, some true, some false, none, none, none, some false, none, some true, some true],
   [none, none, none, none, some true, some true, some true, some false, some true, some false, some true, none, none, none, none, some false, none, some false, some false],
   [none, none, none, none, none, some true, some true, some true, some false, some false, some false],
   [none, none, none, none, none, none, some true, some true, some true, some false, some true, some false],
   [none, none, none, none, none, none, none, some true, some true, none, some false],
   [none, none, none, none, none, none, none, none, some true]]

def E18 (t : ℕ) : Prop := QH t E18L

/-- Cells known at time 19: entry `k` of row `y` is the cell `(t - k, y)`. -/
def E19L : List (List (Option Bool)) :=
  [[some false, some false, some false, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false, some true, some false, some true, some false, some false, some false],
   [none, some false, some true, some false, some true, some false, some true, some false, some true, some false, some false, some false, some true, some false, some true, some false, some true, some false, some true, some false],
   [none, none, some false, some false, some false, some true, some false, some false, some false, some true, some true, some false, none, none, none, some false, some true, none, some false, some false],
   [none, none, none, some false, some true, some true, some true, some false, some true, some false, some true, some true, none, none, none, none, some false, none, some true, some true],
   [none, none, none, none, some true, some true, some true, some true, some false, some false, some false, some true, none, none, none, none, none, none, some false, some false],
   [none, none, none, none, none, some true, some true, some true, some true, some false, some true, some false],
   [none, none, none, none, none, none, some true, some true, some true, some true, some false, some false],
   [none, none, none, none, none, none, none, some true, some true],
   [none, none, none, none, none, none, none, none, some true]]

def E19 (t : ℕ) : Prop := QH t E19L

lemma q_E1 : E1 1 := q_H1 E1L (by decide)

lemma q_E2 : E2 2 := q_step 1 (by decide) E1L E2L q_E1 (by decide)

lemma q_E3 : E3 3 := q_step 2 (by decide) E2L E3L q_E2 (by decide)

lemma q_E4 : E4 4 := q_step 3 (by decide) E3L E4L q_E3 (by decide)

lemma q_E5 : E5 5 := q_step 4 (by decide) E4L E5L q_E4 (by decide)

lemma q_E6 : E6 6 := q_step 5 (by decide) E5L E6L q_E5 (by decide)

lemma q_E7 : E7 7 := q_step 6 (by decide) E6L E7L q_E6 (by decide)

lemma q_E8 : E8 8 := q_step 7 (by decide) E7L E8L q_E7 (by decide)

lemma q_E9 : E9 9 := q_step 8 (by decide) E8L E9L q_E8 (by decide)

lemma q_E10 : E10 10 := q_step 9 (by decide) E9L E10L q_E9 (by decide)

lemma q_E11 : E11 11 := q_step 10 (by decide) E10L E11L q_E10 (by decide)

lemma q_E12 : E12 12 := q_step 11 (by decide) E11L E12L q_E11 (by decide)

lemma q_E13 : E13 13 := q_step 12 (by decide) E12L E13L q_E12 (by decide)

lemma q_E14 : E14 14 := q_step 13 (by decide) E13L E14L q_E13 (by decide)

lemma q_E15 : E15 15 := q_step 14 (by decide) E14L E15L q_E14 (by decide)

lemma q_E16 : E16 16 := q_step 15 (by decide) E15L E16L q_E15 (by decide)

lemma q_E17 : E17 17 := q_step 16 (by decide) E16L E17L q_E16 (by decide)

lemma q_E18 : E18 18 := q_step 17 (by decide) E17L E18L q_E17 (by decide)

lemma q_E19 : E19 19 := q_step 18 (by decide) E18L E19L q_E18 (by decide)

/-- The invariant at time 19. -/
lemma q_base : (Tip3 19 ∧ InO 19 17 ∧ OrO 19) := by
  have H := q_E19
  refine ⟨q_step 18 (by decide) E18L Tip3L q_E18 (by decide), ?_, ?_⟩
  · unfold InO
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
  · unfold OrO
    exact ⟨q_get _ E19L H 19 0 false (by decide) (by decide) rfl 19 0 rfl rfl _ (by norm_num), q_get _ E19L H 18 0 false (by decide) (by decide) rfl 18 0 rfl rfl _ (by norm_num), q_get _ E19L H 17 0 false (by decide) (by decide) rfl 17 0 rfl rfl _ (by norm_num), q_get _ E19L H 16 0 true (by decide) (by decide) rfl 16 0 rfl rfl _ (by norm_num), q_get _ E19L H 19 1 false (by decide) (by decide) rfl 19 1 rfl rfl _ (by norm_num), q_get _ E19L H 18 1 true (by decide) (by decide) rfl 18 1 rfl rfl _ (by norm_num), q_get _ E19L H 17 1 false (by decide) (by decide) rfl 17 1 rfl rfl _ (by norm_num), q_get _ E19L H 16 1 true (by decide) (by decide) rfl 16 1 rfl rfl _ (by norm_num), q_get _ E19L H 19 2 false (by decide) (by decide) rfl 19 2 rfl rfl _ (by norm_num), q_get _ E19L H 18 2 false (by decide) (by decide) rfl 18 2 rfl rfl _ (by norm_num), q_get _ E19L H 19 3 true (by decide) (by decide) rfl 19 3 rfl rfl _ (by norm_num), q_get _ E19L H 18 3 true (by decide) (by decide) rfl 18 3 rfl rfl _ (by norm_num), q_get _ E19L H 19 4 false (by decide) (by decide) rfl 19 4 rfl rfl _ (by norm_num), q_get _ E19L H 18 4 false (by decide) (by decide) rfl 18 4 rfl rfl _ (by norm_num)⟩

/-- The invariant holds from time 19 on. -/
lemma q_inv (j : ℕ) : (Tip3 (16 * j + 19) ∧ InO (16 * j + 19) 17 ∧ OrO (16 * j + 19)) ∧
    (Tip4 (16 * j + 20) ∧ InE (16 * j + 20) 17 ∧ OrE (16 * j + 20)) ∧
    (Tip5 (16 * j + 21) ∧ InO (16 * j + 21) 17 ∧ OrO (16 * j + 21)) ∧
    (Tip6 (16 * j + 22) ∧ InE (16 * j + 22) 17 ∧ OrE (16 * j + 22)) ∧
    (Tip7 (16 * j + 23) ∧ InO (16 * j + 23) 17 ∧ OrO (16 * j + 23)) ∧
    (Tip8 (16 * j + 24) ∧ InE (16 * j + 24) 17 ∧ OrE (16 * j + 24)) ∧
    (Tip9 (16 * j + 25) ∧ InO (16 * j + 25) 17 ∧ OrO (16 * j + 25)) ∧
    (Tip10 (16 * j + 26) ∧ InE (16 * j + 26) 17 ∧ OrE (16 * j + 26)) ∧
    (Tip11 (16 * j + 27) ∧ InO (16 * j + 27) 17 ∧ OrO (16 * j + 27)) ∧
    (Tip12 (16 * j + 28) ∧ InE (16 * j + 28) 17 ∧ OrE (16 * j + 28)) ∧
    (Tip13 (16 * j + 29) ∧ InO (16 * j + 29) 17 ∧ OrO (16 * j + 29)) ∧
    (Tip14 (16 * j + 30) ∧ InE (16 * j + 30) 17 ∧ OrE (16 * j + 30)) ∧
    (Tip15 (16 * j + 31) ∧ InO (16 * j + 31) 17 ∧ OrO (16 * j + 31)) ∧
    (Tip0 (16 * j + 32) ∧ InE (16 * j + 32) 17 ∧ OrE (16 * j + 32)) ∧
    (Tip1 (16 * j + 33) ∧ InO (16 * j + 33) 17 ∧ OrO (16 * j + 33)) ∧
    (Tip2 (16 * j + 34) ∧ InE (16 * j + 34) 17 ∧ OrE (16 * j + 34)) := by
  induction j with
  | zero =>
    have A0 : (Tip3 19 ∧ InO 19 17 ∧ OrO 19) := q_base
    have A1 : (Tip4 20 ∧ InE 20 17 ∧ OrE 20) := q_full3 19 (by norm_num) (by norm_num) A0
    have A2 : (Tip5 21 ∧ InO 21 17 ∧ OrO 21) := q_full4 20 (by norm_num) (by norm_num) A1
    have A3 : (Tip6 22 ∧ InE 22 17 ∧ OrE 22) := q_full5 21 (by norm_num) (by norm_num) A2
    have A4 : (Tip7 23 ∧ InO 23 17 ∧ OrO 23) := q_full6 22 (by norm_num) (by norm_num) A3
    have A5 : (Tip8 24 ∧ InE 24 17 ∧ OrE 24) := q_full7 23 (by norm_num) (by norm_num) A4
    have A6 : (Tip9 25 ∧ InO 25 17 ∧ OrO 25) := q_full8 24 (by norm_num) (by norm_num) A5
    have A7 : (Tip10 26 ∧ InE 26 17 ∧ OrE 26) := q_full9 25 (by norm_num) (by norm_num) A6
    have A8 : (Tip11 27 ∧ InO 27 17 ∧ OrO 27) := q_full10 26 (by norm_num) (by norm_num) A7
    have A9 : (Tip12 28 ∧ InE 28 17 ∧ OrE 28) := q_full11 27 (by norm_num) (by norm_num) A8
    have A10 : (Tip13 29 ∧ InO 29 17 ∧ OrO 29) := q_full12 28 (by norm_num) (by norm_num) A9
    have A11 : (Tip14 30 ∧ InE 30 17 ∧ OrE 30) := q_full13 29 (by norm_num) (by norm_num) A10
    have A12 : (Tip15 31 ∧ InO 31 17 ∧ OrO 31) := q_full14 30 (by norm_num) (by norm_num) A11
    have A13 : (Tip0 32 ∧ InE 32 17 ∧ OrE 32) := q_full15 31 (by norm_num) (by norm_num) A12
    have A14 : (Tip1 33 ∧ InO 33 17 ∧ OrO 33) := q_full0 32 (by norm_num) (by norm_num) A13
    have A15 : (Tip2 34 ∧ InE 34 17 ∧ OrE 34) := q_full1 33 (by norm_num) (by norm_num) A14
    exact ⟨A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15⟩
  | succ j ih =>
    have A0 := q_full2 _ (by omega) (by omega) ih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have A1 := q_full3 _ (by omega) (by omega) A0
    have A2 := q_full4 _ (by omega) (by omega) A1
    have A3 := q_full5 _ (by omega) (by omega) A2
    have A4 := q_full6 _ (by omega) (by omega) A3
    have A5 := q_full7 _ (by omega) (by omega) A4
    have A6 := q_full8 _ (by omega) (by omega) A5
    have A7 := q_full9 _ (by omega) (by omega) A6
    have A8 := q_full10 _ (by omega) (by omega) A7
    have A9 := q_full11 _ (by omega) (by omega) A8
    have A10 := q_full12 _ (by omega) (by omega) A9
    have A11 := q_full13 _ (by omega) (by omega) A10
    have A12 := q_full14 _ (by omega) (by omega) A11
    have A13 := q_full15 _ (by omega) (by omega) A12
    have A14 := q_full0 _ (by omega) (by omega) A13
    have A15 := q_full1 _ (by omega) (by omega) A14
    have e0 : 16 * (j + 1) + 19 = 16 * j + 34 + 1 := by ring
    have e1 : 16 * (j + 1) + 20 = 16 * j + 34 + 1 + 1 := by ring
    have e2 : 16 * (j + 1) + 21 = 16 * j + 34 + 1 + 1 + 1 := by ring
    have e3 : 16 * (j + 1) + 22 = 16 * j + 34 + 1 + 1 + 1 + 1 := by ring
    have e4 : 16 * (j + 1) + 23 = 16 * j + 34 + 1 + 1 + 1 + 1 + 1 := by ring
    have e5 : 16 * (j + 1) + 24 = 16 * j + 34 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    have e6 : 16 * (j + 1) + 25 = 16 * j + 34 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    have e7 : 16 * (j + 1) + 26 = 16 * j + 34 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    have e8 : 16 * (j + 1) + 27 = 16 * j + 34 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    have e9 : 16 * (j + 1) + 28 = 16 * j + 34 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    have e10 : 16 * (j + 1) + 29 = 16 * j + 34 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    have e11 : 16 * (j + 1) + 30 = 16 * j + 34 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    have e12 : 16 * (j + 1) + 31 = 16 * j + 34 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    have e13 : 16 * (j + 1) + 32 = 16 * j + 34 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    have e14 : 16 * (j + 1) + 33 = 16 * j + 34 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    have e15 : 16 * (j + 1) + 34 = 16 * j + 34 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15]
    exact ⟨A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15⟩

lemma q_at3 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 3) : (Tip3 t ∧ InO t 17 ∧ OrO t) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 16 * j + 19 := ⟨(t - 19) / 16, by omega⟩
  exact (q_inv j).1

lemma q_at4 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 4) : (Tip4 t ∧ InE t 17 ∧ OrE t) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 16 * j + 20 := ⟨(t - 20) / 16, by omega⟩
  exact (q_inv j).2.1

lemma q_at5 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 5) : (Tip5 t ∧ InO t 17 ∧ OrO t) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 16 * j + 21 := ⟨(t - 21) / 16, by omega⟩
  exact (q_inv j).2.2.1

lemma q_at6 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 6) : (Tip6 t ∧ InE t 17 ∧ OrE t) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 16 * j + 22 := ⟨(t - 22) / 16, by omega⟩
  exact (q_inv j).2.2.2.1

lemma q_at7 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 7) : (Tip7 t ∧ InO t 17 ∧ OrO t) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 16 * j + 23 := ⟨(t - 23) / 16, by omega⟩
  exact (q_inv j).2.2.2.2.1

lemma q_at8 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 8) : (Tip8 t ∧ InE t 17 ∧ OrE t) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 16 * j + 24 := ⟨(t - 24) / 16, by omega⟩
  exact (q_inv j).2.2.2.2.2.1

lemma q_at9 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 9) : (Tip9 t ∧ InO t 17 ∧ OrO t) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 16 * j + 25 := ⟨(t - 25) / 16, by omega⟩
  exact (q_inv j).2.2.2.2.2.2.1

lemma q_at10 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 10) : (Tip10 t ∧ InE t 17 ∧ OrE t) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 16 * j + 26 := ⟨(t - 26) / 16, by omega⟩
  exact (q_inv j).2.2.2.2.2.2.2.1

lemma q_at11 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 11) : (Tip11 t ∧ InO t 17 ∧ OrO t) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 16 * j + 27 := ⟨(t - 27) / 16, by omega⟩
  exact (q_inv j).2.2.2.2.2.2.2.2.1

lemma q_at12 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 12) : (Tip12 t ∧ InE t 17 ∧ OrE t) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 16 * j + 28 := ⟨(t - 28) / 16, by omega⟩
  exact (q_inv j).2.2.2.2.2.2.2.2.2.1

lemma q_at13 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 13) : (Tip13 t ∧ InO t 17 ∧ OrO t) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 16 * j + 29 := ⟨(t - 29) / 16, by omega⟩
  exact (q_inv j).2.2.2.2.2.2.2.2.2.2.1

lemma q_at14 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 14) : (Tip14 t ∧ InE t 17 ∧ OrE t) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 16 * j + 30 := ⟨(t - 30) / 16, by omega⟩
  exact (q_inv j).2.2.2.2.2.2.2.2.2.2.2.1

lemma q_at15 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 15) : (Tip15 t ∧ InO t 17 ∧ OrO t) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 16 * j + 31 := ⟨(t - 31) / 16, by omega⟩
  exact (q_inv j).2.2.2.2.2.2.2.2.2.2.2.2.1

lemma q_at0 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 0) : (Tip0 t ∧ InE t 17 ∧ OrE t) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 16 * j + 32 := ⟨(t - 32) / 16, by omega⟩
  exact (q_inv j).2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma q_at1 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 1) : (Tip1 t ∧ InO t 17 ∧ OrO t) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 16 * j + 33 := ⟨(t - 33) / 16, by omega⟩
  exact (q_inv j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma q_at2 (t : ℕ) (hT : 19 ≤ t) (ht : t % 16 = 2) : (Tip2 t ∧ InE t 17 ∧ OrE t) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 16 * j + 34 := ⟨(t - 34) / 16, by omega⟩
  exact (q_inv j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- The digits: the axis cell `(i, 0)` at time `n`. -/
def gsq (n i : ℕ) : ℕ := (state n (i : ℤ) 0).toNat

/-- The periodic digit string at even times. -/
def pcE (i : ℕ) : ℕ := if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 0 else if i = 3 then 1 else if i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 then 1 else 0

/-- The periodic digit string at odd times. -/
def pcO (i : ℕ) : ℕ := if i = 0 then 0 else if i = 1 then 0 else if i = 2 then 0 else if i = 3 then 1 else if i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 then 1 else 0

/-- The value of the digit string `g 0, ..., g (n - 1)` (least significant first). -/
def Dq (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Dq g n + g n * 10 ^ n

/-- The digit sum as a natural number. -/
def aN (n : ℕ) : ℕ := Dq (gsq n) (n + 1)

lemma q_sum (g : ℕ → ℕ) (n : ℕ) : ∑ k ∈ Finset.range n, g k * 10 ^ k = Dq g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ih, Dq]

lemma q_link (g : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), g (n - i) * 10 ^ (n - i) = Dq g (n + 1) := by
  rw [← q_sum]
  exact Finset.sum_range_reflect (fun k => g k * 10 ^ k) (n + 1)

lemma q_sumN (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (state n ((j : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - j) = aN n := by
  have e : ∀ k ∈ Finset.range (n + 1),
      (state n ((k : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - k) = gsq n (n - k) * 10 ^ (n - k) := by
    intro k hk
    have h := Finset.mem_range.mp hk
    have hs : state n ((k : ℤ) - (n : ℤ)) 0 = state n ((n - k : ℕ) : ℤ) 0 := by
      rw [show (k : ℤ) - (n : ℤ) = -((n - k : ℕ) : ℤ) by omega]
      exact q_symX n _ 0
    rw [hs]
    rfl
  rw [Finset.sum_congr rfl e]
  exact q_link (gsq n) n

lemma q_congr (g h : ℕ → ℕ) (m : ℕ) (H : ∀ i, i < m → g i = h i) : Dq g m = Dq h m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 := ih (fun i hi => H i (by omega))
    have h2 := H m (by omega)
    show Dq g m + g m * 10 ^ m = Dq h m + h m * 10 ^ m
    rw [h1, h2]

lemma q_tipn (g : ℕ → ℕ) (m : ℕ) : Dq g (m + 14 + 1) =
    Dq g m + g m * 10 ^ m + g (m + 1) * 10 ^ (m + 1) + g (m + 2) * 10 ^ (m + 2) + g (m + 3) * 10 ^ (m + 3) + g (m + 4) * 10 ^ (m + 4) + g (m + 5) * 10 ^ (m + 5) + g (m + 6) * 10 ^ (m + 6) + g (m + 7) * 10 ^ (m + 7) + g (m + 8) * 10 ^ (m + 8) + g (m + 9) * 10 ^ (m + 9) + g (m + 10) * 10 ^ (m + 10) + g (m + 11) * 10 ^ (m + 11) + g (m + 12) * 10 ^ (m + 12) + g (m + 13) * 10 ^ (m + 13) + g (m + 14) * 10 ^ (m + 14) := rfl

lemma q_two (g : ℕ → ℕ) (m : ℕ) : Dq g (m + 1 + 1) = Dq g m + g m * 10 ^ m + g (m + 1) * 10 ^ (m + 1) := rfl

lemma q_a_eq (n : ℕ) : a n = ((aN n : ℕ) : ℤ) := by
  rw [← q_sumN]
  unfold a
  push_cast
  rfl

/-- Times `m + 14 ≡ 0 (mod 16)`: the periodic string of length `m`, then the 15 digits of the tip. -/
lemma q_R0 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 0) : aN (m + 14) = Dq pcE m + 1001000101010 * 10 ^ m := by
  have H := q_at0 (m + 14) (by omega) hm
  have A := q_A0 (m + 14) hm H.1 H.2.1
  obtain ⟨H, -, O⟩ := H
  have h0_14 := q_get _ Tip0L H 14 0 false (by decide) (by decide) rfl 14 0 rfl rfl
  have h0_13 := q_get _ Tip0L H 13 0 true (by decide) (by decide) rfl 13 0 rfl rfl
  have h0_12 := q_get _ Tip0L H 12 0 false (by decide) (by decide) rfl 12 0 rfl rfl
  have h0_11 := q_get _ Tip0L H 11 0 true (by decide) (by decide) rfl 11 0 rfl rfl
  have h0_10 := q_get _ Tip0L H 10 0 false (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ Tip0L H 9 0 true (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ Tip0L H 8 0 false (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ Tip0L H 7 0 false (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ Tip0L H 6 0 false (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ Tip0L H 5 0 true (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ Tip0L H 4 0 false (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ Tip0L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ Tip0L H 2 0 true (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ Tip0L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ Tip0L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  unfold InE at A
  have a0_0 := A.1
  have a0_1 := A.2.1
  have a0_2 := A.2.2.1
  have a0_3 := A.2.2.2.1
  have a0_4 := A.2.2.2.2.1
  have a0_5 := A.2.2.2.2.2.1
  have a0_6 := A.2.2.2.2.2.2.1
  have a0_7 := A.2.2.2.2.2.2.2.1
  unfold OrE at O
  have o0_0 := O.1
  have o0_1 := O.2.1
  have o0_2 := O.2.2.1
  have o0_3 := O.2.2.2.1
  have s0 : state (m + 14) ((m : ℕ) : ℤ) 0 = false := h0_14 _ (by omega)
  have e0 : gsq (m + 14) m = 0 := congrArg Bool.toNat s0
  have s1 : state (m + 14) ((m + 1 : ℕ) : ℤ) 0 = true := h0_13 _ (by omega)
  have e1 : gsq (m + 14) (m + 1) = 1 := congrArg Bool.toNat s1
  have s2 : state (m + 14) ((m + 2 : ℕ) : ℤ) 0 = false := h0_12 _ (by omega)
  have e2 : gsq (m + 14) (m + 2) = 0 := congrArg Bool.toNat s2
  have s3 : state (m + 14) ((m + 3 : ℕ) : ℤ) 0 = true := h0_11 _ (by omega)
  have e3 : gsq (m + 14) (m + 3) = 1 := congrArg Bool.toNat s3
  have s4 : state (m + 14) ((m + 4 : ℕ) : ℤ) 0 = false := h0_10 _ (by omega)
  have e4 : gsq (m + 14) (m + 4) = 0 := congrArg Bool.toNat s4
  have s5 : state (m + 14) ((m + 5 : ℕ) : ℤ) 0 = true := h0_9 _ (by omega)
  have e5 : gsq (m + 14) (m + 5) = 1 := congrArg Bool.toNat s5
  have s6 : state (m + 14) ((m + 6 : ℕ) : ℤ) 0 = false := h0_8 _ (by omega)
  have e6 : gsq (m + 14) (m + 6) = 0 := congrArg Bool.toNat s6
  have s7 : state (m + 14) ((m + 7 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e7 : gsq (m + 14) (m + 7) = 0 := congrArg Bool.toNat s7
  have s8 : state (m + 14) ((m + 8 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e8 : gsq (m + 14) (m + 8) = 0 := congrArg Bool.toNat s8
  have s9 : state (m + 14) ((m + 9 : ℕ) : ℤ) 0 = true := h0_5 _ (by omega)
  have e9 : gsq (m + 14) (m + 9) = 1 := congrArg Bool.toNat s9
  have s10 : state (m + 14) ((m + 10 : ℕ) : ℤ) 0 = false := h0_4 _ (by omega)
  have e10 : gsq (m + 14) (m + 10) = 0 := congrArg Bool.toNat s10
  have s11 : state (m + 14) ((m + 11 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e11 : gsq (m + 14) (m + 11) = 0 := congrArg Bool.toNat s11
  have s12 : state (m + 14) ((m + 12 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e12 : gsq (m + 14) (m + 12) = 1 := congrArg Bool.toNat s12
  have s13 : state (m + 14) ((m + 13 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e13 : gsq (m + 14) (m + 13) = 0 := congrArg Bool.toNat s13
  have s14 : state (m + 14) ((m + 14 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e14 : gsq (m + 14) (m + 14) = 0 := congrArg Bool.toNat s14
  have hD : Dq (gsq (m + 14)) m = Dq pcE m := by
    apply q_congr
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | h0
    · have hs : state (m + 14) ((0 : ℕ) : ℤ) 0 = true := by
        rw [show ((0 : ℕ) : ℤ) = 0 by norm_num]
        exact o0_0
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((1 : ℕ) : ℤ) 0 = false := by
        rw [show ((1 : ℕ) : ℤ) = 1 by norm_num]
        exact o0_1
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((2 : ℕ) : ℤ) 0 = false := by
        rw [show ((2 : ℕ) : ℤ) = 2 by norm_num]
        exact o0_2
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((3 : ℕ) : ℤ) 0 = true := by
        rw [show ((3 : ℕ) : ℤ) = 3 by norm_num]
        exact o0_3
      exact congrArg Bool.toNat hs
    · obtain ⟨c, h⟩ : ∃ c, i % 8 = c := ⟨_, rfl⟩
      have hc : c < 8 := by omega
      interval_cases c
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_0 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_1 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_2 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_3 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_4 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_5 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_6 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_7 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
  unfold aN
  rw [q_tipn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, hD]
  ring

/-- Times `m + 14 ≡ 1 (mod 16)`: the periodic string of length `m`, then the 15 digits of the tip. -/
lemma q_R1 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 1) : aN (m + 14) = Dq pcO m + 101010101 * 10 ^ m := by
  have H := q_at1 (m + 14) (by omega) hm
  have A := q_A1 (m + 14) hm H.1 H.2.1
  obtain ⟨H, -, O⟩ := H
  have h0_14 := q_get _ Tip1L H 14 0 true (by decide) (by decide) rfl 14 0 rfl rfl
  have h0_13 := q_get _ Tip1L H 13 0 false (by decide) (by decide) rfl 13 0 rfl rfl
  have h0_12 := q_get _ Tip1L H 12 0 true (by decide) (by decide) rfl 12 0 rfl rfl
  have h0_11 := q_get _ Tip1L H 11 0 false (by decide) (by decide) rfl 11 0 rfl rfl
  have h0_10 := q_get _ Tip1L H 10 0 true (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ Tip1L H 9 0 false (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ Tip1L H 8 0 true (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ Tip1L H 7 0 false (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ Tip1L H 6 0 true (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ Tip1L H 5 0 false (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ Tip1L H 4 0 false (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ Tip1L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ Tip1L H 2 0 false (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ Tip1L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ Tip1L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  unfold InO at A
  have a0_0 := A.1
  have a0_1 := A.2.1
  have a0_2 := A.2.2.1
  have a0_3 := A.2.2.2.1
  have a0_4 := A.2.2.2.2.1
  have a0_5 := A.2.2.2.2.2.1
  have a0_6 := A.2.2.2.2.2.2.1
  have a0_7 := A.2.2.2.2.2.2.2.1
  unfold OrO at O
  have o0_0 := O.1
  have o0_1 := O.2.1
  have o0_2 := O.2.2.1
  have o0_3 := O.2.2.2.1
  have s0 : state (m + 14) ((m : ℕ) : ℤ) 0 = true := h0_14 _ (by omega)
  have e0 : gsq (m + 14) m = 1 := congrArg Bool.toNat s0
  have s1 : state (m + 14) ((m + 1 : ℕ) : ℤ) 0 = false := h0_13 _ (by omega)
  have e1 : gsq (m + 14) (m + 1) = 0 := congrArg Bool.toNat s1
  have s2 : state (m + 14) ((m + 2 : ℕ) : ℤ) 0 = true := h0_12 _ (by omega)
  have e2 : gsq (m + 14) (m + 2) = 1 := congrArg Bool.toNat s2
  have s3 : state (m + 14) ((m + 3 : ℕ) : ℤ) 0 = false := h0_11 _ (by omega)
  have e3 : gsq (m + 14) (m + 3) = 0 := congrArg Bool.toNat s3
  have s4 : state (m + 14) ((m + 4 : ℕ) : ℤ) 0 = true := h0_10 _ (by omega)
  have e4 : gsq (m + 14) (m + 4) = 1 := congrArg Bool.toNat s4
  have s5 : state (m + 14) ((m + 5 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e5 : gsq (m + 14) (m + 5) = 0 := congrArg Bool.toNat s5
  have s6 : state (m + 14) ((m + 6 : ℕ) : ℤ) 0 = true := h0_8 _ (by omega)
  have e6 : gsq (m + 14) (m + 6) = 1 := congrArg Bool.toNat s6
  have s7 : state (m + 14) ((m + 7 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e7 : gsq (m + 14) (m + 7) = 0 := congrArg Bool.toNat s7
  have s8 : state (m + 14) ((m + 8 : ℕ) : ℤ) 0 = true := h0_6 _ (by omega)
  have e8 : gsq (m + 14) (m + 8) = 1 := congrArg Bool.toNat s8
  have s9 : state (m + 14) ((m + 9 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e9 : gsq (m + 14) (m + 9) = 0 := congrArg Bool.toNat s9
  have s10 : state (m + 14) ((m + 10 : ℕ) : ℤ) 0 = false := h0_4 _ (by omega)
  have e10 : gsq (m + 14) (m + 10) = 0 := congrArg Bool.toNat s10
  have s11 : state (m + 14) ((m + 11 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e11 : gsq (m + 14) (m + 11) = 0 := congrArg Bool.toNat s11
  have s12 : state (m + 14) ((m + 12 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e12 : gsq (m + 14) (m + 12) = 0 := congrArg Bool.toNat s12
  have s13 : state (m + 14) ((m + 13 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e13 : gsq (m + 14) (m + 13) = 0 := congrArg Bool.toNat s13
  have s14 : state (m + 14) ((m + 14 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e14 : gsq (m + 14) (m + 14) = 0 := congrArg Bool.toNat s14
  have hD : Dq (gsq (m + 14)) m = Dq pcO m := by
    apply q_congr
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | h0
    · have hs : state (m + 14) ((0 : ℕ) : ℤ) 0 = false := by
        rw [show ((0 : ℕ) : ℤ) = 0 by norm_num]
        exact o0_0
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((1 : ℕ) : ℤ) 0 = false := by
        rw [show ((1 : ℕ) : ℤ) = 1 by norm_num]
        exact o0_1
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((2 : ℕ) : ℤ) 0 = false := by
        rw [show ((2 : ℕ) : ℤ) = 2 by norm_num]
        exact o0_2
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((3 : ℕ) : ℤ) 0 = true := by
        rw [show ((3 : ℕ) : ℤ) = 3 by norm_num]
        exact o0_3
      exact congrArg Bool.toNat hs
    · obtain ⟨c, h⟩ : ∃ c, i % 8 = c := ⟨_, rfl⟩
      have hc : c < 8 := by omega
      interval_cases c
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_0 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_1 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_2 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_3 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_4 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_5 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_6 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_7 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
  unfold aN
  rw [q_tipn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, hD]
  ring

/-- Times `m + 14 ≡ 2 (mod 16)`: the periodic string of length `m`, then the 15 digits of the tip. -/
lemma q_R2 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 2) : aN (m + 14) = Dq pcE m + 1010010001010 * 10 ^ m := by
  have H := q_at2 (m + 14) (by omega) hm
  have A := q_A2 (m + 14) hm H.1 H.2.1
  obtain ⟨H, -, O⟩ := H
  have h0_14 := q_get _ Tip2L H 14 0 false (by decide) (by decide) rfl 14 0 rfl rfl
  have h0_13 := q_get _ Tip2L H 13 0 true (by decide) (by decide) rfl 13 0 rfl rfl
  have h0_12 := q_get _ Tip2L H 12 0 false (by decide) (by decide) rfl 12 0 rfl rfl
  have h0_11 := q_get _ Tip2L H 11 0 true (by decide) (by decide) rfl 11 0 rfl rfl
  have h0_10 := q_get _ Tip2L H 10 0 false (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ Tip2L H 9 0 false (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ Tip2L H 8 0 false (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ Tip2L H 7 0 true (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ Tip2L H 6 0 false (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ Tip2L H 5 0 false (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ Tip2L H 4 0 true (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ Tip2L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ Tip2L H 2 0 true (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ Tip2L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ Tip2L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  unfold InE at A
  have a0_0 := A.1
  have a0_1 := A.2.1
  have a0_2 := A.2.2.1
  have a0_3 := A.2.2.2.1
  have a0_4 := A.2.2.2.2.1
  have a0_5 := A.2.2.2.2.2.1
  have a0_6 := A.2.2.2.2.2.2.1
  have a0_7 := A.2.2.2.2.2.2.2.1
  unfold OrE at O
  have o0_0 := O.1
  have o0_1 := O.2.1
  have o0_2 := O.2.2.1
  have o0_3 := O.2.2.2.1
  have s0 : state (m + 14) ((m : ℕ) : ℤ) 0 = false := h0_14 _ (by omega)
  have e0 : gsq (m + 14) m = 0 := congrArg Bool.toNat s0
  have s1 : state (m + 14) ((m + 1 : ℕ) : ℤ) 0 = true := h0_13 _ (by omega)
  have e1 : gsq (m + 14) (m + 1) = 1 := congrArg Bool.toNat s1
  have s2 : state (m + 14) ((m + 2 : ℕ) : ℤ) 0 = false := h0_12 _ (by omega)
  have e2 : gsq (m + 14) (m + 2) = 0 := congrArg Bool.toNat s2
  have s3 : state (m + 14) ((m + 3 : ℕ) : ℤ) 0 = true := h0_11 _ (by omega)
  have e3 : gsq (m + 14) (m + 3) = 1 := congrArg Bool.toNat s3
  have s4 : state (m + 14) ((m + 4 : ℕ) : ℤ) 0 = false := h0_10 _ (by omega)
  have e4 : gsq (m + 14) (m + 4) = 0 := congrArg Bool.toNat s4
  have s5 : state (m + 14) ((m + 5 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e5 : gsq (m + 14) (m + 5) = 0 := congrArg Bool.toNat s5
  have s6 : state (m + 14) ((m + 6 : ℕ) : ℤ) 0 = false := h0_8 _ (by omega)
  have e6 : gsq (m + 14) (m + 6) = 0 := congrArg Bool.toNat s6
  have s7 : state (m + 14) ((m + 7 : ℕ) : ℤ) 0 = true := h0_7 _ (by omega)
  have e7 : gsq (m + 14) (m + 7) = 1 := congrArg Bool.toNat s7
  have s8 : state (m + 14) ((m + 8 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e8 : gsq (m + 14) (m + 8) = 0 := congrArg Bool.toNat s8
  have s9 : state (m + 14) ((m + 9 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e9 : gsq (m + 14) (m + 9) = 0 := congrArg Bool.toNat s9
  have s10 : state (m + 14) ((m + 10 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e10 : gsq (m + 14) (m + 10) = 1 := congrArg Bool.toNat s10
  have s11 : state (m + 14) ((m + 11 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e11 : gsq (m + 14) (m + 11) = 0 := congrArg Bool.toNat s11
  have s12 : state (m + 14) ((m + 12 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e12 : gsq (m + 14) (m + 12) = 1 := congrArg Bool.toNat s12
  have s13 : state (m + 14) ((m + 13 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e13 : gsq (m + 14) (m + 13) = 0 := congrArg Bool.toNat s13
  have s14 : state (m + 14) ((m + 14 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e14 : gsq (m + 14) (m + 14) = 0 := congrArg Bool.toNat s14
  have hD : Dq (gsq (m + 14)) m = Dq pcE m := by
    apply q_congr
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | h0
    · have hs : state (m + 14) ((0 : ℕ) : ℤ) 0 = true := by
        rw [show ((0 : ℕ) : ℤ) = 0 by norm_num]
        exact o0_0
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((1 : ℕ) : ℤ) 0 = false := by
        rw [show ((1 : ℕ) : ℤ) = 1 by norm_num]
        exact o0_1
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((2 : ℕ) : ℤ) 0 = false := by
        rw [show ((2 : ℕ) : ℤ) = 2 by norm_num]
        exact o0_2
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((3 : ℕ) : ℤ) 0 = true := by
        rw [show ((3 : ℕ) : ℤ) = 3 by norm_num]
        exact o0_3
      exact congrArg Bool.toNat hs
    · obtain ⟨c, h⟩ : ∃ c, i % 8 = c := ⟨_, rfl⟩
      have hc : c < 8 := by omega
      interval_cases c
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_0 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_1 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_2 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_3 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_4 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_5 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_6 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_7 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
  unfold aN
  rw [q_tipn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, hD]
  ring

/-- Times `m + 14 ≡ 3 (mod 16)`: the periodic string of length `m`, then the 15 digits of the tip. -/
lemma q_R3 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 3) : aN (m + 14) = Dq pcO m + 10001010101 * 10 ^ m := by
  have H := q_at3 (m + 14) (by omega) hm
  have A := q_A3 (m + 14) hm H.1 H.2.1
  obtain ⟨H, -, O⟩ := H
  have h0_14 := q_get _ Tip3L H 14 0 true (by decide) (by decide) rfl 14 0 rfl rfl
  have h0_13 := q_get _ Tip3L H 13 0 false (by decide) (by decide) rfl 13 0 rfl rfl
  have h0_12 := q_get _ Tip3L H 12 0 true (by decide) (by decide) rfl 12 0 rfl rfl
  have h0_11 := q_get _ Tip3L H 11 0 false (by decide) (by decide) rfl 11 0 rfl rfl
  have h0_10 := q_get _ Tip3L H 10 0 true (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ Tip3L H 9 0 false (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ Tip3L H 8 0 true (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ Tip3L H 7 0 false (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ Tip3L H 6 0 false (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ Tip3L H 5 0 false (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ Tip3L H 4 0 true (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ Tip3L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ Tip3L H 2 0 false (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ Tip3L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ Tip3L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  unfold InO at A
  have a0_0 := A.1
  have a0_1 := A.2.1
  have a0_2 := A.2.2.1
  have a0_3 := A.2.2.2.1
  have a0_4 := A.2.2.2.2.1
  have a0_5 := A.2.2.2.2.2.1
  have a0_6 := A.2.2.2.2.2.2.1
  have a0_7 := A.2.2.2.2.2.2.2.1
  unfold OrO at O
  have o0_0 := O.1
  have o0_1 := O.2.1
  have o0_2 := O.2.2.1
  have o0_3 := O.2.2.2.1
  have s0 : state (m + 14) ((m : ℕ) : ℤ) 0 = true := h0_14 _ (by omega)
  have e0 : gsq (m + 14) m = 1 := congrArg Bool.toNat s0
  have s1 : state (m + 14) ((m + 1 : ℕ) : ℤ) 0 = false := h0_13 _ (by omega)
  have e1 : gsq (m + 14) (m + 1) = 0 := congrArg Bool.toNat s1
  have s2 : state (m + 14) ((m + 2 : ℕ) : ℤ) 0 = true := h0_12 _ (by omega)
  have e2 : gsq (m + 14) (m + 2) = 1 := congrArg Bool.toNat s2
  have s3 : state (m + 14) ((m + 3 : ℕ) : ℤ) 0 = false := h0_11 _ (by omega)
  have e3 : gsq (m + 14) (m + 3) = 0 := congrArg Bool.toNat s3
  have s4 : state (m + 14) ((m + 4 : ℕ) : ℤ) 0 = true := h0_10 _ (by omega)
  have e4 : gsq (m + 14) (m + 4) = 1 := congrArg Bool.toNat s4
  have s5 : state (m + 14) ((m + 5 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e5 : gsq (m + 14) (m + 5) = 0 := congrArg Bool.toNat s5
  have s6 : state (m + 14) ((m + 6 : ℕ) : ℤ) 0 = true := h0_8 _ (by omega)
  have e6 : gsq (m + 14) (m + 6) = 1 := congrArg Bool.toNat s6
  have s7 : state (m + 14) ((m + 7 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e7 : gsq (m + 14) (m + 7) = 0 := congrArg Bool.toNat s7
  have s8 : state (m + 14) ((m + 8 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e8 : gsq (m + 14) (m + 8) = 0 := congrArg Bool.toNat s8
  have s9 : state (m + 14) ((m + 9 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e9 : gsq (m + 14) (m + 9) = 0 := congrArg Bool.toNat s9
  have s10 : state (m + 14) ((m + 10 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e10 : gsq (m + 14) (m + 10) = 1 := congrArg Bool.toNat s10
  have s11 : state (m + 14) ((m + 11 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e11 : gsq (m + 14) (m + 11) = 0 := congrArg Bool.toNat s11
  have s12 : state (m + 14) ((m + 12 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e12 : gsq (m + 14) (m + 12) = 0 := congrArg Bool.toNat s12
  have s13 : state (m + 14) ((m + 13 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e13 : gsq (m + 14) (m + 13) = 0 := congrArg Bool.toNat s13
  have s14 : state (m + 14) ((m + 14 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e14 : gsq (m + 14) (m + 14) = 0 := congrArg Bool.toNat s14
  have hD : Dq (gsq (m + 14)) m = Dq pcO m := by
    apply q_congr
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | h0
    · have hs : state (m + 14) ((0 : ℕ) : ℤ) 0 = false := by
        rw [show ((0 : ℕ) : ℤ) = 0 by norm_num]
        exact o0_0
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((1 : ℕ) : ℤ) 0 = false := by
        rw [show ((1 : ℕ) : ℤ) = 1 by norm_num]
        exact o0_1
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((2 : ℕ) : ℤ) 0 = false := by
        rw [show ((2 : ℕ) : ℤ) = 2 by norm_num]
        exact o0_2
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((3 : ℕ) : ℤ) 0 = true := by
        rw [show ((3 : ℕ) : ℤ) = 3 by norm_num]
        exact o0_3
      exact congrArg Bool.toNat hs
    · obtain ⟨c, h⟩ : ∃ c, i % 8 = c := ⟨_, rfl⟩
      have hc : c < 8 := by omega
      interval_cases c
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_0 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_1 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_2 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_3 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_4 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_5 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_6 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_7 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
  unfold aN
  rw [q_tipn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, hD]
  ring

/-- Times `m + 14 ≡ 4 (mod 16)`: the periodic string of length `m`, then the 15 digits of the tip. -/
lemma q_R4 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 4) : aN (m + 14) = Dq pcE m + 1001000100010 * 10 ^ m := by
  have H := q_at4 (m + 14) (by omega) hm
  have A := q_A4 (m + 14) hm H.1 H.2.1
  obtain ⟨H, -, O⟩ := H
  have h0_14 := q_get _ Tip4L H 14 0 false (by decide) (by decide) rfl 14 0 rfl rfl
  have h0_13 := q_get _ Tip4L H 13 0 true (by decide) (by decide) rfl 13 0 rfl rfl
  have h0_12 := q_get _ Tip4L H 12 0 false (by decide) (by decide) rfl 12 0 rfl rfl
  have h0_11 := q_get _ Tip4L H 11 0 false (by decide) (by decide) rfl 11 0 rfl rfl
  have h0_10 := q_get _ Tip4L H 10 0 false (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ Tip4L H 9 0 true (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ Tip4L H 8 0 false (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ Tip4L H 7 0 false (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ Tip4L H 6 0 false (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ Tip4L H 5 0 true (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ Tip4L H 4 0 false (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ Tip4L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ Tip4L H 2 0 true (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ Tip4L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ Tip4L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  unfold InE at A
  have a0_0 := A.1
  have a0_1 := A.2.1
  have a0_2 := A.2.2.1
  have a0_3 := A.2.2.2.1
  have a0_4 := A.2.2.2.2.1
  have a0_5 := A.2.2.2.2.2.1
  have a0_6 := A.2.2.2.2.2.2.1
  have a0_7 := A.2.2.2.2.2.2.2.1
  unfold OrE at O
  have o0_0 := O.1
  have o0_1 := O.2.1
  have o0_2 := O.2.2.1
  have o0_3 := O.2.2.2.1
  have s0 : state (m + 14) ((m : ℕ) : ℤ) 0 = false := h0_14 _ (by omega)
  have e0 : gsq (m + 14) m = 0 := congrArg Bool.toNat s0
  have s1 : state (m + 14) ((m + 1 : ℕ) : ℤ) 0 = true := h0_13 _ (by omega)
  have e1 : gsq (m + 14) (m + 1) = 1 := congrArg Bool.toNat s1
  have s2 : state (m + 14) ((m + 2 : ℕ) : ℤ) 0 = false := h0_12 _ (by omega)
  have e2 : gsq (m + 14) (m + 2) = 0 := congrArg Bool.toNat s2
  have s3 : state (m + 14) ((m + 3 : ℕ) : ℤ) 0 = false := h0_11 _ (by omega)
  have e3 : gsq (m + 14) (m + 3) = 0 := congrArg Bool.toNat s3
  have s4 : state (m + 14) ((m + 4 : ℕ) : ℤ) 0 = false := h0_10 _ (by omega)
  have e4 : gsq (m + 14) (m + 4) = 0 := congrArg Bool.toNat s4
  have s5 : state (m + 14) ((m + 5 : ℕ) : ℤ) 0 = true := h0_9 _ (by omega)
  have e5 : gsq (m + 14) (m + 5) = 1 := congrArg Bool.toNat s5
  have s6 : state (m + 14) ((m + 6 : ℕ) : ℤ) 0 = false := h0_8 _ (by omega)
  have e6 : gsq (m + 14) (m + 6) = 0 := congrArg Bool.toNat s6
  have s7 : state (m + 14) ((m + 7 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e7 : gsq (m + 14) (m + 7) = 0 := congrArg Bool.toNat s7
  have s8 : state (m + 14) ((m + 8 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e8 : gsq (m + 14) (m + 8) = 0 := congrArg Bool.toNat s8
  have s9 : state (m + 14) ((m + 9 : ℕ) : ℤ) 0 = true := h0_5 _ (by omega)
  have e9 : gsq (m + 14) (m + 9) = 1 := congrArg Bool.toNat s9
  have s10 : state (m + 14) ((m + 10 : ℕ) : ℤ) 0 = false := h0_4 _ (by omega)
  have e10 : gsq (m + 14) (m + 10) = 0 := congrArg Bool.toNat s10
  have s11 : state (m + 14) ((m + 11 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e11 : gsq (m + 14) (m + 11) = 0 := congrArg Bool.toNat s11
  have s12 : state (m + 14) ((m + 12 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e12 : gsq (m + 14) (m + 12) = 1 := congrArg Bool.toNat s12
  have s13 : state (m + 14) ((m + 13 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e13 : gsq (m + 14) (m + 13) = 0 := congrArg Bool.toNat s13
  have s14 : state (m + 14) ((m + 14 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e14 : gsq (m + 14) (m + 14) = 0 := congrArg Bool.toNat s14
  have hD : Dq (gsq (m + 14)) m = Dq pcE m := by
    apply q_congr
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | h0
    · have hs : state (m + 14) ((0 : ℕ) : ℤ) 0 = true := by
        rw [show ((0 : ℕ) : ℤ) = 0 by norm_num]
        exact o0_0
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((1 : ℕ) : ℤ) 0 = false := by
        rw [show ((1 : ℕ) : ℤ) = 1 by norm_num]
        exact o0_1
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((2 : ℕ) : ℤ) 0 = false := by
        rw [show ((2 : ℕ) : ℤ) = 2 by norm_num]
        exact o0_2
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((3 : ℕ) : ℤ) 0 = true := by
        rw [show ((3 : ℕ) : ℤ) = 3 by norm_num]
        exact o0_3
      exact congrArg Bool.toNat hs
    · obtain ⟨c, h⟩ : ∃ c, i % 8 = c := ⟨_, rfl⟩
      have hc : c < 8 := by omega
      interval_cases c
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_0 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_1 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_2 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_3 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_4 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_5 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_6 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_7 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
  unfold aN
  rw [q_tipn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, hD]
  ring

/-- Times `m + 14 ≡ 5 (mod 16)`: the periodic string of length `m`, then the 15 digits of the tip. -/
lemma q_R5 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 5) : aN (m + 14) = Dq pcO m + 101010101 * 10 ^ m := by
  have H := q_at5 (m + 14) (by omega) hm
  have A := q_A5 (m + 14) hm H.1 H.2.1
  obtain ⟨H, -, O⟩ := H
  have h0_14 := q_get _ Tip5L H 14 0 true (by decide) (by decide) rfl 14 0 rfl rfl
  have h0_13 := q_get _ Tip5L H 13 0 false (by decide) (by decide) rfl 13 0 rfl rfl
  have h0_12 := q_get _ Tip5L H 12 0 true (by decide) (by decide) rfl 12 0 rfl rfl
  have h0_11 := q_get _ Tip5L H 11 0 false (by decide) (by decide) rfl 11 0 rfl rfl
  have h0_10 := q_get _ Tip5L H 10 0 true (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ Tip5L H 9 0 false (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ Tip5L H 8 0 true (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ Tip5L H 7 0 false (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ Tip5L H 6 0 true (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ Tip5L H 5 0 false (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ Tip5L H 4 0 false (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ Tip5L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ Tip5L H 2 0 false (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ Tip5L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ Tip5L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  unfold InO at A
  have a0_0 := A.1
  have a0_1 := A.2.1
  have a0_2 := A.2.2.1
  have a0_3 := A.2.2.2.1
  have a0_4 := A.2.2.2.2.1
  have a0_5 := A.2.2.2.2.2.1
  have a0_6 := A.2.2.2.2.2.2.1
  have a0_7 := A.2.2.2.2.2.2.2.1
  unfold OrO at O
  have o0_0 := O.1
  have o0_1 := O.2.1
  have o0_2 := O.2.2.1
  have o0_3 := O.2.2.2.1
  have s0 : state (m + 14) ((m : ℕ) : ℤ) 0 = true := h0_14 _ (by omega)
  have e0 : gsq (m + 14) m = 1 := congrArg Bool.toNat s0
  have s1 : state (m + 14) ((m + 1 : ℕ) : ℤ) 0 = false := h0_13 _ (by omega)
  have e1 : gsq (m + 14) (m + 1) = 0 := congrArg Bool.toNat s1
  have s2 : state (m + 14) ((m + 2 : ℕ) : ℤ) 0 = true := h0_12 _ (by omega)
  have e2 : gsq (m + 14) (m + 2) = 1 := congrArg Bool.toNat s2
  have s3 : state (m + 14) ((m + 3 : ℕ) : ℤ) 0 = false := h0_11 _ (by omega)
  have e3 : gsq (m + 14) (m + 3) = 0 := congrArg Bool.toNat s3
  have s4 : state (m + 14) ((m + 4 : ℕ) : ℤ) 0 = true := h0_10 _ (by omega)
  have e4 : gsq (m + 14) (m + 4) = 1 := congrArg Bool.toNat s4
  have s5 : state (m + 14) ((m + 5 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e5 : gsq (m + 14) (m + 5) = 0 := congrArg Bool.toNat s5
  have s6 : state (m + 14) ((m + 6 : ℕ) : ℤ) 0 = true := h0_8 _ (by omega)
  have e6 : gsq (m + 14) (m + 6) = 1 := congrArg Bool.toNat s6
  have s7 : state (m + 14) ((m + 7 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e7 : gsq (m + 14) (m + 7) = 0 := congrArg Bool.toNat s7
  have s8 : state (m + 14) ((m + 8 : ℕ) : ℤ) 0 = true := h0_6 _ (by omega)
  have e8 : gsq (m + 14) (m + 8) = 1 := congrArg Bool.toNat s8
  have s9 : state (m + 14) ((m + 9 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e9 : gsq (m + 14) (m + 9) = 0 := congrArg Bool.toNat s9
  have s10 : state (m + 14) ((m + 10 : ℕ) : ℤ) 0 = false := h0_4 _ (by omega)
  have e10 : gsq (m + 14) (m + 10) = 0 := congrArg Bool.toNat s10
  have s11 : state (m + 14) ((m + 11 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e11 : gsq (m + 14) (m + 11) = 0 := congrArg Bool.toNat s11
  have s12 : state (m + 14) ((m + 12 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e12 : gsq (m + 14) (m + 12) = 0 := congrArg Bool.toNat s12
  have s13 : state (m + 14) ((m + 13 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e13 : gsq (m + 14) (m + 13) = 0 := congrArg Bool.toNat s13
  have s14 : state (m + 14) ((m + 14 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e14 : gsq (m + 14) (m + 14) = 0 := congrArg Bool.toNat s14
  have hD : Dq (gsq (m + 14)) m = Dq pcO m := by
    apply q_congr
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | h0
    · have hs : state (m + 14) ((0 : ℕ) : ℤ) 0 = false := by
        rw [show ((0 : ℕ) : ℤ) = 0 by norm_num]
        exact o0_0
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((1 : ℕ) : ℤ) 0 = false := by
        rw [show ((1 : ℕ) : ℤ) = 1 by norm_num]
        exact o0_1
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((2 : ℕ) : ℤ) 0 = false := by
        rw [show ((2 : ℕ) : ℤ) = 2 by norm_num]
        exact o0_2
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((3 : ℕ) : ℤ) 0 = true := by
        rw [show ((3 : ℕ) : ℤ) = 3 by norm_num]
        exact o0_3
      exact congrArg Bool.toNat hs
    · obtain ⟨c, h⟩ : ∃ c, i % 8 = c := ⟨_, rfl⟩
      have hc : c < 8 := by omega
      interval_cases c
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_0 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_1 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_2 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_3 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_4 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_5 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_6 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_7 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
  unfold aN
  rw [q_tipn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, hD]
  ring

/-- Times `m + 14 ≡ 6 (mod 16)`: the periodic string of length `m`, then the 15 digits of the tip. -/
lemma q_R6 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 6) : aN (m + 14) = Dq pcE m + 1010010101000 * 10 ^ m := by
  have H := q_at6 (m + 14) (by omega) hm
  have A := q_A6 (m + 14) hm H.1 H.2.1
  obtain ⟨H, -, O⟩ := H
  have h0_14 := q_get _ Tip6L H 14 0 false (by decide) (by decide) rfl 14 0 rfl rfl
  have h0_13 := q_get _ Tip6L H 13 0 false (by decide) (by decide) rfl 13 0 rfl rfl
  have h0_12 := q_get _ Tip6L H 12 0 false (by decide) (by decide) rfl 12 0 rfl rfl
  have h0_11 := q_get _ Tip6L H 11 0 true (by decide) (by decide) rfl 11 0 rfl rfl
  have h0_10 := q_get _ Tip6L H 10 0 false (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ Tip6L H 9 0 true (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ Tip6L H 8 0 false (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ Tip6L H 7 0 true (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ Tip6L H 6 0 false (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ Tip6L H 5 0 false (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ Tip6L H 4 0 true (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ Tip6L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ Tip6L H 2 0 true (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ Tip6L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ Tip6L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  unfold InE at A
  have a0_0 := A.1
  have a0_1 := A.2.1
  have a0_2 := A.2.2.1
  have a0_3 := A.2.2.2.1
  have a0_4 := A.2.2.2.2.1
  have a0_5 := A.2.2.2.2.2.1
  have a0_6 := A.2.2.2.2.2.2.1
  have a0_7 := A.2.2.2.2.2.2.2.1
  unfold OrE at O
  have o0_0 := O.1
  have o0_1 := O.2.1
  have o0_2 := O.2.2.1
  have o0_3 := O.2.2.2.1
  have s0 : state (m + 14) ((m : ℕ) : ℤ) 0 = false := h0_14 _ (by omega)
  have e0 : gsq (m + 14) m = 0 := congrArg Bool.toNat s0
  have s1 : state (m + 14) ((m + 1 : ℕ) : ℤ) 0 = false := h0_13 _ (by omega)
  have e1 : gsq (m + 14) (m + 1) = 0 := congrArg Bool.toNat s1
  have s2 : state (m + 14) ((m + 2 : ℕ) : ℤ) 0 = false := h0_12 _ (by omega)
  have e2 : gsq (m + 14) (m + 2) = 0 := congrArg Bool.toNat s2
  have s3 : state (m + 14) ((m + 3 : ℕ) : ℤ) 0 = true := h0_11 _ (by omega)
  have e3 : gsq (m + 14) (m + 3) = 1 := congrArg Bool.toNat s3
  have s4 : state (m + 14) ((m + 4 : ℕ) : ℤ) 0 = false := h0_10 _ (by omega)
  have e4 : gsq (m + 14) (m + 4) = 0 := congrArg Bool.toNat s4
  have s5 : state (m + 14) ((m + 5 : ℕ) : ℤ) 0 = true := h0_9 _ (by omega)
  have e5 : gsq (m + 14) (m + 5) = 1 := congrArg Bool.toNat s5
  have s6 : state (m + 14) ((m + 6 : ℕ) : ℤ) 0 = false := h0_8 _ (by omega)
  have e6 : gsq (m + 14) (m + 6) = 0 := congrArg Bool.toNat s6
  have s7 : state (m + 14) ((m + 7 : ℕ) : ℤ) 0 = true := h0_7 _ (by omega)
  have e7 : gsq (m + 14) (m + 7) = 1 := congrArg Bool.toNat s7
  have s8 : state (m + 14) ((m + 8 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e8 : gsq (m + 14) (m + 8) = 0 := congrArg Bool.toNat s8
  have s9 : state (m + 14) ((m + 9 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e9 : gsq (m + 14) (m + 9) = 0 := congrArg Bool.toNat s9
  have s10 : state (m + 14) ((m + 10 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e10 : gsq (m + 14) (m + 10) = 1 := congrArg Bool.toNat s10
  have s11 : state (m + 14) ((m + 11 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e11 : gsq (m + 14) (m + 11) = 0 := congrArg Bool.toNat s11
  have s12 : state (m + 14) ((m + 12 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e12 : gsq (m + 14) (m + 12) = 1 := congrArg Bool.toNat s12
  have s13 : state (m + 14) ((m + 13 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e13 : gsq (m + 14) (m + 13) = 0 := congrArg Bool.toNat s13
  have s14 : state (m + 14) ((m + 14 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e14 : gsq (m + 14) (m + 14) = 0 := congrArg Bool.toNat s14
  have hD : Dq (gsq (m + 14)) m = Dq pcE m := by
    apply q_congr
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | h0
    · have hs : state (m + 14) ((0 : ℕ) : ℤ) 0 = true := by
        rw [show ((0 : ℕ) : ℤ) = 0 by norm_num]
        exact o0_0
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((1 : ℕ) : ℤ) 0 = false := by
        rw [show ((1 : ℕ) : ℤ) = 1 by norm_num]
        exact o0_1
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((2 : ℕ) : ℤ) 0 = false := by
        rw [show ((2 : ℕ) : ℤ) = 2 by norm_num]
        exact o0_2
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((3 : ℕ) : ℤ) 0 = true := by
        rw [show ((3 : ℕ) : ℤ) = 3 by norm_num]
        exact o0_3
      exact congrArg Bool.toNat hs
    · obtain ⟨c, h⟩ : ∃ c, i % 8 = c := ⟨_, rfl⟩
      have hc : c < 8 := by omega
      interval_cases c
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_0 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_1 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_2 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_3 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_4 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_5 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_6 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_7 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
  unfold aN
  rw [q_tipn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, hD]
  ring

/-- Times `m + 14 ≡ 7 (mod 16)`: the periodic string of length `m`, then the 15 digits of the tip. -/
lemma q_R7 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 7) : aN (m + 14) = Dq pcO m + 10001010101 * 10 ^ m := by
  have H := q_at7 (m + 14) (by omega) hm
  have A := q_A7 (m + 14) hm H.1 H.2.1
  obtain ⟨H, -, O⟩ := H
  have h0_14 := q_get _ Tip7L H 14 0 true (by decide) (by decide) rfl 14 0 rfl rfl
  have h0_13 := q_get _ Tip7L H 13 0 false (by decide) (by decide) rfl 13 0 rfl rfl
  have h0_12 := q_get _ Tip7L H 12 0 true (by decide) (by decide) rfl 12 0 rfl rfl
  have h0_11 := q_get _ Tip7L H 11 0 false (by decide) (by decide) rfl 11 0 rfl rfl
  have h0_10 := q_get _ Tip7L H 10 0 true (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ Tip7L H 9 0 false (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ Tip7L H 8 0 true (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ Tip7L H 7 0 false (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ Tip7L H 6 0 false (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ Tip7L H 5 0 false (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ Tip7L H 4 0 true (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ Tip7L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ Tip7L H 2 0 false (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ Tip7L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ Tip7L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  unfold InO at A
  have a0_0 := A.1
  have a0_1 := A.2.1
  have a0_2 := A.2.2.1
  have a0_3 := A.2.2.2.1
  have a0_4 := A.2.2.2.2.1
  have a0_5 := A.2.2.2.2.2.1
  have a0_6 := A.2.2.2.2.2.2.1
  have a0_7 := A.2.2.2.2.2.2.2.1
  unfold OrO at O
  have o0_0 := O.1
  have o0_1 := O.2.1
  have o0_2 := O.2.2.1
  have o0_3 := O.2.2.2.1
  have s0 : state (m + 14) ((m : ℕ) : ℤ) 0 = true := h0_14 _ (by omega)
  have e0 : gsq (m + 14) m = 1 := congrArg Bool.toNat s0
  have s1 : state (m + 14) ((m + 1 : ℕ) : ℤ) 0 = false := h0_13 _ (by omega)
  have e1 : gsq (m + 14) (m + 1) = 0 := congrArg Bool.toNat s1
  have s2 : state (m + 14) ((m + 2 : ℕ) : ℤ) 0 = true := h0_12 _ (by omega)
  have e2 : gsq (m + 14) (m + 2) = 1 := congrArg Bool.toNat s2
  have s3 : state (m + 14) ((m + 3 : ℕ) : ℤ) 0 = false := h0_11 _ (by omega)
  have e3 : gsq (m + 14) (m + 3) = 0 := congrArg Bool.toNat s3
  have s4 : state (m + 14) ((m + 4 : ℕ) : ℤ) 0 = true := h0_10 _ (by omega)
  have e4 : gsq (m + 14) (m + 4) = 1 := congrArg Bool.toNat s4
  have s5 : state (m + 14) ((m + 5 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e5 : gsq (m + 14) (m + 5) = 0 := congrArg Bool.toNat s5
  have s6 : state (m + 14) ((m + 6 : ℕ) : ℤ) 0 = true := h0_8 _ (by omega)
  have e6 : gsq (m + 14) (m + 6) = 1 := congrArg Bool.toNat s6
  have s7 : state (m + 14) ((m + 7 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e7 : gsq (m + 14) (m + 7) = 0 := congrArg Bool.toNat s7
  have s8 : state (m + 14) ((m + 8 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e8 : gsq (m + 14) (m + 8) = 0 := congrArg Bool.toNat s8
  have s9 : state (m + 14) ((m + 9 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e9 : gsq (m + 14) (m + 9) = 0 := congrArg Bool.toNat s9
  have s10 : state (m + 14) ((m + 10 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e10 : gsq (m + 14) (m + 10) = 1 := congrArg Bool.toNat s10
  have s11 : state (m + 14) ((m + 11 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e11 : gsq (m + 14) (m + 11) = 0 := congrArg Bool.toNat s11
  have s12 : state (m + 14) ((m + 12 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e12 : gsq (m + 14) (m + 12) = 0 := congrArg Bool.toNat s12
  have s13 : state (m + 14) ((m + 13 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e13 : gsq (m + 14) (m + 13) = 0 := congrArg Bool.toNat s13
  have s14 : state (m + 14) ((m + 14 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e14 : gsq (m + 14) (m + 14) = 0 := congrArg Bool.toNat s14
  have hD : Dq (gsq (m + 14)) m = Dq pcO m := by
    apply q_congr
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | h0
    · have hs : state (m + 14) ((0 : ℕ) : ℤ) 0 = false := by
        rw [show ((0 : ℕ) : ℤ) = 0 by norm_num]
        exact o0_0
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((1 : ℕ) : ℤ) 0 = false := by
        rw [show ((1 : ℕ) : ℤ) = 1 by norm_num]
        exact o0_1
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((2 : ℕ) : ℤ) 0 = false := by
        rw [show ((2 : ℕ) : ℤ) = 2 by norm_num]
        exact o0_2
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((3 : ℕ) : ℤ) 0 = true := by
        rw [show ((3 : ℕ) : ℤ) = 3 by norm_num]
        exact o0_3
      exact congrArg Bool.toNat hs
    · obtain ⟨c, h⟩ : ∃ c, i % 8 = c := ⟨_, rfl⟩
      have hc : c < 8 := by omega
      interval_cases c
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_0 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_1 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_2 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_3 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_4 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_5 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_6 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_7 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
  unfold aN
  rw [q_tipn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, hD]
  ring

/-- Times `m + 14 ≡ 8 (mod 16)`: the periodic string of length `m`, then the 15 digits of the tip. -/
lemma q_R8 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 8) : aN (m + 14) = Dq pcE m + 1001000101010 * 10 ^ m := by
  have H := q_at8 (m + 14) (by omega) hm
  have A := q_A8 (m + 14) hm H.1 H.2.1
  obtain ⟨H, -, O⟩ := H
  have h0_14 := q_get _ Tip8L H 14 0 false (by decide) (by decide) rfl 14 0 rfl rfl
  have h0_13 := q_get _ Tip8L H 13 0 true (by decide) (by decide) rfl 13 0 rfl rfl
  have h0_12 := q_get _ Tip8L H 12 0 false (by decide) (by decide) rfl 12 0 rfl rfl
  have h0_11 := q_get _ Tip8L H 11 0 true (by decide) (by decide) rfl 11 0 rfl rfl
  have h0_10 := q_get _ Tip8L H 10 0 false (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ Tip8L H 9 0 true (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ Tip8L H 8 0 false (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ Tip8L H 7 0 false (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ Tip8L H 6 0 false (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ Tip8L H 5 0 true (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ Tip8L H 4 0 false (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ Tip8L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ Tip8L H 2 0 true (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ Tip8L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ Tip8L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  unfold InE at A
  have a0_0 := A.1
  have a0_1 := A.2.1
  have a0_2 := A.2.2.1
  have a0_3 := A.2.2.2.1
  have a0_4 := A.2.2.2.2.1
  have a0_5 := A.2.2.2.2.2.1
  have a0_6 := A.2.2.2.2.2.2.1
  have a0_7 := A.2.2.2.2.2.2.2.1
  unfold OrE at O
  have o0_0 := O.1
  have o0_1 := O.2.1
  have o0_2 := O.2.2.1
  have o0_3 := O.2.2.2.1
  have s0 : state (m + 14) ((m : ℕ) : ℤ) 0 = false := h0_14 _ (by omega)
  have e0 : gsq (m + 14) m = 0 := congrArg Bool.toNat s0
  have s1 : state (m + 14) ((m + 1 : ℕ) : ℤ) 0 = true := h0_13 _ (by omega)
  have e1 : gsq (m + 14) (m + 1) = 1 := congrArg Bool.toNat s1
  have s2 : state (m + 14) ((m + 2 : ℕ) : ℤ) 0 = false := h0_12 _ (by omega)
  have e2 : gsq (m + 14) (m + 2) = 0 := congrArg Bool.toNat s2
  have s3 : state (m + 14) ((m + 3 : ℕ) : ℤ) 0 = true := h0_11 _ (by omega)
  have e3 : gsq (m + 14) (m + 3) = 1 := congrArg Bool.toNat s3
  have s4 : state (m + 14) ((m + 4 : ℕ) : ℤ) 0 = false := h0_10 _ (by omega)
  have e4 : gsq (m + 14) (m + 4) = 0 := congrArg Bool.toNat s4
  have s5 : state (m + 14) ((m + 5 : ℕ) : ℤ) 0 = true := h0_9 _ (by omega)
  have e5 : gsq (m + 14) (m + 5) = 1 := congrArg Bool.toNat s5
  have s6 : state (m + 14) ((m + 6 : ℕ) : ℤ) 0 = false := h0_8 _ (by omega)
  have e6 : gsq (m + 14) (m + 6) = 0 := congrArg Bool.toNat s6
  have s7 : state (m + 14) ((m + 7 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e7 : gsq (m + 14) (m + 7) = 0 := congrArg Bool.toNat s7
  have s8 : state (m + 14) ((m + 8 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e8 : gsq (m + 14) (m + 8) = 0 := congrArg Bool.toNat s8
  have s9 : state (m + 14) ((m + 9 : ℕ) : ℤ) 0 = true := h0_5 _ (by omega)
  have e9 : gsq (m + 14) (m + 9) = 1 := congrArg Bool.toNat s9
  have s10 : state (m + 14) ((m + 10 : ℕ) : ℤ) 0 = false := h0_4 _ (by omega)
  have e10 : gsq (m + 14) (m + 10) = 0 := congrArg Bool.toNat s10
  have s11 : state (m + 14) ((m + 11 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e11 : gsq (m + 14) (m + 11) = 0 := congrArg Bool.toNat s11
  have s12 : state (m + 14) ((m + 12 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e12 : gsq (m + 14) (m + 12) = 1 := congrArg Bool.toNat s12
  have s13 : state (m + 14) ((m + 13 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e13 : gsq (m + 14) (m + 13) = 0 := congrArg Bool.toNat s13
  have s14 : state (m + 14) ((m + 14 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e14 : gsq (m + 14) (m + 14) = 0 := congrArg Bool.toNat s14
  have hD : Dq (gsq (m + 14)) m = Dq pcE m := by
    apply q_congr
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | h0
    · have hs : state (m + 14) ((0 : ℕ) : ℤ) 0 = true := by
        rw [show ((0 : ℕ) : ℤ) = 0 by norm_num]
        exact o0_0
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((1 : ℕ) : ℤ) 0 = false := by
        rw [show ((1 : ℕ) : ℤ) = 1 by norm_num]
        exact o0_1
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((2 : ℕ) : ℤ) 0 = false := by
        rw [show ((2 : ℕ) : ℤ) = 2 by norm_num]
        exact o0_2
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((3 : ℕ) : ℤ) 0 = true := by
        rw [show ((3 : ℕ) : ℤ) = 3 by norm_num]
        exact o0_3
      exact congrArg Bool.toNat hs
    · obtain ⟨c, h⟩ : ∃ c, i % 8 = c := ⟨_, rfl⟩
      have hc : c < 8 := by omega
      interval_cases c
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_0 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_1 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_2 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_3 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_4 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_5 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_6 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_7 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
  unfold aN
  rw [q_tipn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, hD]
  ring

/-- Times `m + 14 ≡ 9 (mod 16)`: the periodic string of length `m`, then the 15 digits of the tip. -/
lemma q_R9 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 9) : aN (m + 14) = Dq pcO m + 101010101 * 10 ^ m := by
  have H := q_at9 (m + 14) (by omega) hm
  have A := q_A9 (m + 14) hm H.1 H.2.1
  obtain ⟨H, -, O⟩ := H
  have h0_14 := q_get _ Tip9L H 14 0 true (by decide) (by decide) rfl 14 0 rfl rfl
  have h0_13 := q_get _ Tip9L H 13 0 false (by decide) (by decide) rfl 13 0 rfl rfl
  have h0_12 := q_get _ Tip9L H 12 0 true (by decide) (by decide) rfl 12 0 rfl rfl
  have h0_11 := q_get _ Tip9L H 11 0 false (by decide) (by decide) rfl 11 0 rfl rfl
  have h0_10 := q_get _ Tip9L H 10 0 true (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ Tip9L H 9 0 false (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ Tip9L H 8 0 true (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ Tip9L H 7 0 false (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ Tip9L H 6 0 true (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ Tip9L H 5 0 false (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ Tip9L H 4 0 false (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ Tip9L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ Tip9L H 2 0 false (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ Tip9L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ Tip9L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  unfold InO at A
  have a0_0 := A.1
  have a0_1 := A.2.1
  have a0_2 := A.2.2.1
  have a0_3 := A.2.2.2.1
  have a0_4 := A.2.2.2.2.1
  have a0_5 := A.2.2.2.2.2.1
  have a0_6 := A.2.2.2.2.2.2.1
  have a0_7 := A.2.2.2.2.2.2.2.1
  unfold OrO at O
  have o0_0 := O.1
  have o0_1 := O.2.1
  have o0_2 := O.2.2.1
  have o0_3 := O.2.2.2.1
  have s0 : state (m + 14) ((m : ℕ) : ℤ) 0 = true := h0_14 _ (by omega)
  have e0 : gsq (m + 14) m = 1 := congrArg Bool.toNat s0
  have s1 : state (m + 14) ((m + 1 : ℕ) : ℤ) 0 = false := h0_13 _ (by omega)
  have e1 : gsq (m + 14) (m + 1) = 0 := congrArg Bool.toNat s1
  have s2 : state (m + 14) ((m + 2 : ℕ) : ℤ) 0 = true := h0_12 _ (by omega)
  have e2 : gsq (m + 14) (m + 2) = 1 := congrArg Bool.toNat s2
  have s3 : state (m + 14) ((m + 3 : ℕ) : ℤ) 0 = false := h0_11 _ (by omega)
  have e3 : gsq (m + 14) (m + 3) = 0 := congrArg Bool.toNat s3
  have s4 : state (m + 14) ((m + 4 : ℕ) : ℤ) 0 = true := h0_10 _ (by omega)
  have e4 : gsq (m + 14) (m + 4) = 1 := congrArg Bool.toNat s4
  have s5 : state (m + 14) ((m + 5 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e5 : gsq (m + 14) (m + 5) = 0 := congrArg Bool.toNat s5
  have s6 : state (m + 14) ((m + 6 : ℕ) : ℤ) 0 = true := h0_8 _ (by omega)
  have e6 : gsq (m + 14) (m + 6) = 1 := congrArg Bool.toNat s6
  have s7 : state (m + 14) ((m + 7 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e7 : gsq (m + 14) (m + 7) = 0 := congrArg Bool.toNat s7
  have s8 : state (m + 14) ((m + 8 : ℕ) : ℤ) 0 = true := h0_6 _ (by omega)
  have e8 : gsq (m + 14) (m + 8) = 1 := congrArg Bool.toNat s8
  have s9 : state (m + 14) ((m + 9 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e9 : gsq (m + 14) (m + 9) = 0 := congrArg Bool.toNat s9
  have s10 : state (m + 14) ((m + 10 : ℕ) : ℤ) 0 = false := h0_4 _ (by omega)
  have e10 : gsq (m + 14) (m + 10) = 0 := congrArg Bool.toNat s10
  have s11 : state (m + 14) ((m + 11 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e11 : gsq (m + 14) (m + 11) = 0 := congrArg Bool.toNat s11
  have s12 : state (m + 14) ((m + 12 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e12 : gsq (m + 14) (m + 12) = 0 := congrArg Bool.toNat s12
  have s13 : state (m + 14) ((m + 13 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e13 : gsq (m + 14) (m + 13) = 0 := congrArg Bool.toNat s13
  have s14 : state (m + 14) ((m + 14 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e14 : gsq (m + 14) (m + 14) = 0 := congrArg Bool.toNat s14
  have hD : Dq (gsq (m + 14)) m = Dq pcO m := by
    apply q_congr
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | h0
    · have hs : state (m + 14) ((0 : ℕ) : ℤ) 0 = false := by
        rw [show ((0 : ℕ) : ℤ) = 0 by norm_num]
        exact o0_0
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((1 : ℕ) : ℤ) 0 = false := by
        rw [show ((1 : ℕ) : ℤ) = 1 by norm_num]
        exact o0_1
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((2 : ℕ) : ℤ) 0 = false := by
        rw [show ((2 : ℕ) : ℤ) = 2 by norm_num]
        exact o0_2
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((3 : ℕ) : ℤ) 0 = true := by
        rw [show ((3 : ℕ) : ℤ) = 3 by norm_num]
        exact o0_3
      exact congrArg Bool.toNat hs
    · obtain ⟨c, h⟩ : ∃ c, i % 8 = c := ⟨_, rfl⟩
      have hc : c < 8 := by omega
      interval_cases c
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_0 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_1 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_2 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_3 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_4 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_5 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_6 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_7 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
  unfold aN
  rw [q_tipn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, hD]
  ring

/-- Times `m + 14 ≡ 10 (mod 16)`: the periodic string of length `m`, then the 15 digits of the tip. -/
lemma q_R10 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 10) : aN (m + 14) = Dq pcE m + 1010010001010 * 10 ^ m := by
  have H := q_at10 (m + 14) (by omega) hm
  have A := q_A10 (m + 14) hm H.1 H.2.1
  obtain ⟨H, -, O⟩ := H
  have h0_14 := q_get _ Tip10L H 14 0 false (by decide) (by decide) rfl 14 0 rfl rfl
  have h0_13 := q_get _ Tip10L H 13 0 true (by decide) (by decide) rfl 13 0 rfl rfl
  have h0_12 := q_get _ Tip10L H 12 0 false (by decide) (by decide) rfl 12 0 rfl rfl
  have h0_11 := q_get _ Tip10L H 11 0 true (by decide) (by decide) rfl 11 0 rfl rfl
  have h0_10 := q_get _ Tip10L H 10 0 false (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ Tip10L H 9 0 false (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ Tip10L H 8 0 false (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ Tip10L H 7 0 true (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ Tip10L H 6 0 false (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ Tip10L H 5 0 false (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ Tip10L H 4 0 true (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ Tip10L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ Tip10L H 2 0 true (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ Tip10L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ Tip10L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  unfold InE at A
  have a0_0 := A.1
  have a0_1 := A.2.1
  have a0_2 := A.2.2.1
  have a0_3 := A.2.2.2.1
  have a0_4 := A.2.2.2.2.1
  have a0_5 := A.2.2.2.2.2.1
  have a0_6 := A.2.2.2.2.2.2.1
  have a0_7 := A.2.2.2.2.2.2.2.1
  unfold OrE at O
  have o0_0 := O.1
  have o0_1 := O.2.1
  have o0_2 := O.2.2.1
  have o0_3 := O.2.2.2.1
  have s0 : state (m + 14) ((m : ℕ) : ℤ) 0 = false := h0_14 _ (by omega)
  have e0 : gsq (m + 14) m = 0 := congrArg Bool.toNat s0
  have s1 : state (m + 14) ((m + 1 : ℕ) : ℤ) 0 = true := h0_13 _ (by omega)
  have e1 : gsq (m + 14) (m + 1) = 1 := congrArg Bool.toNat s1
  have s2 : state (m + 14) ((m + 2 : ℕ) : ℤ) 0 = false := h0_12 _ (by omega)
  have e2 : gsq (m + 14) (m + 2) = 0 := congrArg Bool.toNat s2
  have s3 : state (m + 14) ((m + 3 : ℕ) : ℤ) 0 = true := h0_11 _ (by omega)
  have e3 : gsq (m + 14) (m + 3) = 1 := congrArg Bool.toNat s3
  have s4 : state (m + 14) ((m + 4 : ℕ) : ℤ) 0 = false := h0_10 _ (by omega)
  have e4 : gsq (m + 14) (m + 4) = 0 := congrArg Bool.toNat s4
  have s5 : state (m + 14) ((m + 5 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e5 : gsq (m + 14) (m + 5) = 0 := congrArg Bool.toNat s5
  have s6 : state (m + 14) ((m + 6 : ℕ) : ℤ) 0 = false := h0_8 _ (by omega)
  have e6 : gsq (m + 14) (m + 6) = 0 := congrArg Bool.toNat s6
  have s7 : state (m + 14) ((m + 7 : ℕ) : ℤ) 0 = true := h0_7 _ (by omega)
  have e7 : gsq (m + 14) (m + 7) = 1 := congrArg Bool.toNat s7
  have s8 : state (m + 14) ((m + 8 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e8 : gsq (m + 14) (m + 8) = 0 := congrArg Bool.toNat s8
  have s9 : state (m + 14) ((m + 9 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e9 : gsq (m + 14) (m + 9) = 0 := congrArg Bool.toNat s9
  have s10 : state (m + 14) ((m + 10 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e10 : gsq (m + 14) (m + 10) = 1 := congrArg Bool.toNat s10
  have s11 : state (m + 14) ((m + 11 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e11 : gsq (m + 14) (m + 11) = 0 := congrArg Bool.toNat s11
  have s12 : state (m + 14) ((m + 12 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e12 : gsq (m + 14) (m + 12) = 1 := congrArg Bool.toNat s12
  have s13 : state (m + 14) ((m + 13 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e13 : gsq (m + 14) (m + 13) = 0 := congrArg Bool.toNat s13
  have s14 : state (m + 14) ((m + 14 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e14 : gsq (m + 14) (m + 14) = 0 := congrArg Bool.toNat s14
  have hD : Dq (gsq (m + 14)) m = Dq pcE m := by
    apply q_congr
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | h0
    · have hs : state (m + 14) ((0 : ℕ) : ℤ) 0 = true := by
        rw [show ((0 : ℕ) : ℤ) = 0 by norm_num]
        exact o0_0
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((1 : ℕ) : ℤ) 0 = false := by
        rw [show ((1 : ℕ) : ℤ) = 1 by norm_num]
        exact o0_1
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((2 : ℕ) : ℤ) 0 = false := by
        rw [show ((2 : ℕ) : ℤ) = 2 by norm_num]
        exact o0_2
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((3 : ℕ) : ℤ) 0 = true := by
        rw [show ((3 : ℕ) : ℤ) = 3 by norm_num]
        exact o0_3
      exact congrArg Bool.toNat hs
    · obtain ⟨c, h⟩ : ∃ c, i % 8 = c := ⟨_, rfl⟩
      have hc : c < 8 := by omega
      interval_cases c
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_0 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_1 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_2 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_3 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_4 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_5 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_6 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_7 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
  unfold aN
  rw [q_tipn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, hD]
  ring

/-- Times `m + 14 ≡ 11 (mod 16)`: the periodic string of length `m`, then the 15 digits of the tip. -/
lemma q_R11 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 11) : aN (m + 14) = Dq pcO m + 10001010101 * 10 ^ m := by
  have H := q_at11 (m + 14) (by omega) hm
  have A := q_A11 (m + 14) hm H.1 H.2.1
  obtain ⟨H, -, O⟩ := H
  have h0_14 := q_get _ Tip11L H 14 0 true (by decide) (by decide) rfl 14 0 rfl rfl
  have h0_13 := q_get _ Tip11L H 13 0 false (by decide) (by decide) rfl 13 0 rfl rfl
  have h0_12 := q_get _ Tip11L H 12 0 true (by decide) (by decide) rfl 12 0 rfl rfl
  have h0_11 := q_get _ Tip11L H 11 0 false (by decide) (by decide) rfl 11 0 rfl rfl
  have h0_10 := q_get _ Tip11L H 10 0 true (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ Tip11L H 9 0 false (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ Tip11L H 8 0 true (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ Tip11L H 7 0 false (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ Tip11L H 6 0 false (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ Tip11L H 5 0 false (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ Tip11L H 4 0 true (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ Tip11L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ Tip11L H 2 0 false (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ Tip11L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ Tip11L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  unfold InO at A
  have a0_0 := A.1
  have a0_1 := A.2.1
  have a0_2 := A.2.2.1
  have a0_3 := A.2.2.2.1
  have a0_4 := A.2.2.2.2.1
  have a0_5 := A.2.2.2.2.2.1
  have a0_6 := A.2.2.2.2.2.2.1
  have a0_7 := A.2.2.2.2.2.2.2.1
  unfold OrO at O
  have o0_0 := O.1
  have o0_1 := O.2.1
  have o0_2 := O.2.2.1
  have o0_3 := O.2.2.2.1
  have s0 : state (m + 14) ((m : ℕ) : ℤ) 0 = true := h0_14 _ (by omega)
  have e0 : gsq (m + 14) m = 1 := congrArg Bool.toNat s0
  have s1 : state (m + 14) ((m + 1 : ℕ) : ℤ) 0 = false := h0_13 _ (by omega)
  have e1 : gsq (m + 14) (m + 1) = 0 := congrArg Bool.toNat s1
  have s2 : state (m + 14) ((m + 2 : ℕ) : ℤ) 0 = true := h0_12 _ (by omega)
  have e2 : gsq (m + 14) (m + 2) = 1 := congrArg Bool.toNat s2
  have s3 : state (m + 14) ((m + 3 : ℕ) : ℤ) 0 = false := h0_11 _ (by omega)
  have e3 : gsq (m + 14) (m + 3) = 0 := congrArg Bool.toNat s3
  have s4 : state (m + 14) ((m + 4 : ℕ) : ℤ) 0 = true := h0_10 _ (by omega)
  have e4 : gsq (m + 14) (m + 4) = 1 := congrArg Bool.toNat s4
  have s5 : state (m + 14) ((m + 5 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e5 : gsq (m + 14) (m + 5) = 0 := congrArg Bool.toNat s5
  have s6 : state (m + 14) ((m + 6 : ℕ) : ℤ) 0 = true := h0_8 _ (by omega)
  have e6 : gsq (m + 14) (m + 6) = 1 := congrArg Bool.toNat s6
  have s7 : state (m + 14) ((m + 7 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e7 : gsq (m + 14) (m + 7) = 0 := congrArg Bool.toNat s7
  have s8 : state (m + 14) ((m + 8 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e8 : gsq (m + 14) (m + 8) = 0 := congrArg Bool.toNat s8
  have s9 : state (m + 14) ((m + 9 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e9 : gsq (m + 14) (m + 9) = 0 := congrArg Bool.toNat s9
  have s10 : state (m + 14) ((m + 10 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e10 : gsq (m + 14) (m + 10) = 1 := congrArg Bool.toNat s10
  have s11 : state (m + 14) ((m + 11 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e11 : gsq (m + 14) (m + 11) = 0 := congrArg Bool.toNat s11
  have s12 : state (m + 14) ((m + 12 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e12 : gsq (m + 14) (m + 12) = 0 := congrArg Bool.toNat s12
  have s13 : state (m + 14) ((m + 13 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e13 : gsq (m + 14) (m + 13) = 0 := congrArg Bool.toNat s13
  have s14 : state (m + 14) ((m + 14 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e14 : gsq (m + 14) (m + 14) = 0 := congrArg Bool.toNat s14
  have hD : Dq (gsq (m + 14)) m = Dq pcO m := by
    apply q_congr
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | h0
    · have hs : state (m + 14) ((0 : ℕ) : ℤ) 0 = false := by
        rw [show ((0 : ℕ) : ℤ) = 0 by norm_num]
        exact o0_0
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((1 : ℕ) : ℤ) 0 = false := by
        rw [show ((1 : ℕ) : ℤ) = 1 by norm_num]
        exact o0_1
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((2 : ℕ) : ℤ) 0 = false := by
        rw [show ((2 : ℕ) : ℤ) = 2 by norm_num]
        exact o0_2
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((3 : ℕ) : ℤ) 0 = true := by
        rw [show ((3 : ℕ) : ℤ) = 3 by norm_num]
        exact o0_3
      exact congrArg Bool.toNat hs
    · obtain ⟨c, h⟩ : ∃ c, i % 8 = c := ⟨_, rfl⟩
      have hc : c < 8 := by omega
      interval_cases c
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_0 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_1 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_2 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_3 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_4 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_5 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_6 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_7 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
  unfold aN
  rw [q_tipn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, hD]
  ring

/-- Times `m + 14 ≡ 12 (mod 16)`: the periodic string of length `m`, then the 15 digits of the tip. -/
lemma q_R12 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 12) : aN (m + 14) = Dq pcE m + 1001000100010 * 10 ^ m := by
  have H := q_at12 (m + 14) (by omega) hm
  have A := q_A12 (m + 14) hm H.1 H.2.1
  obtain ⟨H, -, O⟩ := H
  have h0_14 := q_get _ Tip12L H 14 0 false (by decide) (by decide) rfl 14 0 rfl rfl
  have h0_13 := q_get _ Tip12L H 13 0 true (by decide) (by decide) rfl 13 0 rfl rfl
  have h0_12 := q_get _ Tip12L H 12 0 false (by decide) (by decide) rfl 12 0 rfl rfl
  have h0_11 := q_get _ Tip12L H 11 0 false (by decide) (by decide) rfl 11 0 rfl rfl
  have h0_10 := q_get _ Tip12L H 10 0 false (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ Tip12L H 9 0 true (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ Tip12L H 8 0 false (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ Tip12L H 7 0 false (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ Tip12L H 6 0 false (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ Tip12L H 5 0 true (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ Tip12L H 4 0 false (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ Tip12L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ Tip12L H 2 0 true (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ Tip12L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ Tip12L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  unfold InE at A
  have a0_0 := A.1
  have a0_1 := A.2.1
  have a0_2 := A.2.2.1
  have a0_3 := A.2.2.2.1
  have a0_4 := A.2.2.2.2.1
  have a0_5 := A.2.2.2.2.2.1
  have a0_6 := A.2.2.2.2.2.2.1
  have a0_7 := A.2.2.2.2.2.2.2.1
  unfold OrE at O
  have o0_0 := O.1
  have o0_1 := O.2.1
  have o0_2 := O.2.2.1
  have o0_3 := O.2.2.2.1
  have s0 : state (m + 14) ((m : ℕ) : ℤ) 0 = false := h0_14 _ (by omega)
  have e0 : gsq (m + 14) m = 0 := congrArg Bool.toNat s0
  have s1 : state (m + 14) ((m + 1 : ℕ) : ℤ) 0 = true := h0_13 _ (by omega)
  have e1 : gsq (m + 14) (m + 1) = 1 := congrArg Bool.toNat s1
  have s2 : state (m + 14) ((m + 2 : ℕ) : ℤ) 0 = false := h0_12 _ (by omega)
  have e2 : gsq (m + 14) (m + 2) = 0 := congrArg Bool.toNat s2
  have s3 : state (m + 14) ((m + 3 : ℕ) : ℤ) 0 = false := h0_11 _ (by omega)
  have e3 : gsq (m + 14) (m + 3) = 0 := congrArg Bool.toNat s3
  have s4 : state (m + 14) ((m + 4 : ℕ) : ℤ) 0 = false := h0_10 _ (by omega)
  have e4 : gsq (m + 14) (m + 4) = 0 := congrArg Bool.toNat s4
  have s5 : state (m + 14) ((m + 5 : ℕ) : ℤ) 0 = true := h0_9 _ (by omega)
  have e5 : gsq (m + 14) (m + 5) = 1 := congrArg Bool.toNat s5
  have s6 : state (m + 14) ((m + 6 : ℕ) : ℤ) 0 = false := h0_8 _ (by omega)
  have e6 : gsq (m + 14) (m + 6) = 0 := congrArg Bool.toNat s6
  have s7 : state (m + 14) ((m + 7 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e7 : gsq (m + 14) (m + 7) = 0 := congrArg Bool.toNat s7
  have s8 : state (m + 14) ((m + 8 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e8 : gsq (m + 14) (m + 8) = 0 := congrArg Bool.toNat s8
  have s9 : state (m + 14) ((m + 9 : ℕ) : ℤ) 0 = true := h0_5 _ (by omega)
  have e9 : gsq (m + 14) (m + 9) = 1 := congrArg Bool.toNat s9
  have s10 : state (m + 14) ((m + 10 : ℕ) : ℤ) 0 = false := h0_4 _ (by omega)
  have e10 : gsq (m + 14) (m + 10) = 0 := congrArg Bool.toNat s10
  have s11 : state (m + 14) ((m + 11 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e11 : gsq (m + 14) (m + 11) = 0 := congrArg Bool.toNat s11
  have s12 : state (m + 14) ((m + 12 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e12 : gsq (m + 14) (m + 12) = 1 := congrArg Bool.toNat s12
  have s13 : state (m + 14) ((m + 13 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e13 : gsq (m + 14) (m + 13) = 0 := congrArg Bool.toNat s13
  have s14 : state (m + 14) ((m + 14 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e14 : gsq (m + 14) (m + 14) = 0 := congrArg Bool.toNat s14
  have hD : Dq (gsq (m + 14)) m = Dq pcE m := by
    apply q_congr
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | h0
    · have hs : state (m + 14) ((0 : ℕ) : ℤ) 0 = true := by
        rw [show ((0 : ℕ) : ℤ) = 0 by norm_num]
        exact o0_0
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((1 : ℕ) : ℤ) 0 = false := by
        rw [show ((1 : ℕ) : ℤ) = 1 by norm_num]
        exact o0_1
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((2 : ℕ) : ℤ) 0 = false := by
        rw [show ((2 : ℕ) : ℤ) = 2 by norm_num]
        exact o0_2
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((3 : ℕ) : ℤ) 0 = true := by
        rw [show ((3 : ℕ) : ℤ) = 3 by norm_num]
        exact o0_3
      exact congrArg Bool.toNat hs
    · obtain ⟨c, h⟩ : ∃ c, i % 8 = c := ⟨_, rfl⟩
      have hc : c < 8 := by omega
      interval_cases c
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_0 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_1 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_2 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_3 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_4 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_5 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_6 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_7 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
  unfold aN
  rw [q_tipn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, hD]
  ring

/-- Times `m + 14 ≡ 13 (mod 16)`: the periodic string of length `m`, then the 15 digits of the tip. -/
lemma q_R13 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 13) : aN (m + 14) = Dq pcO m + 101010101 * 10 ^ m := by
  have H := q_at13 (m + 14) (by omega) hm
  have A := q_A13 (m + 14) hm H.1 H.2.1
  obtain ⟨H, -, O⟩ := H
  have h0_14 := q_get _ Tip13L H 14 0 true (by decide) (by decide) rfl 14 0 rfl rfl
  have h0_13 := q_get _ Tip13L H 13 0 false (by decide) (by decide) rfl 13 0 rfl rfl
  have h0_12 := q_get _ Tip13L H 12 0 true (by decide) (by decide) rfl 12 0 rfl rfl
  have h0_11 := q_get _ Tip13L H 11 0 false (by decide) (by decide) rfl 11 0 rfl rfl
  have h0_10 := q_get _ Tip13L H 10 0 true (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ Tip13L H 9 0 false (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ Tip13L H 8 0 true (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ Tip13L H 7 0 false (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ Tip13L H 6 0 true (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ Tip13L H 5 0 false (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ Tip13L H 4 0 false (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ Tip13L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ Tip13L H 2 0 false (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ Tip13L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ Tip13L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  unfold InO at A
  have a0_0 := A.1
  have a0_1 := A.2.1
  have a0_2 := A.2.2.1
  have a0_3 := A.2.2.2.1
  have a0_4 := A.2.2.2.2.1
  have a0_5 := A.2.2.2.2.2.1
  have a0_6 := A.2.2.2.2.2.2.1
  have a0_7 := A.2.2.2.2.2.2.2.1
  unfold OrO at O
  have o0_0 := O.1
  have o0_1 := O.2.1
  have o0_2 := O.2.2.1
  have o0_3 := O.2.2.2.1
  have s0 : state (m + 14) ((m : ℕ) : ℤ) 0 = true := h0_14 _ (by omega)
  have e0 : gsq (m + 14) m = 1 := congrArg Bool.toNat s0
  have s1 : state (m + 14) ((m + 1 : ℕ) : ℤ) 0 = false := h0_13 _ (by omega)
  have e1 : gsq (m + 14) (m + 1) = 0 := congrArg Bool.toNat s1
  have s2 : state (m + 14) ((m + 2 : ℕ) : ℤ) 0 = true := h0_12 _ (by omega)
  have e2 : gsq (m + 14) (m + 2) = 1 := congrArg Bool.toNat s2
  have s3 : state (m + 14) ((m + 3 : ℕ) : ℤ) 0 = false := h0_11 _ (by omega)
  have e3 : gsq (m + 14) (m + 3) = 0 := congrArg Bool.toNat s3
  have s4 : state (m + 14) ((m + 4 : ℕ) : ℤ) 0 = true := h0_10 _ (by omega)
  have e4 : gsq (m + 14) (m + 4) = 1 := congrArg Bool.toNat s4
  have s5 : state (m + 14) ((m + 5 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e5 : gsq (m + 14) (m + 5) = 0 := congrArg Bool.toNat s5
  have s6 : state (m + 14) ((m + 6 : ℕ) : ℤ) 0 = true := h0_8 _ (by omega)
  have e6 : gsq (m + 14) (m + 6) = 1 := congrArg Bool.toNat s6
  have s7 : state (m + 14) ((m + 7 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e7 : gsq (m + 14) (m + 7) = 0 := congrArg Bool.toNat s7
  have s8 : state (m + 14) ((m + 8 : ℕ) : ℤ) 0 = true := h0_6 _ (by omega)
  have e8 : gsq (m + 14) (m + 8) = 1 := congrArg Bool.toNat s8
  have s9 : state (m + 14) ((m + 9 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e9 : gsq (m + 14) (m + 9) = 0 := congrArg Bool.toNat s9
  have s10 : state (m + 14) ((m + 10 : ℕ) : ℤ) 0 = false := h0_4 _ (by omega)
  have e10 : gsq (m + 14) (m + 10) = 0 := congrArg Bool.toNat s10
  have s11 : state (m + 14) ((m + 11 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e11 : gsq (m + 14) (m + 11) = 0 := congrArg Bool.toNat s11
  have s12 : state (m + 14) ((m + 12 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e12 : gsq (m + 14) (m + 12) = 0 := congrArg Bool.toNat s12
  have s13 : state (m + 14) ((m + 13 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e13 : gsq (m + 14) (m + 13) = 0 := congrArg Bool.toNat s13
  have s14 : state (m + 14) ((m + 14 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e14 : gsq (m + 14) (m + 14) = 0 := congrArg Bool.toNat s14
  have hD : Dq (gsq (m + 14)) m = Dq pcO m := by
    apply q_congr
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | h0
    · have hs : state (m + 14) ((0 : ℕ) : ℤ) 0 = false := by
        rw [show ((0 : ℕ) : ℤ) = 0 by norm_num]
        exact o0_0
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((1 : ℕ) : ℤ) 0 = false := by
        rw [show ((1 : ℕ) : ℤ) = 1 by norm_num]
        exact o0_1
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((2 : ℕ) : ℤ) 0 = false := by
        rw [show ((2 : ℕ) : ℤ) = 2 by norm_num]
        exact o0_2
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((3 : ℕ) : ℤ) 0 = true := by
        rw [show ((3 : ℕ) : ℤ) = 3 by norm_num]
        exact o0_3
      exact congrArg Bool.toNat hs
    · obtain ⟨c, h⟩ : ∃ c, i % 8 = c := ⟨_, rfl⟩
      have hc : c < 8 := by omega
      interval_cases c
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_0 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_1 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_2 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_3 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_4 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_5 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_6 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_7 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
  unfold aN
  rw [q_tipn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, hD]
  ring

/-- Times `m + 14 ≡ 14 (mod 16)`: the periodic string of length `m`, then the 15 digits of the tip. -/
lemma q_R14 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 14) : aN (m + 14) = Dq pcE m + 1010010101000 * 10 ^ m := by
  have H := q_at14 (m + 14) (by omega) hm
  have A := q_A14 (m + 14) hm H.1 H.2.1
  obtain ⟨H, -, O⟩ := H
  have h0_14 := q_get _ Tip14L H 14 0 false (by decide) (by decide) rfl 14 0 rfl rfl
  have h0_13 := q_get _ Tip14L H 13 0 false (by decide) (by decide) rfl 13 0 rfl rfl
  have h0_12 := q_get _ Tip14L H 12 0 false (by decide) (by decide) rfl 12 0 rfl rfl
  have h0_11 := q_get _ Tip14L H 11 0 true (by decide) (by decide) rfl 11 0 rfl rfl
  have h0_10 := q_get _ Tip14L H 10 0 false (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ Tip14L H 9 0 true (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ Tip14L H 8 0 false (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ Tip14L H 7 0 true (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ Tip14L H 6 0 false (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ Tip14L H 5 0 false (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ Tip14L H 4 0 true (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ Tip14L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ Tip14L H 2 0 true (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ Tip14L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ Tip14L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  unfold InE at A
  have a0_0 := A.1
  have a0_1 := A.2.1
  have a0_2 := A.2.2.1
  have a0_3 := A.2.2.2.1
  have a0_4 := A.2.2.2.2.1
  have a0_5 := A.2.2.2.2.2.1
  have a0_6 := A.2.2.2.2.2.2.1
  have a0_7 := A.2.2.2.2.2.2.2.1
  unfold OrE at O
  have o0_0 := O.1
  have o0_1 := O.2.1
  have o0_2 := O.2.2.1
  have o0_3 := O.2.2.2.1
  have s0 : state (m + 14) ((m : ℕ) : ℤ) 0 = false := h0_14 _ (by omega)
  have e0 : gsq (m + 14) m = 0 := congrArg Bool.toNat s0
  have s1 : state (m + 14) ((m + 1 : ℕ) : ℤ) 0 = false := h0_13 _ (by omega)
  have e1 : gsq (m + 14) (m + 1) = 0 := congrArg Bool.toNat s1
  have s2 : state (m + 14) ((m + 2 : ℕ) : ℤ) 0 = false := h0_12 _ (by omega)
  have e2 : gsq (m + 14) (m + 2) = 0 := congrArg Bool.toNat s2
  have s3 : state (m + 14) ((m + 3 : ℕ) : ℤ) 0 = true := h0_11 _ (by omega)
  have e3 : gsq (m + 14) (m + 3) = 1 := congrArg Bool.toNat s3
  have s4 : state (m + 14) ((m + 4 : ℕ) : ℤ) 0 = false := h0_10 _ (by omega)
  have e4 : gsq (m + 14) (m + 4) = 0 := congrArg Bool.toNat s4
  have s5 : state (m + 14) ((m + 5 : ℕ) : ℤ) 0 = true := h0_9 _ (by omega)
  have e5 : gsq (m + 14) (m + 5) = 1 := congrArg Bool.toNat s5
  have s6 : state (m + 14) ((m + 6 : ℕ) : ℤ) 0 = false := h0_8 _ (by omega)
  have e6 : gsq (m + 14) (m + 6) = 0 := congrArg Bool.toNat s6
  have s7 : state (m + 14) ((m + 7 : ℕ) : ℤ) 0 = true := h0_7 _ (by omega)
  have e7 : gsq (m + 14) (m + 7) = 1 := congrArg Bool.toNat s7
  have s8 : state (m + 14) ((m + 8 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e8 : gsq (m + 14) (m + 8) = 0 := congrArg Bool.toNat s8
  have s9 : state (m + 14) ((m + 9 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e9 : gsq (m + 14) (m + 9) = 0 := congrArg Bool.toNat s9
  have s10 : state (m + 14) ((m + 10 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e10 : gsq (m + 14) (m + 10) = 1 := congrArg Bool.toNat s10
  have s11 : state (m + 14) ((m + 11 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e11 : gsq (m + 14) (m + 11) = 0 := congrArg Bool.toNat s11
  have s12 : state (m + 14) ((m + 12 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e12 : gsq (m + 14) (m + 12) = 1 := congrArg Bool.toNat s12
  have s13 : state (m + 14) ((m + 13 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e13 : gsq (m + 14) (m + 13) = 0 := congrArg Bool.toNat s13
  have s14 : state (m + 14) ((m + 14 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e14 : gsq (m + 14) (m + 14) = 0 := congrArg Bool.toNat s14
  have hD : Dq (gsq (m + 14)) m = Dq pcE m := by
    apply q_congr
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | h0
    · have hs : state (m + 14) ((0 : ℕ) : ℤ) 0 = true := by
        rw [show ((0 : ℕ) : ℤ) = 0 by norm_num]
        exact o0_0
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((1 : ℕ) : ℤ) 0 = false := by
        rw [show ((1 : ℕ) : ℤ) = 1 by norm_num]
        exact o0_1
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((2 : ℕ) : ℤ) 0 = false := by
        rw [show ((2 : ℕ) : ℤ) = 2 by norm_num]
        exact o0_2
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((3 : ℕ) : ℤ) 0 = true := by
        rw [show ((3 : ℕ) : ℤ) = 3 by norm_num]
        exact o0_3
      exact congrArg Bool.toNat hs
    · obtain ⟨c, h⟩ : ∃ c, i % 8 = c := ⟨_, rfl⟩
      have hc : c < 8 := by omega
      interval_cases c
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_0 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_1 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_2 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_3 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_4 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_5 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_6 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_7 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
  unfold aN
  rw [q_tipn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, hD]
  ring

/-- Times `m + 14 ≡ 15 (mod 16)`: the periodic string of length `m`, then the 15 digits of the tip. -/
lemma q_R15 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 15) : aN (m + 14) = Dq pcO m + 10001010101 * 10 ^ m := by
  have H := q_at15 (m + 14) (by omega) hm
  have A := q_A15 (m + 14) hm H.1 H.2.1
  obtain ⟨H, -, O⟩ := H
  have h0_14 := q_get _ Tip15L H 14 0 true (by decide) (by decide) rfl 14 0 rfl rfl
  have h0_13 := q_get _ Tip15L H 13 0 false (by decide) (by decide) rfl 13 0 rfl rfl
  have h0_12 := q_get _ Tip15L H 12 0 true (by decide) (by decide) rfl 12 0 rfl rfl
  have h0_11 := q_get _ Tip15L H 11 0 false (by decide) (by decide) rfl 11 0 rfl rfl
  have h0_10 := q_get _ Tip15L H 10 0 true (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ Tip15L H 9 0 false (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ Tip15L H 8 0 true (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ Tip15L H 7 0 false (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ Tip15L H 6 0 false (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ Tip15L H 5 0 false (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ Tip15L H 4 0 true (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ Tip15L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ Tip15L H 2 0 false (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ Tip15L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ Tip15L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  unfold InO at A
  have a0_0 := A.1
  have a0_1 := A.2.1
  have a0_2 := A.2.2.1
  have a0_3 := A.2.2.2.1
  have a0_4 := A.2.2.2.2.1
  have a0_5 := A.2.2.2.2.2.1
  have a0_6 := A.2.2.2.2.2.2.1
  have a0_7 := A.2.2.2.2.2.2.2.1
  unfold OrO at O
  have o0_0 := O.1
  have o0_1 := O.2.1
  have o0_2 := O.2.2.1
  have o0_3 := O.2.2.2.1
  have s0 : state (m + 14) ((m : ℕ) : ℤ) 0 = true := h0_14 _ (by omega)
  have e0 : gsq (m + 14) m = 1 := congrArg Bool.toNat s0
  have s1 : state (m + 14) ((m + 1 : ℕ) : ℤ) 0 = false := h0_13 _ (by omega)
  have e1 : gsq (m + 14) (m + 1) = 0 := congrArg Bool.toNat s1
  have s2 : state (m + 14) ((m + 2 : ℕ) : ℤ) 0 = true := h0_12 _ (by omega)
  have e2 : gsq (m + 14) (m + 2) = 1 := congrArg Bool.toNat s2
  have s3 : state (m + 14) ((m + 3 : ℕ) : ℤ) 0 = false := h0_11 _ (by omega)
  have e3 : gsq (m + 14) (m + 3) = 0 := congrArg Bool.toNat s3
  have s4 : state (m + 14) ((m + 4 : ℕ) : ℤ) 0 = true := h0_10 _ (by omega)
  have e4 : gsq (m + 14) (m + 4) = 1 := congrArg Bool.toNat s4
  have s5 : state (m + 14) ((m + 5 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e5 : gsq (m + 14) (m + 5) = 0 := congrArg Bool.toNat s5
  have s6 : state (m + 14) ((m + 6 : ℕ) : ℤ) 0 = true := h0_8 _ (by omega)
  have e6 : gsq (m + 14) (m + 6) = 1 := congrArg Bool.toNat s6
  have s7 : state (m + 14) ((m + 7 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e7 : gsq (m + 14) (m + 7) = 0 := congrArg Bool.toNat s7
  have s8 : state (m + 14) ((m + 8 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e8 : gsq (m + 14) (m + 8) = 0 := congrArg Bool.toNat s8
  have s9 : state (m + 14) ((m + 9 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e9 : gsq (m + 14) (m + 9) = 0 := congrArg Bool.toNat s9
  have s10 : state (m + 14) ((m + 10 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e10 : gsq (m + 14) (m + 10) = 1 := congrArg Bool.toNat s10
  have s11 : state (m + 14) ((m + 11 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e11 : gsq (m + 14) (m + 11) = 0 := congrArg Bool.toNat s11
  have s12 : state (m + 14) ((m + 12 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e12 : gsq (m + 14) (m + 12) = 0 := congrArg Bool.toNat s12
  have s13 : state (m + 14) ((m + 13 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e13 : gsq (m + 14) (m + 13) = 0 := congrArg Bool.toNat s13
  have s14 : state (m + 14) ((m + 14 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e14 : gsq (m + 14) (m + 14) = 0 := congrArg Bool.toNat s14
  have hD : Dq (gsq (m + 14)) m = Dq pcO m := by
    apply q_congr
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | h0
    · have hs : state (m + 14) ((0 : ℕ) : ℤ) 0 = false := by
        rw [show ((0 : ℕ) : ℤ) = 0 by norm_num]
        exact o0_0
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((1 : ℕ) : ℤ) 0 = false := by
        rw [show ((1 : ℕ) : ℤ) = 1 by norm_num]
        exact o0_1
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((2 : ℕ) : ℤ) 0 = false := by
        rw [show ((2 : ℕ) : ℤ) = 2 by norm_num]
        exact o0_2
      exact congrArg Bool.toNat hs
    · have hs : state (m + 14) ((3 : ℕ) : ℤ) 0 = true := by
        rw [show ((3 : ℕ) : ℤ) = 3 by norm_num]
        exact o0_3
      exact congrArg Bool.toNat hs
    · obtain ⟨c, h⟩ : ∃ c, i % 8 = c := ⟨_, rfl⟩
      have hc : c < 8 := by omega
      interval_cases c
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_0 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_1 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_2 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_3 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_4 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_5 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = false := a0_6 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ (i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 14) ((i : ℕ) : ℤ) 0 = true := a0_7 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_pos (show i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
  unfold aN
  rw [q_tipn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, hD]
  ring

/-- Two steps later, times `m + 14 ≡ 0 (mod 16)`. -/
lemma q_T0 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 0) : aN (m + 16) + 1001000101010 * 10 ^ m = aN (m + 14) + 101001000101010 * 10 ^ m := by
  have h1 := q_R0 m hM hm
  have h2 : aN (m + 16) = Dq pcE (m + 1 + 1) + 1010010001010 * 10 ^ (m + 2) := q_R2 (m + 2) (by omega) (by omega)
  have v0 : pcE m = 0 := by
    unfold pcE
    rw [if_neg (show ¬ m = 0 by omega), if_neg (show ¬ m = 1 by omega), if_neg (show ¬ m = 2 by omega), if_neg (show ¬ m = 3 by omega), if_neg (show ¬ (m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7) by omega)]
  have v1 : pcE (m + 1) = 1 := by
    unfold pcE
    rw [if_neg (show ¬ (m + 1) = 0 by omega), if_neg (show ¬ (m + 1) = 1 by omega), if_neg (show ¬ (m + 1) = 2 by omega), if_neg (show ¬ (m + 1) = 3 by omega), if_pos (show (m + 1) % 8 = 3 ∨ (m + 1) % 8 = 5 ∨ (m + 1) % 8 = 7 by omega)]
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = Pw at h1 h2 ⊢
  generalize Dq pcE m = d at h1 h2
  omega

/-- Two steps later, times `m + 14 ≡ 1 (mod 16)`. -/
lemma q_T1 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 1) : aN (m + 16) + 101010101 * 10 ^ m = aN (m + 14) + 1000101010101 * 10 ^ m := by
  have h1 := q_R1 m hM hm
  have h2 : aN (m + 16) = Dq pcO (m + 1 + 1) + 10001010101 * 10 ^ (m + 2) := q_R3 (m + 2) (by omega) (by omega)
  have v0 : pcO m = 1 := by
    unfold pcO
    rw [if_neg (show ¬ m = 0 by omega), if_neg (show ¬ m = 1 by omega), if_neg (show ¬ m = 2 by omega), if_neg (show ¬ m = 3 by omega), if_pos (show m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 by omega)]
  have v1 : pcO (m + 1) = 0 := by
    unfold pcO
    rw [if_neg (show ¬ (m + 1) = 0 by omega), if_neg (show ¬ (m + 1) = 1 by omega), if_neg (show ¬ (m + 1) = 2 by omega), if_neg (show ¬ (m + 1) = 3 by omega), if_neg (show ¬ ((m + 1) % 8 = 1 ∨ (m + 1) % 8 = 3 ∨ (m + 1) % 8 = 5 ∨ (m + 1) % 8 = 7) by omega)]
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = Pw at h1 h2 ⊢
  generalize Dq pcO m = d at h1 h2
  omega

/-- Two steps later, times `m + 14 ≡ 2 (mod 16)`. -/
lemma q_T2 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 2) : aN (m + 16) + 1010010001010 * 10 ^ m = aN (m + 14) + 100100010001010 * 10 ^ m := by
  have h1 := q_R2 m hM hm
  have h2 : aN (m + 16) = Dq pcE (m + 1 + 1) + 1001000100010 * 10 ^ (m + 2) := q_R4 (m + 2) (by omega) (by omega)
  have v0 : pcE m = 0 := by
    unfold pcE
    rw [if_neg (show ¬ m = 0 by omega), if_neg (show ¬ m = 1 by omega), if_neg (show ¬ m = 2 by omega), if_neg (show ¬ m = 3 by omega), if_neg (show ¬ (m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7) by omega)]
  have v1 : pcE (m + 1) = 1 := by
    unfold pcE
    rw [if_neg (show ¬ (m + 1) = 0 by omega), if_neg (show ¬ (m + 1) = 1 by omega), if_neg (show ¬ (m + 1) = 2 by omega), if_neg (show ¬ (m + 1) = 3 by omega), if_pos (show (m + 1) % 8 = 3 ∨ (m + 1) % 8 = 5 ∨ (m + 1) % 8 = 7 by omega)]
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = Pw at h1 h2 ⊢
  generalize Dq pcE m = d at h1 h2
  omega

/-- Two steps later, times `m + 14 ≡ 3 (mod 16)`. -/
lemma q_T3 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 3) : aN (m + 16) + 10001010101 * 10 ^ m = aN (m + 14) + 10101010101 * 10 ^ m := by
  have h1 := q_R3 m hM hm
  have h2 : aN (m + 16) = Dq pcO (m + 1 + 1) + 101010101 * 10 ^ (m + 2) := q_R5 (m + 2) (by omega) (by omega)
  have v0 : pcO m = 1 := by
    unfold pcO
    rw [if_neg (show ¬ m = 0 by omega), if_neg (show ¬ m = 1 by omega), if_neg (show ¬ m = 2 by omega), if_neg (show ¬ m = 3 by omega), if_pos (show m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 by omega)]
  have v1 : pcO (m + 1) = 0 := by
    unfold pcO
    rw [if_neg (show ¬ (m + 1) = 0 by omega), if_neg (show ¬ (m + 1) = 1 by omega), if_neg (show ¬ (m + 1) = 2 by omega), if_neg (show ¬ (m + 1) = 3 by omega), if_neg (show ¬ ((m + 1) % 8 = 1 ∨ (m + 1) % 8 = 3 ∨ (m + 1) % 8 = 5 ∨ (m + 1) % 8 = 7) by omega)]
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = Pw at h1 h2 ⊢
  generalize Dq pcO m = d at h1 h2
  omega

/-- Two steps later, times `m + 14 ≡ 4 (mod 16)`. -/
lemma q_T4 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 4) : aN (m + 16) + 1001000100010 * 10 ^ m = aN (m + 14) + 101001010100010 * 10 ^ m := by
  have h1 := q_R4 m hM hm
  have h2 : aN (m + 16) = Dq pcE (m + 1 + 1) + 1010010101000 * 10 ^ (m + 2) := q_R6 (m + 2) (by omega) (by omega)
  have v0 : pcE m = 0 := by
    unfold pcE
    rw [if_neg (show ¬ m = 0 by omega), if_neg (show ¬ m = 1 by omega), if_neg (show ¬ m = 2 by omega), if_neg (show ¬ m = 3 by omega), if_neg (show ¬ (m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7) by omega)]
  have v1 : pcE (m + 1) = 1 := by
    unfold pcE
    rw [if_neg (show ¬ (m + 1) = 0 by omega), if_neg (show ¬ (m + 1) = 1 by omega), if_neg (show ¬ (m + 1) = 2 by omega), if_neg (show ¬ (m + 1) = 3 by omega), if_pos (show (m + 1) % 8 = 3 ∨ (m + 1) % 8 = 5 ∨ (m + 1) % 8 = 7 by omega)]
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = Pw at h1 h2 ⊢
  generalize Dq pcE m = d at h1 h2
  omega

/-- Two steps later, times `m + 14 ≡ 5 (mod 16)`. -/
lemma q_T5 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 5) : aN (m + 16) + 101010101 * 10 ^ m = aN (m + 14) + 1000101010101 * 10 ^ m := by
  have h1 := q_R5 m hM hm
  have h2 : aN (m + 16) = Dq pcO (m + 1 + 1) + 10001010101 * 10 ^ (m + 2) := q_R7 (m + 2) (by omega) (by omega)
  have v0 : pcO m = 1 := by
    unfold pcO
    rw [if_neg (show ¬ m = 0 by omega), if_neg (show ¬ m = 1 by omega), if_neg (show ¬ m = 2 by omega), if_neg (show ¬ m = 3 by omega), if_pos (show m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 by omega)]
  have v1 : pcO (m + 1) = 0 := by
    unfold pcO
    rw [if_neg (show ¬ (m + 1) = 0 by omega), if_neg (show ¬ (m + 1) = 1 by omega), if_neg (show ¬ (m + 1) = 2 by omega), if_neg (show ¬ (m + 1) = 3 by omega), if_neg (show ¬ ((m + 1) % 8 = 1 ∨ (m + 1) % 8 = 3 ∨ (m + 1) % 8 = 5 ∨ (m + 1) % 8 = 7) by omega)]
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = Pw at h1 h2 ⊢
  generalize Dq pcO m = d at h1 h2
  omega

/-- Two steps later, times `m + 14 ≡ 6 (mod 16)`. -/
lemma q_T6 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 6) : aN (m + 16) + 1010010101000 * 10 ^ m = aN (m + 14) + 100100010101000 * 10 ^ m := by
  have h1 := q_R6 m hM hm
  have h2 : aN (m + 16) = Dq pcE (m + 1 + 1) + 1001000101010 * 10 ^ (m + 2) := q_R8 (m + 2) (by omega) (by omega)
  have v0 : pcE m = 0 := by
    unfold pcE
    rw [if_neg (show ¬ m = 0 by omega), if_neg (show ¬ m = 1 by omega), if_neg (show ¬ m = 2 by omega), if_neg (show ¬ m = 3 by omega), if_neg (show ¬ (m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7) by omega)]
  have v1 : pcE (m + 1) = 0 := by
    unfold pcE
    rw [if_neg (show ¬ (m + 1) = 0 by omega), if_neg (show ¬ (m + 1) = 1 by omega), if_neg (show ¬ (m + 1) = 2 by omega), if_neg (show ¬ (m + 1) = 3 by omega), if_neg (show ¬ ((m + 1) % 8 = 3 ∨ (m + 1) % 8 = 5 ∨ (m + 1) % 8 = 7) by omega)]
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = Pw at h1 h2 ⊢
  generalize Dq pcE m = d at h1 h2
  omega

/-- Two steps later, times `m + 14 ≡ 7 (mod 16)`. -/
lemma q_T7 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 7) : aN (m + 16) + 10001010101 * 10 ^ m = aN (m + 14) + 10101010101 * 10 ^ m := by
  have h1 := q_R7 m hM hm
  have h2 : aN (m + 16) = Dq pcO (m + 1 + 1) + 101010101 * 10 ^ (m + 2) := q_R9 (m + 2) (by omega) (by omega)
  have v0 : pcO m = 1 := by
    unfold pcO
    rw [if_neg (show ¬ m = 0 by omega), if_neg (show ¬ m = 1 by omega), if_neg (show ¬ m = 2 by omega), if_neg (show ¬ m = 3 by omega), if_pos (show m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 by omega)]
  have v1 : pcO (m + 1) = 0 := by
    unfold pcO
    rw [if_neg (show ¬ (m + 1) = 0 by omega), if_neg (show ¬ (m + 1) = 1 by omega), if_neg (show ¬ (m + 1) = 2 by omega), if_neg (show ¬ (m + 1) = 3 by omega), if_neg (show ¬ ((m + 1) % 8 = 1 ∨ (m + 1) % 8 = 3 ∨ (m + 1) % 8 = 5 ∨ (m + 1) % 8 = 7) by omega)]
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = Pw at h1 h2 ⊢
  generalize Dq pcO m = d at h1 h2
  omega

/-- Two steps later, times `m + 14 ≡ 8 (mod 16)`. -/
lemma q_T8 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 8) : aN (m + 16) + 1001000101010 * 10 ^ m = aN (m + 14) + 101001000101010 * 10 ^ m := by
  have h1 := q_R8 m hM hm
  have h2 : aN (m + 16) = Dq pcE (m + 1 + 1) + 1010010001010 * 10 ^ (m + 2) := q_R10 (m + 2) (by omega) (by omega)
  have v0 : pcE m = 0 := by
    unfold pcE
    rw [if_neg (show ¬ m = 0 by omega), if_neg (show ¬ m = 1 by omega), if_neg (show ¬ m = 2 by omega), if_neg (show ¬ m = 3 by omega), if_neg (show ¬ (m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7) by omega)]
  have v1 : pcE (m + 1) = 1 := by
    unfold pcE
    rw [if_neg (show ¬ (m + 1) = 0 by omega), if_neg (show ¬ (m + 1) = 1 by omega), if_neg (show ¬ (m + 1) = 2 by omega), if_neg (show ¬ (m + 1) = 3 by omega), if_pos (show (m + 1) % 8 = 3 ∨ (m + 1) % 8 = 5 ∨ (m + 1) % 8 = 7 by omega)]
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = Pw at h1 h2 ⊢
  generalize Dq pcE m = d at h1 h2
  omega

/-- Two steps later, times `m + 14 ≡ 9 (mod 16)`. -/
lemma q_T9 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 9) : aN (m + 16) + 101010101 * 10 ^ m = aN (m + 14) + 1000101010101 * 10 ^ m := by
  have h1 := q_R9 m hM hm
  have h2 : aN (m + 16) = Dq pcO (m + 1 + 1) + 10001010101 * 10 ^ (m + 2) := q_R11 (m + 2) (by omega) (by omega)
  have v0 : pcO m = 1 := by
    unfold pcO
    rw [if_neg (show ¬ m = 0 by omega), if_neg (show ¬ m = 1 by omega), if_neg (show ¬ m = 2 by omega), if_neg (show ¬ m = 3 by omega), if_pos (show m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 by omega)]
  have v1 : pcO (m + 1) = 0 := by
    unfold pcO
    rw [if_neg (show ¬ (m + 1) = 0 by omega), if_neg (show ¬ (m + 1) = 1 by omega), if_neg (show ¬ (m + 1) = 2 by omega), if_neg (show ¬ (m + 1) = 3 by omega), if_neg (show ¬ ((m + 1) % 8 = 1 ∨ (m + 1) % 8 = 3 ∨ (m + 1) % 8 = 5 ∨ (m + 1) % 8 = 7) by omega)]
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = Pw at h1 h2 ⊢
  generalize Dq pcO m = d at h1 h2
  omega

/-- Two steps later, times `m + 14 ≡ 10 (mod 16)`. -/
lemma q_T10 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 10) : aN (m + 16) + 1010010001010 * 10 ^ m = aN (m + 14) + 100100010001010 * 10 ^ m := by
  have h1 := q_R10 m hM hm
  have h2 : aN (m + 16) = Dq pcE (m + 1 + 1) + 1001000100010 * 10 ^ (m + 2) := q_R12 (m + 2) (by omega) (by omega)
  have v0 : pcE m = 0 := by
    unfold pcE
    rw [if_neg (show ¬ m = 0 by omega), if_neg (show ¬ m = 1 by omega), if_neg (show ¬ m = 2 by omega), if_neg (show ¬ m = 3 by omega), if_neg (show ¬ (m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7) by omega)]
  have v1 : pcE (m + 1) = 1 := by
    unfold pcE
    rw [if_neg (show ¬ (m + 1) = 0 by omega), if_neg (show ¬ (m + 1) = 1 by omega), if_neg (show ¬ (m + 1) = 2 by omega), if_neg (show ¬ (m + 1) = 3 by omega), if_pos (show (m + 1) % 8 = 3 ∨ (m + 1) % 8 = 5 ∨ (m + 1) % 8 = 7 by omega)]
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = Pw at h1 h2 ⊢
  generalize Dq pcE m = d at h1 h2
  omega

/-- Two steps later, times `m + 14 ≡ 11 (mod 16)`. -/
lemma q_T11 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 11) : aN (m + 16) + 10001010101 * 10 ^ m = aN (m + 14) + 10101010101 * 10 ^ m := by
  have h1 := q_R11 m hM hm
  have h2 : aN (m + 16) = Dq pcO (m + 1 + 1) + 101010101 * 10 ^ (m + 2) := q_R13 (m + 2) (by omega) (by omega)
  have v0 : pcO m = 1 := by
    unfold pcO
    rw [if_neg (show ¬ m = 0 by omega), if_neg (show ¬ m = 1 by omega), if_neg (show ¬ m = 2 by omega), if_neg (show ¬ m = 3 by omega), if_pos (show m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 by omega)]
  have v1 : pcO (m + 1) = 0 := by
    unfold pcO
    rw [if_neg (show ¬ (m + 1) = 0 by omega), if_neg (show ¬ (m + 1) = 1 by omega), if_neg (show ¬ (m + 1) = 2 by omega), if_neg (show ¬ (m + 1) = 3 by omega), if_neg (show ¬ ((m + 1) % 8 = 1 ∨ (m + 1) % 8 = 3 ∨ (m + 1) % 8 = 5 ∨ (m + 1) % 8 = 7) by omega)]
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = Pw at h1 h2 ⊢
  generalize Dq pcO m = d at h1 h2
  omega

/-- Two steps later, times `m + 14 ≡ 12 (mod 16)`. -/
lemma q_T12 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 12) : aN (m + 16) + 1001000100010 * 10 ^ m = aN (m + 14) + 101001010100010 * 10 ^ m := by
  have h1 := q_R12 m hM hm
  have h2 : aN (m + 16) = Dq pcE (m + 1 + 1) + 1010010101000 * 10 ^ (m + 2) := q_R14 (m + 2) (by omega) (by omega)
  have v0 : pcE m = 0 := by
    unfold pcE
    rw [if_neg (show ¬ m = 0 by omega), if_neg (show ¬ m = 1 by omega), if_neg (show ¬ m = 2 by omega), if_neg (show ¬ m = 3 by omega), if_neg (show ¬ (m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7) by omega)]
  have v1 : pcE (m + 1) = 1 := by
    unfold pcE
    rw [if_neg (show ¬ (m + 1) = 0 by omega), if_neg (show ¬ (m + 1) = 1 by omega), if_neg (show ¬ (m + 1) = 2 by omega), if_neg (show ¬ (m + 1) = 3 by omega), if_pos (show (m + 1) % 8 = 3 ∨ (m + 1) % 8 = 5 ∨ (m + 1) % 8 = 7 by omega)]
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = Pw at h1 h2 ⊢
  generalize Dq pcE m = d at h1 h2
  omega

/-- Two steps later, times `m + 14 ≡ 13 (mod 16)`. -/
lemma q_T13 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 13) : aN (m + 16) + 101010101 * 10 ^ m = aN (m + 14) + 1000101010101 * 10 ^ m := by
  have h1 := q_R13 m hM hm
  have h2 : aN (m + 16) = Dq pcO (m + 1 + 1) + 10001010101 * 10 ^ (m + 2) := q_R15 (m + 2) (by omega) (by omega)
  have v0 : pcO m = 1 := by
    unfold pcO
    rw [if_neg (show ¬ m = 0 by omega), if_neg (show ¬ m = 1 by omega), if_neg (show ¬ m = 2 by omega), if_neg (show ¬ m = 3 by omega), if_pos (show m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 by omega)]
  have v1 : pcO (m + 1) = 0 := by
    unfold pcO
    rw [if_neg (show ¬ (m + 1) = 0 by omega), if_neg (show ¬ (m + 1) = 1 by omega), if_neg (show ¬ (m + 1) = 2 by omega), if_neg (show ¬ (m + 1) = 3 by omega), if_neg (show ¬ ((m + 1) % 8 = 1 ∨ (m + 1) % 8 = 3 ∨ (m + 1) % 8 = 5 ∨ (m + 1) % 8 = 7) by omega)]
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = Pw at h1 h2 ⊢
  generalize Dq pcO m = d at h1 h2
  omega

/-- Two steps later, times `m + 14 ≡ 14 (mod 16)`. -/
lemma q_T14 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 14) : aN (m + 16) + 1010010101000 * 10 ^ m = aN (m + 14) + 100100010101000 * 10 ^ m := by
  have h1 := q_R14 m hM hm
  have h2 : aN (m + 16) = Dq pcE (m + 1 + 1) + 1001000101010 * 10 ^ (m + 2) := q_R0 (m + 2) (by omega) (by omega)
  have v0 : pcE m = 0 := by
    unfold pcE
    rw [if_neg (show ¬ m = 0 by omega), if_neg (show ¬ m = 1 by omega), if_neg (show ¬ m = 2 by omega), if_neg (show ¬ m = 3 by omega), if_neg (show ¬ (m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7) by omega)]
  have v1 : pcE (m + 1) = 0 := by
    unfold pcE
    rw [if_neg (show ¬ (m + 1) = 0 by omega), if_neg (show ¬ (m + 1) = 1 by omega), if_neg (show ¬ (m + 1) = 2 by omega), if_neg (show ¬ (m + 1) = 3 by omega), if_neg (show ¬ ((m + 1) % 8 = 3 ∨ (m + 1) % 8 = 5 ∨ (m + 1) % 8 = 7) by omega)]
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = Pw at h1 h2 ⊢
  generalize Dq pcE m = d at h1 h2
  omega

/-- Two steps later, times `m + 14 ≡ 15 (mod 16)`. -/
lemma q_T15 (m : ℕ) (hM : 5 ≤ m) (hm : (m + 14) % 16 = 15) : aN (m + 16) + 10001010101 * 10 ^ m = aN (m + 14) + 10101010101 * 10 ^ m := by
  have h1 := q_R15 m hM hm
  have h2 : aN (m + 16) = Dq pcO (m + 1 + 1) + 101010101 * 10 ^ (m + 2) := q_R1 (m + 2) (by omega) (by omega)
  have v0 : pcO m = 1 := by
    unfold pcO
    rw [if_neg (show ¬ m = 0 by omega), if_neg (show ¬ m = 1 by omega), if_neg (show ¬ m = 2 by omega), if_neg (show ¬ m = 3 by omega), if_pos (show m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 by omega)]
  have v1 : pcO (m + 1) = 0 := by
    unfold pcO
    rw [if_neg (show ¬ (m + 1) = 0 by omega), if_neg (show ¬ (m + 1) = 1 by omega), if_neg (show ¬ (m + 1) = 2 by omega), if_neg (show ¬ (m + 1) = 3 by omega), if_neg (show ¬ ((m + 1) % 8 = 1 ∨ (m + 1) % 8 = 3 ∨ (m + 1) % 8 = 5 ∨ (m + 1) % 8 = 7) by omega)]
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = Pw at h1 h2 ⊢
  generalize Dq pcO m = d at h1 h2
  omega

lemma q_v0 : aN 0 = 1 := by decide
lemma q_dq1 (g : ℕ → ℕ) : Dq g 2 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 := rfl
lemma q_vg1 (t : ℕ) (ht : t = 1) (H : E1 t) : aN t = 0 := by
  have h0_1 := q_get _ E1L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ E1L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  have s0 : state t ((0 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e0 : gsq t 0 = 0 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have h1 : aN t = Dq (gsq t) 2 := by
    unfold aN
    rw [show t + 1 = 2 by omega]
  rw [h1, q_dq1, e0, e1]
  first | done | norm_num
lemma q_v1 : aN 1 = 0 := q_vg1 1 rfl q_E1
lemma q_dq2 (g : ℕ → ℕ) : Dq g 3 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 := rfl
lemma q_vg2 (t : ℕ) (ht : t = 2) (H : E2 t) : aN t = 1 := by
  have h0_2 := q_get _ E2L H 2 0 true (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ E2L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ E2L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  have s0 : state t ((0 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e0 : gsq t 0 = 1 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e2 : gsq t 2 = 0 := congrArg Bool.toNat s2
  have h1 : aN t = Dq (gsq t) 3 := by
    unfold aN
    rw [show t + 1 = 3 by omega]
  rw [h1, q_dq2, e0, e1, e2]
  first | done | norm_num
lemma q_v2 : aN 2 = 1 := q_vg2 2 rfl q_E2
lemma q_dq3 (g : ℕ → ℕ) : Dq g 4 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 := rfl
lemma q_vg3 (t : ℕ) (ht : t = 3) (H : E3 t) : aN t = 0 := by
  have h0_3 := q_get _ E3L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ E3L H 2 0 false (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ E3L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ E3L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  have s0 : state t ((0 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e0 : gsq t 0 = 0 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e2 : gsq t 2 = 0 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e3 : gsq t 3 = 0 := congrArg Bool.toNat s3
  have h1 : aN t = Dq (gsq t) 4 := by
    unfold aN
    rw [show t + 1 = 4 by omega]
  rw [h1, q_dq3, e0, e1, e2, e3]
  first | done | norm_num
lemma q_v3 : aN 3 = 0 := q_vg3 3 rfl q_E3
lemma q_dq4 (g : ℕ → ℕ) : Dq g 5 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 + g 4 * 10 ^ 4 := rfl
lemma q_vg4 (t : ℕ) (ht : t = 4) (H : E4 t) : aN t = 101 := by
  have h0_4 := q_get _ E4L H 4 0 true (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ E4L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ E4L H 2 0 true (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ E4L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ E4L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  have s0 : state t ((0 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e0 : gsq t 0 = 1 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e2 : gsq t 2 = 1 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e3 : gsq t 3 = 0 := congrArg Bool.toNat s3
  have s4 : state t ((4 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e4 : gsq t 4 = 0 := congrArg Bool.toNat s4
  have h1 : aN t = Dq (gsq t) 5 := by
    unfold aN
    rw [show t + 1 = 5 by omega]
  rw [h1, q_dq4, e0, e1, e2, e3, e4]
  first | done | norm_num
lemma q_v4 : aN 4 = 101 := q_vg4 4 rfl q_E4
lemma q_dq5 (g : ℕ → ℕ) : Dq g 6 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 + g 4 * 10 ^ 4 + g 5 * 10 ^ 5 := rfl
lemma q_vg5 (t : ℕ) (ht : t = 5) (H : E5 t) : aN t = 0 := by
  have h0_5 := q_get _ E5L H 5 0 false (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ E5L H 4 0 false (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ E5L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ E5L H 2 0 false (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ E5L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ E5L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  have s0 : state t ((0 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e0 : gsq t 0 = 0 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_4 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e2 : gsq t 2 = 0 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e3 : gsq t 3 = 0 := congrArg Bool.toNat s3
  have s4 : state t ((4 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e4 : gsq t 4 = 0 := congrArg Bool.toNat s4
  have s5 : state t ((5 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e5 : gsq t 5 = 0 := congrArg Bool.toNat s5
  have h1 : aN t = Dq (gsq t) 6 := by
    unfold aN
    rw [show t + 1 = 6 by omega]
  rw [h1, q_dq5, e0, e1, e2, e3, e4, e5]
  first | done | norm_num
lemma q_v5 : aN 5 = 0 := q_vg5 5 rfl q_E5
lemma q_dq6 (g : ℕ → ℕ) : Dq g 7 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 + g 4 * 10 ^ 4 + g 5 * 10 ^ 5 + g 6 * 10 ^ 6 := rfl
lemma q_vg6 (t : ℕ) (ht : t = 6) (H : E6 t) : aN t = 10101 := by
  have h0_6 := q_get _ E6L H 6 0 true (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ E6L H 5 0 false (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ E6L H 4 0 true (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ E6L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ E6L H 2 0 true (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ E6L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ E6L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  have s0 : state t ((0 : ℕ) : ℤ) 0 = true := h0_6 _ (by omega)
  have e0 : gsq t 0 = 1 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e2 : gsq t 2 = 1 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e3 : gsq t 3 = 0 := congrArg Bool.toNat s3
  have s4 : state t ((4 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e4 : gsq t 4 = 1 := congrArg Bool.toNat s4
  have s5 : state t ((5 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e5 : gsq t 5 = 0 := congrArg Bool.toNat s5
  have s6 : state t ((6 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e6 : gsq t 6 = 0 := congrArg Bool.toNat s6
  have h1 : aN t = Dq (gsq t) 7 := by
    unfold aN
    rw [show t + 1 = 7 by omega]
  rw [h1, q_dq6, e0, e1, e2, e3, e4, e5, e6]
  first | done | norm_num
lemma q_v6 : aN 6 = 10101 := q_vg6 6 rfl q_E6
lemma q_dq7 (g : ℕ → ℕ) : Dq g 8 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 + g 4 * 10 ^ 4 + g 5 * 10 ^ 5 + g 6 * 10 ^ 6 + g 7 * 10 ^ 7 := rfl
lemma q_vg7 (t : ℕ) (ht : t = 7) (H : E7 t) : aN t = 1000 := by
  have h0_7 := q_get _ E7L H 7 0 false (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ E7L H 6 0 false (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ E7L H 5 0 false (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ E7L H 4 0 true (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ E7L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ E7L H 2 0 false (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ E7L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ E7L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  have s0 : state t ((0 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e0 : gsq t 0 = 0 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e2 : gsq t 2 = 0 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e3 : gsq t 3 = 1 := congrArg Bool.toNat s3
  have s4 : state t ((4 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e4 : gsq t 4 = 0 := congrArg Bool.toNat s4
  have s5 : state t ((5 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e5 : gsq t 5 = 0 := congrArg Bool.toNat s5
  have s6 : state t ((6 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e6 : gsq t 6 = 0 := congrArg Bool.toNat s6
  have s7 : state t ((7 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e7 : gsq t 7 = 0 := congrArg Bool.toNat s7
  have h1 : aN t = Dq (gsq t) 8 := by
    unfold aN
    rw [show t + 1 = 8 by omega]
  rw [h1, q_dq7, e0, e1, e2, e3, e4, e5, e6, e7]
  first | done | norm_num
lemma q_v7 : aN 7 = 1000 := q_vg7 7 rfl q_E7
lemma q_dq8 (g : ℕ → ℕ) : Dq g 9 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 + g 4 * 10 ^ 4 + g 5 * 10 ^ 5 + g 6 * 10 ^ 6 + g 7 * 10 ^ 7 + g 8 * 10 ^ 8 := rfl
lemma q_vg8 (t : ℕ) (ht : t = 8) (H : E8 t) : aN t = 1001001 := by
  have h0_8 := q_get _ E8L H 8 0 true (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ E8L H 7 0 false (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ E8L H 6 0 false (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ E8L H 5 0 true (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ E8L H 4 0 false (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ E8L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ E8L H 2 0 true (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ E8L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ E8L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  have s0 : state t ((0 : ℕ) : ℤ) 0 = true := h0_8 _ (by omega)
  have e0 : gsq t 0 = 1 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e2 : gsq t 2 = 0 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = true := h0_5 _ (by omega)
  have e3 : gsq t 3 = 1 := congrArg Bool.toNat s3
  have s4 : state t ((4 : ℕ) : ℤ) 0 = false := h0_4 _ (by omega)
  have e4 : gsq t 4 = 0 := congrArg Bool.toNat s4
  have s5 : state t ((5 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e5 : gsq t 5 = 0 := congrArg Bool.toNat s5
  have s6 : state t ((6 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e6 : gsq t 6 = 1 := congrArg Bool.toNat s6
  have s7 : state t ((7 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e7 : gsq t 7 = 0 := congrArg Bool.toNat s7
  have s8 : state t ((8 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e8 : gsq t 8 = 0 := congrArg Bool.toNat s8
  have h1 : aN t = Dq (gsq t) 9 := by
    unfold aN
    rw [show t + 1 = 9 by omega]
  rw [h1, q_dq8, e0, e1, e2, e3, e4, e5, e6, e7, e8]
  first | done | norm_num
lemma q_v8 : aN 8 = 1001001 := q_vg8 8 rfl q_E8
lemma q_dq9 (g : ℕ → ℕ) : Dq g 10 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 + g 4 * 10 ^ 4 + g 5 * 10 ^ 5 + g 6 * 10 ^ 6 + g 7 * 10 ^ 7 + g 8 * 10 ^ 8 + g 9 * 10 ^ 9 := rfl
lemma q_vg9 (t : ℕ) (ht : t = 9) (H : E9 t) : aN t = 1000 := by
  have h0_9 := q_get _ E9L H 9 0 false (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ E9L H 8 0 false (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ E9L H 7 0 false (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ E9L H 6 0 true (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ E9L H 5 0 false (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ E9L H 4 0 false (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ E9L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ E9L H 2 0 false (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ E9L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ E9L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  have s0 : state t ((0 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e0 : gsq t 0 = 0 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_8 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e2 : gsq t 2 = 0 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = true := h0_6 _ (by omega)
  have e3 : gsq t 3 = 1 := congrArg Bool.toNat s3
  have s4 : state t ((4 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e4 : gsq t 4 = 0 := congrArg Bool.toNat s4
  have s5 : state t ((5 : ℕ) : ℤ) 0 = false := h0_4 _ (by omega)
  have e5 : gsq t 5 = 0 := congrArg Bool.toNat s5
  have s6 : state t ((6 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e6 : gsq t 6 = 0 := congrArg Bool.toNat s6
  have s7 : state t ((7 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e7 : gsq t 7 = 0 := congrArg Bool.toNat s7
  have s8 : state t ((8 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e8 : gsq t 8 = 0 := congrArg Bool.toNat s8
  have s9 : state t ((9 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e9 : gsq t 9 = 0 := congrArg Bool.toNat s9
  have h1 : aN t = Dq (gsq t) 10 := by
    unfold aN
    rw [show t + 1 = 10 by omega]
  rw [h1, q_dq9, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  first | done | norm_num
lemma q_v9 : aN 9 = 1000 := q_vg9 9 rfl q_E9
lemma q_dq10 (g : ℕ → ℕ) : Dq g 11 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 + g 4 * 10 ^ 4 + g 5 * 10 ^ 5 + g 6 * 10 ^ 6 + g 7 * 10 ^ 7 + g 8 * 10 ^ 8 + g 9 * 10 ^ 9 + g 10 * 10 ^ 10 := rfl
lemma q_vg10 (t : ℕ) (ht : t = 10) (H : E10 t) : aN t = 101001001 := by
  have h0_10 := q_get _ E10L H 10 0 true (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ E10L H 9 0 false (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ E10L H 8 0 false (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ E10L H 7 0 true (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ E10L H 6 0 false (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ E10L H 5 0 false (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ E10L H 4 0 true (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ E10L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ E10L H 2 0 true (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ E10L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ E10L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  have s0 : state t ((0 : ℕ) : ℤ) 0 = true := h0_10 _ (by omega)
  have e0 : gsq t 0 = 1 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = false := h0_8 _ (by omega)
  have e2 : gsq t 2 = 0 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = true := h0_7 _ (by omega)
  have e3 : gsq t 3 = 1 := congrArg Bool.toNat s3
  have s4 : state t ((4 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e4 : gsq t 4 = 0 := congrArg Bool.toNat s4
  have s5 : state t ((5 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e5 : gsq t 5 = 0 := congrArg Bool.toNat s5
  have s6 : state t ((6 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e6 : gsq t 6 = 1 := congrArg Bool.toNat s6
  have s7 : state t ((7 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e7 : gsq t 7 = 0 := congrArg Bool.toNat s7
  have s8 : state t ((8 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e8 : gsq t 8 = 1 := congrArg Bool.toNat s8
  have s9 : state t ((9 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e9 : gsq t 9 = 0 := congrArg Bool.toNat s9
  have s10 : state t ((10 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e10 : gsq t 10 = 0 := congrArg Bool.toNat s10
  have h1 : aN t = Dq (gsq t) 11 := by
    unfold aN
    rw [show t + 1 = 11 by omega]
  rw [h1, q_dq10, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  first | done | norm_num
lemma q_v10 : aN 10 = 101001001 := q_vg10 10 rfl q_E10
lemma q_dq11 (g : ℕ → ℕ) : Dq g 12 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 + g 4 * 10 ^ 4 + g 5 * 10 ^ 5 + g 6 * 10 ^ 6 + g 7 * 10 ^ 7 + g 8 * 10 ^ 8 + g 9 * 10 ^ 9 + g 10 * 10 ^ 10 + g 11 * 10 ^ 11 := rfl
lemma q_vg11 (t : ℕ) (ht : t = 11) (H : E11 t) : aN t = 10001000 := by
  have h0_11 := q_get _ E11L H 11 0 false (by decide) (by decide) rfl 11 0 rfl rfl
  have h0_10 := q_get _ E11L H 10 0 false (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ E11L H 9 0 false (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ E11L H 8 0 true (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ E11L H 7 0 false (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ E11L H 6 0 false (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ E11L H 5 0 false (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ E11L H 4 0 true (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ E11L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ E11L H 2 0 false (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ E11L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ E11L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  have s0 : state t ((0 : ℕ) : ℤ) 0 = false := h0_11 _ (by omega)
  have e0 : gsq t 0 = 0 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_10 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e2 : gsq t 2 = 0 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = true := h0_8 _ (by omega)
  have e3 : gsq t 3 = 1 := congrArg Bool.toNat s3
  have s4 : state t ((4 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e4 : gsq t 4 = 0 := congrArg Bool.toNat s4
  have s5 : state t ((5 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e5 : gsq t 5 = 0 := congrArg Bool.toNat s5
  have s6 : state t ((6 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e6 : gsq t 6 = 0 := congrArg Bool.toNat s6
  have s7 : state t ((7 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e7 : gsq t 7 = 1 := congrArg Bool.toNat s7
  have s8 : state t ((8 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e8 : gsq t 8 = 0 := congrArg Bool.toNat s8
  have s9 : state t ((9 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e9 : gsq t 9 = 0 := congrArg Bool.toNat s9
  have s10 : state t ((10 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e10 : gsq t 10 = 0 := congrArg Bool.toNat s10
  have s11 : state t ((11 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e11 : gsq t 11 = 0 := congrArg Bool.toNat s11
  have h1 : aN t = Dq (gsq t) 12 := by
    unfold aN
    rw [show t + 1 = 12 by omega]
  rw [h1, q_dq11, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
  first | done | norm_num
lemma q_v11 : aN 11 = 10001000 := q_vg11 11 rfl q_E11
lemma q_dq12 (g : ℕ → ℕ) : Dq g 13 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 + g 4 * 10 ^ 4 + g 5 * 10 ^ 5 + g 6 * 10 ^ 6 + g 7 * 10 ^ 7 + g 8 * 10 ^ 8 + g 9 * 10 ^ 9 + g 10 * 10 ^ 10 + g 11 * 10 ^ 11 + g 12 * 10 ^ 12 := rfl
lemma q_vg12 (t : ℕ) (ht : t = 12) (H : E12 t) : aN t = 10010001001 := by
  have h0_12 := q_get _ E12L H 12 0 true (by decide) (by decide) rfl 12 0 rfl rfl
  have h0_11 := q_get _ E12L H 11 0 false (by decide) (by decide) rfl 11 0 rfl rfl
  have h0_10 := q_get _ E12L H 10 0 false (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ E12L H 9 0 true (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ E12L H 8 0 false (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ E12L H 7 0 false (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ E12L H 6 0 false (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ E12L H 5 0 true (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ E12L H 4 0 false (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ E12L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ E12L H 2 0 true (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ E12L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ E12L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  have s0 : state t ((0 : ℕ) : ℤ) 0 = true := h0_12 _ (by omega)
  have e0 : gsq t 0 = 1 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_11 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = false := h0_10 _ (by omega)
  have e2 : gsq t 2 = 0 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = true := h0_9 _ (by omega)
  have e3 : gsq t 3 = 1 := congrArg Bool.toNat s3
  have s4 : state t ((4 : ℕ) : ℤ) 0 = false := h0_8 _ (by omega)
  have e4 : gsq t 4 = 0 := congrArg Bool.toNat s4
  have s5 : state t ((5 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e5 : gsq t 5 = 0 := congrArg Bool.toNat s5
  have s6 : state t ((6 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e6 : gsq t 6 = 0 := congrArg Bool.toNat s6
  have s7 : state t ((7 : ℕ) : ℤ) 0 = true := h0_5 _ (by omega)
  have e7 : gsq t 7 = 1 := congrArg Bool.toNat s7
  have s8 : state t ((8 : ℕ) : ℤ) 0 = false := h0_4 _ (by omega)
  have e8 : gsq t 8 = 0 := congrArg Bool.toNat s8
  have s9 : state t ((9 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e9 : gsq t 9 = 0 := congrArg Bool.toNat s9
  have s10 : state t ((10 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e10 : gsq t 10 = 1 := congrArg Bool.toNat s10
  have s11 : state t ((11 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e11 : gsq t 11 = 0 := congrArg Bool.toNat s11
  have s12 : state t ((12 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e12 : gsq t 12 = 0 := congrArg Bool.toNat s12
  have h1 : aN t = Dq (gsq t) 13 := by
    unfold aN
    rw [show t + 1 = 13 by omega]
  rw [h1, q_dq12, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
  first | done | norm_num
lemma q_v12 : aN 12 = 10010001001 := q_vg12 12 rfl q_E12
lemma q_dq13 (g : ℕ → ℕ) : Dq g 14 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 + g 4 * 10 ^ 4 + g 5 * 10 ^ 5 + g 6 * 10 ^ 6 + g 7 * 10 ^ 7 + g 8 * 10 ^ 8 + g 9 * 10 ^ 9 + g 10 * 10 ^ 10 + g 11 * 10 ^ 11 + g 12 * 10 ^ 12 + g 13 * 10 ^ 13 := rfl
lemma q_vg13 (t : ℕ) (ht : t = 13) (H : E13 t) : aN t = 10101000 := by
  have h0_13 := q_get _ E13L H 13 0 false (by decide) (by decide) rfl 13 0 rfl rfl
  have h0_12 := q_get _ E13L H 12 0 false (by decide) (by decide) rfl 12 0 rfl rfl
  have h0_11 := q_get _ E13L H 11 0 false (by decide) (by decide) rfl 11 0 rfl rfl
  have h0_10 := q_get _ E13L H 10 0 true (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ E13L H 9 0 false (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ E13L H 8 0 true (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ E13L H 7 0 false (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ E13L H 6 0 true (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ E13L H 5 0 false (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ E13L H 4 0 false (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ E13L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ E13L H 2 0 false (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ E13L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ E13L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  have s0 : state t ((0 : ℕ) : ℤ) 0 = false := h0_13 _ (by omega)
  have e0 : gsq t 0 = 0 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_12 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = false := h0_11 _ (by omega)
  have e2 : gsq t 2 = 0 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = true := h0_10 _ (by omega)
  have e3 : gsq t 3 = 1 := congrArg Bool.toNat s3
  have s4 : state t ((4 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e4 : gsq t 4 = 0 := congrArg Bool.toNat s4
  have s5 : state t ((5 : ℕ) : ℤ) 0 = true := h0_8 _ (by omega)
  have e5 : gsq t 5 = 1 := congrArg Bool.toNat s5
  have s6 : state t ((6 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e6 : gsq t 6 = 0 := congrArg Bool.toNat s6
  have s7 : state t ((7 : ℕ) : ℤ) 0 = true := h0_6 _ (by omega)
  have e7 : gsq t 7 = 1 := congrArg Bool.toNat s7
  have s8 : state t ((8 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e8 : gsq t 8 = 0 := congrArg Bool.toNat s8
  have s9 : state t ((9 : ℕ) : ℤ) 0 = false := h0_4 _ (by omega)
  have e9 : gsq t 9 = 0 := congrArg Bool.toNat s9
  have s10 : state t ((10 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e10 : gsq t 10 = 0 := congrArg Bool.toNat s10
  have s11 : state t ((11 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e11 : gsq t 11 = 0 := congrArg Bool.toNat s11
  have s12 : state t ((12 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e12 : gsq t 12 = 0 := congrArg Bool.toNat s12
  have s13 : state t ((13 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e13 : gsq t 13 = 0 := congrArg Bool.toNat s13
  have h1 : aN t = Dq (gsq t) 14 := by
    unfold aN
    rw [show t + 1 = 14 by omega]
  rw [h1, q_dq13, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]
  first | done | norm_num
lemma q_v13 : aN 13 = 10101000 := q_vg13 13 rfl q_E13
lemma q_dq14 (g : ℕ → ℕ) : Dq g 15 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 + g 4 * 10 ^ 4 + g 5 * 10 ^ 5 + g 6 * 10 ^ 6 + g 7 * 10 ^ 7 + g 8 * 10 ^ 8 + g 9 * 10 ^ 9 + g 10 * 10 ^ 10 + g 11 * 10 ^ 11 + g 12 * 10 ^ 12 + g 13 * 10 ^ 13 + g 14 * 10 ^ 14 := rfl
lemma q_vg14 (t : ℕ) (ht : t = 14) (H : E14 t) : aN t = 1010010101001 := by
  have h0_14 := q_get _ E14L H 14 0 true (by decide) (by decide) rfl 14 0 rfl rfl
  have h0_13 := q_get _ E14L H 13 0 false (by decide) (by decide) rfl 13 0 rfl rfl
  have h0_12 := q_get _ E14L H 12 0 false (by decide) (by decide) rfl 12 0 rfl rfl
  have h0_11 := q_get _ E14L H 11 0 true (by decide) (by decide) rfl 11 0 rfl rfl
  have h0_10 := q_get _ E14L H 10 0 false (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ E14L H 9 0 true (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ E14L H 8 0 false (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ E14L H 7 0 true (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ E14L H 6 0 false (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ E14L H 5 0 false (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ E14L H 4 0 true (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ E14L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ E14L H 2 0 true (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ E14L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ E14L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  have s0 : state t ((0 : ℕ) : ℤ) 0 = true := h0_14 _ (by omega)
  have e0 : gsq t 0 = 1 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_13 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = false := h0_12 _ (by omega)
  have e2 : gsq t 2 = 0 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = true := h0_11 _ (by omega)
  have e3 : gsq t 3 = 1 := congrArg Bool.toNat s3
  have s4 : state t ((4 : ℕ) : ℤ) 0 = false := h0_10 _ (by omega)
  have e4 : gsq t 4 = 0 := congrArg Bool.toNat s4
  have s5 : state t ((5 : ℕ) : ℤ) 0 = true := h0_9 _ (by omega)
  have e5 : gsq t 5 = 1 := congrArg Bool.toNat s5
  have s6 : state t ((6 : ℕ) : ℤ) 0 = false := h0_8 _ (by omega)
  have e6 : gsq t 6 = 0 := congrArg Bool.toNat s6
  have s7 : state t ((7 : ℕ) : ℤ) 0 = true := h0_7 _ (by omega)
  have e7 : gsq t 7 = 1 := congrArg Bool.toNat s7
  have s8 : state t ((8 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e8 : gsq t 8 = 0 := congrArg Bool.toNat s8
  have s9 : state t ((9 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e9 : gsq t 9 = 0 := congrArg Bool.toNat s9
  have s10 : state t ((10 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e10 : gsq t 10 = 1 := congrArg Bool.toNat s10
  have s11 : state t ((11 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e11 : gsq t 11 = 0 := congrArg Bool.toNat s11
  have s12 : state t ((12 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e12 : gsq t 12 = 1 := congrArg Bool.toNat s12
  have s13 : state t ((13 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e13 : gsq t 13 = 0 := congrArg Bool.toNat s13
  have s14 : state t ((14 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e14 : gsq t 14 = 0 := congrArg Bool.toNat s14
  have h1 : aN t = Dq (gsq t) 15 := by
    unfold aN
    rw [show t + 1 = 15 by omega]
  rw [h1, q_dq14, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
  first | done | norm_num
lemma q_v14 : aN 14 = 1010010101001 := q_vg14 14 rfl q_E14
lemma q_dq15 (g : ℕ → ℕ) : Dq g 16 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 + g 4 * 10 ^ 4 + g 5 * 10 ^ 5 + g 6 * 10 ^ 6 + g 7 * 10 ^ 7 + g 8 * 10 ^ 8 + g 9 * 10 ^ 9 + g 10 * 10 ^ 10 + g 11 * 10 ^ 11 + g 12 * 10 ^ 12 + g 13 * 10 ^ 13 + g 14 * 10 ^ 14 + g 15 * 10 ^ 15 := rfl
lemma q_vg15 (t : ℕ) (ht : t = 15) (H : E15 t) : aN t = 100010101000 := by
  have h0_15 := q_get _ E15L H 15 0 false (by decide) (by decide) rfl 15 0 rfl rfl
  have h0_14 := q_get _ E15L H 14 0 false (by decide) (by decide) rfl 14 0 rfl rfl
  have h0_13 := q_get _ E15L H 13 0 false (by decide) (by decide) rfl 13 0 rfl rfl
  have h0_12 := q_get _ E15L H 12 0 true (by decide) (by decide) rfl 12 0 rfl rfl
  have h0_11 := q_get _ E15L H 11 0 false (by decide) (by decide) rfl 11 0 rfl rfl
  have h0_10 := q_get _ E15L H 10 0 true (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ E15L H 9 0 false (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ E15L H 8 0 true (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ E15L H 7 0 false (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ E15L H 6 0 false (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ E15L H 5 0 false (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ E15L H 4 0 true (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ E15L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ E15L H 2 0 false (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ E15L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ E15L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  have s0 : state t ((0 : ℕ) : ℤ) 0 = false := h0_15 _ (by omega)
  have e0 : gsq t 0 = 0 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_14 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = false := h0_13 _ (by omega)
  have e2 : gsq t 2 = 0 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = true := h0_12 _ (by omega)
  have e3 : gsq t 3 = 1 := congrArg Bool.toNat s3
  have s4 : state t ((4 : ℕ) : ℤ) 0 = false := h0_11 _ (by omega)
  have e4 : gsq t 4 = 0 := congrArg Bool.toNat s4
  have s5 : state t ((5 : ℕ) : ℤ) 0 = true := h0_10 _ (by omega)
  have e5 : gsq t 5 = 1 := congrArg Bool.toNat s5
  have s6 : state t ((6 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e6 : gsq t 6 = 0 := congrArg Bool.toNat s6
  have s7 : state t ((7 : ℕ) : ℤ) 0 = true := h0_8 _ (by omega)
  have e7 : gsq t 7 = 1 := congrArg Bool.toNat s7
  have s8 : state t ((8 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e8 : gsq t 8 = 0 := congrArg Bool.toNat s8
  have s9 : state t ((9 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e9 : gsq t 9 = 0 := congrArg Bool.toNat s9
  have s10 : state t ((10 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e10 : gsq t 10 = 0 := congrArg Bool.toNat s10
  have s11 : state t ((11 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e11 : gsq t 11 = 1 := congrArg Bool.toNat s11
  have s12 : state t ((12 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e12 : gsq t 12 = 0 := congrArg Bool.toNat s12
  have s13 : state t ((13 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e13 : gsq t 13 = 0 := congrArg Bool.toNat s13
  have s14 : state t ((14 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e14 : gsq t 14 = 0 := congrArg Bool.toNat s14
  have s15 : state t ((15 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e15 : gsq t 15 = 0 := congrArg Bool.toNat s15
  have h1 : aN t = Dq (gsq t) 16 := by
    unfold aN
    rw [show t + 1 = 16 by omega]
  rw [h1, q_dq15, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15]
  first | done | norm_num
lemma q_v15 : aN 15 = 100010101000 := q_vg15 15 rfl q_E15
lemma q_dq16 (g : ℕ → ℕ) : Dq g 17 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 + g 4 * 10 ^ 4 + g 5 * 10 ^ 5 + g 6 * 10 ^ 6 + g 7 * 10 ^ 7 + g 8 * 10 ^ 8 + g 9 * 10 ^ 9 + g 10 * 10 ^ 10 + g 11 * 10 ^ 11 + g 12 * 10 ^ 12 + g 13 * 10 ^ 13 + g 14 * 10 ^ 14 + g 15 * 10 ^ 15 + g 16 * 10 ^ 16 := rfl
lemma q_vg16 (t : ℕ) (ht : t = 16) (H : E16 t) : aN t = 100100010101001 := by
  have h0_16 := q_get _ E16L H 16 0 true (by decide) (by decide) rfl 16 0 rfl rfl
  have h0_15 := q_get _ E16L H 15 0 false (by decide) (by decide) rfl 15 0 rfl rfl
  have h0_14 := q_get _ E16L H 14 0 false (by decide) (by decide) rfl 14 0 rfl rfl
  have h0_13 := q_get _ E16L H 13 0 true (by decide) (by decide) rfl 13 0 rfl rfl
  have h0_12 := q_get _ E16L H 12 0 false (by decide) (by decide) rfl 12 0 rfl rfl
  have h0_11 := q_get _ E16L H 11 0 true (by decide) (by decide) rfl 11 0 rfl rfl
  have h0_10 := q_get _ E16L H 10 0 false (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ E16L H 9 0 true (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ E16L H 8 0 false (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ E16L H 7 0 false (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ E16L H 6 0 false (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ E16L H 5 0 true (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ E16L H 4 0 false (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ E16L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ E16L H 2 0 true (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ E16L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ E16L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  have s0 : state t ((0 : ℕ) : ℤ) 0 = true := h0_16 _ (by omega)
  have e0 : gsq t 0 = 1 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_15 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = false := h0_14 _ (by omega)
  have e2 : gsq t 2 = 0 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = true := h0_13 _ (by omega)
  have e3 : gsq t 3 = 1 := congrArg Bool.toNat s3
  have s4 : state t ((4 : ℕ) : ℤ) 0 = false := h0_12 _ (by omega)
  have e4 : gsq t 4 = 0 := congrArg Bool.toNat s4
  have s5 : state t ((5 : ℕ) : ℤ) 0 = true := h0_11 _ (by omega)
  have e5 : gsq t 5 = 1 := congrArg Bool.toNat s5
  have s6 : state t ((6 : ℕ) : ℤ) 0 = false := h0_10 _ (by omega)
  have e6 : gsq t 6 = 0 := congrArg Bool.toNat s6
  have s7 : state t ((7 : ℕ) : ℤ) 0 = true := h0_9 _ (by omega)
  have e7 : gsq t 7 = 1 := congrArg Bool.toNat s7
  have s8 : state t ((8 : ℕ) : ℤ) 0 = false := h0_8 _ (by omega)
  have e8 : gsq t 8 = 0 := congrArg Bool.toNat s8
  have s9 : state t ((9 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e9 : gsq t 9 = 0 := congrArg Bool.toNat s9
  have s10 : state t ((10 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e10 : gsq t 10 = 0 := congrArg Bool.toNat s10
  have s11 : state t ((11 : ℕ) : ℤ) 0 = true := h0_5 _ (by omega)
  have e11 : gsq t 11 = 1 := congrArg Bool.toNat s11
  have s12 : state t ((12 : ℕ) : ℤ) 0 = false := h0_4 _ (by omega)
  have e12 : gsq t 12 = 0 := congrArg Bool.toNat s12
  have s13 : state t ((13 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e13 : gsq t 13 = 0 := congrArg Bool.toNat s13
  have s14 : state t ((14 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e14 : gsq t 14 = 1 := congrArg Bool.toNat s14
  have s15 : state t ((15 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e15 : gsq t 15 = 0 := congrArg Bool.toNat s15
  have s16 : state t ((16 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e16 : gsq t 16 = 0 := congrArg Bool.toNat s16
  have h1 : aN t = Dq (gsq t) 17 := by
    unfold aN
    rw [show t + 1 = 17 by omega]
  rw [h1, q_dq16, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16]
  first | done | norm_num
lemma q_v16 : aN 16 = 100100010101001 := q_vg16 16 rfl q_E16
lemma q_dq17 (g : ℕ → ℕ) : Dq g 18 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 + g 4 * 10 ^ 4 + g 5 * 10 ^ 5 + g 6 * 10 ^ 6 + g 7 * 10 ^ 7 + g 8 * 10 ^ 8 + g 9 * 10 ^ 9 + g 10 * 10 ^ 10 + g 11 * 10 ^ 11 + g 12 * 10 ^ 12 + g 13 * 10 ^ 13 + g 14 * 10 ^ 14 + g 15 * 10 ^ 15 + g 16 * 10 ^ 16 + g 17 * 10 ^ 17 := rfl
lemma q_vg17 (t : ℕ) (ht : t = 17) (H : E17 t) : aN t = 101010101000 := by
  have h0_17 := q_get _ E17L H 17 0 false (by decide) (by decide) rfl 17 0 rfl rfl
  have h0_16 := q_get _ E17L H 16 0 false (by decide) (by decide) rfl 16 0 rfl rfl
  have h0_15 := q_get _ E17L H 15 0 false (by decide) (by decide) rfl 15 0 rfl rfl
  have h0_14 := q_get _ E17L H 14 0 true (by decide) (by decide) rfl 14 0 rfl rfl
  have h0_13 := q_get _ E17L H 13 0 false (by decide) (by decide) rfl 13 0 rfl rfl
  have h0_12 := q_get _ E17L H 12 0 true (by decide) (by decide) rfl 12 0 rfl rfl
  have h0_11 := q_get _ E17L H 11 0 false (by decide) (by decide) rfl 11 0 rfl rfl
  have h0_10 := q_get _ E17L H 10 0 true (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ E17L H 9 0 false (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ E17L H 8 0 true (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ E17L H 7 0 false (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ E17L H 6 0 true (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ E17L H 5 0 false (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ E17L H 4 0 false (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ E17L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ E17L H 2 0 false (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ E17L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ E17L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  have s0 : state t ((0 : ℕ) : ℤ) 0 = false := h0_17 _ (by omega)
  have e0 : gsq t 0 = 0 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_16 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = false := h0_15 _ (by omega)
  have e2 : gsq t 2 = 0 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = true := h0_14 _ (by omega)
  have e3 : gsq t 3 = 1 := congrArg Bool.toNat s3
  have s4 : state t ((4 : ℕ) : ℤ) 0 = false := h0_13 _ (by omega)
  have e4 : gsq t 4 = 0 := congrArg Bool.toNat s4
  have s5 : state t ((5 : ℕ) : ℤ) 0 = true := h0_12 _ (by omega)
  have e5 : gsq t 5 = 1 := congrArg Bool.toNat s5
  have s6 : state t ((6 : ℕ) : ℤ) 0 = false := h0_11 _ (by omega)
  have e6 : gsq t 6 = 0 := congrArg Bool.toNat s6
  have s7 : state t ((7 : ℕ) : ℤ) 0 = true := h0_10 _ (by omega)
  have e7 : gsq t 7 = 1 := congrArg Bool.toNat s7
  have s8 : state t ((8 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e8 : gsq t 8 = 0 := congrArg Bool.toNat s8
  have s9 : state t ((9 : ℕ) : ℤ) 0 = true := h0_8 _ (by omega)
  have e9 : gsq t 9 = 1 := congrArg Bool.toNat s9
  have s10 : state t ((10 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e10 : gsq t 10 = 0 := congrArg Bool.toNat s10
  have s11 : state t ((11 : ℕ) : ℤ) 0 = true := h0_6 _ (by omega)
  have e11 : gsq t 11 = 1 := congrArg Bool.toNat s11
  have s12 : state t ((12 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e12 : gsq t 12 = 0 := congrArg Bool.toNat s12
  have s13 : state t ((13 : ℕ) : ℤ) 0 = false := h0_4 _ (by omega)
  have e13 : gsq t 13 = 0 := congrArg Bool.toNat s13
  have s14 : state t ((14 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e14 : gsq t 14 = 0 := congrArg Bool.toNat s14
  have s15 : state t ((15 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e15 : gsq t 15 = 0 := congrArg Bool.toNat s15
  have s16 : state t ((16 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e16 : gsq t 16 = 0 := congrArg Bool.toNat s16
  have s17 : state t ((17 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e17 : gsq t 17 = 0 := congrArg Bool.toNat s17
  have h1 : aN t = Dq (gsq t) 18 := by
    unfold aN
    rw [show t + 1 = 18 by omega]
  rw [h1, q_dq17, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17]
  first | done | norm_num
lemma q_v17 : aN 17 = 101010101000 := q_vg17 17 rfl q_E17
lemma q_dq18 (g : ℕ → ℕ) : Dq g 19 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 + g 4 * 10 ^ 4 + g 5 * 10 ^ 5 + g 6 * 10 ^ 6 + g 7 * 10 ^ 7 + g 8 * 10 ^ 8 + g 9 * 10 ^ 9 + g 10 * 10 ^ 10 + g 11 * 10 ^ 11 + g 12 * 10 ^ 12 + g 13 * 10 ^ 13 + g 14 * 10 ^ 14 + g 15 * 10 ^ 15 + g 16 * 10 ^ 16 + g 17 * 10 ^ 17 + g 18 * 10 ^ 18 := rfl
lemma q_vg18 (t : ℕ) (ht : t = 18) (H : E18 t) : aN t = 10100100010101001 := by
  have h0_18 := q_get _ E18L H 18 0 true (by decide) (by decide) rfl 18 0 rfl rfl
  have h0_17 := q_get _ E18L H 17 0 false (by decide) (by decide) rfl 17 0 rfl rfl
  have h0_16 := q_get _ E18L H 16 0 false (by decide) (by decide) rfl 16 0 rfl rfl
  have h0_15 := q_get _ E18L H 15 0 true (by decide) (by decide) rfl 15 0 rfl rfl
  have h0_14 := q_get _ E18L H 14 0 false (by decide) (by decide) rfl 14 0 rfl rfl
  have h0_13 := q_get _ E18L H 13 0 true (by decide) (by decide) rfl 13 0 rfl rfl
  have h0_12 := q_get _ E18L H 12 0 false (by decide) (by decide) rfl 12 0 rfl rfl
  have h0_11 := q_get _ E18L H 11 0 true (by decide) (by decide) rfl 11 0 rfl rfl
  have h0_10 := q_get _ E18L H 10 0 false (by decide) (by decide) rfl 10 0 rfl rfl
  have h0_9 := q_get _ E18L H 9 0 false (by decide) (by decide) rfl 9 0 rfl rfl
  have h0_8 := q_get _ E18L H 8 0 false (by decide) (by decide) rfl 8 0 rfl rfl
  have h0_7 := q_get _ E18L H 7 0 true (by decide) (by decide) rfl 7 0 rfl rfl
  have h0_6 := q_get _ E18L H 6 0 false (by decide) (by decide) rfl 6 0 rfl rfl
  have h0_5 := q_get _ E18L H 5 0 false (by decide) (by decide) rfl 5 0 rfl rfl
  have h0_4 := q_get _ E18L H 4 0 true (by decide) (by decide) rfl 4 0 rfl rfl
  have h0_3 := q_get _ E18L H 3 0 false (by decide) (by decide) rfl 3 0 rfl rfl
  have h0_2 := q_get _ E18L H 2 0 true (by decide) (by decide) rfl 2 0 rfl rfl
  have h0_1 := q_get _ E18L H 1 0 false (by decide) (by decide) rfl 1 0 rfl rfl
  have h0_0 := q_get _ E18L H 0 0 false (by decide) (by decide) rfl 0 0 rfl rfl
  have s0 : state t ((0 : ℕ) : ℤ) 0 = true := h0_18 _ (by omega)
  have e0 : gsq t 0 = 1 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_17 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = false := h0_16 _ (by omega)
  have e2 : gsq t 2 = 0 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = true := h0_15 _ (by omega)
  have e3 : gsq t 3 = 1 := congrArg Bool.toNat s3
  have s4 : state t ((4 : ℕ) : ℤ) 0 = false := h0_14 _ (by omega)
  have e4 : gsq t 4 = 0 := congrArg Bool.toNat s4
  have s5 : state t ((5 : ℕ) : ℤ) 0 = true := h0_13 _ (by omega)
  have e5 : gsq t 5 = 1 := congrArg Bool.toNat s5
  have s6 : state t ((6 : ℕ) : ℤ) 0 = false := h0_12 _ (by omega)
  have e6 : gsq t 6 = 0 := congrArg Bool.toNat s6
  have s7 : state t ((7 : ℕ) : ℤ) 0 = true := h0_11 _ (by omega)
  have e7 : gsq t 7 = 1 := congrArg Bool.toNat s7
  have s8 : state t ((8 : ℕ) : ℤ) 0 = false := h0_10 _ (by omega)
  have e8 : gsq t 8 = 0 := congrArg Bool.toNat s8
  have s9 : state t ((9 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e9 : gsq t 9 = 0 := congrArg Bool.toNat s9
  have s10 : state t ((10 : ℕ) : ℤ) 0 = false := h0_8 _ (by omega)
  have e10 : gsq t 10 = 0 := congrArg Bool.toNat s10
  have s11 : state t ((11 : ℕ) : ℤ) 0 = true := h0_7 _ (by omega)
  have e11 : gsq t 11 = 1 := congrArg Bool.toNat s11
  have s12 : state t ((12 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e12 : gsq t 12 = 0 := congrArg Bool.toNat s12
  have s13 : state t ((13 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e13 : gsq t 13 = 0 := congrArg Bool.toNat s13
  have s14 : state t ((14 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e14 : gsq t 14 = 1 := congrArg Bool.toNat s14
  have s15 : state t ((15 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e15 : gsq t 15 = 0 := congrArg Bool.toNat s15
  have s16 : state t ((16 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e16 : gsq t 16 = 1 := congrArg Bool.toNat s16
  have s17 : state t ((17 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e17 : gsq t 17 = 0 := congrArg Bool.toNat s17
  have s18 : state t ((18 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e18 : gsq t 18 = 0 := congrArg Bool.toNat s18
  have h1 : aN t = Dq (gsq t) 19 := by
    unfold aN
    rw [show t + 1 = 19 by omega]
  rw [h1, q_dq18, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18]
  first | done | norm_num
lemma q_v18 : aN 18 = 10100100010101001 := q_vg18 18 rfl q_E18
lemma q_v19 : aN 19 = 1000101010101000 := by
  have h : aN 19 = Dq pcO 5 + 10001010101 * 10 ^ 5 := q_R3 5 (by norm_num) (by norm_num)
  have hd : Dq pcO 5 = 1000 := by norm_num [Dq, pcO]
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_v20 : aN 20 = 1001000100010101001 := by
  have h : aN 20 = Dq pcE 6 + 1001000100010 * 10 ^ 6 := q_R4 6 (by norm_num) (by norm_num)
  have hd : Dq pcE 6 = 101001 := by norm_num [Dq, pcE]
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_v21 : aN 21 = 1010101010101000 := by
  have h : aN 21 = Dq pcO 7 + 101010101 * 10 ^ 7 := q_R5 7 (by norm_num) (by norm_num)
  have hd : Dq pcO 7 = 101000 := by norm_num [Dq, pcO]
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_v22 : aN 22 = 101001010100010101001 := by
  have h : aN 22 = Dq pcE 8 + 1010010101000 * 10 ^ 8 := q_R6 8 (by norm_num) (by norm_num)
  have hd : Dq pcE 8 = 10101001 := by norm_num [Dq, pcE]
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_v23 : aN 23 = 10001010101010101000 := by
  have h : aN 23 = Dq pcO 9 + 10001010101 * 10 ^ 9 := q_R7 9 (by norm_num) (by norm_num)
  have hd : Dq pcO 9 = 10101000 := by norm_num [Dq, pcO]
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_v24 : aN 24 = 10010001010100010101001 := by
  have h : aN 24 = Dq pcE 10 + 1001000101010 * 10 ^ 10 := q_R8 10 (by norm_num) (by norm_num)
  have hd : Dq pcE 10 = 10101001 := by norm_num [Dq, pcE]
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_v25 : aN 25 = 10101010101010101000 := by
  have h : aN 25 = Dq pcO 11 + 101010101 * 10 ^ 11 := q_R9 11 (by norm_num) (by norm_num)
  have hd : Dq pcO 11 = 1010101000 := by norm_num [Dq, pcO]
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_v26 : aN 26 = 1010010001010100010101001 := by
  have h : aN 26 = Dq pcE 12 + 1010010001010 * 10 ^ 12 := q_R10 12 (by norm_num) (by norm_num)
  have hd : Dq pcE 12 = 100010101001 := by norm_num [Dq, pcE]
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_v27 : aN 27 = 100010101010101010101000 := by
  have h : aN 27 = Dq pcO 13 + 10001010101 * 10 ^ 13 := q_R11 13 (by norm_num) (by norm_num)
  have hd : Dq pcO 13 = 101010101000 := by norm_num [Dq, pcO]
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_v28 : aN 28 = 100100010001010100010101001 := by
  have h : aN 28 = Dq pcE 14 + 1001000100010 * 10 ^ 14 := q_R12 14 (by norm_num) (by norm_num)
  have hd : Dq pcE 14 = 10100010101001 := by norm_num [Dq, pcE]
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_z0 : a 0 = 1 := by
  rw [q_a_eq, q_v0]
  norm_num
lemma q_z1 : a 1 = 0 := by
  rw [q_a_eq, q_v1]
  norm_num
lemma q_z2 : a 2 = 1 := by
  rw [q_a_eq, q_v2]
  norm_num
lemma q_z3 : a 3 = 0 := by
  rw [q_a_eq, q_v3]
  norm_num
lemma q_z4 : a 4 = 101 := by
  rw [q_a_eq, q_v4]
  norm_num
lemma q_z5 : a 5 = 0 := by
  rw [q_a_eq, q_v5]
  norm_num
lemma q_z6 : a 6 = 10101 := by
  rw [q_a_eq, q_v6]
  norm_num
lemma q_z7 : a 7 = 1000 := by
  rw [q_a_eq, q_v7]
  norm_num
lemma q_z8 : a 8 = 1001001 := by
  rw [q_a_eq, q_v8]
  norm_num
lemma q_z9 : a 9 = 1000 := by
  rw [q_a_eq, q_v9]
  norm_num
lemma q_z10 : a 10 = 101001001 := by
  rw [q_a_eq, q_v10]
  norm_num
lemma q_z11 : a 11 = 10001000 := by
  rw [q_a_eq, q_v11]
  norm_num
lemma q_z12 : a 12 = 10010001001 := by
  rw [q_a_eq, q_v12]
  norm_num
lemma q_z13 : a 13 = 10101000 := by
  rw [q_a_eq, q_v13]
  norm_num
lemma q_z14 : a 14 = 1010010101001 := by
  rw [q_a_eq, q_v14]
  norm_num
lemma q_z15 : a 15 = 100010101000 := by
  rw [q_a_eq, q_v15]
  norm_num
lemma q_z16 : a 16 = 100100010101001 := by
  rw [q_a_eq, q_v16]
  norm_num
lemma q_z17 : a 17 = 101010101000 := by
  rw [q_a_eq, q_v17]
  norm_num
lemma q_z18 : a 18 = 10100100010101001 := by
  rw [q_a_eq, q_v18]
  norm_num
lemma q_z19 : a 19 = 1000101010101000 := by
  rw [q_a_eq, q_v19]
  norm_num
lemma q_z20 : a 20 = 1001000100010101001 := by
  rw [q_a_eq, q_v20]
  norm_num
lemma q_z21 : a 21 = 1010101010101000 := by
  rw [q_a_eq, q_v21]
  norm_num
lemma q_z22 : a 22 = 101001010100010101001 := by
  rw [q_a_eq, q_v22]
  norm_num
lemma q_z23 : a 23 = 10001010101010101000 := by
  rw [q_a_eq, q_v23]
  norm_num
lemma q_z24 : a 24 = 10010001010100010101001 := by
  rw [q_a_eq, q_v24]
  norm_num
lemma q_z25 : a 25 = 10101010101010101000 := by
  rw [q_a_eq, q_v25]
  norm_num
lemma q_z26 : a 26 = 1010010001010100010101001 := by
  rw [q_a_eq, q_v26]
  norm_num
lemma q_z27 : a 27 = 100010101010101010101000 := by
  rw [q_a_eq, q_v27]
  norm_num
lemma q_z28 : a 28 = 100100010001010100010101001 := by
  rw [q_a_eq, q_v28]
  norm_num

/-- The recurrence, from index 29 on. -/
lemma q_recg (k : ℕ) : a (k + 29) = a (k + 27) + 100000000 * a (k + 21) - 100000000 * a (k + 19) := by
  rw [q_a_eq, q_a_eq, q_a_eq, q_a_eq]
  obtain ⟨c, h⟩ : ∃ c, (k + 5 + 14) % 16 = c := ⟨_, rfl⟩
  have hc : c < 16 := by omega
  interval_cases c
  · have h1 : aN (k + 21) + 1001000101010 * 10 ^ (k + 5) = aN (k + 19) + 101001000101010 * 10 ^ (k + 5) :=
      q_T0 (k + 5) (by omega) h
    have h2 : aN (k + 29) + 1001000101010 * 10 ^ (k + 5 + 8) = aN (k + 27) + 101001000101010 * 10 ^ (k + 5 + 8) :=
      q_T8 (k + 5 + 8) (by omega) (by omega)
    rw [show (10 : ℕ) ^ (k + 5 + 8) = 100000000 * 10 ^ (k + 5) by ring] at h2
    generalize (10 : ℕ) ^ (k + 5) = Pw at h1 h2
    omega
  · have h1 : aN (k + 21) + 101010101 * 10 ^ (k + 5) = aN (k + 19) + 1000101010101 * 10 ^ (k + 5) :=
      q_T1 (k + 5) (by omega) h
    have h2 : aN (k + 29) + 101010101 * 10 ^ (k + 5 + 8) = aN (k + 27) + 1000101010101 * 10 ^ (k + 5 + 8) :=
      q_T9 (k + 5 + 8) (by omega) (by omega)
    rw [show (10 : ℕ) ^ (k + 5 + 8) = 100000000 * 10 ^ (k + 5) by ring] at h2
    generalize (10 : ℕ) ^ (k + 5) = Pw at h1 h2
    omega
  · have h1 : aN (k + 21) + 1010010001010 * 10 ^ (k + 5) = aN (k + 19) + 100100010001010 * 10 ^ (k + 5) :=
      q_T2 (k + 5) (by omega) h
    have h2 : aN (k + 29) + 1010010001010 * 10 ^ (k + 5 + 8) = aN (k + 27) + 100100010001010 * 10 ^ (k + 5 + 8) :=
      q_T10 (k + 5 + 8) (by omega) (by omega)
    rw [show (10 : ℕ) ^ (k + 5 + 8) = 100000000 * 10 ^ (k + 5) by ring] at h2
    generalize (10 : ℕ) ^ (k + 5) = Pw at h1 h2
    omega
  · have h1 : aN (k + 21) + 10001010101 * 10 ^ (k + 5) = aN (k + 19) + 10101010101 * 10 ^ (k + 5) :=
      q_T3 (k + 5) (by omega) h
    have h2 : aN (k + 29) + 10001010101 * 10 ^ (k + 5 + 8) = aN (k + 27) + 10101010101 * 10 ^ (k + 5 + 8) :=
      q_T11 (k + 5 + 8) (by omega) (by omega)
    rw [show (10 : ℕ) ^ (k + 5 + 8) = 100000000 * 10 ^ (k + 5) by ring] at h2
    generalize (10 : ℕ) ^ (k + 5) = Pw at h1 h2
    omega
  · have h1 : aN (k + 21) + 1001000100010 * 10 ^ (k + 5) = aN (k + 19) + 101001010100010 * 10 ^ (k + 5) :=
      q_T4 (k + 5) (by omega) h
    have h2 : aN (k + 29) + 1001000100010 * 10 ^ (k + 5 + 8) = aN (k + 27) + 101001010100010 * 10 ^ (k + 5 + 8) :=
      q_T12 (k + 5 + 8) (by omega) (by omega)
    rw [show (10 : ℕ) ^ (k + 5 + 8) = 100000000 * 10 ^ (k + 5) by ring] at h2
    generalize (10 : ℕ) ^ (k + 5) = Pw at h1 h2
    omega
  · have h1 : aN (k + 21) + 101010101 * 10 ^ (k + 5) = aN (k + 19) + 1000101010101 * 10 ^ (k + 5) :=
      q_T5 (k + 5) (by omega) h
    have h2 : aN (k + 29) + 101010101 * 10 ^ (k + 5 + 8) = aN (k + 27) + 1000101010101 * 10 ^ (k + 5 + 8) :=
      q_T13 (k + 5 + 8) (by omega) (by omega)
    rw [show (10 : ℕ) ^ (k + 5 + 8) = 100000000 * 10 ^ (k + 5) by ring] at h2
    generalize (10 : ℕ) ^ (k + 5) = Pw at h1 h2
    omega
  · have h1 : aN (k + 21) + 1010010101000 * 10 ^ (k + 5) = aN (k + 19) + 100100010101000 * 10 ^ (k + 5) :=
      q_T6 (k + 5) (by omega) h
    have h2 : aN (k + 29) + 1010010101000 * 10 ^ (k + 5 + 8) = aN (k + 27) + 100100010101000 * 10 ^ (k + 5 + 8) :=
      q_T14 (k + 5 + 8) (by omega) (by omega)
    rw [show (10 : ℕ) ^ (k + 5 + 8) = 100000000 * 10 ^ (k + 5) by ring] at h2
    generalize (10 : ℕ) ^ (k + 5) = Pw at h1 h2
    omega
  · have h1 : aN (k + 21) + 10001010101 * 10 ^ (k + 5) = aN (k + 19) + 10101010101 * 10 ^ (k + 5) :=
      q_T7 (k + 5) (by omega) h
    have h2 : aN (k + 29) + 10001010101 * 10 ^ (k + 5 + 8) = aN (k + 27) + 10101010101 * 10 ^ (k + 5 + 8) :=
      q_T15 (k + 5 + 8) (by omega) (by omega)
    rw [show (10 : ℕ) ^ (k + 5 + 8) = 100000000 * 10 ^ (k + 5) by ring] at h2
    generalize (10 : ℕ) ^ (k + 5) = Pw at h1 h2
    omega
  · have h1 : aN (k + 21) + 1001000101010 * 10 ^ (k + 5) = aN (k + 19) + 101001000101010 * 10 ^ (k + 5) :=
      q_T8 (k + 5) (by omega) h
    have h2 : aN (k + 29) + 1001000101010 * 10 ^ (k + 5 + 8) = aN (k + 27) + 101001000101010 * 10 ^ (k + 5 + 8) :=
      q_T0 (k + 5 + 8) (by omega) (by omega)
    rw [show (10 : ℕ) ^ (k + 5 + 8) = 100000000 * 10 ^ (k + 5) by ring] at h2
    generalize (10 : ℕ) ^ (k + 5) = Pw at h1 h2
    omega
  · have h1 : aN (k + 21) + 101010101 * 10 ^ (k + 5) = aN (k + 19) + 1000101010101 * 10 ^ (k + 5) :=
      q_T9 (k + 5) (by omega) h
    have h2 : aN (k + 29) + 101010101 * 10 ^ (k + 5 + 8) = aN (k + 27) + 1000101010101 * 10 ^ (k + 5 + 8) :=
      q_T1 (k + 5 + 8) (by omega) (by omega)
    rw [show (10 : ℕ) ^ (k + 5 + 8) = 100000000 * 10 ^ (k + 5) by ring] at h2
    generalize (10 : ℕ) ^ (k + 5) = Pw at h1 h2
    omega
  · have h1 : aN (k + 21) + 1010010001010 * 10 ^ (k + 5) = aN (k + 19) + 100100010001010 * 10 ^ (k + 5) :=
      q_T10 (k + 5) (by omega) h
    have h2 : aN (k + 29) + 1010010001010 * 10 ^ (k + 5 + 8) = aN (k + 27) + 100100010001010 * 10 ^ (k + 5 + 8) :=
      q_T2 (k + 5 + 8) (by omega) (by omega)
    rw [show (10 : ℕ) ^ (k + 5 + 8) = 100000000 * 10 ^ (k + 5) by ring] at h2
    generalize (10 : ℕ) ^ (k + 5) = Pw at h1 h2
    omega
  · have h1 : aN (k + 21) + 10001010101 * 10 ^ (k + 5) = aN (k + 19) + 10101010101 * 10 ^ (k + 5) :=
      q_T11 (k + 5) (by omega) h
    have h2 : aN (k + 29) + 10001010101 * 10 ^ (k + 5 + 8) = aN (k + 27) + 10101010101 * 10 ^ (k + 5 + 8) :=
      q_T3 (k + 5 + 8) (by omega) (by omega)
    rw [show (10 : ℕ) ^ (k + 5 + 8) = 100000000 * 10 ^ (k + 5) by ring] at h2
    generalize (10 : ℕ) ^ (k + 5) = Pw at h1 h2
    omega
  · have h1 : aN (k + 21) + 1001000100010 * 10 ^ (k + 5) = aN (k + 19) + 101001010100010 * 10 ^ (k + 5) :=
      q_T12 (k + 5) (by omega) h
    have h2 : aN (k + 29) + 1001000100010 * 10 ^ (k + 5 + 8) = aN (k + 27) + 101001010100010 * 10 ^ (k + 5 + 8) :=
      q_T4 (k + 5 + 8) (by omega) (by omega)
    rw [show (10 : ℕ) ^ (k + 5 + 8) = 100000000 * 10 ^ (k + 5) by ring] at h2
    generalize (10 : ℕ) ^ (k + 5) = Pw at h1 h2
    omega
  · have h1 : aN (k + 21) + 101010101 * 10 ^ (k + 5) = aN (k + 19) + 1000101010101 * 10 ^ (k + 5) :=
      q_T13 (k + 5) (by omega) h
    have h2 : aN (k + 29) + 101010101 * 10 ^ (k + 5 + 8) = aN (k + 27) + 1000101010101 * 10 ^ (k + 5 + 8) :=
      q_T5 (k + 5 + 8) (by omega) (by omega)
    rw [show (10 : ℕ) ^ (k + 5 + 8) = 100000000 * 10 ^ (k + 5) by ring] at h2
    generalize (10 : ℕ) ^ (k + 5) = Pw at h1 h2
    omega
  · have h1 : aN (k + 21) + 1010010101000 * 10 ^ (k + 5) = aN (k + 19) + 100100010101000 * 10 ^ (k + 5) :=
      q_T14 (k + 5) (by omega) h
    have h2 : aN (k + 29) + 1010010101000 * 10 ^ (k + 5 + 8) = aN (k + 27) + 100100010101000 * 10 ^ (k + 5 + 8) :=
      q_T6 (k + 5 + 8) (by omega) (by omega)
    rw [show (10 : ℕ) ^ (k + 5 + 8) = 100000000 * 10 ^ (k + 5) by ring] at h2
    generalize (10 : ℕ) ^ (k + 5) = Pw at h1 h2
    omega
  · have h1 : aN (k + 21) + 10001010101 * 10 ^ (k + 5) = aN (k + 19) + 10101010101 * 10 ^ (k + 5) :=
      q_T15 (k + 5) (by omega) h
    have h2 : aN (k + 29) + 10001010101 * 10 ^ (k + 5 + 8) = aN (k + 27) + 10101010101 * 10 ^ (k + 5 + 8) :=
      q_T7 (k + 5 + 8) (by omega) (by omega)
    rw [show (10 : ℕ) ^ (k + 5 + 8) = 100000000 * 10 ^ (k + 5) by ring] at h2
    generalize (10 : ℕ) ^ (k + 5) = Pw at h1 h2
    omega

/-- The recurrence, from index 18 on. -/
lemma q_rec (m : ℕ) : a (m + 18) = a (m + 16) + 100000000 * a (m + 10) - 100000000 * a (m + 8) := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ 11 ≤ m) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · show a 18 = a 16 + 100000000 * a 10 - 100000000 * a 8
    rw [q_z18, q_z16, q_z10, q_z8]
    norm_num
  · show a 19 = a 17 + 100000000 * a 11 - 100000000 * a 9
    rw [q_z19, q_z17, q_z11, q_z9]
    norm_num
  · show a 20 = a 18 + 100000000 * a 12 - 100000000 * a 10
    rw [q_z20, q_z18, q_z12, q_z10]
    norm_num
  · show a 21 = a 19 + 100000000 * a 13 - 100000000 * a 11
    rw [q_z21, q_z19, q_z13, q_z11]
    norm_num
  · show a 22 = a 20 + 100000000 * a 14 - 100000000 * a 12
    rw [q_z22, q_z20, q_z14, q_z12]
    norm_num
  · show a 23 = a 21 + 100000000 * a 15 - 100000000 * a 13
    rw [q_z23, q_z21, q_z15, q_z13]
    norm_num
  · show a 24 = a 22 + 100000000 * a 16 - 100000000 * a 14
    rw [q_z24, q_z22, q_z16, q_z14]
    norm_num
  · show a 25 = a 23 + 100000000 * a 17 - 100000000 * a 15
    rw [q_z25, q_z23, q_z17, q_z15]
    norm_num
  · show a 26 = a 24 + 100000000 * a 18 - 100000000 * a 16
    rw [q_z26, q_z24, q_z18, q_z16]
    norm_num
  · show a 27 = a 25 + 100000000 * a 19 - 100000000 * a 17
    rw [q_z27, q_z25, q_z19, q_z17]
    norm_num
  · show a 28 = a 26 + 100000000 * a 20 - 100000000 * a 18
    rw [q_z28, q_z26, q_z20, q_z18]
    norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 11 := ⟨m - 11, by omega⟩
    exact q_recg k

lemma q_el (S : PowerSeries ℤ) : S * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2) * (1 + 10000 * X ^ 4) : PowerSeries ℤ) =
    C (1 : ℤ) * (S * X ^ 0) + C (-1 : ℤ) * (S * X ^ 2) + C (-100000000 : ℤ) * (S * X ^ 8) + C (100000000 : ℤ) * (S * X ^ 10) := by
  simp only [map_neg, map_one, map_ofNat]
  ring

lemma q_er : (1 + 100 * X ^ 4 + 10000 * X ^ 6 + 1000 * X ^ 7 - 99009100 * X ^ 8 + 100000000 * X ^ 10 + 10000000 * X ^ 11 - 91000000 * X ^ 12 + 100000 * X ^ 13 + 100000 * X ^ 14 + 1000000000 * X ^ 17 : PowerSeries ℤ) =
    C (1 : ℤ) * X ^ 0 + C (100 : ℤ) * X ^ 4 + C (10000 : ℤ) * X ^ 6 + C (1000 : ℤ) * X ^ 7 + C (-99009100 : ℤ) * X ^ 8 + C (100000000 : ℤ) * X ^ 10 + C (10000000 : ℤ) * X ^ 11 + C (-91000000 : ℤ) * X ^ 12 + C (100000 : ℤ) * X ^ 13 + C (100000 : ℤ) * X ^ 14 + C (1000000000 : ℤ) * X ^ 17 := by
  simp only [map_neg, map_one, map_ofNat]
  ring

lemma q_gf_lo0 (g : ℕ → ℤ) (a0 : g 0 = 1) (a1 : g 1 = 0) (a2 : g 2 = 1) (a3 : g 3 = 0) (a4 : g 4 = 101)
    (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 5) :
    coeff n (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 2) + C (-100000000 : ℤ) * (PowerSeries.mk g * X ^ 8) + C (100000000 : ℤ) * (PowerSeries.mk g * X ^ 10)) =
    coeff n (C (1 : ℤ) * X ^ 0 + C (100 : ℤ) * X ^ 4 + C (10000 : ℤ) * X ^ 6 + C (1000 : ℤ) * X ^ 7 + C (-99009100 : ℤ) * X ^ 8 + C (100000000 : ℤ) * X ^ 10 + C (10000000 : ℤ) * X ^ 11 + C (-91000000 : ℤ) * X ^ 12 + C (100000 : ℤ) * X ^ 13 + C (100000 : ℤ) * X ^ 14 + C (1000000000 : ℤ) * X ^ 17 : PowerSeries ℤ) := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  interval_cases n <;> norm_num [a0, a1, a2, a3, a4]

lemma q_gf_lo1 (g : ℕ → ℤ) (a0 : g 0 = 1) (a3 : g 3 = 0) (a4 : g 4 = 101) (a5 : g 5 = 0) (a6 : g 6 = 10101) (a7 : g 7 = 1000) (a8 : g 8 = 1001001)
    (n : ℕ) (h1 : 5 ≤ n) (h2 : n < 9) :
    coeff n (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 2) + C (-100000000 : ℤ) * (PowerSeries.mk g * X ^ 8) + C (100000000 : ℤ) * (PowerSeries.mk g * X ^ 10)) =
    coeff n (C (1 : ℤ) * X ^ 0 + C (100 : ℤ) * X ^ 4 + C (10000 : ℤ) * X ^ 6 + C (1000 : ℤ) * X ^ 7 + C (-99009100 : ℤ) * X ^ 8 + C (100000000 : ℤ) * X ^ 10 + C (10000000 : ℤ) * X ^ 11 + C (-91000000 : ℤ) * X ^ 12 + C (100000 : ℤ) * X ^ 13 + C (100000 : ℤ) * X ^ 14 + C (1000000000 : ℤ) * X ^ 17 : PowerSeries ℤ) := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  interval_cases n <;> norm_num [a0, a3, a4, a5, a6, a7, a8]

lemma q_gf_lo2 (g : ℕ → ℤ) (a0 : g 0 = 1) (a1 : g 1 = 0) (a2 : g 2 = 1) (a3 : g 3 = 0) (a7 : g 7 = 1000) (a8 : g 8 = 1001001) (a9 : g 9 = 1000) (a10 : g 10 = 101001001) (a11 : g 11 = 10001000)
    (n : ℕ) (h1 : 9 ≤ n) (h2 : n < 12) :
    coeff n (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 2) + C (-100000000 : ℤ) * (PowerSeries.mk g * X ^ 8) + C (100000000 : ℤ) * (PowerSeries.mk g * X ^ 10)) =
    coeff n (C (1 : ℤ) * X ^ 0 + C (100 : ℤ) * X ^ 4 + C (10000 : ℤ) * X ^ 6 + C (1000 : ℤ) * X ^ 7 + C (-99009100 : ℤ) * X ^ 8 + C (100000000 : ℤ) * X ^ 10 + C (10000000 : ℤ) * X ^ 11 + C (-91000000 : ℤ) * X ^ 12 + C (100000 : ℤ) * X ^ 13 + C (100000 : ℤ) * X ^ 14 + C (1000000000 : ℤ) * X ^ 17 : PowerSeries ℤ) := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  interval_cases n <;> norm_num [a0, a1, a2, a3, a7, a8, a9, a10, a11]

lemma q_gf_lo3 (g : ℕ → ℤ) (a2 : g 2 = 1) (a3 : g 3 = 0) (a4 : g 4 = 101) (a5 : g 5 = 0) (a6 : g 6 = 10101) (a10 : g 10 = 101001001) (a11 : g 11 = 10001000) (a12 : g 12 = 10010001001) (a13 : g 13 = 10101000) (a14 : g 14 = 1010010101001)
    (n : ℕ) (h1 : 12 ≤ n) (h2 : n < 15) :
    coeff n (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 2) + C (-100000000 : ℤ) * (PowerSeries.mk g * X ^ 8) + C (100000000 : ℤ) * (PowerSeries.mk g * X ^ 10)) =
    coeff n (C (1 : ℤ) * X ^ 0 + C (100 : ℤ) * X ^ 4 + C (10000 : ℤ) * X ^ 6 + C (1000 : ℤ) * X ^ 7 + C (-99009100 : ℤ) * X ^ 8 + C (100000000 : ℤ) * X ^ 10 + C (10000000 : ℤ) * X ^ 11 + C (-91000000 : ℤ) * X ^ 12 + C (100000 : ℤ) * X ^ 13 + C (100000 : ℤ) * X ^ 14 + C (1000000000 : ℤ) * X ^ 17 : PowerSeries ℤ) := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  interval_cases n <;> norm_num [a2, a3, a4, a5, a6, a10, a11, a12, a13, a14]

lemma q_gf_lo4 (g : ℕ → ℤ) (a5 : g 5 = 0) (a6 : g 6 = 10101) (a7 : g 7 = 1000) (a8 : g 8 = 1001001) (a9 : g 9 = 1000) (a13 : g 13 = 10101000) (a14 : g 14 = 1010010101001) (a15 : g 15 = 100010101000) (a16 : g 16 = 100100010101001) (a17 : g 17 = 101010101000)
    (n : ℕ) (h1 : 15 ≤ n) (h2 : n < 18) :
    coeff n (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 2) + C (-100000000 : ℤ) * (PowerSeries.mk g * X ^ 8) + C (100000000 : ℤ) * (PowerSeries.mk g * X ^ 10)) =
    coeff n (C (1 : ℤ) * X ^ 0 + C (100 : ℤ) * X ^ 4 + C (10000 : ℤ) * X ^ 6 + C (1000 : ℤ) * X ^ 7 + C (-99009100 : ℤ) * X ^ 8 + C (100000000 : ℤ) * X ^ 10 + C (10000000 : ℤ) * X ^ 11 + C (-91000000 : ℤ) * X ^ 12 + C (100000 : ℤ) * X ^ 13 + C (100000 : ℤ) * X ^ 14 + C (1000000000 : ℤ) * X ^ 17 : PowerSeries ℤ) := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  interval_cases n <;> norm_num [a5, a6, a7, a8, a9, a13, a14, a15, a16, a17]

lemma q_gf_hiL (g : ℕ → ℤ)
    (hrec : ∀ m : ℕ, g (m + 18) = g (m + 16) + 100000000 * g (m + 10) - 100000000 * g (m + 8)) (m : ℕ) :
    coeff (m + 18) (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 2) + C (-100000000 : ℤ) * (PowerSeries.mk g * X ^ 8) + C (100000000 : ℤ) * (PowerSeries.mk g * X ^ 10)) = 0 := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  have e2 : m + 18 - 2 = m + 16 := by omega
  have e8 : m + 18 - 8 = m + 10 := by omega
  have e10 : m + 18 - 10 = m + 8 := by omega
  simp only [e2, e8, e10]
  have hr := hrec m
  norm_num
  linarith

lemma q_gf_hiR (m : ℕ) :
    coeff (m + 18) (C (1 : ℤ) * X ^ 0 + C (100 : ℤ) * X ^ 4 + C (10000 : ℤ) * X ^ 6 + C (1000 : ℤ) * X ^ 7 + C (-99009100 : ℤ) * X ^ 8 + C (100000000 : ℤ) * X ^ 10 + C (10000000 : ℤ) * X ^ 11 + C (-91000000 : ℤ) * X ^ 12 + C (100000 : ℤ) * X ^ 13 + C (100000 : ℤ) * X ^ 14 + C (1000000000 : ℤ) * X ^ 17 : PowerSeries ℤ) = 0 := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C]
  have e4 : m + 18 - 4 = m + 14 := by omega
  have e6 : m + 18 - 6 = m + 12 := by omega
  have e7 : m + 18 - 7 = m + 11 := by omega
  have e8 : m + 18 - 8 = m + 10 := by omega
  have e10 : m + 18 - 10 = m + 8 := by omega
  have e11 : m + 18 - 11 = m + 7 := by omega
  have e12 : m + 18 - 12 = m + 6 := by omega
  have e13 : m + 18 - 13 = m + 5 := by omega
  have e14 : m + 18 - 14 = m + 4 := by omega
  have e17 : m + 18 - 17 = m + 1 := by omega
  simp only [e4, e6, e7, e8, e10, e11, e12, e13, e14, e17]
  norm_num [coeff_C]

lemma q_gf_hi (g : ℕ → ℤ)
    (hrec : ∀ m : ℕ, g (m + 18) = g (m + 16) + 100000000 * g (m + 10) - 100000000 * g (m + 8)) (m : ℕ) :
    coeff (m + 18) (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 2) + C (-100000000 : ℤ) * (PowerSeries.mk g * X ^ 8) + C (100000000 : ℤ) * (PowerSeries.mk g * X ^ 10)) =
    coeff (m + 18) (C (1 : ℤ) * X ^ 0 + C (100 : ℤ) * X ^ 4 + C (10000 : ℤ) * X ^ 6 + C (1000 : ℤ) * X ^ 7 + C (-99009100 : ℤ) * X ^ 8 + C (100000000 : ℤ) * X ^ 10 + C (10000000 : ℤ) * X ^ 11 + C (-91000000 : ℤ) * X ^ 12 + C (100000 : ℤ) * X ^ 13 + C (100000 : ℤ) * X ^ 14 + C (1000000000 : ℤ) * X ^ 17 : PowerSeries ℤ) := by
  rw [q_gf_hiL g hrec m, q_gf_hiR m]

/-- The generating function of any integer sequence with these first values and this recurrence. -/
lemma q_gf (g : ℕ → ℤ) (a0 : g 0 = 1) (a1 : g 1 = 0) (a2 : g 2 = 1) (a3 : g 3 = 0) (a4 : g 4 = 101) (a5 : g 5 = 0) (a6 : g 6 = 10101) (a7 : g 7 = 1000) (a8 : g 8 = 1001001) (a9 : g 9 = 1000) (a10 : g 10 = 101001001) (a11 : g 11 = 10001000) (a12 : g 12 = 10010001001) (a13 : g 13 = 10101000) (a14 : g 14 = 1010010101001) (a15 : g 15 = 100010101000) (a16 : g 16 = 100100010101001) (a17 : g 17 = 101010101000)
    (hrec : ∀ m : ℕ, g (m + 18) = g (m + 16) + 100000000 * g (m + 10) - 100000000 * g (m + 8)) :
    PowerSeries.mk g * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2) * (1 + 10000 * X ^ 4)) =
      (1 + 100 * X ^ 4 + 10000 * X ^ 6 + 1000 * X ^ 7 - 99009100 * X ^ 8 + 100000000 * X ^ 10 + 10000000 * X ^ 11 - 91000000 * X ^ 12 + 100000 * X ^ 13 + 100000 * X ^ 14 + 1000000000 * X ^ 17 : PowerSeries ℤ) := by
  rw [q_el, q_er]
  ext n
  rcases (by omega : n < 5 ∨ (5 ≤ n ∧ n < 9) ∨ (9 ≤ n ∧ n < 12) ∨ (12 ≤ n ∧ n < 15) ∨ (15 ≤ n ∧ n < 18) ∨ 18 ≤ n) with h | h | h | h | h | h
  · exact q_gf_lo0 g a0 a1 a2 a3 a4 n (by omega) (by omega)
  · exact q_gf_lo1 g a0 a3 a4 a5 a6 a7 a8 n (by omega) (by omega)
  · exact q_gf_lo2 g a0 a1 a2 a3 a7 a8 a9 a10 a11 n (by omega) (by omega)
  · exact q_gf_lo3 g a2 a3 a4 a5 a6 a10 a11 a12 a13 a14 n (by omega) (by omega)
  · exact q_gf_lo4 g a5 a6 a7 a8 a9 a13 a14 a15 a16 a17 n (by omega) (by omega)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 18 := ⟨n - 18, by omega⟩
    exact q_gf_hi g hrec m

end A284175Corrected

open OMA.S_oeis_a284175 A284175Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a284175.main := by
  refine ⟨?_, ?_⟩
  · exact q_gf a q_z0 q_z1 q_z2 q_z3 q_z4 q_z5 q_z6 q_z7 q_z8 q_z9 q_z10 q_z11 q_z12 q_z13 q_z14 q_z15 q_z16 q_z17 q_rec
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 18 := ⟨n - 18, by omega⟩
    have e2 : m + 18 - 2 = m + 16 := by omega
    have e8 : m + 18 - 8 = m + 10 := by omega
    have e10 : m + 18 - 10 = m + 8 := by omega
    rw [e2, e8, e10]
    exact q_rec m

