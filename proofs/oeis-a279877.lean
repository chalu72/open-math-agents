import OMAStatements.S_oeis_a279877

import Mathlib

/-!
# OEIS A279877 (2D Rule 213, x-axis): g.f. and recurrence for n > 8

The disturbance of Rule 213 spreads at half speed (a cone `|x| + |y| <= m` at the stages `2m` and `2m + 1`), which is
shown by induction; the axis segment inside the cone is forced by the reflection symmetry. The digit sums are geometric.
-/

namespace A279877Corrected
open OMA.S_oeis_a279877 PowerSeries

/-- The local rule: bit `c + 2 s` of 213, where `s` is the number of ON neighbours. -/
def nx (c l r d u : Bool) : Bool :=
  Nat.testBit 213 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma q_succ (n : ℕ) (x y : ℤ) : state (n + 1) x y =
    nx (state n x y) (state n (x - 1) y) (state n (x + 1) y) (state n x (y - 1))
      (state n x (y + 1)) := rfl

lemma q_zero (x y : ℤ) : state 0 x y = decide (x = 0 ∧ y = 0) := rfl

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

/-- An OFF region stays in step with the background: an OFF cell with an OFF neighbour turns ON. -/
lemma q_coneE (t m : ℕ)
    (hE : ∀ x y : ℤ, ((m : ℤ) < x + y ∨ (m : ℤ) < x - y ∨ (m : ℤ) < y - x ∨ (m : ℤ) < -x - y) → state t x y = false) :
    ∀ x y : ℤ, ((m : ℤ) < x + y ∨ (m : ℤ) < x - y ∨ (m : ℤ) < y - x ∨ (m : ℤ) < -x - y) → state (t + 1) x y = true := by
  intro x y h
  rcases (by omega : (((m : ℤ) < x + y ∨ (m : ℤ) < x - y) ∨ ((m : ℤ) < y - x ∨ (m : ℤ) < -x - y))) with h1 | h1
  · rw [q_succ, hE x y h, hE (x + 1) y (by omega)]
    generalize state t (x - 1) y = l
    generalize state t x (y - 1) = d
    generalize state t x (y + 1) = u
    cases l <;> cases d <;> cases u <;> decide
  · rw [q_succ, hE x y h, hE (x - 1) y (by omega)]
    generalize state t (x + 1) y = r
    generalize state t x (y - 1) = d
    generalize state t x (y + 1) = u
    cases r <;> cases d <;> cases u <;> decide

/-- An ON cell whose four neighbours are ON turns OFF: the ON region shrinks by one layer. -/
lemma q_coneO (t m : ℕ)
    (hO : ∀ x y : ℤ, ((m : ℤ) < x + y ∨ (m : ℤ) < x - y ∨ (m : ℤ) < y - x ∨ (m : ℤ) < -x - y) → state t x y = true) :
    ∀ x y : ℤ, ((m : ℤ) + 1 < x + y ∨ (m : ℤ) + 1 < x - y ∨ (m : ℤ) + 1 < y - x ∨ (m : ℤ) + 1 < -x - y) → state (t + 1) x y = false := by
  intro x y h
  rw [q_succ, hO x y (by omega), hO (x - 1) y (by omega), hO (x + 1) y (by omega),
    hO x (y - 1) (by omega), hO x (y + 1) (by omega)]
  decide

/-- The slow cone: at the times `2 m` and `2 m + 1` every cell outside the diamond `|x| + |y| ≤ m`
has the background value (OFF at even, ON at odd times). -/
lemma q_cone (m : ℕ) : ∀ x y : ℤ, ((m : ℤ) < x + y ∨ (m : ℤ) < x - y ∨ (m : ℤ) < y - x ∨ (m : ℤ) < -x - y) →
    (state (2 * m) x y = false ∧ state (2 * m + 1) x y = true) := by
  induction m with
  | zero =>
    have h0 : ∀ x y : ℤ, (((0 : ℕ) : ℤ) < x + y ∨ ((0 : ℕ) : ℤ) < x - y ∨ ((0 : ℕ) : ℤ) < y - x ∨ ((0 : ℕ) : ℤ) < -x - y) → state 0 x y = false := by
      intro x y h
      rw [q_zero]
      exact decide_eq_false (by omega)
    intro x y h
    exact ⟨h0 x y h, q_coneE 0 0 h0 x y h⟩
  | succ m ih =>
    have hO : ∀ x y : ℤ, ((m : ℤ) < x + y ∨ (m : ℤ) < x - y ∨ (m : ℤ) < y - x ∨ (m : ℤ) < -x - y) → state (2 * m + 1) x y = true := fun x y h => (ih x y h).2
    have hE := q_coneO (2 * m + 1) m hO
    have hE2 : ∀ x y : ℤ, (((m + 1 : ℕ) : ℤ) < x + y ∨ ((m + 1 : ℕ) : ℤ) < x - y ∨ ((m + 1 : ℕ) : ℤ) < y - x ∨ ((m + 1 : ℕ) : ℤ) < -x - y) → state (2 * m + 1 + 1) x y = false :=
      fun x y h => hE x y (by omega)
    have hO2 := q_coneE (2 * m + 1 + 1) (m + 1) hE2
    intro x y h
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    exact ⟨hE2 x y h, hO2 x y h⟩

/-- Even to odd: the ON segment `[0, m]` of the axis turns OFF. -/
lemma q_axEO (m : ℕ) (hm : 1 ≤ m)
    (H : ∀ x : ℤ, 0 ≤ x → x ≤ (m : ℤ) → state (2 * m) x 0 = true) :
    ∀ x : ℤ, 0 ≤ x → x ≤ (m : ℤ) → state (2 * m + 1) x 0 = false := by
  intro x h0 h1
  have hc : state (2 * m) x 0 = true := H x h0 h1
  have hl : state (2 * m) (x - 1) 0 = true := by
    rcases (by omega : x = 0 ∨ 1 ≤ x) with h | h
    · subst h
      have e : state (2 * m) (0 - 1) 0 = state (2 * m) 1 0 := by
        rw [show (0 : ℤ) - 1 = -1 by norm_num]
        exact q_symX (2 * m) 1 0
      rw [e]
      exact H 1 (by omega) (by omega)
    · exact H (x - 1) (by omega) (by omega)
  rcases (by omega : x + 1 ≤ (m : ℤ) ∨ x = (m : ℤ)) with h | h
  · have hr : state (2 * m) (x + 1) 0 = true := H (x + 1) (by omega) (by omega)
    rw [q_loc0 (2 * m) x _ _ _ _ hc hl hr rfl]
    generalize state (2 * m) x 1 = u
    cases u <;> decide
  · have hr : state (2 * m) (x + 1) 0 = false := (q_cone m (x + 1) 0 (by omega)).1
    have hu : state (2 * m) x 1 = false := (q_cone m x 1 (by omega)).1
    rw [q_loc0 (2 * m) x _ _ _ _ hc hl hr hu]
    decide

/-- Odd to even: the OFF segment `[0, m]` of the axis turns ON and grows by the cell `m + 1`. -/
lemma q_axOE (m : ℕ) (hm : 1 ≤ m)
    (H : ∀ x : ℤ, 0 ≤ x → x ≤ (m : ℤ) → state (2 * m + 1) x 0 = false) :
    ∀ x : ℤ, 0 ≤ x → x ≤ (m : ℤ) + 1 → state (2 * m + 1 + 1) x 0 = true := by
  intro x h0 h1
  rcases (by omega : x ≤ (m : ℤ) ∨ x = (m : ℤ) + 1) with h | h
  · have hc : state (2 * m + 1) x 0 = false := H x h0 h
    have hl : state (2 * m + 1) (x - 1) 0 = false := by
      rcases (by omega : x = 0 ∨ 1 ≤ x) with h2 | h2
      · subst h2
        have e : state (2 * m + 1) (0 - 1) 0 = state (2 * m + 1) 1 0 := by
          rw [show (0 : ℤ) - 1 = -1 by norm_num]
          exact q_symX (2 * m + 1) 1 0
        rw [e]
        exact H 1 (by omega) (by omega)
      · exact H (x - 1) (by omega) (by omega)
    rw [q_loc0 (2 * m + 1) x _ _ _ _ hc hl rfl rfl]
    generalize state (2 * m + 1) (x + 1) 0 = r
    generalize state (2 * m + 1) x 1 = u
    cases r <;> cases u <;> decide
  · have hc : state (2 * m + 1) x 0 = true := (q_cone m x 0 (by omega)).2
    have hl : state (2 * m + 1) (x - 1) 0 = false := H (x - 1) (by omega) (by omega)
    have hr : state (2 * m + 1) (x + 1) 0 = true := (q_cone m (x + 1) 0 (by omega)).2
    have hu : state (2 * m + 1) x 1 = true := (q_cone m x 1 (by omega)).2
    rw [q_loc0 (2 * m + 1) x _ _ _ _ hc hl hr hu]
    decide

/-- Time 3: the cells 0 and 1 of the axis are OFF. -/
lemma q_base : ∀ x : ℤ, 0 ≤ x → x ≤ ((0 + 1 : ℕ) : ℤ) → state (2 * (0 + 1) + 1) x 0 = false := by
  intro x h0 h1
  rcases (by omega : x = 0 ∨ x = 1) with h | h
  · subst h
    decide
  · subst h
    decide

/-- The axis at the odd times from 3 on. -/
lemma q_inv (j : ℕ) :
    ∀ x : ℤ, 0 ≤ x → x ≤ ((j + 1 : ℕ) : ℤ) → state (2 * (j + 1) + 1) x 0 = false := by
  induction j with
  | zero => exact q_base
  | succ j ih =>
    have hE := q_axOE (j + 1) (by omega) ih
    have hE2 : ∀ x : ℤ, 0 ≤ x → x ≤ ((j + 1 + 1 : ℕ) : ℤ) → state (2 * (j + 1 + 1)) x 0 = true := by
      intro x h0 h1
      rw [show 2 * (j + 1 + 1) = 2 * (j + 1) + 1 + 1 by ring]
      exact hE x h0 (by omega)
    exact q_axEO (j + 1 + 1) (by omega) hE2

/-- The axis at the time `2 m + 1`, `m ≥ 1`: the cells `0..m` are OFF, the cells beyond are ON. -/
lemma q_fullO (m : ℕ) (hm : 1 ≤ m) :
    (∀ x : ℤ, 0 ≤ x → x ≤ (m : ℤ) → state (2 * m + 1) x 0 = false) ∧
    (∀ x : ℤ, (m : ℤ) < x → state (2 * m + 1) x 0 = true) := by
  refine ⟨?_, fun x h => (q_cone m x 0 (by omega)).2⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  exact q_inv j

/-- The axis at the time `2 m`, `m ≥ 2`: the cells `0..m` are ON, the cells beyond are OFF. -/
lemma q_fullE (m : ℕ) (hm : 2 ≤ m) :
    (∀ x : ℤ, 0 ≤ x → x ≤ (m : ℤ) → state (2 * m) x 0 = true) ∧
    (∀ x : ℤ, (m : ℤ) < x → state (2 * m) x 0 = false) := by
  refine ⟨?_, fun x h => (q_cone m x 0 (by omega)).1⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 + 1 := ⟨m - 2, by omega⟩
  have hE := q_axOE (j + 1) (by omega) (q_inv j)
  intro x h0 h1
  rw [show 2 * (j + 1 + 1) = 2 * (j + 1) + 1 + 1 by ring]
  exact hE x h0 (by omega)

lemma q_geo (N : ℕ) : 9 * ∑ k ∈ Finset.range N, 10 ^ k + 1 = 10 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

lemma q_low (n M : ℕ) (h : M ≤ n + 1) :
    ∑ k ∈ Finset.range (n + 1), (if k < M then 10 ^ k else 0) = ∑ k ∈ Finset.range M, 10 ^ k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

lemma q_high (n M : ℕ) (h : M ≤ n + 1) :
    ∑ k ∈ Finset.range (n + 1), (if k < M then 0 else 10 ^ k) + ∑ k ∈ Finset.range M, 10 ^ k =
      ∑ k ∈ Finset.range (n + 1), 10 ^ k := by
  rw [← q_low n M h, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp

/-- A digit string whose 1s are exactly at the places `n - i < M`. -/
lemma q_lowd (n M : ℕ) (h : M ≤ n + 1) :
    9 * ∑ i ∈ Finset.range (n + 1), (if n - i < M then 10 ^ (n - i) else 0) + 1 = 10 ^ M := by
  have h1 : ∑ i ∈ Finset.range (n + 1), (if n - i < M then 10 ^ (n - i) else 0) =
      ∑ k ∈ Finset.range (n + 1), (if k < M then 10 ^ k else 0) := by
    rw [← Finset.sum_range_reflect (fun k => if k < M then 10 ^ k else 0) (n + 1)]
    rfl
  rw [h1, q_low n M h]
  exact q_geo M

/-- A digit string whose 0s are exactly at the places `n - i < M`. -/
lemma q_highd (n M : ℕ) (h : M ≤ n + 1) :
    9 * ∑ i ∈ Finset.range (n + 1), (if n - i < M then 0 else 10 ^ (n - i)) + 10 ^ M = 10 ^ (n + 1) := by
  have h1 : ∑ i ∈ Finset.range (n + 1), (if n - i < M then 0 else 10 ^ (n - i)) =
      ∑ k ∈ Finset.range (n + 1), (if k < M then 0 else 10 ^ k) := by
    rw [← Finset.sum_range_reflect (fun k => if k < M then 0 else 10 ^ k) (n + 1)]
    rfl
  rw [h1]
  have h2 := q_high n M h
  have h3 := q_geo M
  have h4 := q_geo (n + 1)
  omega

/-- The digit sum in the natural numbers. -/
def dN (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n ((i : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - i)

lemma a_eq (n : ℕ) : a n = dN n := rfl

/-- The digit sum at the time `n = 2 * m`, `m ≥ 2`. -/
lemma q_digE (n m : ℕ) (hn : n = 2 * m) (hm : 2 ≤ m) : 9 * dN n + 1 = 10 ^ (m + 1) := by
  have H := q_fullE m hm
  rw [← hn] at H
  obtain ⟨hA, hB⟩ := H
  have e : ∀ i ∈ Finset.range (n + 1),
      (state n ((i : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - i) =
        (if n - i < m + 1 then 10 ^ (n - i) else 0) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state n ((i : ℤ) - (n : ℤ)) 0 = state n ((n : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - (n : ℤ) = -((n : ℤ) - (i : ℤ)) by ring]
      exact q_symX n _ 0
    rw [hs]
    by_cases hk : n - i < m + 1
    · rw [hA ((n : ℤ) - (i : ℤ)) (by omega) (by omega), if_pos hk]
      simp
    · rw [hB ((n : ℤ) - (i : ℤ)) (by omega), if_neg hk]
      simp
  unfold dN
  rw [Finset.sum_congr rfl e]
  exact q_lowd n (m + 1) (by omega)

/-- The digit sum at the time `n = 2 * m + 1`, `m ≥ 1`. -/
lemma q_digO (n m : ℕ) (hn : n = 2 * m + 1) (hm : 1 ≤ m) : 9 * dN n + 10 ^ (m + 1) = 10 ^ (n + 1) := by
  have H := q_fullO m hm
  rw [← hn] at H
  obtain ⟨hA, hB⟩ := H
  have e : ∀ i ∈ Finset.range (n + 1),
      (state n ((i : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - i) =
        (if n - i < m + 1 then 0 else 10 ^ (n - i)) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state n ((i : ℤ) - (n : ℤ)) 0 = state n ((n : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - (n : ℤ) = -((n : ℤ) - (i : ℤ)) by ring]
      exact q_symX n _ 0
    rw [hs]
    by_cases hk : n - i < m + 1
    · rw [hA ((n : ℤ) - (i : ℤ)) (by omega) (by omega), if_pos hk]
      simp
    · rw [hB ((n : ℤ) - (i : ℤ)) (by omega), if_neg hk]
      simp
  unfold dN
  rw [Finset.sum_congr rfl e]
  exact q_highd n (m + 1) (by omega)

lemma q_d_0 : dN 0 = 1 := by decide
lemma q_d_1 : dN 1 = 10 := by decide
lemma q_d_2 : dN 2 = 10 := by decide
lemma q_d_3 : dN 3 = 1100 := by
  have h := q_digO 3 1 (by norm_num) (by norm_num)
  rw [show (10 : ℕ) ^ (1 + 1) = 100 by norm_num, show (10 : ℕ) ^ (3 + 1) = 10000 by norm_num] at h
  generalize dN 3 = d at h ⊢
  omega
lemma q_d_4 : dN 4 = 111 := by
  have h := q_digE 4 2 (by norm_num) (by norm_num)
  rw [show (10 : ℕ) ^ (2 + 1) = 1000 by norm_num] at h
  generalize dN 4 = d at h ⊢
  omega
lemma q_d_5 : dN 5 = 111000 := by
  have h := q_digO 5 2 (by norm_num) (by norm_num)
  rw [show (10 : ℕ) ^ (2 + 1) = 1000 by norm_num, show (10 : ℕ) ^ (5 + 1) = 1000000 by norm_num] at h
  generalize dN 5 = d at h ⊢
  omega
lemma q_d_6 : dN 6 = 1111 := by
  have h := q_digE 6 3 (by norm_num) (by norm_num)
  rw [show (10 : ℕ) ^ (3 + 1) = 10000 by norm_num] at h
  generalize dN 6 = d at h ⊢
  omega
lemma q_d_7 : dN 7 = 11110000 := by
  have h := q_digO 7 3 (by norm_num) (by norm_num)
  rw [show (10 : ℕ) ^ (3 + 1) = 10000 by norm_num, show (10 : ℕ) ^ (7 + 1) = 100000000 by norm_num] at h
  generalize dN 7 = d at h ⊢
  omega
lemma q_d_8 : dN 8 = 11111 := by
  have h := q_digE 8 4 (by norm_num) (by norm_num)
  rw [show (10 : ℕ) ^ (4 + 1) = 100000 by norm_num] at h
  generalize dN 8 = d at h ⊢
  omega
lemma a0 : a 0 = 1 := by
  rw [a_eq]
  exact q_d_0
lemma a1 : a 1 = 10 := by
  rw [a_eq]
  exact q_d_1
lemma a2 : a 2 = 10 := by
  rw [a_eq]
  exact q_d_2
lemma a3 : a 3 = 1100 := by
  rw [a_eq]
  exact q_d_3
lemma a4 : a 4 = 111 := by
  rw [a_eq]
  exact q_d_4
lemma a5 : a 5 = 111000 := by
  rw [a_eq]
  exact q_d_5
lemma a6 : a 6 = 1111 := by
  rw [a_eq]
  exact q_d_6
lemma a7 : a 7 = 11110000 := by
  rw [a_eq]
  exact q_d_7
lemma a8 : a 8 = 11111 := by
  rw [a_eq]
  exact q_d_8

/-- The recurrence, from index 9 on. -/
lemma q_rec (k : ℕ) : (a (k + 9) : ℤ) = 111 * a (k + 7) - 1110 * a (k + 5) + 1000 * a (k + 3) := by
  rw [a_eq, a_eq, a_eq, a_eq]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · have h9 : 9 * dN (2 * j + 9) + 100000 * 10 ^ j = 10000000000 * 10 ^ (2 * j) := by
      have h := q_digO (2 * j + 9) (j + 4) (by omega) (by omega)
      rw [show (10 : ℕ) ^ (j + 4 + 1) = 100000 * 10 ^ j by ring, show (10 : ℕ) ^ (2 * j + 9 + 1) = 10000000000 * 10 ^ (2 * j) by ring] at h
      exact h
    have h7 : 9 * dN (2 * j + 7) + 10000 * 10 ^ j = 100000000 * 10 ^ (2 * j) := by
      have h := q_digO (2 * j + 7) (j + 3) (by omega) (by omega)
      rw [show (10 : ℕ) ^ (j + 3 + 1) = 10000 * 10 ^ j by ring, show (10 : ℕ) ^ (2 * j + 7 + 1) = 100000000 * 10 ^ (2 * j) by ring] at h
      exact h
    have h5 : 9 * dN (2 * j + 5) + 1000 * 10 ^ j = 1000000 * 10 ^ (2 * j) := by
      have h := q_digO (2 * j + 5) (j + 2) (by omega) (by omega)
      rw [show (10 : ℕ) ^ (j + 2 + 1) = 1000 * 10 ^ j by ring, show (10 : ℕ) ^ (2 * j + 5 + 1) = 1000000 * 10 ^ (2 * j) by ring] at h
      exact h
    have h3 : 9 * dN (2 * j + 3) + 100 * 10 ^ j = 10000 * 10 ^ (2 * j) := by
      have h := q_digO (2 * j + 3) (j + 1) (by omega) (by omega)
      rw [show (10 : ℕ) ^ (j + 1 + 1) = 100 * 10 ^ j by ring, show (10 : ℕ) ^ (2 * j + 3 + 1) = 10000 * 10 ^ (2 * j) by ring] at h
      exact h
    generalize (10 : ℕ) ^ j = P at h9 h7 h5 h3
    generalize (10 : ℕ) ^ (2 * j) = Q at h9 h7 h5 h3
    generalize dN (2 * j + 9) = d9 at h9 ⊢
    generalize dN (2 * j + 7) = d7 at h7 ⊢
    generalize dN (2 * j + 5) = d5 at h5 ⊢
    generalize dN (2 * j + 3) = d3 at h3 ⊢
    linarith
  · have h9 : 9 * dN (2 * j + 1 + 9) + 1 = 1000000 * 10 ^ j := by
      have h := q_digE (2 * j + 1 + 9) (j + 5) (by omega) (by omega)
      rw [show (10 : ℕ) ^ (j + 5 + 1) = 1000000 * 10 ^ j by ring] at h
      exact h
    have h7 : 9 * dN (2 * j + 1 + 7) + 1 = 100000 * 10 ^ j := by
      have h := q_digE (2 * j + 1 + 7) (j + 4) (by omega) (by omega)
      rw [show (10 : ℕ) ^ (j + 4 + 1) = 100000 * 10 ^ j by ring] at h
      exact h
    have h5 : 9 * dN (2 * j + 1 + 5) + 1 = 10000 * 10 ^ j := by
      have h := q_digE (2 * j + 1 + 5) (j + 3) (by omega) (by omega)
      rw [show (10 : ℕ) ^ (j + 3 + 1) = 10000 * 10 ^ j by ring] at h
      exact h
    have h3 : 9 * dN (2 * j + 1 + 3) + 1 = 1000 * 10 ^ j := by
      have h := q_digE (2 * j + 1 + 3) (j + 2) (by omega) (by omega)
      rw [show (10 : ℕ) ^ (j + 2 + 1) = 1000 * 10 ^ j by ring] at h
      exact h
    generalize (10 : ℕ) ^ j = P at h9 h7 h5 h3
    generalize dN (2 * j + 1 + 9) = d9 at h9 ⊢
    generalize dN (2 * j + 1 + 7) = d7 at h7 ⊢
    generalize dN (2 * j + 1 + 5) = d5 at h5 ⊢
    generalize dN (2 * j + 1 + 3) = d3 at h3 ⊢
    linarith

end A279877Corrected

open OMA.S_oeis_a279877 A279877Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a279877.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    have e2 : k + 9 - 2 = k + 7 := by omega
    have e4 : k + 9 - 4 = k + 5 := by omega
    have e6 : k + 9 - 6 = k + 3 := by omega
    rw [e2, e4, e6]
    exact q_rec k
  · have el : ∀ S : PowerSeries ℤ, S * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 - 10 * X ^ 2) : PowerSeries ℤ) =
        C (1 : ℤ) * (S * X ^ 0) + C (-111 : ℤ) * (S * X ^ 2) + C (1110 : ℤ) * (S * X ^ 4) + C (-1000 : ℤ) * (S * X ^ 6) := by
      intro S
      simp only [map_neg, map_one, map_ofNat]
      ring
    have er : (1 + 10 * X - 101 * X ^ 2 - 10 * X ^ 3 + 111 * X ^ 4 - 1110 * X ^ 6 + 1000 * X ^ 8 : PowerSeries ℤ) =
        C (1 : ℤ) * X ^ 0 + C (10 : ℤ) * X ^ 1 + C (-101 : ℤ) * X ^ 2 + C (-10 : ℤ) * X ^ 3 + C (111 : ℤ) * X ^ 4 + C (-1110 : ℤ) * X ^ 6 + C (1000 : ℤ) * X ^ 8 := by
      simp only [map_neg, map_one, map_ofNat]
      ring
    rw [el, er]
    ext n
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
    rcases Nat.lt_or_ge n 9 with h | h
    · interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
      have e1 : m + 9 - 1 = m + 8 := by omega
      have e2 : m + 9 - 2 = m + 7 := by omega
      have e3 : m + 9 - 3 = m + 6 := by omega
      have e4 : m + 9 - 4 = m + 5 := by omega
      have e6 : m + 9 - 6 = m + 3 := by omega
      have e8 : m + 9 - 8 = m + 1 := by omega
      simp only [e1, e2, e3, e4, e6, e8]
      have hr := q_rec m
      norm_num [coeff_C]
      linarith

