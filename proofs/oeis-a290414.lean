import OMAStatements.S_oeis_a290414

import Mathlib

/-!
# OEIS A290414 (2D Rule 785, diagonal): g.f., closed forms and recurrence for n > 9

The (fractal) pattern is not described as a whole. An invariant on the cells with at least one odd coordinate, valid at
odd times, reproduces itself after two steps whatever the (even, even) cells are; together with the symmetry `x <-> y`
it determines the diagonal from `t = 5` on.
-/

namespace A290414Corrected
open OMA.S_oeis_a290414 PowerSeries

/-- The local rule: bit `c + 2 s` of 785, where `s` is the number of ON neighbours. -/
def nx (c l r d u : Bool) : Bool :=
  Nat.testBit 785 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma q_succ (n : ℕ) (x y : ℤ) : state 785 (n + 1) x y =
    nx (state 785 n x y) (state 785 n (x - 1) y) (state 785 n (x + 1) y) (state 785 n x (y - 1))
      (state 785 n x (y + 1)) := rfl

lemma q_zero (x y : ℤ) : state 785 0 x y = decide (x = 0 ∧ y = 0) := rfl

/-- The pattern is symmetric under the reflection in the diagonal. -/
lemma q_symD (n : ℕ) : ∀ x y : ℤ, state 785 n x y = state 785 n y x := by
  induction n with
  | zero =>
    intro x y
    rw [q_zero, q_zero, decide_eq_decide]
    omega
  | succ n ih =>
    intro x y
    rw [q_succ, q_succ, ih x y, ih (x - 1) y, ih (x + 1) y, ih x (y - 1), ih x (y + 1)]
    unfold nx
    congr 1
    omega

/-- Time 1: every cell other than the origin and its four neighbours is ON. -/
lemma q_far1 : ∀ x y : ℤ, ((1 : ℤ) < x + y ∨ (1 : ℤ) < x - y ∨ (1 : ℤ) < y - x ∨ (1 : ℤ) < -x - y) → state 785 1 x y = true := by
  intro x y h
  rw [q_succ, q_zero, q_zero, q_zero, q_zero, q_zero,
    decide_eq_false (show ¬ (x = 0 ∧ y = 0) by omega),
    decide_eq_false (show ¬ (x - 1 = 0 ∧ y = 0) by omega),
    decide_eq_false (show ¬ (x + 1 = 0 ∧ y = 0) by omega),
    decide_eq_false (show ¬ (x = 0 ∧ y - 1 = 0) by omega),
    decide_eq_false (show ¬ (x = 0 ∧ y + 1 = 0) by omega)]
  decide

/-- An ON cell with four ON neighbours stays ON: the region outside the diamond is ON. -/
lemma q_farS (j : ℕ) : ∀ x y : ℤ, (((j : ℤ) + 1) < x + y ∨ ((j : ℤ) + 1) < x - y ∨ ((j : ℤ) + 1) < y - x ∨ ((j : ℤ) + 1) < -x - y) → state 785 (j + 1) x y = true := by
  induction j with
  | zero =>
    intro x y h
    exact q_far1 x y (by omega)
  | succ j ih =>
    intro x y h
    rw [q_succ, ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
      ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    decide

lemma q_far (t : ℕ) (ht : 1 ≤ t) (x y : ℤ) (h : ((t : ℤ) < x + y ∨ (t : ℤ) < x - y ∨ (t : ℤ) < y - x ∨ (t : ℤ) < -x - y)) : state 785 t x y = true := by
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  exact q_farS j x y (by omega)

/-- Odd to even time: every cell with `x + y` even flips (inside the next diamond). -/
lemma q_flip (t : ℕ) (ht : t % 2 = 1)
    (hO : (∀ x y : ℤ, ¬ ((t : ℤ) < x + y ∨ (t : ℤ) < x - y ∨ (t : ℤ) < y - x ∨ (t : ℤ) < -x - y) → (x + y) % 2 = 1 → state 785 t x y = false)) :
    ∀ x y : ℤ, ¬ ((t : ℤ) + 1 < x + y ∨ (t : ℤ) + 1 < x - y ∨ (t : ℤ) + 1 < y - x ∨ (t : ℤ) + 1 < -x - y) → (x + y) % 2 = 0 →
      state 785 (t + 1) x y = !state 785 t x y := by
  intro x y hf hp
  rw [q_succ]
  by_cases hg : ((t : ℤ) < x + y ∨ (t : ℤ) < x - y ∨ (t : ℤ) < y - x ∨ (t : ℤ) < -x - y)
  · rw [q_far t (by omega) x y hg]
    rcases (by omega : 0 < x ∨ x ≤ 0 ∧ 0 < y ∨ x < 0 ∧ y ≤ 0 ∨ x = 0 ∧ y ≤ 0) with h | h | h | h
    · rw [hO (x - 1) y (by omega) (by omega)]
      generalize state 785 t (x + 1) y = v0
      generalize state 785 t x (y - 1) = v1
      generalize state 785 t x (y + 1) = v2
      cases v0 <;> cases v1 <;> cases v2 <;> decide
    · rw [hO x (y - 1) (by omega) (by omega)]
      generalize state 785 t (x - 1) y = v0
      generalize state 785 t (x + 1) y = v1
      generalize state 785 t x (y + 1) = v2
      cases v0 <;> cases v1 <;> cases v2 <;> decide
    · rw [hO (x + 1) y (by omega) (by omega)]
      generalize state 785 t (x - 1) y = v0
      generalize state 785 t x (y - 1) = v1
      generalize state 785 t x (y + 1) = v2
      cases v0 <;> cases v1 <;> cases v2 <;> decide
    · rw [hO x (y + 1) (by omega) (by omega)]
      generalize state 785 t (x - 1) y = v0
      generalize state 785 t (x + 1) y = v1
      generalize state 785 t x (y - 1) = v2
      cases v0 <;> cases v1 <;> cases v2 <;> decide
  · rw [hO (x - 1) y (by omega) (by omega), hO (x + 1) y (by omega) (by omega),
      hO x (y - 1) (by omega) (by omega), hO x (y + 1) (by omega) (by omega)]
    generalize state 785 t x y = c
    cases c <;> decide

/-- Odd to even time: the (odd, odd) cells turn OFF. -/
lemma q_oo (t : ℕ) (ht : t % 2 = 1)
    (hO : (∀ x y : ℤ, ¬ ((t : ℤ) < x + y ∨ (t : ℤ) < x - y ∨ (t : ℤ) < y - x ∨ (t : ℤ) < -x - y) → (x + y) % 2 = 1 → state 785 t x y = false))
    (hE : (∀ x y : ℤ, ¬ ((t : ℤ) < x + y ∨ (t : ℤ) < x - y ∨ (t : ℤ) < y - x ∨ (t : ℤ) < -x - y) → x % 2 = 1 → y % 2 = 1 → state 785 t x y = true)) :
    ∀ x y : ℤ, ¬ ((t : ℤ) + 1 < x + y ∨ (t : ℤ) + 1 < x - y ∨ (t : ℤ) + 1 < y - x ∨ (t : ℤ) + 1 < -x - y) → x % 2 = 1 → y % 2 = 1 → state 785 (t + 1) x y = false := by
  intro x y hf hx hy
  have hc : state 785 t x y = true := by
    by_cases hg : ((t : ℤ) < x + y ∨ (t : ℤ) < x - y ∨ (t : ℤ) < y - x ∨ (t : ℤ) < -x - y)
    · exact q_far t (by omega) x y hg
    · exact hE x y hg hx hy
  have h := q_flip t ht hO x y hf (by omega)
  rw [hc] at h
  exact h.trans rfl

/-- Odd to even time: an (odd, even) cell is ON iff its two horizontal neighbours were equal. -/
lemma q_hor (t : ℕ) (ht : t % 2 = 1)
    (hO : (∀ x y : ℤ, ¬ ((t : ℤ) < x + y ∨ (t : ℤ) < x - y ∨ (t : ℤ) < y - x ∨ (t : ℤ) < -x - y) → (x + y) % 2 = 1 → state 785 t x y = false))
    (hE : (∀ x y : ℤ, ¬ ((t : ℤ) < x + y ∨ (t : ℤ) < x - y ∨ (t : ℤ) < y - x ∨ (t : ℤ) < -x - y) → x % 2 = 1 → y % 2 = 1 → state 785 t x y = true)) :
    ∀ x y : ℤ, x % 2 = 1 → y % 2 = 0 →
      state 785 (t + 1) x y = decide (state 785 t (x - 1) y = state 785 t (x + 1) y) := by
  intro x y hx hy
  rw [q_succ]
  by_cases hg : ((t : ℤ) < x + y ∨ (t : ℤ) < x - y ∨ (t : ℤ) < y - x ∨ (t : ℤ) < -x - y)
  · rw [q_far t (by omega) x y hg, q_far t (by omega) (x - 1) y (by omega),
      q_far t (by omega) (x + 1) y (by omega), q_far t (by omega) x (y - 1) (by omega),
      q_far t (by omega) x (y + 1) (by omega)]
    decide
  · have hd : state 785 t x (y - 1) = true := by
      by_cases hh : ((t : ℤ) < x + (y - 1) ∨ (t : ℤ) < x - (y - 1) ∨ (t : ℤ) < (y - 1) - x ∨ (t : ℤ) < -x - (y - 1))
      · exact q_far t (by omega) x (y - 1) hh
      · exact hE x (y - 1) hh hx (by omega)
    have hu : state 785 t x (y + 1) = true := by
      by_cases hh : ((t : ℤ) < x + (y + 1) ∨ (t : ℤ) < x - (y + 1) ∨ (t : ℤ) < (y + 1) - x ∨ (t : ℤ) < -x - (y + 1))
      · exact q_far t (by omega) x (y + 1) hh
      · exact hE x (y + 1) hh hx (by omega)
    rw [hO x y hg (by omega), hd, hu]
    generalize state 785 t (x - 1) y = l
    generalize state 785 t (x + 1) y = r
    cases l <;> cases r <;> decide

/-- Odd to even time: an (even, odd) cell is ON iff its two vertical neighbours were equal. -/
lemma q_ver (t : ℕ) (ht : t % 2 = 1)
    (hO : (∀ x y : ℤ, ¬ ((t : ℤ) < x + y ∨ (t : ℤ) < x - y ∨ (t : ℤ) < y - x ∨ (t : ℤ) < -x - y) → (x + y) % 2 = 1 → state 785 t x y = false))
    (hE : (∀ x y : ℤ, ¬ ((t : ℤ) < x + y ∨ (t : ℤ) < x - y ∨ (t : ℤ) < y - x ∨ (t : ℤ) < -x - y) → x % 2 = 1 → y % 2 = 1 → state 785 t x y = true)) :
    ∀ x y : ℤ, x % 2 = 0 → y % 2 = 1 →
      state 785 (t + 1) x y = decide (state 785 t x (y - 1) = state 785 t x (y + 1)) := by
  intro x y hx hy
  rw [q_succ]
  by_cases hg : ((t : ℤ) < x + y ∨ (t : ℤ) < x - y ∨ (t : ℤ) < y - x ∨ (t : ℤ) < -x - y)
  · rw [q_far t (by omega) x y hg, q_far t (by omega) (x - 1) y (by omega),
      q_far t (by omega) (x + 1) y (by omega), q_far t (by omega) x (y - 1) (by omega),
      q_far t (by omega) x (y + 1) (by omega)]
    decide
  · have hl : state 785 t (x - 1) y = true := by
      by_cases hh : ((t : ℤ) < (x - 1) + y ∨ (t : ℤ) < (x - 1) - y ∨ (t : ℤ) < y - (x - 1) ∨ (t : ℤ) < -(x - 1) - y)
      · exact q_far t (by omega) (x - 1) y hh
      · exact hE (x - 1) y hh (by omega) hy
    have hr : state 785 t (x + 1) y = true := by
      by_cases hh : ((t : ℤ) < (x + 1) + y ∨ (t : ℤ) < (x + 1) - y ∨ (t : ℤ) < y - (x + 1) ∨ (t : ℤ) < -(x + 1) - y)
      · exact q_far t (by omega) (x + 1) y hh
      · exact hE (x + 1) y hh (by omega) hy
    rw [hO x y hg (by omega), hl, hr]
    generalize state 785 t x (y - 1) = d
    generalize state 785 t x (y + 1) = u
    cases d <;> cases u <;> decide

/-- Two steps later the cells with `x + y` odd are OFF again. -/
lemma q_nextO (t : ℕ) (ht : t % 2 = 1)
    (hO : (∀ x y : ℤ, ¬ ((t : ℤ) < x + y ∨ (t : ℤ) < x - y ∨ (t : ℤ) < y - x ∨ (t : ℤ) < -x - y) → (x + y) % 2 = 1 → state 785 t x y = false))
    (hE : (∀ x y : ℤ, ¬ ((t : ℤ) < x + y ∨ (t : ℤ) < x - y ∨ (t : ℤ) < y - x ∨ (t : ℤ) < -x - y) → x % 2 = 1 → y % 2 = 1 → state 785 t x y = true)) :
    ∀ x y : ℤ, ¬ ((t : ℤ) + 2 < x + y ∨ (t : ℤ) + 2 < x - y ∨ (t : ℤ) + 2 < y - x ∨ (t : ℤ) + 2 < -x - y) → (x + y) % 2 = 1 → state 785 (t + 1 + 1) x y = false := by
  intro x y hf hp
  rw [q_succ]
  by_cases hg : ((t : ℤ) + 1 < x + y ∨ (t : ℤ) + 1 < x - y ∨ (t : ℤ) + 1 < y - x ∨ (t : ℤ) + 1 < -x - y)
  · rw [q_far (t + 1) (by omega) x y (by omega)]
    rcases (by omega : 0 < x ∨ x ≤ 0 ∧ 0 < y ∨ x < 0 ∧ y ≤ 0 ∨ x = 0 ∧ y ≤ 0) with h | h | h | h
    · have hq := q_flip t ht hO (x - 1) y (by omega) (by omega)
      rw [q_far t (by omega) (x - 1) y (by omega)] at hq
      rw [hq]
      generalize state 785 (t + 1) (x + 1) y = v0
      generalize state 785 (t + 1) x (y - 1) = v1
      generalize state 785 (t + 1) x (y + 1) = v2
      cases v0 <;> cases v1 <;> cases v2 <;> decide
    · have hq := q_flip t ht hO x (y - 1) (by omega) (by omega)
      rw [q_far t (by omega) x (y - 1) (by omega)] at hq
      rw [hq]
      generalize state 785 (t + 1) (x - 1) y = v0
      generalize state 785 (t + 1) (x + 1) y = v1
      generalize state 785 (t + 1) x (y + 1) = v2
      cases v0 <;> cases v1 <;> cases v2 <;> decide
    · have hq := q_flip t ht hO (x + 1) y (by omega) (by omega)
      rw [q_far t (by omega) (x + 1) y (by omega)] at hq
      rw [hq]
      generalize state 785 (t + 1) (x - 1) y = v0
      generalize state 785 (t + 1) x (y - 1) = v1
      generalize state 785 (t + 1) x (y + 1) = v2
      cases v0 <;> cases v1 <;> cases v2 <;> decide
    · have hq := q_flip t ht hO x (y + 1) (by omega) (by omega)
      rw [q_far t (by omega) x (y + 1) (by omega)] at hq
      rw [hq]
      generalize state 785 (t + 1) (x - 1) y = v0
      generalize state 785 (t + 1) (x + 1) y = v1
      generalize state 785 (t + 1) x (y - 1) = v2
      cases v0 <;> cases v1 <;> cases v2 <;> decide
  · rcases (by omega : x % 2 = 1 ∧ y % 2 = 0 ∨ x % 2 = 0 ∧ y % 2 = 1) with h | h
    · rw [q_hor t ht hO hE x y h.1 h.2, q_flip t ht hO (x - 1) y (by omega) (by omega),
        q_flip t ht hO (x + 1) y (by omega) (by omega),
        q_oo t ht hO hE x (y - 1) (by omega) (by omega) (by omega),
        q_oo t ht hO hE x (y + 1) (by omega) (by omega) (by omega)]
      generalize state 785 t (x - 1) y = l
      generalize state 785 t (x + 1) y = r
      cases l <;> cases r <;> decide
    · rw [q_ver t ht hO hE x y h.1 h.2, q_flip t ht hO x (y - 1) (by omega) (by omega),
        q_flip t ht hO x (y + 1) (by omega) (by omega),
        q_oo t ht hO hE (x - 1) y (by omega) (by omega) (by omega),
        q_oo t ht hO hE (x + 1) y (by omega) (by omega) (by omega)]
      generalize state 785 t x (y - 1) = d
      generalize state 785 t x (y + 1) = u
      cases d <;> cases u <;> decide

/-- Two steps later the (odd, odd) cells are ON again: around a 4-cycle an even number of the four
equalities hold. -/
lemma q_nextE (t : ℕ) (ht : t % 2 = 1)
    (hO : (∀ x y : ℤ, ¬ ((t : ℤ) < x + y ∨ (t : ℤ) < x - y ∨ (t : ℤ) < y - x ∨ (t : ℤ) < -x - y) → (x + y) % 2 = 1 → state 785 t x y = false))
    (hE : (∀ x y : ℤ, ¬ ((t : ℤ) < x + y ∨ (t : ℤ) < x - y ∨ (t : ℤ) < y - x ∨ (t : ℤ) < -x - y) → x % 2 = 1 → y % 2 = 1 → state 785 t x y = true)) :
    ∀ x y : ℤ, ¬ ((t : ℤ) + 2 < x + y ∨ (t : ℤ) + 2 < x - y ∨ (t : ℤ) + 2 < y - x ∨ (t : ℤ) + 2 < -x - y) → x % 2 = 1 → y % 2 = 1 → state 785 (t + 1 + 1) x y = true := by
  intro x y hf hx hy
  rw [q_succ, q_oo t ht hO hE x y (by omega) hx hy, q_ver t ht hO hE (x - 1) y (by omega) hy,
    q_ver t ht hO hE (x + 1) y (by omega) hy, q_hor t ht hO hE x (y - 1) hx (by omega),
    q_hor t ht hO hE x (y + 1) hx (by omega)]
  generalize state 785 t (x - 1) (y - 1) = p
  generalize state 785 t (x - 1) (y + 1) = q
  generalize state 785 t (x + 1) (y - 1) = r
  generalize state 785 t (x + 1) (y + 1) = s
  cases p <;> cases q <;> cases r <;> cases s <;> decide

/-- The invariant at every odd time. -/
lemma q_inv (m : ℕ) :
    (∀ x y : ℤ, ¬ (((2 * m + 1 : ℕ) : ℤ) < x + y ∨ ((2 * m + 1 : ℕ) : ℤ) < x - y ∨ ((2 * m + 1 : ℕ) : ℤ) < y - x ∨ ((2 * m + 1 : ℕ) : ℤ) < -x - y) → (x + y) % 2 = 1 → state 785 (2 * m + 1) x y = false) ∧
    (∀ x y : ℤ, ¬ (((2 * m + 1 : ℕ) : ℤ) < x + y ∨ ((2 * m + 1 : ℕ) : ℤ) < x - y ∨ ((2 * m + 1 : ℕ) : ℤ) < y - x ∨ ((2 * m + 1 : ℕ) : ℤ) < -x - y) → x % 2 = 1 → y % 2 = 1 → state 785 (2 * m + 1) x y = true) := by
  induction m with
  | zero =>
    constructor
    · intro x y hf hp
      rcases (by omega : (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · intro x y hf hx hy
      exfalso
      omega
  | succ m ih =>
    obtain ⟨hO, hE⟩ := ih
    have e : 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 := by ring
    rw [e]
    exact ⟨fun x y hf hp => q_nextO (2 * m + 1) (by omega) hO hE x y (by omega) hp,
      fun x y hf hx hy => q_nextE (2 * m + 1) (by omega) hO hE x y (by omega) hx hy⟩

/-- A diagonal cell with even coordinates that is ON at an odd time is ON two steps later. -/
lemma q_keep (t : ℕ) (ht : t % 2 = 1)
    (hO : (∀ x y : ℤ, ¬ ((t : ℤ) < x + y ∨ (t : ℤ) < x - y ∨ (t : ℤ) < y - x ∨ (t : ℤ) < -x - y) → (x + y) % 2 = 1 → state 785 t x y = false))
    (hE : (∀ x y : ℤ, ¬ ((t : ℤ) < x + y ∨ (t : ℤ) < x - y ∨ (t : ℤ) < y - x ∨ (t : ℤ) < -x - y) → x % 2 = 1 → y % 2 = 1 → state 785 t x y = true))
    (x : ℤ) (hx : x % 2 = 0) (h : state 785 t x x = true) : state 785 (t + 1 + 1) x x = true := by
  by_cases hf : ((t : ℤ) + 1 < x + x ∨ (t : ℤ) + 1 < x - x ∨ (t : ℤ) + 1 < x - x ∨ (t : ℤ) + 1 < -x - x)
  · exact q_far (t + 1 + 1) (by omega) x x (by omega)
  · have hc := q_flip t ht hO x x hf (by omega)
    rw [h] at hc
    have s1 : state 785 t x (x - 1 - 1) = state 785 t (x - 1 - 1) x := q_symD t _ _
    have s2 : state 785 t x (x + 1 + 1) = state 785 t (x + 1 + 1) x := q_symD t _ _
    have e1 : x - 1 + 1 = x := by ring
    have e2 : x + 1 - 1 = x := by ring
    rw [q_succ, hc, q_hor t ht hO hE (x - 1) x (by omega) hx, q_hor t ht hO hE (x + 1) x (by omega) hx,
      q_ver t ht hO hE x (x - 1) hx (by omega), q_ver t ht hO hE x (x + 1) hx (by omega), e1, e2, h, s1, s2]
    generalize state 785 t (x - 1 - 1) x = l
    generalize state 785 t (x + 1 + 1) x = r
    cases l <;> cases r <;> decide

/-- At every odd time from 5 on the whole diagonal is ON. -/
lemma q_diagO (m : ℕ) : ∀ i : ℤ, state 785 (2 * m + 5) i i = true := by
  induction m with
  | zero =>
    intro i
    by_cases hf : (5 : ℤ) < i + i ∨ (5 : ℤ) < -i - i
    · exact q_far (2 * 0 + 5) (by norm_num) i i (by omega)
    · have h1 : -2 ≤ i := by omega
      have h2 : i ≤ 2 := by omega
      interval_cases i <;> decide
  | succ m ih =>
    intro i
    rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with hi | hi
    · obtain ⟨hO, hE⟩ := q_inv (m + 2)
      have h0 : state 785 (2 * (m + 2) + 1) i i = true := by
        rw [show 2 * (m + 2) + 1 = 2 * m + 5 by ring]
        exact ih i
      have h := q_keep (2 * (m + 2) + 1) (by omega) hO hE i hi h0
      rw [show 2 * (m + 1) + 5 = 2 * (m + 2) + 1 + 1 + 1 by ring]
      exact h
    · obtain ⟨hO, hE⟩ := q_inv (m + 3)
      rw [show 2 * (m + 1) + 5 = 2 * (m + 3) + 1 by ring]
      by_cases hf : (((2 * (m + 3) + 1 : ℕ) : ℤ) < i + i ∨ ((2 * (m + 3) + 1 : ℕ) : ℤ) < i - i ∨ ((2 * (m + 3) + 1 : ℕ) : ℤ) < i - i ∨ ((2 * (m + 3) + 1 : ℕ) : ℤ) < -i - i)
      · exact q_far (2 * (m + 3) + 1) (by omega) i i hf
      · exact hE i i hf hi hi

/-- The diagonal at the time `n ≥ 5`: all ON for odd `n`, ON exactly outside the diamond for even `n`. -/
def qD (n : ℕ) (i : ℤ) : Prop :=
  n % 2 = 1 ∨ (n : ℤ) < 2 * i ∨ (n : ℤ) < -(2 * i)

instance (n : ℕ) (i : ℤ) : Decidable (qD n i) :=
  inferInstanceAs (Decidable (n % 2 = 1 ∨ (n : ℤ) < 2 * i ∨ (n : ℤ) < -(2 * i)))

lemma q_dall (j : ℕ) : ∀ i : ℤ, state 785 (j + 5) i i = decide (qD (j + 5) i) := by
  intro i
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [q_diagO m i, decide_eq_true (show qD (2 * m + 5) i by unfold qD; omega)]
  · by_cases hf : (((2 * m + 1 + 5 : ℕ) : ℤ) < i + i ∨ ((2 * m + 1 + 5 : ℕ) : ℤ) < i - i ∨ ((2 * m + 1 + 5 : ℕ) : ℤ) < i - i ∨ ((2 * m + 1 + 5 : ℕ) : ℤ) < -i - i)
    · rw [q_far (2 * m + 1 + 5) (by omega) i i hf,
        decide_eq_true (show qD (2 * m + 1 + 5) i by unfold qD; omega)]
    · obtain ⟨hO, hE⟩ := q_inv (m + 2)
      have h := q_flip (2 * (m + 2) + 1) (by omega) hO i i (by omega) (by omega)
      rw [show 2 * (m + 2) + 1 = 2 * m + 5 by ring, q_diagO m i] at h
      rw [show 2 * m + 1 + 5 = 2 * m + 5 + 1 by ring,
        decide_eq_false (show ¬ qD (2 * m + 5 + 1) i by unfold qD; omega)]
      exact h.trans rfl

lemma q_geo (N : ℕ) : ∑ k ∈ Finset.range N, 2 ^ k + 1 = 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

lemma q_low (n M : ℕ) (h : M ≤ n + 1) :
    ∑ k ∈ Finset.range (n + 1), (if k < M then 2 ^ k else 0) = ∑ k ∈ Finset.range M, 2 ^ k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

lemma q_high (n M : ℕ) (h : M ≤ n + 1) :
    ∑ k ∈ Finset.range (n + 1), (if k < M then 0 else 2 ^ k) + ∑ k ∈ Finset.range M, 2 ^ k =
      ∑ k ∈ Finset.range (n + 1), 2 ^ k := by
  rw [← q_low n M h, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp

/-- A digit string whose 1s are exactly at the places `n - i < M`. -/
lemma q_lowd (n M : ℕ) (h : M ≤ n + 1) :
    ∑ i ∈ Finset.range (n + 1), (if n - i < M then 2 ^ (n - i) else 0) + 1 = 2 ^ M := by
  have h1 : ∑ i ∈ Finset.range (n + 1), (if n - i < M then 2 ^ (n - i) else 0) =
      ∑ k ∈ Finset.range (n + 1), (if k < M then 2 ^ k else 0) := by
    rw [← Finset.sum_range_reflect (fun k => if k < M then 2 ^ k else 0) (n + 1)]
    rfl
  rw [h1, q_low n M h]
  exact q_geo M

/-- A digit string whose 0s are exactly at the places `n - i < M`. -/
lemma q_highd (n M : ℕ) (h : M ≤ n + 1) :
    ∑ i ∈ Finset.range (n + 1), (if n - i < M then 0 else 2 ^ (n - i)) + 2 ^ M = 2 ^ (n + 1) := by
  have h1 : ∑ i ∈ Finset.range (n + 1), (if n - i < M then 0 else 2 ^ (n - i)) =
      ∑ k ∈ Finset.range (n + 1), (if k < M then 0 else 2 ^ k) := by
    rw [← Finset.sum_range_reflect (fun k => if k < M then 0 else 2 ^ k) (n + 1)]
    rfl
  rw [h1]
  have h2 := q_high n M h
  have h3 := q_geo M
  have h4 := q_geo (n + 1)
  omega

/-- The digit sum in the natural numbers. -/
def dN (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state 785 n ((i : ℤ) - (n : ℤ)) ((i : ℤ) - (n : ℤ))).toNat * 2 ^ (n - i)

lemma a_eq (n : ℕ) : a n = (dN n : ℤ) := by
  unfold a digits dN
  push_cast
  first | rfl | done

/-- The digit sum at the time `n = 2 * m`, `m ≥ 3`. -/
lemma q_digE (n m : ℕ) (hn : n = 2 * m) (hm : 3 ≤ m) : dN n + 2 ^ (m + 1) = 2 ^ (n + 1) := by
  obtain ⟨j, hj⟩ : ∃ j, n = j + 5 := ⟨n - 5, by omega⟩
  have H : ∀ i : ℤ, state 785 n i i = decide (qD n i) := by
    rw [hj]
    exact q_dall j
  have e : ∀ i ∈ Finset.range (n + 1),
      (state 785 n ((i : ℤ) - (n : ℤ)) ((i : ℤ) - (n : ℤ))).toNat * 2 ^ (n - i) =
        (if n - i < m + 1 then 0 else 2 ^ (n - i)) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [H]
    by_cases hk : n - i < m + 1
    · rw [decide_eq_false (show ¬ qD n ((i : ℤ) - (n : ℤ)) by unfold qD; omega), if_pos hk]
      simp
    · rw [decide_eq_true (show qD n ((i : ℤ) - (n : ℤ)) by unfold qD; omega), if_neg hk]
      simp
  unfold dN
  rw [Finset.sum_congr rfl e]
  exact q_highd n (m + 1) (by omega)

/-- The digit sum at the time `n = 2 * m + 1`, `m ≥ 2`. -/
lemma q_digO (n m : ℕ) (hn : n = 2 * m + 1) (hm : 2 ≤ m) : dN n + 2 ^ (0) = 2 ^ (n + 1) := by
  obtain ⟨j, hj⟩ : ∃ j, n = j + 5 := ⟨n - 5, by omega⟩
  have H : ∀ i : ℤ, state 785 n i i = decide (qD n i) := by
    rw [hj]
    exact q_dall j
  have e : ∀ i ∈ Finset.range (n + 1),
      (state 785 n ((i : ℤ) - (n : ℤ)) ((i : ℤ) - (n : ℤ))).toNat * 2 ^ (n - i) =
        (if n - i < 0 then 0 else 2 ^ (n - i)) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [H]
    by_cases hk : n - i < 0
    · rw [decide_eq_false (show ¬ qD n ((i : ℤ) - (n : ℤ)) by unfold qD; omega), if_pos hk]
      simp
    · rw [decide_eq_true (show qD n ((i : ℤ) - (n : ℤ)) by unfold qD; omega), if_neg hk]
      simp
  unfold dN
  rw [Finset.sum_congr rfl e]
  exact q_highd n (0) (by omega)

lemma q_d_0 : dN 0 = 1 := by decide
lemma q_d_1 : dN 1 = 2 := by decide
lemma q_d_2 : dN 2 = 5 := by decide
lemma q_d_3 : dN 3 = 14 := by decide
lemma q_d_4 : dN 4 = 25 := by decide
lemma q_d_5 : dN 5 = 63 := by
  have h := q_digO 5 2 (by norm_num) (by norm_num)
  rw [show (2 : ℕ) ^ (0) = 1 by norm_num, show (2 : ℕ) ^ (5 + 1) = 64 by norm_num] at h
  generalize dN 5 = d at h ⊢
  omega
lemma q_d_6 : dN 6 = 112 := by
  have h := q_digE 6 3 (by norm_num) (by norm_num)
  rw [show (2 : ℕ) ^ (3 + 1) = 16 by norm_num, show (2 : ℕ) ^ (6 + 1) = 128 by norm_num] at h
  generalize dN 6 = d at h ⊢
  omega
lemma q_d_7 : dN 7 = 255 := by
  have h := q_digO 7 3 (by norm_num) (by norm_num)
  rw [show (2 : ℕ) ^ (0) = 1 by norm_num, show (2 : ℕ) ^ (7 + 1) = 256 by norm_num] at h
  generalize dN 7 = d at h ⊢
  omega
lemma q_d_8 : dN 8 = 480 := by
  have h := q_digE 8 4 (by norm_num) (by norm_num)
  rw [show (2 : ℕ) ^ (4 + 1) = 32 by norm_num, show (2 : ℕ) ^ (8 + 1) = 512 by norm_num] at h
  generalize dN 8 = d at h ⊢
  omega
lemma q_d_9 : dN 9 = 1023 := by
  have h := q_digO 9 4 (by norm_num) (by norm_num)
  rw [show (2 : ℕ) ^ (0) = 1 by norm_num, show (2 : ℕ) ^ (9 + 1) = 1024 by norm_num] at h
  generalize dN 9 = d at h ⊢
  omega
lemma a0 : a 0 = 1 := by
  have h := a_eq 0
  rw [q_d_0] at h
  exact_mod_cast h
lemma a1 : a 1 = 2 := by
  have h := a_eq 1
  rw [q_d_1] at h
  exact_mod_cast h
lemma a2 : a 2 = 5 := by
  have h := a_eq 2
  rw [q_d_2] at h
  exact_mod_cast h
lemma a3 : a 3 = 14 := by
  have h := a_eq 3
  rw [q_d_3] at h
  exact_mod_cast h
lemma a4 : a 4 = 25 := by
  have h := a_eq 4
  rw [q_d_4] at h
  exact_mod_cast h
lemma a5 : a 5 = 63 := by
  have h := a_eq 5
  rw [q_d_5] at h
  exact_mod_cast h
lemma a6 : a 6 = 112 := by
  have h := a_eq 6
  rw [q_d_6] at h
  exact_mod_cast h
lemma a7 : a 7 = 255 := by
  have h := a_eq 7
  rw [q_d_7] at h
  exact_mod_cast h
lemma a8 : a 8 = 480 := by
  have h := a_eq 8
  rw [q_d_8] at h
  exact_mod_cast h
lemma a9 : a 9 = 1023 := by
  have h := a_eq 9
  rw [q_d_9] at h
  exact_mod_cast h

lemma q_rh0_10 (j : ℕ) : dN (2 * j + 10) + 64 * 2 ^ j = 2048 * 2 ^ (2 * j) := by
  have h := q_digE (2 * j + 10) (j + 5) (by omega) (by omega)
  rw [show (2 : ℕ) ^ ((j + 5) + 1) = 64 * 2 ^ j by ring, show (2 : ℕ) ^ (2 * j + 10 + 1) = 2048 * 2 ^ (2 * j) by ring] at h
  exact h
lemma q_rh0_9 (j : ℕ) : dN (2 * j + 9) + 1 = 1024 * 2 ^ (2 * j) := by
  have h := q_digO (2 * j + 9) (j + 4) (by omega) (by omega)
  rw [show (2 : ℕ) ^ (0) = 1 by norm_num, show (2 : ℕ) ^ (2 * j + 9 + 1) = 1024 * 2 ^ (2 * j) by ring] at h
  exact h
lemma q_rh0_8 (j : ℕ) : dN (2 * j + 8) + 32 * 2 ^ j = 512 * 2 ^ (2 * j) := by
  have h := q_digE (2 * j + 8) (j + 4) (by omega) (by omega)
  rw [show (2 : ℕ) ^ ((j + 4) + 1) = 32 * 2 ^ j by ring, show (2 : ℕ) ^ (2 * j + 8 + 1) = 512 * 2 ^ (2 * j) by ring] at h
  exact h
lemma q_rh0_7 (j : ℕ) : dN (2 * j + 7) + 1 = 256 * 2 ^ (2 * j) := by
  have h := q_digO (2 * j + 7) (j + 3) (by omega) (by omega)
  rw [show (2 : ℕ) ^ (0) = 1 by norm_num, show (2 : ℕ) ^ (2 * j + 7 + 1) = 256 * 2 ^ (2 * j) by ring] at h
  exact h
lemma q_rh0_6 (j : ℕ) : dN (2 * j + 6) + 16 * 2 ^ j = 128 * 2 ^ (2 * j) := by
  have h := q_digE (2 * j + 6) (j + 3) (by omega) (by omega)
  rw [show (2 : ℕ) ^ ((j + 3) + 1) = 16 * 2 ^ j by ring, show (2 : ℕ) ^ (2 * j + 6 + 1) = 128 * 2 ^ (2 * j) by ring] at h
  exact h
lemma q_rh0_5 (j : ℕ) : dN (2 * j + 5) + 1 = 64 * 2 ^ (2 * j) := by
  have h := q_digO (2 * j + 5) (j + 2) (by omega) (by omega)
  rw [show (2 : ℕ) ^ (0) = 1 by norm_num, show (2 : ℕ) ^ (2 * j + 5 + 1) = 64 * 2 ^ (2 * j) by ring] at h
  exact h
lemma q_rec0 (j : ℕ) : a (2 * j + 10) = 2 * a (2 * j + 9) + 3 * a (2 * j + 8) - 6 * a (2 * j + 7) - 2 * a (2 * j + 6) + 4 * a (2 * j + 5) := by
  rw [a_eq, a_eq, a_eq, a_eq, a_eq, a_eq]
  have h10 := q_rh0_10 j
  have h9 := q_rh0_9 j
  have h8 := q_rh0_8 j
  have h7 := q_rh0_7 j
  have h6 := q_rh0_6 j
  have h5 := q_rh0_5 j
  generalize (2 : ℕ) ^ j = P at h10 h9 h8 h7 h6 h5
  generalize (2 : ℕ) ^ (2 * j) = Q at h10 h9 h8 h7 h6 h5
  generalize dN (2 * j + 10) = d10 at h10 ⊢
  generalize dN (2 * j + 9) = d9 at h9 ⊢
  generalize dN (2 * j + 8) = d8 at h8 ⊢
  generalize dN (2 * j + 7) = d7 at h7 ⊢
  generalize dN (2 * j + 6) = d6 at h6 ⊢
  generalize dN (2 * j + 5) = d5 at h5 ⊢
  linarith
lemma q_rh1_10 (j : ℕ) : dN (2 * j + 1 + 10) + 1 = 4096 * 2 ^ (2 * j) := by
  have h := q_digO (2 * j + 1 + 10) (j + 5) (by omega) (by omega)
  rw [show (2 : ℕ) ^ (0) = 1 by norm_num, show (2 : ℕ) ^ (2 * j + 1 + 10 + 1) = 4096 * 2 ^ (2 * j) by ring] at h
  exact h
lemma q_rh1_9 (j : ℕ) : dN (2 * j + 1 + 9) + 64 * 2 ^ j = 2048 * 2 ^ (2 * j) := by
  have h := q_digE (2 * j + 1 + 9) (j + 5) (by omega) (by omega)
  rw [show (2 : ℕ) ^ ((j + 5) + 1) = 64 * 2 ^ j by ring, show (2 : ℕ) ^ (2 * j + 1 + 9 + 1) = 2048 * 2 ^ (2 * j) by ring] at h
  exact h
lemma q_rh1_8 (j : ℕ) : dN (2 * j + 1 + 8) + 1 = 1024 * 2 ^ (2 * j) := by
  have h := q_digO (2 * j + 1 + 8) (j + 4) (by omega) (by omega)
  rw [show (2 : ℕ) ^ (0) = 1 by norm_num, show (2 : ℕ) ^ (2 * j + 1 + 8 + 1) = 1024 * 2 ^ (2 * j) by ring] at h
  exact h
lemma q_rh1_7 (j : ℕ) : dN (2 * j + 1 + 7) + 32 * 2 ^ j = 512 * 2 ^ (2 * j) := by
  have h := q_digE (2 * j + 1 + 7) (j + 4) (by omega) (by omega)
  rw [show (2 : ℕ) ^ ((j + 4) + 1) = 32 * 2 ^ j by ring, show (2 : ℕ) ^ (2 * j + 1 + 7 + 1) = 512 * 2 ^ (2 * j) by ring] at h
  exact h
lemma q_rh1_6 (j : ℕ) : dN (2 * j + 1 + 6) + 1 = 256 * 2 ^ (2 * j) := by
  have h := q_digO (2 * j + 1 + 6) (j + 3) (by omega) (by omega)
  rw [show (2 : ℕ) ^ (0) = 1 by norm_num, show (2 : ℕ) ^ (2 * j + 1 + 6 + 1) = 256 * 2 ^ (2 * j) by ring] at h
  exact h
lemma q_rh1_5 (j : ℕ) : dN (2 * j + 1 + 5) + 16 * 2 ^ j = 128 * 2 ^ (2 * j) := by
  have h := q_digE (2 * j + 1 + 5) (j + 3) (by omega) (by omega)
  rw [show (2 : ℕ) ^ ((j + 3) + 1) = 16 * 2 ^ j by ring, show (2 : ℕ) ^ (2 * j + 1 + 5 + 1) = 128 * 2 ^ (2 * j) by ring] at h
  exact h
lemma q_rec1 (j : ℕ) : a (2 * j + 1 + 10) = 2 * a (2 * j + 1 + 9) + 3 * a (2 * j + 1 + 8) - 6 * a (2 * j + 1 + 7) - 2 * a (2 * j + 1 + 6) + 4 * a (2 * j + 1 + 5) := by
  rw [a_eq, a_eq, a_eq, a_eq, a_eq, a_eq]
  have h10 := q_rh1_10 j
  have h9 := q_rh1_9 j
  have h8 := q_rh1_8 j
  have h7 := q_rh1_7 j
  have h6 := q_rh1_6 j
  have h5 := q_rh1_5 j
  generalize (2 : ℕ) ^ j = P at h10 h9 h8 h7 h6 h5
  generalize (2 : ℕ) ^ (2 * j) = Q at h10 h9 h8 h7 h6 h5
  generalize dN (2 * j + 1 + 10) = d10 at h10 ⊢
  generalize dN (2 * j + 1 + 9) = d9 at h9 ⊢
  generalize dN (2 * j + 1 + 8) = d8 at h8 ⊢
  generalize dN (2 * j + 1 + 7) = d7 at h7 ⊢
  generalize dN (2 * j + 1 + 6) = d6 at h6 ⊢
  generalize dN (2 * j + 1 + 5) = d5 at h5 ⊢
  linarith

/-- The recurrence, from index 10 on. -/
lemma q_rec (k : ℕ) : a (k + 10) = 2 * a (k + 9) + 3 * a (k + 8) - 6 * a (k + 7) - 2 * a (k + 6) + 4 * a (k + 5) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · exact q_rec0 j
  · exact q_rec1 j

/-- The closed form at even `n ≥ 6`. -/
lemma q_cloE (n : ℕ) (h2 : 4 < n) (hp : n % 2 = 0) :
    (a n : ℚ) = 2 ^ (n / 2 + 1) * (2 ^ (n / 2) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have e : 2 * m / 2 = m := by omega
  have h := q_digE (2 * m) m rfl (by omega)
  have h3 : ((dN (2 * m) : ℕ) : ℚ) + 2 ^ (m + 1) = 2 ^ (2 * m + 1) := by exact_mod_cast h
  rw [show (2 : ℚ) ^ (2 * m + 1) = 2 ^ (m + 1) * 2 ^ m by ring] at h3
  rw [a_eq, e, Int.cast_natCast,
    show (2 : ℚ) ^ (m + 1) * (2 ^ m - 1) = 2 ^ (m + 1) * 2 ^ m - 2 ^ (m + 1) by ring]
  linarith

/-- The closed form at odd `n ≥ 5`. -/
lemma q_cloO (n : ℕ) (h2 : 4 < n) (hp : n % 2 = 1) : a n = 2 ^ (n + 1) - 1 := by
  have h := q_digO n (n / 2) (by omega) (by omega)
  rw [show (2 : ℕ) ^ (0) = 1 by norm_num] at h
  have h3 : ((dN n : ℕ) : ℤ) + 1 = 2 ^ (n + 1) := by exact_mod_cast h
  rw [a_eq]
  linarith

end A290414Corrected

open OMA.S_oeis_a290414 A290414Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a290414.main := by
  refine ⟨?_, q_cloE, q_cloO, ?_⟩
  · have el : ∀ S : PowerSeries ℤ, S * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 - 2 * X ^ 2) : PowerSeries ℤ) =
        C (1 : ℤ) * (S * X ^ 0) + C (-2 : ℤ) * (S * X ^ 1) + C (-3 : ℤ) * (S * X ^ 2) + C (6 : ℤ) * (S * X ^ 3) + C (2 : ℤ) * (S * X ^ 4) + C (-4 : ℤ) * (S * X ^ 5) := by
      intro S
      simp only [map_neg, map_one, map_ofNat]
      ring
    have er : (1 - 2 * X ^ 2 + 4 * X ^ 3 - 4 * X ^ 4 + X ^ 5 - 3 * X ^ 6 + 6 * X ^ 8 - 4 * X ^ 9 : PowerSeries ℤ) =
        C (1 : ℤ) * X ^ 0 + C (-2 : ℤ) * X ^ 2 + C (4 : ℤ) * X ^ 3 + C (-4 : ℤ) * X ^ 4 + C (1 : ℤ) * X ^ 5 + C (-3 : ℤ) * X ^ 6 + C (6 : ℤ) * X ^ 8 + C (-4 : ℤ) * X ^ 9 := by
      simp only [map_neg, map_one, map_ofNat]
      ring
    rw [el, er]
    ext n
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
    rcases Nat.lt_or_ge n 10 with h | h
    · interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
      have e1 : m + 10 - 1 = m + 9 := by omega
      have e2 : m + 10 - 2 = m + 8 := by omega
      have e3 : m + 10 - 3 = m + 7 := by omega
      have e4 : m + 10 - 4 = m + 6 := by omega
      have e5 : m + 10 - 5 = m + 5 := by omega
      have e6 : m + 10 - 6 = m + 4 := by omega
      have e8 : m + 10 - 8 = m + 2 := by omega
      have e9 : m + 10 - 9 = m + 1 := by omega
      simp only [e1, e2, e3, e4, e5, e6, e8, e9]
      have hr := q_rec m
      norm_num [coeff_C]
      linarith
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
    have e1 : k + 10 - 1 = k + 9 := by omega
    have e2 : k + 10 - 2 = k + 8 := by omega
    have e3 : k + 10 - 3 = k + 7 := by omega
    have e4 : k + 10 - 4 = k + 6 := by omega
    have e5 : k + 10 - 5 = k + 5 := by omega
    rw [e1, e2, e3, e4, e5]
    exact q_rec k

