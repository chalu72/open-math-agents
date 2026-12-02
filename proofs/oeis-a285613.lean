import OMAStatements.S_oeis_a285613

import Mathlib

/-!
# OEIS A285613 (2D Rule 62, diagonal, base 10): recurrence for n > 4

The whole plane is described for every stage t >= 2: with `D = t - |x| - |y|`, cells with `D < 0` are
OFF, the layers `D = 0, 1` are ON and the inside is a checkerboard, with exceptions only on the axes.
One step is checked on an octant after proving the symmetries. The diagonal is a block of ones, which
gives the closed forms, the generating function and the recurrence for `n > 4`.
-/

namespace A285613Corrected
open OMA.S_oeis_a285613 PowerSeries

/-- The local rule: bit `c + 2 s` of 62, where `s` is the number of ON neighbours. -/
def nx62 (c l r d u : Bool) : Bool :=
  Nat.testBit 62 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma r62_succ (n : ℕ) (x y : ℤ) : state (n + 1) x y =
    nx62 (state n x y) (state n (x - 1) y) (state n (x + 1) y) (state n x (y - 1))
      (state n x (y + 1)) := rfl

/-- Inside of an arm of an axis: `r` is the stage modulo 4 and `d` the distance from the tip. -/
def A62 (r : ℕ) (d : ℤ) : Prop :=
  d = 0 ∨ d = 1 ∨ (r = 0 ∧ 6 ≤ d ∧ d % 2 = 0) ∨ (r = 1 ∧ (d = 4 ∨ (7 ≤ d ∧ d % 2 = 1))) ∨
    (r = 2 ∧ (d = 4 ∨ d = 5 ∨ (6 ≤ d ∧ d % 2 = 0))) ∨ (r = 3 ∧ 5 ≤ d ∧ d % 2 = 1)

/-- Off the axes: `d` is the depth inside the diamond and `s = x + y`. -/
def B62 (d s : ℤ) : Prop :=
  d = 0 ∨ d = 1 ∨ (2 ≤ d ∧ s % 2 = 0)

/-- The plane at stage `t ≥ 2`, with `D = t - |x| - |y|`.  Off the axes: ON on the two outer layers of the
diamond (`D = 0, 1`) and a static checkerboard (ON iff `x + y` is even) inside; OFF outside the diamond.
The origin is OFF.  On the four arms of the axes the two outer layers are ON as well, and the inside depends
on `t` modulo 4. -/
def P62 (t : ℕ) (x y : ℤ) : Prop :=
  (x ≠ 0 ∧ y ≠ 0 ∧ B62 ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) (x + y)) ∨
  ((x = 0 ∨ y = 0) ∧ (x ≠ 0 ∨ y ≠ 0) ∧ A62 (t % 4) ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)))

instance (r : ℕ) (d : ℤ) : Decidable (A62 r d) := by unfold A62; infer_instance
instance (d s : ℤ) : Decidable (B62 d s) := by unfold B62; infer_instance
instance (t : ℕ) (x y : ℤ) : Decidable (P62 t x y) := by unfold P62; infer_instance

lemma r62_ax_iff (t : ℕ) (x y : ℤ) (h0 : x = 0 ∨ y = 0) (h1 : x ≠ 0 ∨ y ≠ 0) :
    P62 t x y ↔ A62 (t % 4) ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) := by
  unfold P62
  constructor
  · rintro (⟨hx, hy, _⟩ | ⟨_, _, h⟩)
    · rcases h0 with h | h
      · exact absurd h hx
      · exact absurd h hy
    · exact h
  · intro h
    exact Or.inr ⟨h0, h1, h⟩

lemma r62_off_iff (t : ℕ) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) :
    P62 t x y ↔ B62 ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) (x + y) := by
  unfold P62
  constructor
  · rintro (⟨_, _, h⟩ | ⟨h0, _, _⟩)
    · exact h
    · rcases h0 with h | h
      · exact absurd h hx
      · exact absurd h hy
  · intro h
    exact Or.inl ⟨hx, hy, h⟩

/-- The origin is OFF. -/
lemma r62_org (t : ℕ) (x y : ℤ) (hx : x = 0) (hy : y = 0) : decide (P62 t x y) = false := by
  apply decide_eq_false
  unfold P62
  rintro (⟨h, _, _⟩ | ⟨_, h, _⟩)
  · exact h hx
  · rcases h with h | h
    · exact h hx
    · exact h hy

/-- An arm cell at a given distance from the tip, at a given stage modulo 4. -/
lemma r62_ax_val (t : ℕ) (x y : ℤ) (r : ℕ) (d : ℤ) (h0 : x = 0 ∨ y = 0) (h1 : x ≠ 0 ∨ y ≠ 0)
    (hr : t % 4 = r) (hd : (t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ) = d) :
    decide (P62 t x y) = decide (A62 r d) := by
  rw [decide_eq_decide, r62_ax_iff t x y h0 h1, hr, hd]

/-- Near the tip the arm does not depend on the stage. -/
lemma r62_ax_lo (t : ℕ) (x y : ℤ) (d : ℤ) (h0 : x = 0 ∨ y = 0) (h1 : x ≠ 0 ∨ y ≠ 0)
    (hd : (t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ) = d) (hl : d ≤ 3) :
    decide (P62 t x y) = decide (d = 0 ∨ d = 1) := by
  rw [decide_eq_decide, r62_ax_iff t x y h0 h1, hd]
  unfold A62
  omega

lemma r62_ax_neg (t : ℕ) (x y : ℤ) (h0 : x = 0 ∨ y = 0) (h1 : x ≠ 0 ∨ y ≠ 0)
    (hd : (t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ) < 0) : decide (P62 t x y) = false := by
  apply decide_eq_false
  rw [r62_ax_iff t x y h0 h1]
  unfold A62
  omega

/-- Far from the tip the arm depends only on the stage modulo 4 and on the parity of the distance. -/
lemma r62_ax_hi (t : ℕ) (x y : ℤ) (r : ℕ) (e : ℤ) (h0 : x = 0 ∨ y = 0) (h1 : x ≠ 0 ∨ y ≠ 0)
    (hr : t % 4 = r) (hd : 7 ≤ (t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ))
    (he : ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 2 = e) :
    decide (P62 t x y) = decide (A62 r (8 + e)) := by
  rw [decide_eq_decide, r62_ax_iff t x y h0 h1, hr]
  generalize (t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ) = D at hd he
  unfold A62
  omega

lemma r62_off_lo (t : ℕ) (x y : ℤ) (d : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hd : (t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ) = d) (hl : d ≤ 1) :
    decide (P62 t x y) = decide (0 ≤ d) := by
  rw [decide_eq_decide, r62_off_iff t x y hx hy, hd]
  unfold B62
  omega

lemma r62_off_neg (t : ℕ) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hd : (t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ) < 0) : decide (P62 t x y) = false := by
  apply decide_eq_false
  rw [r62_off_iff t x y hx hy]
  unfold B62
  omega

lemma r62_off_hi (t : ℕ) (x y : ℤ) (s : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hd : 2 ≤ (t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) (hs : (x + y) % 2 = s) :
    decide (P62 t x y) = decide (s = 0) := by
  rw [decide_eq_decide, r62_off_iff t x y hx hy]
  unfold B62
  omega

/-- Row 0: ON exactly at (0, 0). -/
def r62s0 (x y : ℤ) : Bool := decide (x = 0 ∧ y = 0)
/-- Row 1: ON exactly at (-1, 0), (0, -1), (0, 0), (0, 1), (1, 0). -/
def r62s1 (x y : ℤ) : Bool := decide ((x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = -1) ∨ (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))
/-- Row 2: ON exactly at (-2, 0), (-1, -1), (-1, 0), (-1, 1), (0, -2), (0, -1), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (2, 0). -/
def r62s2 (x y : ℤ) : Bool := decide ((x = -2 ∧ y = 0) ∨ (x = -1 ∧ y = -1) ∨ (x = -1 ∧ y = 0) ∨ (x = -1 ∧ y = 1) ∨ (x = 0 ∧ y = -2) ∨ (x = 0 ∧ y = -1) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = -1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 0))

lemma far_r62s0 (x y : ℤ) (h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : r62s0 x y = false :=
  decide_eq_false (by omega)

lemma far_r62s1 (x y : ℤ) (h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : r62s1 x y = false :=
  decide_eq_false (by omega)

lemma far_r62s2 (x y : ℤ) (h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : r62s2 x y = false :=
  decide_eq_false (by omega)

lemma step_r62s0_r62s1 (x y : ℤ) :
    nx62 (r62s0 x y) (r62s0 (x - 1) y) (r62s0 (x + 1) y) (r62s0 x (y - 1)) (r62s0 x (y + 1)) = r62s1 x y := by
  rcases (by omega : (x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) ∨
      (-3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_r62s0 x y (by omega), far_r62s0 (x - 1) y (by omega), far_r62s0 (x + 1) y (by omega),
      far_r62s0 x (y - 1) (by omega), far_r62s0 x (y + 1) (by omega), far_r62s1 x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma step_r62s1_r62s2 (x y : ℤ) :
    nx62 (r62s1 x y) (r62s1 (x - 1) y) (r62s1 (x + 1) y) (r62s1 x (y - 1)) (r62s1 x (y + 1)) = r62s2 x y := by
  rcases (by omega : (x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) ∨
      (-3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_r62s1 x y (by omega), far_r62s1 (x - 1) y (by omega), far_r62s1 (x + 1) y (by omega),
      far_r62s1 x (y - 1) (by omega), far_r62s1 x (y + 1) (by omega), far_r62s2 x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma r62_st0 : state 0 = r62s0 := by
  funext x y
  rfl

lemma r62_st1 : state 1 = r62s1 := by
  funext x y
  rw [r62_succ, r62_st0]
  exact step_r62s0_r62s1 x y

lemma r62_st2 : state 2 = r62s2 := by
  funext x y
  rw [r62_succ, r62_st1]
  exact step_r62s1_r62s2 x y

/-- Row 2 has the general shape. -/
lemma r62s2_eq (x y : ℤ) : r62s2 x y = decide (P62 2 x y) := by
  rcases (by omega : (x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) ∨
      (-2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_r62s2 x y h]
    exact (decide_eq_false (by unfold P62 A62 B62; omega)).symm
  · interval_cases x <;> interval_cases y <;> decide

lemma r62_L_zz_4 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 0) (hy : y = 0)
    (hd : (t : ℤ) = 2) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = 0 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  rw [r62_org t x y (by omega) (by omega),
    r62_ax_lo t (x - 1) y 1 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t x (y - 1) 1 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
    r62_org (t + 1) x y (by omega) (by omega)]
  decide

lemma r62_L_zz_5 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 0) (hy : y = 0)
    (hd : (t : ℤ) = 3) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = 0 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  rw [r62_org t x y (by omega) (by omega),
    r62_ax_lo t (x - 1) y 2 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t (x + 1) y 2 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t x (y - 1) 2 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t x (y + 1) 2 (by omega) (by omega) (by omega) (by omega),
    r62_org (t + 1) x y (by omega) (by omega)]
  decide

lemma r62_L_zz_6 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 0) (hy : y = 0)
    (hd : (t : ℤ) = 4) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = 0 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  rw [r62_org t x y (by omega) (by omega),
    r62_ax_lo t (x - 1) y 3 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t (x + 1) y 3 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t x (y - 1) 3 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t x (y + 1) 3 (by omega) (by omega) (by omega) (by omega),
    r62_org (t + 1) x y (by omega) (by omega)]
  decide

lemma r62_L_zz_7 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 0) (hy : y = 0)
    (hd : (t : ℤ) = 5) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = 0 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  have s0 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases s0 with s0 | s0 | s0 | s0
  · exfalso; omega
  · rw [r62_org t x y (by omega) (by omega),
      r62_ax_val t (x - 1) y 1 4 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x + 1) y 1 4 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t x (y - 1) 1 4 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t x (y + 1) 1 4 (by omega) (by omega) (by omega) (by omega),
      r62_org (t + 1) x y (by omega) (by omega)]
    decide
  · exfalso; omega
  · exfalso; omega

lemma r62_L_zz_8 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 0) (hy : y = 0)
    (hd : (t : ℤ) = 6) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = 0 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  have s0 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases s0 with s0 | s0 | s0 | s0
  · exfalso; omega
  · exfalso; omega
  · rw [r62_org t x y (by omega) (by omega),
      r62_ax_val t (x - 1) y 2 5 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x + 1) y 2 5 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t x (y - 1) 2 5 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t x (y + 1) 2 5 (by omega) (by omega) (by omega) (by omega),
      r62_org (t + 1) x y (by omega) (by omega)]
    decide
  · exfalso; omega

lemma r62_L_zz_9 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 0) (hy : y = 0)
    (hd : (t : ℤ) = 7) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = 0 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  have s0 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases s0 with s0 | s0 | s0 | s0
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · rw [r62_org t x y (by omega) (by omega),
      r62_ax_val t (x - 1) y 3 6 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x + 1) y 3 6 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t x (y - 1) 3 6 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t x (y + 1) 3 6 (by omega) (by omega) (by omega) (by omega),
      r62_org (t + 1) x y (by omega) (by omega)]
    decide

lemma r62_L_zz_10 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 0) (hy : y = 0)
    (hd : 8 ≤ (t : ℤ)) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = 0 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  have s0 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases s0 with s0 | s0 | s0 | s0
  · rw [r62_org t x y (by omega) (by omega),
      r62_ax_hi t (x - 1) y 0 1 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_ax_hi t (x + 1) y 0 1 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_ax_hi t x (y - 1) 0 1 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_ax_hi t x (y + 1) 0 1 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_org (t + 1) x y (by omega) (by omega)]
    decide
  · rw [r62_org t x y (by omega) (by omega),
      r62_ax_hi t (x - 1) y 1 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_ax_hi t (x + 1) y 1 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_ax_hi t x (y - 1) 1 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_ax_hi t x (y + 1) 1 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_org (t + 1) x y (by omega) (by omega)]
    decide
  · rw [r62_org t x y (by omega) (by omega),
      r62_ax_hi t (x - 1) y 2 1 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_ax_hi t (x + 1) y 2 1 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_ax_hi t x (y - 1) 2 1 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_ax_hi t x (y + 1) 2 1 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_org (t + 1) x y (by omega) (by omega)]
    decide
  · rw [r62_org t x y (by omega) (by omega),
      r62_ax_hi t (x - 1) y 3 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_ax_hi t (x + 1) y 3 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_ax_hi t x (y - 1) 3 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_ax_hi t x (y + 1) 3 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_org (t + 1) x y (by omega) (by omega)]
    decide

lemma r62_R_zz (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 0) (hy : y = 0) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have hc : ((t : ℤ) ≤ -2) ∨ ((t : ℤ) = -1) ∨ ((t : ℤ) = 0) ∨ ((t : ℤ) = 1) ∨ ((t : ℤ) = 2) ∨ ((t : ℤ) = 3) ∨ ((t : ℤ) = 4) ∨ ((t : ℤ) = 5) ∨ ((t : ℤ) = 6) ∨ ((t : ℤ) = 7) ∨ (8 ≤ (t : ℤ)) := by omega
  rcases hc with hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact r62_L_zz_4 t ht x y hx hy hd
  · exact r62_L_zz_5 t ht x y hx hy hd
  · exact r62_L_zz_6 t ht x y hx hy hd
  · exact r62_L_zz_7 t ht x y hx hy hd
  · exact r62_L_zz_8 t ht x y hx hy hd
  · exact r62_L_zz_9 t ht x y hx hy hd
  · exact r62_L_zz_10 t ht x y hx hy hd

lemma r62_L_cz_3 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 1) (hy : y = 0)
    (hd : (t : ℤ) - 1 = 1) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = 1 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 0 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 2 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  rw [r62_ax_lo t x y 1 (by omega) (by omega) (by omega) (by omega),
    r62_org t (x - 1) y (by omega) (by omega),
    r62_ax_lo t (x + 1) y 0 (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo (t + 1) x y 2 (by omega) (by omega) (by omega) (by omega)]
  decide

lemma r62_L_cz_4 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 1) (hy : y = 0)
    (hd : (t : ℤ) - 1 = 2) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = 1 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 0 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 2 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  rw [r62_ax_lo t x y 2 (by omega) (by omega) (by omega) (by omega),
    r62_org t (x - 1) y (by omega) (by omega),
    r62_ax_lo t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t x (y - 1) 1 (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo (t + 1) x y 3 (by omega) (by omega) (by omega) (by omega)]
  decide

lemma r62_L_cz_5 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 1) (hy : y = 0)
    (hd : (t : ℤ) - 1 = 3) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = 1 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 0 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 2 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  have s0 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases s0 with s0 | s0 | s0 | s0
  · rw [r62_ax_lo t x y 3 (by omega) (by omega) (by omega) (by omega),
      r62_org t (x - 1) y (by omega) (by omega),
      r62_ax_lo t (x + 1) y 2 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 1 4 (by omega) (by omega) (by omega) (by omega)]
    decide
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

lemma r62_L_cz_6 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 1) (hy : y = 0)
    (hd : (t : ℤ) - 1 = 4) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = 1 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 0 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 2 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  have s0 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases s0 with s0 | s0 | s0 | s0
  · exfalso; omega
  · rw [r62_ax_val t x y 1 4 (by omega) (by omega) (by omega) (by omega),
      r62_org t (x - 1) y (by omega) (by omega),
      r62_ax_lo t (x + 1) y 3 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 2 5 (by omega) (by omega) (by omega) (by omega)]
    decide
  · exfalso; omega
  · exfalso; omega

lemma r62_L_cz_7 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 1) (hy : y = 0)
    (hd : (t : ℤ) - 1 = 5) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = 1 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 0 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 2 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  have s0 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases s0 with s0 | s0 | s0 | s0
  · exfalso; omega
  · exfalso; omega
  · rw [r62_ax_val t x y 2 5 (by omega) (by omega) (by omega) (by omega),
      r62_org t (x - 1) y (by omega) (by omega),
      r62_ax_val t (x + 1) y 2 4 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 3 6 (by omega) (by omega) (by omega) (by omega)]
    decide
  · exfalso; omega

lemma r62_L_cz_8 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 1) (hy : y = 0)
    (hd : (t : ℤ) - 1 = 6) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = 1 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 0 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 2 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  have s0 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases s0 with s0 | s0 | s0 | s0
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · rw [r62_ax_val t x y 3 6 (by omega) (by omega) (by omega) (by omega),
      r62_org t (x - 1) y (by omega) (by omega),
      r62_ax_val t (x + 1) y 3 5 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 0 7 (by omega) (by omega) (by omega) (by omega)]
    decide

lemma r62_L_cz_9 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 1) (hy : y = 0)
    (hd : (t : ℤ) - 1 = 7) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = 1 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 0 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 2 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  have s0 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases s0 with s0 | s0 | s0 | s0
  · rw [r62_ax_val t x y 0 7 (by omega) (by omega) (by omega) (by omega),
      r62_org t (x - 1) y (by omega) (by omega),
      r62_ax_val t (x + 1) y 0 6 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 1 8 (by omega) (by omega) (by omega) (by omega)]
    decide
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

lemma r62_L_cz_10 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 1) (hy : y = 0)
    (hd : 8 ≤ (t : ℤ) - 1) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = 1 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 0 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 2 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  have s0 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases s0 with s0 | s0 | s0 | s0
  · rw [r62_ax_hi t x y 0 1 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_org t (x - 1) y (by omega) (by omega),
      r62_ax_hi t (x + 1) y 0 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_hi (t + 1) x y 1 0 (by omega) (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_ax_hi t x y 1 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_org t (x - 1) y (by omega) (by omega),
      r62_ax_hi t (x + 1) y 1 1 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_hi (t + 1) x y 2 1 (by omega) (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_ax_hi t x y 2 1 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_org t (x - 1) y (by omega) (by omega),
      r62_ax_hi t (x + 1) y 2 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_hi (t + 1) x y 3 0 (by omega) (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_ax_hi t x y 3 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_org t (x - 1) y (by omega) (by omega),
      r62_ax_hi t (x + 1) y 3 1 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_hi (t + 1) x y 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)]
    decide

lemma r62_R_cz (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 1) (hy : y = 0) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have hc : ((t : ℤ) - 1 ≤ -2) ∨ ((t : ℤ) - 1 = -1) ∨ ((t : ℤ) - 1 = 0) ∨ ((t : ℤ) - 1 = 1) ∨ ((t : ℤ) - 1 = 2) ∨ ((t : ℤ) - 1 = 3) ∨ ((t : ℤ) - 1 = 4) ∨ ((t : ℤ) - 1 = 5) ∨ ((t : ℤ) - 1 = 6) ∨ ((t : ℤ) - 1 = 7) ∨ (8 ≤ (t : ℤ) - 1) := by omega
  rcases hc with hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact r62_L_cz_3 t ht x y hx hy hd
  · exact r62_L_cz_4 t ht x y hx hy hd
  · exact r62_L_cz_5 t ht x y hx hy hd
  · exact r62_L_cz_6 t ht x y hx hy hd
  · exact r62_L_cz_7 t ht x y hx hy hd
  · exact r62_L_cz_8 t ht x y hx hy hd
  · exact r62_L_cz_9 t ht x y hx hy hd
  · exact r62_L_cz_10 t ht x y hx hy hd

lemma r62_L_pz_0 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : y = 0)
    (hd : (t : ℤ) - x ≤ -2) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  rw [r62_ax_neg t x y (by omega) (by omega) (by omega),
    r62_ax_neg t (x - 1) y (by omega) (by omega) (by omega),
    r62_ax_neg t (x + 1) y (by omega) (by omega) (by omega),
    r62_off_neg t x (y - 1) (by omega) (by omega) (by omega),
    r62_off_neg t x (y + 1) (by omega) (by omega) (by omega),
    r62_ax_neg (t + 1) x y (by omega) (by omega) (by omega)]
  decide

lemma r62_L_pz_1 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : y = 0)
    (hd : (t : ℤ) - x = -1) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  rw [r62_ax_lo t x y (-1) (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t (x - 1) y 0 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t (x + 1) y (-2) (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t x (y - 1) (-2) (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t x (y + 1) (-2) (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
  decide

lemma r62_L_pz_2 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : y = 0)
    (hd : (t : ℤ) - x = 0) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  rw [r62_ax_lo t x y 0 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t (x - 1) y 1 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t (x + 1) y (-1) (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t x (y - 1) (-1) (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t x (y + 1) (-1) (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo (t + 1) x y 1 (by omega) (by omega) (by omega) (by omega)]
  decide

lemma r62_L_pz_3 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : y = 0)
    (hd : (t : ℤ) - x = 1) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  rw [r62_ax_lo t x y 1 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t (x - 1) y 2 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t (x + 1) y 0 (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo (t + 1) x y 2 (by omega) (by omega) (by omega) (by omega)]
  decide

lemma r62_L_pz_4 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : y = 0)
    (hd : (t : ℤ) - x = 2) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  rw [r62_ax_lo t x y 2 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t (x - 1) y 3 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t x (y - 1) 1 (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo (t + 1) x y 3 (by omega) (by omega) (by omega) (by omega)]
  decide

lemma r62_L_pz_5 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : y = 0)
    (hd : (t : ℤ) - x = 3) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  have s0 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases s0 with s0 | s0 | s0 | s0
  · rw [r62_ax_lo t x y 3 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x - 1) y 0 4 (by omega) (by omega) (by omega) (by omega),
      r62_ax_lo t (x + 1) y 2 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 1 4 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_ax_lo t x y 3 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x - 1) y 1 4 (by omega) (by omega) (by omega) (by omega),
      r62_ax_lo t (x + 1) y 2 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 2 4 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_ax_lo t x y 3 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x - 1) y 2 4 (by omega) (by omega) (by omega) (by omega),
      r62_ax_lo t (x + 1) y 2 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 3 4 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_ax_lo t x y 3 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x - 1) y 3 4 (by omega) (by omega) (by omega) (by omega),
      r62_ax_lo t (x + 1) y 2 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 0 4 (by omega) (by omega) (by omega) (by omega)]
    decide

lemma r62_L_pz_6 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : y = 0)
    (hd : (t : ℤ) - x = 4) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  have s0 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases s0 with s0 | s0 | s0 | s0
  · rw [r62_ax_val t x y 0 4 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x - 1) y 0 5 (by omega) (by omega) (by omega) (by omega),
      r62_ax_lo t (x + 1) y 3 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 1 5 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_ax_val t x y 1 4 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x - 1) y 1 5 (by omega) (by omega) (by omega) (by omega),
      r62_ax_lo t (x + 1) y 3 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 2 5 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_ax_val t x y 2 4 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x - 1) y 2 5 (by omega) (by omega) (by omega) (by omega),
      r62_ax_lo t (x + 1) y 3 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 3 5 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_ax_val t x y 3 4 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x - 1) y 3 5 (by omega) (by omega) (by omega) (by omega),
      r62_ax_lo t (x + 1) y 3 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 0 5 (by omega) (by omega) (by omega) (by omega)]
    decide

lemma r62_L_pz_7 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : y = 0)
    (hd : (t : ℤ) - x = 5) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  have s0 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases s0 with s0 | s0 | s0 | s0
  · rw [r62_ax_val t x y 0 5 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x - 1) y 0 6 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x + 1) y 0 4 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 1 6 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_ax_val t x y 1 5 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x - 1) y 1 6 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x + 1) y 1 4 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 2 6 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_ax_val t x y 2 5 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x - 1) y 2 6 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x + 1) y 2 4 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 3 6 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_ax_val t x y 3 5 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x - 1) y 3 6 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x + 1) y 3 4 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 0 6 (by omega) (by omega) (by omega) (by omega)]
    decide

lemma r62_L_pz_8 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : y = 0)
    (hd : (t : ℤ) - x = 6) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  have s0 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases s0 with s0 | s0 | s0 | s0
  · rw [r62_ax_val t x y 0 6 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x - 1) y 0 7 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x + 1) y 0 5 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 1 7 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_ax_val t x y 1 6 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x - 1) y 1 7 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x + 1) y 1 5 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 2 7 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_ax_val t x y 2 6 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x - 1) y 2 7 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x + 1) y 2 5 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 3 7 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_ax_val t x y 3 6 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x - 1) y 3 7 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x + 1) y 3 5 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 0 7 (by omega) (by omega) (by omega) (by omega)]
    decide

lemma r62_L_pz_9 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : y = 0)
    (hd : (t : ℤ) - x = 7) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  have s0 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases s0 with s0 | s0 | s0 | s0
  · rw [r62_ax_val t x y 0 7 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x - 1) y 0 8 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x + 1) y 0 6 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 1 8 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_ax_val t x y 1 7 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x - 1) y 1 8 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x + 1) y 1 6 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 2 8 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_ax_val t x y 2 7 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x - 1) y 2 8 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x + 1) y 2 6 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 3 8 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_ax_val t x y 3 7 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x - 1) y 3 8 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x + 1) y 3 6 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val (t + 1) x y 0 8 (by omega) (by omega) (by omega) (by omega)]
    decide

lemma r62_L_pz_10 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : y = 0)
    (hd : 8 ≤ (t : ℤ) - x) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  have s0 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases s0 with s0 | s0 | s0 | s0
  · have s1 : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
    rcases s1 with s1 | s1
    · rw [r62_ax_hi t x y 0 0 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi t (x - 1) y 0 1 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi t (x + 1) y 0 1 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t x (y - 1) 1 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi (t + 1) x y 1 1 (by omega) (by omega) (by omega) (by omega) (by omega)]
      decide
    · rw [r62_ax_hi t x y 0 1 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi t (x - 1) y 0 0 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi t (x + 1) y 0 0 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi (t + 1) x y 1 0 (by omega) (by omega) (by omega) (by omega) (by omega)]
      decide
  · have s1 : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
    rcases s1 with s1 | s1
    · rw [r62_ax_hi t x y 1 1 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi t (x - 1) y 1 0 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi t (x + 1) y 1 0 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t x (y - 1) 1 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi (t + 1) x y 2 0 (by omega) (by omega) (by omega) (by omega) (by omega)]
      decide
    · rw [r62_ax_hi t x y 1 0 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi t (x - 1) y 1 1 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi t (x + 1) y 1 1 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi (t + 1) x y 2 1 (by omega) (by omega) (by omega) (by omega) (by omega)]
      decide
  · have s1 : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
    rcases s1 with s1 | s1
    · rw [r62_ax_hi t x y 2 0 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi t (x - 1) y 2 1 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi t (x + 1) y 2 1 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t x (y - 1) 1 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi (t + 1) x y 3 1 (by omega) (by omega) (by omega) (by omega) (by omega)]
      decide
    · rw [r62_ax_hi t x y 2 1 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi t (x - 1) y 2 0 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi t (x + 1) y 2 0 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi (t + 1) x y 3 0 (by omega) (by omega) (by omega) (by omega) (by omega)]
      decide
  · have s1 : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
    rcases s1 with s1 | s1
    · rw [r62_ax_hi t x y 3 1 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi t (x - 1) y 3 0 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi t (x + 1) y 3 0 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t x (y - 1) 1 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi (t + 1) x y 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)]
      decide
    · rw [r62_ax_hi t x y 3 0 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi t (x - 1) y 3 1 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi t (x + 1) y 3 1 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi (t + 1) x y 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)]
      decide

lemma r62_R_pz (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : y = 0) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have hc : ((t : ℤ) - x ≤ -2) ∨ ((t : ℤ) - x = -1) ∨ ((t : ℤ) - x = 0) ∨ ((t : ℤ) - x = 1) ∨ ((t : ℤ) - x = 2) ∨ ((t : ℤ) - x = 3) ∨ ((t : ℤ) - x = 4) ∨ ((t : ℤ) - x = 5) ∨ ((t : ℤ) - x = 6) ∨ ((t : ℤ) - x = 7) ∨ (8 ≤ (t : ℤ) - x) := by omega
  rcases hc with hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd
  · exact r62_L_pz_0 t ht x y hx hy hd
  · exact r62_L_pz_1 t ht x y hx hy hd
  · exact r62_L_pz_2 t ht x y hx hy hd
  · exact r62_L_pz_3 t ht x y hx hy hd
  · exact r62_L_pz_4 t ht x y hx hy hd
  · exact r62_L_pz_5 t ht x y hx hy hd
  · exact r62_L_pz_6 t ht x y hx hy hd
  · exact r62_L_pz_7 t ht x y hx hy hd
  · exact r62_L_pz_8 t ht x y hx hy hd
  · exact r62_L_pz_9 t ht x y hx hy hd
  · exact r62_L_pz_10 t ht x y hx hy hd

lemma r62_L_cc_2 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 1) (hy : y = 1)
    (hd : (t : ℤ) - 1 - 1 = 0) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = 1 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 0 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 2 := by omega
  have ay0 : (y.natAbs : ℤ) = 1 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 0 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 2 := by omega
  rw [r62_off_lo t x y 0 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t (x - 1) y 1 (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t (x + 1) y (-1) (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t x (y - 1) 1 (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t x (y + 1) (-1) (by omega) (by omega) (by omega) (by omega),
    r62_off_lo (t + 1) x y 1 (by omega) (by omega) (by omega) (by omega)]
  decide

lemma r62_L_cc_3 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 1) (hy : y = 1)
    (hd : (t : ℤ) - 1 - 1 = 1) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = 1 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 0 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 2 := by omega
  have ay0 : (y.natAbs : ℤ) = 1 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 0 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 2 := by omega
  rw [r62_off_lo t x y 1 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t (x - 1) y 2 (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t (x + 1) y 0 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t x (y - 1) 2 (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
    r62_off_hi (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
  decide

lemma r62_L_cc_4 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 1) (hy : y = 1)
    (hd : (t : ℤ) - 1 - 1 = 2) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = 1 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 0 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 2 := by omega
  have ay0 : (y.natAbs : ℤ) = 1 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 0 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 2 := by omega
  rw [r62_off_hi t x y 0 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t (x - 1) y 3 (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t x (y - 1) 3 (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
    r62_off_hi (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
  decide

lemma r62_L_cc_5 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 1) (hy : y = 1)
    (hd : (t : ℤ) - 1 - 1 = 3) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = 1 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 0 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 2 := by omega
  have ay0 : (y.natAbs : ℤ) = 1 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 0 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 2 := by omega
  have s0 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases s0 with s0 | s0 | s0 | s0
  · exfalso; omega
  · rw [r62_off_hi t x y 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x - 1) y 1 4 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t x (y - 1) 1 4 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
    decide
  · exfalso; omega
  · exfalso; omega

lemma r62_L_cc_6 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 1) (hy : y = 1)
    (hd : (t : ℤ) - 1 - 1 = 4) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = 1 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 0 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 2 := by omega
  have ay0 : (y.natAbs : ℤ) = 1 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 0 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 2 := by omega
  have s0 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases s0 with s0 | s0 | s0 | s0
  · exfalso; omega
  · exfalso; omega
  · rw [r62_off_hi t x y 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x - 1) y 2 5 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t x (y - 1) 2 5 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
    decide
  · exfalso; omega

lemma r62_L_cc_7 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 1) (hy : y = 1)
    (hd : (t : ℤ) - 1 - 1 = 5) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = 1 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 0 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 2 := by omega
  have ay0 : (y.natAbs : ℤ) = 1 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 0 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 2 := by omega
  have s0 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases s0 with s0 | s0 | s0 | s0
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · rw [r62_off_hi t x y 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t (x - 1) y 3 6 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t x (y - 1) 3 6 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
    decide

lemma r62_L_cc_8 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 1) (hy : y = 1)
    (hd : 6 ≤ (t : ℤ) - 1 - 1) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = 1 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 0 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 2 := by omega
  have ay0 : (y.natAbs : ℤ) = 1 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 0 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 2 := by omega
  have s0 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases s0 with s0 | s0 | s0 | s0
  · rw [r62_off_hi t x y 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_hi t (x - 1) y 0 1 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_hi t x (y - 1) 0 1 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_off_hi t x y 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_hi t (x - 1) y 1 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_hi t x (y - 1) 1 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_off_hi t x y 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_hi t (x - 1) y 2 1 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_hi t x (y - 1) 2 1 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_off_hi t x y 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_hi t (x - 1) y 3 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_hi t x (y - 1) 3 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
    decide

lemma r62_R_cc (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : x = 1) (hy : y = 1) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have hc : ((t : ℤ) - 1 - 1 ≤ -2) ∨ ((t : ℤ) - 1 - 1 = -1) ∨ ((t : ℤ) - 1 - 1 = 0) ∨ ((t : ℤ) - 1 - 1 = 1) ∨ ((t : ℤ) - 1 - 1 = 2) ∨ ((t : ℤ) - 1 - 1 = 3) ∨ ((t : ℤ) - 1 - 1 = 4) ∨ ((t : ℤ) - 1 - 1 = 5) ∨ (6 ≤ (t : ℤ) - 1 - 1) := by omega
  rcases hc with hd | hd | hd | hd | hd | hd | hd | hd | hd
  · exfalso; omega
  · exfalso; omega
  · exact r62_L_cc_2 t ht x y hx hy hd
  · exact r62_L_cc_3 t ht x y hx hy hd
  · exact r62_L_cc_4 t ht x y hx hy hd
  · exact r62_L_cc_5 t ht x y hx hy hd
  · exact r62_L_cc_6 t ht x y hx hy hd
  · exact r62_L_cc_7 t ht x y hx hy hd
  · exact r62_L_cc_8 t ht x y hx hy hd

lemma r62_L_pc_0 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : y = 1)
    (hd : (t : ℤ) - x - 1 ≤ -2) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 1 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 0 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 2 := by omega
  rw [r62_off_neg t x y (by omega) (by omega) (by omega),
    r62_off_neg t (x - 1) y (by omega) (by omega) (by omega),
    r62_off_neg t (x + 1) y (by omega) (by omega) (by omega),
    r62_ax_neg t x (y - 1) (by omega) (by omega) (by omega),
    r62_off_neg t x (y + 1) (by omega) (by omega) (by omega),
    r62_off_neg (t + 1) x y (by omega) (by omega) (by omega)]
  decide

lemma r62_L_pc_1 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : y = 1)
    (hd : (t : ℤ) - x - 1 = -1) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 1 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 0 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 2 := by omega
  rw [r62_off_lo t x y (-1) (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t (x - 1) y 0 (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t (x + 1) y (-2) (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t x (y + 1) (-2) (by omega) (by omega) (by omega) (by omega),
    r62_off_lo (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
  decide

lemma r62_L_pc_2 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : y = 1)
    (hd : (t : ℤ) - x - 1 = 0) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 1 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 0 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 2 := by omega
  rw [r62_off_lo t x y 0 (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t (x - 1) y 1 (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t (x + 1) y (-1) (by omega) (by omega) (by omega) (by omega),
    r62_ax_lo t x (y - 1) 1 (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t x (y + 1) (-1) (by omega) (by omega) (by omega) (by omega),
    r62_off_lo (t + 1) x y 1 (by omega) (by omega) (by omega) (by omega)]
  decide

lemma r62_L_pc_3 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : y = 1)
    (hd : (t : ℤ) - x - 1 = 1) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 1 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 0 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 2 := by omega
  have s0 : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases s0 with s0 | s0
  · rw [r62_off_lo t x y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x - 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_lo t (x + 1) y 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_lo t x (y - 1) 2 (by omega) (by omega) (by omega) (by omega),
      r62_off_lo t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_off_lo t x y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x - 1) y 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_lo t (x + 1) y 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_lo t x (y - 1) 2 (by omega) (by omega) (by omega) (by omega),
      r62_off_lo t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 1 (by omega) (by omega) (by omega) (by omega)]
    decide

lemma r62_L_pc_4 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : y = 1)
    (hd : (t : ℤ) - x - 1 = 2) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 1 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 0 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 2 := by omega
  have s0 : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases s0 with s0 | s0
  · rw [r62_off_hi t x y 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x - 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_lo t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_lo t x (y - 1) 3 (by omega) (by omega) (by omega) (by omega),
      r62_off_lo t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_off_hi t x y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x - 1) y 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_lo t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_lo t x (y - 1) 3 (by omega) (by omega) (by omega) (by omega),
      r62_off_lo t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 1 (by omega) (by omega) (by omega) (by omega)]
    decide

lemma r62_L_pc_5 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : y = 1)
    (hd : (t : ℤ) - x - 1 = 3) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 1 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 0 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 2 := by omega
  have s0 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases s0 with s0 | s0 | s0 | s0
  · rw [r62_off_hi t x y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x - 1) y 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x + 1) y 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t x (y - 1) 0 4 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 1 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_off_hi t x y 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x - 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t x (y - 1) 1 4 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_off_hi t x y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x - 1) y 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x + 1) y 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t x (y - 1) 2 4 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 1 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_off_hi t x y 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x - 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t x (y - 1) 3 4 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
    decide

lemma r62_L_pc_6 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : y = 1)
    (hd : (t : ℤ) - x - 1 = 4) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 1 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 0 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 2 := by omega
  have s0 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases s0 with s0 | s0 | s0 | s0
  · rw [r62_off_hi t x y 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x - 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t x (y - 1) 0 5 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_off_hi t x y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x - 1) y 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x + 1) y 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t x (y - 1) 1 5 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 1 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_off_hi t x y 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x - 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t x (y - 1) 2 5 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_off_hi t x y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x - 1) y 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x + 1) y 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t x (y - 1) 3 5 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 1 (by omega) (by omega) (by omega) (by omega)]
    decide

lemma r62_L_pc_7 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : y = 1)
    (hd : (t : ℤ) - x - 1 = 5) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 1 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 0 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 2 := by omega
  have s0 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases s0 with s0 | s0 | s0 | s0
  · rw [r62_off_hi t x y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x - 1) y 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x + 1) y 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t x (y - 1) 0 6 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 1 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_off_hi t x y 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x - 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t x (y - 1) 1 6 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_off_hi t x y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x - 1) y 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x + 1) y 0 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t x (y - 1) 2 6 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 1 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_off_hi t x y 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x - 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_ax_val t x (y - 1) 3 6 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
    decide

lemma r62_L_pc_8 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : y = 1)
    (hd : 6 ≤ (t : ℤ) - x - 1) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 1 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 0 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 2 := by omega
  have s0 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases s0 with s0 | s0 | s0 | s0
  · have s1 : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
    rcases s1 with s1 | s1
    · rw [r62_off_hi t x y 0 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t (x - 1) y 1 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi t x (y - 1) 0 1 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
      decide
    · rw [r62_off_hi t x y 1 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t (x - 1) y 0 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t (x + 1) y 0 (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi t x (y - 1) 0 0 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi (t + 1) x y 1 (by omega) (by omega) (by omega) (by omega)]
      decide
  · have s1 : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
    rcases s1 with s1 | s1
    · rw [r62_off_hi t x y 0 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t (x - 1) y 1 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi t x (y - 1) 1 0 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
      decide
    · rw [r62_off_hi t x y 1 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t (x - 1) y 0 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t (x + 1) y 0 (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi t x (y - 1) 1 1 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi (t + 1) x y 1 (by omega) (by omega) (by omega) (by omega)]
      decide
  · have s1 : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
    rcases s1 with s1 | s1
    · rw [r62_off_hi t x y 0 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t (x - 1) y 1 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi t x (y - 1) 2 1 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
      decide
    · rw [r62_off_hi t x y 1 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t (x - 1) y 0 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t (x + 1) y 0 (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi t x (y - 1) 2 0 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi (t + 1) x y 1 (by omega) (by omega) (by omega) (by omega)]
      decide
  · have s1 : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
    rcases s1 with s1 | s1
    · rw [r62_off_hi t x y 0 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t (x - 1) y 1 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi t x (y - 1) 3 0 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
      decide
    · rw [r62_off_hi t x y 1 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t (x - 1) y 0 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t (x + 1) y 0 (by omega) (by omega) (by omega) (by omega),
        r62_ax_hi t x (y - 1) 3 1 (by omega) (by omega) (by omega) (by omega) (by omega),
        r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
        r62_off_hi (t + 1) x y 1 (by omega) (by omega) (by omega) (by omega)]
      decide

lemma r62_R_pc (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : y = 1) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have hc : ((t : ℤ) - x - 1 ≤ -2) ∨ ((t : ℤ) - x - 1 = -1) ∨ ((t : ℤ) - x - 1 = 0) ∨ ((t : ℤ) - x - 1 = 1) ∨ ((t : ℤ) - x - 1 = 2) ∨ ((t : ℤ) - x - 1 = 3) ∨ ((t : ℤ) - x - 1 = 4) ∨ ((t : ℤ) - x - 1 = 5) ∨ (6 ≤ (t : ℤ) - x - 1) := by omega
  rcases hc with hd | hd | hd | hd | hd | hd | hd | hd | hd
  · exact r62_L_pc_0 t ht x y hx hy hd
  · exact r62_L_pc_1 t ht x y hx hy hd
  · exact r62_L_pc_2 t ht x y hx hy hd
  · exact r62_L_pc_3 t ht x y hx hy hd
  · exact r62_L_pc_4 t ht x y hx hy hd
  · exact r62_L_pc_5 t ht x y hx hy hd
  · exact r62_L_pc_6 t ht x y hx hy hd
  · exact r62_L_pc_7 t ht x y hx hy hd
  · exact r62_L_pc_8 t ht x y hx hy hd

lemma r62_L_pp_0 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hd : (t : ℤ) - x - y ≤ -2) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = y := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = y - 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = y + 1 := by omega
  rw [r62_off_neg t x y (by omega) (by omega) (by omega),
    r62_off_neg t (x - 1) y (by omega) (by omega) (by omega),
    r62_off_neg t (x + 1) y (by omega) (by omega) (by omega),
    r62_off_neg t x (y - 1) (by omega) (by omega) (by omega),
    r62_off_neg t x (y + 1) (by omega) (by omega) (by omega),
    r62_off_neg (t + 1) x y (by omega) (by omega) (by omega)]
  decide

lemma r62_L_pp_1 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hd : (t : ℤ) - x - y = -1) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = y := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = y - 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = y + 1 := by omega
  rw [r62_off_lo t x y (-1) (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t (x - 1) y 0 (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t (x + 1) y (-2) (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t x (y + 1) (-2) (by omega) (by omega) (by omega) (by omega),
    r62_off_lo (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
  decide

lemma r62_L_pp_2 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hd : (t : ℤ) - x - y = 0) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = y := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = y - 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = y + 1 := by omega
  rw [r62_off_lo t x y 0 (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t (x - 1) y 1 (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t (x + 1) y (-1) (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t x (y - 1) 1 (by omega) (by omega) (by omega) (by omega),
    r62_off_lo t x (y + 1) (-1) (by omega) (by omega) (by omega) (by omega),
    r62_off_lo (t + 1) x y 1 (by omega) (by omega) (by omega) (by omega)]
  decide

lemma r62_L_pp_3 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hd : (t : ℤ) - x - y = 1) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = y := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = y - 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = y + 1 := by omega
  have s0 : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases s0 with s0 | s0
  · rw [r62_off_lo t x y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x - 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_lo t (x + 1) y 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_lo t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_off_lo t x y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x - 1) y 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_lo t (x + 1) y 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_lo t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 1 (by omega) (by omega) (by omega) (by omega)]
    decide

lemma r62_L_pp_4 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hd : (t : ℤ) - x - y = 2) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = y := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = y - 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = y + 1 := by omega
  have s0 : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases s0 with s0 | s0
  · rw [r62_off_hi t x y 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x - 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_lo t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_lo t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_off_hi t x y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x - 1) y 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_lo t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_lo t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 1 (by omega) (by omega) (by omega) (by omega)]
    decide

lemma r62_L_pp_5 (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hd : 3 ≤ (t : ℤ) - x - y) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = y := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = y - 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = y + 1 := by omega
  have s0 : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases s0 with s0 | s0
  · rw [r62_off_hi t x y 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x - 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x + 1) y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 0 (by omega) (by omega) (by omega) (by omega)]
    decide
  · rw [r62_off_hi t x y 1 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x - 1) y 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t (x + 1) y 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y - 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi t x (y + 1) 0 (by omega) (by omega) (by omega) (by omega),
      r62_off_hi (t + 1) x y 1 (by omega) (by omega) (by omega) (by omega)]
    decide

lemma r62_R_pp (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hx : 2 ≤ x) (hy : 2 ≤ y) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have hc : ((t : ℤ) - x - y ≤ -2) ∨ ((t : ℤ) - x - y = -1) ∨ ((t : ℤ) - x - y = 0) ∨ ((t : ℤ) - x - y = 1) ∨ ((t : ℤ) - x - y = 2) ∨ (3 ≤ (t : ℤ) - x - y) := by omega
  rcases hc with hd | hd | hd | hd | hd | hd
  · exact r62_L_pp_0 t ht x y hx hy hd
  · exact r62_L_pp_1 t ht x y hx hy hd
  · exact r62_L_pp_2 t ht x y hx hy hd
  · exact r62_L_pp_3 t ht x y hx hy hd
  · exact r62_L_pp_4 t ht x y hx hy hd
  · exact r62_L_pp_5 t ht x y hx hy hd

lemma nx62_lr (c l r d u : Bool) : nx62 c l r d u = nx62 c r l d u := by
  cases c <;> cases l <;> cases r <;> cases d <;> cases u <;> rfl

lemma nx62_tr (c l r d u : Bool) : nx62 c l r d u = nx62 c d u l r := by
  cases c <;> cases l <;> cases r <;> cases d <;> cases u <;> rfl

/-- The configuration is symmetric under the reflection `x ↦ -x`. -/
lemma r62_neg (t : ℕ) : ∀ x y : ℤ, state t (-x) y = state t x y := by
  induction t with
  | zero =>
    intro x y
    show decide (-x = 0 ∧ y = 0) = decide (x = 0 ∧ y = 0)
    rw [decide_eq_decide]
    omega
  | succ t ih =>
    intro x y
    rw [r62_succ, r62_succ, ih x y, ih x (y - 1), ih x (y + 1),
      show -x - 1 = -(x + 1) by ring, show -x + 1 = -(x - 1) by ring, ih (x + 1) y, ih (x - 1) y]
    exact nx62_lr _ _ _ _ _

/-- The configuration is symmetric under the transposition `(x, y) ↦ (y, x)`. -/
lemma r62_swap (t : ℕ) : ∀ x y : ℤ, state t y x = state t x y := by
  induction t with
  | zero =>
    intro x y
    show decide (y = 0 ∧ x = 0) = decide (x = 0 ∧ y = 0)
    rw [decide_eq_decide]
    omega
  | succ t ih =>
    intro x y
    rw [r62_succ, r62_succ, ih x y, ih x (y - 1), ih x (y + 1), ih (x - 1) y, ih (x + 1) y]
    exact nx62_tr _ _ _ _ _

lemma P62_neg (t : ℕ) (x y : ℤ) : P62 t (-x) y ↔ P62 t x y := by
  have e : (-x + y) % 2 = (x + y) % 2 := by omega
  unfold P62 B62
  rw [Int.natAbs_neg, e, neg_ne_zero, neg_eq_zero]

lemma P62_swap (t : ℕ) (x y : ℤ) : P62 t y x ↔ P62 t x y := by
  have e1 : (t : ℤ) - (y.natAbs : ℤ) - (x.natAbs : ℤ) = (t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ) := by
    ring
  have e2 : y + x = x + y := by ring
  unfold P62
  rw [e1, e2]
  tauto

/-- Two functions on the plane with both symmetries agree if they agree on the octant `0 ≤ y ≤ x`. -/
lemma r62_ext (f g : ℤ → ℤ → Bool) (hf1 : ∀ x y, f (-x) y = f x y) (hf2 : ∀ x y, f y x = f x y)
    (hg1 : ∀ x y, g (-x) y = g x y) (hg2 : ∀ x y, g y x = g x y)
    (h : ∀ x y, 0 ≤ y → y ≤ x → f x y = g x y) : ∀ x y, f x y = g x y := by
  have q : ∀ x y, 0 ≤ x → 0 ≤ y → f x y = g x y := by
    intro x y hx hy
    rcases le_total y x with hxy | hxy
    · exact h x y hy hxy
    · exact ((hf2 y x).trans (h y x hx hxy)).trans (hg2 y x).symm
  have q2 : ∀ x y, 0 ≤ y → f x y = g x y := by
    intro x y hy
    rcases le_total 0 x with hx | hx
    · exact q x y hx hy
    · exact ((hf1 x y).symm.trans (q (-x) y (by omega) hy)).trans (hg1 x y)
  intro x y
  rcases le_total 0 y with hy | hy
  · exact q2 x y hy
  · have ef : f x (-y) = f x y := ((hf2 (-y) x).trans (hf1 y x)).trans (hf2 y x).symm
    have eg : g x (-y) = g x y := ((hg2 (-y) x).trans (hg1 y x)).trans (hg2 y x).symm
    exact (ef.symm.trans (q2 x (-y) (by omega))).trans eg

/-- One step of the automaton on the octant `0 ≤ y ≤ x`, in terms of the predicate. -/
lemma r62_local (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) (hy0 : 0 ≤ y) (hxy : y ≤ x) :
    nx62 (decide (P62 t x y)) (decide (P62 t (x - 1) y)) (decide (P62 t (x + 1) y))
      (decide (P62 t x (y - 1))) (decide (P62 t x (y + 1))) = decide (P62 (t + 1) x y) := by
  have hc : (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (2 ≤ x ∧ y = 0) ∨ (x = 1 ∧ y = 1) ∨
      (2 ≤ x ∧ y = 1) ∨ (2 ≤ x ∧ 2 ≤ y) := by omega
  rcases hc with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact r62_R_zz t ht x y hx hy
  · exact r62_R_cz t ht x y hx hy
  · exact r62_R_pz t ht x y hx hy
  · exact r62_R_cc t ht x y hx hy
  · exact r62_R_pc t ht x y hx hy
  · exact r62_R_pp t ht x y hx hy

/-- The whole plane at every stage `t ≥ 2`. -/
lemma r62_rows (t : ℕ) : ∀ x y : ℤ, state (t + 2) x y = decide (P62 (t + 2) x y) := by
  induction t with
  | zero =>
    intro x y
    show state 2 x y = decide (P62 2 x y)
    rw [r62_st2]
    exact r62s2_eq x y
  | succ t ih =>
    have key : ∀ x y : ℤ, state (t + 2 + 1) x y = decide (P62 (t + 2 + 1) x y) := by
      apply r62_ext (state (t + 2 + 1)) (fun x y => decide (P62 (t + 2 + 1) x y))
        (r62_neg _) (r62_swap _)
        (fun x y => decide_eq_decide.mpr (P62_neg _ x y))
        (fun x y => decide_eq_decide.mpr (P62_swap _ x y))
      intro x y hy hxy
      show state (t + 2 + 1) x y = decide (P62 (t + 2 + 1) x y)
      rw [r62_succ, ih x y, ih (x - 1) y, ih (x + 1) y, ih x (y - 1), ih x (y + 1)]
      exact r62_local (t + 2) (by omega) x y hy hxy
    exact key

/-- Splitting off a single digit place `c` from a sum of selected digits. -/
lemma r62_split (n c : ℕ) (hc : c ≤ n) (A : ℕ → Prop) [DecidablePred A] (w : ℕ → ℤ) (hA : ¬ A c) :
    ∑ j ∈ Finset.range (n + 1), (if A j ∨ j = c then w j else 0) =
      ∑ j ∈ Finset.range (n + 1), (if A j then w j else 0) + w c := by
  have h : ∀ j ∈ Finset.range (n + 1), (if A j ∨ j = c then w j else 0) =
      (if A j then w j else 0) + (if j = c then w j else 0) := by
    intro j _
    by_cases h1 : j = c
    · subst h1
      rw [if_pos (Or.inr rfl), if_neg hA, if_pos rfl, zero_add]
    · by_cases h2 : A j
      · rw [if_pos (Or.inl h2), if_pos h2, if_neg h1, add_zero]
      · rw [if_neg (by tauto), if_neg h2, if_neg h1, add_zero]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_range.mpr (by omega))]

/-- The diagonal from the origin: cell `(j, j)` is ON iff `1 ≤ j ≤ n / 2`. -/
lemma r62_diag (n : ℕ) (hn : 2 ≤ n) (j : ℕ) :
    state n (j : ℤ) (j : ℤ) = decide (1 ≤ j ∧ 2 * j ≤ n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [r62_rows m]
  by_cases hh : 1 ≤ j ∧ 2 * j ≤ m + 2
  · rw [decide_eq_true hh, decide_eq_true (show P62 (m + 2) (j : ℤ) (j : ℤ) by unfold P62 A62 B62; omega)]
  · rw [decide_eq_false hh, decide_eq_false (show ¬ P62 (m + 2) (j : ℤ) (j : ℤ) by unfold P62 A62 B62; omega)]

/-- A block of ones at the places `1, ..., h` of a digit string of length `n + 1`. -/
lemma r62_block (n h : ℕ) (hh : h ≤ n) :
    9 * ∑ j ∈ Finset.range (n + 1), (if 1 ≤ j ∧ j ≤ h then (10 : ℤ) ^ (n - j) else 0) =
      10 ^ n - 10 ^ (n - h) := by
  induction h with
  | zero =>
    have e : ∀ j ∈ Finset.range (n + 1), (if 1 ≤ j ∧ j ≤ 0 then (10 : ℤ) ^ (n - j) else 0) = 0 := by
      intro j _
      rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl e, Finset.sum_const_zero]
    simp
  | succ h ih =>
    have e : ∀ j ∈ Finset.range (n + 1), (if 1 ≤ j ∧ j ≤ h + 1 then (10 : ℤ) ^ (n - j) else 0) =
        (if (1 ≤ j ∧ j ≤ h) ∨ j = h + 1 then (10 : ℤ) ^ (n - j) else 0) := by
      intro j _
      by_cases h1 : 1 ≤ j ∧ j ≤ h + 1
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
    rw [Finset.sum_congr rfl e,
      r62_split n (h + 1) hh (fun j => 1 ≤ j ∧ j ≤ h) (fun j => (10 : ℤ) ^ (n - j)) (by omega)]
    have ih2 := ih (by omega)
    have p : (10 : ℤ) ^ (n - h) = 10 * 10 ^ (n - (h + 1)) := by
      rw [show n - h = (n - (h + 1)) + 1 by omega, pow_succ]
      ring
    linarith

lemma r62_a (n : ℕ) (hn : 2 ≤ n) : 9 * a n = 10 ^ n - 10 ^ (n - n / 2) := by
  have e : ∀ j ∈ Finset.range (n + 1),
      ((state n (j : ℤ) (j : ℤ)).toNat : ℤ) * 10 ^ (n - j) =
        (if 1 ≤ j ∧ j ≤ n / 2 then (10 : ℤ) ^ (n - j) else 0) := by
    intro j _
    rw [r62_diag n hn j]
    by_cases hh : 1 ≤ j ∧ j ≤ n / 2
    · rw [if_pos hh, decide_eq_true (show 1 ≤ j ∧ 2 * j ≤ n by omega)]
      simp
    · rw [if_neg hh, decide_eq_false (show ¬ (1 ≤ j ∧ 2 * j ≤ n) by omega)]
      simp
  unfold a
  rw [Finset.sum_congr rfl e]
  exact r62_block n (n / 2) (by omega)

/-- Closed forms, multiplied out. -/
lemma r62_cf (k : ℕ) : 9 * a (2 * k + 2) = 100 * 100 ^ k - 10 * 10 ^ k ∧
    9 * a (2 * k + 3) = 1000 * 100 ^ k - 100 * 10 ^ k := by
  have h1 := r62_a (2 * k + 2) (by omega)
  have h2 := r62_a (2 * k + 3) (by omega)
  rw [show 2 * k + 2 - (2 * k + 2) / 2 = k + 1 by omega] at h1
  rw [show 2 * k + 3 - (2 * k + 3) / 2 = k + 2 by omega] at h2
  have p1 : (10 : ℤ) ^ (2 * k + 2) = 100 * 100 ^ k := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  have p2 : (10 : ℤ) ^ (2 * k + 3) = 1000 * 100 ^ k := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  have p3 : (10 : ℤ) ^ (k + 1) = 10 * 10 ^ k := by ring
  have p4 : (10 : ℤ) ^ (k + 2) = 100 * 10 ^ k := by ring
  rw [p1, p3] at h1
  rw [p2, p4] at h2
  exact ⟨h1, h2⟩

lemma r62_a0 : a 0 = 1 := by decide
lemma r62_a1 : a 1 = 10 := by decide
lemma r62_a2 : a 2 = 10 := by
  have h := (r62_cf 0).1
  norm_num at h
  omega
lemma r62_a3 : a 3 = 100 := by
  have h := (r62_cf 0).2
  norm_num at h
  omega
lemma r62_a4 : a 4 = 1100 := by
  have h := (r62_cf 1).1
  norm_num at h
  omega

/-- The recurrence, from index 5 on. -/
lemma r62_rec (m : ℕ) : a (m + 5) = 10 * a (m + 4) + 10 * a (m + 3) - 100 * a (m + 2) := by
  obtain ⟨k, hk⟩ : ∃ k, m = 2 * k ∨ m = 2 * k + 1 := ⟨m / 2, by omega⟩
  have c0 := r62_cf k
  have c1 := r62_cf (k + 1)
  have c2 := r62_cf (k + 2)
  have q1 : (100 : ℤ) ^ (k + 1) = 100 * 100 ^ k := by ring
  have q2 : (100 : ℤ) ^ (k + 2) = 10000 * 100 ^ k := by ring
  have q3 : (10 : ℤ) ^ (k + 1) = 10 * 10 ^ k := by ring
  have q4 : (10 : ℤ) ^ (k + 2) = 100 * 10 ^ k := by ring
  rw [q1, q3] at c1
  rw [q2, q4] at c2
  rcases hk with rfl | rfl
  · have e1 : 2 * k + 5 = 2 * (k + 1) + 3 := by ring
    have e2 : 2 * k + 4 = 2 * (k + 1) + 2 := by ring
    rw [e1, e2]
    linarith [c0.1, c0.2, c1.1, c1.2]
  · have e1 : 2 * k + 1 + 5 = 2 * (k + 2) + 2 := by ring
    have e2 : 2 * k + 1 + 4 = 2 * (k + 1) + 3 := by ring
    have e3 : 2 * k + 1 + 3 = 2 * (k + 1) + 2 := by ring
    have e4 : 2 * k + 1 + 2 = 2 * k + 3 := by ring
    rw [e1, e2, e3, e4]
    linarith [c0.2, c1.1, c1.2, c2.1]

end A285613Corrected

open OMA.S_oeis_a285613 A285613Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a285613.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have el : ∀ S : PowerSeries ℤ, S * ((1 - 10 * X) * (1 - 10 * X ^ 2) : PowerSeries ℤ) =
        C (1 : ℤ) * (S * X ^ 0) + C (-10 : ℤ) * (S * X ^ 1) + C (-10 : ℤ) * (S * X ^ 2) +
          C (100 : ℤ) * (S * X ^ 3) := by
      intro S
      simp only [map_neg, map_one, map_ofNat]
      ring
    have er : (1 - 100 * X ^ 2 + 1000 * X ^ 4 : PowerSeries ℤ) =
        C (1 : ℤ) * X ^ 0 + C (-100 : ℤ) * X ^ 2 + C (1000 : ℤ) * X ^ 4 := by
      simp only [map_neg, map_one, map_ofNat]
      ring
    rw [el, er]
    ext n
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
    rcases Nat.lt_or_ge n 5 with h | h
    · interval_cases n <;> norm_num [r62_a0, r62_a1, r62_a2, r62_a3, r62_a4]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have e1 : m + 5 - 1 = m + 4 := by omega
      have e2 : m + 5 - 2 = m + 3 := by omega
      have e3 : m + 5 - 3 = m + 2 := by omega
      have e4 : m + 5 - 4 = m + 1 := by omega
      simp only [e1, e2, e3, e4]
      have hr := r62_rec m
      norm_num [coeff_C]
      linarith
  · intro n hn hp
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 2 := ⟨(n - 2) / 2, by omega⟩
    have h := (r62_cf k).1
    have h2 : (9 : ℚ) * (a (2 * k + 2) : ℚ) = 100 * 100 ^ k - 10 * 10 ^ k := by exact_mod_cast h
    have e : (2 * k + 2) / 2 = k + 1 := by omega
    rw [e, eq_div_iff (by norm_num)]
    have p1 : (10 : ℚ) ^ (2 * k + 2) = 100 * 100 ^ k := by
      rw [pow_add, pow_mul]
      norm_num
      ring
    have p3 : (10 : ℚ) ^ (k + 1) = 10 * 10 ^ k := by ring
    rw [p1, p3]
    linarith
  · intro n hn hp
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 3 := ⟨(n - 3) / 2, by omega⟩
    have h := (r62_cf k).2
    have h2 : (9 : ℚ) * (a (2 * k + 3) : ℚ) = 1000 * 100 ^ k - 100 * 10 ^ k := by exact_mod_cast h
    have e : (2 * k + 3 + 1) / 2 = k + 2 := by omega
    rw [e, eq_div_iff (by norm_num)]
    have p1 : (10 : ℚ) ^ (2 * k + 3) = 1000 * 100 ^ k := by
      rw [pow_add, pow_mul]
      norm_num
      ring
    have p3 : (10 : ℚ) ^ (k + 2) = 100 * 10 ^ k := by ring
    rw [p1, p3]
    linarith
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have e1 : m + 5 - 1 = m + 4 := by omega
    have e2 : m + 5 - 2 = m + 3 := by omega
    have e3 : m + 5 - 3 = m + 2 := by omega
    rw [e1, e2, e3]
    exact r62_rec m

