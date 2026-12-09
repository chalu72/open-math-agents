import OMAStatements.S_oeis_a270082

import Mathlib

/-!
# OEIS A270082 (2D Rule 62, first differences of the ON count): recurrence for n > 11 and the g.f.

The whole plane is described for every stage (diamond with two ON outer layers, checkerboard inside, four axis arms).
The ON count of [-t, t]^2 is 4 arms + 4 quadrants: t^2 + 6t - 12, t^2 + 4t - 5, t^2 + 6t - 4, t^2 + 4t - 5 for t mod 4 = 0..3, t >= 6.
-/

namespace A270082Corrected
open OMA.S_oeis_a270082 PowerSeries

/-- The local rule: bit `c + 2 s` of 62, where `s` is the number of ON neighbours. -/
def nx62 (c l r d u : Bool) : Bool :=
  Nat.testBit 62 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma r62_succ (n : ℕ) (x y : ℤ) : state (n + 1) x y =
    nx62 (state n x y) (state n (x - 1) y) (state n (x + 1) y) (state n x (y - 1))
      (state n x (y + 1)) := by
  show ca 62 _ _ = nx62 _ _ _ _ _
  unfold ca nx62
  rw [add_comm]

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

/-- A sum over the window `[-t, t]` of an even function. -/
lemma p50_refl (f : ℤ → ℕ) (hf : ∀ x, f (-x) = f x) (t : ℕ) :
    ∑ i ∈ Finset.range (2 * t + 1), f ((i : ℤ) - (t : ℤ)) =
      f 0 + 2 * ∑ k ∈ Finset.range t, f ((k : ℤ) + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e : 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 := by ring
    have e1 : ∀ i : ℕ, ((i + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) = (i : ℤ) - (t : ℤ) := by
      intro i
      push_cast
      ring
    have e2 : ((0 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) = -((t : ℤ) + 1) := by
      push_cast
      ring
    have e3 : ((2 * t + 1 : ℕ) : ℤ) - (t : ℤ) = (t : ℤ) + 1 := by
      push_cast
      ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ (fun k : ℕ => f ((k : ℤ) + 1)) t]
    simp only [e1]
    rw [ih, e2, e3, hf]
    ring

/-- A sum over the square `[-t, t]²` of a function that is even in both coordinates. -/
lemma p50_refl2 (g : ℤ → ℤ → ℕ) (h1 : ∀ x y, g (-x) y = g x y) (h2 : ∀ x y, g x (-y) = g x y) (t : ℕ) :
    ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1), g ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) =
      g 0 0 + 2 * ∑ k ∈ Finset.range t, g ((k : ℤ) + 1) 0 + 2 * ∑ l ∈ Finset.range t, g 0 ((l : ℤ) + 1)
        + 4 * ∑ k ∈ Finset.range t, ∑ l ∈ Finset.range t, g ((k : ℤ) + 1) ((l : ℤ) + 1) := by
  have e : ∀ i ∈ Finset.range (2 * t + 1),
      ∑ j ∈ Finset.range (2 * t + 1), g ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) =
        g ((i : ℤ) - (t : ℤ)) 0 + 2 * ∑ l ∈ Finset.range t, g ((i : ℤ) - (t : ℤ)) ((l : ℤ) + 1) := fun i _ =>
    p50_refl (fun y => g ((i : ℤ) - (t : ℤ)) y) (fun y => h2 _ y) t
  have e0 : ∑ i ∈ Finset.range (2 * t + 1), g ((i : ℤ) - (t : ℤ)) 0 =
      g 0 0 + 2 * ∑ k ∈ Finset.range t, g ((k : ℤ) + 1) 0 :=
    p50_refl (fun x => g x 0) (fun x => h1 x 0) t
  have e2 : ∀ l ∈ Finset.range t, ∑ i ∈ Finset.range (2 * t + 1), g ((i : ℤ) - (t : ℤ)) ((l : ℤ) + 1) =
      g 0 ((l : ℤ) + 1) + 2 * ∑ k ∈ Finset.range t, g ((k : ℤ) + 1) ((l : ℤ) + 1) := fun l _ =>
    p50_refl (fun x => g x ((l : ℤ) + 1)) (fun x => h1 x _) t
  have e3 : ∑ l ∈ Finset.range t, ∑ k ∈ Finset.range t, g ((k : ℤ) + 1) ((l : ℤ) + 1) =
      ∑ k ∈ Finset.range t, ∑ l ∈ Finset.range t, g ((k : ℤ) + 1) ((l : ℤ) + 1) := Finset.sum_comm
  have e4 : ∑ i ∈ Finset.range (2 * t + 1), ∑ l ∈ Finset.range t, g ((i : ℤ) - (t : ℤ)) ((l : ℤ) + 1) =
      ∑ l ∈ Finset.range t, ∑ i ∈ Finset.range (2 * t + 1), g ((i : ℤ) - (t : ℤ)) ((l : ℤ) + 1) :=
    Finset.sum_comm
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, e4, e0,
    Finset.sum_congr rfl e2, Finset.sum_add_distrib, ← Finset.mul_sum, e3]
  ring

/-- A sum over a square of a function of `k + l` that vanishes from `n` on. -/
lemma p50_sq : ∀ (n : ℕ) (h : ℕ → ℕ), (∀ s, n ≤ s → h s = 0) →
    ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, h (k + l) = ∑ s ∈ Finset.range n, (s + 1) * h s := by
  intro n
  induction n with
  | zero =>
    intro h _
    simp
  | succ n ih =>
    intro h hz
    have ih' : ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, h (k + l + 1) =
        ∑ s ∈ Finset.range n, (s + 1) * h (s + 1) :=
      ih (fun s => h (s + 1)) (fun s hs => hz (s + 1) (by omega))
    have e1 : ∀ k ∈ Finset.range n, ∑ l ∈ Finset.range (n + 1), h (k + 1 + l) =
        ∑ l ∈ Finset.range n, h (k + l + 1) := by
      intro k _
      rw [Finset.sum_range_succ, hz (k + 1 + n) (by omega), add_zero]
      exact Finset.sum_congr rfl (fun l _ => by rw [Nat.add_right_comm])
    have e2 : ∑ l ∈ Finset.range (n + 1), h (0 + l) = ∑ l ∈ Finset.range n, h (l + 1) + h 0 := by
      rw [Finset.sum_range_succ']
      simp only [zero_add]
    have e3 : ∑ s ∈ Finset.range (n + 1), (s + 1) * h s =
        ∑ s ∈ Finset.range n, (s + 1 + 1) * h (s + 1) + h 0 := by
      rw [Finset.sum_range_succ']
      simp only [zero_add, one_mul]
    rw [Finset.sum_range_succ', Finset.sum_congr rfl e1, ih', e2, e3, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun s _ => by ring)

/-- The sum of the odd numbers `s + 1` with `s < m` even. -/
def p50E (m : ℕ) : ℕ := ∑ s ∈ Finset.range m, (s + 1) * (if s % 2 = 0 then 1 else 0)

lemma p50E_even (m : ℕ) (h : m % 2 = 0) : p50E (m + 1) = p50E m + (m + 1) := by
  unfold p50E
  rw [Finset.sum_range_succ, if_pos h, mul_one]

lemma p50E_odd (m : ℕ) (h : m % 2 = 1) : p50E (m + 1) = p50E m := by
  unfold p50E
  rw [Finset.sum_range_succ, if_neg (by omega), mul_zero, add_zero]

lemma p50E_cf (j : ℕ) : p50E (2 * j) = j * j ∧ p50E (2 * j + 1) = (j + 1) * (j + 1) := by
  induction j with
  | zero => constructor <;> decide
  | succ j ih =>
    have h1 : p50E (2 * (j + 1)) = (j + 1) * (j + 1) := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, p50E_odd _ (by omega)]
      exact ih.2
    refine ⟨h1, ?_⟩
    rw [p50E_even _ (by omega), h1]
    ring

/-- Indicator of the ON cells of stage `t`. -/
def g62 (t : ℕ) (x y : ℤ) : ℕ := if P62 t x y then 1 else 0

/-- Indicator of the ON cells of a quadrant of stage `n + 2` on the antidiagonal `k + l = s` (`x = k + 1, y = l + 1`). -/
def hq62 (n s : ℕ) : ℕ := if B62 ((n : ℤ) - (s : ℤ)) (s : ℤ) then 1 else 0

/-- The number of ON cells among the first `n` cells of an arm (counted from the tip), stage `r` modulo 4. -/
def arm62 (r n : ℕ) : ℕ := ∑ d ∈ Finset.range n, if A62 r (d : ℤ) then 1 else 0

lemma g62_neg1 (t : ℕ) (x y : ℤ) : g62 t (-x) y = g62 t x y := by
  unfold g62
  exact if_congr (P62_neg t x y) rfl rfl

lemma g62_neg2 (t : ℕ) (x y : ℤ) : g62 t x (-y) = g62 t x y := by
  unfold g62
  exact if_congr ((P62_swap t (-y) x).trans ((P62_neg t y x).trans (P62_swap t x y))) rfl rfl

lemma g62_org (t : ℕ) : g62 t 0 0 = 0 := by
  unfold g62
  exact if_neg (of_decide_eq_false (r62_org t 0 0 rfl rfl))

lemma g62_quad (n k l : ℕ) : g62 (n + 2) ((k : ℤ) + 1) ((l : ℤ) + 1) = hq62 n (k + l) := by
  unfold g62 hq62
  refine if_congr ?_ rfl rfl
  rw [r62_off_iff _ _ _ (by omega) (by omega)]
  unfold B62
  omega

lemma hq62_far (n s : ℕ) (h : n < s) : hq62 n s = 0 := by
  unfold hq62
  exact if_neg (by unfold B62; omega)

lemma hq62_d0 (n : ℕ) : hq62 n n = 1 := by
  unfold hq62
  exact if_pos (by unfold B62; omega)

lemma hq62_d1 (m : ℕ) : hq62 (m + 1) m = 1 := by
  unfold hq62
  exact if_pos (by unfold B62; omega)

lemma hq62_in (m : ℕ) : ∀ s ∈ Finset.range m,
    (s + 1) * hq62 (m + 1) s = (s + 1) * (if s % 2 = 0 then 1 else 0) := by
  intro s hs
  rw [Finset.mem_range] at hs
  unfold hq62
  rw [if_congr (show B62 (((m + 1 : ℕ) : ℤ) - (s : ℤ)) (s : ℤ) ↔ s % 2 = 0 by unfold B62; omega) rfl rfl]

/-- The four arms. -/
lemma p50_armx (t : ℕ) : ∑ k ∈ Finset.range t, g62 t ((k : ℤ) + 1) 0 = arm62 (t % 4) t := by
  unfold arm62
  refine Eq.trans (Finset.sum_congr rfl (fun k hk => ?_))
    (Finset.sum_range_reflect (fun d : ℕ => if A62 (t % 4) (d : ℤ) then (1 : ℕ) else 0) t)
  rw [Finset.mem_range] at hk
  show g62 t ((k : ℤ) + 1) 0 = if A62 (t % 4) ((t - 1 - k : ℕ) : ℤ) then (1 : ℕ) else 0
  unfold g62
  refine if_congr ?_ rfl rfl
  rw [r62_ax_iff t _ _ (Or.inr rfl) (Or.inl (by omega))]
  have e : (t : ℤ) - ((((k : ℤ) + 1).natAbs : ℕ) : ℤ) - (((0 : ℤ).natAbs : ℕ) : ℤ) = ((t - 1 - k : ℕ) : ℤ) := by
    omega
  rw [e]

lemma p50_army (t : ℕ) : ∑ l ∈ Finset.range t, g62 t 0 ((l : ℤ) + 1) = arm62 (t % 4) t := by
  unfold arm62
  refine Eq.trans (Finset.sum_congr rfl (fun k hk => ?_))
    (Finset.sum_range_reflect (fun d : ℕ => if A62 (t % 4) (d : ℤ) then (1 : ℕ) else 0) t)
  rw [Finset.mem_range] at hk
  show g62 t 0 ((k : ℤ) + 1) = if A62 (t % 4) ((t - 1 - k : ℕ) : ℤ) then (1 : ℕ) else 0
  unfold g62
  refine if_congr ?_ rfl rfl
  rw [r62_ax_iff t _ _ (Or.inl rfl) (Or.inr (by omega))]
  have e : (t : ℤ) - (((0 : ℤ).natAbs : ℕ) : ℤ) - ((((k : ℤ) + 1).natAbs : ℕ) : ℤ) = ((t - 1 - k : ℕ) : ℤ) := by
    omega
  rw [e]

/-- The four quadrants. -/
lemma p50_quadsum (n : ℕ) : ∑ k ∈ Finset.range (n + 2), ∑ l ∈ Finset.range (n + 2),
    g62 (n + 2) ((k : ℤ) + 1) ((l : ℤ) + 1) = ∑ s ∈ Finset.range (n + 2), (s + 1) * hq62 n s := by
  rw [← p50_sq (n + 2) (hq62 n) (fun s hs => hq62_far n s (by omega))]
  exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => g62_quad n k l))

lemma p50_quad (m : ℕ) :
    ∑ s ∈ Finset.range (m + 1 + 2), (s + 1) * hq62 (m + 1) s = (m + 2) + (m + 1) + p50E m := by
  have e : m + 1 + 2 = m + 1 + 1 + 1 := rfl
  rw [e, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    hq62_far (m + 1) (m + 1 + 1) (by omega), hq62_d0, hq62_d1, Finset.sum_congr rfl (hq62_in m)]
  unfold p50E
  ring

/-- The count as a double sum of indicators. -/
lemma p50_on (t : ℕ) : on t = ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
    (if state t ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) = true then 1 else 0) := by
  unfold on
  rw [Finset.card_filter, Finset.sum_product]

lemma p50_on2 (n : ℕ) : on (n + 2) = ∑ i ∈ Finset.range (2 * (n + 2) + 1), ∑ j ∈ Finset.range (2 * (n + 2) + 1),
    g62 (n + 2) ((i : ℤ) - ((n + 2 : ℕ) : ℤ)) ((j : ℤ) - ((n + 2 : ℕ) : ℤ)) := by
  rw [p50_on]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [r62_rows n]
  unfold g62
  simp only [decide_eq_true_eq]

/-- The count of stage `n + 2`: four arms and four quadrants. -/
lemma p50_onF (n : ℕ) : on (n + 2) = 4 * arm62 ((n + 2) % 4) (n + 2) +
    4 * ∑ s ∈ Finset.range (n + 2), (s + 1) * hq62 n s := by
  rw [p50_on2, p50_refl2 (g62 (n + 2)) (g62_neg1 _) (g62_neg2 _) (n + 2), g62_org, p50_armx, p50_army,
    p50_quadsum]
  ring

lemma p50_onG (m : ℕ) : on (m + 3) = 4 * arm62 ((m + 3) % 4) (m + 3) +
    4 * ((m + 2) + (m + 1) + p50E m) := by
  have h := p50_onF (m + 1)
  rw [p50_quad] at h
  exact h

/-- From distance 6 on an arm is periodic with period 2. -/
lemma p50_arm_step (r n : ℕ) (hr : r < 4) (hn : 6 ≤ n) : arm62 r (n + 2) = arm62 r n + 1 := by
  unfold arm62
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  interval_cases r <;> rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
    first
    | rw [if_pos (by unfold A62; omega), if_neg (by unfold A62; omega)]
    | rw [if_neg (by unfold A62; omega), if_pos (by unfold A62; omega)]

lemma p50_arm_lin (r n k : ℕ) (hr : r < 4) (hn : 6 ≤ n) : arm62 r (n + 2 * k) = arm62 r n + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show n + 2 * (k + 1) = (n + 2 * k) + 2 by ring, p50_arm_step r _ hr (by omega), ih]
    ring

lemma p50_arm22 : arm62 2 2 = 2 := by decide
lemma p50_arm33 : arm62 3 3 = 2 := by decide
lemma p50_arm04 : arm62 0 4 = 2 := by decide
lemma p50_arm15 : arm62 1 5 = 3 := by decide
lemma p50_arm26 : arm62 2 6 = 4 := by decide
lemma p50_arm37 : arm62 3 7 = 3 := by decide
lemma p50_arm06 : arm62 0 6 = 2 := by decide
lemma p50_arm17 : arm62 1 7 = 3 := by decide

lemma p50_on0 : on 0 = 1 := by decide
lemma p50_on1 : on 1 = 5 := by
  rw [p50_on, r62_st1]
  decide
lemma p50_on2v : on 2 = 12 := by
  rw [p50_on, r62_st2]
  decide
lemma p50_on3 : on 3 = 20 := by
  have h := p50_onG 0
  rw [show arm62 ((0 + 3) % 4) (0 + 3) = 2 from p50_arm33, show p50E 0 = 0 from by decide] at h
  exact h
lemma p50_on4 : on 4 = 32 := by
  have h := p50_onG 1
  rw [show arm62 ((1 + 3) % 4) (1 + 3) = 2 from p50_arm04, show p50E 1 = 1 from by decide] at h
  exact h
lemma p50_on5 : on 5 = 44 := by
  have h := p50_onG 2
  rw [show arm62 ((2 + 3) % 4) (2 + 3) = 3 from p50_arm15, show p50E 2 = 1 from by decide] at h
  exact h

/-- The closed form of the count from stage 6 on, by the stage modulo 4. -/
lemma p50_onA (q : ℕ) : on (4 * q + 6) = 16 * q * q + 72 * q + 68 := by
  have h := p50_onG (4 * q + 3)
  have ha : arm62 ((4 * q + 3 + 3) % 4) (4 * q + 3 + 3) = 4 + 2 * q := by
    rw [show (4 * q + 3 + 3) % 4 = 2 by omega, show 4 * q + 3 + 3 = 6 + 2 * (2 * q) by ring,
      p50_arm_lin 2 6 (2 * q) (by omega) (by omega), p50_arm26]
  have he : p50E (4 * q + 3) = (2 * q + 1 + 1) * (2 * q + 1 + 1) := by
    rw [show 4 * q + 3 = 2 * (2 * q + 1) + 1 by ring]
    exact (p50E_cf (2 * q + 1)).2
  rw [ha, he] at h
  rw [show 4 * q + 6 = 4 * q + 3 + 3 from rfl, h]
  ring

lemma p50_onB (q : ℕ) : on (4 * q + 7) = 16 * q * q + 72 * q + 72 := by
  have h := p50_onG (4 * q + 4)
  have ha : arm62 ((4 * q + 4 + 3) % 4) (4 * q + 4 + 3) = 3 + 2 * q := by
    rw [show (4 * q + 4 + 3) % 4 = 3 by omega, show 4 * q + 4 + 3 = 7 + 2 * (2 * q) by ring,
      p50_arm_lin 3 7 (2 * q) (by omega) (by omega), p50_arm37]
  have he : p50E (4 * q + 4) = (2 * q + 2) * (2 * q + 2) := by
    rw [show 4 * q + 4 = 2 * (2 * q + 2) by ring]
    exact (p50E_cf (2 * q + 2)).1
  rw [ha, he] at h
  rw [show 4 * q + 7 = 4 * q + 4 + 3 from rfl, h]
  ring

lemma p50_onC (q : ℕ) : on (4 * q + 8) = 16 * q * q + 88 * q + 100 := by
  have h := p50_onG (4 * q + 5)
  have ha : arm62 ((4 * q + 5 + 3) % 4) (4 * q + 5 + 3) = 2 + (2 * q + 1) := by
    rw [show (4 * q + 5 + 3) % 4 = 0 by omega, show 4 * q + 5 + 3 = 6 + 2 * (2 * q + 1) by ring,
      p50_arm_lin 0 6 (2 * q + 1) (by omega) (by omega), p50_arm06]
  have he : p50E (4 * q + 5) = (2 * q + 2 + 1) * (2 * q + 2 + 1) := by
    rw [show 4 * q + 5 = 2 * (2 * q + 2) + 1 by ring]
    exact (p50E_cf (2 * q + 2)).2
  rw [ha, he] at h
  rw [show 4 * q + 8 = 4 * q + 5 + 3 from rfl, h]
  ring

lemma p50_onD (q : ℕ) : on (4 * q + 9) = 16 * q * q + 88 * q + 112 := by
  have h := p50_onG (4 * q + 6)
  have ha : arm62 ((4 * q + 6 + 3) % 4) (4 * q + 6 + 3) = 3 + (2 * q + 1) := by
    rw [show (4 * q + 6 + 3) % 4 = 1 by omega, show 4 * q + 6 + 3 = 7 + 2 * (2 * q + 1) by ring,
      p50_arm_lin 1 7 (2 * q + 1) (by omega) (by omega), p50_arm17]
  have he : p50E (4 * q + 6) = (2 * q + 3) * (2 * q + 3) := by
    rw [show 4 * q + 6 = 2 * (2 * q + 3) by ring]
    exact (p50E_cf (2 * q + 3)).1
  rw [ha, he] at h
  rw [show 4 * q + 9 = 4 * q + 6 + 3 from rfl, h]
  ring

/-- The first differences from `n = 6` on. -/
lemma p50_acf (q : ℕ) : a (4 * q + 6) = 4 ∧ a (4 * q + 7) = 16 * (q : ℤ) + 28 ∧ a (4 * q + 8) = 12 ∧
    a (4 * q + 9) = 16 * (q : ℤ) + 44 := by
  have hA := p50_onA q
  have hB := p50_onB q
  have hC := p50_onC q
  have hD := p50_onD q
  have hA' := p50_onA (q + 1)
  have e : 4 * q + 9 + 1 = 4 * (q + 1) + 6 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ((on (4 * q + 7) : ℕ) : ℤ) - ((on (4 * q + 6) : ℕ) : ℤ) = 4
    rw [hA, hB]
    push_cast
    ring
  · show ((on (4 * q + 8) : ℕ) : ℤ) - ((on (4 * q + 7) : ℕ) : ℤ) = 16 * (q : ℤ) + 28
    rw [hB, hC]
    push_cast
    ring
  · show ((on (4 * q + 9) : ℕ) : ℤ) - ((on (4 * q + 8) : ℕ) : ℤ) = 12
    rw [hC, hD]
    push_cast
    ring
  · show ((on (4 * q + 9 + 1) : ℕ) : ℤ) - ((on (4 * q + 9) : ℕ) : ℤ) = 16 * (q : ℤ) + 44
    rw [e, hA', hD]
    push_cast
    ring

lemma p50_aval (n : ℕ) (hn : 6 ≤ n) : (n % 4 = 2 → a n = 4) ∧ (n % 4 = 3 → a n = 4 * (n : ℤ)) ∧
    (n % 4 = 0 → a n = 12) ∧ (n % 4 = 1 → a n = 4 * (n : ℤ) + 8) := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4 * q + 6 ∨ n = 4 * q + 7 ∨ n = 4 * q + 8 ∨ n = 4 * q + 9 :=
    ⟨(n - 6) / 4, by omega⟩
  obtain ⟨h6, h7, h8, h9⟩ := p50_acf q
  rcases hq with rfl | rfl | rfl | rfl <;>
    refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩ <;> omega

lemma p50_a0 : a 0 = 4 := by
  show ((on 1 : ℕ) : ℤ) - ((on 0 : ℕ) : ℤ) = 4
  rw [p50_on1, p50_on0]
  norm_num
lemma p50_a1 : a 1 = 7 := by
  show ((on 2 : ℕ) : ℤ) - ((on 1 : ℕ) : ℤ) = 7
  rw [p50_on2v, p50_on1]
  norm_num
lemma p50_a2 : a 2 = 8 := by
  show ((on 3 : ℕ) : ℤ) - ((on 2 : ℕ) : ℤ) = 8
  rw [p50_on3, p50_on2v]
  norm_num
lemma p50_a3 : a 3 = 12 := by
  show ((on 4 : ℕ) : ℤ) - ((on 3 : ℕ) : ℤ) = 12
  rw [p50_on4, p50_on3]
  norm_num
lemma p50_a4 : a 4 = 12 := by
  show ((on 5 : ℕ) : ℤ) - ((on 4 : ℕ) : ℤ) = 12
  rw [p50_on5, p50_on4]
  norm_num
lemma p50_a5 : a 5 = 24 := by
  show ((on 6 : ℕ) : ℤ) - ((on 5 : ℕ) : ℤ) = 24
  rw [show on 6 = 68 from p50_onA 0, p50_on5]
  norm_num
lemma p50_a6 : a 6 = 4 := (p50_aval 6 (by omega)).1 (by omega)
lemma p50_a7 : a 7 = 28 := by
  have h := (p50_aval 7 (by omega)).2.1 (by omega)
  omega
lemma p50_a8 : a 8 = 12 := (p50_aval 8 (by omega)).2.2.1 (by omega)
lemma p50_a9 : a 9 = 44 := by
  have h := (p50_aval 9 (by omega)).2.2.2 (by omega)
  omega
lemma p50_a10 : a 10 = 4 := (p50_aval 10 (by omega)).1 (by omega)
lemma p50_a11 : a 11 = 44 := by
  have h := (p50_aval 11 (by omega)).2.1 (by omega)
  omega

/-- The recurrence from `n = 12` on. -/
lemma p50_rec (n : ℕ) (hn : 11 < n) : a n = a (n - 2) + a (n - 4) - a (n - 6) := by
  obtain ⟨u2, u3, u0, u1⟩ := p50_aval n (by omega)
  obtain ⟨v2, v3, v0, v1⟩ := p50_aval (n - 2) (by omega)
  obtain ⟨w2, w3, w0, w1⟩ := p50_aval (n - 4) (by omega)
  obtain ⟨z2, z3, z0, z1⟩ := p50_aval (n - 6) (by omega)
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h
  · have e0 := u0 h
    have e2 := v2 (by omega)
    have e4 := w0 (by omega)
    have e6 := z2 (by omega)
    omega
  · have e0 := u1 h
    have e2 := v3 (by omega)
    have e4 := w1 (by omega)
    have e6 := z3 (by omega)
    omega
  · have e0 := u2 h
    have e2 := v0 (by omega)
    have e4 := w2 (by omega)
    have e6 := z0 (by omega)
    omega
  · have e0 := u3 h
    have e2 := v1 (by omega)
    have e4 := w3 (by omega)
    have e6 := z1 (by omega)
    omega

end A270082Corrected

open OMA.S_oeis_a270082 A270082Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a270082.main := by
  refine ⟨p50_rec, ?_⟩
  have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
    fun c _ => (map_ofNat C c).symm
  have h1 : ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 + X ^ 2) : ℤ⟦X⟧) = 1 - X ^ 2 - X ^ 4 + X ^ 6 := by
    ring
  have h2 : (4 + 7 * X + 4 * X ^ 2 + 5 * X ^ 3 + 5 * X ^ 5 - 12 * X ^ 6 - X ^ 7 + 4 * X ^ 8 + 4 * X ^ 9
      - 4 * X ^ 11 : ℤ⟦X⟧) = C 4 + C 7 * X ^ 1 + C 4 * X ^ 2 + C 5 * X ^ 3 + C 5 * X ^ 5 - C 12 * X ^ 6
        - X ^ 7 + C 4 * X ^ 8 + C 4 * X ^ 9 - C 4 * X ^ 11 := by
    rw [← hC 4, ← hC 7, ← hC 5, ← hC 12]
    ring
  rw [h1, h2, mul_add, mul_sub, mul_sub, mul_one]
  ext n
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_C, coeff_X_pow, coeff_mk]
  rcases Nat.lt_or_ge n 12 with h | h
  · interval_cases n <;>
      simp [p50_a0, p50_a1, p50_a2, p50_a3, p50_a4, p50_a5, p50_a6, p50_a7, p50_a8, p50_a9, p50_a10,
        p50_a11]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
    have hr := p50_rec (m + 12) (by omega)
    have e1 : m + 12 - 2 = m + 10 := by omega
    have e2 : m + 12 - 4 = m + 8 := by omega
    have e3 : m + 12 - 6 = m + 6 := by omega
    simp only [e1, e2, e3] at hr ⊢
    simp
    linarith

