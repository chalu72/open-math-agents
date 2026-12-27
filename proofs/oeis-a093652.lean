import OMAStatements.S_oeis_a093652

import Mathlib

/-!
# A093652: b(n) is the limit of the simultaneous insertion process of A082630

A prefix of a row in which no adjacent pair is insertable is never changed again, and `ins` acts on the rest
of the row independently of it. The idea of following the frontier pair is from a note by ckpxgfnksd-max
(issue 227120). Let the row be a closed prefix ending in X, followed by Y, with 0 < Y ≤ X and 4X < 7Y.
One round inserts X+Y and closes the pair (X, X+Y); the next pair (X+Y, Y) needs two rounds, after which
X+Y, 2X+3Y is closed and the frontier pair is (2X+3Y, X+2Y). So the frontier pairs are e(0) = (1, 1),
e(k+1) = (2X+3Y, X+2Y), and the stabilized terms are X_k and X_k + Y_k alternately.
These satisfy bZero(2k) = X_k and bZero(2k+1) = X_k + Y_k by the recurrence.
-/

namespace OeisA093652Corrected
open OMA.S_oeis_a093652

-- MODULE 1: locality of ins on a closed prefix
def p447_ok : List ℤ → Prop
  | x :: y :: l => 11 * x < 7 * y ∧ p447_ok (y :: l)
  | _ => True

theorem p447_ins_cons2 (x y : ℤ) (l : List ℤ) :
    OMA.S_oeis_a093652.ins (x :: y :: l) =
      if 7 * y ≤ 11 * x then x :: (x + y) :: OMA.S_oeis_a093652.ins (y :: l)
      else x :: OMA.S_oeis_a093652.ins (y :: l) := by
  rw [OMA.S_oeis_a093652.ins]

theorem p447_ok_cons2 (x y : ℤ) (l : List ℤ) :
    p447_ok (x :: y :: l) ↔ (11 * x < 7 * y ∧ p447_ok (y :: l)) := by
  rw [p447_ok]

theorem p447_A (x : ℤ) (r : List ℤ) : ∀ p : List ℤ, p447_ok (p ++ [x]) →
    OMA.S_oeis_a093652.ins (p ++ x :: r) = p ++ OMA.S_oeis_a093652.ins (x :: r) := by
  intro p
  induction p with
  | nil => intro _; rfl
  | cons a p ih =>
    cases p with
    | nil =>
      intro h
      have h' : p447_ok (a :: x :: []) := h
      rw [p447_ok_cons2] at h'
      show OMA.S_oeis_a093652.ins (a :: x :: r) = a :: OMA.S_oeis_a093652.ins (x :: r)
      rw [p447_ins_cons2, if_neg (not_le.mpr h'.1)]
    | cons c p =>
      intro h
      have h' : p447_ok (a :: c :: (p ++ [x])) := h
      rw [p447_ok_cons2] at h'
      show OMA.S_oeis_a093652.ins (a :: c :: (p ++ x :: r)) = a :: ((c :: p) ++ OMA.S_oeis_a093652.ins (x :: r))
      rw [p447_ins_cons2, if_neg (not_le.mpr h'.1)]
      exact congrArg (List.cons a) (ih h'.2)

theorem p447_H (x : ℤ) (r : List ℤ) : ∃ r' : List ℤ, OMA.S_oeis_a093652.ins (x :: r) = x :: r' := by
  cases r with
  | nil => exact ⟨[], rfl⟩
  | cons y l =>
    rw [p447_ins_cons2]
    by_cases h : 7 * y ≤ 11 * x
    · rw [if_pos h]; exact ⟨_, rfl⟩
    · rw [if_neg h]; exact ⟨_, rfl⟩

theorem p447_B (x z : ℤ) (hz : 11 * x < 7 * z) : ∀ p : List ℤ, p447_ok (p ++ [x]) →
    p447_ok ((p ++ [x]) ++ [z]) := by
  intro p
  induction p with
  | nil =>
    intro _
    show p447_ok (x :: z :: [])
    rw [p447_ok_cons2]
    exact ⟨hz, trivial⟩
  | cons a p ih =>
    cases p with
    | nil =>
      intro h
      have h' : p447_ok (a :: x :: []) := h
      rw [p447_ok_cons2] at h'
      show p447_ok (a :: x :: z :: [])
      rw [p447_ok_cons2, p447_ok_cons2]
      exact ⟨h'.1, hz, trivial⟩
    | cons c p =>
      intro h
      have h' : p447_ok (a :: c :: (p ++ [x])) := h
      rw [p447_ok_cons2] at h'
      show p447_ok (a :: c :: ((p ++ [x]) ++ [z]))
      rw [p447_ok_cons2]
      exact ⟨h'.1, ih h'.2⟩

theorem p447_C (p : List ℤ) (x : ℤ) (hok : p447_ok (p ++ [x])) (t : ℕ) (r : List ℤ)
    (h : OMA.S_oeis_a093652.S t = p ++ x :: r) :
    ∀ m : ℕ, t ≤ m → (OMA.S_oeis_a093652.S m)[p.length]? = some x := by
  have key : ∀ d : ℕ, ∃ r' : List ℤ, OMA.S_oeis_a093652.S (t + d) = p ++ x :: r' := by
    intro d
    induction d with
    | zero => exact ⟨r, h⟩
    | succ d ih =>
      obtain ⟨r1, h1⟩ := ih
      obtain ⟨r2, h2⟩ := p447_H x r1
      refine ⟨r2, ?_⟩
      show OMA.S_oeis_a093652.ins (OMA.S_oeis_a093652.S (t + d)) = p ++ x :: r2
      rw [h1, p447_A x r1 p hok, h2]
  intro m hm
  obtain ⟨r1, h1⟩ := key (m - t)
  rw [Nat.add_sub_cancel' hm] at h1
  rw [h1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

-- MODULE 2: the frontier pairs and the recurrence
def p447_e : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | k + 1 => (2 * (p447_e k).1 + 3 * (p447_e k).2, (p447_e k).1 + 2 * (p447_e k).2)

theorem p447_e_succ (k : ℕ) :
    p447_e (k + 1) = (2 * (p447_e k).1 + 3 * (p447_e k).2, (p447_e k).1 + 2 * (p447_e k).2) := rfl

theorem p447_E (k : ℕ) :
    0 < (p447_e k).2 ∧ (p447_e k).2 ≤ (p447_e k).1 ∧ 4 * (p447_e k).1 < 7 * (p447_e k).2 := by
  induction k with
  | zero => exact ⟨by decide, by decide, by decide⟩
  | succ k ih =>
    rw [p447_e_succ]
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> omega

theorem p447_brec (n : ℕ) :
    OMA.S_oeis_a093652.bZero (n + 4) = 4 * OMA.S_oeis_a093652.bZero (n + 2) - OMA.S_oeis_a093652.bZero n := by
  rw [OMA.S_oeis_a093652.bZero]

theorem p447_F (k : ℕ) :
    (OMA.S_oeis_a093652.bZero (2 * k) = (p447_e k).1 ∧
      OMA.S_oeis_a093652.bZero (2 * k + 1) = (p447_e k).1 + (p447_e k).2) ∧
    (OMA.S_oeis_a093652.bZero (2 * k + 2) = (p447_e (k + 1)).1 ∧
      OMA.S_oeis_a093652.bZero (2 * k + 3) = (p447_e (k + 1)).1 + (p447_e (k + 1)).2) := by
  induction k with
  | zero => exact ⟨⟨by decide, by decide⟩, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ih
    refine ⟨⟨h3, h4⟩, ?_, ?_⟩
    · have e1 : OMA.S_oeis_a093652.bZero (2 * (k + 1) + 2) =
          4 * OMA.S_oeis_a093652.bZero (2 * k + 2) - OMA.S_oeis_a093652.bZero (2 * k) := p447_brec (2 * k)
      rw [e1, h3, h1, p447_e_succ (k + 1), p447_e_succ k]
      dsimp only
      ring
    · have e1 : OMA.S_oeis_a093652.bZero (2 * (k + 1) + 3) =
          4 * OMA.S_oeis_a093652.bZero (2 * k + 3) - OMA.S_oeis_a093652.bZero (2 * k + 1) := p447_brec (2 * k + 1)
      rw [e1, h4, h2, p447_e_succ (k + 1), p447_e_succ k]
      dsimp only
      ring

-- MODULE 3: the frontier advances; the limit
theorem p447_round (p : List ℤ) (X Y : ℤ) (r : List ℤ) (t : ℕ)
    (h : OMA.S_oeis_a093652.S t = p ++ X :: Y :: r) (hok : p447_ok (p ++ [X])) (h1 : 7 * Y ≤ 11 * X) :
    ∃ r' : List ℤ, OMA.S_oeis_a093652.S (t + 1) = p ++ X :: (X + Y) :: Y :: r' := by
  obtain ⟨r1, hr1⟩ := p447_H Y r
  refine ⟨r1, ?_⟩
  show OMA.S_oeis_a093652.ins (OMA.S_oeis_a093652.S t) = p ++ X :: (X + Y) :: Y :: r1
  rw [h, p447_A X (Y :: r) p hok, p447_ins_cons2, if_pos h1, hr1]

theorem p447_assoc (p : List ℤ) (X : ℤ) (l : List ℤ) : p ++ X :: l = (p ++ [X]) ++ l := by
  rw [List.append_assoc]
  rfl

theorem p447_SA (p : List ℤ) (X Y : ℤ) (r : List ℤ) (t : ℕ)
    (h : OMA.S_oeis_a093652.S t = p ++ X :: Y :: r) (hok : p447_ok (p ++ [X])) (h1 : 7 * Y ≤ 11 * X)
    (h2 : 11 * X < 7 * (X + Y)) :
    ∃ r' : List ℤ, OMA.S_oeis_a093652.S (t + 1) = (p ++ [X]) ++ (X + Y) :: Y :: r' ∧
      p447_ok ((p ++ [X]) ++ [X + Y]) := by
  obtain ⟨r1, hr1⟩ := p447_round p X Y r t h hok h1
  refine ⟨r1, ?_, p447_B X (X + Y) h2 p hok⟩
  rw [hr1]
  exact p447_assoc p X _

theorem p447_SB (q : List ℤ) (U V : ℤ) (r : List ℤ) (t : ℕ)
    (h : OMA.S_oeis_a093652.S t = q ++ U :: V :: r) (hok : p447_ok (q ++ [U])) (hU : 0 < U) (hV : 0 < V)
    (h1 : 7 * V ≤ 11 * U) (h2 : 7 * (U + V) ≤ 11 * U) :
    ∃ r' : List ℤ, OMA.S_oeis_a093652.S (t + 1 + 1) = (q ++ [U]) ++ (2 * U + V) :: (U + V) :: r' ∧
      p447_ok ((q ++ [U]) ++ [2 * U + V]) := by
  obtain ⟨r1, hr1⟩ := p447_round q U V r t h hok h1
  obtain ⟨r2, hr2⟩ := p447_round q U (U + V) (V :: r1) (t + 1) hr1 hok h2
  refine ⟨r2, ?_, p447_B U (2 * U + V) (by linarith only [hU, hV]) q hok⟩
  rw [hr2, ← p447_assoc q U _, show U + (U + V) = 2 * U + V by ring]

theorem p447_Q (k : ℕ) : ∃ (t : ℕ) (p r : List ℤ),
    OMA.S_oeis_a093652.S t = p ++ (p447_e k).1 :: (p447_e k).2 :: r ∧ p447_ok (p ++ [(p447_e k).1]) ∧
      p.length = 2 * k := by
  induction k with
  | zero => exact ⟨0, [], [], rfl, trivial, rfl⟩
  | succ k ih =>
    obtain ⟨t, p, r, h, hok, hl⟩ := ih
    obtain ⟨e1, e2, e3⟩ := p447_E k
    obtain ⟨r1, hr1, hok1⟩ := p447_SA p _ _ r t h hok (by omega) (by omega)
    obtain ⟨r2, hr2, hok2⟩ := p447_SB (p ++ [(p447_e k).1]) _ _ r1 (t + 1) hr1 hok1 (by omega) e1 (by omega) (by omega)
    refine ⟨t + 1 + 1 + 1, (p ++ [(p447_e k).1]) ++ [(p447_e k).1 + (p447_e k).2], r2, ?_, ?_, ?_⟩
    · rw [hr2, p447_e_succ]
      dsimp only
      rw [show 2 * ((p447_e k).1 + (p447_e k).2) + (p447_e k).2 = 2 * (p447_e k).1 + 3 * (p447_e k).2 by ring,
        show (p447_e k).1 + (p447_e k).2 + (p447_e k).2 = (p447_e k).1 + 2 * (p447_e k).2 by ring]
    · rw [p447_e_succ]
      dsimp only
      rw [show 2 * (p447_e k).1 + 3 * (p447_e k).2 = 2 * ((p447_e k).1 + (p447_e k).2) + (p447_e k).2 by ring]
      exact hok2
    · rw [List.length_append, List.length_append, hl]
      rfl

theorem p447_Q' (k : ℕ) : ∃ (t : ℕ) (p r : List ℤ),
    OMA.S_oeis_a093652.S t = p ++ ((p447_e k).1 + (p447_e k).2) :: r ∧
      p447_ok (p ++ [(p447_e k).1 + (p447_e k).2]) ∧ p.length = 2 * k + 1 := by
  obtain ⟨t, p, r, h, hok, hl⟩ := p447_Q k
  obtain ⟨e1, e2, e3⟩ := p447_E k
  obtain ⟨r1, hr1, hok1⟩ := p447_SA p _ _ r t h hok (by omega) (by omega)
  refine ⟨t + 1, p ++ [(p447_e k).1], _, hr1, hok1, ?_⟩
  rw [List.length_append, hl]
  rfl

theorem p447_lim (j : ℕ) : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    (OMA.S_oeis_a093652.S m)[j]? = some (OMA.S_oeis_a093652.bZero j) := by
  obtain ⟨k, hk | hk⟩ : ∃ k : ℕ, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
  · obtain ⟨t, p, r, h, hok, hl⟩ := p447_Q k
    refine ⟨t, fun m hm => ?_⟩
    have h1 := p447_C p _ hok t _ h m hm
    rw [hl] at h1
    rw [hk, (p447_F k).1.1]
    exact h1
  · obtain ⟨t, p, r, h, hok, hl⟩ := p447_Q' k
    refine ⟨t, fun m hm => ?_⟩
    have h1 := p447_C p _ hok t _ h m hm
    rw [hl] at h1
    rw [hk, (p447_F k).1.2]
    exact h1

end OeisA093652Corrected

open OMA.S_oeis_a093652 OeisA093652Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a093652.main := by
  intro n _
  exact p447_lim (n - 1)
