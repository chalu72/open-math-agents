import OMAStatements.S_oeis_a082630

import Mathlib

/-!
# A082630 from its defining insertion limit

Limit: a prefix of a row with no insertable adjacent pair never changes again; following the frontier pair
(idea from a note by ckpxgfnksd-max, issue 227120) the stabilized terms are P+3Q and 2P+4Q alternately, where
g(0) = (1, 0), g(k+1) = (2P+3Q, P+2Q) and P² = 3Q² + 1. The limit value is unique, so `a` is this value.
Closed forms by induction: lower(2k) = 3Q, lower(2k+1) = P+3Q, denominator(2k+1) = P, denominator(2k+2) = P+Q,
lucasU(2k+1) = (P+3Q)(P+Q), lucasU(2k+2) = 2 P' Q'. These give the first and third parts.
Second part: `pell x y` splits by y mod 3 into x² = 3q² + 1 and y² + 2 = 3x²; both are solved by descent.
-/

namespace OeisA082630Corrected
open OMA.S_oeis_a082630

-- MODULE 1: locality of ins on a closed prefix
def p448_ok : List ℕ → Prop
  | x :: y :: l => 11 * x < 7 * y ∧ p448_ok (y :: l)
  | _ => True

theorem p448_ins_cons2 (x y : ℕ) (l : List ℕ) :
    OMA.S_oeis_a082630.ins (x :: y :: l) =
      if 7 * y ≤ 11 * x then x :: (x + y) :: OMA.S_oeis_a082630.ins (y :: l)
      else x :: OMA.S_oeis_a082630.ins (y :: l) := by
  rw [OMA.S_oeis_a082630.ins]

theorem p448_ok_cons2 (x y : ℕ) (l : List ℕ) :
    p448_ok (x :: y :: l) ↔ (11 * x < 7 * y ∧ p448_ok (y :: l)) := by
  rw [p448_ok]

theorem p448_A (x : ℕ) (r : List ℕ) : ∀ p : List ℕ, p448_ok (p ++ [x]) →
    OMA.S_oeis_a082630.ins (p ++ x :: r) = p ++ OMA.S_oeis_a082630.ins (x :: r) := by
  intro p
  induction p with
  | nil => intro _; rfl
  | cons a p ih =>
    cases p with
    | nil =>
      intro h
      have h' : p448_ok (a :: x :: []) := h
      rw [p448_ok_cons2] at h'
      show OMA.S_oeis_a082630.ins (a :: x :: r) = a :: OMA.S_oeis_a082630.ins (x :: r)
      rw [p448_ins_cons2, if_neg (not_le.mpr h'.1)]
    | cons c p =>
      intro h
      have h' : p448_ok (a :: c :: (p ++ [x])) := h
      rw [p448_ok_cons2] at h'
      show OMA.S_oeis_a082630.ins (a :: c :: (p ++ x :: r)) = a :: ((c :: p) ++ OMA.S_oeis_a082630.ins (x :: r))
      rw [p448_ins_cons2, if_neg (not_le.mpr h'.1)]
      exact congrArg (List.cons a) (ih h'.2)

theorem p448_H (x : ℕ) (r : List ℕ) : ∃ r' : List ℕ, OMA.S_oeis_a082630.ins (x :: r) = x :: r' := by
  cases r with
  | nil => exact ⟨[], rfl⟩
  | cons y l =>
    rw [p448_ins_cons2]
    by_cases h : 7 * y ≤ 11 * x
    · rw [if_pos h]; exact ⟨_, rfl⟩
    · rw [if_neg h]; exact ⟨_, rfl⟩

theorem p448_B (x z : ℕ) (hz : 11 * x < 7 * z) : ∀ p : List ℕ, p448_ok (p ++ [x]) →
    p448_ok ((p ++ [x]) ++ [z]) := by
  intro p
  induction p with
  | nil =>
    intro _
    show p448_ok (x :: z :: [])
    rw [p448_ok_cons2]
    exact ⟨hz, trivial⟩
  | cons a p ih =>
    cases p with
    | nil =>
      intro h
      have h' : p448_ok (a :: x :: []) := h
      rw [p448_ok_cons2] at h'
      show p448_ok (a :: x :: z :: [])
      rw [p448_ok_cons2, p448_ok_cons2]
      exact ⟨h'.1, hz, trivial⟩
    | cons c p =>
      intro h
      have h' : p448_ok (a :: c :: (p ++ [x])) := h
      rw [p448_ok_cons2] at h'
      show p448_ok (a :: c :: ((p ++ [x]) ++ [z]))
      rw [p448_ok_cons2]
      exact ⟨h'.1, ih h'.2⟩

theorem p448_C (p : List ℕ) (x : ℕ) (hok : p448_ok (p ++ [x])) (t : ℕ) (r : List ℕ)
    (h : OMA.S_oeis_a082630.S t = p ++ x :: r) :
    ∀ m : ℕ, t ≤ m → (OMA.S_oeis_a082630.S m)[p.length]? = some x := by
  have key : ∀ d : ℕ, ∃ r' : List ℕ, OMA.S_oeis_a082630.S (t + d) = p ++ x :: r' := by
    intro d
    induction d with
    | zero => exact ⟨r, h⟩
    | succ d ih =>
      obtain ⟨r1, h1⟩ := ih
      obtain ⟨r2, h2⟩ := p448_H x r1
      refine ⟨r2, ?_⟩
      show OMA.S_oeis_a082630.ins (OMA.S_oeis_a082630.S (t + d)) = p ++ x :: r2
      rw [h1, p448_A x r1 p hok, h2]
  intro m hm
  obtain ⟨r1, h1⟩ := key (m - t)
  rw [Nat.add_sub_cancel' hm] at h1
  rw [h1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

-- MODULE 2: the frontier pairs and the recurrence
def p448_e : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 => (2 * (p448_e k).1 + 3 * (p448_e k).2, (p448_e k).1 + 2 * (p448_e k).2)

theorem p448_e_succ (k : ℕ) :
    p448_e (k + 1) = (2 * (p448_e k).1 + 3 * (p448_e k).2, (p448_e k).1 + 2 * (p448_e k).2) := rfl

theorem p448_E (k : ℕ) :
    0 < (p448_e k).2 ∧ (p448_e k).2 ≤ (p448_e k).1 ∧ 4 * (p448_e k).1 < 7 * (p448_e k).2 := by
  induction k with
  | zero => exact ⟨by decide, by decide, by decide⟩
  | succ k ih =>
    rw [p448_e_succ]
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> omega

-- MODULE 3: the frontier advances; the limit
theorem p448_round (p : List ℕ) (X Y : ℕ) (r : List ℕ) (t : ℕ)
    (h : OMA.S_oeis_a082630.S t = p ++ X :: Y :: r) (hok : p448_ok (p ++ [X])) (h1 : 7 * Y ≤ 11 * X) :
    ∃ r' : List ℕ, OMA.S_oeis_a082630.S (t + 1) = p ++ X :: (X + Y) :: Y :: r' := by
  obtain ⟨r1, hr1⟩ := p448_H Y r
  refine ⟨r1, ?_⟩
  show OMA.S_oeis_a082630.ins (OMA.S_oeis_a082630.S t) = p ++ X :: (X + Y) :: Y :: r1
  rw [h, p448_A X (Y :: r) p hok, p448_ins_cons2, if_pos h1, hr1]

theorem p448_assoc (p : List ℕ) (X : ℕ) (l : List ℕ) : p ++ X :: l = (p ++ [X]) ++ l := by
  rw [List.append_assoc]
  rfl

theorem p448_SA (p : List ℕ) (X Y : ℕ) (r : List ℕ) (t : ℕ)
    (h : OMA.S_oeis_a082630.S t = p ++ X :: Y :: r) (hok : p448_ok (p ++ [X])) (h1 : 7 * Y ≤ 11 * X)
    (h2 : 11 * X < 7 * (X + Y)) :
    ∃ r' : List ℕ, OMA.S_oeis_a082630.S (t + 1) = (p ++ [X]) ++ (X + Y) :: Y :: r' ∧
      p448_ok ((p ++ [X]) ++ [X + Y]) := by
  obtain ⟨r1, hr1⟩ := p448_round p X Y r t h hok h1
  refine ⟨r1, ?_, p448_B X (X + Y) h2 p hok⟩
  rw [hr1]
  exact p448_assoc p X _

theorem p448_SB (q : List ℕ) (U V : ℕ) (r : List ℕ) (t : ℕ)
    (h : OMA.S_oeis_a082630.S t = q ++ U :: V :: r) (hok : p448_ok (q ++ [U])) (hU : 0 < U)
    (h1 : 7 * V ≤ 11 * U) (h2 : 7 * (U + V) ≤ 11 * U) :
    ∃ r' : List ℕ, OMA.S_oeis_a082630.S (t + 1 + 1) = (q ++ [U]) ++ (2 * U + V) :: (U + V) :: r' ∧
      p448_ok ((q ++ [U]) ++ [2 * U + V]) := by
  obtain ⟨r1, hr1⟩ := p448_round q U V r t h hok h1
  obtain ⟨r2, hr2⟩ := p448_round q U (U + V) (V :: r1) (t + 1) hr1 hok h2
  refine ⟨r2, ?_, p448_B U (2 * U + V) (by linarith only [hU]) q hok⟩
  rw [hr2, ← p448_assoc q U _, show U + (U + V) = 2 * U + V by ring]

theorem p448_Q (k : ℕ) : ∃ (t : ℕ) (p r : List ℕ),
    OMA.S_oeis_a082630.S t = p ++ (p448_e k).1 :: (p448_e k).2 :: r ∧ p448_ok (p ++ [(p448_e k).1]) ∧
      p.length = 2 * k := by
  induction k with
  | zero => exact ⟨0, [], [], rfl, trivial, rfl⟩
  | succ k ih =>
    obtain ⟨t, p, r, h, hok, hl⟩ := ih
    obtain ⟨e1, e2, e3⟩ := p448_E k
    obtain ⟨r1, hr1, hok1⟩ := p448_SA p _ _ r t h hok (by omega) (by omega)
    obtain ⟨r2, hr2, hok2⟩ := p448_SB (p ++ [(p448_e k).1]) _ _ r1 (t + 1) hr1 hok1 (by omega) (by omega) (by omega)
    refine ⟨t + 1 + 1 + 1, (p ++ [(p448_e k).1]) ++ [(p448_e k).1 + (p448_e k).2], r2, ?_, ?_, ?_⟩
    · rw [hr2, p448_e_succ]
      dsimp only
      rw [show 2 * ((p448_e k).1 + (p448_e k).2) + (p448_e k).2 = 2 * (p448_e k).1 + 3 * (p448_e k).2 by ring,
        show (p448_e k).1 + (p448_e k).2 + (p448_e k).2 = (p448_e k).1 + 2 * (p448_e k).2 by ring]
    · rw [p448_e_succ]
      dsimp only
      rw [show 2 * (p448_e k).1 + 3 * (p448_e k).2 = 2 * ((p448_e k).1 + (p448_e k).2) + (p448_e k).2 by ring]
      exact hok2
    · rw [List.length_append, List.length_append, hl]
      rfl

theorem p448_Q' (k : ℕ) : ∃ (t : ℕ) (p r : List ℕ),
    OMA.S_oeis_a082630.S t = p ++ ((p448_e k).1 + (p448_e k).2) :: r ∧
      p448_ok (p ++ [(p448_e k).1 + (p448_e k).2]) ∧ p.length = 2 * k + 1 := by
  obtain ⟨t, p, r, h, hok, hl⟩ := p448_Q k
  obtain ⟨e1, e2, e3⟩ := p448_E k
  obtain ⟨r1, hr1, hok1⟩ := p448_SA p _ _ r t h hok (by omega) (by omega)
  refine ⟨t + 1, p ++ [(p448_e k).1], _, hr1, hok1, ?_⟩
  rw [List.length_append, hl]
  rfl

def p448_g : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 => (2 * (p448_g k).1 + 3 * (p448_g k).2, (p448_g k).1 + 2 * (p448_g k).2)

theorem p448_g_succ (k : ℕ) :
    p448_g (k + 1) = (2 * (p448_g k).1 + 3 * (p448_g k).2, (p448_g k).1 + 2 * (p448_g k).2) := rfl

theorem p448_G (k : ℕ) :
    (p448_g k).1 * (p448_g k).1 = 3 * (p448_g k).2 * (p448_g k).2 + 1 ∧ (p448_g k).2 < (p448_g k).1 := by
  induction k with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
    rw [p448_g_succ]
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · dsimp only
      nlinarith [h1]
    · dsimp only
      omega

theorem p448_eg (k : ℕ) :
    p448_e k = ((p448_g k).1 + 3 * (p448_g k).2, (p448_g k).1 + (p448_g k).2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [p448_e_succ, ih, p448_g_succ]
    dsimp only
    rw [Prod.mk.injEq]
    constructor <;> ring

theorem p448_uniq (n v w : ℕ) (hv : OMA.S_oeis_a082630.IsLimit n v) (hw : OMA.S_oeis_a082630.IsLimit n w) :
    v = w := by
  obtain ⟨N1, h1⟩ := hv
  obtain ⟨N2, h2⟩ := hw
  have e1 := h1 (max N1 N2) (le_max_left _ _)
  have e2 := h2 (max N1 N2) (le_max_right _ _)
  rw [e1] at e2
  exact Option.some.inj e2

theorem p448_a_eq (n v : ℕ) (hv : OMA.S_oeis_a082630.IsLimit n v) : OMA.S_oeis_a082630.a n = v := by
  have hex : ∃ w, OMA.S_oeis_a082630.IsLimit n w := ⟨v, hv⟩
  unfold OMA.S_oeis_a082630.a
  rw [dif_pos hex]
  exact p448_uniq n _ _ (Classical.choose_spec hex) hv

theorem p448_a_odd (k : ℕ) : OMA.S_oeis_a082630.a (2 * k + 1) = (p448_g k).1 + 3 * (p448_g k).2 := by
  apply p448_a_eq
  obtain ⟨t, p, r, h, hok, hl⟩ := p448_Q k
  refine ⟨t, fun m hm => ?_⟩
  have h1 := p448_C p _ hok t _ h m hm
  rw [hl, p448_eg] at h1
  exact h1

theorem p448_a_even (k : ℕ) : OMA.S_oeis_a082630.a (2 * k + 2) = 2 * (p448_g k).1 + 4 * (p448_g k).2 := by
  apply p448_a_eq
  obtain ⟨t, p, r, h, hok, hl⟩ := p448_Q' k
  refine ⟨t, fun m hm => ?_⟩
  have h1 := p448_C p _ hok t _ h m hm
  rw [hl, p448_eg] at h1
  dsimp only at h1
  rw [show (p448_g k).1 + 3 * (p448_g k).2 + ((p448_g k).1 + (p448_g k).2) = 2 * (p448_g k).1 + 4 * (p448_g k).2 by ring]
    at h1
  exact h1

-- MODULE 2: closed forms of lower, denominator, lucasU
theorem p448_lrec (n : ℕ) :
    OMA.S_oeis_a082630.lower (n + 4) = 4 * OMA.S_oeis_a082630.lower (n + 2) - OMA.S_oeis_a082630.lower n := by
  rw [OMA.S_oeis_a082630.lower]

theorem p448_L (k : ℕ) :
    (OMA.S_oeis_a082630.lower (2 * k) = 3 * (p448_g k).2 ∧
      OMA.S_oeis_a082630.lower (2 * k + 1) = (p448_g k).1 + 3 * (p448_g k).2) ∧
    (OMA.S_oeis_a082630.lower (2 * k + 2) = 3 * (p448_g (k + 1)).2 ∧
      OMA.S_oeis_a082630.lower (2 * k + 3) = (p448_g (k + 1)).1 + 3 * (p448_g (k + 1)).2) := by
  induction k with
  | zero => exact ⟨⟨by decide, by decide⟩, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ih
    refine ⟨⟨h3, h4⟩, ?_, ?_⟩
    · have e1 : OMA.S_oeis_a082630.lower (2 * (k + 1) + 2) =
          4 * OMA.S_oeis_a082630.lower (2 * k + 2) - OMA.S_oeis_a082630.lower (2 * k) := p448_lrec (2 * k)
      rw [e1, h3, h1, p448_g_succ (k + 1), p448_g_succ k]
      dsimp only
      omega
    · have e1 : OMA.S_oeis_a082630.lower (2 * (k + 1) + 3) =
          4 * OMA.S_oeis_a082630.lower (2 * k + 3) - OMA.S_oeis_a082630.lower (2 * k + 1) := p448_lrec (2 * k + 1)
      rw [e1, h4, h2, p448_g_succ (k + 1), p448_g_succ k]
      dsimp only
      omega

theorem p448_drec (n : ℕ) : OMA.S_oeis_a082630.denominator (n + 3) =
    (1 + OMA.S_oeis_a082630.denominator (n + 1) * OMA.S_oeis_a082630.denominator (n + 2)) /
      OMA.S_oeis_a082630.denominator n := by
  rw [OMA.S_oeis_a082630.denominator]

theorem p448_div1 (P Q : ℕ) (h : P * P = 3 * Q * Q + 1) :
    (1 + (P + Q) * (2 * P + 3 * Q)) / P = 2 * P + 3 * Q + (P + 2 * Q) := by
  have hP : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h0 | h0
    · rw [h0] at h
      omega
    · exact h0
  have e : 1 + (P + Q) * (2 * P + 3 * Q) = P * (2 * P + 3 * Q + (P + 2 * Q)) := by nlinarith [h]
  rw [e, Nat.mul_div_cancel_left _ hP]

theorem p448_div2 (P Q : ℕ) (h : P * P = 3 * Q * Q + 1) :
    (1 + (2 * P + 3 * Q) * (2 * P + 3 * Q + (P + 2 * Q))) / (P + Q) = 2 * (2 * P + 3 * Q) + 3 * (P + 2 * Q) := by
  have hP : 0 < P + Q := by
    rcases Nat.eq_zero_or_pos P with h0 | h0
    · rw [h0] at h
      omega
    · omega
  have e : 1 + (2 * P + 3 * Q) * (2 * P + 3 * Q + (P + 2 * Q)) = (P + Q) * (2 * (2 * P + 3 * Q) + 3 * (P + 2 * Q)) := by
    nlinarith [h]
  rw [e, Nat.mul_div_cancel_left _ hP]

theorem p448_D (k : ℕ) :
    OMA.S_oeis_a082630.denominator (2 * k + 1) = (p448_g k).1 ∧
    OMA.S_oeis_a082630.denominator (2 * k + 2) = (p448_g k).1 + (p448_g k).2 ∧
    OMA.S_oeis_a082630.denominator (2 * k + 3) = (p448_g (k + 1)).1 := by
  induction k with
  | zero => exact ⟨by decide, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hP := (p448_G k).1
    have h4 : OMA.S_oeis_a082630.denominator (2 * k + 4) = (p448_g (k + 1)).1 + (p448_g (k + 1)).2 := by
      have e1 : OMA.S_oeis_a082630.denominator (2 * k + 4) =
          (1 + OMA.S_oeis_a082630.denominator (2 * k + 2) * OMA.S_oeis_a082630.denominator (2 * k + 3)) /
            OMA.S_oeis_a082630.denominator (2 * k + 1) := p448_drec (2 * k + 1)
      rw [e1, h1, h2, h3, p448_g_succ k]
      dsimp only
      exact p448_div1 _ _ hP
    refine ⟨h3, h4, ?_⟩
    have e1 : OMA.S_oeis_a082630.denominator (2 * (k + 1) + 3) =
        (1 + OMA.S_oeis_a082630.denominator (2 * k + 3) * OMA.S_oeis_a082630.denominator (2 * k + 4)) /
          OMA.S_oeis_a082630.denominator (2 * k + 2) := p448_drec (2 * k + 2)
    rw [e1, h3, h4, h2, p448_g_succ (k + 1), p448_g_succ k]
    dsimp only
    exact p448_div2 _ _ hP

theorem p448_urec (n : ℕ) :
    OMA.S_oeis_a082630.lucasU (n + 2) = 4 * OMA.S_oeis_a082630.lucasU (n + 1) - OMA.S_oeis_a082630.lucasU n := by
  rw [OMA.S_oeis_a082630.lucasU]

theorem p448_sub1 (P Q : ℕ) : 4 * (2 * (2 * P + 3 * Q) * (P + 2 * Q)) - (P + 3 * Q) * (P + Q) =
    (2 * P + 3 * Q + 3 * (P + 2 * Q)) * (2 * P + 3 * Q + (P + 2 * Q)) := by
  apply Nat.sub_eq_of_eq_add
  ring

theorem p448_sub2 (P Q : ℕ) : 4 * ((P + 3 * Q) * (P + Q)) - 2 * P * Q =
    2 * (2 * P + 3 * Q) * (P + 2 * Q) := by
  apply Nat.sub_eq_of_eq_add
  ring

theorem p448_U (k : ℕ) :
    OMA.S_oeis_a082630.lucasU (2 * k + 1) = ((p448_g k).1 + 3 * (p448_g k).2) * ((p448_g k).1 + (p448_g k).2) ∧
    OMA.S_oeis_a082630.lucasU (2 * k + 2) = 2 * (p448_g (k + 1)).1 * (p448_g (k + 1)).2 := by
  induction k with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : OMA.S_oeis_a082630.lucasU (2 * k + 3) =
        ((p448_g (k + 1)).1 + 3 * (p448_g (k + 1)).2) * ((p448_g (k + 1)).1 + (p448_g (k + 1)).2) := by
      have e1 : OMA.S_oeis_a082630.lucasU (2 * k + 3) =
          4 * OMA.S_oeis_a082630.lucasU (2 * k + 2) - OMA.S_oeis_a082630.lucasU (2 * k + 1) := p448_urec (2 * k + 1)
      rw [e1, h2, h1, p448_g_succ k]
      dsimp only
      exact p448_sub1 _ _
    refine ⟨h3, ?_⟩
    have e1 : OMA.S_oeis_a082630.lucasU (2 * (k + 1) + 2) =
        4 * OMA.S_oeis_a082630.lucasU (2 * k + 3) - OMA.S_oeis_a082630.lucasU (2 * k + 2) := p448_urec (2 * k + 2)
    rw [e1, h3, h2, p448_g_succ (k + 1)]
    dsimp only
    exact p448_sub2 _ _

-- MODULE 3: all solutions of the two Pell equations
theorem p448_P1 : ∀ q x : ℕ, x * x = 3 * q * q + 1 → ∃ k : ℕ, p448_g k = (x, q) := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro x h
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq
      have h1 : x * x = 1 := h
      have hx : x = 1 := Nat.eq_one_of_mul_eq_one_right h1
      subst hx
      exact ⟨0, rfl⟩
    · have a1 : 3 * q ≤ 2 * x := by
        by_contra hc
        have hc' : 2 * x + 1 ≤ 3 * q := by omega
        nlinarith [Nat.mul_le_mul hc' hc', h]
      have a2 : x ≤ 2 * q := by
        by_contra hc
        have hc' : 2 * q + 1 ≤ x := by omega
        nlinarith [Nat.mul_le_mul hc' hc', h, hq]
      have a3 : q < x := by
        by_contra hc
        have hc' : x ≤ q := by omega
        nlinarith [Nat.mul_le_mul hc' hc', h]
      obtain ⟨x', hx'⟩ : ∃ x' : ℕ, 2 * x = 3 * q + x' := ⟨2 * x - 3 * q, by omega⟩
      obtain ⟨q', hq'⟩ : ∃ q' : ℕ, 2 * q = x + q' := ⟨2 * q - x, by omega⟩
      have ex : x = 2 * x' + 3 * q' := by omega
      have eq : q = x' + 2 * q' := by omega
      have h' : x' * x' = 3 * q' * q' + 1 := by
        rw [ex, eq] at h
        nlinarith [h]
      obtain ⟨k, hk⟩ := ih q' (by omega) x' h'
      refine ⟨k + 1, ?_⟩
      rw [p448_g_succ, hk]
      exact Prod.ext ex.symm eq.symm

theorem p448_P2 (x y : ℕ) (h : y * y + 2 = 3 * x * x) :
    ∃ k : ℕ, y = (p448_g k).1 + 3 * (p448_g k).2 ∧ x = (p448_g k).1 + (p448_g k).2 := by
  have a1 : x ≤ y := by
    by_contra hc
    have hc' : y + 1 ≤ x := by omega
    nlinarith [Nat.mul_le_mul hc' hc', h]
  have a2 : y ≤ 3 * x := by
    by_contra hc
    have hc' : 3 * x + 1 ≤ y := by omega
    nlinarith [Nat.mul_le_mul hc' hc', h]
  have par : (x + y) % 2 = 0 := by
    obtain ⟨u, hu⟩ : ∃ u : ℕ, x = 2 * u ∨ x = 2 * u + 1 := ⟨x / 2, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v : ℕ, y = 2 * v ∨ y = 2 * v + 1 := ⟨y / 2, by omega⟩
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · omega
    · exfalso
      rw [hu, hv] at h
      have h2 : 2 * (2 * (v * v) + 2 * v + 1) + 1 = 2 * (6 * (u * u)) := by nlinarith [h]
      omega
    · exfalso
      rw [hu, hv] at h
      have h2 : 2 * (2 * (v * v) + 1) = 2 * (6 * (u * u) + 6 * u + 1) + 1 := by nlinarith [h]
      omega
    · omega
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, y = x + 2 * Q := ⟨(y - x) / 2, by omega⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ, 3 * x = y + 2 * P := ⟨(3 * x - y) / 2, by omega⟩
  have ex : x = P + Q := by omega
  have ey : y = P + 3 * Q := by omega
  have h' : P * P = 3 * Q * Q + 1 := by
    rw [ex, ey] at h
    nlinarith [h]
  obtain ⟨k, hk⟩ := p448_P1 Q P h'
  refine ⟨k, ?_, ?_⟩
  · rw [hk]
    exact ey
  · rw [hk]
    exact ex

-- MODULE 4: the three conjuncts
theorem p448_d3 (m : ℕ) : (3 * m + 1) / 3 = m := by omega

theorem p448_pell1 (P Q : ℕ) (h : P * P = 3 * Q * Q + 1) : OMA.S_oeis_a082630.pell P (3 * Q) := by
  show 0 < P ∧ P ^ 2 = (3 * Q) ^ 2 / 3 + 1
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos P with h0 | h0
    · rw [h0] at h
      omega
    · exact h0
  · rw [show (3 * Q) ^ 2 = 3 * (3 * Q * Q) by ring, Nat.mul_div_cancel_left _ (by decide : 0 < 3), pow_two]
    exact h

theorem p448_pell2 (P Q : ℕ) (h : P * P = 3 * Q * Q + 1) : OMA.S_oeis_a082630.pell (P + Q) (P + 3 * Q) := by
  show 0 < P + Q ∧ (P + Q) ^ 2 = (P + 3 * Q) ^ 2 / 3 + 1
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos P with h0 | h0
    · rw [h0] at h
      omega
    · omega
  · rw [show (P + 3 * Q) ^ 2 = 3 * (4 * Q * Q + 2 * P * Q) + 1 by nlinarith [h], p448_d3]
    nlinarith [h]

theorem p448_div3 (P Q : ℕ) (hP : 0 < P) :
    2 * P + 4 * Q = 2 * (2 * P + 3 * Q) * (P + 2 * Q) / (2 * P + 3 * Q) := by
  rw [show 2 * (2 * P + 3 * Q) * (P + 2 * Q) = (2 * P + 3 * Q) * (2 * P + 4 * Q) by ring,
    Nat.mul_div_cancel_left _ (by omega : 0 < 2 * P + 3 * Q)]

theorem p448_cases (n : ℕ) (hn : 1 ≤ n) : ∃ k : ℕ, n = 2 * k + 1 ∨ n = 2 * k + 2 := ⟨(n - 1) / 2, by omega⟩

theorem p448_c1 : ∀ n : ℕ, 1 ≤ n →
    OMA.S_oeis_a082630.pell (OMA.S_oeis_a082630.denominator n) (OMA.S_oeis_a082630.lower (n - 1)) ∧
      OMA.S_oeis_a082630.a n = OMA.S_oeis_a082630.lower (n - 1) + OMA.S_oeis_a082630.denominator n := by
  intro n hn
  obtain ⟨k, hk | hk⟩ := p448_cases n hn
  · subst hk
    show OMA.S_oeis_a082630.pell (OMA.S_oeis_a082630.denominator (2 * k + 1)) (OMA.S_oeis_a082630.lower (2 * k)) ∧
      OMA.S_oeis_a082630.a (2 * k + 1) = OMA.S_oeis_a082630.lower (2 * k) + OMA.S_oeis_a082630.denominator (2 * k + 1)
    rw [(p448_D k).1, (p448_L k).1.1, p448_a_odd k]
    exact ⟨p448_pell1 _ _ (p448_G k).1, Nat.add_comm _ _⟩
  · subst hk
    show OMA.S_oeis_a082630.pell (OMA.S_oeis_a082630.denominator (2 * k + 2)) (OMA.S_oeis_a082630.lower (2 * k + 1)) ∧
      OMA.S_oeis_a082630.a (2 * k + 2) =
        OMA.S_oeis_a082630.lower (2 * k + 1) + OMA.S_oeis_a082630.denominator (2 * k + 2)
    rw [(p448_D k).2.1, (p448_L k).1.2, p448_a_even k]
    exact ⟨p448_pell2 _ _ (p448_G k).1, by ring⟩

theorem p448_c2 : ∀ x y : ℕ, OMA.S_oeis_a082630.pell x y →
    ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a082630.denominator n = x ∧ OMA.S_oeis_a082630.lower (n - 1) = y := by
  intro x y hp
  obtain ⟨_, h⟩ : 0 < x ∧ x ^ 2 = y ^ 2 / 3 + 1 := hp
  obtain ⟨q, hq | hq | hq⟩ : ∃ q : ℕ, y = 3 * q ∨ y = 3 * q + 1 ∨ y = 3 * q + 2 := ⟨y / 3, by omega⟩
  · subst hq
    rw [show (3 * q) ^ 2 = 3 * (3 * q * q) by ring, Nat.mul_div_cancel_left _ (by decide : 0 < 3), pow_two] at h
    obtain ⟨k, hk⟩ := p448_P1 q x h
    refine ⟨2 * k + 1, by omega, ?_, ?_⟩
    · rw [(p448_D k).1, hk]
    · show OMA.S_oeis_a082630.lower (2 * k) = 3 * q
      rw [(p448_L k).1.1, hk]
  · subst hq
    rw [show (3 * q + 1) ^ 2 = 3 * (3 * q * q + 2 * q) + 1 by ring, p448_d3, pow_two] at h
    have h2 : (3 * q + 1) * (3 * q + 1) + 2 = 3 * x * x := by nlinarith [h]
    obtain ⟨k, hy, hx⟩ := p448_P2 x (3 * q + 1) h2
    refine ⟨2 * k + 2, by omega, ?_, ?_⟩
    · rw [(p448_D k).2.1]
      exact hx.symm
    · show OMA.S_oeis_a082630.lower (2 * k + 1) = 3 * q + 1
      rw [(p448_L k).1.2]
      exact hy.symm
  · subst hq
    rw [show (3 * q + 2) ^ 2 = 3 * (3 * q * q + 4 * q + 1) + 1 by ring, p448_d3, pow_two] at h
    have h2 : (3 * q + 2) * (3 * q + 2) + 2 = 3 * x * x := by nlinarith [h]
    obtain ⟨k, hy, hx⟩ := p448_P2 x (3 * q + 2) h2
    refine ⟨2 * k + 2, by omega, ?_, ?_⟩
    · rw [(p448_D k).2.1]
      exact hx.symm
    · show OMA.S_oeis_a082630.lower (2 * k + 1) = 3 * q + 2
      rw [(p448_L k).1.2]
      exact hy.symm

theorem p448_c3 : ∀ n : ℕ, 1 ≤ n →
    OMA.S_oeis_a082630.a n = OMA.S_oeis_a082630.lucasU n / OMA.S_oeis_a082630.denominator (n + 1) := by
  intro n hn
  obtain ⟨k, hk | hk⟩ := p448_cases n hn
  · subst hk
    have hG := p448_G k
    rw [p448_a_odd k, (p448_U k).1, (p448_D k).2.1]
    exact (Nat.mul_div_cancel _ (by omega : 0 < (p448_g k).1 + (p448_g k).2)).symm
  · subst hk
    have hG := p448_G k
    rw [p448_a_even k, (p448_U k).2, (p448_D k).2.2, p448_g_succ k]
    dsimp only
    exact p448_div3 _ _ (by omega)

end OeisA082630Corrected

open OMA.S_oeis_a082630 OeisA082630Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a082630.main := by
  exact ⟨p448_c1, p448_c2, p448_c3⟩
