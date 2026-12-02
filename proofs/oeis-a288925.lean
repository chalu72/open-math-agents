import OMAStatements.S_oeis_a288925

import Mathlib

/-!
# OEIS A288925: the iterate lengths with the initial value a(3) corrected

The rewriting is a morphism on five blocks; the block counts give the linear recurrence.
-/

namespace A288925Corrected
open OMA.S_oeis_a288925

inductive P6Sym where
  | sa | q0 | q1 | r0 | r1
  deriving DecidableEq

def p6enc : List P6Sym → List Bool
  | [] => []
  | P6Sym.sa :: l => false :: false :: p6enc l
  | P6Sym.q0 :: l => true :: false :: false :: false :: p6enc l
  | P6Sym.q1 :: l => true :: true :: false :: false :: false :: p6enc l
  | P6Sym.r0 :: l => false :: true :: false :: false :: false :: p6enc l
  | P6Sym.r1 :: l => false :: true :: true :: false :: false :: false :: p6enc l

def p6phi : List P6Sym → List P6Sym
  | [] => []
  | P6Sym.sa :: l => P6Sym.q0 :: p6phi l
  | P6Sym.q0 :: l => P6Sym.sa :: P6Sym.r1 :: p6phi l
  | P6Sym.q1 :: l => P6Sym.q0 :: P6Sym.q1 :: p6phi l
  | P6Sym.r0 :: l => P6Sym.sa :: P6Sym.sa :: P6Sym.q1 :: p6phi l
  | P6Sym.r1 :: l => P6Sym.r0 :: P6Sym.q1 :: p6phi l

theorem p6_step_enc (l : List P6Sym) : step (p6enc l) = p6enc (p6phi l) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    cases s <;> simp only [p6enc, p6phi] <;> rw [← ih] <;> rfl

def p6W : ℕ → List P6Sym
  | 0 => [P6Sym.sa]
  | n + 1 => p6phi (p6W n)

theorem p6_w (n : ℕ) : w n = p6enc (p6W n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [w, ih, p6_step_enc]; rfl

theorem p6_len (l : List P6Sym) : (p6enc l).length =
    2 * List.count P6Sym.sa l + 4 * List.count P6Sym.q0 l + 5 * List.count P6Sym.q1 l + 5 * List.count P6Sym.r0 l + 6 * List.count P6Sym.r1 l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    cases s <;> simp [p6enc] at ih ⊢ <;> omega

theorem p6_cnt (l : List P6Sym) :
    List.count P6Sym.sa (p6phi l) = List.count P6Sym.q0 l + 2 * List.count P6Sym.r0 l ∧
    List.count P6Sym.q0 (p6phi l) = List.count P6Sym.sa l + List.count P6Sym.q1 l ∧
    List.count P6Sym.q1 (p6phi l) = List.count P6Sym.q1 l + List.count P6Sym.r0 l + List.count P6Sym.r1 l ∧
    List.count P6Sym.r0 (p6phi l) = List.count P6Sym.r1 l ∧
    List.count P6Sym.r1 (p6phi l) = List.count P6Sym.q0 l := by
  induction l with
  | nil => simp [p6phi]
  | cons s l ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    cases s <;> simp [p6phi] <;> omega

theorem p6_rec (n : ℕ) : (((w (n + 5)).length : ℕ) : ℤ) =
    ((w (n + 4)).length : ℤ) + ((w (n + 3)).length : ℤ) + 3 * ((w (n + 1)).length : ℤ) - 2 * ((w n).length : ℤ) := by
  simp only [p6_w, p6_len]
  obtain ⟨a1, a2, a3, a4, a5⟩ := p6_cnt (p6W n)
  obtain ⟨b1, b2, b3, b4, b5⟩ := p6_cnt (p6W (n + 1))
  obtain ⟨c1, c2, c3, c4, c5⟩ := p6_cnt (p6W (n + 2))
  obtain ⟨d1, d2, d3, d4, d5⟩ := p6_cnt (p6W (n + 3))
  obtain ⟨e1, e2, e3, e4, e5⟩ := p6_cnt (p6W (n + 4))
  have f1 : p6W (n + 1) = p6phi (p6W n) := rfl
  have f2 : p6W (n + 2) = p6phi (p6W (n + 1)) := rfl
  have f3 : p6W (n + 3) = p6phi (p6W (n + 2)) := rfl
  have f4 : p6W (n + 4) = p6phi (p6W (n + 3)) := rfl
  have f5 : p6W (n + 5) = p6phi (p6W (n + 4)) := rfl
  rw [← f1] at a1 a2 a3 a4 a5
  rw [← f2] at b1 b2 b3 b4 b5
  rw [← f3] at c1 c2 c3 c4 c5
  rw [← f4] at d1 d2 d3 d4 d5
  rw [← f5] at e1 e2 e3 e4 e5
  omega

theorem p6_key (n : ℕ) : a n = ((w n).length : ℤ) ∧ a (n + 1) = ((w (n + 1)).length : ℤ) ∧
    a (n + 2) = ((w (n + 2)).length : ℤ) ∧ a (n + 3) = ((w (n + 3)).length : ℤ) ∧
    a (n + 4) = ((w (n + 4)).length : ℤ) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rfl
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := ih
    refine ⟨h1, h2, h3, h4, ?_⟩
    have h5 : a (n + 5) = a (n + 4) + a (n + 3) + 3 * a (n + 1) - 2 * a n := by rw [a]
    rw [show n + 1 + 4 = n + 5 from rfl, h5, p6_rec, h0, h1, h3, h4]

end A288925Corrected

open OMA.S_oeis_a288925 A288925Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a288925.main := by
  intro n
  exact (p6_key n).1

