import OMAStatements.S_oeis_a298794

import Mathlib

/-!
# OEIS A298794: coordination sequence of the bil net (root C), recurrence from n > 20

The distance from the root is a maximum of twelve affine functions per site; the balls are counted row by row.
-/

namespace A298794Corrected
open OMA.S_oeis_a298794


theorem p18_nb_A (x y : ℤ) : neighbours ('A', x, y) = {('X', x, y + 1), ('C', x, y), ('D', x, y)} := by
  ext v
  simp [neighbours, edgeOrbits, along]

theorem p18_nb_B (x y : ℤ) : neighbours ('B', x, y) = {('Y', x, y + 1), ('C', x, y), ('E', x, y)} := by
  ext v
  simp [neighbours, edgeOrbits, along]

theorem p18_nb_C (x y : ℤ) : neighbours ('C', x, y) = {('A', x, y), ('B', x, y), ('G', x, y)} := by
  ext v
  simp [neighbours, edgeOrbits, along]

theorem p18_nb_D (x y : ℤ) : neighbours ('D', x, y) = {('A', x, y), ('F', x, y), ('H', x, y)} := by
  ext v
  simp [neighbours, edgeOrbits, along]

theorem p18_nb_E (x y : ℤ) : neighbours ('E', x, y) = {('B', x, y), ('I', x, y), ('F', x + 1, y)} := by
  ext v
  simp [neighbours, edgeOrbits, along]

theorem p18_nb_F (x y : ℤ) : neighbours ('F', x, y) = {('D', x, y), ('E', x - 1, y), ('J', x, y)} := by
  ext v
  simp [neighbours, edgeOrbits, along]

theorem p18_nb_G (x y : ℤ) : neighbours ('G', x, y) = {('C', x, y), ('H', x, y), ('I', x, y)} := by
  ext v
  simp [neighbours, edgeOrbits, along]

theorem p18_nb_H (x y : ℤ) : neighbours ('H', x, y) = {('D', x, y), ('G', x, y), ('K', x, y)} := by
  ext v
  simp [neighbours, edgeOrbits, along]

theorem p18_nb_I (x y : ℤ) : neighbours ('I', x, y) = {('E', x, y), ('G', x, y), ('L', x, y)} := by
  ext v
  simp [neighbours, edgeOrbits, along]

theorem p18_nb_J (x y : ℤ) : neighbours ('J', x, y) = {('F', x, y), ('K', x, y), ('L', x + -1, y)} := by
  ext v
  simp [neighbours, edgeOrbits, along]

theorem p18_nb_K (x y : ℤ) : neighbours ('K', x, y) = {('H', x, y), ('J', x, y), ('M', x, y)} := by
  ext v
  simp [neighbours, edgeOrbits, along]

theorem p18_nb_L (x y : ℤ) : neighbours ('L', x, y) = {('I', x, y), ('J', x + 1, y), ('N', x, y)} := by
  ext v
  simp [neighbours, edgeOrbits, along]

theorem p18_nb_M (x y : ℤ) : neighbours ('M', x, y) = {('K', x, y), ('O', x, y), ('P', x, y)} := by
  ext v
  simp [neighbours, edgeOrbits, along]

theorem p18_nb_N (x y : ℤ) : neighbours ('N', x, y) = {('L', x, y), ('O', x + 1, y), ('Q', x, y)} := by
  ext v
  simp [neighbours, edgeOrbits, along]

theorem p18_nb_O (x y : ℤ) : neighbours ('O', x, y) = {('M', x, y), ('N', x - 1, y), ('S', x, y)} := by
  ext v
  simp [neighbours, edgeOrbits, along]

theorem p18_nb_P (x y : ℤ) : neighbours ('P', x, y) = {('M', x, y), ('U', x, y), ('T', x, y)} := by
  ext v
  simp [neighbours, edgeOrbits, along]

theorem p18_nb_Q (x y : ℤ) : neighbours ('Q', x, y) = {('N', x, y), ('T', x, y), ('V', x, y)} := by
  ext v
  simp [neighbours, edgeOrbits, along]

theorem p18_nb_S (x y : ℤ) : neighbours ('S', x, y) = {('O', x, y), ('U', x, y), ('V', x + -1, y)} := by
  ext v
  simp [neighbours, edgeOrbits, along]

theorem p18_nb_T (x y : ℤ) : neighbours ('T', x, y) = {('P', x, y), ('Q', x, y), ('W', x, y)} := by
  ext v
  simp [neighbours, edgeOrbits, along]

theorem p18_nb_U (x y : ℤ) : neighbours ('U', x, y) = {('P', x, y), ('S', x, y), ('X', x, y)} := by
  ext v
  simp [neighbours, edgeOrbits, along]

theorem p18_nb_V (x y : ℤ) : neighbours ('V', x, y) = {('Q', x, y), ('S', x + 1, y), ('Y', x, y)} := by
  ext v
  simp [neighbours, edgeOrbits, along]

theorem p18_nb_W (x y : ℤ) : neighbours ('W', x, y) = {('T', x, y), ('X', x, y), ('Y', x, y)} := by
  ext v
  simp [neighbours, edgeOrbits, along]

theorem p18_nb_X (x y : ℤ) : neighbours ('X', x, y) = {('A', x, y - 1), ('U', x, y), ('W', x, y)} := by
  ext v
  simp [neighbours, edgeOrbits, along]

theorem p18_nb_Y (x y : ℤ) : neighbours ('Y', x, y) = {('B', x, y - 1), ('V', x, y), ('W', x, y)} := by
  ext v
  simp [neighbours, edgeOrbits, along]

def p18P (n : ℤ) (c : Char) (x y : ℤ) : Prop :=
  (c = 'A' ∧ (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + -1 ≤ n ∧ -2*x + 8*y + 1 ≤ n ∧ -2*x + -8*y + 0 ≤ n)) ∨
  (c = 'B' ∧ (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + 1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + -1 ≤ n ∧ 2*x + 8*y + 1 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + -1 ≤ n)) ∨
  (c = 'C' ∧ (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 0 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ n))) ∨
  (c = 'D' ∧ (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 1 ≤ n)) ∨
  (c = 'E' ∧ (6*x + 2*y + 2 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + -2 ≤ n ∧ 5*x + 5*y + 1 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + -1 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 0 ≤ n)) ∨
  (c = 'F' ∧ (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -3 ≤ n ∧ -6*x + 2*y + 3 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + -2 ≤ n ∧ -5*x + 5*y + 2 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 2 ≤ n)) ∨
  (c = 'G' ∧ (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 1 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 0 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 2 ≤ n))) ∨
  (c = 'H' ∧ (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 2 ≤ n)) ∨
  (c = 'I' ∧ (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 2 ≤ n ∧ -2*x + 8*y + -2 ≤ n ∧ -2*x + -8*y + 1 ≤ n)) ∨
  (c = 'J' ∧ (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -3 ≤ n ∧ -6*x + 2*y + 3 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 3 ≤ n)) ∨
  (c = 'K' ∧ (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 2 ≤ n ∧ -2*x + 8*y + -2 ≤ n ∧ -2*x + -8*y + 3 ≤ n)) ∨
  (c = 'L' ∧ (6*x + 2*y + 2 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + -2 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 2 ≤ n)) ∨
  (c = 'M' ∧ (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -4 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 4 ≤ n)) ∨
  (c = 'N' ∧ (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 3 ≤ n ∧ -6*x + 2*y + -3 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 3 ≤ n)) ∨
  (c = 'O' ∧ (6*x + 2*y + -4 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 4 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 5 ≤ n)) ∨
  (c = 'P' ∧ (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 5 ≤ n)) ∨
  (c = 'Q' ∧ (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -4 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 4 ≤ n)) ∨
  (c = 'S' ∧ (6*x + 2*y + -4 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 4 ≤ n ∧ 5*x + 5*y + -6 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 6 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 6 ≤ n)) ∨
  (c = 'T' ∧ (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 5 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -4 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 6 ≤ n))) ∨
  (c = 'U' ∧ (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 6 ≤ n)) ∨
  (c = 'V' ∧ (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 3 ≤ n ∧ -6*x + 2*y + -3 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 5 ≤ n ∧ -5*x + 5*y + -5 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 5 ≤ n)) ∨
  (c = 'W' ∧ (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 6 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ n))) ∨
  (c = 'X' ∧ (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -7 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 7 ≤ n)) ∨
  (c = 'Y' ∧ (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 5 ≤ n ∧ -5*x + 5*y + -5 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 7 ≤ n ∧ -2*x + 8*y + -7 ≤ n ∧ -2*x + -8*y + 6 ≤ n))

def p18B (n : ℤ) (v : Vertex) : Prop := p18P n v.1 v.2.1 v.2.2

theorem p18B_A (n x y : ℤ) : p18B n ('A', x, y) ↔ (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + -1 ≤ n ∧ -2*x + 8*y + 1 ≤ n ∧ -2*x + -8*y + 0 ≤ n) := by
  show p18P n 'A' x y ↔ _
  unfold p18P
  constructor
  · intro h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals first | exact h1 | exact absurd h0 (by decide)
  · intro h
    exact Or.inl ⟨rfl, h⟩

theorem p18B_B (n x y : ℤ) : p18B n ('B', x, y) ↔ (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + 1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + -1 ≤ n ∧ 2*x + 8*y + 1 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + -1 ≤ n) := by
  show p18P n 'B' x y ↔ _
  unfold p18P
  constructor
  · intro h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals first | exact h1 | exact absurd h0 (by decide)
  · intro h
    exact Or.inr (Or.inl ⟨rfl, h⟩)

theorem p18B_C (n x y : ℤ) : p18B n ('C', x, y) ↔ (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 0 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ n)) := by
  show p18P n 'C' x y ↔ _
  unfold p18P
  constructor
  · intro h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals first | exact h1 | exact absurd h0 (by decide)
  · intro h
    exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))

theorem p18B_D (n x y : ℤ) : p18B n ('D', x, y) ↔ (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 1 ≤ n) := by
  show p18P n 'D' x y ↔ _
  unfold p18P
  constructor
  · intro h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals first | exact h1 | exact absurd h0 (by decide)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))

theorem p18B_E (n x y : ℤ) : p18B n ('E', x, y) ↔ (6*x + 2*y + 2 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + -2 ≤ n ∧ 5*x + 5*y + 1 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + -1 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 0 ≤ n) := by
  show p18P n 'E' x y ↔ _
  unfold p18P
  constructor
  · intro h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals first | exact h1 | exact absurd h0 (by decide)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))

theorem p18B_F (n x y : ℤ) : p18B n ('F', x, y) ↔ (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -3 ≤ n ∧ -6*x + 2*y + 3 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + -2 ≤ n ∧ -5*x + 5*y + 2 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 2 ≤ n) := by
  show p18P n 'F' x y ↔ _
  unfold p18P
  constructor
  · intro h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals first | exact h1 | exact absurd h0 (by decide)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))

theorem p18B_G (n x y : ℤ) : p18B n ('G', x, y) ↔ (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 1 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 0 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 2 ≤ n)) := by
  show p18P n 'G' x y ↔ _
  unfold p18P
  constructor
  · intro h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals first | exact h1 | exact absurd h0 (by decide)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))))

theorem p18B_H (n x y : ℤ) : p18B n ('H', x, y) ↔ (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 2 ≤ n) := by
  show p18P n 'H' x y ↔ _
  unfold p18P
  constructor
  · intro h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals first | exact h1 | exact absurd h0 (by decide)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))))

theorem p18B_I (n x y : ℤ) : p18B n ('I', x, y) ↔ (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 2 ≤ n ∧ -2*x + 8*y + -2 ≤ n ∧ -2*x + -8*y + 1 ≤ n) := by
  show p18P n 'I' x y ↔ _
  unfold p18P
  constructor
  · intro h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals first | exact h1 | exact absurd h0 (by decide)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))))))

theorem p18B_J (n x y : ℤ) : p18B n ('J', x, y) ↔ (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -3 ≤ n ∧ -6*x + 2*y + 3 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 3 ≤ n) := by
  show p18P n 'J' x y ↔ _
  unfold p18P
  constructor
  · intro h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals first | exact h1 | exact absurd h0 (by decide)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))))))

theorem p18B_K (n x y : ℤ) : p18B n ('K', x, y) ↔ (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 2 ≤ n ∧ -2*x + 8*y + -2 ≤ n ∧ -2*x + -8*y + 3 ≤ n) := by
  show p18P n 'K' x y ↔ _
  unfold p18P
  constructor
  · intro h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals first | exact h1 | exact absurd h0 (by decide)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))))))))

theorem p18B_L (n x y : ℤ) : p18B n ('L', x, y) ↔ (6*x + 2*y + 2 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + -2 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 2 ≤ n) := by
  show p18P n 'L' x y ↔ _
  unfold p18P
  constructor
  · intro h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals first | exact h1 | exact absurd h0 (by decide)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))))))))

theorem p18B_M (n x y : ℤ) : p18B n ('M', x, y) ↔ (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -4 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 4 ≤ n) := by
  show p18P n 'M' x y ↔ _
  unfold p18P
  constructor
  · intro h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals first | exact h1 | exact absurd h0 (by decide)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))))))))))

theorem p18B_N (n x y : ℤ) : p18B n ('N', x, y) ↔ (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 3 ≤ n ∧ -6*x + 2*y + -3 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 3 ≤ n) := by
  show p18P n 'N' x y ↔ _
  unfold p18P
  constructor
  · intro h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals first | exact h1 | exact absurd h0 (by decide)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))))))))))

theorem p18B_O (n x y : ℤ) : p18B n ('O', x, y) ↔ (6*x + 2*y + -4 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 4 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 5 ≤ n) := by
  show p18P n 'O' x y ↔ _
  unfold p18P
  constructor
  · intro h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals first | exact h1 | exact absurd h0 (by decide)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))))))))))))

theorem p18B_P (n x y : ℤ) : p18B n ('P', x, y) ↔ (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 5 ≤ n) := by
  show p18P n 'P' x y ↔ _
  unfold p18P
  constructor
  · intro h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals first | exact h1 | exact absurd h0 (by decide)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))))))))))))

theorem p18B_Q (n x y : ℤ) : p18B n ('Q', x, y) ↔ (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -4 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 4 ≤ n) := by
  show p18P n 'Q' x y ↔ _
  unfold p18P
  constructor
  · intro h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals first | exact h1 | exact absurd h0 (by decide)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))))))))))))))

theorem p18B_S (n x y : ℤ) : p18B n ('S', x, y) ↔ (6*x + 2*y + -4 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 4 ≤ n ∧ 5*x + 5*y + -6 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 6 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 6 ≤ n) := by
  show p18P n 'S' x y ↔ _
  unfold p18P
  constructor
  · intro h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals first | exact h1 | exact absurd h0 (by decide)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))))))))))))))

theorem p18B_T (n x y : ℤ) : p18B n ('T', x, y) ↔ (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 5 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -4 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 6 ≤ n)) := by
  show p18P n 'T' x y ↔ _
  unfold p18P
  constructor
  · intro h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals first | exact h1 | exact absurd h0 (by decide)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))))))))))))))))

theorem p18B_U (n x y : ℤ) : p18B n ('U', x, y) ↔ (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 6 ≤ n) := by
  show p18P n 'U' x y ↔ _
  unfold p18P
  constructor
  · intro h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals first | exact h1 | exact absurd h0 (by decide)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))))))))))))))))

theorem p18B_V (n x y : ℤ) : p18B n ('V', x, y) ↔ (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 3 ≤ n ∧ -6*x + 2*y + -3 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 5 ≤ n ∧ -5*x + 5*y + -5 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 5 ≤ n) := by
  show p18P n 'V' x y ↔ _
  unfold p18P
  constructor
  · intro h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals first | exact h1 | exact absurd h0 (by decide)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))))))))))))))))))

theorem p18B_W (n x y : ℤ) : p18B n ('W', x, y) ↔ (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 6 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ n)) := by
  show p18P n 'W' x y ↔ _
  unfold p18P
  constructor
  · intro h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals first | exact h1 | exact absurd h0 (by decide)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))))))))))))))))))

theorem p18B_X (n x y : ℤ) : p18B n ('X', x, y) ↔ (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -7 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 7 ≤ n) := by
  show p18P n 'X' x y ↔ _
  unfold p18P
  constructor
  · intro h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals first | exact h1 | exact absurd h0 (by decide)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))))))))))))))))))))

theorem p18B_Y (n x y : ℤ) : p18B n ('Y', x, y) ↔ (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 5 ≤ n ∧ -5*x + 5*y + -5 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 7 ≤ n ∧ -2*x + 8*y + -7 ≤ n ∧ -2*x + -8*y + 6 ≤ n) := by
  show p18P n 'Y' x y ↔ _
  unfold p18P
  constructor
  · intro h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals first | exact h1 | exact absurd h0 (by decide)
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, h⟩)))))))))))))))))))))))

theorem p18_mono_A (x y n : ℤ) (h : (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + -1 ≤ n ∧ -2*x + 8*y + 1 ≤ n ∧ -2*x + -8*y + 0 ≤ n)) :
    (6*x + 2*y + -1 ≤ (n + 1) ∧ 6*x + -2*y + -1 ≤ (n + 1) ∧ -6*x + 2*y + 1 ≤ (n + 1) ∧ -6*x + -2*y + 1 ≤ (n + 1) ∧ 5*x + 5*y + -1 ≤ (n + 1) ∧ 5*x + -5*y + -1 ≤ (n + 1) ∧ -5*x + 5*y + 1 ≤ (n + 1) ∧ -5*x + -5*y + 1 ≤ (n + 1) ∧ 2*x + 8*y + 0 ≤ (n + 1) ∧ 2*x + -8*y + -1 ≤ (n + 1) ∧ -2*x + 8*y + 1 ≤ (n + 1) ∧ -2*x + -8*y + 0 ≤ (n + 1)) := by omega

theorem p18_pred_A (x y n : ℤ) (hn : 0 ≤ n) (h : (6*x + 2*y + -1 ≤ (n + 1) ∧ 6*x + -2*y + -1 ≤ (n + 1) ∧ -6*x + 2*y + 1 ≤ (n + 1) ∧ -6*x + -2*y + 1 ≤ (n + 1) ∧ 5*x + 5*y + -1 ≤ (n + 1) ∧ 5*x + -5*y + -1 ≤ (n + 1) ∧ -5*x + 5*y + 1 ≤ (n + 1) ∧ -5*x + -5*y + 1 ≤ (n + 1) ∧ 2*x + 8*y + 0 ≤ (n + 1) ∧ 2*x + -8*y + -1 ≤ (n + 1) ∧ -2*x + 8*y + 1 ≤ (n + 1) ∧ -2*x + -8*y + 0 ≤ (n + 1))) :
    (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + -1 ≤ n ∧ -2*x + 8*y + 1 ≤ n ∧ -2*x + -8*y + 0 ≤ n) ∨
    (6*x + 2*(y + 1) + -2 ≤ n ∧ 6*x + -2*(y + 1) + 0 ≤ n ∧ -6*x + 2*(y + 1) + 0 ≤ n ∧ -6*x + -2*(y + 1) + 2 ≤ n ∧ 5*x + 5*(y + 1) + -5 ≤ n ∧ 5*x + -5*(y + 1) + 3 ≤ n ∧ -5*x + 5*(y + 1) + -3 ≤ n ∧ -5*x + -5*(y + 1) + 5 ≤ n ∧ 2*x + 8*(y + 1) + -7 ≤ n ∧ 2*x + -8*(y + 1) + 6 ≤ n ∧ -2*x + 8*(y + 1) + -6 ≤ n ∧ -2*x + -8*(y + 1) + 7 ≤ n) ∨
    (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 0 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ n)) ∨
    (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 1 ≤ n) := by omega

theorem p18_up_A_0 (x y n : ℤ) (h : (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + -1 ≤ n ∧ -2*x + 8*y + 1 ≤ n ∧ -2*x + -8*y + 0 ≤ n)) :
    (6*x + 2*(y + 1) + -2 ≤ (n + 1) ∧ 6*x + -2*(y + 1) + 0 ≤ (n + 1) ∧ -6*x + 2*(y + 1) + 0 ≤ (n + 1) ∧ -6*x + -2*(y + 1) + 2 ≤ (n + 1) ∧ 5*x + 5*(y + 1) + -5 ≤ (n + 1) ∧ 5*x + -5*(y + 1) + 3 ≤ (n + 1) ∧ -5*x + 5*(y + 1) + -3 ≤ (n + 1) ∧ -5*x + -5*(y + 1) + 5 ≤ (n + 1) ∧ 2*x + 8*(y + 1) + -7 ≤ (n + 1) ∧ 2*x + -8*(y + 1) + 6 ≤ (n + 1) ∧ -2*x + 8*(y + 1) + -6 ≤ (n + 1) ∧ -2*x + -8*(y + 1) + 7 ≤ (n + 1)) := by omega

theorem p18_up_A_1 (x y n : ℤ) (h : (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + -1 ≤ n ∧ -2*x + 8*y + 1 ≤ n ∧ -2*x + -8*y + 0 ≤ n)) :
    (6*x + 2*y + 0 ≤ (n + 1) ∧ 6*x + -2*y + 0 ≤ (n + 1) ∧ -6*x + 2*y + 0 ≤ (n + 1) ∧ -6*x + -2*y + 0 ≤ (n + 1) ∧ 5*x + 5*y + 0 ≤ (n + 1) ∧ 5*x + -5*y + 0 ≤ (n + 1) ∧ -5*x + 5*y + 0 ≤ (n + 1) ∧ -5*x + -5*y + 0 ≤ (n + 1) ∧ 2*x + 8*y + 0 ≤ (n + 1) ∧ 2*x + -8*y + 0 ≤ (n + 1) ∧ -2*x + 8*y + 0 ≤ (n + 1) ∧ -2*x + -8*y + 0 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ (n + 1))) := by omega

theorem p18_up_A_2 (x y n : ℤ) (h : (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + -1 ≤ n ∧ -2*x + 8*y + 1 ≤ n ∧ -2*x + -8*y + 0 ≤ n)) :
    (6*x + 2*y + -2 ≤ (n + 1) ∧ 6*x + -2*y + -2 ≤ (n + 1) ∧ -6*x + 2*y + 2 ≤ (n + 1) ∧ -6*x + -2*y + 2 ≤ (n + 1) ∧ 5*x + 5*y + -2 ≤ (n + 1) ∧ 5*x + -5*y + -1 ≤ (n + 1) ∧ -5*x + 5*y + 1 ≤ (n + 1) ∧ -5*x + -5*y + 2 ≤ (n + 1) ∧ 2*x + 8*y + -1 ≤ (n + 1) ∧ 2*x + -8*y + 0 ≤ (n + 1) ∧ -2*x + 8*y + 0 ≤ (n + 1) ∧ -2*x + -8*y + 1 ≤ (n + 1)) := by omega

theorem p18_mono_B (x y n : ℤ) (h : (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + 1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + -1 ≤ n ∧ 2*x + 8*y + 1 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + -1 ≤ n)) :
    (6*x + 2*y + 1 ≤ (n + 1) ∧ 6*x + -2*y + 1 ≤ (n + 1) ∧ -6*x + 2*y + -1 ≤ (n + 1) ∧ -6*x + -2*y + -1 ≤ (n + 1) ∧ 5*x + 5*y + 1 ≤ (n + 1) ∧ 5*x + -5*y + 1 ≤ (n + 1) ∧ -5*x + 5*y + -1 ≤ (n + 1) ∧ -5*x + -5*y + -1 ≤ (n + 1) ∧ 2*x + 8*y + 1 ≤ (n + 1) ∧ 2*x + -8*y + 0 ≤ (n + 1) ∧ -2*x + 8*y + 0 ≤ (n + 1) ∧ -2*x + -8*y + -1 ≤ (n + 1)) := by omega

theorem p18_pred_B (x y n : ℤ) (hn : 0 ≤ n) (h : (6*x + 2*y + 1 ≤ (n + 1) ∧ 6*x + -2*y + 1 ≤ (n + 1) ∧ -6*x + 2*y + -1 ≤ (n + 1) ∧ -6*x + -2*y + -1 ≤ (n + 1) ∧ 5*x + 5*y + 1 ≤ (n + 1) ∧ 5*x + -5*y + 1 ≤ (n + 1) ∧ -5*x + 5*y + -1 ≤ (n + 1) ∧ -5*x + -5*y + -1 ≤ (n + 1) ∧ 2*x + 8*y + 1 ≤ (n + 1) ∧ 2*x + -8*y + 0 ≤ (n + 1) ∧ -2*x + 8*y + 0 ≤ (n + 1) ∧ -2*x + -8*y + -1 ≤ (n + 1))) :
    (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + 1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + -1 ≤ n ∧ 2*x + 8*y + 1 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + -1 ≤ n) ∨
    (6*x + 2*(y + 1) + 0 ≤ n ∧ 6*x + -2*(y + 1) + 2 ≤ n ∧ -6*x + 2*(y + 1) + -2 ≤ n ∧ -6*x + -2*(y + 1) + 0 ≤ n ∧ 5*x + 5*(y + 1) + -3 ≤ n ∧ 5*x + -5*(y + 1) + 5 ≤ n ∧ -5*x + 5*(y + 1) + -5 ≤ n ∧ -5*x + -5*(y + 1) + 3 ≤ n ∧ 2*x + 8*(y + 1) + -6 ≤ n ∧ 2*x + -8*(y + 1) + 7 ≤ n ∧ -2*x + 8*(y + 1) + -7 ≤ n ∧ -2*x + -8*(y + 1) + 6 ≤ n) ∨
    (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 0 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ n)) ∨
    (6*x + 2*y + 2 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + -2 ≤ n ∧ 5*x + 5*y + 1 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + -1 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 0 ≤ n) := by omega

theorem p18_up_B_0 (x y n : ℤ) (h : (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + 1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + -1 ≤ n ∧ 2*x + 8*y + 1 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + -1 ≤ n)) :
    (6*x + 2*(y + 1) + 0 ≤ (n + 1) ∧ 6*x + -2*(y + 1) + 2 ≤ (n + 1) ∧ -6*x + 2*(y + 1) + -2 ≤ (n + 1) ∧ -6*x + -2*(y + 1) + 0 ≤ (n + 1) ∧ 5*x + 5*(y + 1) + -3 ≤ (n + 1) ∧ 5*x + -5*(y + 1) + 5 ≤ (n + 1) ∧ -5*x + 5*(y + 1) + -5 ≤ (n + 1) ∧ -5*x + -5*(y + 1) + 3 ≤ (n + 1) ∧ 2*x + 8*(y + 1) + -6 ≤ (n + 1) ∧ 2*x + -8*(y + 1) + 7 ≤ (n + 1) ∧ -2*x + 8*(y + 1) + -7 ≤ (n + 1) ∧ -2*x + -8*(y + 1) + 6 ≤ (n + 1)) := by omega

theorem p18_up_B_1 (x y n : ℤ) (h : (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + 1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + -1 ≤ n ∧ 2*x + 8*y + 1 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + -1 ≤ n)) :
    (6*x + 2*y + 0 ≤ (n + 1) ∧ 6*x + -2*y + 0 ≤ (n + 1) ∧ -6*x + 2*y + 0 ≤ (n + 1) ∧ -6*x + -2*y + 0 ≤ (n + 1) ∧ 5*x + 5*y + 0 ≤ (n + 1) ∧ 5*x + -5*y + 0 ≤ (n + 1) ∧ -5*x + 5*y + 0 ≤ (n + 1) ∧ -5*x + -5*y + 0 ≤ (n + 1) ∧ 2*x + 8*y + 0 ≤ (n + 1) ∧ 2*x + -8*y + 0 ≤ (n + 1) ∧ -2*x + 8*y + 0 ≤ (n + 1) ∧ -2*x + -8*y + 0 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ (n + 1))) := by omega

theorem p18_up_B_2 (x y n : ℤ) (h : (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + 1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + -1 ≤ n ∧ 2*x + 8*y + 1 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + -1 ≤ n)) :
    (6*x + 2*y + 2 ≤ (n + 1) ∧ 6*x + -2*y + 2 ≤ (n + 1) ∧ -6*x + 2*y + -2 ≤ (n + 1) ∧ -6*x + -2*y + -2 ≤ (n + 1) ∧ 5*x + 5*y + 1 ≤ (n + 1) ∧ 5*x + -5*y + 2 ≤ (n + 1) ∧ -5*x + 5*y + -2 ≤ (n + 1) ∧ -5*x + -5*y + -1 ≤ (n + 1) ∧ 2*x + 8*y + 0 ≤ (n + 1) ∧ 2*x + -8*y + 1 ≤ (n + 1) ∧ -2*x + 8*y + -1 ≤ (n + 1) ∧ -2*x + -8*y + 0 ≤ (n + 1)) := by omega

theorem p18_mono_C (x y n : ℤ) (h : (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 0 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ n))) :
    (6*x + 2*y + 0 ≤ (n + 1) ∧ 6*x + -2*y + 0 ≤ (n + 1) ∧ -6*x + 2*y + 0 ≤ (n + 1) ∧ -6*x + -2*y + 0 ≤ (n + 1) ∧ 5*x + 5*y + 0 ≤ (n + 1) ∧ 5*x + -5*y + 0 ≤ (n + 1) ∧ -5*x + 5*y + 0 ≤ (n + 1) ∧ -5*x + -5*y + 0 ≤ (n + 1) ∧ 2*x + 8*y + 0 ≤ (n + 1) ∧ 2*x + -8*y + 0 ≤ (n + 1) ∧ -2*x + 8*y + 0 ≤ (n + 1) ∧ -2*x + -8*y + 0 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ (n + 1))) := by omega

theorem p18_pred_C_lt (x y n : ℤ) (hn : 0 ≤ n) (h0 : x < 0) (h : (6*x + 2*y + 0 ≤ (n + 1) ∧ 6*x + -2*y + 0 ≤ (n + 1) ∧ -6*x + 2*y + 0 ≤ (n + 1) ∧ -6*x + -2*y + 0 ≤ (n + 1) ∧ 5*x + 5*y + 0 ≤ (n + 1) ∧ 5*x + -5*y + 0 ≤ (n + 1) ∧ -5*x + 5*y + 0 ≤ (n + 1) ∧ -5*x + -5*y + 0 ≤ (n + 1) ∧ 2*x + 8*y + 0 ≤ (n + 1) ∧ 2*x + -8*y + 0 ≤ (n + 1) ∧ -2*x + 8*y + 0 ≤ (n + 1) ∧ -2*x + -8*y + 0 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ (n + 1)))) :
    (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 0 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ n)) ∨
    (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + -1 ≤ n ∧ -2*x + 8*y + 1 ≤ n ∧ -2*x + -8*y + 0 ≤ n) ∨
    (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + 1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + -1 ≤ n ∧ 2*x + 8*y + 1 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + -1 ≤ n) ∨
    (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 1 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 0 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 2 ≤ n)) := by omega

theorem p18_pred_C_eq (x y n : ℤ) (hn : 0 ≤ n) (h0 : x = 0) (h : (6*x + 2*y + 0 ≤ (n + 1) ∧ 6*x + -2*y + 0 ≤ (n + 1) ∧ -6*x + 2*y + 0 ≤ (n + 1) ∧ -6*x + -2*y + 0 ≤ (n + 1) ∧ 5*x + 5*y + 0 ≤ (n + 1) ∧ 5*x + -5*y + 0 ≤ (n + 1) ∧ -5*x + 5*y + 0 ≤ (n + 1) ∧ -5*x + -5*y + 0 ≤ (n + 1) ∧ 2*x + 8*y + 0 ≤ (n + 1) ∧ 2*x + -8*y + 0 ≤ (n + 1) ∧ -2*x + 8*y + 0 ≤ (n + 1) ∧ -2*x + -8*y + 0 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ (n + 1)))) :
    (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 0 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ n)) ∨
    (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + -1 ≤ n ∧ -2*x + 8*y + 1 ≤ n ∧ -2*x + -8*y + 0 ≤ n) ∨
    (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + 1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + -1 ≤ n ∧ 2*x + 8*y + 1 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + -1 ≤ n) ∨
    (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 1 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 0 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 2 ≤ n)) := by omega

theorem p18_pred_C_gt (x y n : ℤ) (hn : 0 ≤ n) (h0 : 0 < x) (h : (6*x + 2*y + 0 ≤ (n + 1) ∧ 6*x + -2*y + 0 ≤ (n + 1) ∧ -6*x + 2*y + 0 ≤ (n + 1) ∧ -6*x + -2*y + 0 ≤ (n + 1) ∧ 5*x + 5*y + 0 ≤ (n + 1) ∧ 5*x + -5*y + 0 ≤ (n + 1) ∧ -5*x + 5*y + 0 ≤ (n + 1) ∧ -5*x + -5*y + 0 ≤ (n + 1) ∧ 2*x + 8*y + 0 ≤ (n + 1) ∧ 2*x + -8*y + 0 ≤ (n + 1) ∧ -2*x + 8*y + 0 ≤ (n + 1) ∧ -2*x + -8*y + 0 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ (n + 1)))) :
    (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 0 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ n)) ∨
    (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + -1 ≤ n ∧ -2*x + 8*y + 1 ≤ n ∧ -2*x + -8*y + 0 ≤ n) ∨
    (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + 1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + -1 ≤ n ∧ 2*x + 8*y + 1 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + -1 ≤ n) ∨
    (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 1 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 0 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 2 ≤ n)) := by omega

theorem p18_pred_C (x y n : ℤ) (hn : 0 ≤ n) (h : (6*x + 2*y + 0 ≤ (n + 1) ∧ 6*x + -2*y + 0 ≤ (n + 1) ∧ -6*x + 2*y + 0 ≤ (n + 1) ∧ -6*x + -2*y + 0 ≤ (n + 1) ∧ 5*x + 5*y + 0 ≤ (n + 1) ∧ 5*x + -5*y + 0 ≤ (n + 1) ∧ -5*x + 5*y + 0 ≤ (n + 1) ∧ -5*x + -5*y + 0 ≤ (n + 1) ∧ 2*x + 8*y + 0 ≤ (n + 1) ∧ 2*x + -8*y + 0 ≤ (n + 1) ∧ -2*x + 8*y + 0 ≤ (n + 1) ∧ -2*x + -8*y + 0 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ (n + 1)))) :
    (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 0 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ n)) ∨
    (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + -1 ≤ n ∧ -2*x + 8*y + 1 ≤ n ∧ -2*x + -8*y + 0 ≤ n) ∨
    (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + 1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + -1 ≤ n ∧ 2*x + 8*y + 1 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + -1 ≤ n) ∨
    (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 1 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 0 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 2 ≤ n)) := by
  rcases lt_trichotomy (x) 0 with h0 | h0 | h0
  · exact p18_pred_C_lt x y n hn h0 h
  · exact p18_pred_C_eq x y n hn h0 h
  · exact p18_pred_C_gt x y n hn h0 h

theorem p18_up_C_0 (x y n : ℤ) (h : (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 0 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ n))) :
    (6*x + 2*y + -1 ≤ (n + 1) ∧ 6*x + -2*y + -1 ≤ (n + 1) ∧ -6*x + 2*y + 1 ≤ (n + 1) ∧ -6*x + -2*y + 1 ≤ (n + 1) ∧ 5*x + 5*y + -1 ≤ (n + 1) ∧ 5*x + -5*y + -1 ≤ (n + 1) ∧ -5*x + 5*y + 1 ≤ (n + 1) ∧ -5*x + -5*y + 1 ≤ (n + 1) ∧ 2*x + 8*y + 0 ≤ (n + 1) ∧ 2*x + -8*y + -1 ≤ (n + 1) ∧ -2*x + 8*y + 1 ≤ (n + 1) ∧ -2*x + -8*y + 0 ≤ (n + 1)) := by omega

theorem p18_up_C_1 (x y n : ℤ) (h : (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 0 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ n))) :
    (6*x + 2*y + 1 ≤ (n + 1) ∧ 6*x + -2*y + 1 ≤ (n + 1) ∧ -6*x + 2*y + -1 ≤ (n + 1) ∧ -6*x + -2*y + -1 ≤ (n + 1) ∧ 5*x + 5*y + 1 ≤ (n + 1) ∧ 5*x + -5*y + 1 ≤ (n + 1) ∧ -5*x + 5*y + -1 ≤ (n + 1) ∧ -5*x + -5*y + -1 ≤ (n + 1) ∧ 2*x + 8*y + 1 ≤ (n + 1) ∧ 2*x + -8*y + 0 ≤ (n + 1) ∧ -2*x + 8*y + 0 ≤ (n + 1) ∧ -2*x + -8*y + -1 ≤ (n + 1)) := by omega

theorem p18_up_C_2 (x y n : ℤ) (h : (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 0 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ n))) :
    (6*x + 2*y + 0 ≤ (n + 1) ∧ 6*x + -2*y + 0 ≤ (n + 1) ∧ -6*x + 2*y + 0 ≤ (n + 1) ∧ -6*x + -2*y + 0 ≤ (n + 1) ∧ 5*x + 5*y + -1 ≤ (n + 1) ∧ 5*x + -5*y + 1 ≤ (n + 1) ∧ -5*x + 5*y + -1 ≤ (n + 1) ∧ -5*x + -5*y + 1 ≤ (n + 1) ∧ 2*x + 8*y + -1 ≤ (n + 1) ∧ 2*x + -8*y + 1 ≤ (n + 1) ∧ -2*x + 8*y + -1 ≤ (n + 1) ∧ -2*x + -8*y + 1 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 0 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 2 ≤ (n + 1))) := by omega

theorem p18_mono_D (x y n : ℤ) (h : (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 1 ≤ n)) :
    (6*x + 2*y + -2 ≤ (n + 1) ∧ 6*x + -2*y + -2 ≤ (n + 1) ∧ -6*x + 2*y + 2 ≤ (n + 1) ∧ -6*x + -2*y + 2 ≤ (n + 1) ∧ 5*x + 5*y + -2 ≤ (n + 1) ∧ 5*x + -5*y + -1 ≤ (n + 1) ∧ -5*x + 5*y + 1 ≤ (n + 1) ∧ -5*x + -5*y + 2 ≤ (n + 1) ∧ 2*x + 8*y + -1 ≤ (n + 1) ∧ 2*x + -8*y + 0 ≤ (n + 1) ∧ -2*x + 8*y + 0 ≤ (n + 1) ∧ -2*x + -8*y + 1 ≤ (n + 1)) := by omega

theorem p18_pred_D (x y n : ℤ) (hn : 0 ≤ n) (h : (6*x + 2*y + -2 ≤ (n + 1) ∧ 6*x + -2*y + -2 ≤ (n + 1) ∧ -6*x + 2*y + 2 ≤ (n + 1) ∧ -6*x + -2*y + 2 ≤ (n + 1) ∧ 5*x + 5*y + -2 ≤ (n + 1) ∧ 5*x + -5*y + -1 ≤ (n + 1) ∧ -5*x + 5*y + 1 ≤ (n + 1) ∧ -5*x + -5*y + 2 ≤ (n + 1) ∧ 2*x + 8*y + -1 ≤ (n + 1) ∧ 2*x + -8*y + 0 ≤ (n + 1) ∧ -2*x + 8*y + 0 ≤ (n + 1) ∧ -2*x + -8*y + 1 ≤ (n + 1))) :
    (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 1 ≤ n) ∨
    (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + -1 ≤ n ∧ -2*x + 8*y + 1 ≤ n ∧ -2*x + -8*y + 0 ≤ n) ∨
    (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -3 ≤ n ∧ -6*x + 2*y + 3 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + -2 ≤ n ∧ -5*x + 5*y + 2 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 2 ≤ n) ∨
    (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 2 ≤ n) := by omega

theorem p18_up_D_0 (x y n : ℤ) (h : (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 1 ≤ n)) :
    (6*x + 2*y + -1 ≤ (n + 1) ∧ 6*x + -2*y + -1 ≤ (n + 1) ∧ -6*x + 2*y + 1 ≤ (n + 1) ∧ -6*x + -2*y + 1 ≤ (n + 1) ∧ 5*x + 5*y + -1 ≤ (n + 1) ∧ 5*x + -5*y + -1 ≤ (n + 1) ∧ -5*x + 5*y + 1 ≤ (n + 1) ∧ -5*x + -5*y + 1 ≤ (n + 1) ∧ 2*x + 8*y + 0 ≤ (n + 1) ∧ 2*x + -8*y + -1 ≤ (n + 1) ∧ -2*x + 8*y + 1 ≤ (n + 1) ∧ -2*x + -8*y + 0 ≤ (n + 1)) := by omega

theorem p18_up_D_1 (x y n : ℤ) (h : (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 1 ≤ n)) :
    (6*x + 2*y + -3 ≤ (n + 1) ∧ 6*x + -2*y + -3 ≤ (n + 1) ∧ -6*x + 2*y + 3 ≤ (n + 1) ∧ -6*x + -2*y + 3 ≤ (n + 1) ∧ 5*x + 5*y + -3 ≤ (n + 1) ∧ 5*x + -5*y + -2 ≤ (n + 1) ∧ -5*x + 5*y + 2 ≤ (n + 1) ∧ -5*x + -5*y + 3 ≤ (n + 1) ∧ 2*x + 8*y + -2 ≤ (n + 1) ∧ 2*x + -8*y + 0 ≤ (n + 1) ∧ -2*x + 8*y + 0 ≤ (n + 1) ∧ -2*x + -8*y + 2 ≤ (n + 1)) := by omega

theorem p18_up_D_2 (x y n : ℤ) (h : (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 1 ≤ n)) :
    (6*x + 2*y + -1 ≤ (n + 1) ∧ 6*x + -2*y + -1 ≤ (n + 1) ∧ -6*x + 2*y + 1 ≤ (n + 1) ∧ -6*x + -2*y + 1 ≤ (n + 1) ∧ 5*x + 5*y + -2 ≤ (n + 1) ∧ 5*x + -5*y + 0 ≤ (n + 1) ∧ -5*x + 5*y + 0 ≤ (n + 1) ∧ -5*x + -5*y + 2 ≤ (n + 1) ∧ 2*x + 8*y + -2 ≤ (n + 1) ∧ 2*x + -8*y + 1 ≤ (n + 1) ∧ -2*x + 8*y + -1 ≤ (n + 1) ∧ -2*x + -8*y + 2 ≤ (n + 1)) := by omega

theorem p18_mono_E (x y n : ℤ) (h : (6*x + 2*y + 2 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + -2 ≤ n ∧ 5*x + 5*y + 1 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + -1 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 0 ≤ n)) :
    (6*x + 2*y + 2 ≤ (n + 1) ∧ 6*x + -2*y + 2 ≤ (n + 1) ∧ -6*x + 2*y + -2 ≤ (n + 1) ∧ -6*x + -2*y + -2 ≤ (n + 1) ∧ 5*x + 5*y + 1 ≤ (n + 1) ∧ 5*x + -5*y + 2 ≤ (n + 1) ∧ -5*x + 5*y + -2 ≤ (n + 1) ∧ -5*x + -5*y + -1 ≤ (n + 1) ∧ 2*x + 8*y + 0 ≤ (n + 1) ∧ 2*x + -8*y + 1 ≤ (n + 1) ∧ -2*x + 8*y + -1 ≤ (n + 1) ∧ -2*x + -8*y + 0 ≤ (n + 1)) := by omega

theorem p18_pred_E (x y n : ℤ) (hn : 0 ≤ n) (h : (6*x + 2*y + 2 ≤ (n + 1) ∧ 6*x + -2*y + 2 ≤ (n + 1) ∧ -6*x + 2*y + -2 ≤ (n + 1) ∧ -6*x + -2*y + -2 ≤ (n + 1) ∧ 5*x + 5*y + 1 ≤ (n + 1) ∧ 5*x + -5*y + 2 ≤ (n + 1) ∧ -5*x + 5*y + -2 ≤ (n + 1) ∧ -5*x + -5*y + -1 ≤ (n + 1) ∧ 2*x + 8*y + 0 ≤ (n + 1) ∧ 2*x + -8*y + 1 ≤ (n + 1) ∧ -2*x + 8*y + -1 ≤ (n + 1) ∧ -2*x + -8*y + 0 ≤ (n + 1))) :
    (6*x + 2*y + 2 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + -2 ≤ n ∧ 5*x + 5*y + 1 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + -1 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 0 ≤ n) ∨
    (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + 1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + -1 ≤ n ∧ 2*x + 8*y + 1 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + -1 ≤ n) ∨
    (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 2 ≤ n ∧ -2*x + 8*y + -2 ≤ n ∧ -2*x + -8*y + 1 ≤ n) ∨
    (6*(x + 1) + 2*y + -3 ≤ n ∧ 6*(x + 1) + -2*y + -3 ≤ n ∧ -6*(x + 1) + 2*y + 3 ≤ n ∧ -6*(x + 1) + -2*y + 3 ≤ n ∧ 5*(x + 1) + 5*y + -3 ≤ n ∧ 5*(x + 1) + -5*y + -2 ≤ n ∧ -5*(x + 1) + 5*y + 2 ≤ n ∧ -5*(x + 1) + -5*y + 3 ≤ n ∧ 2*(x + 1) + 8*y + -2 ≤ n ∧ 2*(x + 1) + -8*y + 0 ≤ n ∧ -2*(x + 1) + 8*y + 0 ≤ n ∧ -2*(x + 1) + -8*y + 2 ≤ n) := by omega

theorem p18_up_E_0 (x y n : ℤ) (h : (6*x + 2*y + 2 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + -2 ≤ n ∧ 5*x + 5*y + 1 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + -1 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 0 ≤ n)) :
    (6*x + 2*y + 1 ≤ (n + 1) ∧ 6*x + -2*y + 1 ≤ (n + 1) ∧ -6*x + 2*y + -1 ≤ (n + 1) ∧ -6*x + -2*y + -1 ≤ (n + 1) ∧ 5*x + 5*y + 1 ≤ (n + 1) ∧ 5*x + -5*y + 1 ≤ (n + 1) ∧ -5*x + 5*y + -1 ≤ (n + 1) ∧ -5*x + -5*y + -1 ≤ (n + 1) ∧ 2*x + 8*y + 1 ≤ (n + 1) ∧ 2*x + -8*y + 0 ≤ (n + 1) ∧ -2*x + 8*y + 0 ≤ (n + 1) ∧ -2*x + -8*y + -1 ≤ (n + 1)) := by omega

theorem p18_up_E_1 (x y n : ℤ) (h : (6*x + 2*y + 2 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + -2 ≤ n ∧ 5*x + 5*y + 1 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + -1 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 0 ≤ n)) :
    (6*x + 2*y + 1 ≤ (n + 1) ∧ 6*x + -2*y + 1 ≤ (n + 1) ∧ -6*x + 2*y + -1 ≤ (n + 1) ∧ -6*x + -2*y + -1 ≤ (n + 1) ∧ 5*x + 5*y + 0 ≤ (n + 1) ∧ 5*x + -5*y + 2 ≤ (n + 1) ∧ -5*x + 5*y + -2 ≤ (n + 1) ∧ -5*x + -5*y + 0 ≤ (n + 1) ∧ 2*x + 8*y + -1 ≤ (n + 1) ∧ 2*x + -8*y + 2 ≤ (n + 1) ∧ -2*x + 8*y + -2 ≤ (n + 1) ∧ -2*x + -8*y + 1 ≤ (n + 1)) := by omega

theorem p18_up_E_2 (x y n : ℤ) (h : (6*x + 2*y + 2 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + -2 ≤ n ∧ 5*x + 5*y + 1 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + -1 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 0 ≤ n)) :
    (6*(x + 1) + 2*y + -3 ≤ (n + 1) ∧ 6*(x + 1) + -2*y + -3 ≤ (n + 1) ∧ -6*(x + 1) + 2*y + 3 ≤ (n + 1) ∧ -6*(x + 1) + -2*y + 3 ≤ (n + 1) ∧ 5*(x + 1) + 5*y + -3 ≤ (n + 1) ∧ 5*(x + 1) + -5*y + -2 ≤ (n + 1) ∧ -5*(x + 1) + 5*y + 2 ≤ (n + 1) ∧ -5*(x + 1) + -5*y + 3 ≤ (n + 1) ∧ 2*(x + 1) + 8*y + -2 ≤ (n + 1) ∧ 2*(x + 1) + -8*y + 0 ≤ (n + 1) ∧ -2*(x + 1) + 8*y + 0 ≤ (n + 1) ∧ -2*(x + 1) + -8*y + 2 ≤ (n + 1)) := by omega

theorem p18_mono_F (x y n : ℤ) (h : (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -3 ≤ n ∧ -6*x + 2*y + 3 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + -2 ≤ n ∧ -5*x + 5*y + 2 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 2 ≤ n)) :
    (6*x + 2*y + -3 ≤ (n + 1) ∧ 6*x + -2*y + -3 ≤ (n + 1) ∧ -6*x + 2*y + 3 ≤ (n + 1) ∧ -6*x + -2*y + 3 ≤ (n + 1) ∧ 5*x + 5*y + -3 ≤ (n + 1) ∧ 5*x + -5*y + -2 ≤ (n + 1) ∧ -5*x + 5*y + 2 ≤ (n + 1) ∧ -5*x + -5*y + 3 ≤ (n + 1) ∧ 2*x + 8*y + -2 ≤ (n + 1) ∧ 2*x + -8*y + 0 ≤ (n + 1) ∧ -2*x + 8*y + 0 ≤ (n + 1) ∧ -2*x + -8*y + 2 ≤ (n + 1)) := by omega

theorem p18_pred_F (x y n : ℤ) (hn : 0 ≤ n) (h : (6*x + 2*y + -3 ≤ (n + 1) ∧ 6*x + -2*y + -3 ≤ (n + 1) ∧ -6*x + 2*y + 3 ≤ (n + 1) ∧ -6*x + -2*y + 3 ≤ (n + 1) ∧ 5*x + 5*y + -3 ≤ (n + 1) ∧ 5*x + -5*y + -2 ≤ (n + 1) ∧ -5*x + 5*y + 2 ≤ (n + 1) ∧ -5*x + -5*y + 3 ≤ (n + 1) ∧ 2*x + 8*y + -2 ≤ (n + 1) ∧ 2*x + -8*y + 0 ≤ (n + 1) ∧ -2*x + 8*y + 0 ≤ (n + 1) ∧ -2*x + -8*y + 2 ≤ (n + 1))) :
    (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -3 ≤ n ∧ -6*x + 2*y + 3 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + -2 ≤ n ∧ -5*x + 5*y + 2 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 2 ≤ n) ∨
    (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 1 ≤ n) ∨
    (6*(x - 1) + 2*y + 2 ≤ n ∧ 6*(x - 1) + -2*y + 2 ≤ n ∧ -6*(x - 1) + 2*y + -2 ≤ n ∧ -6*(x - 1) + -2*y + -2 ≤ n ∧ 5*(x - 1) + 5*y + 1 ≤ n ∧ 5*(x - 1) + -5*y + 2 ≤ n ∧ -5*(x - 1) + 5*y + -2 ≤ n ∧ -5*(x - 1) + -5*y + -1 ≤ n ∧ 2*(x - 1) + 8*y + 0 ≤ n ∧ 2*(x - 1) + -8*y + 1 ≤ n ∧ -2*(x - 1) + 8*y + -1 ≤ n ∧ -2*(x - 1) + -8*y + 0 ≤ n) ∨
    (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -3 ≤ n ∧ -6*x + 2*y + 3 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 3 ≤ n) := by omega

theorem p18_up_F_0 (x y n : ℤ) (h : (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -3 ≤ n ∧ -6*x + 2*y + 3 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + -2 ≤ n ∧ -5*x + 5*y + 2 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 2 ≤ n)) :
    (6*x + 2*y + -2 ≤ (n + 1) ∧ 6*x + -2*y + -2 ≤ (n + 1) ∧ -6*x + 2*y + 2 ≤ (n + 1) ∧ -6*x + -2*y + 2 ≤ (n + 1) ∧ 5*x + 5*y + -2 ≤ (n + 1) ∧ 5*x + -5*y + -1 ≤ (n + 1) ∧ -5*x + 5*y + 1 ≤ (n + 1) ∧ -5*x + -5*y + 2 ≤ (n + 1) ∧ 2*x + 8*y + -1 ≤ (n + 1) ∧ 2*x + -8*y + 0 ≤ (n + 1) ∧ -2*x + 8*y + 0 ≤ (n + 1) ∧ -2*x + -8*y + 1 ≤ (n + 1)) := by omega

theorem p18_up_F_1 (x y n : ℤ) (h : (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -3 ≤ n ∧ -6*x + 2*y + 3 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + -2 ≤ n ∧ -5*x + 5*y + 2 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 2 ≤ n)) :
    (6*(x - 1) + 2*y + 2 ≤ (n + 1) ∧ 6*(x - 1) + -2*y + 2 ≤ (n + 1) ∧ -6*(x - 1) + 2*y + -2 ≤ (n + 1) ∧ -6*(x - 1) + -2*y + -2 ≤ (n + 1) ∧ 5*(x - 1) + 5*y + 1 ≤ (n + 1) ∧ 5*(x - 1) + -5*y + 2 ≤ (n + 1) ∧ -5*(x - 1) + 5*y + -2 ≤ (n + 1) ∧ -5*(x - 1) + -5*y + -1 ≤ (n + 1) ∧ 2*(x - 1) + 8*y + 0 ≤ (n + 1) ∧ 2*(x - 1) + -8*y + 1 ≤ (n + 1) ∧ -2*(x - 1) + 8*y + -1 ≤ (n + 1) ∧ -2*(x - 1) + -8*y + 0 ≤ (n + 1)) := by omega

theorem p18_up_F_2 (x y n : ℤ) (h : (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -3 ≤ n ∧ -6*x + 2*y + 3 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + -2 ≤ n ∧ -5*x + 5*y + 2 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 2 ≤ n)) :
    (6*x + 2*y + -3 ≤ (n + 1) ∧ 6*x + -2*y + -3 ≤ (n + 1) ∧ -6*x + 2*y + 3 ≤ (n + 1) ∧ -6*x + -2*y + 3 ≤ (n + 1) ∧ 5*x + 5*y + -4 ≤ (n + 1) ∧ 5*x + -5*y + -1 ≤ (n + 1) ∧ -5*x + 5*y + 1 ≤ (n + 1) ∧ -5*x + -5*y + 4 ≤ (n + 1) ∧ 2*x + 8*y + -3 ≤ (n + 1) ∧ 2*x + -8*y + 1 ≤ (n + 1) ∧ -2*x + 8*y + -1 ≤ (n + 1) ∧ -2*x + -8*y + 3 ≤ (n + 1)) := by omega

theorem p18_mono_G (x y n : ℤ) (h : (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 1 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 0 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 2 ≤ n))) :
    (6*x + 2*y + 0 ≤ (n + 1) ∧ 6*x + -2*y + 0 ≤ (n + 1) ∧ -6*x + 2*y + 0 ≤ (n + 1) ∧ -6*x + -2*y + 0 ≤ (n + 1) ∧ 5*x + 5*y + -1 ≤ (n + 1) ∧ 5*x + -5*y + 1 ≤ (n + 1) ∧ -5*x + 5*y + -1 ≤ (n + 1) ∧ -5*x + -5*y + 1 ≤ (n + 1) ∧ 2*x + 8*y + -1 ≤ (n + 1) ∧ 2*x + -8*y + 1 ≤ (n + 1) ∧ -2*x + 8*y + -1 ≤ (n + 1) ∧ -2*x + -8*y + 1 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 0 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 2 ≤ (n + 1))) := by omega

theorem p18_pred_G (x y n : ℤ) (hn : 0 ≤ n) (h : (6*x + 2*y + 0 ≤ (n + 1) ∧ 6*x + -2*y + 0 ≤ (n + 1) ∧ -6*x + 2*y + 0 ≤ (n + 1) ∧ -6*x + -2*y + 0 ≤ (n + 1) ∧ 5*x + 5*y + -1 ≤ (n + 1) ∧ 5*x + -5*y + 1 ≤ (n + 1) ∧ -5*x + 5*y + -1 ≤ (n + 1) ∧ -5*x + -5*y + 1 ≤ (n + 1) ∧ 2*x + 8*y + -1 ≤ (n + 1) ∧ 2*x + -8*y + 1 ≤ (n + 1) ∧ -2*x + 8*y + -1 ≤ (n + 1) ∧ -2*x + -8*y + 1 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 0 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 2 ≤ (n + 1)))) :
    (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 1 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 0 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 2 ≤ n)) ∨
    (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 0 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ n)) ∨
    (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 2 ≤ n) ∨
    (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 2 ≤ n ∧ -2*x + 8*y + -2 ≤ n ∧ -2*x + -8*y + 1 ≤ n) := by omega

theorem p18_up_G_0 (x y n : ℤ) (h : (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 1 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 0 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 2 ≤ n))) :
    (6*x + 2*y + 0 ≤ (n + 1) ∧ 6*x + -2*y + 0 ≤ (n + 1) ∧ -6*x + 2*y + 0 ≤ (n + 1) ∧ -6*x + -2*y + 0 ≤ (n + 1) ∧ 5*x + 5*y + 0 ≤ (n + 1) ∧ 5*x + -5*y + 0 ≤ (n + 1) ∧ -5*x + 5*y + 0 ≤ (n + 1) ∧ -5*x + -5*y + 0 ≤ (n + 1) ∧ 2*x + 8*y + 0 ≤ (n + 1) ∧ 2*x + -8*y + 0 ≤ (n + 1) ∧ -2*x + 8*y + 0 ≤ (n + 1) ∧ -2*x + -8*y + 0 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ (n + 1))) := by omega

theorem p18_up_G_1 (x y n : ℤ) (h : (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 1 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 0 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 2 ≤ n))) :
    (6*x + 2*y + -1 ≤ (n + 1) ∧ 6*x + -2*y + -1 ≤ (n + 1) ∧ -6*x + 2*y + 1 ≤ (n + 1) ∧ -6*x + -2*y + 1 ≤ (n + 1) ∧ 5*x + 5*y + -2 ≤ (n + 1) ∧ 5*x + -5*y + 0 ≤ (n + 1) ∧ -5*x + 5*y + 0 ≤ (n + 1) ∧ -5*x + -5*y + 2 ≤ (n + 1) ∧ 2*x + 8*y + -2 ≤ (n + 1) ∧ 2*x + -8*y + 1 ≤ (n + 1) ∧ -2*x + 8*y + -1 ≤ (n + 1) ∧ -2*x + -8*y + 2 ≤ (n + 1)) := by omega

theorem p18_up_G_2 (x y n : ℤ) (h : (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 1 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 0 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 2 ≤ n))) :
    (6*x + 2*y + 1 ≤ (n + 1) ∧ 6*x + -2*y + 1 ≤ (n + 1) ∧ -6*x + 2*y + -1 ≤ (n + 1) ∧ -6*x + -2*y + -1 ≤ (n + 1) ∧ 5*x + 5*y + 0 ≤ (n + 1) ∧ 5*x + -5*y + 2 ≤ (n + 1) ∧ -5*x + 5*y + -2 ≤ (n + 1) ∧ -5*x + -5*y + 0 ≤ (n + 1) ∧ 2*x + 8*y + -1 ≤ (n + 1) ∧ 2*x + -8*y + 2 ≤ (n + 1) ∧ -2*x + 8*y + -2 ≤ (n + 1) ∧ -2*x + -8*y + 1 ≤ (n + 1)) := by omega

theorem p18_mono_H (x y n : ℤ) (h : (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 2 ≤ n)) :
    (6*x + 2*y + -1 ≤ (n + 1) ∧ 6*x + -2*y + -1 ≤ (n + 1) ∧ -6*x + 2*y + 1 ≤ (n + 1) ∧ -6*x + -2*y + 1 ≤ (n + 1) ∧ 5*x + 5*y + -2 ≤ (n + 1) ∧ 5*x + -5*y + 0 ≤ (n + 1) ∧ -5*x + 5*y + 0 ≤ (n + 1) ∧ -5*x + -5*y + 2 ≤ (n + 1) ∧ 2*x + 8*y + -2 ≤ (n + 1) ∧ 2*x + -8*y + 1 ≤ (n + 1) ∧ -2*x + 8*y + -1 ≤ (n + 1) ∧ -2*x + -8*y + 2 ≤ (n + 1)) := by omega

theorem p18_pred_H (x y n : ℤ) (hn : 0 ≤ n) (h : (6*x + 2*y + -1 ≤ (n + 1) ∧ 6*x + -2*y + -1 ≤ (n + 1) ∧ -6*x + 2*y + 1 ≤ (n + 1) ∧ -6*x + -2*y + 1 ≤ (n + 1) ∧ 5*x + 5*y + -2 ≤ (n + 1) ∧ 5*x + -5*y + 0 ≤ (n + 1) ∧ -5*x + 5*y + 0 ≤ (n + 1) ∧ -5*x + -5*y + 2 ≤ (n + 1) ∧ 2*x + 8*y + -2 ≤ (n + 1) ∧ 2*x + -8*y + 1 ≤ (n + 1) ∧ -2*x + 8*y + -1 ≤ (n + 1) ∧ -2*x + -8*y + 2 ≤ (n + 1))) :
    (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 2 ≤ n) ∨
    (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 1 ≤ n) ∨
    (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 1 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 0 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 2 ≤ n)) ∨
    (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 2 ≤ n ∧ -2*x + 8*y + -2 ≤ n ∧ -2*x + -8*y + 3 ≤ n) := by omega

theorem p18_up_H_0 (x y n : ℤ) (h : (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 2 ≤ n)) :
    (6*x + 2*y + -2 ≤ (n + 1) ∧ 6*x + -2*y + -2 ≤ (n + 1) ∧ -6*x + 2*y + 2 ≤ (n + 1) ∧ -6*x + -2*y + 2 ≤ (n + 1) ∧ 5*x + 5*y + -2 ≤ (n + 1) ∧ 5*x + -5*y + -1 ≤ (n + 1) ∧ -5*x + 5*y + 1 ≤ (n + 1) ∧ -5*x + -5*y + 2 ≤ (n + 1) ∧ 2*x + 8*y + -1 ≤ (n + 1) ∧ 2*x + -8*y + 0 ≤ (n + 1) ∧ -2*x + 8*y + 0 ≤ (n + 1) ∧ -2*x + -8*y + 1 ≤ (n + 1)) := by omega

theorem p18_up_H_1 (x y n : ℤ) (h : (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 2 ≤ n)) :
    (6*x + 2*y + 0 ≤ (n + 1) ∧ 6*x + -2*y + 0 ≤ (n + 1) ∧ -6*x + 2*y + 0 ≤ (n + 1) ∧ -6*x + -2*y + 0 ≤ (n + 1) ∧ 5*x + 5*y + -1 ≤ (n + 1) ∧ 5*x + -5*y + 1 ≤ (n + 1) ∧ -5*x + 5*y + -1 ≤ (n + 1) ∧ -5*x + -5*y + 1 ≤ (n + 1) ∧ 2*x + 8*y + -1 ≤ (n + 1) ∧ 2*x + -8*y + 1 ≤ (n + 1) ∧ -2*x + 8*y + -1 ≤ (n + 1) ∧ -2*x + -8*y + 1 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 0 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 2 ≤ (n + 1))) := by omega

theorem p18_up_H_2 (x y n : ℤ) (h : (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 2 ≤ n)) :
    (6*x + 2*y + -2 ≤ (n + 1) ∧ 6*x + -2*y + -2 ≤ (n + 1) ∧ -6*x + 2*y + 2 ≤ (n + 1) ∧ -6*x + -2*y + 2 ≤ (n + 1) ∧ 5*x + 5*y + -3 ≤ (n + 1) ∧ 5*x + -5*y + 0 ≤ (n + 1) ∧ -5*x + 5*y + 0 ≤ (n + 1) ∧ -5*x + -5*y + 3 ≤ (n + 1) ∧ 2*x + 8*y + -3 ≤ (n + 1) ∧ 2*x + -8*y + 2 ≤ (n + 1) ∧ -2*x + 8*y + -2 ≤ (n + 1) ∧ -2*x + -8*y + 3 ≤ (n + 1)) := by omega

theorem p18_mono_I (x y n : ℤ) (h : (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 2 ≤ n ∧ -2*x + 8*y + -2 ≤ n ∧ -2*x + -8*y + 1 ≤ n)) :
    (6*x + 2*y + 1 ≤ (n + 1) ∧ 6*x + -2*y + 1 ≤ (n + 1) ∧ -6*x + 2*y + -1 ≤ (n + 1) ∧ -6*x + -2*y + -1 ≤ (n + 1) ∧ 5*x + 5*y + 0 ≤ (n + 1) ∧ 5*x + -5*y + 2 ≤ (n + 1) ∧ -5*x + 5*y + -2 ≤ (n + 1) ∧ -5*x + -5*y + 0 ≤ (n + 1) ∧ 2*x + 8*y + -1 ≤ (n + 1) ∧ 2*x + -8*y + 2 ≤ (n + 1) ∧ -2*x + 8*y + -2 ≤ (n + 1) ∧ -2*x + -8*y + 1 ≤ (n + 1)) := by omega

theorem p18_pred_I (x y n : ℤ) (hn : 0 ≤ n) (h : (6*x + 2*y + 1 ≤ (n + 1) ∧ 6*x + -2*y + 1 ≤ (n + 1) ∧ -6*x + 2*y + -1 ≤ (n + 1) ∧ -6*x + -2*y + -1 ≤ (n + 1) ∧ 5*x + 5*y + 0 ≤ (n + 1) ∧ 5*x + -5*y + 2 ≤ (n + 1) ∧ -5*x + 5*y + -2 ≤ (n + 1) ∧ -5*x + -5*y + 0 ≤ (n + 1) ∧ 2*x + 8*y + -1 ≤ (n + 1) ∧ 2*x + -8*y + 2 ≤ (n + 1) ∧ -2*x + 8*y + -2 ≤ (n + 1) ∧ -2*x + -8*y + 1 ≤ (n + 1))) :
    (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 2 ≤ n ∧ -2*x + 8*y + -2 ≤ n ∧ -2*x + -8*y + 1 ≤ n) ∨
    (6*x + 2*y + 2 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + -2 ≤ n ∧ 5*x + 5*y + 1 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + -1 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 0 ≤ n) ∨
    (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 1 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 0 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 2 ≤ n)) ∨
    (6*x + 2*y + 2 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + -2 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 2 ≤ n) := by omega

theorem p18_up_I_0 (x y n : ℤ) (h : (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 2 ≤ n ∧ -2*x + 8*y + -2 ≤ n ∧ -2*x + -8*y + 1 ≤ n)) :
    (6*x + 2*y + 2 ≤ (n + 1) ∧ 6*x + -2*y + 2 ≤ (n + 1) ∧ -6*x + 2*y + -2 ≤ (n + 1) ∧ -6*x + -2*y + -2 ≤ (n + 1) ∧ 5*x + 5*y + 1 ≤ (n + 1) ∧ 5*x + -5*y + 2 ≤ (n + 1) ∧ -5*x + 5*y + -2 ≤ (n + 1) ∧ -5*x + -5*y + -1 ≤ (n + 1) ∧ 2*x + 8*y + 0 ≤ (n + 1) ∧ 2*x + -8*y + 1 ≤ (n + 1) ∧ -2*x + 8*y + -1 ≤ (n + 1) ∧ -2*x + -8*y + 0 ≤ (n + 1)) := by omega

theorem p18_up_I_1 (x y n : ℤ) (h : (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 2 ≤ n ∧ -2*x + 8*y + -2 ≤ n ∧ -2*x + -8*y + 1 ≤ n)) :
    (6*x + 2*y + 0 ≤ (n + 1) ∧ 6*x + -2*y + 0 ≤ (n + 1) ∧ -6*x + 2*y + 0 ≤ (n + 1) ∧ -6*x + -2*y + 0 ≤ (n + 1) ∧ 5*x + 5*y + -1 ≤ (n + 1) ∧ 5*x + -5*y + 1 ≤ (n + 1) ∧ -5*x + 5*y + -1 ≤ (n + 1) ∧ -5*x + -5*y + 1 ≤ (n + 1) ∧ 2*x + 8*y + -1 ≤ (n + 1) ∧ 2*x + -8*y + 1 ≤ (n + 1) ∧ -2*x + 8*y + -1 ≤ (n + 1) ∧ -2*x + -8*y + 1 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 0 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 2 ≤ (n + 1))) := by omega

theorem p18_up_I_2 (x y n : ℤ) (h : (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 2 ≤ n ∧ -2*x + 8*y + -2 ≤ n ∧ -2*x + -8*y + 1 ≤ n)) :
    (6*x + 2*y + 2 ≤ (n + 1) ∧ 6*x + -2*y + 2 ≤ (n + 1) ∧ -6*x + 2*y + -2 ≤ (n + 1) ∧ -6*x + -2*y + -2 ≤ (n + 1) ∧ 5*x + 5*y + 0 ≤ (n + 1) ∧ 5*x + -5*y + 3 ≤ (n + 1) ∧ -5*x + 5*y + -3 ≤ (n + 1) ∧ -5*x + -5*y + 0 ≤ (n + 1) ∧ 2*x + 8*y + -2 ≤ (n + 1) ∧ 2*x + -8*y + 3 ≤ (n + 1) ∧ -2*x + 8*y + -3 ≤ (n + 1) ∧ -2*x + -8*y + 2 ≤ (n + 1)) := by omega

theorem p18_mono_J (x y n : ℤ) (h : (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -3 ≤ n ∧ -6*x + 2*y + 3 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 3 ≤ n)) :
    (6*x + 2*y + -3 ≤ (n + 1) ∧ 6*x + -2*y + -3 ≤ (n + 1) ∧ -6*x + 2*y + 3 ≤ (n + 1) ∧ -6*x + -2*y + 3 ≤ (n + 1) ∧ 5*x + 5*y + -4 ≤ (n + 1) ∧ 5*x + -5*y + -1 ≤ (n + 1) ∧ -5*x + 5*y + 1 ≤ (n + 1) ∧ -5*x + -5*y + 4 ≤ (n + 1) ∧ 2*x + 8*y + -3 ≤ (n + 1) ∧ 2*x + -8*y + 1 ≤ (n + 1) ∧ -2*x + 8*y + -1 ≤ (n + 1) ∧ -2*x + -8*y + 3 ≤ (n + 1)) := by omega

theorem p18_pred_J (x y n : ℤ) (hn : 0 ≤ n) (h : (6*x + 2*y + -3 ≤ (n + 1) ∧ 6*x + -2*y + -3 ≤ (n + 1) ∧ -6*x + 2*y + 3 ≤ (n + 1) ∧ -6*x + -2*y + 3 ≤ (n + 1) ∧ 5*x + 5*y + -4 ≤ (n + 1) ∧ 5*x + -5*y + -1 ≤ (n + 1) ∧ -5*x + 5*y + 1 ≤ (n + 1) ∧ -5*x + -5*y + 4 ≤ (n + 1) ∧ 2*x + 8*y + -3 ≤ (n + 1) ∧ 2*x + -8*y + 1 ≤ (n + 1) ∧ -2*x + 8*y + -1 ≤ (n + 1) ∧ -2*x + -8*y + 3 ≤ (n + 1))) :
    (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -3 ≤ n ∧ -6*x + 2*y + 3 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 3 ≤ n) ∨
    (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -3 ≤ n ∧ -6*x + 2*y + 3 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + -2 ≤ n ∧ -5*x + 5*y + 2 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 2 ≤ n) ∨
    (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 2 ≤ n ∧ -2*x + 8*y + -2 ≤ n ∧ -2*x + -8*y + 3 ≤ n) ∨
    (6*(x + -1) + 2*y + 2 ≤ n ∧ 6*(x + -1) + -2*y + 2 ≤ n ∧ -6*(x + -1) + 2*y + -2 ≤ n ∧ -6*(x + -1) + -2*y + -2 ≤ n ∧ 5*(x + -1) + 5*y + 0 ≤ n ∧ 5*(x + -1) + -5*y + 3 ≤ n ∧ -5*(x + -1) + 5*y + -3 ≤ n ∧ -5*(x + -1) + -5*y + 0 ≤ n ∧ 2*(x + -1) + 8*y + -2 ≤ n ∧ 2*(x + -1) + -8*y + 3 ≤ n ∧ -2*(x + -1) + 8*y + -3 ≤ n ∧ -2*(x + -1) + -8*y + 2 ≤ n) := by omega

theorem p18_up_J_0 (x y n : ℤ) (h : (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -3 ≤ n ∧ -6*x + 2*y + 3 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 3 ≤ n)) :
    (6*x + 2*y + -3 ≤ (n + 1) ∧ 6*x + -2*y + -3 ≤ (n + 1) ∧ -6*x + 2*y + 3 ≤ (n + 1) ∧ -6*x + -2*y + 3 ≤ (n + 1) ∧ 5*x + 5*y + -3 ≤ (n + 1) ∧ 5*x + -5*y + -2 ≤ (n + 1) ∧ -5*x + 5*y + 2 ≤ (n + 1) ∧ -5*x + -5*y + 3 ≤ (n + 1) ∧ 2*x + 8*y + -2 ≤ (n + 1) ∧ 2*x + -8*y + 0 ≤ (n + 1) ∧ -2*x + 8*y + 0 ≤ (n + 1) ∧ -2*x + -8*y + 2 ≤ (n + 1)) := by omega

theorem p18_up_J_1 (x y n : ℤ) (h : (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -3 ≤ n ∧ -6*x + 2*y + 3 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 3 ≤ n)) :
    (6*x + 2*y + -2 ≤ (n + 1) ∧ 6*x + -2*y + -2 ≤ (n + 1) ∧ -6*x + 2*y + 2 ≤ (n + 1) ∧ -6*x + -2*y + 2 ≤ (n + 1) ∧ 5*x + 5*y + -3 ≤ (n + 1) ∧ 5*x + -5*y + 0 ≤ (n + 1) ∧ -5*x + 5*y + 0 ≤ (n + 1) ∧ -5*x + -5*y + 3 ≤ (n + 1) ∧ 2*x + 8*y + -3 ≤ (n + 1) ∧ 2*x + -8*y + 2 ≤ (n + 1) ∧ -2*x + 8*y + -2 ≤ (n + 1) ∧ -2*x + -8*y + 3 ≤ (n + 1)) := by omega

theorem p18_up_J_2 (x y n : ℤ) (h : (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -3 ≤ n ∧ -6*x + 2*y + 3 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 3 ≤ n)) :
    (6*(x + -1) + 2*y + 2 ≤ (n + 1) ∧ 6*(x + -1) + -2*y + 2 ≤ (n + 1) ∧ -6*(x + -1) + 2*y + -2 ≤ (n + 1) ∧ -6*(x + -1) + -2*y + -2 ≤ (n + 1) ∧ 5*(x + -1) + 5*y + 0 ≤ (n + 1) ∧ 5*(x + -1) + -5*y + 3 ≤ (n + 1) ∧ -5*(x + -1) + 5*y + -3 ≤ (n + 1) ∧ -5*(x + -1) + -5*y + 0 ≤ (n + 1) ∧ 2*(x + -1) + 8*y + -2 ≤ (n + 1) ∧ 2*(x + -1) + -8*y + 3 ≤ (n + 1) ∧ -2*(x + -1) + 8*y + -3 ≤ (n + 1) ∧ -2*(x + -1) + -8*y + 2 ≤ (n + 1)) := by omega

theorem p18_mono_K (x y n : ℤ) (h : (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 2 ≤ n ∧ -2*x + 8*y + -2 ≤ n ∧ -2*x + -8*y + 3 ≤ n)) :
    (6*x + 2*y + -2 ≤ (n + 1) ∧ 6*x + -2*y + -2 ≤ (n + 1) ∧ -6*x + 2*y + 2 ≤ (n + 1) ∧ -6*x + -2*y + 2 ≤ (n + 1) ∧ 5*x + 5*y + -3 ≤ (n + 1) ∧ 5*x + -5*y + 0 ≤ (n + 1) ∧ -5*x + 5*y + 0 ≤ (n + 1) ∧ -5*x + -5*y + 3 ≤ (n + 1) ∧ 2*x + 8*y + -3 ≤ (n + 1) ∧ 2*x + -8*y + 2 ≤ (n + 1) ∧ -2*x + 8*y + -2 ≤ (n + 1) ∧ -2*x + -8*y + 3 ≤ (n + 1)) := by omega

theorem p18_pred_K (x y n : ℤ) (hn : 0 ≤ n) (h : (6*x + 2*y + -2 ≤ (n + 1) ∧ 6*x + -2*y + -2 ≤ (n + 1) ∧ -6*x + 2*y + 2 ≤ (n + 1) ∧ -6*x + -2*y + 2 ≤ (n + 1) ∧ 5*x + 5*y + -3 ≤ (n + 1) ∧ 5*x + -5*y + 0 ≤ (n + 1) ∧ -5*x + 5*y + 0 ≤ (n + 1) ∧ -5*x + -5*y + 3 ≤ (n + 1) ∧ 2*x + 8*y + -3 ≤ (n + 1) ∧ 2*x + -8*y + 2 ≤ (n + 1) ∧ -2*x + 8*y + -2 ≤ (n + 1) ∧ -2*x + -8*y + 3 ≤ (n + 1))) :
    (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 2 ≤ n ∧ -2*x + 8*y + -2 ≤ n ∧ -2*x + -8*y + 3 ≤ n) ∨
    (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 2 ≤ n) ∨
    (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -3 ≤ n ∧ -6*x + 2*y + 3 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 3 ≤ n) ∨
    (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -4 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 4 ≤ n) := by omega

theorem p18_up_K_0 (x y n : ℤ) (h : (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 2 ≤ n ∧ -2*x + 8*y + -2 ≤ n ∧ -2*x + -8*y + 3 ≤ n)) :
    (6*x + 2*y + -1 ≤ (n + 1) ∧ 6*x + -2*y + -1 ≤ (n + 1) ∧ -6*x + 2*y + 1 ≤ (n + 1) ∧ -6*x + -2*y + 1 ≤ (n + 1) ∧ 5*x + 5*y + -2 ≤ (n + 1) ∧ 5*x + -5*y + 0 ≤ (n + 1) ∧ -5*x + 5*y + 0 ≤ (n + 1) ∧ -5*x + -5*y + 2 ≤ (n + 1) ∧ 2*x + 8*y + -2 ≤ (n + 1) ∧ 2*x + -8*y + 1 ≤ (n + 1) ∧ -2*x + 8*y + -1 ≤ (n + 1) ∧ -2*x + -8*y + 2 ≤ (n + 1)) := by omega

theorem p18_up_K_1 (x y n : ℤ) (h : (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 2 ≤ n ∧ -2*x + 8*y + -2 ≤ n ∧ -2*x + -8*y + 3 ≤ n)) :
    (6*x + 2*y + -3 ≤ (n + 1) ∧ 6*x + -2*y + -3 ≤ (n + 1) ∧ -6*x + 2*y + 3 ≤ (n + 1) ∧ -6*x + -2*y + 3 ≤ (n + 1) ∧ 5*x + 5*y + -4 ≤ (n + 1) ∧ 5*x + -5*y + -1 ≤ (n + 1) ∧ -5*x + 5*y + 1 ≤ (n + 1) ∧ -5*x + -5*y + 4 ≤ (n + 1) ∧ 2*x + 8*y + -3 ≤ (n + 1) ∧ 2*x + -8*y + 1 ≤ (n + 1) ∧ -2*x + 8*y + -1 ≤ (n + 1) ∧ -2*x + -8*y + 3 ≤ (n + 1)) := by omega

theorem p18_up_K_2 (x y n : ℤ) (h : (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 2 ≤ n ∧ -2*x + 8*y + -2 ≤ n ∧ -2*x + -8*y + 3 ≤ n)) :
    (6*x + 2*y + -3 ≤ (n + 1) ∧ 6*x + -2*y + -1 ≤ (n + 1) ∧ -6*x + 2*y + 1 ≤ (n + 1) ∧ -6*x + -2*y + 3 ≤ (n + 1) ∧ 5*x + 5*y + -4 ≤ (n + 1) ∧ 5*x + -5*y + 1 ≤ (n + 1) ∧ -5*x + 5*y + -1 ≤ (n + 1) ∧ -5*x + -5*y + 4 ≤ (n + 1) ∧ 2*x + 8*y + -4 ≤ (n + 1) ∧ 2*x + -8*y + 3 ≤ (n + 1) ∧ -2*x + 8*y + -3 ≤ (n + 1) ∧ -2*x + -8*y + 4 ≤ (n + 1)) := by omega

theorem p18_mono_L (x y n : ℤ) (h : (6*x + 2*y + 2 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + -2 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 2 ≤ n)) :
    (6*x + 2*y + 2 ≤ (n + 1) ∧ 6*x + -2*y + 2 ≤ (n + 1) ∧ -6*x + 2*y + -2 ≤ (n + 1) ∧ -6*x + -2*y + -2 ≤ (n + 1) ∧ 5*x + 5*y + 0 ≤ (n + 1) ∧ 5*x + -5*y + 3 ≤ (n + 1) ∧ -5*x + 5*y + -3 ≤ (n + 1) ∧ -5*x + -5*y + 0 ≤ (n + 1) ∧ 2*x + 8*y + -2 ≤ (n + 1) ∧ 2*x + -8*y + 3 ≤ (n + 1) ∧ -2*x + 8*y + -3 ≤ (n + 1) ∧ -2*x + -8*y + 2 ≤ (n + 1)) := by omega

theorem p18_pred_L (x y n : ℤ) (hn : 0 ≤ n) (h : (6*x + 2*y + 2 ≤ (n + 1) ∧ 6*x + -2*y + 2 ≤ (n + 1) ∧ -6*x + 2*y + -2 ≤ (n + 1) ∧ -6*x + -2*y + -2 ≤ (n + 1) ∧ 5*x + 5*y + 0 ≤ (n + 1) ∧ 5*x + -5*y + 3 ≤ (n + 1) ∧ -5*x + 5*y + -3 ≤ (n + 1) ∧ -5*x + -5*y + 0 ≤ (n + 1) ∧ 2*x + 8*y + -2 ≤ (n + 1) ∧ 2*x + -8*y + 3 ≤ (n + 1) ∧ -2*x + 8*y + -3 ≤ (n + 1) ∧ -2*x + -8*y + 2 ≤ (n + 1))) :
    (6*x + 2*y + 2 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + -2 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 2 ≤ n) ∨
    (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 2 ≤ n ∧ -2*x + 8*y + -2 ≤ n ∧ -2*x + -8*y + 1 ≤ n) ∨
    (6*(x + 1) + 2*y + -3 ≤ n ∧ 6*(x + 1) + -2*y + -3 ≤ n ∧ -6*(x + 1) + 2*y + 3 ≤ n ∧ -6*(x + 1) + -2*y + 3 ≤ n ∧ 5*(x + 1) + 5*y + -4 ≤ n ∧ 5*(x + 1) + -5*y + -1 ≤ n ∧ -5*(x + 1) + 5*y + 1 ≤ n ∧ -5*(x + 1) + -5*y + 4 ≤ n ∧ 2*(x + 1) + 8*y + -3 ≤ n ∧ 2*(x + 1) + -8*y + 1 ≤ n ∧ -2*(x + 1) + 8*y + -1 ≤ n ∧ -2*(x + 1) + -8*y + 3 ≤ n) ∨
    (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 3 ≤ n ∧ -6*x + 2*y + -3 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 3 ≤ n) := by omega

theorem p18_up_L_0 (x y n : ℤ) (h : (6*x + 2*y + 2 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + -2 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 2 ≤ n)) :
    (6*x + 2*y + 1 ≤ (n + 1) ∧ 6*x + -2*y + 1 ≤ (n + 1) ∧ -6*x + 2*y + -1 ≤ (n + 1) ∧ -6*x + -2*y + -1 ≤ (n + 1) ∧ 5*x + 5*y + 0 ≤ (n + 1) ∧ 5*x + -5*y + 2 ≤ (n + 1) ∧ -5*x + 5*y + -2 ≤ (n + 1) ∧ -5*x + -5*y + 0 ≤ (n + 1) ∧ 2*x + 8*y + -1 ≤ (n + 1) ∧ 2*x + -8*y + 2 ≤ (n + 1) ∧ -2*x + 8*y + -2 ≤ (n + 1) ∧ -2*x + -8*y + 1 ≤ (n + 1)) := by omega

theorem p18_up_L_1 (x y n : ℤ) (h : (6*x + 2*y + 2 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + -2 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 2 ≤ n)) :
    (6*(x + 1) + 2*y + -3 ≤ (n + 1) ∧ 6*(x + 1) + -2*y + -3 ≤ (n + 1) ∧ -6*(x + 1) + 2*y + 3 ≤ (n + 1) ∧ -6*(x + 1) + -2*y + 3 ≤ (n + 1) ∧ 5*(x + 1) + 5*y + -4 ≤ (n + 1) ∧ 5*(x + 1) + -5*y + -1 ≤ (n + 1) ∧ -5*(x + 1) + 5*y + 1 ≤ (n + 1) ∧ -5*(x + 1) + -5*y + 4 ≤ (n + 1) ∧ 2*(x + 1) + 8*y + -3 ≤ (n + 1) ∧ 2*(x + 1) + -8*y + 1 ≤ (n + 1) ∧ -2*(x + 1) + 8*y + -1 ≤ (n + 1) ∧ -2*(x + 1) + -8*y + 3 ≤ (n + 1)) := by omega

theorem p18_up_L_2 (x y n : ℤ) (h : (6*x + 2*y + 2 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + -2 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 2 ≤ n)) :
    (6*x + 2*y + 1 ≤ (n + 1) ∧ 6*x + -2*y + 3 ≤ (n + 1) ∧ -6*x + 2*y + -3 ≤ (n + 1) ∧ -6*x + -2*y + -1 ≤ (n + 1) ∧ 5*x + 5*y + -1 ≤ (n + 1) ∧ 5*x + -5*y + 4 ≤ (n + 1) ∧ -5*x + 5*y + -4 ≤ (n + 1) ∧ -5*x + -5*y + 1 ≤ (n + 1) ∧ 2*x + 8*y + -3 ≤ (n + 1) ∧ 2*x + -8*y + 4 ≤ (n + 1) ∧ -2*x + 8*y + -4 ≤ (n + 1) ∧ -2*x + -8*y + 3 ≤ (n + 1)) := by omega

theorem p18_mono_M (x y n : ℤ) (h : (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -4 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 4 ≤ n)) :
    (6*x + 2*y + -3 ≤ (n + 1) ∧ 6*x + -2*y + -1 ≤ (n + 1) ∧ -6*x + 2*y + 1 ≤ (n + 1) ∧ -6*x + -2*y + 3 ≤ (n + 1) ∧ 5*x + 5*y + -4 ≤ (n + 1) ∧ 5*x + -5*y + 1 ≤ (n + 1) ∧ -5*x + 5*y + -1 ≤ (n + 1) ∧ -5*x + -5*y + 4 ≤ (n + 1) ∧ 2*x + 8*y + -4 ≤ (n + 1) ∧ 2*x + -8*y + 3 ≤ (n + 1) ∧ -2*x + 8*y + -3 ≤ (n + 1) ∧ -2*x + -8*y + 4 ≤ (n + 1)) := by omega

theorem p18_pred_M (x y n : ℤ) (hn : 0 ≤ n) (h : (6*x + 2*y + -3 ≤ (n + 1) ∧ 6*x + -2*y + -1 ≤ (n + 1) ∧ -6*x + 2*y + 1 ≤ (n + 1) ∧ -6*x + -2*y + 3 ≤ (n + 1) ∧ 5*x + 5*y + -4 ≤ (n + 1) ∧ 5*x + -5*y + 1 ≤ (n + 1) ∧ -5*x + 5*y + -1 ≤ (n + 1) ∧ -5*x + -5*y + 4 ≤ (n + 1) ∧ 2*x + 8*y + -4 ≤ (n + 1) ∧ 2*x + -8*y + 3 ≤ (n + 1) ∧ -2*x + 8*y + -3 ≤ (n + 1) ∧ -2*x + -8*y + 4 ≤ (n + 1))) :
    (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -4 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 4 ≤ n) ∨
    (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 2 ≤ n ∧ -2*x + 8*y + -2 ≤ n ∧ -2*x + -8*y + 3 ≤ n) ∨
    (6*x + 2*y + -4 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 4 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 5 ≤ n) ∨
    (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 5 ≤ n) := by omega

theorem p18_up_M_0 (x y n : ℤ) (h : (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -4 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 4 ≤ n)) :
    (6*x + 2*y + -2 ≤ (n + 1) ∧ 6*x + -2*y + -2 ≤ (n + 1) ∧ -6*x + 2*y + 2 ≤ (n + 1) ∧ -6*x + -2*y + 2 ≤ (n + 1) ∧ 5*x + 5*y + -3 ≤ (n + 1) ∧ 5*x + -5*y + 0 ≤ (n + 1) ∧ -5*x + 5*y + 0 ≤ (n + 1) ∧ -5*x + -5*y + 3 ≤ (n + 1) ∧ 2*x + 8*y + -3 ≤ (n + 1) ∧ 2*x + -8*y + 2 ≤ (n + 1) ∧ -2*x + 8*y + -2 ≤ (n + 1) ∧ -2*x + -8*y + 3 ≤ (n + 1)) := by omega

theorem p18_up_M_1 (x y n : ℤ) (h : (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -4 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 4 ≤ n)) :
    (6*x + 2*y + -4 ≤ (n + 1) ∧ 6*x + -2*y + -2 ≤ (n + 1) ∧ -6*x + 2*y + 2 ≤ (n + 1) ∧ -6*x + -2*y + 4 ≤ (n + 1) ∧ 5*x + 5*y + -5 ≤ (n + 1) ∧ 5*x + -5*y + 0 ≤ (n + 1) ∧ -5*x + 5*y + 0 ≤ (n + 1) ∧ -5*x + -5*y + 5 ≤ (n + 1) ∧ 2*x + 8*y + -5 ≤ (n + 1) ∧ 2*x + -8*y + 3 ≤ (n + 1) ∧ -2*x + 8*y + -3 ≤ (n + 1) ∧ -2*x + -8*y + 5 ≤ (n + 1)) := by omega

theorem p18_up_M_2 (x y n : ℤ) (h : (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -4 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 4 ≤ n)) :
    (6*x + 2*y + -2 ≤ (n + 1) ∧ 6*x + -2*y + 0 ≤ (n + 1) ∧ -6*x + 2*y + 0 ≤ (n + 1) ∧ -6*x + -2*y + 2 ≤ (n + 1) ∧ 5*x + 5*y + -4 ≤ (n + 1) ∧ 5*x + -5*y + 2 ≤ (n + 1) ∧ -5*x + 5*y + -2 ≤ (n + 1) ∧ -5*x + -5*y + 4 ≤ (n + 1) ∧ 2*x + 8*y + -5 ≤ (n + 1) ∧ 2*x + -8*y + 4 ≤ (n + 1) ∧ -2*x + 8*y + -4 ≤ (n + 1) ∧ -2*x + -8*y + 5 ≤ (n + 1)) := by omega

theorem p18_mono_N (x y n : ℤ) (h : (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 3 ≤ n ∧ -6*x + 2*y + -3 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 3 ≤ n)) :
    (6*x + 2*y + 1 ≤ (n + 1) ∧ 6*x + -2*y + 3 ≤ (n + 1) ∧ -6*x + 2*y + -3 ≤ (n + 1) ∧ -6*x + -2*y + -1 ≤ (n + 1) ∧ 5*x + 5*y + -1 ≤ (n + 1) ∧ 5*x + -5*y + 4 ≤ (n + 1) ∧ -5*x + 5*y + -4 ≤ (n + 1) ∧ -5*x + -5*y + 1 ≤ (n + 1) ∧ 2*x + 8*y + -3 ≤ (n + 1) ∧ 2*x + -8*y + 4 ≤ (n + 1) ∧ -2*x + 8*y + -4 ≤ (n + 1) ∧ -2*x + -8*y + 3 ≤ (n + 1)) := by omega

theorem p18_pred_N (x y n : ℤ) (hn : 0 ≤ n) (h : (6*x + 2*y + 1 ≤ (n + 1) ∧ 6*x + -2*y + 3 ≤ (n + 1) ∧ -6*x + 2*y + -3 ≤ (n + 1) ∧ -6*x + -2*y + -1 ≤ (n + 1) ∧ 5*x + 5*y + -1 ≤ (n + 1) ∧ 5*x + -5*y + 4 ≤ (n + 1) ∧ -5*x + 5*y + -4 ≤ (n + 1) ∧ -5*x + -5*y + 1 ≤ (n + 1) ∧ 2*x + 8*y + -3 ≤ (n + 1) ∧ 2*x + -8*y + 4 ≤ (n + 1) ∧ -2*x + 8*y + -4 ≤ (n + 1) ∧ -2*x + -8*y + 3 ≤ (n + 1))) :
    (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 3 ≤ n ∧ -6*x + 2*y + -3 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 3 ≤ n) ∨
    (6*x + 2*y + 2 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + -2 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 2 ≤ n) ∨
    (6*(x + 1) + 2*y + -4 ≤ n ∧ 6*(x + 1) + -2*y + -2 ≤ n ∧ -6*(x + 1) + 2*y + 2 ≤ n ∧ -6*(x + 1) + -2*y + 4 ≤ n ∧ 5*(x + 1) + 5*y + -5 ≤ n ∧ 5*(x + 1) + -5*y + 0 ≤ n ∧ -5*(x + 1) + 5*y + 0 ≤ n ∧ -5*(x + 1) + -5*y + 5 ≤ n ∧ 2*(x + 1) + 8*y + -5 ≤ n ∧ 2*(x + 1) + -8*y + 3 ≤ n ∧ -2*(x + 1) + 8*y + -3 ≤ n ∧ -2*(x + 1) + -8*y + 5 ≤ n) ∨
    (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -4 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 4 ≤ n) := by omega

theorem p18_up_N_0 (x y n : ℤ) (h : (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 3 ≤ n ∧ -6*x + 2*y + -3 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 3 ≤ n)) :
    (6*x + 2*y + 2 ≤ (n + 1) ∧ 6*x + -2*y + 2 ≤ (n + 1) ∧ -6*x + 2*y + -2 ≤ (n + 1) ∧ -6*x + -2*y + -2 ≤ (n + 1) ∧ 5*x + 5*y + 0 ≤ (n + 1) ∧ 5*x + -5*y + 3 ≤ (n + 1) ∧ -5*x + 5*y + -3 ≤ (n + 1) ∧ -5*x + -5*y + 0 ≤ (n + 1) ∧ 2*x + 8*y + -2 ≤ (n + 1) ∧ 2*x + -8*y + 3 ≤ (n + 1) ∧ -2*x + 8*y + -3 ≤ (n + 1) ∧ -2*x + -8*y + 2 ≤ (n + 1)) := by omega

theorem p18_up_N_1 (x y n : ℤ) (h : (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 3 ≤ n ∧ -6*x + 2*y + -3 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 3 ≤ n)) :
    (6*(x + 1) + 2*y + -4 ≤ (n + 1) ∧ 6*(x + 1) + -2*y + -2 ≤ (n + 1) ∧ -6*(x + 1) + 2*y + 2 ≤ (n + 1) ∧ -6*(x + 1) + -2*y + 4 ≤ (n + 1) ∧ 5*(x + 1) + 5*y + -5 ≤ (n + 1) ∧ 5*(x + 1) + -5*y + 0 ≤ (n + 1) ∧ -5*(x + 1) + 5*y + 0 ≤ (n + 1) ∧ -5*(x + 1) + -5*y + 5 ≤ (n + 1) ∧ 2*(x + 1) + 8*y + -5 ≤ (n + 1) ∧ 2*(x + 1) + -8*y + 3 ≤ (n + 1) ∧ -2*(x + 1) + 8*y + -3 ≤ (n + 1) ∧ -2*(x + 1) + -8*y + 5 ≤ (n + 1)) := by omega

theorem p18_up_N_2 (x y n : ℤ) (h : (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 3 ≤ n ∧ -6*x + 2*y + -3 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 3 ≤ n)) :
    (6*x + 2*y + 0 ≤ (n + 1) ∧ 6*x + -2*y + 2 ≤ (n + 1) ∧ -6*x + 2*y + -2 ≤ (n + 1) ∧ -6*x + -2*y + 0 ≤ (n + 1) ∧ 5*x + 5*y + -2 ≤ (n + 1) ∧ 5*x + -5*y + 4 ≤ (n + 1) ∧ -5*x + 5*y + -4 ≤ (n + 1) ∧ -5*x + -5*y + 2 ≤ (n + 1) ∧ 2*x + 8*y + -4 ≤ (n + 1) ∧ 2*x + -8*y + 5 ≤ (n + 1) ∧ -2*x + 8*y + -5 ≤ (n + 1) ∧ -2*x + -8*y + 4 ≤ (n + 1)) := by omega

theorem p18_mono_O (x y n : ℤ) (h : (6*x + 2*y + -4 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 4 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 5 ≤ n)) :
    (6*x + 2*y + -4 ≤ (n + 1) ∧ 6*x + -2*y + -2 ≤ (n + 1) ∧ -6*x + 2*y + 2 ≤ (n + 1) ∧ -6*x + -2*y + 4 ≤ (n + 1) ∧ 5*x + 5*y + -5 ≤ (n + 1) ∧ 5*x + -5*y + 0 ≤ (n + 1) ∧ -5*x + 5*y + 0 ≤ (n + 1) ∧ -5*x + -5*y + 5 ≤ (n + 1) ∧ 2*x + 8*y + -5 ≤ (n + 1) ∧ 2*x + -8*y + 3 ≤ (n + 1) ∧ -2*x + 8*y + -3 ≤ (n + 1) ∧ -2*x + -8*y + 5 ≤ (n + 1)) := by omega

theorem p18_pred_O (x y n : ℤ) (hn : 0 ≤ n) (h : (6*x + 2*y + -4 ≤ (n + 1) ∧ 6*x + -2*y + -2 ≤ (n + 1) ∧ -6*x + 2*y + 2 ≤ (n + 1) ∧ -6*x + -2*y + 4 ≤ (n + 1) ∧ 5*x + 5*y + -5 ≤ (n + 1) ∧ 5*x + -5*y + 0 ≤ (n + 1) ∧ -5*x + 5*y + 0 ≤ (n + 1) ∧ -5*x + -5*y + 5 ≤ (n + 1) ∧ 2*x + 8*y + -5 ≤ (n + 1) ∧ 2*x + -8*y + 3 ≤ (n + 1) ∧ -2*x + 8*y + -3 ≤ (n + 1) ∧ -2*x + -8*y + 5 ≤ (n + 1))) :
    (6*x + 2*y + -4 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 4 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 5 ≤ n) ∨
    (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -4 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 4 ≤ n) ∨
    (6*(x - 1) + 2*y + 1 ≤ n ∧ 6*(x - 1) + -2*y + 3 ≤ n ∧ -6*(x - 1) + 2*y + -3 ≤ n ∧ -6*(x - 1) + -2*y + -1 ≤ n ∧ 5*(x - 1) + 5*y + -1 ≤ n ∧ 5*(x - 1) + -5*y + 4 ≤ n ∧ -5*(x - 1) + 5*y + -4 ≤ n ∧ -5*(x - 1) + -5*y + 1 ≤ n ∧ 2*(x - 1) + 8*y + -3 ≤ n ∧ 2*(x - 1) + -8*y + 4 ≤ n ∧ -2*(x - 1) + 8*y + -4 ≤ n ∧ -2*(x - 1) + -8*y + 3 ≤ n) ∨
    (6*x + 2*y + -4 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 4 ≤ n ∧ 5*x + 5*y + -6 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 6 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 6 ≤ n) := by omega

theorem p18_up_O_0 (x y n : ℤ) (h : (6*x + 2*y + -4 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 4 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 5 ≤ n)) :
    (6*x + 2*y + -3 ≤ (n + 1) ∧ 6*x + -2*y + -1 ≤ (n + 1) ∧ -6*x + 2*y + 1 ≤ (n + 1) ∧ -6*x + -2*y + 3 ≤ (n + 1) ∧ 5*x + 5*y + -4 ≤ (n + 1) ∧ 5*x + -5*y + 1 ≤ (n + 1) ∧ -5*x + 5*y + -1 ≤ (n + 1) ∧ -5*x + -5*y + 4 ≤ (n + 1) ∧ 2*x + 8*y + -4 ≤ (n + 1) ∧ 2*x + -8*y + 3 ≤ (n + 1) ∧ -2*x + 8*y + -3 ≤ (n + 1) ∧ -2*x + -8*y + 4 ≤ (n + 1)) := by omega

theorem p18_up_O_1 (x y n : ℤ) (h : (6*x + 2*y + -4 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 4 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 5 ≤ n)) :
    (6*(x - 1) + 2*y + 1 ≤ (n + 1) ∧ 6*(x - 1) + -2*y + 3 ≤ (n + 1) ∧ -6*(x - 1) + 2*y + -3 ≤ (n + 1) ∧ -6*(x - 1) + -2*y + -1 ≤ (n + 1) ∧ 5*(x - 1) + 5*y + -1 ≤ (n + 1) ∧ 5*(x - 1) + -5*y + 4 ≤ (n + 1) ∧ -5*(x - 1) + 5*y + -4 ≤ (n + 1) ∧ -5*(x - 1) + -5*y + 1 ≤ (n + 1) ∧ 2*(x - 1) + 8*y + -3 ≤ (n + 1) ∧ 2*(x - 1) + -8*y + 4 ≤ (n + 1) ∧ -2*(x - 1) + 8*y + -4 ≤ (n + 1) ∧ -2*(x - 1) + -8*y + 3 ≤ (n + 1)) := by omega

theorem p18_up_O_2 (x y n : ℤ) (h : (6*x + 2*y + -4 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 4 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 5 ≤ n)) :
    (6*x + 2*y + -4 ≤ (n + 1) ∧ 6*x + -2*y + -2 ≤ (n + 1) ∧ -6*x + 2*y + 2 ≤ (n + 1) ∧ -6*x + -2*y + 4 ≤ (n + 1) ∧ 5*x + 5*y + -6 ≤ (n + 1) ∧ 5*x + -5*y + 1 ≤ (n + 1) ∧ -5*x + 5*y + -1 ≤ (n + 1) ∧ -5*x + -5*y + 6 ≤ (n + 1) ∧ 2*x + 8*y + -6 ≤ (n + 1) ∧ 2*x + -8*y + 4 ≤ (n + 1) ∧ -2*x + 8*y + -4 ≤ (n + 1) ∧ -2*x + -8*y + 6 ≤ (n + 1)) := by omega

theorem p18_mono_P (x y n : ℤ) (h : (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 5 ≤ n)) :
    (6*x + 2*y + -2 ≤ (n + 1) ∧ 6*x + -2*y + 0 ≤ (n + 1) ∧ -6*x + 2*y + 0 ≤ (n + 1) ∧ -6*x + -2*y + 2 ≤ (n + 1) ∧ 5*x + 5*y + -4 ≤ (n + 1) ∧ 5*x + -5*y + 2 ≤ (n + 1) ∧ -5*x + 5*y + -2 ≤ (n + 1) ∧ -5*x + -5*y + 4 ≤ (n + 1) ∧ 2*x + 8*y + -5 ≤ (n + 1) ∧ 2*x + -8*y + 4 ≤ (n + 1) ∧ -2*x + 8*y + -4 ≤ (n + 1) ∧ -2*x + -8*y + 5 ≤ (n + 1)) := by omega

theorem p18_pred_P (x y n : ℤ) (hn : 0 ≤ n) (h : (6*x + 2*y + -2 ≤ (n + 1) ∧ 6*x + -2*y + 0 ≤ (n + 1) ∧ -6*x + 2*y + 0 ≤ (n + 1) ∧ -6*x + -2*y + 2 ≤ (n + 1) ∧ 5*x + 5*y + -4 ≤ (n + 1) ∧ 5*x + -5*y + 2 ≤ (n + 1) ∧ -5*x + 5*y + -2 ≤ (n + 1) ∧ -5*x + -5*y + 4 ≤ (n + 1) ∧ 2*x + 8*y + -5 ≤ (n + 1) ∧ 2*x + -8*y + 4 ≤ (n + 1) ∧ -2*x + 8*y + -4 ≤ (n + 1) ∧ -2*x + -8*y + 5 ≤ (n + 1))) :
    (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 5 ≤ n) ∨
    (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -4 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 4 ≤ n) ∨
    (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 6 ≤ n) ∨
    (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 5 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -4 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 6 ≤ n)) := by omega

theorem p18_up_P_0 (x y n : ℤ) (h : (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 5 ≤ n)) :
    (6*x + 2*y + -3 ≤ (n + 1) ∧ 6*x + -2*y + -1 ≤ (n + 1) ∧ -6*x + 2*y + 1 ≤ (n + 1) ∧ -6*x + -2*y + 3 ≤ (n + 1) ∧ 5*x + 5*y + -4 ≤ (n + 1) ∧ 5*x + -5*y + 1 ≤ (n + 1) ∧ -5*x + 5*y + -1 ≤ (n + 1) ∧ -5*x + -5*y + 4 ≤ (n + 1) ∧ 2*x + 8*y + -4 ≤ (n + 1) ∧ 2*x + -8*y + 3 ≤ (n + 1) ∧ -2*x + 8*y + -3 ≤ (n + 1) ∧ -2*x + -8*y + 4 ≤ (n + 1)) := by omega

theorem p18_up_P_1 (x y n : ℤ) (h : (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 5 ≤ n)) :
    (6*x + 2*y + -3 ≤ (n + 1) ∧ 6*x + -2*y + -1 ≤ (n + 1) ∧ -6*x + 2*y + 1 ≤ (n + 1) ∧ -6*x + -2*y + 3 ≤ (n + 1) ∧ 5*x + 5*y + -5 ≤ (n + 1) ∧ 5*x + -5*y + 2 ≤ (n + 1) ∧ -5*x + 5*y + -2 ≤ (n + 1) ∧ -5*x + -5*y + 5 ≤ (n + 1) ∧ 2*x + 8*y + -6 ≤ (n + 1) ∧ 2*x + -8*y + 5 ≤ (n + 1) ∧ -2*x + 8*y + -5 ≤ (n + 1) ∧ -2*x + -8*y + 6 ≤ (n + 1)) := by omega

theorem p18_up_P_2 (x y n : ℤ) (h : (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 5 ≤ n)) :
    (6*x + 2*y + -1 ≤ (n + 1) ∧ 6*x + -2*y + 1 ≤ (n + 1) ∧ -6*x + 2*y + -1 ≤ (n + 1) ∧ -6*x + -2*y + 1 ≤ (n + 1) ∧ 5*x + 5*y + -3 ≤ (n + 1) ∧ 5*x + -5*y + 3 ≤ (n + 1) ∧ -5*x + 5*y + -3 ≤ (n + 1) ∧ -5*x + -5*y + 3 ≤ (n + 1) ∧ 2*x + 8*y + -5 ≤ (n + 1) ∧ 2*x + -8*y + 5 ≤ (n + 1) ∧ -2*x + 8*y + -5 ≤ (n + 1) ∧ -2*x + -8*y + 5 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -4 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 6 ≤ (n + 1))) := by omega

theorem p18_mono_Q (x y n : ℤ) (h : (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -4 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 4 ≤ n)) :
    (6*x + 2*y + 0 ≤ (n + 1) ∧ 6*x + -2*y + 2 ≤ (n + 1) ∧ -6*x + 2*y + -2 ≤ (n + 1) ∧ -6*x + -2*y + 0 ≤ (n + 1) ∧ 5*x + 5*y + -2 ≤ (n + 1) ∧ 5*x + -5*y + 4 ≤ (n + 1) ∧ -5*x + 5*y + -4 ≤ (n + 1) ∧ -5*x + -5*y + 2 ≤ (n + 1) ∧ 2*x + 8*y + -4 ≤ (n + 1) ∧ 2*x + -8*y + 5 ≤ (n + 1) ∧ -2*x + 8*y + -5 ≤ (n + 1) ∧ -2*x + -8*y + 4 ≤ (n + 1)) := by omega

theorem p18_pred_Q (x y n : ℤ) (hn : 0 ≤ n) (h : (6*x + 2*y + 0 ≤ (n + 1) ∧ 6*x + -2*y + 2 ≤ (n + 1) ∧ -6*x + 2*y + -2 ≤ (n + 1) ∧ -6*x + -2*y + 0 ≤ (n + 1) ∧ 5*x + 5*y + -2 ≤ (n + 1) ∧ 5*x + -5*y + 4 ≤ (n + 1) ∧ -5*x + 5*y + -4 ≤ (n + 1) ∧ -5*x + -5*y + 2 ≤ (n + 1) ∧ 2*x + 8*y + -4 ≤ (n + 1) ∧ 2*x + -8*y + 5 ≤ (n + 1) ∧ -2*x + 8*y + -5 ≤ (n + 1) ∧ -2*x + -8*y + 4 ≤ (n + 1))) :
    (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -4 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 4 ≤ n) ∨
    (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 3 ≤ n ∧ -6*x + 2*y + -3 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 3 ≤ n) ∨
    (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 5 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -4 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 6 ≤ n)) ∨
    (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 3 ≤ n ∧ -6*x + 2*y + -3 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 5 ≤ n ∧ -5*x + 5*y + -5 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 5 ≤ n) := by omega

theorem p18_up_Q_0 (x y n : ℤ) (h : (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -4 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 4 ≤ n)) :
    (6*x + 2*y + 1 ≤ (n + 1) ∧ 6*x + -2*y + 3 ≤ (n + 1) ∧ -6*x + 2*y + -3 ≤ (n + 1) ∧ -6*x + -2*y + -1 ≤ (n + 1) ∧ 5*x + 5*y + -1 ≤ (n + 1) ∧ 5*x + -5*y + 4 ≤ (n + 1) ∧ -5*x + 5*y + -4 ≤ (n + 1) ∧ -5*x + -5*y + 1 ≤ (n + 1) ∧ 2*x + 8*y + -3 ≤ (n + 1) ∧ 2*x + -8*y + 4 ≤ (n + 1) ∧ -2*x + 8*y + -4 ≤ (n + 1) ∧ -2*x + -8*y + 3 ≤ (n + 1)) := by omega

theorem p18_up_Q_1 (x y n : ℤ) (h : (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -4 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 4 ≤ n)) :
    (6*x + 2*y + -1 ≤ (n + 1) ∧ 6*x + -2*y + 1 ≤ (n + 1) ∧ -6*x + 2*y + -1 ≤ (n + 1) ∧ -6*x + -2*y + 1 ≤ (n + 1) ∧ 5*x + 5*y + -3 ≤ (n + 1) ∧ 5*x + -5*y + 3 ≤ (n + 1) ∧ -5*x + 5*y + -3 ≤ (n + 1) ∧ -5*x + -5*y + 3 ≤ (n + 1) ∧ 2*x + 8*y + -5 ≤ (n + 1) ∧ 2*x + -8*y + 5 ≤ (n + 1) ∧ -2*x + 8*y + -5 ≤ (n + 1) ∧ -2*x + -8*y + 5 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -4 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 6 ≤ (n + 1))) := by omega

theorem p18_up_Q_2 (x y n : ℤ) (h : (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -4 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 4 ≤ n)) :
    (6*x + 2*y + 1 ≤ (n + 1) ∧ 6*x + -2*y + 3 ≤ (n + 1) ∧ -6*x + 2*y + -3 ≤ (n + 1) ∧ -6*x + -2*y + -1 ≤ (n + 1) ∧ 5*x + 5*y + -2 ≤ (n + 1) ∧ 5*x + -5*y + 5 ≤ (n + 1) ∧ -5*x + 5*y + -5 ≤ (n + 1) ∧ -5*x + -5*y + 2 ≤ (n + 1) ∧ 2*x + 8*y + -5 ≤ (n + 1) ∧ 2*x + -8*y + 6 ≤ (n + 1) ∧ -2*x + 8*y + -6 ≤ (n + 1) ∧ -2*x + -8*y + 5 ≤ (n + 1)) := by omega

theorem p18_mono_S (x y n : ℤ) (h : (6*x + 2*y + -4 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 4 ≤ n ∧ 5*x + 5*y + -6 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 6 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 6 ≤ n)) :
    (6*x + 2*y + -4 ≤ (n + 1) ∧ 6*x + -2*y + -2 ≤ (n + 1) ∧ -6*x + 2*y + 2 ≤ (n + 1) ∧ -6*x + -2*y + 4 ≤ (n + 1) ∧ 5*x + 5*y + -6 ≤ (n + 1) ∧ 5*x + -5*y + 1 ≤ (n + 1) ∧ -5*x + 5*y + -1 ≤ (n + 1) ∧ -5*x + -5*y + 6 ≤ (n + 1) ∧ 2*x + 8*y + -6 ≤ (n + 1) ∧ 2*x + -8*y + 4 ≤ (n + 1) ∧ -2*x + 8*y + -4 ≤ (n + 1) ∧ -2*x + -8*y + 6 ≤ (n + 1)) := by omega

theorem p18_pred_S (x y n : ℤ) (hn : 0 ≤ n) (h : (6*x + 2*y + -4 ≤ (n + 1) ∧ 6*x + -2*y + -2 ≤ (n + 1) ∧ -6*x + 2*y + 2 ≤ (n + 1) ∧ -6*x + -2*y + 4 ≤ (n + 1) ∧ 5*x + 5*y + -6 ≤ (n + 1) ∧ 5*x + -5*y + 1 ≤ (n + 1) ∧ -5*x + 5*y + -1 ≤ (n + 1) ∧ -5*x + -5*y + 6 ≤ (n + 1) ∧ 2*x + 8*y + -6 ≤ (n + 1) ∧ 2*x + -8*y + 4 ≤ (n + 1) ∧ -2*x + 8*y + -4 ≤ (n + 1) ∧ -2*x + -8*y + 6 ≤ (n + 1))) :
    (6*x + 2*y + -4 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 4 ≤ n ∧ 5*x + 5*y + -6 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 6 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 6 ≤ n) ∨
    (6*x + 2*y + -4 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 4 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 5 ≤ n) ∨
    (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 6 ≤ n) ∨
    (6*(x + -1) + 2*y + 1 ≤ n ∧ 6*(x + -1) + -2*y + 3 ≤ n ∧ -6*(x + -1) + 2*y + -3 ≤ n ∧ -6*(x + -1) + -2*y + -1 ≤ n ∧ 5*(x + -1) + 5*y + -2 ≤ n ∧ 5*(x + -1) + -5*y + 5 ≤ n ∧ -5*(x + -1) + 5*y + -5 ≤ n ∧ -5*(x + -1) + -5*y + 2 ≤ n ∧ 2*(x + -1) + 8*y + -5 ≤ n ∧ 2*(x + -1) + -8*y + 6 ≤ n ∧ -2*(x + -1) + 8*y + -6 ≤ n ∧ -2*(x + -1) + -8*y + 5 ≤ n) := by omega

theorem p18_up_S_0 (x y n : ℤ) (h : (6*x + 2*y + -4 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 4 ≤ n ∧ 5*x + 5*y + -6 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 6 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 6 ≤ n)) :
    (6*x + 2*y + -4 ≤ (n + 1) ∧ 6*x + -2*y + -2 ≤ (n + 1) ∧ -6*x + 2*y + 2 ≤ (n + 1) ∧ -6*x + -2*y + 4 ≤ (n + 1) ∧ 5*x + 5*y + -5 ≤ (n + 1) ∧ 5*x + -5*y + 0 ≤ (n + 1) ∧ -5*x + 5*y + 0 ≤ (n + 1) ∧ -5*x + -5*y + 5 ≤ (n + 1) ∧ 2*x + 8*y + -5 ≤ (n + 1) ∧ 2*x + -8*y + 3 ≤ (n + 1) ∧ -2*x + 8*y + -3 ≤ (n + 1) ∧ -2*x + -8*y + 5 ≤ (n + 1)) := by omega

theorem p18_up_S_1 (x y n : ℤ) (h : (6*x + 2*y + -4 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 4 ≤ n ∧ 5*x + 5*y + -6 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 6 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 6 ≤ n)) :
    (6*x + 2*y + -3 ≤ (n + 1) ∧ 6*x + -2*y + -1 ≤ (n + 1) ∧ -6*x + 2*y + 1 ≤ (n + 1) ∧ -6*x + -2*y + 3 ≤ (n + 1) ∧ 5*x + 5*y + -5 ≤ (n + 1) ∧ 5*x + -5*y + 2 ≤ (n + 1) ∧ -5*x + 5*y + -2 ≤ (n + 1) ∧ -5*x + -5*y + 5 ≤ (n + 1) ∧ 2*x + 8*y + -6 ≤ (n + 1) ∧ 2*x + -8*y + 5 ≤ (n + 1) ∧ -2*x + 8*y + -5 ≤ (n + 1) ∧ -2*x + -8*y + 6 ≤ (n + 1)) := by omega

theorem p18_up_S_2 (x y n : ℤ) (h : (6*x + 2*y + -4 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 4 ≤ n ∧ 5*x + 5*y + -6 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 6 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 6 ≤ n)) :
    (6*(x + -1) + 2*y + 1 ≤ (n + 1) ∧ 6*(x + -1) + -2*y + 3 ≤ (n + 1) ∧ -6*(x + -1) + 2*y + -3 ≤ (n + 1) ∧ -6*(x + -1) + -2*y + -1 ≤ (n + 1) ∧ 5*(x + -1) + 5*y + -2 ≤ (n + 1) ∧ 5*(x + -1) + -5*y + 5 ≤ (n + 1) ∧ -5*(x + -1) + 5*y + -5 ≤ (n + 1) ∧ -5*(x + -1) + -5*y + 2 ≤ (n + 1) ∧ 2*(x + -1) + 8*y + -5 ≤ (n + 1) ∧ 2*(x + -1) + -8*y + 6 ≤ (n + 1) ∧ -2*(x + -1) + 8*y + -6 ≤ (n + 1) ∧ -2*(x + -1) + -8*y + 5 ≤ (n + 1)) := by omega

theorem p18_mono_T (x y n : ℤ) (h : (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 5 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -4 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 6 ≤ n))) :
    (6*x + 2*y + -1 ≤ (n + 1) ∧ 6*x + -2*y + 1 ≤ (n + 1) ∧ -6*x + 2*y + -1 ≤ (n + 1) ∧ -6*x + -2*y + 1 ≤ (n + 1) ∧ 5*x + 5*y + -3 ≤ (n + 1) ∧ 5*x + -5*y + 3 ≤ (n + 1) ∧ -5*x + 5*y + -3 ≤ (n + 1) ∧ -5*x + -5*y + 3 ≤ (n + 1) ∧ 2*x + 8*y + -5 ≤ (n + 1) ∧ 2*x + -8*y + 5 ≤ (n + 1) ∧ -2*x + 8*y + -5 ≤ (n + 1) ∧ -2*x + -8*y + 5 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -4 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 6 ≤ (n + 1))) := by omega

theorem p18_pred_T (x y n : ℤ) (hn : 0 ≤ n) (h : (6*x + 2*y + -1 ≤ (n + 1) ∧ 6*x + -2*y + 1 ≤ (n + 1) ∧ -6*x + 2*y + -1 ≤ (n + 1) ∧ -6*x + -2*y + 1 ≤ (n + 1) ∧ 5*x + 5*y + -3 ≤ (n + 1) ∧ 5*x + -5*y + 3 ≤ (n + 1) ∧ -5*x + 5*y + -3 ≤ (n + 1) ∧ -5*x + -5*y + 3 ≤ (n + 1) ∧ 2*x + 8*y + -5 ≤ (n + 1) ∧ 2*x + -8*y + 5 ≤ (n + 1) ∧ -2*x + 8*y + -5 ≤ (n + 1) ∧ -2*x + -8*y + 5 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -4 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 6 ≤ (n + 1)))) :
    (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 5 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -4 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 6 ≤ n)) ∨
    (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 5 ≤ n) ∨
    (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -4 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 4 ≤ n) ∨
    (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 6 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ n)) := by omega

theorem p18_up_T_0 (x y n : ℤ) (h : (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 5 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -4 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 6 ≤ n))) :
    (6*x + 2*y + -2 ≤ (n + 1) ∧ 6*x + -2*y + 0 ≤ (n + 1) ∧ -6*x + 2*y + 0 ≤ (n + 1) ∧ -6*x + -2*y + 2 ≤ (n + 1) ∧ 5*x + 5*y + -4 ≤ (n + 1) ∧ 5*x + -5*y + 2 ≤ (n + 1) ∧ -5*x + 5*y + -2 ≤ (n + 1) ∧ -5*x + -5*y + 4 ≤ (n + 1) ∧ 2*x + 8*y + -5 ≤ (n + 1) ∧ 2*x + -8*y + 4 ≤ (n + 1) ∧ -2*x + 8*y + -4 ≤ (n + 1) ∧ -2*x + -8*y + 5 ≤ (n + 1)) := by omega

theorem p18_up_T_1 (x y n : ℤ) (h : (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 5 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -4 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 6 ≤ n))) :
    (6*x + 2*y + 0 ≤ (n + 1) ∧ 6*x + -2*y + 2 ≤ (n + 1) ∧ -6*x + 2*y + -2 ≤ (n + 1) ∧ -6*x + -2*y + 0 ≤ (n + 1) ∧ 5*x + 5*y + -2 ≤ (n + 1) ∧ 5*x + -5*y + 4 ≤ (n + 1) ∧ -5*x + 5*y + -4 ≤ (n + 1) ∧ -5*x + -5*y + 2 ≤ (n + 1) ∧ 2*x + 8*y + -4 ≤ (n + 1) ∧ 2*x + -8*y + 5 ≤ (n + 1) ∧ -2*x + 8*y + -5 ≤ (n + 1) ∧ -2*x + -8*y + 4 ≤ (n + 1)) := by omega

theorem p18_up_T_2 (x y n : ℤ) (h : (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 5 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -4 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 6 ≤ n))) :
    (6*x + 2*y + -1 ≤ (n + 1) ∧ 6*x + -2*y + 1 ≤ (n + 1) ∧ -6*x + 2*y + -1 ≤ (n + 1) ∧ -6*x + -2*y + 1 ≤ (n + 1) ∧ 5*x + 5*y + -4 ≤ (n + 1) ∧ 5*x + -5*y + 4 ≤ (n + 1) ∧ -5*x + 5*y + -4 ≤ (n + 1) ∧ -5*x + -5*y + 4 ≤ (n + 1) ∧ 2*x + 8*y + -6 ≤ (n + 1) ∧ 2*x + -8*y + 6 ≤ (n + 1) ∧ -2*x + 8*y + -6 ≤ (n + 1) ∧ -2*x + -8*y + 6 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ (n + 1))) := by omega

theorem p18_mono_U (x y n : ℤ) (h : (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 6 ≤ n)) :
    (6*x + 2*y + -3 ≤ (n + 1) ∧ 6*x + -2*y + -1 ≤ (n + 1) ∧ -6*x + 2*y + 1 ≤ (n + 1) ∧ -6*x + -2*y + 3 ≤ (n + 1) ∧ 5*x + 5*y + -5 ≤ (n + 1) ∧ 5*x + -5*y + 2 ≤ (n + 1) ∧ -5*x + 5*y + -2 ≤ (n + 1) ∧ -5*x + -5*y + 5 ≤ (n + 1) ∧ 2*x + 8*y + -6 ≤ (n + 1) ∧ 2*x + -8*y + 5 ≤ (n + 1) ∧ -2*x + 8*y + -5 ≤ (n + 1) ∧ -2*x + -8*y + 6 ≤ (n + 1)) := by omega

theorem p18_pred_U (x y n : ℤ) (hn : 0 ≤ n) (h : (6*x + 2*y + -3 ≤ (n + 1) ∧ 6*x + -2*y + -1 ≤ (n + 1) ∧ -6*x + 2*y + 1 ≤ (n + 1) ∧ -6*x + -2*y + 3 ≤ (n + 1) ∧ 5*x + 5*y + -5 ≤ (n + 1) ∧ 5*x + -5*y + 2 ≤ (n + 1) ∧ -5*x + 5*y + -2 ≤ (n + 1) ∧ -5*x + -5*y + 5 ≤ (n + 1) ∧ 2*x + 8*y + -6 ≤ (n + 1) ∧ 2*x + -8*y + 5 ≤ (n + 1) ∧ -2*x + 8*y + -5 ≤ (n + 1) ∧ -2*x + -8*y + 6 ≤ (n + 1))) :
    (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 6 ≤ n) ∨
    (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 5 ≤ n) ∨
    (6*x + 2*y + -4 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 4 ≤ n ∧ 5*x + 5*y + -6 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 6 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 6 ≤ n) ∨
    (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -7 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 7 ≤ n) := by omega

theorem p18_up_U_0 (x y n : ℤ) (h : (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 6 ≤ n)) :
    (6*x + 2*y + -2 ≤ (n + 1) ∧ 6*x + -2*y + 0 ≤ (n + 1) ∧ -6*x + 2*y + 0 ≤ (n + 1) ∧ -6*x + -2*y + 2 ≤ (n + 1) ∧ 5*x + 5*y + -4 ≤ (n + 1) ∧ 5*x + -5*y + 2 ≤ (n + 1) ∧ -5*x + 5*y + -2 ≤ (n + 1) ∧ -5*x + -5*y + 4 ≤ (n + 1) ∧ 2*x + 8*y + -5 ≤ (n + 1) ∧ 2*x + -8*y + 4 ≤ (n + 1) ∧ -2*x + 8*y + -4 ≤ (n + 1) ∧ -2*x + -8*y + 5 ≤ (n + 1)) := by omega

theorem p18_up_U_1 (x y n : ℤ) (h : (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 6 ≤ n)) :
    (6*x + 2*y + -4 ≤ (n + 1) ∧ 6*x + -2*y + -2 ≤ (n + 1) ∧ -6*x + 2*y + 2 ≤ (n + 1) ∧ -6*x + -2*y + 4 ≤ (n + 1) ∧ 5*x + 5*y + -6 ≤ (n + 1) ∧ 5*x + -5*y + 1 ≤ (n + 1) ∧ -5*x + 5*y + -1 ≤ (n + 1) ∧ -5*x + -5*y + 6 ≤ (n + 1) ∧ 2*x + 8*y + -6 ≤ (n + 1) ∧ 2*x + -8*y + 4 ≤ (n + 1) ∧ -2*x + 8*y + -4 ≤ (n + 1) ∧ -2*x + -8*y + 6 ≤ (n + 1)) := by omega

theorem p18_up_U_2 (x y n : ℤ) (h : (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 6 ≤ n)) :
    (6*x + 2*y + -2 ≤ (n + 1) ∧ 6*x + -2*y + 0 ≤ (n + 1) ∧ -6*x + 2*y + 0 ≤ (n + 1) ∧ -6*x + -2*y + 2 ≤ (n + 1) ∧ 5*x + 5*y + -5 ≤ (n + 1) ∧ 5*x + -5*y + 3 ≤ (n + 1) ∧ -5*x + 5*y + -3 ≤ (n + 1) ∧ -5*x + -5*y + 5 ≤ (n + 1) ∧ 2*x + 8*y + -7 ≤ (n + 1) ∧ 2*x + -8*y + 6 ≤ (n + 1) ∧ -2*x + 8*y + -6 ≤ (n + 1) ∧ -2*x + -8*y + 7 ≤ (n + 1)) := by omega

theorem p18_mono_V (x y n : ℤ) (h : (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 3 ≤ n ∧ -6*x + 2*y + -3 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 5 ≤ n ∧ -5*x + 5*y + -5 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 5 ≤ n)) :
    (6*x + 2*y + 1 ≤ (n + 1) ∧ 6*x + -2*y + 3 ≤ (n + 1) ∧ -6*x + 2*y + -3 ≤ (n + 1) ∧ -6*x + -2*y + -1 ≤ (n + 1) ∧ 5*x + 5*y + -2 ≤ (n + 1) ∧ 5*x + -5*y + 5 ≤ (n + 1) ∧ -5*x + 5*y + -5 ≤ (n + 1) ∧ -5*x + -5*y + 2 ≤ (n + 1) ∧ 2*x + 8*y + -5 ≤ (n + 1) ∧ 2*x + -8*y + 6 ≤ (n + 1) ∧ -2*x + 8*y + -6 ≤ (n + 1) ∧ -2*x + -8*y + 5 ≤ (n + 1)) := by omega

theorem p18_pred_V (x y n : ℤ) (hn : 0 ≤ n) (h : (6*x + 2*y + 1 ≤ (n + 1) ∧ 6*x + -2*y + 3 ≤ (n + 1) ∧ -6*x + 2*y + -3 ≤ (n + 1) ∧ -6*x + -2*y + -1 ≤ (n + 1) ∧ 5*x + 5*y + -2 ≤ (n + 1) ∧ 5*x + -5*y + 5 ≤ (n + 1) ∧ -5*x + 5*y + -5 ≤ (n + 1) ∧ -5*x + -5*y + 2 ≤ (n + 1) ∧ 2*x + 8*y + -5 ≤ (n + 1) ∧ 2*x + -8*y + 6 ≤ (n + 1) ∧ -2*x + 8*y + -6 ≤ (n + 1) ∧ -2*x + -8*y + 5 ≤ (n + 1))) :
    (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 3 ≤ n ∧ -6*x + 2*y + -3 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 5 ≤ n ∧ -5*x + 5*y + -5 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 5 ≤ n) ∨
    (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -4 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 4 ≤ n) ∨
    (6*(x + 1) + 2*y + -4 ≤ n ∧ 6*(x + 1) + -2*y + -2 ≤ n ∧ -6*(x + 1) + 2*y + 2 ≤ n ∧ -6*(x + 1) + -2*y + 4 ≤ n ∧ 5*(x + 1) + 5*y + -6 ≤ n ∧ 5*(x + 1) + -5*y + 1 ≤ n ∧ -5*(x + 1) + 5*y + -1 ≤ n ∧ -5*(x + 1) + -5*y + 6 ≤ n ∧ 2*(x + 1) + 8*y + -6 ≤ n ∧ 2*(x + 1) + -8*y + 4 ≤ n ∧ -2*(x + 1) + 8*y + -4 ≤ n ∧ -2*(x + 1) + -8*y + 6 ≤ n) ∨
    (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 5 ≤ n ∧ -5*x + 5*y + -5 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 7 ≤ n ∧ -2*x + 8*y + -7 ≤ n ∧ -2*x + -8*y + 6 ≤ n) := by omega

theorem p18_up_V_0 (x y n : ℤ) (h : (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 3 ≤ n ∧ -6*x + 2*y + -3 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 5 ≤ n ∧ -5*x + 5*y + -5 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 5 ≤ n)) :
    (6*x + 2*y + 0 ≤ (n + 1) ∧ 6*x + -2*y + 2 ≤ (n + 1) ∧ -6*x + 2*y + -2 ≤ (n + 1) ∧ -6*x + -2*y + 0 ≤ (n + 1) ∧ 5*x + 5*y + -2 ≤ (n + 1) ∧ 5*x + -5*y + 4 ≤ (n + 1) ∧ -5*x + 5*y + -4 ≤ (n + 1) ∧ -5*x + -5*y + 2 ≤ (n + 1) ∧ 2*x + 8*y + -4 ≤ (n + 1) ∧ 2*x + -8*y + 5 ≤ (n + 1) ∧ -2*x + 8*y + -5 ≤ (n + 1) ∧ -2*x + -8*y + 4 ≤ (n + 1)) := by omega

theorem p18_up_V_1 (x y n : ℤ) (h : (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 3 ≤ n ∧ -6*x + 2*y + -3 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 5 ≤ n ∧ -5*x + 5*y + -5 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 5 ≤ n)) :
    (6*(x + 1) + 2*y + -4 ≤ (n + 1) ∧ 6*(x + 1) + -2*y + -2 ≤ (n + 1) ∧ -6*(x + 1) + 2*y + 2 ≤ (n + 1) ∧ -6*(x + 1) + -2*y + 4 ≤ (n + 1) ∧ 5*(x + 1) + 5*y + -6 ≤ (n + 1) ∧ 5*(x + 1) + -5*y + 1 ≤ (n + 1) ∧ -5*(x + 1) + 5*y + -1 ≤ (n + 1) ∧ -5*(x + 1) + -5*y + 6 ≤ (n + 1) ∧ 2*(x + 1) + 8*y + -6 ≤ (n + 1) ∧ 2*(x + 1) + -8*y + 4 ≤ (n + 1) ∧ -2*(x + 1) + 8*y + -4 ≤ (n + 1) ∧ -2*(x + 1) + -8*y + 6 ≤ (n + 1)) := by omega

theorem p18_up_V_2 (x y n : ℤ) (h : (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 3 ≤ n ∧ -6*x + 2*y + -3 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 5 ≤ n ∧ -5*x + 5*y + -5 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 5 ≤ n)) :
    (6*x + 2*y + 0 ≤ (n + 1) ∧ 6*x + -2*y + 2 ≤ (n + 1) ∧ -6*x + 2*y + -2 ≤ (n + 1) ∧ -6*x + -2*y + 0 ≤ (n + 1) ∧ 5*x + 5*y + -3 ≤ (n + 1) ∧ 5*x + -5*y + 5 ≤ (n + 1) ∧ -5*x + 5*y + -5 ≤ (n + 1) ∧ -5*x + -5*y + 3 ≤ (n + 1) ∧ 2*x + 8*y + -6 ≤ (n + 1) ∧ 2*x + -8*y + 7 ≤ (n + 1) ∧ -2*x + 8*y + -7 ≤ (n + 1) ∧ -2*x + -8*y + 6 ≤ (n + 1)) := by omega

theorem p18_mono_W (x y n : ℤ) (h : (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 6 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ n))) :
    (6*x + 2*y + -1 ≤ (n + 1) ∧ 6*x + -2*y + 1 ≤ (n + 1) ∧ -6*x + 2*y + -1 ≤ (n + 1) ∧ -6*x + -2*y + 1 ≤ (n + 1) ∧ 5*x + 5*y + -4 ≤ (n + 1) ∧ 5*x + -5*y + 4 ≤ (n + 1) ∧ -5*x + 5*y + -4 ≤ (n + 1) ∧ -5*x + -5*y + 4 ≤ (n + 1) ∧ 2*x + 8*y + -6 ≤ (n + 1) ∧ 2*x + -8*y + 6 ≤ (n + 1) ∧ -2*x + 8*y + -6 ≤ (n + 1) ∧ -2*x + -8*y + 6 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ (n + 1))) := by omega

theorem p18_pred_W_lt (x y n : ℤ) (hn : 0 ≤ n) (h0 : x < 0) (h : (6*x + 2*y + -1 ≤ (n + 1) ∧ 6*x + -2*y + 1 ≤ (n + 1) ∧ -6*x + 2*y + -1 ≤ (n + 1) ∧ -6*x + -2*y + 1 ≤ (n + 1) ∧ 5*x + 5*y + -4 ≤ (n + 1) ∧ 5*x + -5*y + 4 ≤ (n + 1) ∧ -5*x + 5*y + -4 ≤ (n + 1) ∧ -5*x + -5*y + 4 ≤ (n + 1) ∧ 2*x + 8*y + -6 ≤ (n + 1) ∧ 2*x + -8*y + 6 ≤ (n + 1) ∧ -2*x + 8*y + -6 ≤ (n + 1) ∧ -2*x + -8*y + 6 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ (n + 1)))) :
    (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 6 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ n)) ∨
    (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 5 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -4 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 6 ≤ n)) ∨
    (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -7 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 7 ≤ n) ∨
    (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 5 ≤ n ∧ -5*x + 5*y + -5 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 7 ≤ n ∧ -2*x + 8*y + -7 ≤ n ∧ -2*x + -8*y + 6 ≤ n) := by omega

theorem p18_pred_W_eq (x y n : ℤ) (hn : 0 ≤ n) (h0 : x = 0) (h : (6*x + 2*y + -1 ≤ (n + 1) ∧ 6*x + -2*y + 1 ≤ (n + 1) ∧ -6*x + 2*y + -1 ≤ (n + 1) ∧ -6*x + -2*y + 1 ≤ (n + 1) ∧ 5*x + 5*y + -4 ≤ (n + 1) ∧ 5*x + -5*y + 4 ≤ (n + 1) ∧ -5*x + 5*y + -4 ≤ (n + 1) ∧ -5*x + -5*y + 4 ≤ (n + 1) ∧ 2*x + 8*y + -6 ≤ (n + 1) ∧ 2*x + -8*y + 6 ≤ (n + 1) ∧ -2*x + 8*y + -6 ≤ (n + 1) ∧ -2*x + -8*y + 6 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ (n + 1)))) :
    (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 6 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ n)) ∨
    (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 5 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -4 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 6 ≤ n)) ∨
    (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -7 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 7 ≤ n) ∨
    (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 5 ≤ n ∧ -5*x + 5*y + -5 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 7 ≤ n ∧ -2*x + 8*y + -7 ≤ n ∧ -2*x + -8*y + 6 ≤ n) := by omega

theorem p18_pred_W_gt (x y n : ℤ) (hn : 0 ≤ n) (h0 : 0 < x) (h : (6*x + 2*y + -1 ≤ (n + 1) ∧ 6*x + -2*y + 1 ≤ (n + 1) ∧ -6*x + 2*y + -1 ≤ (n + 1) ∧ -6*x + -2*y + 1 ≤ (n + 1) ∧ 5*x + 5*y + -4 ≤ (n + 1) ∧ 5*x + -5*y + 4 ≤ (n + 1) ∧ -5*x + 5*y + -4 ≤ (n + 1) ∧ -5*x + -5*y + 4 ≤ (n + 1) ∧ 2*x + 8*y + -6 ≤ (n + 1) ∧ 2*x + -8*y + 6 ≤ (n + 1) ∧ -2*x + 8*y + -6 ≤ (n + 1) ∧ -2*x + -8*y + 6 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ (n + 1)))) :
    (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 6 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ n)) ∨
    (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 5 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -4 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 6 ≤ n)) ∨
    (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -7 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 7 ≤ n) ∨
    (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 5 ≤ n ∧ -5*x + 5*y + -5 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 7 ≤ n ∧ -2*x + 8*y + -7 ≤ n ∧ -2*x + -8*y + 6 ≤ n) := by omega

theorem p18_pred_W (x y n : ℤ) (hn : 0 ≤ n) (h : (6*x + 2*y + -1 ≤ (n + 1) ∧ 6*x + -2*y + 1 ≤ (n + 1) ∧ -6*x + 2*y + -1 ≤ (n + 1) ∧ -6*x + -2*y + 1 ≤ (n + 1) ∧ 5*x + 5*y + -4 ≤ (n + 1) ∧ 5*x + -5*y + 4 ≤ (n + 1) ∧ -5*x + 5*y + -4 ≤ (n + 1) ∧ -5*x + -5*y + 4 ≤ (n + 1) ∧ 2*x + 8*y + -6 ≤ (n + 1) ∧ 2*x + -8*y + 6 ≤ (n + 1) ∧ -2*x + 8*y + -6 ≤ (n + 1) ∧ -2*x + -8*y + 6 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ (n + 1)))) :
    (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 6 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ n)) ∨
    (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 5 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -4 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 6 ≤ n)) ∨
    (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -7 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 7 ≤ n) ∨
    (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 5 ≤ n ∧ -5*x + 5*y + -5 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 7 ≤ n ∧ -2*x + 8*y + -7 ≤ n ∧ -2*x + -8*y + 6 ≤ n) := by
  rcases lt_trichotomy (x) 0 with h0 | h0 | h0
  · exact p18_pred_W_lt x y n hn h0 h
  · exact p18_pred_W_eq x y n hn h0 h
  · exact p18_pred_W_gt x y n hn h0 h

theorem p18_up_W_0 (x y n : ℤ) (h : (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 6 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ n))) :
    (6*x + 2*y + -1 ≤ (n + 1) ∧ 6*x + -2*y + 1 ≤ (n + 1) ∧ -6*x + 2*y + -1 ≤ (n + 1) ∧ -6*x + -2*y + 1 ≤ (n + 1) ∧ 5*x + 5*y + -3 ≤ (n + 1) ∧ 5*x + -5*y + 3 ≤ (n + 1) ∧ -5*x + 5*y + -3 ≤ (n + 1) ∧ -5*x + -5*y + 3 ≤ (n + 1) ∧ 2*x + 8*y + -5 ≤ (n + 1) ∧ 2*x + -8*y + 5 ≤ (n + 1) ∧ -2*x + 8*y + -5 ≤ (n + 1) ∧ -2*x + -8*y + 5 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -4 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 6 ≤ (n + 1))) := by omega

theorem p18_up_W_1 (x y n : ℤ) (h : (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 6 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ n))) :
    (6*x + 2*y + -2 ≤ (n + 1) ∧ 6*x + -2*y + 0 ≤ (n + 1) ∧ -6*x + 2*y + 0 ≤ (n + 1) ∧ -6*x + -2*y + 2 ≤ (n + 1) ∧ 5*x + 5*y + -5 ≤ (n + 1) ∧ 5*x + -5*y + 3 ≤ (n + 1) ∧ -5*x + 5*y + -3 ≤ (n + 1) ∧ -5*x + -5*y + 5 ≤ (n + 1) ∧ 2*x + 8*y + -7 ≤ (n + 1) ∧ 2*x + -8*y + 6 ≤ (n + 1) ∧ -2*x + 8*y + -6 ≤ (n + 1) ∧ -2*x + -8*y + 7 ≤ (n + 1)) := by omega

theorem p18_up_W_2 (x y n : ℤ) (h : (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 6 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ n))) :
    (6*x + 2*y + 0 ≤ (n + 1) ∧ 6*x + -2*y + 2 ≤ (n + 1) ∧ -6*x + 2*y + -2 ≤ (n + 1) ∧ -6*x + -2*y + 0 ≤ (n + 1) ∧ 5*x + 5*y + -3 ≤ (n + 1) ∧ 5*x + -5*y + 5 ≤ (n + 1) ∧ -5*x + 5*y + -5 ≤ (n + 1) ∧ -5*x + -5*y + 3 ≤ (n + 1) ∧ 2*x + 8*y + -6 ≤ (n + 1) ∧ 2*x + -8*y + 7 ≤ (n + 1) ∧ -2*x + 8*y + -7 ≤ (n + 1) ∧ -2*x + -8*y + 6 ≤ (n + 1)) := by omega

theorem p18_mono_X (x y n : ℤ) (h : (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -7 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 7 ≤ n)) :
    (6*x + 2*y + -2 ≤ (n + 1) ∧ 6*x + -2*y + 0 ≤ (n + 1) ∧ -6*x + 2*y + 0 ≤ (n + 1) ∧ -6*x + -2*y + 2 ≤ (n + 1) ∧ 5*x + 5*y + -5 ≤ (n + 1) ∧ 5*x + -5*y + 3 ≤ (n + 1) ∧ -5*x + 5*y + -3 ≤ (n + 1) ∧ -5*x + -5*y + 5 ≤ (n + 1) ∧ 2*x + 8*y + -7 ≤ (n + 1) ∧ 2*x + -8*y + 6 ≤ (n + 1) ∧ -2*x + 8*y + -6 ≤ (n + 1) ∧ -2*x + -8*y + 7 ≤ (n + 1)) := by omega

theorem p18_pred_X (x y n : ℤ) (hn : 0 ≤ n) (h : (6*x + 2*y + -2 ≤ (n + 1) ∧ 6*x + -2*y + 0 ≤ (n + 1) ∧ -6*x + 2*y + 0 ≤ (n + 1) ∧ -6*x + -2*y + 2 ≤ (n + 1) ∧ 5*x + 5*y + -5 ≤ (n + 1) ∧ 5*x + -5*y + 3 ≤ (n + 1) ∧ -5*x + 5*y + -3 ≤ (n + 1) ∧ -5*x + -5*y + 5 ≤ (n + 1) ∧ 2*x + 8*y + -7 ≤ (n + 1) ∧ 2*x + -8*y + 6 ≤ (n + 1) ∧ -2*x + 8*y + -6 ≤ (n + 1) ∧ -2*x + -8*y + 7 ≤ (n + 1))) :
    (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -7 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 7 ≤ n) ∨
    (6*x + 2*(y - 1) + -1 ≤ n ∧ 6*x + -2*(y - 1) + -1 ≤ n ∧ -6*x + 2*(y - 1) + 1 ≤ n ∧ -6*x + -2*(y - 1) + 1 ≤ n ∧ 5*x + 5*(y - 1) + -1 ≤ n ∧ 5*x + -5*(y - 1) + -1 ≤ n ∧ -5*x + 5*(y - 1) + 1 ≤ n ∧ -5*x + -5*(y - 1) + 1 ≤ n ∧ 2*x + 8*(y - 1) + 0 ≤ n ∧ 2*x + -8*(y - 1) + -1 ≤ n ∧ -2*x + 8*(y - 1) + 1 ≤ n ∧ -2*x + -8*(y - 1) + 0 ≤ n) ∨
    (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 6 ≤ n) ∨
    (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 6 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ n)) := by omega

theorem p18_up_X_0 (x y n : ℤ) (h : (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -7 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 7 ≤ n)) :
    (6*x + 2*(y - 1) + -1 ≤ (n + 1) ∧ 6*x + -2*(y - 1) + -1 ≤ (n + 1) ∧ -6*x + 2*(y - 1) + 1 ≤ (n + 1) ∧ -6*x + -2*(y - 1) + 1 ≤ (n + 1) ∧ 5*x + 5*(y - 1) + -1 ≤ (n + 1) ∧ 5*x + -5*(y - 1) + -1 ≤ (n + 1) ∧ -5*x + 5*(y - 1) + 1 ≤ (n + 1) ∧ -5*x + -5*(y - 1) + 1 ≤ (n + 1) ∧ 2*x + 8*(y - 1) + 0 ≤ (n + 1) ∧ 2*x + -8*(y - 1) + -1 ≤ (n + 1) ∧ -2*x + 8*(y - 1) + 1 ≤ (n + 1) ∧ -2*x + -8*(y - 1) + 0 ≤ (n + 1)) := by omega

theorem p18_up_X_1 (x y n : ℤ) (h : (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -7 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 7 ≤ n)) :
    (6*x + 2*y + -3 ≤ (n + 1) ∧ 6*x + -2*y + -1 ≤ (n + 1) ∧ -6*x + 2*y + 1 ≤ (n + 1) ∧ -6*x + -2*y + 3 ≤ (n + 1) ∧ 5*x + 5*y + -5 ≤ (n + 1) ∧ 5*x + -5*y + 2 ≤ (n + 1) ∧ -5*x + 5*y + -2 ≤ (n + 1) ∧ -5*x + -5*y + 5 ≤ (n + 1) ∧ 2*x + 8*y + -6 ≤ (n + 1) ∧ 2*x + -8*y + 5 ≤ (n + 1) ∧ -2*x + 8*y + -5 ≤ (n + 1) ∧ -2*x + -8*y + 6 ≤ (n + 1)) := by omega

theorem p18_up_X_2 (x y n : ℤ) (h : (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -7 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 7 ≤ n)) :
    (6*x + 2*y + -1 ≤ (n + 1) ∧ 6*x + -2*y + 1 ≤ (n + 1) ∧ -6*x + 2*y + -1 ≤ (n + 1) ∧ -6*x + -2*y + 1 ≤ (n + 1) ∧ 5*x + 5*y + -4 ≤ (n + 1) ∧ 5*x + -5*y + 4 ≤ (n + 1) ∧ -5*x + 5*y + -4 ≤ (n + 1) ∧ -5*x + -5*y + 4 ≤ (n + 1) ∧ 2*x + 8*y + -6 ≤ (n + 1) ∧ 2*x + -8*y + 6 ≤ (n + 1) ∧ -2*x + 8*y + -6 ≤ (n + 1) ∧ -2*x + -8*y + 6 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ (n + 1))) := by omega

theorem p18_mono_Y (x y n : ℤ) (h : (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 5 ≤ n ∧ -5*x + 5*y + -5 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 7 ≤ n ∧ -2*x + 8*y + -7 ≤ n ∧ -2*x + -8*y + 6 ≤ n)) :
    (6*x + 2*y + 0 ≤ (n + 1) ∧ 6*x + -2*y + 2 ≤ (n + 1) ∧ -6*x + 2*y + -2 ≤ (n + 1) ∧ -6*x + -2*y + 0 ≤ (n + 1) ∧ 5*x + 5*y + -3 ≤ (n + 1) ∧ 5*x + -5*y + 5 ≤ (n + 1) ∧ -5*x + 5*y + -5 ≤ (n + 1) ∧ -5*x + -5*y + 3 ≤ (n + 1) ∧ 2*x + 8*y + -6 ≤ (n + 1) ∧ 2*x + -8*y + 7 ≤ (n + 1) ∧ -2*x + 8*y + -7 ≤ (n + 1) ∧ -2*x + -8*y + 6 ≤ (n + 1)) := by omega

theorem p18_pred_Y (x y n : ℤ) (hn : 0 ≤ n) (h : (6*x + 2*y + 0 ≤ (n + 1) ∧ 6*x + -2*y + 2 ≤ (n + 1) ∧ -6*x + 2*y + -2 ≤ (n + 1) ∧ -6*x + -2*y + 0 ≤ (n + 1) ∧ 5*x + 5*y + -3 ≤ (n + 1) ∧ 5*x + -5*y + 5 ≤ (n + 1) ∧ -5*x + 5*y + -5 ≤ (n + 1) ∧ -5*x + -5*y + 3 ≤ (n + 1) ∧ 2*x + 8*y + -6 ≤ (n + 1) ∧ 2*x + -8*y + 7 ≤ (n + 1) ∧ -2*x + 8*y + -7 ≤ (n + 1) ∧ -2*x + -8*y + 6 ≤ (n + 1))) :
    (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 5 ≤ n ∧ -5*x + 5*y + -5 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 7 ≤ n ∧ -2*x + 8*y + -7 ≤ n ∧ -2*x + -8*y + 6 ≤ n) ∨
    (6*x + 2*(y - 1) + 1 ≤ n ∧ 6*x + -2*(y - 1) + 1 ≤ n ∧ -6*x + 2*(y - 1) + -1 ≤ n ∧ -6*x + -2*(y - 1) + -1 ≤ n ∧ 5*x + 5*(y - 1) + 1 ≤ n ∧ 5*x + -5*(y - 1) + 1 ≤ n ∧ -5*x + 5*(y - 1) + -1 ≤ n ∧ -5*x + -5*(y - 1) + -1 ≤ n ∧ 2*x + 8*(y - 1) + 1 ≤ n ∧ 2*x + -8*(y - 1) + 0 ≤ n ∧ -2*x + 8*(y - 1) + 0 ≤ n ∧ -2*x + -8*(y - 1) + -1 ≤ n) ∨
    (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 3 ≤ n ∧ -6*x + 2*y + -3 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 5 ≤ n ∧ -5*x + 5*y + -5 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 5 ≤ n) ∨
    (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 6 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ n)) := by omega

theorem p18_up_Y_0 (x y n : ℤ) (h : (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 5 ≤ n ∧ -5*x + 5*y + -5 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 7 ≤ n ∧ -2*x + 8*y + -7 ≤ n ∧ -2*x + -8*y + 6 ≤ n)) :
    (6*x + 2*(y - 1) + 1 ≤ (n + 1) ∧ 6*x + -2*(y - 1) + 1 ≤ (n + 1) ∧ -6*x + 2*(y - 1) + -1 ≤ (n + 1) ∧ -6*x + -2*(y - 1) + -1 ≤ (n + 1) ∧ 5*x + 5*(y - 1) + 1 ≤ (n + 1) ∧ 5*x + -5*(y - 1) + 1 ≤ (n + 1) ∧ -5*x + 5*(y - 1) + -1 ≤ (n + 1) ∧ -5*x + -5*(y - 1) + -1 ≤ (n + 1) ∧ 2*x + 8*(y - 1) + 1 ≤ (n + 1) ∧ 2*x + -8*(y - 1) + 0 ≤ (n + 1) ∧ -2*x + 8*(y - 1) + 0 ≤ (n + 1) ∧ -2*x + -8*(y - 1) + -1 ≤ (n + 1)) := by omega

theorem p18_up_Y_1 (x y n : ℤ) (h : (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 5 ≤ n ∧ -5*x + 5*y + -5 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 7 ≤ n ∧ -2*x + 8*y + -7 ≤ n ∧ -2*x + -8*y + 6 ≤ n)) :
    (6*x + 2*y + 1 ≤ (n + 1) ∧ 6*x + -2*y + 3 ≤ (n + 1) ∧ -6*x + 2*y + -3 ≤ (n + 1) ∧ -6*x + -2*y + -1 ≤ (n + 1) ∧ 5*x + 5*y + -2 ≤ (n + 1) ∧ 5*x + -5*y + 5 ≤ (n + 1) ∧ -5*x + 5*y + -5 ≤ (n + 1) ∧ -5*x + -5*y + 2 ≤ (n + 1) ∧ 2*x + 8*y + -5 ≤ (n + 1) ∧ 2*x + -8*y + 6 ≤ (n + 1) ∧ -2*x + 8*y + -6 ≤ (n + 1) ∧ -2*x + -8*y + 5 ≤ (n + 1)) := by omega

theorem p18_up_Y_2 (x y n : ℤ) (h : (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 5 ≤ n ∧ -5*x + 5*y + -5 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 7 ≤ n ∧ -2*x + 8*y + -7 ≤ n ∧ -2*x + -8*y + 6 ≤ n)) :
    (6*x + 2*y + -1 ≤ (n + 1) ∧ 6*x + -2*y + 1 ≤ (n + 1) ∧ -6*x + 2*y + -1 ≤ (n + 1) ∧ -6*x + -2*y + 1 ≤ (n + 1) ∧ 5*x + 5*y + -4 ≤ (n + 1) ∧ 5*x + -5*y + 4 ≤ (n + 1) ∧ -5*x + 5*y + -4 ≤ (n + 1) ∧ -5*x + -5*y + 4 ≤ (n + 1) ∧ 2*x + 8*y + -6 ≤ (n + 1) ∧ 2*x + -8*y + 6 ≤ (n + 1) ∧ -2*x + 8*y + -6 ≤ (n + 1) ∧ -2*x + -8*y + 6 ≤ (n + 1) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ (n + 1)) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ (n + 1))) := by omega

theorem p18_step (n : ℤ) (hn : 0 ≤ n) (v : Vertex) :
    p18B (n + 1) v ↔ (p18B n v ∨ ∃ u, p18B n u ∧ v ∈ neighbours u) := by
  obtain ⟨c, x, y⟩ := v
  constructor
  · intro h
    have h2 : p18P (n + 1) c x y := h
    unfold p18P at h2
    rcases h2 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
    · rcases p18_pred_A x y n hn h1 with h3 | h3 | h3 | h3
      · exact Or.inl ((p18B_A n x y).2 h3)
      · exact Or.inr ⟨('X', x, y + 1), (p18B_X n x (y + 1)).2 h3, by rw [p18_nb_X]; simp⟩
      · exact Or.inr ⟨('C', x, y), (p18B_C n x y).2 h3, by rw [p18_nb_C]; simp⟩
      · exact Or.inr ⟨('D', x, y), (p18B_D n x y).2 h3, by rw [p18_nb_D]; simp⟩
    · rcases p18_pred_B x y n hn h1 with h3 | h3 | h3 | h3
      · exact Or.inl ((p18B_B n x y).2 h3)
      · exact Or.inr ⟨('Y', x, y + 1), (p18B_Y n x (y + 1)).2 h3, by rw [p18_nb_Y]; simp⟩
      · exact Or.inr ⟨('C', x, y), (p18B_C n x y).2 h3, by rw [p18_nb_C]; simp⟩
      · exact Or.inr ⟨('E', x, y), (p18B_E n x y).2 h3, by rw [p18_nb_E]; simp⟩
    · rcases p18_pred_C x y n hn h1 with h3 | h3 | h3 | h3
      · exact Or.inl ((p18B_C n x y).2 h3)
      · exact Or.inr ⟨('A', x, y), (p18B_A n x y).2 h3, by rw [p18_nb_A]; simp⟩
      · exact Or.inr ⟨('B', x, y), (p18B_B n x y).2 h3, by rw [p18_nb_B]; simp⟩
      · exact Or.inr ⟨('G', x, y), (p18B_G n x y).2 h3, by rw [p18_nb_G]; simp⟩
    · rcases p18_pred_D x y n hn h1 with h3 | h3 | h3 | h3
      · exact Or.inl ((p18B_D n x y).2 h3)
      · exact Or.inr ⟨('A', x, y), (p18B_A n x y).2 h3, by rw [p18_nb_A]; simp⟩
      · exact Or.inr ⟨('F', x, y), (p18B_F n x y).2 h3, by rw [p18_nb_F]; simp⟩
      · exact Or.inr ⟨('H', x, y), (p18B_H n x y).2 h3, by rw [p18_nb_H]; simp⟩
    · rcases p18_pred_E x y n hn h1 with h3 | h3 | h3 | h3
      · exact Or.inl ((p18B_E n x y).2 h3)
      · exact Or.inr ⟨('B', x, y), (p18B_B n x y).2 h3, by rw [p18_nb_B]; simp⟩
      · exact Or.inr ⟨('I', x, y), (p18B_I n x y).2 h3, by rw [p18_nb_I]; simp⟩
      · exact Or.inr ⟨('F', x + 1, y), (p18B_F n (x + 1) y).2 h3, by rw [p18_nb_F]; simp⟩
    · rcases p18_pred_F x y n hn h1 with h3 | h3 | h3 | h3
      · exact Or.inl ((p18B_F n x y).2 h3)
      · exact Or.inr ⟨('D', x, y), (p18B_D n x y).2 h3, by rw [p18_nb_D]; simp⟩
      · exact Or.inr ⟨('E', x - 1, y), (p18B_E n (x - 1) y).2 h3, by rw [p18_nb_E]; simp⟩
      · exact Or.inr ⟨('J', x, y), (p18B_J n x y).2 h3, by rw [p18_nb_J]; simp⟩
    · rcases p18_pred_G x y n hn h1 with h3 | h3 | h3 | h3
      · exact Or.inl ((p18B_G n x y).2 h3)
      · exact Or.inr ⟨('C', x, y), (p18B_C n x y).2 h3, by rw [p18_nb_C]; simp⟩
      · exact Or.inr ⟨('H', x, y), (p18B_H n x y).2 h3, by rw [p18_nb_H]; simp⟩
      · exact Or.inr ⟨('I', x, y), (p18B_I n x y).2 h3, by rw [p18_nb_I]; simp⟩
    · rcases p18_pred_H x y n hn h1 with h3 | h3 | h3 | h3
      · exact Or.inl ((p18B_H n x y).2 h3)
      · exact Or.inr ⟨('D', x, y), (p18B_D n x y).2 h3, by rw [p18_nb_D]; simp⟩
      · exact Or.inr ⟨('G', x, y), (p18B_G n x y).2 h3, by rw [p18_nb_G]; simp⟩
      · exact Or.inr ⟨('K', x, y), (p18B_K n x y).2 h3, by rw [p18_nb_K]; simp⟩
    · rcases p18_pred_I x y n hn h1 with h3 | h3 | h3 | h3
      · exact Or.inl ((p18B_I n x y).2 h3)
      · exact Or.inr ⟨('E', x, y), (p18B_E n x y).2 h3, by rw [p18_nb_E]; simp⟩
      · exact Or.inr ⟨('G', x, y), (p18B_G n x y).2 h3, by rw [p18_nb_G]; simp⟩
      · exact Or.inr ⟨('L', x, y), (p18B_L n x y).2 h3, by rw [p18_nb_L]; simp⟩
    · rcases p18_pred_J x y n hn h1 with h3 | h3 | h3 | h3
      · exact Or.inl ((p18B_J n x y).2 h3)
      · exact Or.inr ⟨('F', x, y), (p18B_F n x y).2 h3, by rw [p18_nb_F]; simp⟩
      · exact Or.inr ⟨('K', x, y), (p18B_K n x y).2 h3, by rw [p18_nb_K]; simp⟩
      · exact Or.inr ⟨('L', x + -1, y), (p18B_L n (x + -1) y).2 h3, by rw [p18_nb_L]; simp⟩
    · rcases p18_pred_K x y n hn h1 with h3 | h3 | h3 | h3
      · exact Or.inl ((p18B_K n x y).2 h3)
      · exact Or.inr ⟨('H', x, y), (p18B_H n x y).2 h3, by rw [p18_nb_H]; simp⟩
      · exact Or.inr ⟨('J', x, y), (p18B_J n x y).2 h3, by rw [p18_nb_J]; simp⟩
      · exact Or.inr ⟨('M', x, y), (p18B_M n x y).2 h3, by rw [p18_nb_M]; simp⟩
    · rcases p18_pred_L x y n hn h1 with h3 | h3 | h3 | h3
      · exact Or.inl ((p18B_L n x y).2 h3)
      · exact Or.inr ⟨('I', x, y), (p18B_I n x y).2 h3, by rw [p18_nb_I]; simp⟩
      · exact Or.inr ⟨('J', x + 1, y), (p18B_J n (x + 1) y).2 h3, by rw [p18_nb_J]; simp⟩
      · exact Or.inr ⟨('N', x, y), (p18B_N n x y).2 h3, by rw [p18_nb_N]; simp⟩
    · rcases p18_pred_M x y n hn h1 with h3 | h3 | h3 | h3
      · exact Or.inl ((p18B_M n x y).2 h3)
      · exact Or.inr ⟨('K', x, y), (p18B_K n x y).2 h3, by rw [p18_nb_K]; simp⟩
      · exact Or.inr ⟨('O', x, y), (p18B_O n x y).2 h3, by rw [p18_nb_O]; simp⟩
      · exact Or.inr ⟨('P', x, y), (p18B_P n x y).2 h3, by rw [p18_nb_P]; simp⟩
    · rcases p18_pred_N x y n hn h1 with h3 | h3 | h3 | h3
      · exact Or.inl ((p18B_N n x y).2 h3)
      · exact Or.inr ⟨('L', x, y), (p18B_L n x y).2 h3, by rw [p18_nb_L]; simp⟩
      · exact Or.inr ⟨('O', x + 1, y), (p18B_O n (x + 1) y).2 h3, by rw [p18_nb_O]; simp⟩
      · exact Or.inr ⟨('Q', x, y), (p18B_Q n x y).2 h3, by rw [p18_nb_Q]; simp⟩
    · rcases p18_pred_O x y n hn h1 with h3 | h3 | h3 | h3
      · exact Or.inl ((p18B_O n x y).2 h3)
      · exact Or.inr ⟨('M', x, y), (p18B_M n x y).2 h3, by rw [p18_nb_M]; simp⟩
      · exact Or.inr ⟨('N', x - 1, y), (p18B_N n (x - 1) y).2 h3, by rw [p18_nb_N]; simp⟩
      · exact Or.inr ⟨('S', x, y), (p18B_S n x y).2 h3, by rw [p18_nb_S]; simp⟩
    · rcases p18_pred_P x y n hn h1 with h3 | h3 | h3 | h3
      · exact Or.inl ((p18B_P n x y).2 h3)
      · exact Or.inr ⟨('M', x, y), (p18B_M n x y).2 h3, by rw [p18_nb_M]; simp⟩
      · exact Or.inr ⟨('U', x, y), (p18B_U n x y).2 h3, by rw [p18_nb_U]; simp⟩
      · exact Or.inr ⟨('T', x, y), (p18B_T n x y).2 h3, by rw [p18_nb_T]; simp⟩
    · rcases p18_pred_Q x y n hn h1 with h3 | h3 | h3 | h3
      · exact Or.inl ((p18B_Q n x y).2 h3)
      · exact Or.inr ⟨('N', x, y), (p18B_N n x y).2 h3, by rw [p18_nb_N]; simp⟩
      · exact Or.inr ⟨('T', x, y), (p18B_T n x y).2 h3, by rw [p18_nb_T]; simp⟩
      · exact Or.inr ⟨('V', x, y), (p18B_V n x y).2 h3, by rw [p18_nb_V]; simp⟩
    · rcases p18_pred_S x y n hn h1 with h3 | h3 | h3 | h3
      · exact Or.inl ((p18B_S n x y).2 h3)
      · exact Or.inr ⟨('O', x, y), (p18B_O n x y).2 h3, by rw [p18_nb_O]; simp⟩
      · exact Or.inr ⟨('U', x, y), (p18B_U n x y).2 h3, by rw [p18_nb_U]; simp⟩
      · exact Or.inr ⟨('V', x + -1, y), (p18B_V n (x + -1) y).2 h3, by rw [p18_nb_V]; simp⟩
    · rcases p18_pred_T x y n hn h1 with h3 | h3 | h3 | h3
      · exact Or.inl ((p18B_T n x y).2 h3)
      · exact Or.inr ⟨('P', x, y), (p18B_P n x y).2 h3, by rw [p18_nb_P]; simp⟩
      · exact Or.inr ⟨('Q', x, y), (p18B_Q n x y).2 h3, by rw [p18_nb_Q]; simp⟩
      · exact Or.inr ⟨('W', x, y), (p18B_W n x y).2 h3, by rw [p18_nb_W]; simp⟩
    · rcases p18_pred_U x y n hn h1 with h3 | h3 | h3 | h3
      · exact Or.inl ((p18B_U n x y).2 h3)
      · exact Or.inr ⟨('P', x, y), (p18B_P n x y).2 h3, by rw [p18_nb_P]; simp⟩
      · exact Or.inr ⟨('S', x, y), (p18B_S n x y).2 h3, by rw [p18_nb_S]; simp⟩
      · exact Or.inr ⟨('X', x, y), (p18B_X n x y).2 h3, by rw [p18_nb_X]; simp⟩
    · rcases p18_pred_V x y n hn h1 with h3 | h3 | h3 | h3
      · exact Or.inl ((p18B_V n x y).2 h3)
      · exact Or.inr ⟨('Q', x, y), (p18B_Q n x y).2 h3, by rw [p18_nb_Q]; simp⟩
      · exact Or.inr ⟨('S', x + 1, y), (p18B_S n (x + 1) y).2 h3, by rw [p18_nb_S]; simp⟩
      · exact Or.inr ⟨('Y', x, y), (p18B_Y n x y).2 h3, by rw [p18_nb_Y]; simp⟩
    · rcases p18_pred_W x y n hn h1 with h3 | h3 | h3 | h3
      · exact Or.inl ((p18B_W n x y).2 h3)
      · exact Or.inr ⟨('T', x, y), (p18B_T n x y).2 h3, by rw [p18_nb_T]; simp⟩
      · exact Or.inr ⟨('X', x, y), (p18B_X n x y).2 h3, by rw [p18_nb_X]; simp⟩
      · exact Or.inr ⟨('Y', x, y), (p18B_Y n x y).2 h3, by rw [p18_nb_Y]; simp⟩
    · rcases p18_pred_X x y n hn h1 with h3 | h3 | h3 | h3
      · exact Or.inl ((p18B_X n x y).2 h3)
      · exact Or.inr ⟨('A', x, y - 1), (p18B_A n x (y - 1)).2 h3, by rw [p18_nb_A]; simp⟩
      · exact Or.inr ⟨('U', x, y), (p18B_U n x y).2 h3, by rw [p18_nb_U]; simp⟩
      · exact Or.inr ⟨('W', x, y), (p18B_W n x y).2 h3, by rw [p18_nb_W]; simp⟩
    · rcases p18_pred_Y x y n hn h1 with h3 | h3 | h3 | h3
      · exact Or.inl ((p18B_Y n x y).2 h3)
      · exact Or.inr ⟨('B', x, y - 1), (p18B_B n x (y - 1)).2 h3, by rw [p18_nb_B]; simp⟩
      · exact Or.inr ⟨('V', x, y), (p18B_V n x y).2 h3, by rw [p18_nb_V]; simp⟩
      · exact Or.inr ⟨('W', x, y), (p18B_W n x y).2 h3, by rw [p18_nb_W]; simp⟩
  · rintro (h | ⟨⟨c1, x1, y1⟩, h, hm⟩)
    · have h2 : p18P n c x y := h
      unfold p18P at h2
      rcases h2 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
      · exact (p18B_A (n + 1) x y).2 (p18_mono_A x y n h1)
      · exact (p18B_B (n + 1) x y).2 (p18_mono_B x y n h1)
      · exact (p18B_C (n + 1) x y).2 (p18_mono_C x y n h1)
      · exact (p18B_D (n + 1) x y).2 (p18_mono_D x y n h1)
      · exact (p18B_E (n + 1) x y).2 (p18_mono_E x y n h1)
      · exact (p18B_F (n + 1) x y).2 (p18_mono_F x y n h1)
      · exact (p18B_G (n + 1) x y).2 (p18_mono_G x y n h1)
      · exact (p18B_H (n + 1) x y).2 (p18_mono_H x y n h1)
      · exact (p18B_I (n + 1) x y).2 (p18_mono_I x y n h1)
      · exact (p18B_J (n + 1) x y).2 (p18_mono_J x y n h1)
      · exact (p18B_K (n + 1) x y).2 (p18_mono_K x y n h1)
      · exact (p18B_L (n + 1) x y).2 (p18_mono_L x y n h1)
      · exact (p18B_M (n + 1) x y).2 (p18_mono_M x y n h1)
      · exact (p18B_N (n + 1) x y).2 (p18_mono_N x y n h1)
      · exact (p18B_O (n + 1) x y).2 (p18_mono_O x y n h1)
      · exact (p18B_P (n + 1) x y).2 (p18_mono_P x y n h1)
      · exact (p18B_Q (n + 1) x y).2 (p18_mono_Q x y n h1)
      · exact (p18B_S (n + 1) x y).2 (p18_mono_S x y n h1)
      · exact (p18B_T (n + 1) x y).2 (p18_mono_T x y n h1)
      · exact (p18B_U (n + 1) x y).2 (p18_mono_U x y n h1)
      · exact (p18B_V (n + 1) x y).2 (p18_mono_V x y n h1)
      · exact (p18B_W (n + 1) x y).2 (p18_mono_W x y n h1)
      · exact (p18B_X (n + 1) x y).2 (p18_mono_X x y n h1)
      · exact (p18B_Y (n + 1) x y).2 (p18_mono_Y x y n h1)
    · have h2 : p18P n c1 x1 y1 := h
      unfold p18P at h2
      rcases h2 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
      · rw [p18_nb_A] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩
        · rw [hc, hx, hy]
          exact (p18B_X (n + 1) x1 (y1 + 1)).2 (p18_up_A_0 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_C (n + 1) x1 y1).2 (p18_up_A_1 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_D (n + 1) x1 y1).2 (p18_up_A_2 x1 y1 n h1)
      · rw [p18_nb_B] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩
        · rw [hc, hx, hy]
          exact (p18B_Y (n + 1) x1 (y1 + 1)).2 (p18_up_B_0 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_C (n + 1) x1 y1).2 (p18_up_B_1 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_E (n + 1) x1 y1).2 (p18_up_B_2 x1 y1 n h1)
      · rw [p18_nb_C] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩
        · rw [hc, hx, hy]
          exact (p18B_A (n + 1) x1 y1).2 (p18_up_C_0 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_B (n + 1) x1 y1).2 (p18_up_C_1 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_G (n + 1) x1 y1).2 (p18_up_C_2 x1 y1 n h1)
      · rw [p18_nb_D] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩
        · rw [hc, hx, hy]
          exact (p18B_A (n + 1) x1 y1).2 (p18_up_D_0 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_F (n + 1) x1 y1).2 (p18_up_D_1 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_H (n + 1) x1 y1).2 (p18_up_D_2 x1 y1 n h1)
      · rw [p18_nb_E] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩
        · rw [hc, hx, hy]
          exact (p18B_B (n + 1) x1 y1).2 (p18_up_E_0 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_I (n + 1) x1 y1).2 (p18_up_E_1 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_F (n + 1) (x1 + 1) y1).2 (p18_up_E_2 x1 y1 n h1)
      · rw [p18_nb_F] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩
        · rw [hc, hx, hy]
          exact (p18B_D (n + 1) x1 y1).2 (p18_up_F_0 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_E (n + 1) (x1 - 1) y1).2 (p18_up_F_1 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_J (n + 1) x1 y1).2 (p18_up_F_2 x1 y1 n h1)
      · rw [p18_nb_G] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩
        · rw [hc, hx, hy]
          exact (p18B_C (n + 1) x1 y1).2 (p18_up_G_0 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_H (n + 1) x1 y1).2 (p18_up_G_1 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_I (n + 1) x1 y1).2 (p18_up_G_2 x1 y1 n h1)
      · rw [p18_nb_H] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩
        · rw [hc, hx, hy]
          exact (p18B_D (n + 1) x1 y1).2 (p18_up_H_0 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_G (n + 1) x1 y1).2 (p18_up_H_1 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_K (n + 1) x1 y1).2 (p18_up_H_2 x1 y1 n h1)
      · rw [p18_nb_I] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩
        · rw [hc, hx, hy]
          exact (p18B_E (n + 1) x1 y1).2 (p18_up_I_0 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_G (n + 1) x1 y1).2 (p18_up_I_1 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_L (n + 1) x1 y1).2 (p18_up_I_2 x1 y1 n h1)
      · rw [p18_nb_J] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩
        · rw [hc, hx, hy]
          exact (p18B_F (n + 1) x1 y1).2 (p18_up_J_0 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_K (n + 1) x1 y1).2 (p18_up_J_1 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_L (n + 1) (x1 + -1) y1).2 (p18_up_J_2 x1 y1 n h1)
      · rw [p18_nb_K] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩
        · rw [hc, hx, hy]
          exact (p18B_H (n + 1) x1 y1).2 (p18_up_K_0 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_J (n + 1) x1 y1).2 (p18_up_K_1 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_M (n + 1) x1 y1).2 (p18_up_K_2 x1 y1 n h1)
      · rw [p18_nb_L] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩
        · rw [hc, hx, hy]
          exact (p18B_I (n + 1) x1 y1).2 (p18_up_L_0 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_J (n + 1) (x1 + 1) y1).2 (p18_up_L_1 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_N (n + 1) x1 y1).2 (p18_up_L_2 x1 y1 n h1)
      · rw [p18_nb_M] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩
        · rw [hc, hx, hy]
          exact (p18B_K (n + 1) x1 y1).2 (p18_up_M_0 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_O (n + 1) x1 y1).2 (p18_up_M_1 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_P (n + 1) x1 y1).2 (p18_up_M_2 x1 y1 n h1)
      · rw [p18_nb_N] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩
        · rw [hc, hx, hy]
          exact (p18B_L (n + 1) x1 y1).2 (p18_up_N_0 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_O (n + 1) (x1 + 1) y1).2 (p18_up_N_1 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_Q (n + 1) x1 y1).2 (p18_up_N_2 x1 y1 n h1)
      · rw [p18_nb_O] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩
        · rw [hc, hx, hy]
          exact (p18B_M (n + 1) x1 y1).2 (p18_up_O_0 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_N (n + 1) (x1 - 1) y1).2 (p18_up_O_1 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_S (n + 1) x1 y1).2 (p18_up_O_2 x1 y1 n h1)
      · rw [p18_nb_P] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩
        · rw [hc, hx, hy]
          exact (p18B_M (n + 1) x1 y1).2 (p18_up_P_0 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_U (n + 1) x1 y1).2 (p18_up_P_1 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_T (n + 1) x1 y1).2 (p18_up_P_2 x1 y1 n h1)
      · rw [p18_nb_Q] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩
        · rw [hc, hx, hy]
          exact (p18B_N (n + 1) x1 y1).2 (p18_up_Q_0 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_T (n + 1) x1 y1).2 (p18_up_Q_1 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_V (n + 1) x1 y1).2 (p18_up_Q_2 x1 y1 n h1)
      · rw [p18_nb_S] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩
        · rw [hc, hx, hy]
          exact (p18B_O (n + 1) x1 y1).2 (p18_up_S_0 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_U (n + 1) x1 y1).2 (p18_up_S_1 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_V (n + 1) (x1 + -1) y1).2 (p18_up_S_2 x1 y1 n h1)
      · rw [p18_nb_T] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩
        · rw [hc, hx, hy]
          exact (p18B_P (n + 1) x1 y1).2 (p18_up_T_0 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_Q (n + 1) x1 y1).2 (p18_up_T_1 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_W (n + 1) x1 y1).2 (p18_up_T_2 x1 y1 n h1)
      · rw [p18_nb_U] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩
        · rw [hc, hx, hy]
          exact (p18B_P (n + 1) x1 y1).2 (p18_up_U_0 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_S (n + 1) x1 y1).2 (p18_up_U_1 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_X (n + 1) x1 y1).2 (p18_up_U_2 x1 y1 n h1)
      · rw [p18_nb_V] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩
        · rw [hc, hx, hy]
          exact (p18B_Q (n + 1) x1 y1).2 (p18_up_V_0 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_S (n + 1) (x1 + 1) y1).2 (p18_up_V_1 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_Y (n + 1) x1 y1).2 (p18_up_V_2 x1 y1 n h1)
      · rw [p18_nb_W] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩
        · rw [hc, hx, hy]
          exact (p18B_T (n + 1) x1 y1).2 (p18_up_W_0 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_X (n + 1) x1 y1).2 (p18_up_W_1 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_Y (n + 1) x1 y1).2 (p18_up_W_2 x1 y1 n h1)
      · rw [p18_nb_X] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩
        · rw [hc, hx, hy]
          exact (p18B_A (n + 1) x1 (y1 - 1)).2 (p18_up_X_0 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_U (n + 1) x1 y1).2 (p18_up_X_1 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_W (n + 1) x1 y1).2 (p18_up_X_2 x1 y1 n h1)
      · rw [p18_nb_Y] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩ | ⟨hc, hx, hy⟩
        · rw [hc, hx, hy]
          exact (p18B_B (n + 1) x1 (y1 - 1)).2 (p18_up_Y_0 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_V (n + 1) x1 y1).2 (p18_up_Y_1 x1 y1 n h1)
        · rw [hc, hx, hy]
          exact (p18B_W (n + 1) x1 y1).2 (p18_up_Y_2 x1 y1 n h1)

theorem p18_mem_ball (n : ℕ) : ∀ v : Vertex, v ∈ ball n ↔ p18B (n : ℤ) v := by
  induction n with
  | zero =>
    intro v
    obtain ⟨c, x, y⟩ := v
    have e : ball 0 = {('C', 0, 0)} := rfl
    rw [e, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
    show (c = 'C' ∧ x = 0 ∧ y = 0) ↔ p18P ((0 : ℕ) : ℤ) c x y
    unfold p18P
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      exact Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩))
    · intro h
      rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      all_goals first | omega | exact ⟨h0, by omega, by omega⟩
  | succ n ih =>
    intro v
    have e : ball (n + 1) = ball n ∪ (ball n).biUnion neighbours := rfl
    rw [e, Finset.mem_union, Finset.mem_biUnion, Nat.cast_succ, p18_step (n : ℤ) (by omega) v, ih v]
    constructor
    · rintro (h | ⟨u, hu, hm⟩)
      · exact Or.inl h
      · exact Or.inr ⟨u, (ih u).mp hu, hm⟩
    · rintro (h | ⟨u, hu, hm⟩)
      · exact Or.inl h
      · exact Or.inr ⟨u, (ih u).mpr hu, hm⟩

theorem p18_Ioc_split (f : ℤ → ℤ) (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ y ∈ Finset.Ioc a c, f y = ∑ y ∈ Finset.Ioc a b, f y + ∑ y ∈ Finset.Ioc b c, f y := by
  rw [← Finset.sum_union]
  · congr 1
    ext y
    simp only [Finset.mem_union, Finset.mem_Ioc]
    omega
  · refine Finset.disjoint_left.2 (fun y h1 h2 => ?_)
    rw [Finset.mem_Ioc] at h1 h2
    omega

theorem p18_Ioc_last (a : ℤ) (k : ℕ) : Finset.Ioc (a + (k : ℤ)) (a + ((k + 1 : ℕ) : ℤ)) = {a + (k : ℤ) + 1} := by
  ext y
  simp only [Finset.mem_Ioc, Finset.mem_singleton]
  push_cast
  omega

theorem p18_lin (p q a : ℤ) (m : ℕ) :
    2 * ∑ y ∈ Finset.Ioc a (a + (m : ℤ)), (p + q * y) = (m : ℤ) * (2 * p + q * (a + (a + (m : ℤ)) + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [p18_Ioc_split _ a (a + (m : ℤ)) (a + ((m + 1 : ℕ) : ℤ)) (by omega) (by push_cast; omega), mul_add, ih,
      p18_Ioc_last, Finset.sum_singleton]
    push_cast
    ring

theorem p18_zone (f : ℤ → ℤ) (a b c p q : ℤ) (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ∀ y, a < y → y ≤ b → f y = p + q * y) :
    2 * ∑ y ∈ Finset.Ioc a c, f y = (b - a) * (2 * p + q * (a + b + 1)) + 2 * ∑ y ∈ Finset.Ioc b c, f y := by
  rw [p18_Ioc_split f a b c hab hbc, mul_add]
  congr 1
  rw [Finset.sum_congr rfl (fun y hy => hf y (Finset.mem_Ioc.1 hy).1 (Finset.mem_Ioc.1 hy).2)]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = a + (m : ℤ) := ⟨(b - a).toNat, by omega⟩
  rw [p18_lin]
  ring

theorem p18_one (a c : ℤ) (hac : a ≤ c) : ∑ y ∈ Finset.Ioc a c, (1 : ℤ) = c - a := by
  rw [Finset.sum_const, Int.card_Ioc, nsmul_eq_mul, mul_one, Int.toNat_of_nonneg (by omega)]

def p18H (T : ℤ) : ℤ := 2 * (T / 3) * (T + 1) - 3 * (T / 3) * (T / 3 + 1)

theorem p18H_succ (T : ℤ) : p18H (T + 1) = p18H T + 2 * ((T + 1) / 3) := by
  unfold p18H
  have h3 : (T + 1) % 3 = 0 ∨ (T + 1) % 3 = 1 ∨ (T + 1) % 3 = 2 := by omega
  rcases h3 with h | h | h
  · have e1 : (T + 1) / 3 = T / 3 + 1 := by omega
    have e2 : T = 3 * (T / 3) + 2 := by omega
    rw [e1]
    generalize T / 3 = q at e2 ⊢
    subst e2
    ring
  · have e1 : (T + 1) / 3 = T / 3 := by omega
    rw [e1]
    ring
  · have e1 : (T + 1) / 3 = T / 3 := by omega
    rw [e1]
    ring

theorem p18_sumHp (m a : ℤ) (k : ℕ) :
    2 * ∑ y ∈ Finset.Ioc a (a + (k : ℤ)), (m + y) / 3 = p18H (m + a + (k : ℤ)) - p18H (m + a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := p18H_succ (m + a + (k : ℤ))
    have e1 : m + a + ((k + 1 : ℕ) : ℤ) = m + a + (k : ℤ) + 1 := by push_cast; ring
    have e2 : m + (a + (k : ℤ) + 1) = m + a + (k : ℤ) + 1 := by ring
    rw [p18_Ioc_split _ a (a + (k : ℤ)) (a + ((k + 1 : ℕ) : ℤ)) (by omega) (by push_cast; omega), mul_add, ih,
      p18_Ioc_last, Finset.sum_singleton, e1, e2, hs]
    ring

theorem p18_sumHm (m a : ℤ) (k : ℕ) :
    2 * ∑ y ∈ Finset.Ioc a (a + (k : ℤ)), (m - y) / 3 = p18H (m - a - 1) - p18H (m - a - (k : ℤ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : p18H (m - a - (k : ℤ) - 1) = p18H (m - a - (k : ℤ) - 1 - 1) + 2 * ((m - a - (k : ℤ) - 1) / 3) := by
      have h := p18H_succ (m - a - (k : ℤ) - 1 - 1)
      rwa [show m - a - (k : ℤ) - 1 - 1 + 1 = m - a - (k : ℤ) - 1 by ring] at h
    have e1 : m - a - ((k + 1 : ℕ) : ℤ) - 1 = m - a - (k : ℤ) - 1 - 1 := by push_cast; ring
    have e2 : m - (a + (k : ℤ) + 1) = m - a - (k : ℤ) - 1 := by ring
    rw [p18_Ioc_split _ a (a + (k : ℤ)) (a + ((k + 1 : ℕ) : ℤ)) (by omega) (by push_cast; omega), mul_add, ih,
      p18_Ioc_last, Finset.sum_singleton, e1, e2]
    linarith

theorem p18_zoneHp (f : ℤ → ℤ) (a b c m : ℤ) (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ∀ y, a < y → y ≤ b → f y = (m + y) / 3) :
    2 * ∑ y ∈ Finset.Ioc a c, f y = (p18H (m + b) - p18H (m + a)) + 2 * ∑ y ∈ Finset.Ioc b c, f y := by
  rw [p18_Ioc_split f a b c hab hbc, mul_add]
  congr 1
  rw [Finset.sum_congr rfl (fun y hy => hf y (Finset.mem_Ioc.1 hy).1 (Finset.mem_Ioc.1 hy).2)]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + (k : ℤ) := ⟨(b - a).toNat, by omega⟩
  have e : m + (a + (k : ℤ)) = m + a + (k : ℤ) := by ring
  rw [p18_sumHp, e]

theorem p18_zoneHm (f : ℤ → ℤ) (a b c m : ℤ) (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ∀ y, a < y → y ≤ b → f y = (m - y) / 3) :
    2 * ∑ y ∈ Finset.Ioc a c, f y = (p18H (m - a - 1) - p18H (m - b - 1)) + 2 * ∑ y ∈ Finset.Ioc b c, f y := by
  rw [p18_Ioc_split f a b c hab hbc, mul_add]
  congr 1
  rw [Finset.sum_congr rfl (fun y hy => hf y (Finset.mem_Ioc.1 hy).1 (Finset.mem_Ioc.1 hy).2)]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + (k : ℤ) := ⟨(b - a).toNat, by omega⟩
  have e : m - (a + (k : ℤ)) - 1 = m - a - (k : ℤ) - 1 := by ring
  rw [p18_sumHm, e]

def p18R (A1 A2 A3 A4 A5 A6 y : ℤ) : ℤ :=
  min (A1 + 4 * y) (min (A2 + 1 * y) (min ((A3 + y) / 3) (min ((A4 - y) / 3) (min (A5 + (-1) * y) (A6 + (-4) * y)))))

def p18t1 (A1 A2 : ℤ) : ℤ := (A2 - A1) / 3

def p18t2 (A2 A3 : ℤ) : ℤ := (A3 - 3 * A2) / 2

def p18t3 (A3 A4 : ℤ) : ℤ := (A4 - A3 - 1) / 2

def p18t4 (A4 A5 : ℤ) : ℤ := (3 * A5 + 2 - A4) / 2

def p18t5 (A5 A6 : ℤ) : ℤ := (A6 - A5) / 3

def p18ch (A1 A2 A3 A4 A5 A6 a c : ℤ) : Prop :=
  a ≤ p18t1 A1 A2 ∧ p18t1 A1 A2 ≤ p18t2 A2 A3 ∧ p18t2 A2 A3 ≤ p18t3 A3 A4 ∧ p18t3 A3 A4 ≤ p18t4 A4 A5 ∧
    p18t4 A4 A5 ≤ p18t5 A5 A6 ∧ p18t5 A5 A6 ≤ c

theorem p18_pc1 (A1 A2 A3 A4 A5 A6 a c y : ℤ) (hm : p18ch A1 A2 A3 A4 A5 A6 a c)
    (h1 : a < y) (h2 : y ≤ p18t1 A1 A2) : p18R A1 A2 A3 A4 A5 A6 y = A1 + 4 * y := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18R] at *
  omega

theorem p18_pc2 (A1 A2 A3 A4 A5 A6 a c y : ℤ) (hm : p18ch A1 A2 A3 A4 A5 A6 a c)
    (h1 : p18t1 A1 A2 < y) (h2 : y ≤ p18t2 A2 A3) : p18R A1 A2 A3 A4 A5 A6 y = A2 + 1 * y := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18R] at *
  omega

theorem p18_pc3 (A1 A2 A3 A4 A5 A6 a c y : ℤ) (hm : p18ch A1 A2 A3 A4 A5 A6 a c)
    (h1 : p18t2 A2 A3 < y) (h2 : y ≤ p18t3 A3 A4) : p18R A1 A2 A3 A4 A5 A6 y = (A3 + y) / 3 := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18R] at *
  omega

theorem p18_pc4 (A1 A2 A3 A4 A5 A6 a c y : ℤ) (hm : p18ch A1 A2 A3 A4 A5 A6 a c)
    (h1 : p18t3 A3 A4 < y) (h2 : y ≤ p18t4 A4 A5) : p18R A1 A2 A3 A4 A5 A6 y = (A4 - y) / 3 := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18R] at *
  omega

theorem p18_pc5 (A1 A2 A3 A4 A5 A6 a c y : ℤ) (hm : p18ch A1 A2 A3 A4 A5 A6 a c)
    (h1 : p18t4 A4 A5 < y) (h2 : y ≤ p18t5 A5 A6) : p18R A1 A2 A3 A4 A5 A6 y = A5 + (-1) * y := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18R] at *
  omega

theorem p18_pc6 (A1 A2 A3 A4 A5 A6 a c y : ℤ) (hm : p18ch A1 A2 A3 A4 A5 A6 a c)
    (h1 : p18t5 A5 A6 < y) (h2 : y ≤ c) : p18R A1 A2 A3 A4 A5 A6 y = A6 + (-4) * y := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18R] at *
  omega

theorem p18R_cases (A1 A2 A3 A4 A5 A6 y : ℤ) :
    p18R A1 A2 A3 A4 A5 A6 y = A1 + 4 * y ∨ p18R A1 A2 A3 A4 A5 A6 y = A2 + 1 * y ∨ p18R A1 A2 A3 A4 A5 A6 y = (A3 + y) / 3 ∨ p18R A1 A2 A3 A4 A5 A6 y = (A4 - y) / 3 ∨ p18R A1 A2 A3 A4 A5 A6 y = A5 + (-1) * y ∨ p18R A1 A2 A3 A4 A5 A6 y = A6 + (-4) * y := by
  unfold p18R
  omega

theorem p18_nn_gen (A1 A2 A3 A4 A5 A6 B1 B2 B3 B4 B5 B6 y : ℤ)
    (h : ∀ u v : ℤ, (u = A1 + 4 * y ∨ u = A2 + 1 * y ∨ u = (A3 + y) / 3 ∨ u = (A4 - y) / 3 ∨ u = A5 + (-1) * y ∨ u = A6 + (-4) * y) →
      (v = B1 + 4 * y ∨ v = B2 + 1 * y ∨ v = (B3 + y) / 3 ∨ v = (B4 - y) / 3 ∨ v = B5 + (-1) * y ∨ v = B6 + (-4) * y) → 0 ≤ u + 1 + v) :
    0 ≤ p18R A1 A2 A3 A4 A5 A6 y + 1 + p18R B1 B2 B3 B4 B5 B6 y :=
  h _ _ (p18R_cases A1 A2 A3 A4 A5 A6 y) (p18R_cases B1 B2 B3 B4 B5 B6 y)

def p18QP (A1 A2 A3 A4 A5 A6 a c t1 t2 t3 t4 t5 q1 q2 q3 q4 : ℤ) : ℤ :=
  (t1 - a) * (2 * A1 + 4 * (a + t1 + 1)) + (t2 - t1) * (2 * A2 + 1 * (t1 + t2 + 1)) +
  ((2 * q1 * (A3 + t3 + 1) - 3 * q1 * (q1 + 1)) - (2 * q2 * (A3 + t2 + 1) - 3 * q2 * (q2 + 1))) +
  ((2 * q3 * (A4 - t3 - 1 + 1) - 3 * q3 * (q3 + 1)) - (2 * q4 * (A4 - t4 - 1 + 1) - 3 * q4 * (q4 + 1))) +
  (t5 - t4) * (2 * A5 + (-1) * (t4 + t5 + 1)) + (c - t5) * (2 * A6 + (-4) * (t5 + c + 1))

def p18QR (A1 A2 A3 A4 A5 A6 a c : ℤ) : ℤ :=
  p18QP A1 A2 A3 A4 A5 A6 a c (p18t1 A1 A2) (p18t2 A2 A3) (p18t3 A3 A4) (p18t4 A4 A5) (p18t5 A5 A6)
    ((A3 + p18t3 A3 A4) / 3) ((A3 + p18t2 A2 A3) / 3) ((A4 - p18t3 A3 A4 - 1) / 3) ((A4 - p18t4 A4 A5 - 1) / 3)

theorem p18_sumR (A1 A2 A3 A4 A5 A6 a c : ℤ) (hm : p18ch A1 A2 A3 A4 A5 A6 a c) :
    2 * ∑ y ∈ Finset.Ioc a c, p18R A1 A2 A3 A4 A5 A6 y = p18QR A1 A2 A3 A4 A5 A6 a c := by
  have hm1 := hm
  unfold p18ch at hm1
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hm1
  rw [p18_zone (p18R A1 A2 A3 A4 A5 A6) a (p18t1 A1 A2) c A1 4 c1 (by omega)
        (fun y h1 h2 => p18_pc1 A1 A2 A3 A4 A5 A6 a c y hm h1 h2),
    p18_zone (p18R A1 A2 A3 A4 A5 A6) (p18t1 A1 A2) (p18t2 A2 A3) c A2 1 c2 (by omega)
        (fun y h1 h2 => p18_pc2 A1 A2 A3 A4 A5 A6 a c y hm h1 h2),
    p18_zoneHp (p18R A1 A2 A3 A4 A5 A6) (p18t2 A2 A3) (p18t3 A3 A4) c A3 c3 (by omega)
        (fun y h1 h2 => p18_pc3 A1 A2 A3 A4 A5 A6 a c y hm h1 h2),
    p18_zoneHm (p18R A1 A2 A3 A4 A5 A6) (p18t3 A3 A4) (p18t4 A4 A5) c A4 c4 (by omega)
        (fun y h1 h2 => p18_pc4 A1 A2 A3 A4 A5 A6 a c y hm h1 h2),
    p18_zone (p18R A1 A2 A3 A4 A5 A6) (p18t4 A4 A5) (p18t5 A5 A6) c A5 (-1) c5 (by omega)
        (fun y h1 h2 => p18_pc5 A1 A2 A3 A4 A5 A6 a c y hm h1 h2),
    p18_zone (p18R A1 A2 A3 A4 A5 A6) (p18t5 A5 A6) c c A6 (-4) c6 (le_refl c)
        (fun y h1 h2 => p18_pc6 A1 A2 A3 A4 A5 A6 a c y hm h1 h2),
    Finset.Ioc_self, Finset.sum_empty]
  simp only [p18QR, p18QP, p18H]
  ring

theorem p18QR_sh1 (A1 A2 A3 A4 A5 A6 a c : ℤ) :
    p18QR (A1 + 60) (A2 + 24) (A3 + 60) (A4 + 60) (A5 + 24) (A6 + 60) (a - 15) (c + 15) =
    p18QP (A1 + 60) (A2 + 24) (A3 + 60) (A4 + 60) (A5 + 24) (A6 + 60) (a - 15) (c + 15)
      (p18t1 A1 A2 - 12) (p18t2 A2 A3 - 6) (p18t3 A3 A4) (p18t4 A4 A5 + 6) (p18t5 A5 A6 + 12)
      ((A3 + p18t3 A3 A4) / 3 + 20) ((A3 + p18t2 A2 A3) / 3 + 18) ((A4 - p18t3 A3 A4 - 1) / 3 + 20)
      ((A4 - p18t4 A4 A5 - 1) / 3 + 18) := by
  have e1 : p18t1 (A1 + 60) (A2 + 24) = p18t1 A1 A2 - 12 := by
    unfold p18t1
    omega
  have e2 : p18t2 (A2 + 24) (A3 + 60) = p18t2 A2 A3 - 6 := by
    unfold p18t2
    omega
  have e3 : p18t3 (A3 + 60) (A4 + 60) = p18t3 A3 A4 := by
    unfold p18t3
    omega
  have e4 : p18t4 (A4 + 60) (A5 + 24) = p18t4 A4 A5 + 6 := by
    unfold p18t4
    omega
  have e5 : p18t5 (A5 + 24) (A6 + 60) = p18t5 A5 A6 + 12 := by
    unfold p18t5
    omega
  have q1 : (A3 + 60 + p18t3 A3 A4) / 3 = (A3 + p18t3 A3 A4) / 3 + 20 := by omega
  have q2 : (A3 + 60 + (p18t2 A2 A3 - 6)) / 3 = (A3 + p18t2 A2 A3) / 3 + 18 := by omega
  have q3 : (A4 + 60 - p18t3 A3 A4 - 1) / 3 = (A4 - p18t3 A3 A4 - 1) / 3 + 20 := by omega
  have q4 : (A4 + 60 - (p18t4 A4 A5 + 6) - 1) / 3 = (A4 - p18t4 A4 A5 - 1) / 3 + 18 := by omega
  unfold p18QR
  rw [e1, e2, e3, e4, e5, q1, q2, q3, q4]

theorem p18QR_sh2 (A1 A2 A3 A4 A5 A6 a c : ℤ) :
    p18QR (A1 + 60 + 60) (A2 + 24 + 24) (A3 + 60 + 60) (A4 + 60 + 60) (A5 + 24 + 24) (A6 + 60 + 60) (a - 15 - 15) (c + 15 + 15) =
    p18QP (A1 + 60 + 60) (A2 + 24 + 24) (A3 + 60 + 60) (A4 + 60 + 60) (A5 + 24 + 24) (A6 + 60 + 60) (a - 15 - 15) (c + 15 + 15)
      (p18t1 A1 A2 - 24) (p18t2 A2 A3 - 12) (p18t3 A3 A4) (p18t4 A4 A5 + 12) (p18t5 A5 A6 + 24)
      ((A3 + p18t3 A3 A4) / 3 + 40) ((A3 + p18t2 A2 A3) / 3 + 36) ((A4 - p18t3 A3 A4 - 1) / 3 + 40)
      ((A4 - p18t4 A4 A5 - 1) / 3 + 36) := by
  have e1 : p18t1 (A1 + 60 + 60) (A2 + 24 + 24) = p18t1 A1 A2 - 24 := by
    unfold p18t1
    omega
  have e2 : p18t2 (A2 + 24 + 24) (A3 + 60 + 60) = p18t2 A2 A3 - 12 := by
    unfold p18t2
    omega
  have e3 : p18t3 (A3 + 60 + 60) (A4 + 60 + 60) = p18t3 A3 A4 := by
    unfold p18t3
    omega
  have e4 : p18t4 (A4 + 60 + 60) (A5 + 24 + 24) = p18t4 A4 A5 + 12 := by
    unfold p18t4
    omega
  have e5 : p18t5 (A5 + 24 + 24) (A6 + 60 + 60) = p18t5 A5 A6 + 24 := by
    unfold p18t5
    omega
  have q1 : (A3 + 60 + 60 + p18t3 A3 A4) / 3 = (A3 + p18t3 A3 A4) / 3 + 40 := by omega
  have q2 : (A3 + 60 + 60 + (p18t2 A2 A3 - 12)) / 3 = (A3 + p18t2 A2 A3) / 3 + 36 := by omega
  have q3 : (A4 + 60 + 60 - p18t3 A3 A4 - 1) / 3 = (A4 - p18t3 A3 A4 - 1) / 3 + 40 := by omega
  have q4 : (A4 + 60 + 60 - (p18t4 A4 A5 + 12) - 1) / 3 = (A4 - p18t4 A4 A5 - 1) / 3 + 36 := by omega
  unfold p18QR
  rw [e1, e2, e3, e4, e5, q1, q2, q3, q4]

theorem p18_ddR (A1 A2 A3 A4 A5 A6 a c : ℤ) :
    p18QR (A1 + 60 + 60) (A2 + 24 + 24) (A3 + 60 + 60) (A4 + 60 + 60) (A5 + 24 + 24) (A6 + 60 + 60) (a - 15 - 15) (c + 15 + 15) - 2 * p18QR (A1 + 60) (A2 + 24) (A3 + 60) (A4 + 60) (A5 + 24) (A6 + 60) (a - 15) (c + 15)
      + p18QR A1 A2 A3 A4 A5 A6 a c = 1776 := by
  rw [p18QR_sh2, p18QR_sh1, p18QR]
  unfold p18QP
  ring

theorem p18_site (A1 A2 A3 A4 A5 A6 B1 B2 B3 B4 B5 B6 a c : ℤ) (hA : p18ch A1 A2 A3 A4 A5 A6 a c)
    (hB : p18ch B1 B2 B3 B4 B5 B6 a c)
    (hnn : ∀ y, a < y → y ≤ c → 0 ≤ p18R A1 A2 A3 A4 A5 A6 y + 1 + p18R B1 B2 B3 B4 B5 B6 y) :
    2 * ∑ y ∈ Finset.Ioc a c, (((p18R A1 A2 A3 A4 A5 A6 y + 1 - (-p18R B1 B2 B3 B4 B5 B6 y)).toNat : ℕ) : ℤ) =
      p18QR A1 A2 A3 A4 A5 A6 a c + p18QR B1 B2 B3 B4 B5 B6 a c + 2 * (c - a) := by
  have hac : a ≤ c := by
    unfold p18ch at hA
    omega
  have h1 := p18_sumR A1 A2 A3 A4 A5 A6 a c hA
  have h2 := p18_sumR B1 B2 B3 B4 B5 B6 a c hB
  have h3 := p18_one a c hac
  have e : ∀ y ∈ Finset.Ioc a c, (((p18R A1 A2 A3 A4 A5 A6 y + 1 - (-p18R B1 B2 B3 B4 B5 B6 y)).toNat : ℕ) : ℤ) =
      p18R A1 A2 A3 A4 A5 A6 y + 1 + p18R B1 B2 B3 B4 B5 B6 y := by
    intro y hy
    have h := hnn y (Finset.mem_Ioc.1 hy).1 (Finset.mem_Ioc.1 hy).2
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith

def p18F (c d n : ℤ) : ℤ := (n - c) / d

theorem p18F_sh2 (c n : ℤ) : p18F c 2 (n + 120) = p18F c 2 n + 60 := by
  unfold p18F
  omega

theorem p18F_sh5 (c n : ℤ) : p18F c 5 (n + 120) = p18F c 5 n + 24 := by
  unfold p18F
  omega

def p18Ya (c1 c2 n : ℤ) : ℤ := -((2 * n - c1 - c2) / 16) - 1

def p18Yh (c1 c2 n : ℤ) : ℤ := (2 * n - c1 - c2) / 16

theorem p18Ya_sh (c1 c2 n : ℤ) : p18Ya c1 c2 (n + 120) = p18Ya c1 c2 n - 15 := by
  unfold p18Ya
  omega

theorem p18Yh_sh (c1 c2 n : ℤ) : p18Yh c1 c2 (n + 120) = p18Yh c1 c2 n + 15 := by
  unfold p18Yh
  omega

def p18e (C n : ℤ) : ℤ := (n + 1 - C) / 8 + (C - 1 - n) / 8 + 1

theorem p18e_sh (C n : ℤ) : p18e C (n + 120) = p18e C n := by
  unfold p18e
  omega

noncomputable def p18poly (s : Char) (a c : ℤ) (fL fR : ℤ → ℤ) : Finset Vertex :=
  (Finset.Ioc a c).biUnion (fun y => (Finset.Icc (fL y) (fR y)).image (fun x => (s, x, y)))

theorem p18poly_mem (s : Char) (a c : ℤ) (fL fR : ℤ → ℤ) (c0 : Char) (x y : ℤ) :
    (c0, x, y) ∈ p18poly s a c fL fR ↔ (c0 = s ∧ a < y ∧ y ≤ c ∧ fL y ≤ x ∧ x ≤ fR y) := by
  simp only [p18poly, Finset.mem_biUnion, Finset.mem_Ioc, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨y0, ⟨h1, h2⟩, x0, ⟨h3, h4⟩, h5, h6, h7⟩
    subst h6 h7
    exact ⟨h5.symm, h1, h2, h3, h4⟩
  · rintro ⟨h5, h1, h2, h3, h4⟩
    exact ⟨y, ⟨h1, h2⟩, x, ⟨h3, h4⟩, h5.symm, rfl, rfl⟩

theorem p18poly_card (s : Char) (a c : ℤ) (fL fR : ℤ → ℤ) :
    (p18poly s a c fL fR).card = ∑ y ∈ Finset.Ioc a c, (fR y + 1 - fL y).toNat := by
  rw [p18poly, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.card_image_of_injective _ (fun x1 x2 h => (Prod.mk.inj (Prod.mk.inj h).2).1), Int.card_Icc]
  · intro y1 _ y2 _ hne
    refine Finset.disjoint_left.2 (fun v h1 h2 => ?_)
    simp only [Finset.mem_image, Finset.mem_Icc] at h1 h2
    obtain ⟨x1, _, e1⟩ := h1
    obtain ⟨x2, _, e2⟩ := h2
    rw [← e2] at e1
    exact hne (Prod.mk.inj (Prod.mk.inj e1).2).2

noncomputable def p18line (s : Char) (ux uy lo hi : ℤ) : Finset Vertex := (Finset.Icc lo hi).image (fun k => (s, ux * k, uy * k))

theorem p18line_card (s : Char) (ux uy lo hi : ℤ) (h : uy = 1 ∨ uy = -1) :
    (p18line s ux uy lo hi).card = (hi + 1 - lo).toNat := by
  rw [p18line, Finset.card_image_of_injective, Int.card_Icc]
  intro k1 k2 e
  have e2 : uy * k1 = uy * k2 := (Prod.mk.inj (Prod.mk.inj e).2).2
  rcases h with rfl | rfl <;> omega

theorem p18line_mem_vp (s : Char) (lo hi : ℤ) (c0 : Char) (x y : ℤ) :
    (c0, x, y) ∈ p18line s 0 1 lo hi ↔ (c0 = s ∧ lo ≤ y ∧ y ≤ hi ∧ x = 0) := by
  simp only [p18line, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, h3, h4, h5⟩
    exact ⟨h3.symm, by omega, by omega, by omega⟩
  · rintro ⟨h3, h1, h2, h4⟩
    exact ⟨y, ⟨h1, h2⟩, h3.symm, by omega, by omega⟩

theorem p18line_mem_vm (s : Char) (lo hi : ℤ) (c0 : Char) (x y : ℤ) :
    (c0, x, y) ∈ p18line s 0 (-1) lo hi ↔ (c0 = s ∧ lo ≤ -y ∧ -y ≤ hi ∧ x = 0) := by
  simp only [p18line, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, h3, h4, h5⟩
    exact ⟨h3.symm, by omega, by omega, by omega⟩
  · rintro ⟨h3, h1, h2, h4⟩
    exact ⟨-y, ⟨h1, h2⟩, h3.symm, by omega, by omega⟩

theorem p18_card3 (s : Char) (S T U V : Finset Vertex) (P Q1 Q2 Q3 : ℤ → ℤ → Prop)
    (hS : ∀ c x y, (c, x, y) ∈ S ↔ (c = s ∧ P x y)) (hT : ∀ c x y, (c, x, y) ∈ T ↔ (c = s ∧ Q1 x y))
    (hU : ∀ c x y, (c, x, y) ∈ U ↔ (c = s ∧ Q2 x y)) (hV : ∀ c x y, (c, x, y) ∈ V ↔ (c = s ∧ Q3 x y))
    (h : ∀ x y, (P x y ↔ (Q1 x y ∨ Q2 x y ∨ Q3 x y)) ∧ ¬(Q1 x y ∧ Q2 x y) ∧ ¬(Q1 x y ∧ Q3 x y) ∧ ¬(Q2 x y ∧ Q3 x y)) :
    T.card + U.card + V.card = S.card := by
  have e : S = T ∪ (U ∪ V) := by
    ext ⟨c, x, y⟩
    rw [Finset.mem_union, Finset.mem_union, hS, hT, hU, hV]
    have h1 := (h x y).1
    tauto
  have d1 : Disjoint U V := Finset.disjoint_left.2
    (fun ⟨c, x, y⟩ h1 h2 => (h x y).2.2.2 ⟨((hU c x y).1 h1).2, ((hV c x y).1 h2).2⟩)
  have d2 : Disjoint T (U ∪ V) := by
    refine Finset.disjoint_left.2 (fun ⟨c, x, y⟩ h1 h2 => ?_)
    rcases Finset.mem_union.1 h2 with h3 | h3
    · exact (h x y).2.1 ⟨((hT c x y).1 h1).2, ((hU c x y).1 h3).2⟩
    · exact (h x y).2.2.1 ⟨((hT c x y).1 h1).2, ((hV c x y).1 h3).2⟩
  rw [e, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1]
  omega

def p18row (k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 n x y : ℤ) : Prop :=
  (p18Ya k1 k7 n) < y ∧ y ≤ (p18Yh k6 k12 n) ∧ -x ≤ p18R (p18F k7 2 n) (p18F k8 5 n) (p18F k9 2 n) (p18F k10 2 n) (p18F k11 5 n) (p18F k12 2 n) y ∧ x ≤ p18R (p18F k1 2 n) (p18F k2 5 n) (p18F k3 2 n) (p18F k4 2 n) (p18F k5 5 n) (p18F k6 2 n) y

noncomputable def p18polys (s : Char) (k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 n : ℤ) : Finset Vertex :=
  p18poly s (p18Ya k1 k7 n) (p18Yh k6 k12 n) (fun y => -p18R (p18F k7 2 n) (p18F k8 5 n) (p18F k9 2 n) (p18F k10 2 n) (p18F k11 5 n) (p18F k12 2 n) y) (fun y => p18R (p18F k1 2 n) (p18F k2 5 n) (p18F k3 2 n) (p18F k4 2 n) (p18F k5 5 n) (p18F k6 2 n) y)

noncomputable def p18Wsite (k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 n : ℤ) : ℕ :=
  ∑ y ∈ Finset.Ioc (p18Ya k1 k7 n) (p18Yh k6 k12 n),
    (p18R (p18F k1 2 n) (p18F k2 5 n) (p18F k3 2 n) (p18F k4 2 n) (p18F k5 5 n) (p18F k6 2 n) y + 1 - (-p18R (p18F k7 2 n) (p18F k8 5 n) (p18F k9 2 n) (p18F k10 2 n) (p18F k11 5 n) (p18F k12 2 n) y)).toNat

def p18Qsite (k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 n : ℤ) : ℤ :=
  p18QR (p18F k1 2 n) (p18F k2 5 n) (p18F k3 2 n) (p18F k4 2 n) (p18F k5 5 n) (p18F k6 2 n) (p18Ya k1 k7 n) (p18Yh k6 k12 n) + p18QR (p18F k7 2 n) (p18F k8 5 n) (p18F k9 2 n) (p18F k10 2 n) (p18F k11 5 n) (p18F k12 2 n) (p18Ya k1 k7 n) (p18Yh k6 k12 n)
    + 2 * ((p18Yh k6 k12 n) - (p18Ya k1 k7 n))

theorem p18polys_mem (s : Char) (k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 n : ℤ) (c0 : Char) (x y : ℤ) :
    (c0, x, y) ∈ p18polys s k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 n ↔ (c0 = s ∧ p18row k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 n x y) := by
  rw [p18polys, p18poly_mem, p18row, neg_le]

theorem p18polys_card (s : Char) (k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 n : ℤ) : (p18polys s k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 n).card = p18Wsite k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 n := by
  rw [p18polys, p18poly_card, p18Wsite]

theorem p18_Wsite (k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 n : ℤ)
    (hA : p18ch (p18F k1 2 n) (p18F k2 5 n) (p18F k3 2 n) (p18F k4 2 n) (p18F k5 5 n) (p18F k6 2 n) (p18Ya k1 k7 n) (p18Yh k6 k12 n))
    (hB : p18ch (p18F k7 2 n) (p18F k8 5 n) (p18F k9 2 n) (p18F k10 2 n) (p18F k11 5 n) (p18F k12 2 n) (p18Ya k1 k7 n) (p18Yh k6 k12 n))
    (hnn : ∀ y, (p18Ya k1 k7 n) < y → y ≤ (p18Yh k6 k12 n) →
      0 ≤ p18R (p18F k1 2 n) (p18F k2 5 n) (p18F k3 2 n) (p18F k4 2 n) (p18F k5 5 n) (p18F k6 2 n) y + 1 + p18R (p18F k7 2 n) (p18F k8 5 n) (p18F k9 2 n) (p18F k10 2 n) (p18F k11 5 n) (p18F k12 2 n) y) :
    2 * ((p18Wsite k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 n : ℕ) : ℤ) = p18Qsite k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 n := by
  rw [p18Wsite, p18Qsite, Nat.cast_sum]
  exact p18_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hB hnn

theorem p18_ddsite (k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 n : ℤ) :
    p18Qsite k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 (n + 120 + 120) - 2 * p18Qsite k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 (n + 120) + p18Qsite k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 n = 3552 := by
  simp only [p18Qsite, p18F_sh2, p18F_sh5, p18Ya_sh, p18Yh_sh]
  linarith [p18_ddR (p18F k1 2 n) (p18F k2 5 n) (p18F k3 2 n) (p18F k4 2 n) (p18F k5 5 n) (p18F k6 2 n) (p18Ya k1 k7 n) (p18Yh k6 k12 n), p18_ddR (p18F k7 2 n) (p18F k8 5 n) (p18F k9 2 n) (p18F k10 2 n) (p18F k11 5 n) (p18F k12 2 n) (p18Ya k1 k7 n) (p18Yh k6 k12 n)]

theorem p18_iff_A (x y n : ℤ) : (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + -1 ≤ n ∧ -2*x + 8*y + 1 ≤ n ∧ -2*x + -8*y + 0 ≤ n) ↔ p18row (-1) (-1) (-1) (-1) (-1) (0) (0) (1) (1) (1) (1) (1) n x y := by
  simp only [p18row, p18R, p18F, p18Ya, p18Yh, le_min_iff]
  omega

theorem p18_nn_A (n y : ℤ) (hn : 35 ≤ n) (h1 : (p18Ya (-1) (0) n) < y) (h2 : y ≤ (p18Yh (0) (1) n)) :
    0 ≤ p18R (p18F (-1) 2 n) (p18F (-1) 5 n) (p18F (-1) 2 n) (p18F (-1) 2 n) (p18F (-1) 5 n) (p18F (0) 2 n) y + 1 + p18R (p18F (0) 2 n) (p18F (1) 5 n) (p18F (1) 2 n) (p18F (1) 2 n) (p18F (1) 5 n) (p18F (1) 2 n) y := by
  apply p18_nn_gen
  intro u v hu hv
  simp only [p18F, p18Ya, p18Yh] at h1 h2 hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem p18_chA_A (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (-1) 2 n) (p18F (-1) 5 n) (p18F (-1) 2 n) (p18F (-1) 2 n) (p18F (-1) 5 n) (p18F (0) 2 n) (p18Ya (-1) (0) n) (p18Yh (0) (1) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_chB_A (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (0) 2 n) (p18F (1) 5 n) (p18F (1) 2 n) (p18F (1) 2 n) (p18F (1) 5 n) (p18F (1) 2 n) (p18Ya (-1) (0) n) (p18Yh (0) (1) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_fib_A (n : ℕ) : ((ball n).filter (fun v => v.1 = 'A')).card = p18Wsite (-1) (-1) (-1) (-1) (-1) (0) (0) (1) (1) (1) (1) (1) (n : ℤ) := by
  rw [← p18polys_card 'A']
  congr 1
  ext ⟨c, x, y⟩
  rw [Finset.mem_filter, p18_mem_ball, p18polys_mem]
  constructor
  · rintro ⟨h, hc⟩
    have hc1 : c = 'A' := hc
    subst hc1
    exact ⟨rfl, (p18_iff_A x y n).1 ((p18B_A n x y).1 h)⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(p18B_A n x y).2 ((p18_iff_A x y n).2 h), rfl⟩

theorem p18_iff_B (x y n : ℤ) : (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + 1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + -1 ≤ n ∧ 2*x + 8*y + 1 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + -1 ≤ n) ↔ p18row (0) (1) (1) (1) (1) (1) (-1) (-1) (-1) (-1) (-1) (0) n x y := by
  simp only [p18row, p18R, p18F, p18Ya, p18Yh, le_min_iff]
  omega

theorem p18_nn_B (n y : ℤ) (hn : 35 ≤ n) (h1 : (p18Ya (0) (-1) n) < y) (h2 : y ≤ (p18Yh (1) (0) n)) :
    0 ≤ p18R (p18F (0) 2 n) (p18F (1) 5 n) (p18F (1) 2 n) (p18F (1) 2 n) (p18F (1) 5 n) (p18F (1) 2 n) y + 1 + p18R (p18F (-1) 2 n) (p18F (-1) 5 n) (p18F (-1) 2 n) (p18F (-1) 2 n) (p18F (-1) 5 n) (p18F (0) 2 n) y := by
  apply p18_nn_gen
  intro u v hu hv
  simp only [p18F, p18Ya, p18Yh] at h1 h2 hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem p18_chA_B (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (0) 2 n) (p18F (1) 5 n) (p18F (1) 2 n) (p18F (1) 2 n) (p18F (1) 5 n) (p18F (1) 2 n) (p18Ya (0) (-1) n) (p18Yh (1) (0) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_chB_B (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (-1) 2 n) (p18F (-1) 5 n) (p18F (-1) 2 n) (p18F (-1) 2 n) (p18F (-1) 5 n) (p18F (0) 2 n) (p18Ya (0) (-1) n) (p18Yh (1) (0) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_fib_B (n : ℕ) : ((ball n).filter (fun v => v.1 = 'B')).card = p18Wsite (0) (1) (1) (1) (1) (1) (-1) (-1) (-1) (-1) (-1) (0) (n : ℤ) := by
  rw [← p18polys_card 'B']
  congr 1
  ext ⟨c, x, y⟩
  rw [Finset.mem_filter, p18_mem_ball, p18polys_mem]
  constructor
  · rintro ⟨h, hc⟩
    have hc1 : c = 'B' := hc
    subst hc1
    exact ⟨rfl, (p18_iff_B x y n).1 ((p18B_B n x y).1 h)⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(p18B_B n x y).2 ((p18_iff_B x y n).2 h), rfl⟩

theorem p18_iff_C (x y n : ℤ) : (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 0 ≤ n) ↔ p18row (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) n x y := by
  simp only [p18row, p18R, p18F, p18Ya, p18Yh, le_min_iff]
  omega

theorem p18_nn_C (n y : ℤ) (hn : 35 ≤ n) (h1 : (p18Ya (0) (0) n) < y) (h2 : y ≤ (p18Yh (0) (0) n)) :
    0 ≤ p18R (p18F (0) 2 n) (p18F (0) 5 n) (p18F (0) 2 n) (p18F (0) 2 n) (p18F (0) 5 n) (p18F (0) 2 n) y + 1 + p18R (p18F (0) 2 n) (p18F (0) 5 n) (p18F (0) 2 n) (p18F (0) 2 n) (p18F (0) 5 n) (p18F (0) 2 n) y := by
  apply p18_nn_gen
  intro u v hu hv
  simp only [p18F, p18Ya, p18Yh] at h1 h2 hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem p18_chA_C (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (0) 2 n) (p18F (0) 5 n) (p18F (0) 2 n) (p18F (0) 2 n) (p18F (0) 5 n) (p18F (0) 2 n) (p18Ya (0) (0) n) (p18Yh (0) (0) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_chB_C (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (0) 2 n) (p18F (0) 5 n) (p18F (0) 2 n) (p18F (0) 2 n) (p18F (0) 5 n) (p18F (0) 2 n) (p18Ya (0) (0) n) (p18Yh (0) (0) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_exc_C (x y n : ℤ) (hn : 0 ≤ n) :
    ((6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 0 ≤ n) ↔ ((6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 0 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ n)) ∨ (max 1 (-(((1) - 1 - n) / 8)) ≤ y ∧ y ≤ (n + 1 - (1)) / 8 ∧ x = 0) ∨ (max 1 (-(((1) - 1 - n) / 8)) ≤ -y ∧ -y ≤ (n + 1 - (1)) / 8 ∧ x = 0))) ∧
    ¬((6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 0 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ n)) ∧ (max 1 (-(((1) - 1 - n) / 8)) ≤ y ∧ y ≤ (n + 1 - (1)) / 8 ∧ x = 0)) ∧
    ¬((6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 0 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ n)) ∧ (max 1 (-(((1) - 1 - n) / 8)) ≤ -y ∧ -y ≤ (n + 1 - (1)) / 8 ∧ x = 0)) ∧
    ¬((max 1 (-(((1) - 1 - n) / 8)) ≤ y ∧ y ≤ (n + 1 - (1)) / 8 ∧ x = 0) ∧ (max 1 (-(((1) - 1 - n) / 8)) ≤ -y ∧ -y ≤ (n + 1 - (1)) / 8 ∧ x = 0)) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

theorem p18_fib_C (n : ℕ) : ((ball n).filter (fun v => v.1 = 'C')).card + (((n : ℤ) + 1 - (1)) / 8 + 1 - max 1 (-(((1) - 1 - (n : ℤ)) / 8))).toNat + (((n : ℤ) + 1 - (1)) / 8 + 1 - max 1 (-(((1) - 1 - (n : ℤ)) / 8))).toNat =
    p18Wsite (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (n : ℤ) := by
  have h := p18_card3 'C' (p18polys 'C' (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (n : ℤ)) ((ball n).filter (fun v => v.1 = 'C'))
    (p18line 'C' 0 1 (max 1 (-(((1) - 1 - (n : ℤ)) / 8))) (((n : ℤ) + 1 - (1)) / 8))
    (p18line 'C' 0 (-1) (max 1 (-(((1) - 1 - (n : ℤ)) / 8))) (((n : ℤ) + 1 - (1)) / 8))
    (fun x y => p18row (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (n : ℤ) x y)
    (fun x y => (6*x + 2*y + 0 ≤ (n : ℤ) ∧ 6*x + -2*y + 0 ≤ (n : ℤ) ∧ -6*x + 2*y + 0 ≤ (n : ℤ) ∧ -6*x + -2*y + 0 ≤ (n : ℤ) ∧ 5*x + 5*y + 0 ≤ (n : ℤ) ∧ 5*x + -5*y + 0 ≤ (n : ℤ) ∧ -5*x + 5*y + 0 ≤ (n : ℤ) ∧ -5*x + -5*y + 0 ≤ (n : ℤ) ∧ 2*x + 8*y + 0 ≤ (n : ℤ) ∧ 2*x + -8*y + 0 ≤ (n : ℤ) ∧ -2*x + 8*y + 0 ≤ (n : ℤ) ∧ -2*x + -8*y + 0 ≤ (n : ℤ) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 1 ≤ (n : ℤ)) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 1 ≤ (n : ℤ))))
    (fun x y => (max 1 (-(((1) - 1 - (n : ℤ)) / 8)) ≤ y ∧ y ≤ ((n : ℤ) + 1 - (1)) / 8 ∧ x = 0))
    (fun x y => (max 1 (-(((1) - 1 - (n : ℤ)) / 8)) ≤ -y ∧ -y ≤ ((n : ℤ) + 1 - (1)) / 8 ∧ x = 0))
    (fun c x y => p18polys_mem 'C' (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (n : ℤ) c x y)
    (fun c x y => by
      rw [Finset.mem_filter, p18_mem_ball]
      constructor
      · rintro ⟨h, hc⟩
        have hc1 : c = 'C' := hc
        subst hc1
        exact ⟨rfl, (p18B_C n x y).1 h⟩
      · rintro ⟨rfl, h⟩
        exact ⟨(p18B_C n x y).2 h, rfl⟩)
    (fun c x y => p18line_mem_vp 'C' _ _ c x y)
    (fun c x y => p18line_mem_vm 'C' _ _ c x y)
    (fun x y => by
      have h := p18_exc_C x y (n : ℤ) (by omega)
      rw [← p18_iff_C x y (n : ℤ)]
      exact h)
  rw [p18polys_card, p18line_card _ _ _ _ _ (by norm_num), p18line_card _ _ _ _ _ (by norm_num)] at h
  exact h

theorem p18_ee_C_0 (n : ℤ) (hn : 35 ≤ n) : ((((n + 1 - (1)) / 8 + 1 - max 1 (-(((1) - 1 - n) / 8))).toNat : ℕ) : ℤ) = p18e (1) n := by
  unfold p18e
  rw [Int.toNat_of_nonneg (by omega)]
  omega

theorem p18_ee_C_1 (n : ℤ) (hn : 35 ≤ n) : ((((n + 1 - (1)) / 8 + 1 - max 1 (-(((1) - 1 - n) / 8))).toNat : ℕ) : ℤ) = p18e (1) n := by
  unfold p18e
  rw [Int.toNat_of_nonneg (by omega)]
  omega

theorem p18_iff_D (x y n : ℤ) : (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 1 ≤ n) ↔ p18row (0) (-1) (-2) (-2) (-2) (-1) (1) (2) (2) (2) (1) (0) n x y := by
  simp only [p18row, p18R, p18F, p18Ya, p18Yh, le_min_iff]
  omega

theorem p18_nn_D (n y : ℤ) (hn : 35 ≤ n) (h1 : (p18Ya (0) (1) n) < y) (h2 : y ≤ (p18Yh (-1) (0) n)) :
    0 ≤ p18R (p18F (0) 2 n) (p18F (-1) 5 n) (p18F (-2) 2 n) (p18F (-2) 2 n) (p18F (-2) 5 n) (p18F (-1) 2 n) y + 1 + p18R (p18F (1) 2 n) (p18F (2) 5 n) (p18F (2) 2 n) (p18F (2) 2 n) (p18F (1) 5 n) (p18F (0) 2 n) y := by
  apply p18_nn_gen
  intro u v hu hv
  simp only [p18F, p18Ya, p18Yh] at h1 h2 hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem p18_chA_D (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (0) 2 n) (p18F (-1) 5 n) (p18F (-2) 2 n) (p18F (-2) 2 n) (p18F (-2) 5 n) (p18F (-1) 2 n) (p18Ya (0) (1) n) (p18Yh (-1) (0) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_chB_D (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (1) 2 n) (p18F (2) 5 n) (p18F (2) 2 n) (p18F (2) 2 n) (p18F (1) 5 n) (p18F (0) 2 n) (p18Ya (0) (1) n) (p18Yh (-1) (0) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_fib_D (n : ℕ) : ((ball n).filter (fun v => v.1 = 'D')).card = p18Wsite (0) (-1) (-2) (-2) (-2) (-1) (1) (2) (2) (2) (1) (0) (n : ℤ) := by
  rw [← p18polys_card 'D']
  congr 1
  ext ⟨c, x, y⟩
  rw [Finset.mem_filter, p18_mem_ball, p18polys_mem]
  constructor
  · rintro ⟨h, hc⟩
    have hc1 : c = 'D' := hc
    subst hc1
    exact ⟨rfl, (p18_iff_D x y n).1 ((p18B_D n x y).1 h)⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(p18B_D n x y).2 ((p18_iff_D x y n).2 h), rfl⟩

theorem p18_iff_E (x y n : ℤ) : (6*x + 2*y + 2 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + -2 ≤ n ∧ 5*x + 5*y + 1 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + -1 ≤ n ∧ 2*x + 8*y + 0 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 0 ≤ n) ↔ p18row (1) (2) (2) (2) (1) (0) (0) (-1) (-2) (-2) (-2) (-1) n x y := by
  simp only [p18row, p18R, p18F, p18Ya, p18Yh, le_min_iff]
  omega

theorem p18_nn_E (n y : ℤ) (hn : 35 ≤ n) (h1 : (p18Ya (1) (0) n) < y) (h2 : y ≤ (p18Yh (0) (-1) n)) :
    0 ≤ p18R (p18F (1) 2 n) (p18F (2) 5 n) (p18F (2) 2 n) (p18F (2) 2 n) (p18F (1) 5 n) (p18F (0) 2 n) y + 1 + p18R (p18F (0) 2 n) (p18F (-1) 5 n) (p18F (-2) 2 n) (p18F (-2) 2 n) (p18F (-2) 5 n) (p18F (-1) 2 n) y := by
  apply p18_nn_gen
  intro u v hu hv
  simp only [p18F, p18Ya, p18Yh] at h1 h2 hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem p18_chA_E (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (1) 2 n) (p18F (2) 5 n) (p18F (2) 2 n) (p18F (2) 2 n) (p18F (1) 5 n) (p18F (0) 2 n) (p18Ya (1) (0) n) (p18Yh (0) (-1) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_chB_E (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (0) 2 n) (p18F (-1) 5 n) (p18F (-2) 2 n) (p18F (-2) 2 n) (p18F (-2) 5 n) (p18F (-1) 2 n) (p18Ya (1) (0) n) (p18Yh (0) (-1) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_fib_E (n : ℕ) : ((ball n).filter (fun v => v.1 = 'E')).card = p18Wsite (1) (2) (2) (2) (1) (0) (0) (-1) (-2) (-2) (-2) (-1) (n : ℤ) := by
  rw [← p18polys_card 'E']
  congr 1
  ext ⟨c, x, y⟩
  rw [Finset.mem_filter, p18_mem_ball, p18polys_mem]
  constructor
  · rintro ⟨h, hc⟩
    have hc1 : c = 'E' := hc
    subst hc1
    exact ⟨rfl, (p18_iff_E x y n).1 ((p18B_E n x y).1 h)⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(p18B_E n x y).2 ((p18_iff_E x y n).2 h), rfl⟩

theorem p18_iff_F (x y n : ℤ) : (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -3 ≤ n ∧ -6*x + 2*y + 3 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + -2 ≤ n ∧ -5*x + 5*y + 2 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 0 ≤ n ∧ -2*x + 8*y + 0 ≤ n ∧ -2*x + -8*y + 2 ≤ n) ↔ p18row (0) (-2) (-3) (-3) (-3) (-2) (2) (3) (3) (3) (2) (0) n x y := by
  simp only [p18row, p18R, p18F, p18Ya, p18Yh, le_min_iff]
  omega

theorem p18_nn_F (n y : ℤ) (hn : 35 ≤ n) (h1 : (p18Ya (0) (2) n) < y) (h2 : y ≤ (p18Yh (-2) (0) n)) :
    0 ≤ p18R (p18F (0) 2 n) (p18F (-2) 5 n) (p18F (-3) 2 n) (p18F (-3) 2 n) (p18F (-3) 5 n) (p18F (-2) 2 n) y + 1 + p18R (p18F (2) 2 n) (p18F (3) 5 n) (p18F (3) 2 n) (p18F (3) 2 n) (p18F (2) 5 n) (p18F (0) 2 n) y := by
  apply p18_nn_gen
  intro u v hu hv
  simp only [p18F, p18Ya, p18Yh] at h1 h2 hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem p18_chA_F (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (0) 2 n) (p18F (-2) 5 n) (p18F (-3) 2 n) (p18F (-3) 2 n) (p18F (-3) 5 n) (p18F (-2) 2 n) (p18Ya (0) (2) n) (p18Yh (-2) (0) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_chB_F (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (2) 2 n) (p18F (3) 5 n) (p18F (3) 2 n) (p18F (3) 2 n) (p18F (2) 5 n) (p18F (0) 2 n) (p18Ya (0) (2) n) (p18Yh (-2) (0) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_fib_F (n : ℕ) : ((ball n).filter (fun v => v.1 = 'F')).card = p18Wsite (0) (-2) (-3) (-3) (-3) (-2) (2) (3) (3) (3) (2) (0) (n : ℤ) := by
  rw [← p18polys_card 'F']
  congr 1
  ext ⟨c, x, y⟩
  rw [Finset.mem_filter, p18_mem_ball, p18polys_mem]
  constructor
  · rintro ⟨h, hc⟩
    have hc1 : c = 'F' := hc
    subst hc1
    exact ⟨rfl, (p18_iff_F x y n).1 ((p18B_F n x y).1 h)⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(p18B_F n x y).2 ((p18_iff_F x y n).2 h), rfl⟩

theorem p18_iff_G (x y n : ℤ) : (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 1 ≤ n) ↔ p18row (1) (1) (0) (0) (-1) (-1) (1) (1) (0) (0) (-1) (-1) n x y := by
  simp only [p18row, p18R, p18F, p18Ya, p18Yh, le_min_iff]
  omega

theorem p18_nn_G (n y : ℤ) (hn : 35 ≤ n) (h1 : (p18Ya (1) (1) n) < y) (h2 : y ≤ (p18Yh (-1) (-1) n)) :
    0 ≤ p18R (p18F (1) 2 n) (p18F (1) 5 n) (p18F (0) 2 n) (p18F (0) 2 n) (p18F (-1) 5 n) (p18F (-1) 2 n) y + 1 + p18R (p18F (1) 2 n) (p18F (1) 5 n) (p18F (0) 2 n) (p18F (0) 2 n) (p18F (-1) 5 n) (p18F (-1) 2 n) y := by
  apply p18_nn_gen
  intro u v hu hv
  simp only [p18F, p18Ya, p18Yh] at h1 h2 hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem p18_chA_G (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (1) 2 n) (p18F (1) 5 n) (p18F (0) 2 n) (p18F (0) 2 n) (p18F (-1) 5 n) (p18F (-1) 2 n) (p18Ya (1) (1) n) (p18Yh (-1) (-1) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_chB_G (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (1) 2 n) (p18F (1) 5 n) (p18F (0) 2 n) (p18F (0) 2 n) (p18F (-1) 5 n) (p18F (-1) 2 n) (p18Ya (1) (1) n) (p18Yh (-1) (-1) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_exc_G (x y n : ℤ) (hn : 0 ≤ n) :
    ((6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 1 ≤ n) ↔ ((6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 1 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 0 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 2 ≤ n)) ∨ (max 1 (-(((0) - 1 - n) / 8)) ≤ y ∧ y ≤ (n + 1 - (0)) / 8 ∧ x = 0) ∨ (max 1 (-(((2) - 1 - n) / 8)) ≤ -y ∧ -y ≤ (n + 1 - (2)) / 8 ∧ x = 0))) ∧
    ¬((6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 1 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 0 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 2 ≤ n)) ∧ (max 1 (-(((0) - 1 - n) / 8)) ≤ y ∧ y ≤ (n + 1 - (0)) / 8 ∧ x = 0)) ∧
    ¬((6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 1 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 0 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 2 ≤ n)) ∧ (max 1 (-(((2) - 1 - n) / 8)) ≤ -y ∧ -y ≤ (n + 1 - (2)) / 8 ∧ x = 0)) ∧
    ¬((max 1 (-(((0) - 1 - n) / 8)) ≤ y ∧ y ≤ (n + 1 - (0)) / 8 ∧ x = 0) ∧ (max 1 (-(((2) - 1 - n) / 8)) ≤ -y ∧ -y ≤ (n + 1 - (2)) / 8 ∧ x = 0)) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

theorem p18_fib_G (n : ℕ) : ((ball n).filter (fun v => v.1 = 'G')).card + (((n : ℤ) + 1 - (0)) / 8 + 1 - max 1 (-(((0) - 1 - (n : ℤ)) / 8))).toNat + (((n : ℤ) + 1 - (2)) / 8 + 1 - max 1 (-(((2) - 1 - (n : ℤ)) / 8))).toNat =
    p18Wsite (1) (1) (0) (0) (-1) (-1) (1) (1) (0) (0) (-1) (-1) (n : ℤ) := by
  have h := p18_card3 'G' (p18polys 'G' (1) (1) (0) (0) (-1) (-1) (1) (1) (0) (0) (-1) (-1) (n : ℤ)) ((ball n).filter (fun v => v.1 = 'G'))
    (p18line 'G' 0 1 (max 1 (-(((0) - 1 - (n : ℤ)) / 8))) (((n : ℤ) + 1 - (0)) / 8))
    (p18line 'G' 0 (-1) (max 1 (-(((2) - 1 - (n : ℤ)) / 8))) (((n : ℤ) + 1 - (2)) / 8))
    (fun x y => p18row (1) (1) (0) (0) (-1) (-1) (1) (1) (0) (0) (-1) (-1) (n : ℤ) x y)
    (fun x y => (6*x + 2*y + 0 ≤ (n : ℤ) ∧ 6*x + -2*y + 0 ≤ (n : ℤ) ∧ -6*x + 2*y + 0 ≤ (n : ℤ) ∧ -6*x + -2*y + 0 ≤ (n : ℤ) ∧ 5*x + 5*y + -1 ≤ (n : ℤ) ∧ 5*x + -5*y + 1 ≤ (n : ℤ) ∧ -5*x + 5*y + -1 ≤ (n : ℤ) ∧ -5*x + -5*y + 1 ≤ (n : ℤ) ∧ 2*x + 8*y + -1 ≤ (n : ℤ) ∧ 2*x + -8*y + 1 ≤ (n : ℤ) ∧ -2*x + 8*y + -1 ≤ (n : ℤ) ∧ -2*x + -8*y + 1 ≤ (n : ℤ) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + 0 ≤ (n : ℤ)) ∧ (x ≠ 0 ∨ -1*y < 1 ∨ -8*y + 2 ≤ (n : ℤ))))
    (fun x y => (max 1 (-(((0) - 1 - (n : ℤ)) / 8)) ≤ y ∧ y ≤ ((n : ℤ) + 1 - (0)) / 8 ∧ x = 0))
    (fun x y => (max 1 (-(((2) - 1 - (n : ℤ)) / 8)) ≤ -y ∧ -y ≤ ((n : ℤ) + 1 - (2)) / 8 ∧ x = 0))
    (fun c x y => p18polys_mem 'G' (1) (1) (0) (0) (-1) (-1) (1) (1) (0) (0) (-1) (-1) (n : ℤ) c x y)
    (fun c x y => by
      rw [Finset.mem_filter, p18_mem_ball]
      constructor
      · rintro ⟨h, hc⟩
        have hc1 : c = 'G' := hc
        subst hc1
        exact ⟨rfl, (p18B_G n x y).1 h⟩
      · rintro ⟨rfl, h⟩
        exact ⟨(p18B_G n x y).2 h, rfl⟩)
    (fun c x y => p18line_mem_vp 'G' _ _ c x y)
    (fun c x y => p18line_mem_vm 'G' _ _ c x y)
    (fun x y => by
      have h := p18_exc_G x y (n : ℤ) (by omega)
      rw [← p18_iff_G x y (n : ℤ)]
      exact h)
  rw [p18polys_card, p18line_card _ _ _ _ _ (by norm_num), p18line_card _ _ _ _ _ (by norm_num)] at h
  exact h

theorem p18_ee_G_0 (n : ℤ) (hn : 35 ≤ n) : ((((n + 1 - (0)) / 8 + 1 - max 1 (-(((0) - 1 - n) / 8))).toNat : ℕ) : ℤ) = p18e (0) n := by
  unfold p18e
  rw [Int.toNat_of_nonneg (by omega)]
  omega

theorem p18_ee_G_1 (n : ℤ) (hn : 35 ≤ n) : ((((n + 1 - (2)) / 8 + 1 - max 1 (-(((2) - 1 - n) / 8))).toNat : ℕ) : ℤ) = p18e (2) n := by
  unfold p18e
  rw [Int.toNat_of_nonneg (by omega)]
  omega

theorem p18_iff_H (x y n : ℤ) : (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 2 ≤ n) ↔ p18row (1) (0) (-1) (-1) (-2) (-2) (2) (2) (1) (1) (0) (-1) n x y := by
  simp only [p18row, p18R, p18F, p18Ya, p18Yh, le_min_iff]
  omega

theorem p18_nn_H (n y : ℤ) (hn : 35 ≤ n) (h1 : (p18Ya (1) (2) n) < y) (h2 : y ≤ (p18Yh (-2) (-1) n)) :
    0 ≤ p18R (p18F (1) 2 n) (p18F (0) 5 n) (p18F (-1) 2 n) (p18F (-1) 2 n) (p18F (-2) 5 n) (p18F (-2) 2 n) y + 1 + p18R (p18F (2) 2 n) (p18F (2) 5 n) (p18F (1) 2 n) (p18F (1) 2 n) (p18F (0) 5 n) (p18F (-1) 2 n) y := by
  apply p18_nn_gen
  intro u v hu hv
  simp only [p18F, p18Ya, p18Yh] at h1 h2 hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem p18_chA_H (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (1) 2 n) (p18F (0) 5 n) (p18F (-1) 2 n) (p18F (-1) 2 n) (p18F (-2) 5 n) (p18F (-2) 2 n) (p18Ya (1) (2) n) (p18Yh (-2) (-1) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_chB_H (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (2) 2 n) (p18F (2) 5 n) (p18F (1) 2 n) (p18F (1) 2 n) (p18F (0) 5 n) (p18F (-1) 2 n) (p18Ya (1) (2) n) (p18Yh (-2) (-1) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_fib_H (n : ℕ) : ((ball n).filter (fun v => v.1 = 'H')).card = p18Wsite (1) (0) (-1) (-1) (-2) (-2) (2) (2) (1) (1) (0) (-1) (n : ℤ) := by
  rw [← p18polys_card 'H']
  congr 1
  ext ⟨c, x, y⟩
  rw [Finset.mem_filter, p18_mem_ball, p18polys_mem]
  constructor
  · rintro ⟨h, hc⟩
    have hc1 : c = 'H' := hc
    subst hc1
    exact ⟨rfl, (p18_iff_H x y n).1 ((p18B_H n x y).1 h)⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(p18B_H n x y).2 ((p18_iff_H x y n).2 h), rfl⟩

theorem p18_iff_I (x y n : ℤ) : (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + -1 ≤ n ∧ 2*x + -8*y + 2 ≤ n ∧ -2*x + 8*y + -2 ≤ n ∧ -2*x + -8*y + 1 ≤ n) ↔ p18row (2) (2) (1) (1) (0) (-1) (1) (0) (-1) (-1) (-2) (-2) n x y := by
  simp only [p18row, p18R, p18F, p18Ya, p18Yh, le_min_iff]
  omega

theorem p18_nn_I (n y : ℤ) (hn : 35 ≤ n) (h1 : (p18Ya (2) (1) n) < y) (h2 : y ≤ (p18Yh (-1) (-2) n)) :
    0 ≤ p18R (p18F (2) 2 n) (p18F (2) 5 n) (p18F (1) 2 n) (p18F (1) 2 n) (p18F (0) 5 n) (p18F (-1) 2 n) y + 1 + p18R (p18F (1) 2 n) (p18F (0) 5 n) (p18F (-1) 2 n) (p18F (-1) 2 n) (p18F (-2) 5 n) (p18F (-2) 2 n) y := by
  apply p18_nn_gen
  intro u v hu hv
  simp only [p18F, p18Ya, p18Yh] at h1 h2 hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem p18_chA_I (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (2) 2 n) (p18F (2) 5 n) (p18F (1) 2 n) (p18F (1) 2 n) (p18F (0) 5 n) (p18F (-1) 2 n) (p18Ya (2) (1) n) (p18Yh (-1) (-2) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_chB_I (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (1) 2 n) (p18F (0) 5 n) (p18F (-1) 2 n) (p18F (-1) 2 n) (p18F (-2) 5 n) (p18F (-2) 2 n) (p18Ya (2) (1) n) (p18Yh (-1) (-2) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_fib_I (n : ℕ) : ((ball n).filter (fun v => v.1 = 'I')).card = p18Wsite (2) (2) (1) (1) (0) (-1) (1) (0) (-1) (-1) (-2) (-2) (n : ℤ) := by
  rw [← p18polys_card 'I']
  congr 1
  ext ⟨c, x, y⟩
  rw [Finset.mem_filter, p18_mem_ball, p18polys_mem]
  constructor
  · rintro ⟨h, hc⟩
    have hc1 : c = 'I' := hc
    subst hc1
    exact ⟨rfl, (p18_iff_I x y n).1 ((p18B_I n x y).1 h)⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(p18B_I n x y).2 ((p18_iff_I x y n).2 h), rfl⟩

theorem p18_iff_J (x y n : ℤ) : (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -3 ≤ n ∧ -6*x + 2*y + 3 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + -1 ≤ n ∧ -5*x + 5*y + 1 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 1 ≤ n ∧ -2*x + 8*y + -1 ≤ n ∧ -2*x + -8*y + 3 ≤ n) ↔ p18row (1) (-1) (-3) (-3) (-4) (-3) (3) (4) (3) (3) (1) (-1) n x y := by
  simp only [p18row, p18R, p18F, p18Ya, p18Yh, le_min_iff]
  omega

theorem p18_nn_J (n y : ℤ) (hn : 35 ≤ n) (h1 : (p18Ya (1) (3) n) < y) (h2 : y ≤ (p18Yh (-3) (-1) n)) :
    0 ≤ p18R (p18F (1) 2 n) (p18F (-1) 5 n) (p18F (-3) 2 n) (p18F (-3) 2 n) (p18F (-4) 5 n) (p18F (-3) 2 n) y + 1 + p18R (p18F (3) 2 n) (p18F (4) 5 n) (p18F (3) 2 n) (p18F (3) 2 n) (p18F (1) 5 n) (p18F (-1) 2 n) y := by
  apply p18_nn_gen
  intro u v hu hv
  simp only [p18F, p18Ya, p18Yh] at h1 h2 hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem p18_chA_J (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (1) 2 n) (p18F (-1) 5 n) (p18F (-3) 2 n) (p18F (-3) 2 n) (p18F (-4) 5 n) (p18F (-3) 2 n) (p18Ya (1) (3) n) (p18Yh (-3) (-1) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_chB_J (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (3) 2 n) (p18F (4) 5 n) (p18F (3) 2 n) (p18F (3) 2 n) (p18F (1) 5 n) (p18F (-1) 2 n) (p18Ya (1) (3) n) (p18Yh (-3) (-1) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_fib_J (n : ℕ) : ((ball n).filter (fun v => v.1 = 'J')).card = p18Wsite (1) (-1) (-3) (-3) (-4) (-3) (3) (4) (3) (3) (1) (-1) (n : ℤ) := by
  rw [← p18polys_card 'J']
  congr 1
  ext ⟨c, x, y⟩
  rw [Finset.mem_filter, p18_mem_ball, p18polys_mem]
  constructor
  · rintro ⟨h, hc⟩
    have hc1 : c = 'J' := hc
    subst hc1
    exact ⟨rfl, (p18_iff_J x y n).1 ((p18B_J n x y).1 h)⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(p18B_J n x y).2 ((p18_iff_J x y n).2 h), rfl⟩

theorem p18_iff_K (x y n : ℤ) : (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 2 ≤ n ∧ -2*x + 8*y + -2 ≤ n ∧ -2*x + -8*y + 3 ≤ n) ↔ p18row (2) (0) (-2) (-2) (-3) (-3) (3) (3) (2) (2) (0) (-2) n x y := by
  simp only [p18row, p18R, p18F, p18Ya, p18Yh, le_min_iff]
  omega

theorem p18_nn_K (n y : ℤ) (hn : 35 ≤ n) (h1 : (p18Ya (2) (3) n) < y) (h2 : y ≤ (p18Yh (-3) (-2) n)) :
    0 ≤ p18R (p18F (2) 2 n) (p18F (0) 5 n) (p18F (-2) 2 n) (p18F (-2) 2 n) (p18F (-3) 5 n) (p18F (-3) 2 n) y + 1 + p18R (p18F (3) 2 n) (p18F (3) 5 n) (p18F (2) 2 n) (p18F (2) 2 n) (p18F (0) 5 n) (p18F (-2) 2 n) y := by
  apply p18_nn_gen
  intro u v hu hv
  simp only [p18F, p18Ya, p18Yh] at h1 h2 hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem p18_chA_K (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (2) 2 n) (p18F (0) 5 n) (p18F (-2) 2 n) (p18F (-2) 2 n) (p18F (-3) 5 n) (p18F (-3) 2 n) (p18Ya (2) (3) n) (p18Yh (-3) (-2) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_chB_K (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (3) 2 n) (p18F (3) 5 n) (p18F (2) 2 n) (p18F (2) 2 n) (p18F (0) 5 n) (p18F (-2) 2 n) (p18Ya (2) (3) n) (p18Yh (-3) (-2) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_fib_K (n : ℕ) : ((ball n).filter (fun v => v.1 = 'K')).card = p18Wsite (2) (0) (-2) (-2) (-3) (-3) (3) (3) (2) (2) (0) (-2) (n : ℤ) := by
  rw [← p18polys_card 'K']
  congr 1
  ext ⟨c, x, y⟩
  rw [Finset.mem_filter, p18_mem_ball, p18polys_mem]
  constructor
  · rintro ⟨h, hc⟩
    have hc1 : c = 'K' := hc
    subst hc1
    exact ⟨rfl, (p18_iff_K x y n).1 ((p18B_K n x y).1 h)⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(p18B_K n x y).2 ((p18_iff_K x y n).2 h), rfl⟩

theorem p18_iff_L (x y n : ℤ) : (6*x + 2*y + 2 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + -2 ≤ n ∧ 5*x + 5*y + 0 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 0 ≤ n ∧ 2*x + 8*y + -2 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 2 ≤ n) ↔ p18row (3) (3) (2) (2) (0) (-2) (2) (0) (-2) (-2) (-3) (-3) n x y := by
  simp only [p18row, p18R, p18F, p18Ya, p18Yh, le_min_iff]
  omega

theorem p18_nn_L (n y : ℤ) (hn : 35 ≤ n) (h1 : (p18Ya (3) (2) n) < y) (h2 : y ≤ (p18Yh (-2) (-3) n)) :
    0 ≤ p18R (p18F (3) 2 n) (p18F (3) 5 n) (p18F (2) 2 n) (p18F (2) 2 n) (p18F (0) 5 n) (p18F (-2) 2 n) y + 1 + p18R (p18F (2) 2 n) (p18F (0) 5 n) (p18F (-2) 2 n) (p18F (-2) 2 n) (p18F (-3) 5 n) (p18F (-3) 2 n) y := by
  apply p18_nn_gen
  intro u v hu hv
  simp only [p18F, p18Ya, p18Yh] at h1 h2 hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem p18_chA_L (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (3) 2 n) (p18F (3) 5 n) (p18F (2) 2 n) (p18F (2) 2 n) (p18F (0) 5 n) (p18F (-2) 2 n) (p18Ya (3) (2) n) (p18Yh (-2) (-3) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_chB_L (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (2) 2 n) (p18F (0) 5 n) (p18F (-2) 2 n) (p18F (-2) 2 n) (p18F (-3) 5 n) (p18F (-3) 2 n) (p18Ya (3) (2) n) (p18Yh (-2) (-3) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_fib_L (n : ℕ) : ((ball n).filter (fun v => v.1 = 'L')).card = p18Wsite (3) (3) (2) (2) (0) (-2) (2) (0) (-2) (-2) (-3) (-3) (n : ℤ) := by
  rw [← p18polys_card 'L']
  congr 1
  ext ⟨c, x, y⟩
  rw [Finset.mem_filter, p18_mem_ball, p18polys_mem]
  constructor
  · rintro ⟨h, hc⟩
    have hc1 : c = 'L' := hc
    subst hc1
    exact ⟨rfl, (p18_iff_L x y n).1 ((p18B_L n x y).1 h)⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(p18B_L n x y).2 ((p18_iff_L x y n).2 h), rfl⟩

theorem p18_iff_M (x y n : ℤ) : (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -4 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 4 ≤ n) ↔ p18row (3) (1) (-1) (-3) (-4) (-4) (4) (4) (3) (1) (-1) (-3) n x y := by
  simp only [p18row, p18R, p18F, p18Ya, p18Yh, le_min_iff]
  omega

theorem p18_nn_M (n y : ℤ) (hn : 35 ≤ n) (h1 : (p18Ya (3) (4) n) < y) (h2 : y ≤ (p18Yh (-4) (-3) n)) :
    0 ≤ p18R (p18F (3) 2 n) (p18F (1) 5 n) (p18F (-1) 2 n) (p18F (-3) 2 n) (p18F (-4) 5 n) (p18F (-4) 2 n) y + 1 + p18R (p18F (4) 2 n) (p18F (4) 5 n) (p18F (3) 2 n) (p18F (1) 2 n) (p18F (-1) 5 n) (p18F (-3) 2 n) y := by
  apply p18_nn_gen
  intro u v hu hv
  simp only [p18F, p18Ya, p18Yh] at h1 h2 hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem p18_chA_M (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (3) 2 n) (p18F (1) 5 n) (p18F (-1) 2 n) (p18F (-3) 2 n) (p18F (-4) 5 n) (p18F (-4) 2 n) (p18Ya (3) (4) n) (p18Yh (-4) (-3) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_chB_M (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (4) 2 n) (p18F (4) 5 n) (p18F (3) 2 n) (p18F (1) 2 n) (p18F (-1) 5 n) (p18F (-3) 2 n) (p18Ya (3) (4) n) (p18Yh (-4) (-3) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_fib_M (n : ℕ) : ((ball n).filter (fun v => v.1 = 'M')).card = p18Wsite (3) (1) (-1) (-3) (-4) (-4) (4) (4) (3) (1) (-1) (-3) (n : ℤ) := by
  rw [← p18polys_card 'M']
  congr 1
  ext ⟨c, x, y⟩
  rw [Finset.mem_filter, p18_mem_ball, p18polys_mem]
  constructor
  · rintro ⟨h, hc⟩
    have hc1 : c = 'M' := hc
    subst hc1
    exact ⟨rfl, (p18_iff_M x y n).1 ((p18B_M n x y).1 h)⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(p18B_M n x y).2 ((p18_iff_M x y n).2 h), rfl⟩

theorem p18_iff_N (x y n : ℤ) : (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 3 ≤ n ∧ -6*x + 2*y + -3 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + -1 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 1 ≤ n ∧ 2*x + 8*y + -3 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 3 ≤ n) ↔ p18row (4) (4) (3) (1) (-1) (-3) (3) (1) (-1) (-3) (-4) (-4) n x y := by
  simp only [p18row, p18R, p18F, p18Ya, p18Yh, le_min_iff]
  omega

theorem p18_nn_N (n y : ℤ) (hn : 35 ≤ n) (h1 : (p18Ya (4) (3) n) < y) (h2 : y ≤ (p18Yh (-3) (-4) n)) :
    0 ≤ p18R (p18F (4) 2 n) (p18F (4) 5 n) (p18F (3) 2 n) (p18F (1) 2 n) (p18F (-1) 5 n) (p18F (-3) 2 n) y + 1 + p18R (p18F (3) 2 n) (p18F (1) 5 n) (p18F (-1) 2 n) (p18F (-3) 2 n) (p18F (-4) 5 n) (p18F (-4) 2 n) y := by
  apply p18_nn_gen
  intro u v hu hv
  simp only [p18F, p18Ya, p18Yh] at h1 h2 hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem p18_chA_N (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (4) 2 n) (p18F (4) 5 n) (p18F (3) 2 n) (p18F (1) 2 n) (p18F (-1) 5 n) (p18F (-3) 2 n) (p18Ya (4) (3) n) (p18Yh (-3) (-4) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_chB_N (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (3) 2 n) (p18F (1) 5 n) (p18F (-1) 2 n) (p18F (-3) 2 n) (p18F (-4) 5 n) (p18F (-4) 2 n) (p18Ya (4) (3) n) (p18Yh (-3) (-4) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_fib_N (n : ℕ) : ((ball n).filter (fun v => v.1 = 'N')).card = p18Wsite (4) (4) (3) (1) (-1) (-3) (3) (1) (-1) (-3) (-4) (-4) (n : ℤ) := by
  rw [← p18polys_card 'N']
  congr 1
  ext ⟨c, x, y⟩
  rw [Finset.mem_filter, p18_mem_ball, p18polys_mem]
  constructor
  · rintro ⟨h, hc⟩
    have hc1 : c = 'N' := hc
    subst hc1
    exact ⟨rfl, (p18_iff_N x y n).1 ((p18B_N n x y).1 h)⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(p18B_N n x y).2 ((p18_iff_N x y n).2 h), rfl⟩

theorem p18_iff_O (x y n : ℤ) : (6*x + 2*y + -4 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 4 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 0 ≤ n ∧ -5*x + 5*y + 0 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 3 ≤ n ∧ -2*x + 8*y + -3 ≤ n ∧ -2*x + -8*y + 5 ≤ n) ↔ p18row (3) (0) (-2) (-4) (-5) (-5) (5) (5) (4) (2) (0) (-3) n x y := by
  simp only [p18row, p18R, p18F, p18Ya, p18Yh, le_min_iff]
  omega

theorem p18_nn_O (n y : ℤ) (hn : 35 ≤ n) (h1 : (p18Ya (3) (5) n) < y) (h2 : y ≤ (p18Yh (-5) (-3) n)) :
    0 ≤ p18R (p18F (3) 2 n) (p18F (0) 5 n) (p18F (-2) 2 n) (p18F (-4) 2 n) (p18F (-5) 5 n) (p18F (-5) 2 n) y + 1 + p18R (p18F (5) 2 n) (p18F (5) 5 n) (p18F (4) 2 n) (p18F (2) 2 n) (p18F (0) 5 n) (p18F (-3) 2 n) y := by
  apply p18_nn_gen
  intro u v hu hv
  simp only [p18F, p18Ya, p18Yh] at h1 h2 hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem p18_chA_O (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (3) 2 n) (p18F (0) 5 n) (p18F (-2) 2 n) (p18F (-4) 2 n) (p18F (-5) 5 n) (p18F (-5) 2 n) (p18Ya (3) (5) n) (p18Yh (-5) (-3) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_chB_O (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (5) 2 n) (p18F (5) 5 n) (p18F (4) 2 n) (p18F (2) 2 n) (p18F (0) 5 n) (p18F (-3) 2 n) (p18Ya (3) (5) n) (p18Yh (-5) (-3) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_fib_O (n : ℕ) : ((ball n).filter (fun v => v.1 = 'O')).card = p18Wsite (3) (0) (-2) (-4) (-5) (-5) (5) (5) (4) (2) (0) (-3) (n : ℤ) := by
  rw [← p18polys_card 'O']
  congr 1
  ext ⟨c, x, y⟩
  rw [Finset.mem_filter, p18_mem_ball, p18polys_mem]
  constructor
  · rintro ⟨h, hc⟩
    have hc1 : c = 'O' := hc
    subst hc1
    exact ⟨rfl, (p18_iff_O x y n).1 ((p18B_O n x y).1 h)⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(p18B_O n x y).2 ((p18_iff_O x y n).2 h), rfl⟩

theorem p18_iff_P (x y n : ℤ) : (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 5 ≤ n) ↔ p18row (4) (2) (0) (-2) (-4) (-5) (5) (4) (2) (0) (-2) (-4) n x y := by
  simp only [p18row, p18R, p18F, p18Ya, p18Yh, le_min_iff]
  omega

theorem p18_nn_P (n y : ℤ) (hn : 35 ≤ n) (h1 : (p18Ya (4) (5) n) < y) (h2 : y ≤ (p18Yh (-5) (-4) n)) :
    0 ≤ p18R (p18F (4) 2 n) (p18F (2) 5 n) (p18F (0) 2 n) (p18F (-2) 2 n) (p18F (-4) 5 n) (p18F (-5) 2 n) y + 1 + p18R (p18F (5) 2 n) (p18F (4) 5 n) (p18F (2) 2 n) (p18F (0) 2 n) (p18F (-2) 5 n) (p18F (-4) 2 n) y := by
  apply p18_nn_gen
  intro u v hu hv
  simp only [p18F, p18Ya, p18Yh] at h1 h2 hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem p18_chA_P (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (4) 2 n) (p18F (2) 5 n) (p18F (0) 2 n) (p18F (-2) 2 n) (p18F (-4) 5 n) (p18F (-5) 2 n) (p18Ya (4) (5) n) (p18Yh (-5) (-4) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_chB_P (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (5) 2 n) (p18F (4) 5 n) (p18F (2) 2 n) (p18F (0) 2 n) (p18F (-2) 5 n) (p18F (-4) 2 n) (p18Ya (4) (5) n) (p18Yh (-5) (-4) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_fib_P (n : ℕ) : ((ball n).filter (fun v => v.1 = 'P')).card = p18Wsite (4) (2) (0) (-2) (-4) (-5) (5) (4) (2) (0) (-2) (-4) (n : ℤ) := by
  rw [← p18polys_card 'P']
  congr 1
  ext ⟨c, x, y⟩
  rw [Finset.mem_filter, p18_mem_ball, p18polys_mem]
  constructor
  · rintro ⟨h, hc⟩
    have hc1 : c = 'P' := hc
    subst hc1
    exact ⟨rfl, (p18_iff_P x y n).1 ((p18B_P n x y).1 h)⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(p18B_P n x y).2 ((p18_iff_P x y n).2 h), rfl⟩

theorem p18_iff_Q (x y n : ℤ) : (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -4 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 4 ≤ n) ↔ p18row (5) (4) (2) (0) (-2) (-4) (4) (2) (0) (-2) (-4) (-5) n x y := by
  simp only [p18row, p18R, p18F, p18Ya, p18Yh, le_min_iff]
  omega

theorem p18_nn_Q (n y : ℤ) (hn : 35 ≤ n) (h1 : (p18Ya (5) (4) n) < y) (h2 : y ≤ (p18Yh (-4) (-5) n)) :
    0 ≤ p18R (p18F (5) 2 n) (p18F (4) 5 n) (p18F (2) 2 n) (p18F (0) 2 n) (p18F (-2) 5 n) (p18F (-4) 2 n) y + 1 + p18R (p18F (4) 2 n) (p18F (2) 5 n) (p18F (0) 2 n) (p18F (-2) 2 n) (p18F (-4) 5 n) (p18F (-5) 2 n) y := by
  apply p18_nn_gen
  intro u v hu hv
  simp only [p18F, p18Ya, p18Yh] at h1 h2 hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem p18_chA_Q (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (5) 2 n) (p18F (4) 5 n) (p18F (2) 2 n) (p18F (0) 2 n) (p18F (-2) 5 n) (p18F (-4) 2 n) (p18Ya (5) (4) n) (p18Yh (-4) (-5) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_chB_Q (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (4) 2 n) (p18F (2) 5 n) (p18F (0) 2 n) (p18F (-2) 2 n) (p18F (-4) 5 n) (p18F (-5) 2 n) (p18Ya (5) (4) n) (p18Yh (-4) (-5) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_fib_Q (n : ℕ) : ((ball n).filter (fun v => v.1 = 'Q')).card = p18Wsite (5) (4) (2) (0) (-2) (-4) (4) (2) (0) (-2) (-4) (-5) (n : ℤ) := by
  rw [← p18polys_card 'Q']
  congr 1
  ext ⟨c, x, y⟩
  rw [Finset.mem_filter, p18_mem_ball, p18polys_mem]
  constructor
  · rintro ⟨h, hc⟩
    have hc1 : c = 'Q' := hc
    subst hc1
    exact ⟨rfl, (p18_iff_Q x y n).1 ((p18B_Q n x y).1 h)⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(p18B_Q n x y).2 ((p18_iff_Q x y n).2 h), rfl⟩

theorem p18_iff_S (x y n : ℤ) : (6*x + 2*y + -4 ≤ n ∧ 6*x + -2*y + -2 ≤ n ∧ -6*x + 2*y + 2 ≤ n ∧ -6*x + -2*y + 4 ≤ n ∧ 5*x + 5*y + -6 ≤ n ∧ 5*x + -5*y + 1 ≤ n ∧ -5*x + 5*y + -1 ≤ n ∧ -5*x + -5*y + 6 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 4 ≤ n ∧ -2*x + 8*y + -4 ≤ n ∧ -2*x + -8*y + 6 ≤ n) ↔ p18row (4) (1) (-2) (-4) (-6) (-6) (6) (6) (4) (2) (-1) (-4) n x y := by
  simp only [p18row, p18R, p18F, p18Ya, p18Yh, le_min_iff]
  omega

theorem p18_nn_S (n y : ℤ) (hn : 35 ≤ n) (h1 : (p18Ya (4) (6) n) < y) (h2 : y ≤ (p18Yh (-6) (-4) n)) :
    0 ≤ p18R (p18F (4) 2 n) (p18F (1) 5 n) (p18F (-2) 2 n) (p18F (-4) 2 n) (p18F (-6) 5 n) (p18F (-6) 2 n) y + 1 + p18R (p18F (6) 2 n) (p18F (6) 5 n) (p18F (4) 2 n) (p18F (2) 2 n) (p18F (-1) 5 n) (p18F (-4) 2 n) y := by
  apply p18_nn_gen
  intro u v hu hv
  simp only [p18F, p18Ya, p18Yh] at h1 h2 hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem p18_chA_S (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (4) 2 n) (p18F (1) 5 n) (p18F (-2) 2 n) (p18F (-4) 2 n) (p18F (-6) 5 n) (p18F (-6) 2 n) (p18Ya (4) (6) n) (p18Yh (-6) (-4) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_chB_S (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (6) 2 n) (p18F (6) 5 n) (p18F (4) 2 n) (p18F (2) 2 n) (p18F (-1) 5 n) (p18F (-4) 2 n) (p18Ya (4) (6) n) (p18Yh (-6) (-4) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_fib_S (n : ℕ) : ((ball n).filter (fun v => v.1 = 'S')).card = p18Wsite (4) (1) (-2) (-4) (-6) (-6) (6) (6) (4) (2) (-1) (-4) (n : ℤ) := by
  rw [← p18polys_card 'S']
  congr 1
  ext ⟨c, x, y⟩
  rw [Finset.mem_filter, p18_mem_ball, p18polys_mem]
  constructor
  · rintro ⟨h, hc⟩
    have hc1 : c = 'S' := hc
    subst hc1
    exact ⟨rfl, (p18_iff_S x y n).1 ((p18B_S n x y).1 h)⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(p18B_S n x y).2 ((p18_iff_S x y n).2 h), rfl⟩

theorem p18_iff_T (x y n : ℤ) : (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 5 ≤ n) ↔ p18row (5) (3) (1) (-1) (-3) (-5) (5) (3) (1) (-1) (-3) (-5) n x y := by
  simp only [p18row, p18R, p18F, p18Ya, p18Yh, le_min_iff]
  omega

theorem p18_nn_T (n y : ℤ) (hn : 35 ≤ n) (h1 : (p18Ya (5) (5) n) < y) (h2 : y ≤ (p18Yh (-5) (-5) n)) :
    0 ≤ p18R (p18F (5) 2 n) (p18F (3) 5 n) (p18F (1) 2 n) (p18F (-1) 2 n) (p18F (-3) 5 n) (p18F (-5) 2 n) y + 1 + p18R (p18F (5) 2 n) (p18F (3) 5 n) (p18F (1) 2 n) (p18F (-1) 2 n) (p18F (-3) 5 n) (p18F (-5) 2 n) y := by
  apply p18_nn_gen
  intro u v hu hv
  simp only [p18F, p18Ya, p18Yh] at h1 h2 hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem p18_chA_T (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (5) 2 n) (p18F (3) 5 n) (p18F (1) 2 n) (p18F (-1) 2 n) (p18F (-3) 5 n) (p18F (-5) 2 n) (p18Ya (5) (5) n) (p18Yh (-5) (-5) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_chB_T (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (5) 2 n) (p18F (3) 5 n) (p18F (1) 2 n) (p18F (-1) 2 n) (p18F (-3) 5 n) (p18F (-5) 2 n) (p18Ya (5) (5) n) (p18Yh (-5) (-5) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_exc_T (x y n : ℤ) (hn : 0 ≤ n) :
    ((6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 5 ≤ n) ↔ ((6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 5 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -4 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 6 ≤ n)) ∨ (max 1 (-(((-4) - 1 - n) / 8)) ≤ y ∧ y ≤ (n + 1 - (-4)) / 8 ∧ x = 0) ∨ (max 0 (-(((6) - 1 - n) / 8)) ≤ -y ∧ -y ≤ (n + 1 - (6)) / 8 ∧ x = 0))) ∧
    ¬((6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 5 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -4 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 6 ≤ n)) ∧ (max 1 (-(((-4) - 1 - n) / 8)) ≤ y ∧ y ≤ (n + 1 - (-4)) / 8 ∧ x = 0)) ∧
    ¬((6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 5 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -4 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 6 ≤ n)) ∧ (max 0 (-(((6) - 1 - n) / 8)) ≤ -y ∧ -y ≤ (n + 1 - (6)) / 8 ∧ x = 0)) ∧
    ¬((max 1 (-(((-4) - 1 - n) / 8)) ≤ y ∧ y ≤ (n + 1 - (-4)) / 8 ∧ x = 0) ∧ (max 0 (-(((6) - 1 - n) / 8)) ≤ -y ∧ -y ≤ (n + 1 - (6)) / 8 ∧ x = 0)) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

theorem p18_fib_T (n : ℕ) : ((ball n).filter (fun v => v.1 = 'T')).card + (((n : ℤ) + 1 - (-4)) / 8 + 1 - max 1 (-(((-4) - 1 - (n : ℤ)) / 8))).toNat + (((n : ℤ) + 1 - (6)) / 8 + 1 - max 0 (-(((6) - 1 - (n : ℤ)) / 8))).toNat =
    p18Wsite (5) (3) (1) (-1) (-3) (-5) (5) (3) (1) (-1) (-3) (-5) (n : ℤ) := by
  have h := p18_card3 'T' (p18polys 'T' (5) (3) (1) (-1) (-3) (-5) (5) (3) (1) (-1) (-3) (-5) (n : ℤ)) ((ball n).filter (fun v => v.1 = 'T'))
    (p18line 'T' 0 1 (max 1 (-(((-4) - 1 - (n : ℤ)) / 8))) (((n : ℤ) + 1 - (-4)) / 8))
    (p18line 'T' 0 (-1) (max 0 (-(((6) - 1 - (n : ℤ)) / 8))) (((n : ℤ) + 1 - (6)) / 8))
    (fun x y => p18row (5) (3) (1) (-1) (-3) (-5) (5) (3) (1) (-1) (-3) (-5) (n : ℤ) x y)
    (fun x y => (6*x + 2*y + -1 ≤ (n : ℤ) ∧ 6*x + -2*y + 1 ≤ (n : ℤ) ∧ -6*x + 2*y + -1 ≤ (n : ℤ) ∧ -6*x + -2*y + 1 ≤ (n : ℤ) ∧ 5*x + 5*y + -3 ≤ (n : ℤ) ∧ 5*x + -5*y + 3 ≤ (n : ℤ) ∧ -5*x + 5*y + -3 ≤ (n : ℤ) ∧ -5*x + -5*y + 3 ≤ (n : ℤ) ∧ 2*x + 8*y + -5 ≤ (n : ℤ) ∧ 2*x + -8*y + 5 ≤ (n : ℤ) ∧ -2*x + 8*y + -5 ≤ (n : ℤ) ∧ -2*x + -8*y + 5 ≤ (n : ℤ) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -4 ≤ (n : ℤ)) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 6 ≤ (n : ℤ))))
    (fun x y => (max 1 (-(((-4) - 1 - (n : ℤ)) / 8)) ≤ y ∧ y ≤ ((n : ℤ) + 1 - (-4)) / 8 ∧ x = 0))
    (fun x y => (max 0 (-(((6) - 1 - (n : ℤ)) / 8)) ≤ -y ∧ -y ≤ ((n : ℤ) + 1 - (6)) / 8 ∧ x = 0))
    (fun c x y => p18polys_mem 'T' (5) (3) (1) (-1) (-3) (-5) (5) (3) (1) (-1) (-3) (-5) (n : ℤ) c x y)
    (fun c x y => by
      rw [Finset.mem_filter, p18_mem_ball]
      constructor
      · rintro ⟨h, hc⟩
        have hc1 : c = 'T' := hc
        subst hc1
        exact ⟨rfl, (p18B_T n x y).1 h⟩
      · rintro ⟨rfl, h⟩
        exact ⟨(p18B_T n x y).2 h, rfl⟩)
    (fun c x y => p18line_mem_vp 'T' _ _ c x y)
    (fun c x y => p18line_mem_vm 'T' _ _ c x y)
    (fun x y => by
      have h := p18_exc_T x y (n : ℤ) (by omega)
      rw [← p18_iff_T x y (n : ℤ)]
      exact h)
  rw [p18polys_card, p18line_card _ _ _ _ _ (by norm_num), p18line_card _ _ _ _ _ (by norm_num)] at h
  exact h

theorem p18_ee_T_0 (n : ℤ) (hn : 35 ≤ n) : ((((n + 1 - (-4)) / 8 + 1 - max 1 (-(((-4) - 1 - n) / 8))).toNat : ℕ) : ℤ) = p18e (-4) n := by
  unfold p18e
  rw [Int.toNat_of_nonneg (by omega)]
  omega

theorem p18_ee_T_1 (n : ℤ) (hn : 35 ≤ n) : ((((n + 1 - (6)) / 8 + 1 - max 0 (-(((6) - 1 - n) / 8))).toNat : ℕ) : ℤ) = p18e (6) n := by
  unfold p18e
  rw [Int.toNat_of_nonneg (by omega)]
  omega

theorem p18_iff_U (x y n : ℤ) : (6*x + 2*y + -3 ≤ n ∧ 6*x + -2*y + -1 ≤ n ∧ -6*x + 2*y + 1 ≤ n ∧ -6*x + -2*y + 3 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 2 ≤ n ∧ -5*x + 5*y + -2 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 5 ≤ n ∧ -2*x + 8*y + -5 ≤ n ∧ -2*x + -8*y + 6 ≤ n) ↔ p18row (5) (2) (-1) (-3) (-5) (-6) (6) (5) (3) (1) (-2) (-5) n x y := by
  simp only [p18row, p18R, p18F, p18Ya, p18Yh, le_min_iff]
  omega

theorem p18_nn_U (n y : ℤ) (hn : 35 ≤ n) (h1 : (p18Ya (5) (6) n) < y) (h2 : y ≤ (p18Yh (-6) (-5) n)) :
    0 ≤ p18R (p18F (5) 2 n) (p18F (2) 5 n) (p18F (-1) 2 n) (p18F (-3) 2 n) (p18F (-5) 5 n) (p18F (-6) 2 n) y + 1 + p18R (p18F (6) 2 n) (p18F (5) 5 n) (p18F (3) 2 n) (p18F (1) 2 n) (p18F (-2) 5 n) (p18F (-5) 2 n) y := by
  apply p18_nn_gen
  intro u v hu hv
  simp only [p18F, p18Ya, p18Yh] at h1 h2 hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem p18_chA_U (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (5) 2 n) (p18F (2) 5 n) (p18F (-1) 2 n) (p18F (-3) 2 n) (p18F (-5) 5 n) (p18F (-6) 2 n) (p18Ya (5) (6) n) (p18Yh (-6) (-5) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_chB_U (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (6) 2 n) (p18F (5) 5 n) (p18F (3) 2 n) (p18F (1) 2 n) (p18F (-2) 5 n) (p18F (-5) 2 n) (p18Ya (5) (6) n) (p18Yh (-6) (-5) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_fib_U (n : ℕ) : ((ball n).filter (fun v => v.1 = 'U')).card = p18Wsite (5) (2) (-1) (-3) (-5) (-6) (6) (5) (3) (1) (-2) (-5) (n : ℤ) := by
  rw [← p18polys_card 'U']
  congr 1
  ext ⟨c, x, y⟩
  rw [Finset.mem_filter, p18_mem_ball, p18polys_mem]
  constructor
  · rintro ⟨h, hc⟩
    have hc1 : c = 'U' := hc
    subst hc1
    exact ⟨rfl, (p18_iff_U x y n).1 ((p18B_U n x y).1 h)⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(p18B_U n x y).2 ((p18_iff_U x y n).2 h), rfl⟩

theorem p18_iff_V (x y n : ℤ) : (6*x + 2*y + 1 ≤ n ∧ 6*x + -2*y + 3 ≤ n ∧ -6*x + 2*y + -3 ≤ n ∧ -6*x + -2*y + -1 ≤ n ∧ 5*x + 5*y + -2 ≤ n ∧ 5*x + -5*y + 5 ≤ n ∧ -5*x + 5*y + -5 ≤ n ∧ -5*x + -5*y + 2 ≤ n ∧ 2*x + 8*y + -5 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 5 ≤ n) ↔ p18row (6) (5) (3) (1) (-2) (-5) (5) (2) (-1) (-3) (-5) (-6) n x y := by
  simp only [p18row, p18R, p18F, p18Ya, p18Yh, le_min_iff]
  omega

theorem p18_nn_V (n y : ℤ) (hn : 35 ≤ n) (h1 : (p18Ya (6) (5) n) < y) (h2 : y ≤ (p18Yh (-5) (-6) n)) :
    0 ≤ p18R (p18F (6) 2 n) (p18F (5) 5 n) (p18F (3) 2 n) (p18F (1) 2 n) (p18F (-2) 5 n) (p18F (-5) 2 n) y + 1 + p18R (p18F (5) 2 n) (p18F (2) 5 n) (p18F (-1) 2 n) (p18F (-3) 2 n) (p18F (-5) 5 n) (p18F (-6) 2 n) y := by
  apply p18_nn_gen
  intro u v hu hv
  simp only [p18F, p18Ya, p18Yh] at h1 h2 hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem p18_chA_V (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (6) 2 n) (p18F (5) 5 n) (p18F (3) 2 n) (p18F (1) 2 n) (p18F (-2) 5 n) (p18F (-5) 2 n) (p18Ya (6) (5) n) (p18Yh (-5) (-6) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_chB_V (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (5) 2 n) (p18F (2) 5 n) (p18F (-1) 2 n) (p18F (-3) 2 n) (p18F (-5) 5 n) (p18F (-6) 2 n) (p18Ya (6) (5) n) (p18Yh (-5) (-6) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_fib_V (n : ℕ) : ((ball n).filter (fun v => v.1 = 'V')).card = p18Wsite (6) (5) (3) (1) (-2) (-5) (5) (2) (-1) (-3) (-5) (-6) (n : ℤ) := by
  rw [← p18polys_card 'V']
  congr 1
  ext ⟨c, x, y⟩
  rw [Finset.mem_filter, p18_mem_ball, p18polys_mem]
  constructor
  · rintro ⟨h, hc⟩
    have hc1 : c = 'V' := hc
    subst hc1
    exact ⟨rfl, (p18_iff_V x y n).1 ((p18B_V n x y).1 h)⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(p18B_V n x y).2 ((p18_iff_V x y n).2 h), rfl⟩

theorem p18_iff_W (x y n : ℤ) : (6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 6 ≤ n) ↔ p18row (6) (4) (1) (-1) (-4) (-6) (6) (4) (1) (-1) (-4) (-6) n x y := by
  simp only [p18row, p18R, p18F, p18Ya, p18Yh, le_min_iff]
  omega

theorem p18_nn_W (n y : ℤ) (hn : 35 ≤ n) (h1 : (p18Ya (6) (6) n) < y) (h2 : y ≤ (p18Yh (-6) (-6) n)) :
    0 ≤ p18R (p18F (6) 2 n) (p18F (4) 5 n) (p18F (1) 2 n) (p18F (-1) 2 n) (p18F (-4) 5 n) (p18F (-6) 2 n) y + 1 + p18R (p18F (6) 2 n) (p18F (4) 5 n) (p18F (1) 2 n) (p18F (-1) 2 n) (p18F (-4) 5 n) (p18F (-6) 2 n) y := by
  apply p18_nn_gen
  intro u v hu hv
  simp only [p18F, p18Ya, p18Yh] at h1 h2 hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem p18_chA_W (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (6) 2 n) (p18F (4) 5 n) (p18F (1) 2 n) (p18F (-1) 2 n) (p18F (-4) 5 n) (p18F (-6) 2 n) (p18Ya (6) (6) n) (p18Yh (-6) (-6) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_chB_W (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (6) 2 n) (p18F (4) 5 n) (p18F (1) 2 n) (p18F (-1) 2 n) (p18F (-4) 5 n) (p18F (-6) 2 n) (p18Ya (6) (6) n) (p18Yh (-6) (-6) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_exc_W (x y n : ℤ) (hn : 0 ≤ n) :
    ((6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 6 ≤ n) ↔ ((6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 6 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ n)) ∨ (max 1 (-(((-5) - 1 - n) / 8)) ≤ y ∧ y ≤ (n + 1 - (-5)) / 8 ∧ x = 0) ∨ (max 0 (-(((7) - 1 - n) / 8)) ≤ -y ∧ -y ≤ (n + 1 - (7)) / 8 ∧ x = 0))) ∧
    ¬((6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 6 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ n)) ∧ (max 1 (-(((-5) - 1 - n) / 8)) ≤ y ∧ y ≤ (n + 1 - (-5)) / 8 ∧ x = 0)) ∧
    ¬((6*x + 2*y + -1 ≤ n ∧ 6*x + -2*y + 1 ≤ n ∧ -6*x + 2*y + -1 ≤ n ∧ -6*x + -2*y + 1 ≤ n ∧ 5*x + 5*y + -4 ≤ n ∧ 5*x + -5*y + 4 ≤ n ∧ -5*x + 5*y + -4 ≤ n ∧ -5*x + -5*y + 4 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 6 ≤ n ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ n) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ n)) ∧ (max 0 (-(((7) - 1 - n) / 8)) ≤ -y ∧ -y ≤ (n + 1 - (7)) / 8 ∧ x = 0)) ∧
    ¬((max 1 (-(((-5) - 1 - n) / 8)) ≤ y ∧ y ≤ (n + 1 - (-5)) / 8 ∧ x = 0) ∧ (max 0 (-(((7) - 1 - n) / 8)) ≤ -y ∧ -y ≤ (n + 1 - (7)) / 8 ∧ x = 0)) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

theorem p18_fib_W (n : ℕ) : ((ball n).filter (fun v => v.1 = 'W')).card + (((n : ℤ) + 1 - (-5)) / 8 + 1 - max 1 (-(((-5) - 1 - (n : ℤ)) / 8))).toNat + (((n : ℤ) + 1 - (7)) / 8 + 1 - max 0 (-(((7) - 1 - (n : ℤ)) / 8))).toNat =
    p18Wsite (6) (4) (1) (-1) (-4) (-6) (6) (4) (1) (-1) (-4) (-6) (n : ℤ) := by
  have h := p18_card3 'W' (p18polys 'W' (6) (4) (1) (-1) (-4) (-6) (6) (4) (1) (-1) (-4) (-6) (n : ℤ)) ((ball n).filter (fun v => v.1 = 'W'))
    (p18line 'W' 0 1 (max 1 (-(((-5) - 1 - (n : ℤ)) / 8))) (((n : ℤ) + 1 - (-5)) / 8))
    (p18line 'W' 0 (-1) (max 0 (-(((7) - 1 - (n : ℤ)) / 8))) (((n : ℤ) + 1 - (7)) / 8))
    (fun x y => p18row (6) (4) (1) (-1) (-4) (-6) (6) (4) (1) (-1) (-4) (-6) (n : ℤ) x y)
    (fun x y => (6*x + 2*y + -1 ≤ (n : ℤ) ∧ 6*x + -2*y + 1 ≤ (n : ℤ) ∧ -6*x + 2*y + -1 ≤ (n : ℤ) ∧ -6*x + -2*y + 1 ≤ (n : ℤ) ∧ 5*x + 5*y + -4 ≤ (n : ℤ) ∧ 5*x + -5*y + 4 ≤ (n : ℤ) ∧ -5*x + 5*y + -4 ≤ (n : ℤ) ∧ -5*x + -5*y + 4 ≤ (n : ℤ) ∧ 2*x + 8*y + -6 ≤ (n : ℤ) ∧ 2*x + -8*y + 6 ≤ (n : ℤ) ∧ -2*x + 8*y + -6 ≤ (n : ℤ) ∧ -2*x + -8*y + 6 ≤ (n : ℤ) ∧ (x ≠ 0 ∨ 1*y < 1 ∨ 8*y + -5 ≤ (n : ℤ)) ∧ (x ≠ 0 ∨ -1*y < 0 ∨ -8*y + 7 ≤ (n : ℤ))))
    (fun x y => (max 1 (-(((-5) - 1 - (n : ℤ)) / 8)) ≤ y ∧ y ≤ ((n : ℤ) + 1 - (-5)) / 8 ∧ x = 0))
    (fun x y => (max 0 (-(((7) - 1 - (n : ℤ)) / 8)) ≤ -y ∧ -y ≤ ((n : ℤ) + 1 - (7)) / 8 ∧ x = 0))
    (fun c x y => p18polys_mem 'W' (6) (4) (1) (-1) (-4) (-6) (6) (4) (1) (-1) (-4) (-6) (n : ℤ) c x y)
    (fun c x y => by
      rw [Finset.mem_filter, p18_mem_ball]
      constructor
      · rintro ⟨h, hc⟩
        have hc1 : c = 'W' := hc
        subst hc1
        exact ⟨rfl, (p18B_W n x y).1 h⟩
      · rintro ⟨rfl, h⟩
        exact ⟨(p18B_W n x y).2 h, rfl⟩)
    (fun c x y => p18line_mem_vp 'W' _ _ c x y)
    (fun c x y => p18line_mem_vm 'W' _ _ c x y)
    (fun x y => by
      have h := p18_exc_W x y (n : ℤ) (by omega)
      rw [← p18_iff_W x y (n : ℤ)]
      exact h)
  rw [p18polys_card, p18line_card _ _ _ _ _ (by norm_num), p18line_card _ _ _ _ _ (by norm_num)] at h
  exact h

theorem p18_ee_W_0 (n : ℤ) (hn : 35 ≤ n) : ((((n + 1 - (-5)) / 8 + 1 - max 1 (-(((-5) - 1 - n) / 8))).toNat : ℕ) : ℤ) = p18e (-5) n := by
  unfold p18e
  rw [Int.toNat_of_nonneg (by omega)]
  omega

theorem p18_ee_W_1 (n : ℤ) (hn : 35 ≤ n) : ((((n + 1 - (7)) / 8 + 1 - max 0 (-(((7) - 1 - n) / 8))).toNat : ℕ) : ℤ) = p18e (7) n := by
  unfold p18e
  rw [Int.toNat_of_nonneg (by omega)]
  omega

theorem p18_iff_X (x y n : ℤ) : (6*x + 2*y + -2 ≤ n ∧ 6*x + -2*y + 0 ≤ n ∧ -6*x + 2*y + 0 ≤ n ∧ -6*x + -2*y + 2 ≤ n ∧ 5*x + 5*y + -5 ≤ n ∧ 5*x + -5*y + 3 ≤ n ∧ -5*x + 5*y + -3 ≤ n ∧ -5*x + -5*y + 5 ≤ n ∧ 2*x + 8*y + -7 ≤ n ∧ 2*x + -8*y + 6 ≤ n ∧ -2*x + 8*y + -6 ≤ n ∧ -2*x + -8*y + 7 ≤ n) ↔ p18row (6) (3) (0) (-2) (-5) (-7) (7) (5) (2) (0) (-3) (-6) n x y := by
  simp only [p18row, p18R, p18F, p18Ya, p18Yh, le_min_iff]
  omega

theorem p18_nn_X (n y : ℤ) (hn : 35 ≤ n) (h1 : (p18Ya (6) (7) n) < y) (h2 : y ≤ (p18Yh (-7) (-6) n)) :
    0 ≤ p18R (p18F (6) 2 n) (p18F (3) 5 n) (p18F (0) 2 n) (p18F (-2) 2 n) (p18F (-5) 5 n) (p18F (-7) 2 n) y + 1 + p18R (p18F (7) 2 n) (p18F (5) 5 n) (p18F (2) 2 n) (p18F (0) 2 n) (p18F (-3) 5 n) (p18F (-6) 2 n) y := by
  apply p18_nn_gen
  intro u v hu hv
  simp only [p18F, p18Ya, p18Yh] at h1 h2 hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem p18_chA_X (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (6) 2 n) (p18F (3) 5 n) (p18F (0) 2 n) (p18F (-2) 2 n) (p18F (-5) 5 n) (p18F (-7) 2 n) (p18Ya (6) (7) n) (p18Yh (-7) (-6) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_chB_X (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (7) 2 n) (p18F (5) 5 n) (p18F (2) 2 n) (p18F (0) 2 n) (p18F (-3) 5 n) (p18F (-6) 2 n) (p18Ya (6) (7) n) (p18Yh (-7) (-6) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_fib_X (n : ℕ) : ((ball n).filter (fun v => v.1 = 'X')).card = p18Wsite (6) (3) (0) (-2) (-5) (-7) (7) (5) (2) (0) (-3) (-6) (n : ℤ) := by
  rw [← p18polys_card 'X']
  congr 1
  ext ⟨c, x, y⟩
  rw [Finset.mem_filter, p18_mem_ball, p18polys_mem]
  constructor
  · rintro ⟨h, hc⟩
    have hc1 : c = 'X' := hc
    subst hc1
    exact ⟨rfl, (p18_iff_X x y n).1 ((p18B_X n x y).1 h)⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(p18B_X n x y).2 ((p18_iff_X x y n).2 h), rfl⟩

theorem p18_iff_Y (x y n : ℤ) : (6*x + 2*y + 0 ≤ n ∧ 6*x + -2*y + 2 ≤ n ∧ -6*x + 2*y + -2 ≤ n ∧ -6*x + -2*y + 0 ≤ n ∧ 5*x + 5*y + -3 ≤ n ∧ 5*x + -5*y + 5 ≤ n ∧ -5*x + 5*y + -5 ≤ n ∧ -5*x + -5*y + 3 ≤ n ∧ 2*x + 8*y + -6 ≤ n ∧ 2*x + -8*y + 7 ≤ n ∧ -2*x + 8*y + -7 ≤ n ∧ -2*x + -8*y + 6 ≤ n) ↔ p18row (7) (5) (2) (0) (-3) (-6) (6) (3) (0) (-2) (-5) (-7) n x y := by
  simp only [p18row, p18R, p18F, p18Ya, p18Yh, le_min_iff]
  omega

theorem p18_nn_Y (n y : ℤ) (hn : 35 ≤ n) (h1 : (p18Ya (7) (6) n) < y) (h2 : y ≤ (p18Yh (-6) (-7) n)) :
    0 ≤ p18R (p18F (7) 2 n) (p18F (5) 5 n) (p18F (2) 2 n) (p18F (0) 2 n) (p18F (-3) 5 n) (p18F (-6) 2 n) y + 1 + p18R (p18F (6) 2 n) (p18F (3) 5 n) (p18F (0) 2 n) (p18F (-2) 2 n) (p18F (-5) 5 n) (p18F (-7) 2 n) y := by
  apply p18_nn_gen
  intro u v hu hv
  simp only [p18F, p18Ya, p18Yh] at h1 h2 hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem p18_chA_Y (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (7) 2 n) (p18F (5) 5 n) (p18F (2) 2 n) (p18F (0) 2 n) (p18F (-3) 5 n) (p18F (-6) 2 n) (p18Ya (7) (6) n) (p18Yh (-6) (-7) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_chB_Y (n : ℤ) (hn : 35 ≤ n) : p18ch (p18F (6) 2 n) (p18F (3) 5 n) (p18F (0) 2 n) (p18F (-2) 2 n) (p18F (-5) 5 n) (p18F (-7) 2 n) (p18Ya (7) (6) n) (p18Yh (-6) (-7) n) := by
  simp only [p18ch, p18t1, p18t2, p18t3, p18t4, p18t5, p18F, p18Ya, p18Yh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p18_fib_Y (n : ℕ) : ((ball n).filter (fun v => v.1 = 'Y')).card = p18Wsite (7) (5) (2) (0) (-3) (-6) (6) (3) (0) (-2) (-5) (-7) (n : ℤ) := by
  rw [← p18polys_card 'Y']
  congr 1
  ext ⟨c, x, y⟩
  rw [Finset.mem_filter, p18_mem_ball, p18polys_mem]
  constructor
  · rintro ⟨h, hc⟩
    have hc1 : c = 'Y' := hc
    subst hc1
    exact ⟨rfl, (p18_iff_Y x y n).1 ((p18B_Y n x y).1 h)⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(p18B_Y n x y).2 ((p18_iff_Y x y n).2 h), rfl⟩

def p18S : Finset Char := {'A', 'B', 'C', 'D', 'E', 'F', 'G', 'H', 'I', 'J', 'K', 'L', 'M', 'N', 'O', 'P', 'Q', 'S', 'T', 'U', 'V', 'W', 'X', 'Y'}

theorem p18_sumS (g : Char → ℕ) : ∑ b ∈ p18S, g b = g 'A' + g 'B' + g 'C' + g 'D' + g 'E' + g 'F' + g 'G' + g 'H' + g 'I' + g 'J' + g 'K' + g 'L' + g 'M' + g 'N' + g 'O' + g 'P' + g 'Q' + g 'S' + g 'T' + g 'U' + g 'V' + g 'W' + g 'X' + g 'Y' := by
  rw [p18S]
  simp [Finset.sum_insert, add_assoc]

theorem p18_inS (n : ℕ) : ∀ v ∈ ball n, (fun v : Vertex => v.1) v ∈ p18S := by
  rintro ⟨c, x, y⟩ hv
  have h : p18P (n : ℤ) c x y := (p18_mem_ball n (c, x, y)).1 hv
  show c ∈ p18S
  unfold p18P at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

noncomputable def p18W (n : ℤ) : ℕ :=
  p18Wsite (-1) (-1) (-1) (-1) (-1) (0) (0) (1) (1) (1) (1) (1) n +
  p18Wsite (0) (1) (1) (1) (1) (1) (-1) (-1) (-1) (-1) (-1) (0) n +
  p18Wsite (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) n +
  p18Wsite (0) (-1) (-2) (-2) (-2) (-1) (1) (2) (2) (2) (1) (0) n +
  p18Wsite (1) (2) (2) (2) (1) (0) (0) (-1) (-2) (-2) (-2) (-1) n +
  p18Wsite (0) (-2) (-3) (-3) (-3) (-2) (2) (3) (3) (3) (2) (0) n +
  p18Wsite (1) (1) (0) (0) (-1) (-1) (1) (1) (0) (0) (-1) (-1) n +
  p18Wsite (1) (0) (-1) (-1) (-2) (-2) (2) (2) (1) (1) (0) (-1) n +
  p18Wsite (2) (2) (1) (1) (0) (-1) (1) (0) (-1) (-1) (-2) (-2) n +
  p18Wsite (1) (-1) (-3) (-3) (-4) (-3) (3) (4) (3) (3) (1) (-1) n +
  p18Wsite (2) (0) (-2) (-2) (-3) (-3) (3) (3) (2) (2) (0) (-2) n +
  p18Wsite (3) (3) (2) (2) (0) (-2) (2) (0) (-2) (-2) (-3) (-3) n +
  p18Wsite (3) (1) (-1) (-3) (-4) (-4) (4) (4) (3) (1) (-1) (-3) n +
  p18Wsite (4) (4) (3) (1) (-1) (-3) (3) (1) (-1) (-3) (-4) (-4) n +
  p18Wsite (3) (0) (-2) (-4) (-5) (-5) (5) (5) (4) (2) (0) (-3) n +
  p18Wsite (4) (2) (0) (-2) (-4) (-5) (5) (4) (2) (0) (-2) (-4) n +
  p18Wsite (5) (4) (2) (0) (-2) (-4) (4) (2) (0) (-2) (-4) (-5) n +
  p18Wsite (4) (1) (-2) (-4) (-6) (-6) (6) (6) (4) (2) (-1) (-4) n +
  p18Wsite (5) (3) (1) (-1) (-3) (-5) (5) (3) (1) (-1) (-3) (-5) n +
  p18Wsite (5) (2) (-1) (-3) (-5) (-6) (6) (5) (3) (1) (-2) (-5) n +
  p18Wsite (6) (5) (3) (1) (-2) (-5) (5) (2) (-1) (-3) (-5) (-6) n +
  p18Wsite (6) (4) (1) (-1) (-4) (-6) (6) (4) (1) (-1) (-4) (-6) n +
  p18Wsite (6) (3) (0) (-2) (-5) (-7) (7) (5) (2) (0) (-3) (-6) n +
  p18Wsite (7) (5) (2) (0) (-3) (-6) (6) (3) (0) (-2) (-5) (-7) n

def p18E (n : ℤ) : ℕ :=
  ((n + 1 - (1)) / 8 + 1 - max 1 (-(((1) - 1 - n) / 8))).toNat +
  ((n + 1 - (1)) / 8 + 1 - max 1 (-(((1) - 1 - n) / 8))).toNat +
  ((n + 1 - (0)) / 8 + 1 - max 1 (-(((0) - 1 - n) / 8))).toNat +
  ((n + 1 - (2)) / 8 + 1 - max 1 (-(((2) - 1 - n) / 8))).toNat +
  ((n + 1 - (-4)) / 8 + 1 - max 1 (-(((-4) - 1 - n) / 8))).toNat +
  ((n + 1 - (6)) / 8 + 1 - max 0 (-(((6) - 1 - n) / 8))).toNat +
  ((n + 1 - (-5)) / 8 + 1 - max 1 (-(((-5) - 1 - n) / 8))).toNat +
  ((n + 1 - (7)) / 8 + 1 - max 0 (-(((7) - 1 - n) / 8))).toNat

theorem p18_card (n : ℕ) : (ball n).card + p18E (n : ℤ) = p18W (n : ℤ) := by
  have h := Finset.card_eq_sum_card_fiberwise (f := fun v : Vertex => v.1) (s := ball n) (t := p18S) (p18_inS n)
  simp only [p18_sumS] at h
  have hA := p18_fib_A n
  have hB := p18_fib_B n
  have hC := p18_fib_C n
  have hD := p18_fib_D n
  have hE := p18_fib_E n
  have hF := p18_fib_F n
  have hG := p18_fib_G n
  have hH := p18_fib_H n
  have hI := p18_fib_I n
  have hJ := p18_fib_J n
  have hK := p18_fib_K n
  have hL := p18_fib_L n
  have hM := p18_fib_M n
  have hN := p18_fib_N n
  have hO := p18_fib_O n
  have hP := p18_fib_P n
  have hQ := p18_fib_Q n
  have hS := p18_fib_S n
  have hT := p18_fib_T n
  have hU := p18_fib_U n
  have hV := p18_fib_V n
  have hW := p18_fib_W n
  have hX := p18_fib_X n
  have hY := p18_fib_Y n
  simp only [p18W, p18E]
  omega

def p18Q (n : ℤ) : ℤ :=
  p18Qsite (-1) (-1) (-1) (-1) (-1) (0) (0) (1) (1) (1) (1) (1) n +
  p18Qsite (0) (1) (1) (1) (1) (1) (-1) (-1) (-1) (-1) (-1) (0) n +
  p18Qsite (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) n +
  p18Qsite (0) (-1) (-2) (-2) (-2) (-1) (1) (2) (2) (2) (1) (0) n +
  p18Qsite (1) (2) (2) (2) (1) (0) (0) (-1) (-2) (-2) (-2) (-1) n +
  p18Qsite (0) (-2) (-3) (-3) (-3) (-2) (2) (3) (3) (3) (2) (0) n +
  p18Qsite (1) (1) (0) (0) (-1) (-1) (1) (1) (0) (0) (-1) (-1) n +
  p18Qsite (1) (0) (-1) (-1) (-2) (-2) (2) (2) (1) (1) (0) (-1) n +
  p18Qsite (2) (2) (1) (1) (0) (-1) (1) (0) (-1) (-1) (-2) (-2) n +
  p18Qsite (1) (-1) (-3) (-3) (-4) (-3) (3) (4) (3) (3) (1) (-1) n +
  p18Qsite (2) (0) (-2) (-2) (-3) (-3) (3) (3) (2) (2) (0) (-2) n +
  p18Qsite (3) (3) (2) (2) (0) (-2) (2) (0) (-2) (-2) (-3) (-3) n +
  p18Qsite (3) (1) (-1) (-3) (-4) (-4) (4) (4) (3) (1) (-1) (-3) n +
  p18Qsite (4) (4) (3) (1) (-1) (-3) (3) (1) (-1) (-3) (-4) (-4) n +
  p18Qsite (3) (0) (-2) (-4) (-5) (-5) (5) (5) (4) (2) (0) (-3) n +
  p18Qsite (4) (2) (0) (-2) (-4) (-5) (5) (4) (2) (0) (-2) (-4) n +
  p18Qsite (5) (4) (2) (0) (-2) (-4) (4) (2) (0) (-2) (-4) (-5) n +
  p18Qsite (4) (1) (-2) (-4) (-6) (-6) (6) (6) (4) (2) (-1) (-4) n +
  p18Qsite (5) (3) (1) (-1) (-3) (-5) (5) (3) (1) (-1) (-3) (-5) n +
  p18Qsite (5) (2) (-1) (-3) (-5) (-6) (6) (5) (3) (1) (-2) (-5) n +
  p18Qsite (6) (5) (3) (1) (-2) (-5) (5) (2) (-1) (-3) (-5) (-6) n +
  p18Qsite (6) (4) (1) (-1) (-4) (-6) (6) (4) (1) (-1) (-4) (-6) n +
  p18Qsite (6) (3) (0) (-2) (-5) (-7) (7) (5) (2) (0) (-3) (-6) n +
  p18Qsite (7) (5) (2) (0) (-3) (-6) (6) (3) (0) (-2) (-5) (-7) n
  - 2 * (p18e (1) n + p18e (1) n + p18e (0) n + p18e (2) n + p18e (-4) n + p18e (6) n + p18e (-5) n + p18e (7) n)

theorem p18_dd (n : ℤ) : p18Q (n + 120 + 120) - 2 * p18Q (n + 120) + p18Q n = 85248 := by
  simp only [p18Q, p18e_sh]
  linarith [p18_ddsite (-1) (-1) (-1) (-1) (-1) (0) (0) (1) (1) (1) (1) (1) n, p18_ddsite (0) (1) (1) (1) (1) (1) (-1) (-1) (-1) (-1) (-1) (0) n, p18_ddsite (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) n, p18_ddsite (0) (-1) (-2) (-2) (-2) (-1) (1) (2) (2) (2) (1) (0) n, p18_ddsite (1) (2) (2) (2) (1) (0) (0) (-1) (-2) (-2) (-2) (-1) n, p18_ddsite (0) (-2) (-3) (-3) (-3) (-2) (2) (3) (3) (3) (2) (0) n, p18_ddsite (1) (1) (0) (0) (-1) (-1) (1) (1) (0) (0) (-1) (-1) n, p18_ddsite (1) (0) (-1) (-1) (-2) (-2) (2) (2) (1) (1) (0) (-1) n, p18_ddsite (2) (2) (1) (1) (0) (-1) (1) (0) (-1) (-1) (-2) (-2) n, p18_ddsite (1) (-1) (-3) (-3) (-4) (-3) (3) (4) (3) (3) (1) (-1) n, p18_ddsite (2) (0) (-2) (-2) (-3) (-3) (3) (3) (2) (2) (0) (-2) n, p18_ddsite (3) (3) (2) (2) (0) (-2) (2) (0) (-2) (-2) (-3) (-3) n, p18_ddsite (3) (1) (-1) (-3) (-4) (-4) (4) (4) (3) (1) (-1) (-3) n, p18_ddsite (4) (4) (3) (1) (-1) (-3) (3) (1) (-1) (-3) (-4) (-4) n, p18_ddsite (3) (0) (-2) (-4) (-5) (-5) (5) (5) (4) (2) (0) (-3) n, p18_ddsite (4) (2) (0) (-2) (-4) (-5) (5) (4) (2) (0) (-2) (-4) n, p18_ddsite (5) (4) (2) (0) (-2) (-4) (4) (2) (0) (-2) (-4) (-5) n, p18_ddsite (4) (1) (-2) (-4) (-6) (-6) (6) (6) (4) (2) (-1) (-4) n, p18_ddsite (5) (3) (1) (-1) (-3) (-5) (5) (3) (1) (-1) (-3) (-5) n, p18_ddsite (5) (2) (-1) (-3) (-5) (-6) (6) (5) (3) (1) (-2) (-5) n, p18_ddsite (6) (5) (3) (1) (-2) (-5) (5) (2) (-1) (-3) (-5) (-6) n, p18_ddsite (6) (4) (1) (-1) (-4) (-6) (6) (4) (1) (-1) (-4) (-6) n, p18_ddsite (6) (3) (0) (-2) (-5) (-7) (7) (5) (2) (0) (-3) (-6) n, p18_ddsite (7) (5) (2) (0) (-3) (-6) (6) (3) (0) (-2) (-5) (-7) n]

theorem p18_cardQ (n : ℕ) (hn : 35 ≤ n) : 2 * ((ball n).card : ℤ) = p18Q (n : ℤ) := by
  have h := p18_card n
  have hz : (35 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have wA := p18_Wsite (-1) (-1) (-1) (-1) (-1) (0) (0) (1) (1) (1) (1) (1) (n : ℤ) (p18_chA_A (n : ℤ) hz) (p18_chB_A (n : ℤ) hz)
    (fun y h1 h2 => p18_nn_A (n : ℤ) y hz h1 h2)
  have wB := p18_Wsite (0) (1) (1) (1) (1) (1) (-1) (-1) (-1) (-1) (-1) (0) (n : ℤ) (p18_chA_B (n : ℤ) hz) (p18_chB_B (n : ℤ) hz)
    (fun y h1 h2 => p18_nn_B (n : ℤ) y hz h1 h2)
  have wC := p18_Wsite (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (n : ℤ) (p18_chA_C (n : ℤ) hz) (p18_chB_C (n : ℤ) hz)
    (fun y h1 h2 => p18_nn_C (n : ℤ) y hz h1 h2)
  have wD := p18_Wsite (0) (-1) (-2) (-2) (-2) (-1) (1) (2) (2) (2) (1) (0) (n : ℤ) (p18_chA_D (n : ℤ) hz) (p18_chB_D (n : ℤ) hz)
    (fun y h1 h2 => p18_nn_D (n : ℤ) y hz h1 h2)
  have wE := p18_Wsite (1) (2) (2) (2) (1) (0) (0) (-1) (-2) (-2) (-2) (-1) (n : ℤ) (p18_chA_E (n : ℤ) hz) (p18_chB_E (n : ℤ) hz)
    (fun y h1 h2 => p18_nn_E (n : ℤ) y hz h1 h2)
  have wF := p18_Wsite (0) (-2) (-3) (-3) (-3) (-2) (2) (3) (3) (3) (2) (0) (n : ℤ) (p18_chA_F (n : ℤ) hz) (p18_chB_F (n : ℤ) hz)
    (fun y h1 h2 => p18_nn_F (n : ℤ) y hz h1 h2)
  have wG := p18_Wsite (1) (1) (0) (0) (-1) (-1) (1) (1) (0) (0) (-1) (-1) (n : ℤ) (p18_chA_G (n : ℤ) hz) (p18_chB_G (n : ℤ) hz)
    (fun y h1 h2 => p18_nn_G (n : ℤ) y hz h1 h2)
  have wH := p18_Wsite (1) (0) (-1) (-1) (-2) (-2) (2) (2) (1) (1) (0) (-1) (n : ℤ) (p18_chA_H (n : ℤ) hz) (p18_chB_H (n : ℤ) hz)
    (fun y h1 h2 => p18_nn_H (n : ℤ) y hz h1 h2)
  have wI := p18_Wsite (2) (2) (1) (1) (0) (-1) (1) (0) (-1) (-1) (-2) (-2) (n : ℤ) (p18_chA_I (n : ℤ) hz) (p18_chB_I (n : ℤ) hz)
    (fun y h1 h2 => p18_nn_I (n : ℤ) y hz h1 h2)
  have wJ := p18_Wsite (1) (-1) (-3) (-3) (-4) (-3) (3) (4) (3) (3) (1) (-1) (n : ℤ) (p18_chA_J (n : ℤ) hz) (p18_chB_J (n : ℤ) hz)
    (fun y h1 h2 => p18_nn_J (n : ℤ) y hz h1 h2)
  have wK := p18_Wsite (2) (0) (-2) (-2) (-3) (-3) (3) (3) (2) (2) (0) (-2) (n : ℤ) (p18_chA_K (n : ℤ) hz) (p18_chB_K (n : ℤ) hz)
    (fun y h1 h2 => p18_nn_K (n : ℤ) y hz h1 h2)
  have wL := p18_Wsite (3) (3) (2) (2) (0) (-2) (2) (0) (-2) (-2) (-3) (-3) (n : ℤ) (p18_chA_L (n : ℤ) hz) (p18_chB_L (n : ℤ) hz)
    (fun y h1 h2 => p18_nn_L (n : ℤ) y hz h1 h2)
  have wM := p18_Wsite (3) (1) (-1) (-3) (-4) (-4) (4) (4) (3) (1) (-1) (-3) (n : ℤ) (p18_chA_M (n : ℤ) hz) (p18_chB_M (n : ℤ) hz)
    (fun y h1 h2 => p18_nn_M (n : ℤ) y hz h1 h2)
  have wN := p18_Wsite (4) (4) (3) (1) (-1) (-3) (3) (1) (-1) (-3) (-4) (-4) (n : ℤ) (p18_chA_N (n : ℤ) hz) (p18_chB_N (n : ℤ) hz)
    (fun y h1 h2 => p18_nn_N (n : ℤ) y hz h1 h2)
  have wO := p18_Wsite (3) (0) (-2) (-4) (-5) (-5) (5) (5) (4) (2) (0) (-3) (n : ℤ) (p18_chA_O (n : ℤ) hz) (p18_chB_O (n : ℤ) hz)
    (fun y h1 h2 => p18_nn_O (n : ℤ) y hz h1 h2)
  have wP := p18_Wsite (4) (2) (0) (-2) (-4) (-5) (5) (4) (2) (0) (-2) (-4) (n : ℤ) (p18_chA_P (n : ℤ) hz) (p18_chB_P (n : ℤ) hz)
    (fun y h1 h2 => p18_nn_P (n : ℤ) y hz h1 h2)
  have wQ := p18_Wsite (5) (4) (2) (0) (-2) (-4) (4) (2) (0) (-2) (-4) (-5) (n : ℤ) (p18_chA_Q (n : ℤ) hz) (p18_chB_Q (n : ℤ) hz)
    (fun y h1 h2 => p18_nn_Q (n : ℤ) y hz h1 h2)
  have wS := p18_Wsite (4) (1) (-2) (-4) (-6) (-6) (6) (6) (4) (2) (-1) (-4) (n : ℤ) (p18_chA_S (n : ℤ) hz) (p18_chB_S (n : ℤ) hz)
    (fun y h1 h2 => p18_nn_S (n : ℤ) y hz h1 h2)
  have wT := p18_Wsite (5) (3) (1) (-1) (-3) (-5) (5) (3) (1) (-1) (-3) (-5) (n : ℤ) (p18_chA_T (n : ℤ) hz) (p18_chB_T (n : ℤ) hz)
    (fun y h1 h2 => p18_nn_T (n : ℤ) y hz h1 h2)
  have wU := p18_Wsite (5) (2) (-1) (-3) (-5) (-6) (6) (5) (3) (1) (-2) (-5) (n : ℤ) (p18_chA_U (n : ℤ) hz) (p18_chB_U (n : ℤ) hz)
    (fun y h1 h2 => p18_nn_U (n : ℤ) y hz h1 h2)
  have wV := p18_Wsite (6) (5) (3) (1) (-2) (-5) (5) (2) (-1) (-3) (-5) (-6) (n : ℤ) (p18_chA_V (n : ℤ) hz) (p18_chB_V (n : ℤ) hz)
    (fun y h1 h2 => p18_nn_V (n : ℤ) y hz h1 h2)
  have wW := p18_Wsite (6) (4) (1) (-1) (-4) (-6) (6) (4) (1) (-1) (-4) (-6) (n : ℤ) (p18_chA_W (n : ℤ) hz) (p18_chB_W (n : ℤ) hz)
    (fun y h1 h2 => p18_nn_W (n : ℤ) y hz h1 h2)
  have wX := p18_Wsite (6) (3) (0) (-2) (-5) (-7) (7) (5) (2) (0) (-3) (-6) (n : ℤ) (p18_chA_X (n : ℤ) hz) (p18_chB_X (n : ℤ) hz)
    (fun y h1 h2 => p18_nn_X (n : ℤ) y hz h1 h2)
  have wY := p18_Wsite (7) (5) (2) (0) (-3) (-6) (6) (3) (0) (-2) (-5) (-7) (n : ℤ) (p18_chA_Y (n : ℤ) hz) (p18_chB_Y (n : ℤ) hz)
    (fun y h1 h2 => p18_nn_Y (n : ℤ) y hz h1 h2)
  have eC0 := p18_ee_C_0 (n : ℤ) hz
  have eC1 := p18_ee_C_1 (n : ℤ) hz
  have eG0 := p18_ee_G_0 (n : ℤ) hz
  have eG1 := p18_ee_G_1 (n : ℤ) hz
  have eT0 := p18_ee_T_0 (n : ℤ) hz
  have eT1 := p18_ee_T_1 (n : ℤ) hz
  have eW0 := p18_ee_W_0 (n : ℤ) hz
  have eW1 := p18_ee_W_1 (n : ℤ) hz
  have h2 : (((ball n).card + p18E (n : ℤ) : ℕ) : ℤ) = ((p18W (n : ℤ) : ℕ) : ℤ) := by rw [h]
  simp only [p18W, p18E, Nat.cast_add] at h2
  rw [p18Q]
  linarith

theorem p18_a_succ (n : ℕ) : a (n + 1) = ((ball (n + 1)).card : ℤ) - ((ball n).card : ℤ) := by
  have hs : ball n ⊆ ball (n + 1) := by
    have e : ball (n + 1) = ball n ∪ (ball n).biUnion neighbours := rfl
    rw [e]
    exact Finset.subset_union_left
  have e1 : a (n + 1) = Int.ofNat ((ball (n + 1) \ ball n).card) := rfl
  rw [e1, Finset.card_sdiff_of_subset hs]
  have hle := Finset.card_le_card hs
  show (((ball (n + 1)).card - (ball n).card : ℕ) : ℤ) = _
  omega

theorem p18_c0 : (ball 0).card = 1 := by
  have h := p18_card 0
  have e1 : p18W ((0 : ℕ) : ℤ) = 1 + 0 := by decide
  have e2 : p18E ((0 : ℕ) : ℤ) = 0 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c1 : (ball 1).card = 4 := by
  have h := p18_card 1
  have e1 : p18W ((1 : ℕ) : ℤ) = 4 + 0 := by decide
  have e2 : p18E ((1 : ℕ) : ℤ) = 0 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c2 : (ball 2).card = 10 := by
  have h := p18_card 2
  have e1 : p18W ((2 : ℕ) : ℤ) = 10 + 1 := by decide
  have e2 : p18E ((2 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c3 : (ball 3).card = 17 := by
  have h := p18_card 3
  have e1 : p18W ((3 : ℕ) : ℤ) = 17 + 1 := by decide
  have e2 : p18E ((3 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c4 : (ball 4).card = 28 := by
  have h := p18_card 4
  have e1 : p18W ((4 : ℕ) : ℤ) = 28 + 0 := by decide
  have e2 : p18E ((4 : ℕ) : ℤ) = 0 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c5 : (ball 5).card = 44 := by
  have h := p18_card 5
  have e1 : p18W ((5 : ℕ) : ℤ) = 44 + 1 := by decide
  have e2 : p18E ((5 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c6 : (ball 6).card = 63 := by
  have h := p18_card 6
  have e1 : p18W ((6 : ℕ) : ℤ) = 63 + 1 := by decide
  have e2 : p18E ((6 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c7 : (ball 7).card = 84 := by
  have h := p18_card 7
  have e1 : p18W ((7 : ℕ) : ℤ) = 84 + 1 := by decide
  have e2 : p18E ((7 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c8 : (ball 8).card = 105 := by
  have h := p18_card 8
  have e1 : p18W ((8 : ℕ) : ℤ) = 105 + 2 := by decide
  have e2 : p18E ((8 : ℕ) : ℤ) = 2 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c9 : (ball 9).card = 131 := by
  have h := p18_card 9
  have e1 : p18W ((9 : ℕ) : ℤ) = 131 + 1 := by decide
  have e2 : p18E ((9 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c10 : (ball 10).card = 164 := by
  have h := p18_card 10
  have e1 : p18W ((10 : ℕ) : ℤ) = 164 + 1 := by decide
  have e2 : p18E ((10 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c11 : (ball 11).card = 197 := by
  have h := p18_card 11
  have e1 : p18W ((11 : ℕ) : ℤ) = 197 + 1 := by decide
  have e2 : p18E ((11 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c12 : (ball 12).card = 232 := by
  have h := p18_card 12
  have e1 : p18W ((12 : ℕ) : ℤ) = 232 + 0 := by decide
  have e2 : p18E ((12 : ℕ) : ℤ) = 0 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c13 : (ball 13).card = 268 := by
  have h := p18_card 13
  have e1 : p18W ((13 : ℕ) : ℤ) = 268 + 1 := by decide
  have e2 : p18E ((13 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c14 : (ball 14).card = 307 := by
  have h := p18_card 14
  have e1 : p18W ((14 : ℕ) : ℤ) = 307 + 1 := by decide
  have e2 : p18E ((14 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c15 : (ball 15).card = 356 := by
  have h := p18_card 15
  have e1 : p18W ((15 : ℕ) : ℤ) = 356 + 1 := by decide
  have e2 : p18E ((15 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c16 : (ball 16).card = 405 := by
  have h := p18_card 16
  have e1 : p18W ((16 : ℕ) : ℤ) = 405 + 2 := by decide
  have e2 : p18E ((16 : ℕ) : ℤ) = 2 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c17 : (ball 17).card = 453 := by
  have h := p18_card 17
  have e1 : p18W ((17 : ℕ) : ℤ) = 453 + 1 := by decide
  have e2 : p18E ((17 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c18 : (ball 18).card = 504 := by
  have h := p18_card 18
  have e1 : p18W ((18 : ℕ) : ℤ) = 504 + 1 := by decide
  have e2 : p18E ((18 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c19 : (ball 19).card = 559 := by
  have h := p18_card 19
  have e1 : p18W ((19 : ℕ) : ℤ) = 559 + 1 := by decide
  have e2 : p18E ((19 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c20 : (ball 20).card = 624 := by
  have h := p18_card 20
  have e1 : p18W ((20 : ℕ) : ℤ) = 624 + 0 := by decide
  have e2 : p18E ((20 : ℕ) : ℤ) = 0 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c21 : (ball 21).card = 688 := by
  have h := p18_card 21
  have e1 : p18W ((21 : ℕ) : ℤ) = 688 + 1 := by decide
  have e2 : p18E ((21 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c22 : (ball 22).card = 749 := by
  have h := p18_card 22
  have e1 : p18W ((22 : ℕ) : ℤ) = 749 + 1 := by decide
  have e2 : p18E ((22 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c23 : (ball 23).card = 814 := by
  have h := p18_card 23
  have e1 : p18W ((23 : ℕ) : ℤ) = 814 + 1 := by decide
  have e2 : p18E ((23 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c24 : (ball 24).card = 883 := by
  have h := p18_card 24
  have e1 : p18W ((24 : ℕ) : ℤ) = 883 + 2 := by decide
  have e2 : p18E ((24 : ℕ) : ℤ) = 2 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c25 : (ball 25).card = 963 := by
  have h := p18_card 25
  have e1 : p18W ((25 : ℕ) : ℤ) = 963 + 1 := by decide
  have e2 : p18E ((25 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c26 : (ball 26).card = 1044 := by
  have h := p18_card 26
  have e1 : p18W ((26 : ℕ) : ℤ) = 1044 + 1 := by decide
  have e2 : p18E ((26 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c27 : (ball 27).card = 1119 := by
  have h := p18_card 27
  have e1 : p18W ((27 : ℕ) : ℤ) = 1119 + 1 := by decide
  have e2 : p18E ((27 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c28 : (ball 28).card = 1198 := by
  have h := p18_card 28
  have e1 : p18W ((28 : ℕ) : ℤ) = 1198 + 0 := by decide
  have e2 : p18E ((28 : ℕ) : ℤ) = 0 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c29 : (ball 29).card = 1284 := by
  have h := p18_card 29
  have e1 : p18W ((29 : ℕ) : ℤ) = 1284 + 1 := by decide
  have e2 : p18E ((29 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c30 : (ball 30).card = 1379 := by
  have h := p18_card 30
  have e1 : p18W ((30 : ℕ) : ℤ) = 1379 + 1 := by decide
  have e2 : p18E ((30 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c31 : (ball 31).card = 1474 := by
  have h := p18_card 31
  have e1 : p18W ((31 : ℕ) : ℤ) = 1474 + 1 := by decide
  have e2 : p18E ((31 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c32 : (ball 32).card = 1563 := by
  have h := p18_card 32
  have e1 : p18W ((32 : ℕ) : ℤ) = 1563 + 2 := by decide
  have e2 : p18E ((32 : ℕ) : ℤ) = 2 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c33 : (ball 33).card = 1655 := by
  have h := p18_card 33
  have e1 : p18W ((33 : ℕ) : ℤ) = 1655 + 1 := by decide
  have e2 : p18E ((33 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c34 : (ball 34).card = 1756 := by
  have h := p18_card 34
  have e1 : p18W ((34 : ℕ) : ℤ) = 1756 + 1 := by decide
  have e2 : p18E ((34 : ℕ) : ℤ) = 1 := by decide
  rewrite [e1, e2] at h
  exact Nat.add_right_cancel h

theorem p18_c35 : (ball 35).card = 1867 := by
  have h := p18_cardQ 35 (by norm_num)
  have e : p18Q ((35 : ℕ) : ℤ) = 3734 := by decide
  rewrite [e] at h
  omega

theorem p18_c36 : (ball 36).card = 1978 := by
  have h := p18_cardQ 36 (by norm_num)
  have e : p18Q ((36 : ℕ) : ℤ) = 3956 := by decide
  rewrite [e] at h
  omega

theorem p18_c37 : (ball 37).card = 2082 := by
  have h := p18_cardQ 37 (by norm_num)
  have e : p18Q ((37 : ℕ) : ℤ) = 4164 := by decide
  rewrite [e] at h
  omega

theorem p18_c38 : (ball 38).card = 2187 := by
  have h := p18_cardQ 38 (by norm_num)
  have e : p18Q ((38 : ℕ) : ℤ) = 4374 := by decide
  rewrite [e] at h
  omega

theorem p18_c39 : (ball 39).card = 2304 := by
  have h := p18_cardQ 39 (by norm_num)
  have e : p18Q ((39 : ℕ) : ℤ) = 4608 := by decide
  rewrite [e] at h
  omega

theorem p18_c40 : (ball 40).card = 2431 := by
  have h := p18_cardQ 40 (by norm_num)
  have e : p18Q ((40 : ℕ) : ℤ) = 4862 := by decide
  rewrite [e] at h
  omega

theorem p18_c41 : (ball 41).card = 2555 := by
  have h := p18_cardQ 41 (by norm_num)
  have e : p18Q ((41 : ℕ) : ℤ) = 5110 := by decide
  rewrite [e] at h
  omega

theorem p18_c42 : (ball 42).card = 2674 := by
  have h := p18_cardQ 42 (by norm_num)
  have e : p18Q ((42 : ℕ) : ℤ) = 5348 := by decide
  rewrite [e] at h
  omega

theorem p18_c43 : (ball 43).card = 2793 := by
  have h := p18_cardQ 43 (by norm_num)
  have e : p18Q ((43 : ℕ) : ℤ) = 5586 := by decide
  rewrite [e] at h
  omega

theorem p18_c44 : (ball 44).card = 2924 := by
  have h := p18_cardQ 44 (by norm_num)
  have e : p18Q ((44 : ℕ) : ℤ) = 5848 := by decide
  rewrite [e] at h
  omega

theorem p18_c45 : (ball 45).card = 3068 := by
  have h := p18_cardQ 45 (by norm_num)
  have e : p18Q ((45 : ℕ) : ℤ) = 6136 := by decide
  rewrite [e] at h
  omega

theorem p18_c46 : (ball 46).card = 3207 := by
  have h := p18_cardQ 46 (by norm_num)
  have e : p18Q ((46 : ℕ) : ℤ) = 6414 := by decide
  rewrite [e] at h
  omega

theorem p18_c47 : (ball 47).card = 3340 := by
  have h := p18_cardQ 47 (by norm_num)
  have e : p18Q ((47 : ℕ) : ℤ) = 6680 := by decide
  rewrite [e] at h
  omega

theorem p18_c48 : (ball 48).card = 3473 := by
  have h := p18_cardQ 48 (by norm_num)
  have e : p18Q ((48 : ℕ) : ℤ) = 6946 := by decide
  rewrite [e] at h
  omega

theorem p18_c49 : (ball 49).card = 3619 := by
  have h := p18_cardQ 49 (by norm_num)
  have e : p18Q ((49 : ℕ) : ℤ) = 7238 := by decide
  rewrite [e] at h
  omega

theorem p18_c50 : (ball 50).card = 3780 := by
  have h := p18_cardQ 50 (by norm_num)
  have e : p18Q ((50 : ℕ) : ℤ) = 7560 := by decide
  rewrite [e] at h
  omega

theorem p18_c51 : (ball 51).card = 3933 := by
  have h := p18_cardQ 51 (by norm_num)
  have e : p18Q ((51 : ℕ) : ℤ) = 7866 := by decide
  rewrite [e] at h
  omega

theorem p18_c52 : (ball 52).card = 4080 := by
  have h := p18_cardQ 52 (by norm_num)
  have e : p18Q ((52 : ℕ) : ℤ) = 8160 := by decide
  rewrite [e] at h
  omega

theorem p18_c53 : (ball 53).card = 4228 := by
  have h := p18_cardQ 53 (by norm_num)
  have e : p18Q ((53 : ℕ) : ℤ) = 8456 := by decide
  rewrite [e] at h
  omega

theorem p18_c54 : (ball 54).card = 4387 := by
  have h := p18_cardQ 54 (by norm_num)
  have e : p18Q ((54 : ℕ) : ℤ) = 8774 := by decide
  rewrite [e] at h
  omega

theorem p18_c55 : (ball 55).card = 4564 := by
  have h := p18_cardQ 55 (by norm_num)
  have e : p18Q ((55 : ℕ) : ℤ) = 9128 := by decide
  rewrite [e] at h
  omega

theorem p18_c56 : (ball 56).card = 4733 := by
  have h := p18_cardQ 56 (by norm_num)
  have e : p18Q ((56 : ℕ) : ℤ) = 9466 := by decide
  rewrite [e] at h
  omega

theorem p18_c57 : (ball 57).card = 4893 := by
  have h := p18_cardQ 57 (by norm_num)
  have e : p18Q ((57 : ℕ) : ℤ) = 9786 := by decide
  rewrite [e] at h
  omega

theorem p18_c58 : (ball 58).card = 5056 := by
  have h := p18_cardQ 58 (by norm_num)
  have e : p18Q ((58 : ℕ) : ℤ) = 10112 := by decide
  rewrite [e] at h
  omega

theorem p18_c59 : (ball 59).card = 5231 := by
  have h := p18_cardQ 59 (by norm_num)
  have e : p18Q ((59 : ℕ) : ℤ) = 10462 := by decide
  rewrite [e] at h
  omega

theorem p18_c60 : (ball 60).card = 5424 := by
  have h := p18_cardQ 60 (by norm_num)
  have e : p18Q ((60 : ℕ) : ℤ) = 10848 := by decide
  rewrite [e] at h
  omega

theorem p18_c61 : (ball 61).card = 5608 := by
  have h := p18_cardQ 61 (by norm_num)
  have e : p18Q ((61 : ℕ) : ℤ) = 11216 := by decide
  rewrite [e] at h
  omega

theorem p18_c62 : (ball 62).card = 5781 := by
  have h := p18_cardQ 62 (by norm_num)
  have e : p18Q ((62 : ℕ) : ℤ) = 11562 := by decide
  rewrite [e] at h
  omega

theorem p18_c63 : (ball 63).card = 5958 := by
  have h := p18_cardQ 63 (by norm_num)
  have e : p18Q ((63 : ℕ) : ℤ) = 11916 := by decide
  rewrite [e] at h
  omega

theorem p18_c64 : (ball 64).card = 6147 := by
  have h := p18_cardQ 64 (by norm_num)
  have e : p18Q ((64 : ℕ) : ℤ) = 12294 := by decide
  rewrite [e] at h
  omega

theorem p18_c65 : (ball 65).card = 6355 := by
  have h := p18_cardQ 65 (by norm_num)
  have e : p18Q ((65 : ℕ) : ℤ) = 12710 := by decide
  rewrite [e] at h
  omega

theorem p18_c66 : (ball 66).card = 6556 := by
  have h := p18_cardQ 66 (by norm_num)
  have e : p18Q ((66 : ℕ) : ℤ) = 13112 := by decide
  rewrite [e] at h
  omega

theorem p18_c67 : (ball 67).card = 6743 := by
  have h := p18_cardQ 67 (by norm_num)
  have e : p18Q ((67 : ℕ) : ℤ) = 13486 := by decide
  rewrite [e] at h
  omega

theorem p18_c68 : (ball 68).card = 6934 := by
  have h := p18_cardQ 68 (by norm_num)
  have e : p18Q ((68 : ℕ) : ℤ) = 13868 := by decide
  rewrite [e] at h
  omega

theorem p18_c69 : (ball 69).card = 7140 := by
  have h := p18_cardQ 69 (by norm_num)
  have e : p18Q ((69 : ℕ) : ℤ) = 14280 := by decide
  rewrite [e] at h
  omega

theorem p18_c70 : (ball 70).card = 7363 := by
  have h := p18_cardQ 70 (by norm_num)
  have e : p18Q ((70 : ℕ) : ℤ) = 14726 := by decide
  rewrite [e] at h
  omega

theorem p18_c71 : (ball 71).card = 7578 := by
  have h := p18_cardQ 71 (by norm_num)
  have e : p18Q ((71 : ℕ) : ℤ) = 15156 := by decide
  rewrite [e] at h
  omega

theorem p18_c72 : (ball 72).card = 7779 := by
  have h := p18_cardQ 72 (by norm_num)
  have e : p18Q ((72 : ℕ) : ℤ) = 15558 := by decide
  rewrite [e] at h
  omega

theorem p18_c73 : (ball 73).card = 7983 := by
  have h := p18_cardQ 73 (by norm_num)
  have e : p18Q ((73 : ℕ) : ℤ) = 15966 := by decide
  rewrite [e] at h
  omega

theorem p18_c74 : (ball 74).card = 8204 := by
  have h := p18_cardQ 74 (by norm_num)
  have e : p18Q ((74 : ℕ) : ℤ) = 16408 := by decide
  rewrite [e] at h
  omega

theorem p18_c75 : (ball 75).card = 8443 := by
  have h := p18_cardQ 75 (by norm_num)
  have e : p18Q ((75 : ℕ) : ℤ) = 16886 := by decide
  rewrite [e] at h
  omega

theorem p18_c76 : (ball 76).card = 8674 := by
  have h := p18_cardQ 76 (by norm_num)
  have e : p18Q ((76 : ℕ) : ℤ) = 17348 := by decide
  rewrite [e] at h
  omega

theorem p18_c77 : (ball 77).card = 8890 := by
  have h := p18_cardQ 77 (by norm_num)
  have e : p18Q ((77 : ℕ) : ℤ) = 17780 := by decide
  rewrite [e] at h
  omega

theorem p18_c78 : (ball 78).card = 9107 := by
  have h := p18_cardQ 78 (by norm_num)
  have e : p18Q ((78 : ℕ) : ℤ) = 18214 := by decide
  rewrite [e] at h
  omega

theorem p18_c79 : (ball 79).card = 9344 := by
  have h := p18_cardQ 79 (by norm_num)
  have e : p18Q ((79 : ℕ) : ℤ) = 18688 := by decide
  rewrite [e] at h
  omega

theorem p18_c80 : (ball 80).card = 9599 := by
  have h := p18_cardQ 80 (by norm_num)
  have e : p18Q ((80 : ℕ) : ℤ) = 19198 := by decide
  rewrite [e] at h
  omega

theorem p18_c81 : (ball 81).card = 9843 := by
  have h := p18_cardQ 81 (by norm_num)
  have e : p18Q ((81 : ℕ) : ℤ) = 19686 := by decide
  rewrite [e] at h
  omega

theorem p18_c82 : (ball 82).card = 10074 := by
  have h := p18_cardQ 82 (by norm_num)
  have e : p18Q ((82 : ℕ) : ℤ) = 20148 := by decide
  rewrite [e] at h
  omega

theorem p18_c83 : (ball 83).card = 10305 := by
  have h := p18_cardQ 83 (by norm_num)
  have e : p18Q ((83 : ℕ) : ℤ) = 20610 := by decide
  rewrite [e] at h
  omega

theorem p18_c84 : (ball 84).card = 10556 := by
  have h := p18_cardQ 84 (by norm_num)
  have e : p18Q ((84 : ℕ) : ℤ) = 21112 := by decide
  rewrite [e] at h
  omega

theorem p18_c85 : (ball 85).card = 10828 := by
  have h := p18_cardQ 85 (by norm_num)
  have e : p18Q ((85 : ℕ) : ℤ) = 21656 := by decide
  rewrite [e] at h
  omega

theorem p18_c86 : (ball 86).card = 11087 := by
  have h := p18_cardQ 86 (by norm_num)
  have e : p18Q ((86 : ℕ) : ℤ) = 22174 := by decide
  rewrite [e] at h
  omega

theorem p18_c87 : (ball 87).card = 11332 := by
  have h := p18_cardQ 87 (by norm_num)
  have e : p18Q ((87 : ℕ) : ℤ) = 22664 := by decide
  rewrite [e] at h
  omega

theorem p18_c88 : (ball 88).card = 11577 := by
  have h := p18_cardQ 88 (by norm_num)
  have e : p18Q ((88 : ℕ) : ℤ) = 23154 := by decide
  rewrite [e] at h
  omega

theorem p18_c89 : (ball 89).card = 11843 := by
  have h := p18_cardQ 89 (by norm_num)
  have e : p18Q ((89 : ℕ) : ℤ) = 23686 := by decide
  rewrite [e] at h
  omega

theorem p18_c90 : (ball 90).card = 12132 := by
  have h := p18_cardQ 90 (by norm_num)
  have e : p18Q ((90 : ℕ) : ℤ) = 24264 := by decide
  rewrite [e] at h
  omega

theorem p18_c91 : (ball 91).card = 12405 := by
  have h := p18_cardQ 91 (by norm_num)
  have e : p18Q ((91 : ℕ) : ℤ) = 24810 := by decide
  rewrite [e] at h
  omega

theorem p18_c92 : (ball 92).card = 12664 := by
  have h := p18_cardQ 92 (by norm_num)
  have e : p18Q ((92 : ℕ) : ℤ) = 25328 := by decide
  rewrite [e] at h
  omega

theorem p18_c93 : (ball 93).card = 12924 := by
  have h := p18_cardQ 93 (by norm_num)
  have e : p18Q ((93 : ℕ) : ℤ) = 25848 := by decide
  rewrite [e] at h
  omega

theorem p18_c94 : (ball 94).card = 13203 := by
  have h := p18_cardQ 94 (by norm_num)
  have e : p18Q ((94 : ℕ) : ℤ) = 26406 := by decide
  rewrite [e] at h
  omega

theorem p18_c95 : (ball 95).card = 13508 := by
  have h := p18_cardQ 95 (by norm_num)
  have e : p18Q ((95 : ℕ) : ℤ) = 27016 := by decide
  rewrite [e] at h
  omega

theorem p18_c96 : (ball 96).card = 13797 := by
  have h := p18_cardQ 96 (by norm_num)
  have e : p18Q ((96 : ℕ) : ℤ) = 27594 := by decide
  rewrite [e] at h
  omega

theorem p18_c97 : (ball 97).card = 14069 := by
  have h := p18_cardQ 97 (by norm_num)
  have e : p18Q ((97 : ℕ) : ℤ) = 28138 := by decide
  rewrite [e] at h
  omega

theorem p18_c98 : (ball 98).card = 14344 := by
  have h := p18_cardQ 98 (by norm_num)
  have e : p18Q ((98 : ℕ) : ℤ) = 28688 := by decide
  rewrite [e] at h
  omega

theorem p18_c99 : (ball 99).card = 14639 := by
  have h := p18_cardQ 99 (by norm_num)
  have e : p18Q ((99 : ℕ) : ℤ) = 29278 := by decide
  rewrite [e] at h
  omega

theorem p18_c100 : (ball 100).card = 14960 := by
  have h := p18_cardQ 100 (by norm_num)
  have e : p18Q ((100 : ℕ) : ℤ) = 29920 := by decide
  rewrite [e] at h
  omega

theorem p18_c101 : (ball 101).card = 15264 := by
  have h := p18_cardQ 101 (by norm_num)
  have e : p18Q ((101 : ℕ) : ℤ) = 30528 := by decide
  rewrite [e] at h
  omega

theorem p18_c102 : (ball 102).card = 15549 := by
  have h := p18_cardQ 102 (by norm_num)
  have e : p18Q ((102 : ℕ) : ℤ) = 31098 := by decide
  rewrite [e] at h
  omega

theorem p18_c103 : (ball 103).card = 15838 := by
  have h := p18_cardQ 103 (by norm_num)
  have e : p18Q ((103 : ℕ) : ℤ) = 31676 := by decide
  rewrite [e] at h
  omega

theorem p18_c104 : (ball 104).card = 16147 := by
  have h := p18_cardQ 104 (by norm_num)
  have e : p18Q ((104 : ℕ) : ℤ) = 32294 := by decide
  rewrite [e] at h
  omega

theorem p18_c105 : (ball 105).card = 16483 := by
  have h := p18_cardQ 105 (by norm_num)
  have e : p18Q ((105 : ℕ) : ℤ) = 32966 := by decide
  rewrite [e] at h
  omega

theorem p18_c106 : (ball 106).card = 16804 := by
  have h := p18_cardQ 106 (by norm_num)
  have e : p18Q ((106 : ℕ) : ℤ) = 33608 := by decide
  rewrite [e] at h
  omega

theorem p18_c107 : (ball 107).card = 17103 := by
  have h := p18_cardQ 107 (by norm_num)
  have e : p18Q ((107 : ℕ) : ℤ) = 34206 := by decide
  rewrite [e] at h
  omega

theorem p18_c108 : (ball 108).card = 17406 := by
  have h := p18_cardQ 108 (by norm_num)
  have e : p18Q ((108 : ℕ) : ℤ) = 34812 := by decide
  rewrite [e] at h
  omega

theorem p18_c109 : (ball 109).card = 17732 := by
  have h := p18_cardQ 109 (by norm_num)
  have e : p18Q ((109 : ℕ) : ℤ) = 35464 := by decide
  rewrite [e] at h
  omega

theorem p18_c110 : (ball 110).card = 18083 := by
  have h := p18_cardQ 110 (by norm_num)
  have e : p18Q ((110 : ℕ) : ℤ) = 36166 := by decide
  rewrite [e] at h
  omega

theorem p18_c111 : (ball 111).card = 18418 := by
  have h := p18_cardQ 111 (by norm_num)
  have e : p18Q ((111 : ℕ) : ℤ) = 36836 := by decide
  rewrite [e] at h
  omega

theorem p18_c112 : (ball 112).card = 18731 := by
  have h := p18_cardQ 112 (by norm_num)
  have e : p18Q ((112 : ℕ) : ℤ) = 37462 := by decide
  rewrite [e] at h
  omega

theorem p18_c113 : (ball 113).card = 19047 := by
  have h := p18_cardQ 113 (by norm_num)
  have e : p18Q ((113 : ℕ) : ℤ) = 38094 := by decide
  rewrite [e] at h
  omega

theorem p18_c114 : (ball 114).card = 19388 := by
  have h := p18_cardQ 114 (by norm_num)
  have e : p18Q ((114 : ℕ) : ℤ) = 38776 := by decide
  rewrite [e] at h
  omega

theorem p18_c115 : (ball 115).card = 19755 := by
  have h := p18_cardQ 115 (by norm_num)
  have e : p18Q ((115 : ℕ) : ℤ) = 39510 := by decide
  rewrite [e] at h
  omega

theorem p18_c116 : (ball 116).card = 20106 := by
  have h := p18_cardQ 116 (by norm_num)
  have e : p18Q ((116 : ℕ) : ℤ) = 40212 := by decide
  rewrite [e] at h
  omega

theorem p18_c117 : (ball 117).card = 20434 := by
  have h := p18_cardQ 117 (by norm_num)
  have e : p18Q ((117 : ℕ) : ℤ) = 40868 := by decide
  rewrite [e] at h
  omega

theorem p18_c118 : (ball 118).card = 20763 := by
  have h := p18_cardQ 118 (by norm_num)
  have e : p18Q ((118 : ℕ) : ℤ) = 41526 := by decide
  rewrite [e] at h
  omega

theorem p18_c119 : (ball 119).card = 21120 := by
  have h := p18_cardQ 119 (by norm_num)
  have e : p18Q ((119 : ℕ) : ℤ) = 42240 := by decide
  rewrite [e] at h
  omega

theorem p18_c120 : (ball 120).card = 21503 := by
  have h := p18_cardQ 120 (by norm_num)
  have e : p18Q ((120 : ℕ) : ℤ) = 43006 := by decide
  rewrite [e] at h
  omega

theorem p18_c121 : (ball 121).card = 21867 := by
  have h := p18_cardQ 121 (by norm_num)
  have e : p18Q ((121 : ℕ) : ℤ) = 43734 := by decide
  rewrite [e] at h
  omega

theorem p18_c122 : (ball 122).card = 22210 := by
  have h := p18_cardQ 122 (by norm_num)
  have e : p18Q ((122 : ℕ) : ℤ) = 44420 := by decide
  rewrite [e] at h
  omega

theorem p18_c123 : (ball 123).card = 22553 := by
  have h := p18_cardQ 123 (by norm_num)
  have e : p18Q ((123 : ℕ) : ℤ) = 45106 := by decide
  rewrite [e] at h
  omega

theorem p18_c124 : (ball 124).card = 22924 := by
  have h := p18_cardQ 124 (by norm_num)
  have e : p18Q ((124 : ℕ) : ℤ) = 45848 := by decide
  rewrite [e] at h
  omega

theorem p18_c125 : (ball 125).card = 23324 := by
  have h := p18_cardQ 125 (by norm_num)
  have e : p18Q ((125 : ℕ) : ℤ) = 46648 := by decide
  rewrite [e] at h
  omega

theorem p18_c126 : (ball 126).card = 23703 := by
  have h := p18_cardQ 126 (by norm_num)
  have e : p18Q ((126 : ℕ) : ℤ) = 47406 := by decide
  rewrite [e] at h
  omega

theorem p18_c127 : (ball 127).card = 24060 := by
  have h := p18_cardQ 127 (by norm_num)
  have e : p18Q ((127 : ℕ) : ℤ) = 48120 := by decide
  rewrite [e] at h
  omega

theorem p18_c128 : (ball 128).card = 24417 := by
  have h := p18_cardQ 128 (by norm_num)
  have e : p18Q ((128 : ℕ) : ℤ) = 48834 := by decide
  rewrite [e] at h
  omega

theorem p18_c129 : (ball 129).card = 24803 := by
  have h := p18_cardQ 129 (by norm_num)
  have e : p18Q ((129 : ℕ) : ℤ) = 49606 := by decide
  rewrite [e] at h
  omega

theorem p18_c130 : (ball 130).card = 25220 := by
  have h := p18_cardQ 130 (by norm_num)
  have e : p18Q ((130 : ℕ) : ℤ) = 50440 := by decide
  rewrite [e] at h
  omega

theorem p18_c131 : (ball 131).card = 25613 := by
  have h := p18_cardQ 131 (by norm_num)
  have e : p18Q ((131 : ℕ) : ℤ) = 51226 := by decide
  rewrite [e] at h
  omega

theorem p18_c132 : (ball 132).card = 25984 := by
  have h := p18_cardQ 132 (by norm_num)
  have e : p18Q ((132 : ℕ) : ℤ) = 51968 := by decide
  rewrite [e] at h
  omega

theorem p18_c133 : (ball 133).card = 26356 := by
  have h := p18_cardQ 133 (by norm_num)
  have e : p18Q ((133 : ℕ) : ℤ) = 52712 := by decide
  rewrite [e] at h
  omega

theorem p18_c134 : (ball 134).card = 26755 := by
  have h := p18_cardQ 134 (by norm_num)
  have e : p18Q ((134 : ℕ) : ℤ) = 53510 := by decide
  rewrite [e] at h
  omega

theorem p18_c135 : (ball 135).card = 27188 := by
  have h := p18_cardQ 135 (by norm_num)
  have e : p18Q ((135 : ℕ) : ℤ) = 54376 := by decide
  rewrite [e] at h
  omega

theorem p18_c136 : (ball 136).card = 27597 := by
  have h := p18_cardQ 136 (by norm_num)
  have e : p18Q ((136 : ℕ) : ℤ) = 55194 := by decide
  rewrite [e] at h
  omega

theorem p18_c137 : (ball 137).card = 27981 := by
  have h := p18_cardQ 137 (by norm_num)
  have e : p18Q ((137 : ℕ) : ℤ) = 55962 := by decide
  rewrite [e] at h
  omega

theorem p18_c138 : (ball 138).card = 28368 := by
  have h := p18_cardQ 138 (by norm_num)
  have e : p18Q ((138 : ℕ) : ℤ) = 56736 := by decide
  rewrite [e] at h
  omega

theorem p18_c139 : (ball 139).card = 28783 := by
  have h := p18_cardQ 139 (by norm_num)
  have e : p18Q ((139 : ℕ) : ℤ) = 57566 := by decide
  rewrite [e] at h
  omega

theorem p18_c140 : (ball 140).card = 29232 := by
  have h := p18_cardQ 140 (by norm_num)
  have e : p18Q ((140 : ℕ) : ℤ) = 58464 := by decide
  rewrite [e] at h
  omega

theorem p18_c141 : (ball 141).card = 29656 := by
  have h := p18_cardQ 141 (by norm_num)
  have e : p18Q ((141 : ℕ) : ℤ) = 59312 := by decide
  rewrite [e] at h
  omega

theorem p18_c142 : (ball 142).card = 30053 := by
  have h := p18_cardQ 142 (by norm_num)
  have e : p18Q ((142 : ℕ) : ℤ) = 60106 := by decide
  rewrite [e] at h
  omega

theorem p18_c143 : (ball 143).card = 30454 := by
  have h := p18_cardQ 143 (by norm_num)
  have e : p18Q ((143 : ℕ) : ℤ) = 60908 := by decide
  rewrite [e] at h
  omega

theorem p18_c144 : (ball 144).card = 30883 := by
  have h := p18_cardQ 144 (by norm_num)
  have e : p18Q ((144 : ℕ) : ℤ) = 61766 := by decide
  rewrite [e] at h
  omega

theorem p18_c145 : (ball 145).card = 31347 := by
  have h := p18_cardQ 145 (by norm_num)
  have e : p18Q ((145 : ℕ) : ℤ) = 62694 := by decide
  rewrite [e] at h
  omega

theorem p18_c146 : (ball 146).card = 31788 := by
  have h := p18_cardQ 146 (by norm_num)
  have e : p18Q ((146 : ℕ) : ℤ) = 63576 := by decide
  rewrite [e] at h
  omega

theorem p18_c147 : (ball 147).card = 32199 := by
  have h := p18_cardQ 147 (by norm_num)
  have e : p18Q ((147 : ℕ) : ℤ) = 64398 := by decide
  rewrite [e] at h
  omega

theorem p18_c148 : (ball 148).card = 32614 := by
  have h := p18_cardQ 148 (by norm_num)
  have e : p18Q ((148 : ℕ) : ℤ) = 65228 := by decide
  rewrite [e] at h
  omega

theorem p18_c149 : (ball 149).card = 33060 := by
  have h := p18_cardQ 149 (by norm_num)
  have e : p18Q ((149 : ℕ) : ℤ) = 66120 := by decide
  rewrite [e] at h
  omega

theorem p18_c150 : (ball 150).card = 33539 := by
  have h := p18_cardQ 150 (by norm_num)
  have e : p18Q ((150 : ℕ) : ℤ) = 67078 := by decide
  rewrite [e] at h
  omega

theorem p18_c151 : (ball 151).card = 33994 := by
  have h := p18_cardQ 151 (by norm_num)
  have e : p18Q ((151 : ℕ) : ℤ) = 67988 := by decide
  rewrite [e] at h
  omega

theorem p18_c152 : (ball 152).card = 34419 := by
  have h := p18_cardQ 152 (by norm_num)
  have e : p18Q ((152 : ℕ) : ℤ) = 68838 := by decide
  rewrite [e] at h
  omega

theorem p18_c153 : (ball 153).card = 34847 := by
  have h := p18_cardQ 153 (by norm_num)
  have e : p18Q ((153 : ℕ) : ℤ) = 69694 := by decide
  rewrite [e] at h
  omega

theorem p18_c154 : (ball 154).card = 35308 := by
  have h := p18_cardQ 154 (by norm_num)
  have e : p18Q ((154 : ℕ) : ℤ) = 70616 := by decide
  rewrite [e] at h
  omega

theorem p18_c155 : (ball 155).card = 35803 := by
  have h := p18_cardQ 155 (by norm_num)
  have e : p18Q ((155 : ℕ) : ℤ) = 71606 := by decide
  rewrite [e] at h
  omega

theorem p18_c156 : (ball 156).card = 36274 := by
  have h := p18_cardQ 156 (by norm_num)
  have e : p18Q ((156 : ℕ) : ℤ) = 72548 := by decide
  rewrite [e] at h
  omega

theorem p18_c157 : (ball 157).card = 36714 := by
  have h := p18_cardQ 157 (by norm_num)
  have e : p18Q ((157 : ℕ) : ℤ) = 73428 := by decide
  rewrite [e] at h
  omega

theorem p18_c158 : (ball 158).card = 37155 := by
  have h := p18_cardQ 158 (by norm_num)
  have e : p18Q ((158 : ℕ) : ℤ) = 74310 := by decide
  rewrite [e] at h
  omega

theorem p18_c159 : (ball 159).card = 37632 := by
  have h := p18_cardQ 159 (by norm_num)
  have e : p18Q ((159 : ℕ) : ℤ) = 75264 := by decide
  rewrite [e] at h
  omega

theorem p18_c160 : (ball 160).card = 38143 := by
  have h := p18_cardQ 160 (by norm_num)
  have e : p18Q ((160 : ℕ) : ℤ) = 76286 := by decide
  rewrite [e] at h
  omega

theorem p18_c161 : (ball 161).card = 38627 := by
  have h := p18_cardQ 161 (by norm_num)
  have e : p18Q ((161 : ℕ) : ℤ) = 77254 := by decide
  rewrite [e] at h
  omega

theorem p18_c162 : (ball 162).card = 39082 := by
  have h := p18_cardQ 162 (by norm_num)
  have e : p18Q ((162 : ℕ) : ℤ) = 78164 := by decide
  rewrite [e] at h
  omega

theorem p18_c163 : (ball 163).card = 39537 := by
  have h := p18_cardQ 163 (by norm_num)
  have e : p18Q ((163 : ℕ) : ℤ) = 79074 := by decide
  rewrite [e] at h
  omega

theorem p18_c164 : (ball 164).card = 40028 := by
  have h := p18_cardQ 164 (by norm_num)
  have e : p18Q ((164 : ℕ) : ℤ) = 80056 := by decide
  rewrite [e] at h
  omega

theorem p18_c165 : (ball 165).card = 40556 := by
  have h := p18_cardQ 165 (by norm_num)
  have e : p18Q ((165 : ℕ) : ℤ) = 81112 := by decide
  rewrite [e] at h
  omega

theorem p18_c166 : (ball 166).card = 41055 := by
  have h := p18_cardQ 166 (by norm_num)
  have e : p18Q ((166 : ℕ) : ℤ) = 82110 := by decide
  rewrite [e] at h
  omega

theorem p18_c167 : (ball 167).card = 41524 := by
  have h := p18_cardQ 167 (by norm_num)
  have e : p18Q ((167 : ℕ) : ℤ) = 83048 := by decide
  rewrite [e] at h
  omega

theorem p18_c168 : (ball 168).card = 41993 := by
  have h := p18_cardQ 168 (by norm_num)
  have e : p18Q ((168 : ℕ) : ℤ) = 83986 := by decide
  rewrite [e] at h
  omega

theorem p18_c169 : (ball 169).card = 42499 := by
  have h := p18_cardQ 169 (by norm_num)
  have e : p18Q ((169 : ℕ) : ℤ) = 84998 := by decide
  rewrite [e] at h
  omega

theorem p18_c170 : (ball 170).card = 43044 := by
  have h := p18_cardQ 170 (by norm_num)
  have e : p18Q ((170 : ℕ) : ℤ) = 86088 := by decide
  rewrite [e] at h
  omega

theorem p18_c171 : (ball 171).card = 43557 := by
  have h := p18_cardQ 171 (by norm_num)
  have e : p18Q ((171 : ℕ) : ℤ) = 87114 := by decide
  rewrite [e] at h
  omega

theorem p18_c172 : (ball 172).card = 44040 := by
  have h := p18_cardQ 172 (by norm_num)
  have e : p18Q ((172 : ℕ) : ℤ) = 88080 := by decide
  rewrite [e] at h
  omega

theorem p18_c173 : (ball 173).card = 44524 := by
  have h := p18_cardQ 173 (by norm_num)
  have e : p18Q ((173 : ℕ) : ℤ) = 89048 := by decide
  rewrite [e] at h
  omega

theorem p18_c174 : (ball 174).card = 45043 := by
  have h := p18_cardQ 174 (by norm_num)
  have e : p18Q ((174 : ℕ) : ℤ) = 90086 := by decide
  rewrite [e] at h
  omega

theorem p18_c175 : (ball 175).card = 45604 := by
  have h := p18_cardQ 175 (by norm_num)
  have e : p18Q ((175 : ℕ) : ℤ) = 91208 := by decide
  rewrite [e] at h
  omega

theorem p18_c176 : (ball 176).card = 46133 := by
  have h := p18_cardQ 176 (by norm_num)
  have e : p18Q ((176 : ℕ) : ℤ) = 92266 := by decide
  rewrite [e] at h
  omega

theorem p18_c177 : (ball 177).card = 46629 := by
  have h := p18_cardQ 177 (by norm_num)
  have e : p18Q ((177 : ℕ) : ℤ) = 93258 := by decide
  rewrite [e] at h
  omega

theorem p18_c178 : (ball 178).card = 47128 := by
  have h := p18_cardQ 178 (by norm_num)
  have e : p18Q ((178 : ℕ) : ℤ) = 94256 := by decide
  rewrite [e] at h
  omega

theorem p18_c179 : (ball 179).card = 47663 := by
  have h := p18_cardQ 179 (by norm_num)
  have e : p18Q ((179 : ℕ) : ℤ) = 95326 := by decide
  rewrite [e] at h
  omega

theorem p18_c180 : (ball 180).card = 48240 := by
  have h := p18_cardQ 180 (by norm_num)
  have e : p18Q ((180 : ℕ) : ℤ) = 96480 := by decide
  rewrite [e] at h
  omega

theorem p18_c181 : (ball 181).card = 48784 := by
  have h := p18_cardQ 181 (by norm_num)
  have e : p18Q ((181 : ℕ) : ℤ) = 97568 := by decide
  rewrite [e] at h
  omega

theorem p18_c182 : (ball 182).card = 49293 := by
  have h := p18_cardQ 182 (by norm_num)
  have e : p18Q ((182 : ℕ) : ℤ) = 98586 := by decide
  rewrite [e] at h
  omega

theorem p18_c183 : (ball 183).card = 49806 := by
  have h := p18_cardQ 183 (by norm_num)
  have e : p18Q ((183 : ℕ) : ℤ) = 99612 := by decide
  rewrite [e] at h
  omega

theorem p18_c184 : (ball 184).card = 50355 := by
  have h := p18_cardQ 184 (by norm_num)
  have e : p18Q ((184 : ℕ) : ℤ) = 100710 := by decide
  rewrite [e] at h
  omega

theorem p18_c185 : (ball 185).card = 50947 := by
  have h := p18_cardQ 185 (by norm_num)
  have e : p18Q ((185 : ℕ) : ℤ) = 101894 := by decide
  rewrite [e] at h
  omega

theorem p18_c186 : (ball 186).card = 51508 := by
  have h := p18_cardQ 186 (by norm_num)
  have e : p18Q ((186 : ℕ) : ℤ) = 103016 := by decide
  rewrite [e] at h
  omega

theorem p18_c187 : (ball 187).card = 52031 := by
  have h := p18_cardQ 187 (by norm_num)
  have e : p18Q ((187 : ℕ) : ℤ) = 104062 := by decide
  rewrite [e] at h
  omega

theorem p18_c188 : (ball 188).card = 52558 := by
  have h := p18_cardQ 188 (by norm_num)
  have e : p18Q ((188 : ℕ) : ℤ) = 105116 := by decide
  rewrite [e] at h
  omega

theorem p18_c189 : (ball 189).card = 53124 := by
  have h := p18_cardQ 189 (by norm_num)
  have e : p18Q ((189 : ℕ) : ℤ) = 106248 := by decide
  rewrite [e] at h
  omega

theorem p18_c190 : (ball 190).card = 53731 := by
  have h := p18_cardQ 190 (by norm_num)
  have e : p18Q ((190 : ℕ) : ℤ) = 107462 := by decide
  rewrite [e] at h
  omega

theorem p18_c191 : (ball 191).card = 54306 := by
  have h := p18_cardQ 191 (by norm_num)
  have e : p18Q ((191 : ℕ) : ℤ) = 108612 := by decide
  rewrite [e] at h
  omega

theorem p18_c192 : (ball 192).card = 54843 := by
  have h := p18_cardQ 192 (by norm_num)
  have e : p18Q ((192 : ℕ) : ℤ) = 109686 := by decide
  rewrite [e] at h
  omega

theorem p18_c193 : (ball 193).card = 55383 := by
  have h := p18_cardQ 193 (by norm_num)
  have e : p18Q ((193 : ℕ) : ℤ) = 110766 := by decide
  rewrite [e] at h
  omega

theorem p18_c194 : (ball 194).card = 55964 := by
  have h := p18_cardQ 194 (by norm_num)
  have e : p18Q ((194 : ℕ) : ℤ) = 111928 := by decide
  rewrite [e] at h
  omega

theorem p18_c195 : (ball 195).card = 56587 := by
  have h := p18_cardQ 195 (by norm_num)
  have e : p18Q ((195 : ℕ) : ℤ) = 113174 := by decide
  rewrite [e] at h
  omega

theorem p18_c196 : (ball 196).card = 57178 := by
  have h := p18_cardQ 196 (by norm_num)
  have e : p18Q ((196 : ℕ) : ℤ) = 114356 := by decide
  rewrite [e] at h
  omega

theorem p18_c197 : (ball 197).card = 57730 := by
  have h := p18_cardQ 197 (by norm_num)
  have e : p18Q ((197 : ℕ) : ℤ) = 115460 := by decide
  rewrite [e] at h
  omega

theorem p18_c198 : (ball 198).card = 58283 := by
  have h := p18_cardQ 198 (by norm_num)
  have e : p18Q ((198 : ℕ) : ℤ) = 116566 := by decide
  rewrite [e] at h
  omega

theorem p18_c199 : (ball 199).card = 58880 := by
  have h := p18_cardQ 199 (by norm_num)
  have e : p18Q ((199 : ℕ) : ℤ) = 117760 := by decide
  rewrite [e] at h
  omega

theorem p18_c200 : (ball 200).card = 59519 := by
  have h := p18_cardQ 200 (by norm_num)
  have e : p18Q ((200 : ℕ) : ℤ) = 119038 := by decide
  rewrite [e] at h
  omega

theorem p18_c201 : (ball 201).card = 60123 := by
  have h := p18_cardQ 201 (by norm_num)
  have e : p18Q ((201 : ℕ) : ℤ) = 120246 := by decide
  rewrite [e] at h
  omega

theorem p18_c202 : (ball 202).card = 60690 := by
  have h := p18_cardQ 202 (by norm_num)
  have e : p18Q ((202 : ℕ) : ℤ) = 121380 := by decide
  rewrite [e] at h
  omega

theorem p18_c203 : (ball 203).card = 61257 := by
  have h := p18_cardQ 203 (by norm_num)
  have e : p18Q ((203 : ℕ) : ℤ) = 122514 := by decide
  rewrite [e] at h
  omega

theorem p18_c204 : (ball 204).card = 61868 := by
  have h := p18_cardQ 204 (by norm_num)
  have e : p18Q ((204 : ℕ) : ℤ) = 123736 := by decide
  rewrite [e] at h
  omega

theorem p18_c205 : (ball 205).card = 62524 := by
  have h := p18_cardQ 205 (by norm_num)
  have e : p18Q ((205 : ℕ) : ℤ) = 125048 := by decide
  rewrite [e] at h
  omega

theorem p18_c206 : (ball 206).card = 63143 := by
  have h := p18_cardQ 206 (by norm_num)
  have e : p18Q ((206 : ℕ) : ℤ) = 126286 := by decide
  rewrite [e] at h
  omega

theorem p18_c207 : (ball 207).card = 63724 := by
  have h := p18_cardQ 207 (by norm_num)
  have e : p18Q ((207 : ℕ) : ℤ) = 127448 := by decide
  rewrite [e] at h
  omega

theorem p18_c208 : (ball 208).card = 64305 := by
  have h := p18_cardQ 208 (by norm_num)
  have e : p18Q ((208 : ℕ) : ℤ) = 128610 := by decide
  rewrite [e] at h
  omega

theorem p18_c209 : (ball 209).card = 64931 := by
  have h := p18_cardQ 209 (by norm_num)
  have e : p18Q ((209 : ℕ) : ℤ) = 129862 := by decide
  rewrite [e] at h
  omega

theorem p18_c210 : (ball 210).card = 65604 := by
  have h := p18_cardQ 210 (by norm_num)
  have e : p18Q ((210 : ℕ) : ℤ) = 131208 := by decide
  rewrite [e] at h
  omega

theorem p18_c211 : (ball 211).card = 66237 := by
  have h := p18_cardQ 211 (by norm_num)
  have e : p18Q ((211 : ℕ) : ℤ) = 132474 := by decide
  rewrite [e] at h
  omega

theorem p18_c212 : (ball 212).card = 66832 := by
  have h := p18_cardQ 212 (by norm_num)
  have e : p18Q ((212 : ℕ) : ℤ) = 133664 := by decide
  rewrite [e] at h
  omega

theorem p18_c213 : (ball 213).card = 67428 := by
  have h := p18_cardQ 213 (by norm_num)
  have e : p18Q ((213 : ℕ) : ℤ) = 134856 := by decide
  rewrite [e] at h
  omega

theorem p18_c214 : (ball 214).card = 68067 := by
  have h := p18_cardQ 214 (by norm_num)
  have e : p18Q ((214 : ℕ) : ℤ) = 136134 := by decide
  rewrite [e] at h
  omega

theorem p18_c215 : (ball 215).card = 68756 := by
  have h := p18_cardQ 215 (by norm_num)
  have e : p18Q ((215 : ℕ) : ℤ) = 137512 := by decide
  rewrite [e] at h
  omega

theorem p18_c216 : (ball 216).card = 69405 := by
  have h := p18_cardQ 216 (by norm_num)
  have e : p18Q ((216 : ℕ) : ℤ) = 138810 := by decide
  rewrite [e] at h
  omega

theorem p18_c217 : (ball 217).card = 70013 := by
  have h := p18_cardQ 217 (by norm_num)
  have e : p18Q ((217 : ℕ) : ℤ) = 140026 := by decide
  rewrite [e] at h
  omega

theorem p18_c218 : (ball 218).card = 70624 := by
  have h := p18_cardQ 218 (by norm_num)
  have e : p18Q ((218 : ℕ) : ℤ) = 141248 := by decide
  rewrite [e] at h
  omega

theorem p18_c219 : (ball 219).card = 71279 := by
  have h := p18_cardQ 219 (by norm_num)
  have e : p18Q ((219 : ℕ) : ℤ) = 142558 := by decide
  rewrite [e] at h
  omega

theorem p18_c220 : (ball 220).card = 71984 := by
  have h := p18_cardQ 220 (by norm_num)
  have e : p18Q ((220 : ℕ) : ℤ) = 143968 := by decide
  rewrite [e] at h
  omega

theorem p18_c221 : (ball 221).card = 72648 := by
  have h := p18_cardQ 221 (by norm_num)
  have e : p18Q ((221 : ℕ) : ℤ) = 145296 := by decide
  rewrite [e] at h
  omega

theorem p18_c222 : (ball 222).card = 73269 := by
  have h := p18_cardQ 222 (by norm_num)
  have e : p18Q ((222 : ℕ) : ℤ) = 146538 := by decide
  rewrite [e] at h
  omega

theorem p18_c223 : (ball 223).card = 73894 := by
  have h := p18_cardQ 223 (by norm_num)
  have e : p18Q ((223 : ℕ) : ℤ) = 147788 := by decide
  rewrite [e] at h
  omega

theorem p18_c224 : (ball 224).card = 74563 := by
  have h := p18_cardQ 224 (by norm_num)
  have e : p18Q ((224 : ℕ) : ℤ) = 149126 := by decide
  rewrite [e] at h
  omega

theorem p18_c225 : (ball 225).card = 75283 := by
  have h := p18_cardQ 225 (by norm_num)
  have e : p18Q ((225 : ℕ) : ℤ) = 150566 := by decide
  rewrite [e] at h
  omega

theorem p18_c226 : (ball 226).card = 75964 := by
  have h := p18_cardQ 226 (by norm_num)
  have e : p18Q ((226 : ℕ) : ℤ) = 151928 := by decide
  rewrite [e] at h
  omega

theorem p18_c227 : (ball 227).card = 76599 := by
  have h := p18_cardQ 227 (by norm_num)
  have e : p18Q ((227 : ℕ) : ℤ) = 153198 := by decide
  rewrite [e] at h
  omega

theorem p18_c228 : (ball 228).card = 77238 := by
  have h := p18_cardQ 228 (by norm_num)
  have e : p18Q ((228 : ℕ) : ℤ) = 154476 := by decide
  rewrite [e] at h
  omega

theorem p18_c229 : (ball 229).card = 77924 := by
  have h := p18_cardQ 229 (by norm_num)
  have e : p18Q ((229 : ℕ) : ℤ) = 155848 := by decide
  rewrite [e] at h
  omega

theorem p18_c230 : (ball 230).card = 78659 := by
  have h := p18_cardQ 230 (by norm_num)
  have e : p18Q ((230 : ℕ) : ℤ) = 157318 := by decide
  rewrite [e] at h
  omega

theorem p18_c231 : (ball 231).card = 79354 := by
  have h := p18_cardQ 231 (by norm_num)
  have e : p18Q ((231 : ℕ) : ℤ) = 158708 := by decide
  rewrite [e] at h
  omega

theorem p18_c232 : (ball 232).card = 80003 := by
  have h := p18_cardQ 232 (by norm_num)
  have e : p18Q ((232 : ℕ) : ℤ) = 160006 := by decide
  rewrite [e] at h
  omega

theorem p18_c233 : (ball 233).card = 80655 := by
  have h := p18_cardQ 233 (by norm_num)
  have e : p18Q ((233 : ℕ) : ℤ) = 161310 := by decide
  rewrite [e] at h
  omega

theorem p18_c234 : (ball 234).card = 81356 := by
  have h := p18_cardQ 234 (by norm_num)
  have e : p18Q ((234 : ℕ) : ℤ) = 162712 := by decide
  rewrite [e] at h
  omega

theorem p18_c235 : (ball 235).card = 82107 := by
  have h := p18_cardQ 235 (by norm_num)
  have e : p18Q ((235 : ℕ) : ℤ) = 164214 := by decide
  rewrite [e] at h
  omega

theorem p18_c236 : (ball 236).card = 82818 := by
  have h := p18_cardQ 236 (by norm_num)
  have e : p18Q ((236 : ℕ) : ℤ) = 165636 := by decide
  rewrite [e] at h
  omega

theorem p18_c237 : (ball 237).card = 83482 := by
  have h := p18_cardQ 237 (by norm_num)
  have e : p18Q ((237 : ℕ) : ℤ) = 166964 := by decide
  rewrite [e] at h
  omega

theorem p18_c238 : (ball 238).card = 84147 := by
  have h := p18_cardQ 238 (by norm_num)
  have e : p18Q ((238 : ℕ) : ℤ) = 168294 := by decide
  rewrite [e] at h
  omega

theorem p18_c239 : (ball 239).card = 84864 := by
  have h := p18_cardQ 239 (by norm_num)
  have e : p18Q ((239 : ℕ) : ℤ) = 169728 := by decide
  rewrite [e] at h
  omega

theorem p18_c240 : (ball 240).card = 85631 := by
  have h := p18_cardQ 240 (by norm_num)
  have e : p18Q ((240 : ℕ) : ℤ) = 171262 := by decide
  rewrite [e] at h
  omega

theorem p18_c241 : (ball 241).card = 86355 := by
  have h := p18_cardQ 241 (by norm_num)
  have e : p18Q ((241 : ℕ) : ℤ) = 172710 := by decide
  rewrite [e] at h
  omega

theorem p18_c242 : (ball 242).card = 87034 := by
  have h := p18_cardQ 242 (by norm_num)
  have e : p18Q ((242 : ℕ) : ℤ) = 174068 := by decide
  rewrite [e] at h
  omega

theorem p18_c243 : (ball 243).card = 87713 := by
  have h := p18_cardQ 243 (by norm_num)
  have e : p18Q ((243 : ℕ) : ℤ) = 175426 := by decide
  rewrite [e] at h
  omega

theorem p18_c244 : (ball 244).card = 88444 := by
  have h := p18_cardQ 244 (by norm_num)
  have e : p18Q ((244 : ℕ) : ℤ) = 176888 := by decide
  rewrite [e] at h
  omega

theorem p18_c245 : (ball 245).card = 89228 := by
  have h := p18_cardQ 245 (by norm_num)
  have e : p18Q ((245 : ℕ) : ℤ) = 178456 := by decide
  rewrite [e] at h
  omega

theorem p18_c246 : (ball 246).card = 89967 := by
  have h := p18_cardQ 246 (by norm_num)
  have e : p18Q ((246 : ℕ) : ℤ) = 179934 := by decide
  rewrite [e] at h
  omega

theorem p18_c247 : (ball 247).card = 90660 := by
  have h := p18_cardQ 247 (by norm_num)
  have e : p18Q ((247 : ℕ) : ℤ) = 181320 := by decide
  rewrite [e] at h
  omega

theorem p18_c248 : (ball 248).card = 91353 := by
  have h := p18_cardQ 248 (by norm_num)
  have e : p18Q ((248 : ℕ) : ℤ) = 182706 := by decide
  rewrite [e] at h
  omega

theorem p18_c249 : (ball 249).card = 92099 := by
  have h := p18_cardQ 249 (by norm_num)
  have e : p18Q ((249 : ℕ) : ℤ) = 184198 := by decide
  rewrite [e] at h
  omega

theorem p18_c250 : (ball 250).card = 92900 := by
  have h := p18_cardQ 250 (by norm_num)
  have e : p18Q ((250 : ℕ) : ℤ) = 185800 := by decide
  rewrite [e] at h
  omega

theorem p18_c251 : (ball 251).card = 93653 := by
  have h := p18_cardQ 251 (by norm_num)
  have e : p18Q ((251 : ℕ) : ℤ) = 187306 := by decide
  rewrite [e] at h
  omega

theorem p18_c252 : (ball 252).card = 94360 := by
  have h := p18_cardQ 252 (by norm_num)
  have e : p18Q ((252 : ℕ) : ℤ) = 188720 := by decide
  rewrite [e] at h
  omega

theorem p18_c253 : (ball 253).card = 95068 := by
  have h := p18_cardQ 253 (by norm_num)
  have e : p18Q ((253 : ℕ) : ℤ) = 190136 := by decide
  rewrite [e] at h
  omega

theorem p18_c254 : (ball 254).card = 95827 := by
  have h := p18_cardQ 254 (by norm_num)
  have e : p18Q ((254 : ℕ) : ℤ) = 191654 := by decide
  rewrite [e] at h
  omega

theorem p18_c255 : (ball 255).card = 96644 := by
  have h := p18_cardQ 255 (by norm_num)
  have e : p18Q ((255 : ℕ) : ℤ) = 193288 := by decide
  rewrite [e] at h
  omega

theorem p18_c256 : (ball 256).card = 97413 := by
  have h := p18_cardQ 256 (by norm_num)
  have e : p18Q ((256 : ℕ) : ℤ) = 194826 := by decide
  rewrite [e] at h
  omega

theorem p18_c257 : (ball 257).card = 98133 := by
  have h := p18_cardQ 257 (by norm_num)
  have e : p18Q ((257 : ℕ) : ℤ) = 196266 := by decide
  rewrite [e] at h
  omega

theorem p18_c258 : (ball 258).card = 98856 := by
  have h := p18_cardQ 258 (by norm_num)
  have e : p18Q ((258 : ℕ) : ℤ) = 197712 := by decide
  rewrite [e] at h
  omega

theorem p18_c259 : (ball 259).card = 99631 := by
  have h := p18_cardQ 259 (by norm_num)
  have e : p18Q ((259 : ℕ) : ℤ) = 199262 := by decide
  rewrite [e] at h
  omega

theorem p18_c260 : (ball 260).card = 100464 := by
  have h := p18_cardQ 260 (by norm_num)
  have e : p18Q ((260 : ℕ) : ℤ) = 200928 := by decide
  rewrite [e] at h
  omega

theorem p18_c261 : (ball 261).card = 101248 := by
  have h := p18_cardQ 261 (by norm_num)
  have e : p18Q ((261 : ℕ) : ℤ) = 202496 := by decide
  rewrite [e] at h
  omega

theorem p18_c262 : (ball 262).card = 101981 := by
  have h := p18_cardQ 262 (by norm_num)
  have e : p18Q ((262 : ℕ) : ℤ) = 203962 := by decide
  rewrite [e] at h
  omega

theorem p18_c263 : (ball 263).card = 102718 := by
  have h := p18_cardQ 263 (by norm_num)
  have e : p18Q ((263 : ℕ) : ℤ) = 205436 := by decide
  rewrite [e] at h
  omega

theorem p18_c264 : (ball 264).card = 103507 := by
  have h := p18_cardQ 264 (by norm_num)
  have e : p18Q ((264 : ℕ) : ℤ) = 207014 := by decide
  rewrite [e] at h
  omega

theorem p18_c265 : (ball 265).card = 104355 := by
  have h := p18_cardQ 265 (by norm_num)
  have e : p18Q ((265 : ℕ) : ℤ) = 208710 := by decide
  rewrite [e] at h
  omega

theorem p18_c266 : (ball 266).card = 105156 := by
  have h := p18_cardQ 266 (by norm_num)
  have e : p18Q ((266 : ℕ) : ℤ) = 210312 := by decide
  rewrite [e] at h
  omega

theorem p18_c267 : (ball 267).card = 105903 := by
  have h := p18_cardQ 267 (by norm_num)
  have e : p18Q ((267 : ℕ) : ℤ) = 211806 := by decide
  rewrite [e] at h
  omega

theorem p18_c268 : (ball 268).card = 106654 := by
  have h := p18_cardQ 268 (by norm_num)
  have e : p18Q ((268 : ℕ) : ℤ) = 213308 := by decide
  rewrite [e] at h
  omega

theorem p18_c269 : (ball 269).card = 107460 := by
  have h := p18_cardQ 269 (by norm_num)
  have e : p18Q ((269 : ℕ) : ℤ) = 214920 := by decide
  rewrite [e] at h
  omega

theorem p18_c270 : (ball 270).card = 108323 := by
  have h := p18_cardQ 270 (by norm_num)
  have e : p18Q ((270 : ℕ) : ℤ) = 216646 := by decide
  rewrite [e] at h
  omega

theorem p18_c271 : (ball 271).card = 109138 := by
  have h := p18_cardQ 271 (by norm_num)
  have e : p18Q ((271 : ℕ) : ℤ) = 218276 := by decide
  rewrite [e] at h
  omega

theorem p18_c272 : (ball 272).card = 109899 := by
  have h := p18_cardQ 272 (by norm_num)
  have e : p18Q ((272 : ℕ) : ℤ) = 219798 := by decide
  rewrite [e] at h
  omega

theorem p18_c273 : (ball 273).card = 110663 := by
  have h := p18_cardQ 273 (by norm_num)
  have e : p18Q ((273 : ℕ) : ℤ) = 221326 := by decide
  rewrite [e] at h
  omega

theorem p18_c274 : (ball 274).card = 111484 := by
  have h := p18_cardQ 274 (by norm_num)
  have e : p18Q ((274 : ℕ) : ℤ) = 222968 := by decide
  rewrite [e] at h
  omega

theorem p18_c275 : (ball 275).card = 112363 := by
  have h := p18_cardQ 275 (by norm_num)
  have e : p18Q ((275 : ℕ) : ℤ) = 224726 := by decide
  rewrite [e] at h
  omega

theorem p18_c276 : (ball 276).card = 113194 := by
  have h := p18_cardQ 276 (by norm_num)
  have e : p18Q ((276 : ℕ) : ℤ) = 226388 := by decide
  rewrite [e] at h
  omega

theorem p18_c277 : (ball 277).card = 113970 := by
  have h := p18_cardQ 277 (by norm_num)
  have e : p18Q ((277 : ℕ) : ℤ) = 227940 := by decide
  rewrite [e] at h
  omega

theorem p18_c278 : (ball 278).card = 114747 := by
  have h := p18_cardQ 278 (by norm_num)
  have e : p18Q ((278 : ℕ) : ℤ) = 229494 := by decide
  rewrite [e] at h
  omega

theorem p18_c279 : (ball 279).card = 115584 := by
  have h := p18_cardQ 279 (by norm_num)
  have e : p18Q ((279 : ℕ) : ℤ) = 231168 := by decide
  rewrite [e] at h
  omega

theorem p18_c280 : (ball 280).card = 116479 := by
  have h := p18_cardQ 280 (by norm_num)
  have e : p18Q ((280 : ℕ) : ℤ) = 232958 := by decide
  rewrite [e] at h
  omega

theorem p18_c281 : (ball 281).card = 117323 := by
  have h := p18_cardQ 281 (by norm_num)
  have e : p18Q ((281 : ℕ) : ℤ) = 234646 := by decide
  rewrite [e] at h
  omega

theorem p18_c282 : (ball 282).card = 118114 := by
  have h := p18_cardQ 282 (by norm_num)
  have e : p18Q ((282 : ℕ) : ℤ) = 236228 := by decide
  rewrite [e] at h
  omega

theorem p18_c283 : (ball 283).card = 118905 := by
  have h := p18_cardQ 283 (by norm_num)
  have e : p18Q ((283 : ℕ) : ℤ) = 237810 := by decide
  rewrite [e] at h
  omega

theorem p18_c284 : (ball 284).card = 119756 := by
  have h := p18_cardQ 284 (by norm_num)
  have e : p18Q ((284 : ℕ) : ℤ) = 239512 := by decide
  rewrite [e] at h
  omega

theorem p18_c285 : (ball 285).card = 120668 := by
  have h := p18_cardQ 285 (by norm_num)
  have e : p18Q ((285 : ℕ) : ℤ) = 241336 := by decide
  rewrite [e] at h
  omega

theorem p18_c286 : (ball 286).card = 121527 := by
  have h := p18_cardQ 286 (by norm_num)
  have e : p18Q ((286 : ℕ) : ℤ) = 243054 := by decide
  rewrite [e] at h
  omega

theorem p18_c287 : (ball 287).card = 122332 := by
  have h := p18_cardQ 287 (by norm_num)
  have e : p18Q ((287 : ℕ) : ℤ) = 244664 := by decide
  rewrite [e] at h
  omega

theorem p18_c288 : (ball 288).card = 123137 := by
  have h := p18_cardQ 288 (by norm_num)
  have e : p18Q ((288 : ℕ) : ℤ) = 246274 := by decide
  rewrite [e] at h
  omega

theorem p18_c289 : (ball 289).card = 124003 := by
  have h := p18_cardQ 289 (by norm_num)
  have e : p18Q ((289 : ℕ) : ℤ) = 248006 := by decide
  rewrite [e] at h
  omega

theorem p18_c290 : (ball 290).card = 124932 := by
  have h := p18_cardQ 290 (by norm_num)
  have e : p18Q ((290 : ℕ) : ℤ) = 249864 := by decide
  rewrite [e] at h
  omega

theorem p18_c291 : (ball 291).card = 125805 := by
  have h := p18_cardQ 291 (by norm_num)
  have e : p18Q ((291 : ℕ) : ℤ) = 251610 := by decide
  rewrite [e] at h
  omega

theorem p18_c292 : (ball 292).card = 126624 := by
  have h := p18_cardQ 292 (by norm_num)
  have e : p18Q ((292 : ℕ) : ℤ) = 253248 := by decide
  rewrite [e] at h
  omega

theorem p18_c293 : (ball 293).card = 127444 := by
  have h := p18_cardQ 293 (by norm_num)
  have e : p18Q ((293 : ℕ) : ℤ) = 254888 := by decide
  rewrite [e] at h
  omega

theorem p18_a0 : a 0 = 1 := rfl

theorem p18_a1 : a 1 = 3 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, p18_a_succ, p18_c1, p18_c0]
  norm_num

theorem p18_a2 : a 2 = 6 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, p18_a_succ, p18_c2, p18_c1]
  norm_num

theorem p18_a3 : a 3 = 7 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, p18_a_succ, p18_c3, p18_c2]
  norm_num

theorem p18_a4 : a 4 = 11 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, p18_a_succ, p18_c4, p18_c3]
  norm_num

theorem p18_a5 : a 5 = 16 := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, p18_a_succ, p18_c5, p18_c4]
  norm_num

theorem p18_a6 : a 6 = 19 := by
  rw [show (6 : ℕ) = 5 + 1 from rfl, p18_a_succ, p18_c6, p18_c5]
  norm_num

theorem p18_a7 : a 7 = 21 := by
  rw [show (7 : ℕ) = 6 + 1 from rfl, p18_a_succ, p18_c7, p18_c6]
  norm_num

theorem p18_a8 : a 8 = 21 := by
  rw [show (8 : ℕ) = 7 + 1 from rfl, p18_a_succ, p18_c8, p18_c7]
  norm_num

theorem p18_a9 : a 9 = 26 := by
  rw [show (9 : ℕ) = 8 + 1 from rfl, p18_a_succ, p18_c9, p18_c8]
  norm_num

theorem p18_a10 : a 10 = 33 := by
  rw [show (10 : ℕ) = 9 + 1 from rfl, p18_a_succ, p18_c10, p18_c9]
  norm_num

theorem p18_a11 : a 11 = 33 := by
  rw [show (11 : ℕ) = 10 + 1 from rfl, p18_a_succ, p18_c11, p18_c10]
  norm_num

theorem p18_a12 : a 12 = 35 := by
  rw [show (12 : ℕ) = 11 + 1 from rfl, p18_a_succ, p18_c12, p18_c11]
  norm_num

theorem p18_a13 : a 13 = 36 := by
  rw [show (13 : ℕ) = 12 + 1 from rfl, p18_a_succ, p18_c13, p18_c12]
  norm_num

theorem p18_a14 : a 14 = 39 := by
  rw [show (14 : ℕ) = 13 + 1 from rfl, p18_a_succ, p18_c14, p18_c13]
  norm_num

theorem p18_a15 : a 15 = 49 := by
  rw [show (15 : ℕ) = 14 + 1 from rfl, p18_a_succ, p18_c15, p18_c14]
  norm_num

theorem p18_a16 : a 16 = 49 := by
  rw [show (16 : ℕ) = 15 + 1 from rfl, p18_a_succ, p18_c16, p18_c15]
  norm_num

theorem p18_a17 : a 17 = 48 := by
  rw [show (17 : ℕ) = 16 + 1 from rfl, p18_a_succ, p18_c17, p18_c16]
  norm_num

theorem p18_a18 : a 18 = 51 := by
  rw [show (18 : ℕ) = 17 + 1 from rfl, p18_a_succ, p18_c18, p18_c17]
  norm_num

theorem p18_a19 : a 19 = 55 := by
  rw [show (19 : ℕ) = 18 + 1 from rfl, p18_a_succ, p18_c19, p18_c18]
  norm_num

theorem p18_a20 : a 20 = 65 := by
  rw [show (20 : ℕ) = 19 + 1 from rfl, p18_a_succ, p18_c20, p18_c19]
  norm_num

theorem p18_a21 : a 21 = 64 := by
  rw [show (21 : ℕ) = 20 + 1 from rfl, p18_a_succ, p18_c21, p18_c20]
  norm_num

theorem p18_a22 : a 22 = 61 := by
  rw [show (22 : ℕ) = 21 + 1 from rfl, p18_a_succ, p18_c22, p18_c21]
  norm_num

theorem p18_a23 : a 23 = 65 := by
  rw [show (23 : ℕ) = 22 + 1 from rfl, p18_a_succ, p18_c23, p18_c22]
  norm_num

theorem p18_a24 : a 24 = 69 := by
  rw [show (24 : ℕ) = 23 + 1 from rfl, p18_a_succ, p18_c24, p18_c23]
  norm_num

theorem p18_a25 : a 25 = 80 := by
  rw [show (25 : ℕ) = 24 + 1 from rfl, p18_a_succ, p18_c25, p18_c24]
  norm_num

theorem p18_a26 : a 26 = 81 := by
  rw [show (26 : ℕ) = 25 + 1 from rfl, p18_a_succ, p18_c26, p18_c25]
  norm_num

theorem p18_a27 : a 27 = 75 := by
  rw [show (27 : ℕ) = 26 + 1 from rfl, p18_a_succ, p18_c27, p18_c26]
  norm_num

theorem p18_a28 : a 28 = 79 := by
  rw [show (28 : ℕ) = 27 + 1 from rfl, p18_a_succ, p18_c28, p18_c27]
  norm_num

theorem p18_a29 : a 29 = 86 := by
  rw [show (29 : ℕ) = 28 + 1 from rfl, p18_a_succ, p18_c29, p18_c28]
  norm_num

theorem p18_a30 : a 30 = 95 := by
  rw [show (30 : ℕ) = 29 + 1 from rfl, p18_a_succ, p18_c30, p18_c29]
  norm_num

theorem p18_a31 : a 31 = 95 := by
  rw [show (31 : ℕ) = 30 + 1 from rfl, p18_a_succ, p18_c31, p18_c30]
  norm_num

theorem p18_a32 : a 32 = 89 := by
  rw [show (32 : ℕ) = 31 + 1 from rfl, p18_a_succ, p18_c32, p18_c31]
  norm_num

theorem p18_a33 : a 33 = 92 := by
  rw [show (33 : ℕ) = 32 + 1 from rfl, p18_a_succ, p18_c33, p18_c32]
  norm_num

theorem p18_a34 : a 34 = 101 := by
  rw [show (34 : ℕ) = 33 + 1 from rfl, p18_a_succ, p18_c34, p18_c33]
  norm_num

theorem p18_a35 : a 35 = 111 := by
  rw [show (35 : ℕ) = 34 + 1 from rfl, p18_a_succ, p18_c35, p18_c34]
  norm_num

theorem p18_a36 : a 36 = 111 := by
  rw [show (36 : ℕ) = 35 + 1 from rfl, p18_a_succ, p18_c36, p18_c35]
  norm_num

theorem p18_a37 : a 37 = 104 := by
  rw [show (37 : ℕ) = 36 + 1 from rfl, p18_a_succ, p18_c37, p18_c36]
  norm_num

theorem p18_a38 : a 38 = 105 := by
  rw [show (38 : ℕ) = 37 + 1 from rfl, p18_a_succ, p18_c38, p18_c37]
  norm_num

theorem p18_a39 : a 39 = 117 := by
  rw [show (39 : ℕ) = 38 + 1 from rfl, p18_a_succ, p18_c39, p18_c38]
  norm_num

theorem p18_a40 : a 40 = 127 := by
  rw [show (40 : ℕ) = 39 + 1 from rfl, p18_a_succ, p18_c40, p18_c39]
  norm_num

theorem p18_a41 : a 41 = 124 := by
  rw [show (41 : ℕ) = 40 + 1 from rfl, p18_a_succ, p18_c41, p18_c40]
  norm_num

theorem p18_a42 : a 42 = 119 := by
  rw [show (42 : ℕ) = 41 + 1 from rfl, p18_a_succ, p18_c42, p18_c41]
  norm_num

theorem p18_a43 : a 43 = 119 := by
  rw [show (43 : ℕ) = 42 + 1 from rfl, p18_a_succ, p18_c43, p18_c42]
  norm_num

theorem p18_a44 : a 44 = 131 := by
  rw [show (44 : ℕ) = 43 + 1 from rfl, p18_a_succ, p18_c44, p18_c43]
  norm_num

theorem p18_a45 : a 45 = 144 := by
  rw [show (45 : ℕ) = 44 + 1 from rfl, p18_a_succ, p18_c45, p18_c44]
  norm_num

theorem p18_a46 : a 46 = 139 := by
  rw [show (46 : ℕ) = 45 + 1 from rfl, p18_a_succ, p18_c46, p18_c45]
  norm_num

theorem p18_a47 : a 47 = 133 := by
  rw [show (47 : ℕ) = 46 + 1 from rfl, p18_a_succ, p18_c47, p18_c46]
  norm_num

theorem p18_a48 : a 48 = 133 := by
  rw [show (48 : ℕ) = 47 + 1 from rfl, p18_a_succ, p18_c48, p18_c47]
  norm_num

theorem p18_a49 : a 49 = 146 := by
  rw [show (49 : ℕ) = 48 + 1 from rfl, p18_a_succ, p18_c49, p18_c48]
  norm_num

theorem p18_a50 : a 50 = 161 := by
  rw [show (50 : ℕ) = 49 + 1 from rfl, p18_a_succ, p18_c50, p18_c49]
  norm_num

theorem p18_a51 : a 51 = 153 := by
  rw [show (51 : ℕ) = 50 + 1 from rfl, p18_a_succ, p18_c51, p18_c50]
  norm_num

theorem p18_a52 : a 52 = 147 := by
  rw [show (52 : ℕ) = 51 + 1 from rfl, p18_a_succ, p18_c52, p18_c51]
  norm_num

theorem p18_a53 : a 53 = 148 := by
  rw [show (53 : ℕ) = 52 + 1 from rfl, p18_a_succ, p18_c53, p18_c52]
  norm_num

theorem p18_a54 : a 54 = 159 := by
  rw [show (54 : ℕ) = 53 + 1 from rfl, p18_a_succ, p18_c54, p18_c53]
  norm_num

theorem p18_a55 : a 55 = 177 := by
  rw [show (55 : ℕ) = 54 + 1 from rfl, p18_a_succ, p18_c55, p18_c54]
  norm_num

theorem p18_a56 : a 56 = 169 := by
  rw [show (56 : ℕ) = 55 + 1 from rfl, p18_a_succ, p18_c56, p18_c55]
  norm_num

theorem p18_a57 : a 57 = 160 := by
  rw [show (57 : ℕ) = 56 + 1 from rfl, p18_a_succ, p18_c57, p18_c56]
  norm_num

theorem p18_a58 : a 58 = 163 := by
  rw [show (58 : ℕ) = 57 + 1 from rfl, p18_a_succ, p18_c58, p18_c57]
  norm_num

theorem p18_a59 : a 59 = 175 := by
  rw [show (59 : ℕ) = 58 + 1 from rfl, p18_a_succ, p18_c59, p18_c58]
  norm_num

theorem p18_a60 : a 60 = 193 := by
  rw [show (60 : ℕ) = 59 + 1 from rfl, p18_a_succ, p18_c60, p18_c59]
  norm_num

theorem p18_a61 : a 61 = 184 := by
  rw [show (61 : ℕ) = 60 + 1 from rfl, p18_a_succ, p18_c61, p18_c60]
  norm_num

theorem p18_a62 : a 62 = 173 := by
  rw [show (62 : ℕ) = 61 + 1 from rfl, p18_a_succ, p18_c62, p18_c61]
  norm_num

theorem p18_a63 : a 63 = 177 := by
  rw [show (63 : ℕ) = 62 + 1 from rfl, p18_a_succ, p18_c63, p18_c62]
  norm_num

theorem p18_a64 : a 64 = 189 := by
  rw [show (64 : ℕ) = 63 + 1 from rfl, p18_a_succ, p18_c64, p18_c63]
  norm_num

theorem p18_a65 : a 65 = 208 := by
  rw [show (65 : ℕ) = 64 + 1 from rfl, p18_a_succ, p18_c65, p18_c64]
  norm_num

theorem p18_a66 : a 66 = 201 := by
  rw [show (66 : ℕ) = 65 + 1 from rfl, p18_a_succ, p18_c66, p18_c65]
  norm_num

theorem p18_a67 : a 67 = 187 := by
  rw [show (67 : ℕ) = 66 + 1 from rfl, p18_a_succ, p18_c67, p18_c66]
  norm_num

theorem p18_a68 : a 68 = 191 := by
  rw [show (68 : ℕ) = 67 + 1 from rfl, p18_a_succ, p18_c68, p18_c67]
  norm_num

theorem p18_a69 : a 69 = 206 := by
  rw [show (69 : ℕ) = 68 + 1 from rfl, p18_a_succ, p18_c69, p18_c68]
  norm_num

theorem p18_a70 : a 70 = 223 := by
  rw [show (70 : ℕ) = 69 + 1 from rfl, p18_a_succ, p18_c70, p18_c69]
  norm_num

theorem p18_a71 : a 71 = 215 := by
  rw [show (71 : ℕ) = 70 + 1 from rfl, p18_a_succ, p18_c71, p18_c70]
  norm_num

theorem p18_a72 : a 72 = 201 := by
  rw [show (72 : ℕ) = 71 + 1 from rfl, p18_a_succ, p18_c72, p18_c71]
  norm_num

theorem p18_a73 : a 73 = 204 := by
  rw [show (73 : ℕ) = 72 + 1 from rfl, p18_a_succ, p18_c73, p18_c72]
  norm_num

theorem p18_a74 : a 74 = 221 := by
  rw [show (74 : ℕ) = 73 + 1 from rfl, p18_a_succ, p18_c74, p18_c73]
  norm_num

theorem p18_a75 : a 75 = 239 := by
  rw [show (75 : ℕ) = 74 + 1 from rfl, p18_a_succ, p18_c75, p18_c74]
  norm_num

theorem p18_a76 : a 76 = 231 := by
  rw [show (76 : ℕ) = 75 + 1 from rfl, p18_a_succ, p18_c76, p18_c75]
  norm_num

theorem p18_a77 : a 77 = 216 := by
  rw [show (77 : ℕ) = 76 + 1 from rfl, p18_a_succ, p18_c77, p18_c76]
  norm_num

theorem p18_a78 : a 78 = 217 := by
  rw [show (78 : ℕ) = 77 + 1 from rfl, p18_a_succ, p18_c78, p18_c77]
  norm_num

theorem p18_a79 : a 79 = 237 := by
  rw [show (79 : ℕ) = 78 + 1 from rfl, p18_a_succ, p18_c79, p18_c78]
  norm_num

theorem p18_a80 : a 80 = 255 := by
  rw [show (80 : ℕ) = 79 + 1 from rfl, p18_a_succ, p18_c80, p18_c79]
  norm_num

theorem p18_a81 : a 81 = 244 := by
  rw [show (81 : ℕ) = 80 + 1 from rfl, p18_a_succ, p18_c81, p18_c80]
  norm_num

theorem p18_a82 : a 82 = 231 := by
  rw [show (82 : ℕ) = 81 + 1 from rfl, p18_a_succ, p18_c82, p18_c81]
  norm_num

theorem p18_a83 : a 83 = 231 := by
  rw [show (83 : ℕ) = 82 + 1 from rfl, p18_a_succ, p18_c83, p18_c82]
  norm_num

theorem p18_a84 : a 84 = 251 := by
  rw [show (84 : ℕ) = 83 + 1 from rfl, p18_a_succ, p18_c84, p18_c83]
  norm_num

theorem p18_a85 : a 85 = 272 := by
  rw [show (85 : ℕ) = 84 + 1 from rfl, p18_a_succ, p18_c85, p18_c84]
  norm_num

theorem p18_a86 : a 86 = 259 := by
  rw [show (86 : ℕ) = 85 + 1 from rfl, p18_a_succ, p18_c86, p18_c85]
  norm_num

theorem p18_a87 : a 87 = 245 := by
  rw [show (87 : ℕ) = 86 + 1 from rfl, p18_a_succ, p18_c87, p18_c86]
  norm_num

theorem p18_a88 : a 88 = 245 := by
  rw [show (88 : ℕ) = 87 + 1 from rfl, p18_a_succ, p18_c88, p18_c87]
  norm_num

theorem p18_a89 : a 89 = 266 := by
  rw [show (89 : ℕ) = 88 + 1 from rfl, p18_a_succ, p18_c89, p18_c88]
  norm_num

theorem p18_a90 : a 90 = 289 := by
  rw [show (90 : ℕ) = 89 + 1 from rfl, p18_a_succ, p18_c90, p18_c89]
  norm_num

theorem p18_a91 : a 91 = 273 := by
  rw [show (91 : ℕ) = 90 + 1 from rfl, p18_a_succ, p18_c91, p18_c90]
  norm_num

theorem p18_a92 : a 92 = 259 := by
  rw [show (92 : ℕ) = 91 + 1 from rfl, p18_a_succ, p18_c92, p18_c91]
  norm_num

theorem p18_a93 : a 93 = 260 := by
  rw [show (93 : ℕ) = 92 + 1 from rfl, p18_a_succ, p18_c93, p18_c92]
  norm_num

theorem p18_a94 : a 94 = 279 := by
  rw [show (94 : ℕ) = 93 + 1 from rfl, p18_a_succ, p18_c94, p18_c93]
  norm_num

theorem p18_a95 : a 95 = 305 := by
  rw [show (95 : ℕ) = 94 + 1 from rfl, p18_a_succ, p18_c95, p18_c94]
  norm_num

theorem p18_a96 : a 96 = 289 := by
  rw [show (96 : ℕ) = 95 + 1 from rfl, p18_a_succ, p18_c96, p18_c95]
  norm_num

theorem p18_a97 : a 97 = 272 := by
  rw [show (97 : ℕ) = 96 + 1 from rfl, p18_a_succ, p18_c97, p18_c96]
  norm_num

theorem p18_a98 : a 98 = 275 := by
  rw [show (98 : ℕ) = 97 + 1 from rfl, p18_a_succ, p18_c98, p18_c97]
  norm_num

theorem p18_a99 : a 99 = 295 := by
  rw [show (99 : ℕ) = 98 + 1 from rfl, p18_a_succ, p18_c99, p18_c98]
  norm_num

theorem p18_a100 : a 100 = 321 := by
  rw [show (100 : ℕ) = 99 + 1 from rfl, p18_a_succ, p18_c100, p18_c99]
  norm_num

theorem p18_a101 : a 101 = 304 := by
  rw [show (101 : ℕ) = 100 + 1 from rfl, p18_a_succ, p18_c101, p18_c100]
  norm_num

theorem p18_a102 : a 102 = 285 := by
  rw [show (102 : ℕ) = 101 + 1 from rfl, p18_a_succ, p18_c102, p18_c101]
  norm_num

theorem p18_a103 : a 103 = 289 := by
  rw [show (103 : ℕ) = 102 + 1 from rfl, p18_a_succ, p18_c103, p18_c102]
  norm_num

theorem p18_a104 : a 104 = 309 := by
  rw [show (104 : ℕ) = 103 + 1 from rfl, p18_a_succ, p18_c104, p18_c103]
  norm_num

theorem p18_a105 : a 105 = 336 := by
  rw [show (105 : ℕ) = 104 + 1 from rfl, p18_a_succ, p18_c105, p18_c104]
  norm_num

theorem p18_a106 : a 106 = 321 := by
  rw [show (106 : ℕ) = 105 + 1 from rfl, p18_a_succ, p18_c106, p18_c105]
  norm_num

theorem p18_a107 : a 107 = 299 := by
  rw [show (107 : ℕ) = 106 + 1 from rfl, p18_a_succ, p18_c107, p18_c106]
  norm_num

theorem p18_a108 : a 108 = 303 := by
  rw [show (108 : ℕ) = 107 + 1 from rfl, p18_a_succ, p18_c108, p18_c107]
  norm_num

theorem p18_a109 : a 109 = 326 := by
  rw [show (109 : ℕ) = 108 + 1 from rfl, p18_a_succ, p18_c109, p18_c108]
  norm_num

theorem p18_a110 : a 110 = 351 := by
  rw [show (110 : ℕ) = 109 + 1 from rfl, p18_a_succ, p18_c110, p18_c109]
  norm_num

theorem p18_a111 : a 111 = 335 := by
  rw [show (111 : ℕ) = 110 + 1 from rfl, p18_a_succ, p18_c111, p18_c110]
  norm_num

theorem p18_a112 : a 112 = 313 := by
  rw [show (112 : ℕ) = 111 + 1 from rfl, p18_a_succ, p18_c112, p18_c111]
  norm_num

theorem p18_a113 : a 113 = 316 := by
  rw [show (113 : ℕ) = 112 + 1 from rfl, p18_a_succ, p18_c113, p18_c112]
  norm_num

theorem p18_a114 : a 114 = 341 := by
  rw [show (114 : ℕ) = 113 + 1 from rfl, p18_a_succ, p18_c114, p18_c113]
  norm_num

theorem p18_a115 : a 115 = 367 := by
  rw [show (115 : ℕ) = 114 + 1 from rfl, p18_a_succ, p18_c115, p18_c114]
  norm_num

theorem p18_a116 : a 116 = 351 := by
  rw [show (116 : ℕ) = 115 + 1 from rfl, p18_a_succ, p18_c116, p18_c115]
  norm_num

theorem p18_a117 : a 117 = 328 := by
  rw [show (117 : ℕ) = 116 + 1 from rfl, p18_a_succ, p18_c117, p18_c116]
  norm_num

theorem p18_a118 : a 118 = 329 := by
  rw [show (118 : ℕ) = 117 + 1 from rfl, p18_a_succ, p18_c118, p18_c117]
  norm_num

theorem p18_a119 : a 119 = 357 := by
  rw [show (119 : ℕ) = 118 + 1 from rfl, p18_a_succ, p18_c119, p18_c118]
  norm_num

theorem p18_a120 : a 120 = 383 := by
  rw [show (120 : ℕ) = 119 + 1 from rfl, p18_a_succ, p18_c120, p18_c119]
  norm_num

theorem p18_a121 : a 121 = 364 := by
  rw [show (121 : ℕ) = 120 + 1 from rfl, p18_a_succ, p18_c121, p18_c120]
  norm_num

theorem p18_a122 : a 122 = 343 := by
  rw [show (122 : ℕ) = 121 + 1 from rfl, p18_a_succ, p18_c122, p18_c121]
  norm_num

theorem p18_a123 : a 123 = 343 := by
  rw [show (123 : ℕ) = 122 + 1 from rfl, p18_a_succ, p18_c123, p18_c122]
  norm_num

theorem p18_a124 : a 124 = 371 := by
  rw [show (124 : ℕ) = 123 + 1 from rfl, p18_a_succ, p18_c124, p18_c123]
  norm_num

theorem p18_a125 : a 125 = 400 := by
  rw [show (125 : ℕ) = 124 + 1 from rfl, p18_a_succ, p18_c125, p18_c124]
  norm_num

theorem p18_a126 : a 126 = 379 := by
  rw [show (126 : ℕ) = 125 + 1 from rfl, p18_a_succ, p18_c126, p18_c125]
  norm_num

theorem p18_a127 : a 127 = 357 := by
  rw [show (127 : ℕ) = 126 + 1 from rfl, p18_a_succ, p18_c127, p18_c126]
  norm_num

theorem p18_a128 : a 128 = 357 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl, p18_a_succ, p18_c128, p18_c127]
  norm_num

theorem p18_a129 : a 129 = 386 := by
  rw [show (129 : ℕ) = 128 + 1 from rfl, p18_a_succ, p18_c129, p18_c128]
  norm_num

theorem p18_a130 : a 130 = 417 := by
  rw [show (130 : ℕ) = 129 + 1 from rfl, p18_a_succ, p18_c130, p18_c129]
  norm_num

theorem p18_a131 : a 131 = 393 := by
  rw [show (131 : ℕ) = 130 + 1 from rfl, p18_a_succ, p18_c131, p18_c130]
  norm_num

theorem p18_a132 : a 132 = 371 := by
  rw [show (132 : ℕ) = 131 + 1 from rfl, p18_a_succ, p18_c132, p18_c131]
  norm_num

theorem p18_a133 : a 133 = 372 := by
  rw [show (133 : ℕ) = 132 + 1 from rfl, p18_a_succ, p18_c133, p18_c132]
  norm_num

theorem p18_a134 : a 134 = 399 := by
  rw [show (134 : ℕ) = 133 + 1 from rfl, p18_a_succ, p18_c134, p18_c133]
  norm_num

theorem p18_a135 : a 135 = 433 := by
  rw [show (135 : ℕ) = 134 + 1 from rfl, p18_a_succ, p18_c135, p18_c134]
  norm_num

theorem p18_a136 : a 136 = 409 := by
  rw [show (136 : ℕ) = 135 + 1 from rfl, p18_a_succ, p18_c136, p18_c135]
  norm_num

theorem p18_a137 : a 137 = 384 := by
  rw [show (137 : ℕ) = 136 + 1 from rfl, p18_a_succ, p18_c137, p18_c136]
  norm_num

theorem p18_a138 : a 138 = 387 := by
  rw [show (138 : ℕ) = 137 + 1 from rfl, p18_a_succ, p18_c138, p18_c137]
  norm_num

theorem p18_a139 : a 139 = 415 := by
  rw [show (139 : ℕ) = 138 + 1 from rfl, p18_a_succ, p18_c139, p18_c138]
  norm_num

theorem p18_a140 : a 140 = 449 := by
  rw [show (140 : ℕ) = 139 + 1 from rfl, p18_a_succ, p18_c140, p18_c139]
  norm_num

theorem p18_a141 : a 141 = 424 := by
  rw [show (141 : ℕ) = 140 + 1 from rfl, p18_a_succ, p18_c141, p18_c140]
  norm_num

theorem p18_a142 : a 142 = 397 := by
  rw [show (142 : ℕ) = 141 + 1 from rfl, p18_a_succ, p18_c142, p18_c141]
  norm_num

theorem p18_a143 : a 143 = 401 := by
  rw [show (143 : ℕ) = 142 + 1 from rfl, p18_a_succ, p18_c143, p18_c142]
  norm_num

theorem p18_a144 : a 144 = 429 := by
  rw [show (144 : ℕ) = 143 + 1 from rfl, p18_a_succ, p18_c144, p18_c143]
  norm_num

theorem p18_a145 : a 145 = 464 := by
  rw [show (145 : ℕ) = 144 + 1 from rfl, p18_a_succ, p18_c145, p18_c144]
  norm_num

theorem p18_a146 : a 146 = 441 := by
  rw [show (146 : ℕ) = 145 + 1 from rfl, p18_a_succ, p18_c146, p18_c145]
  norm_num

theorem p18_a147 : a 147 = 411 := by
  rw [show (147 : ℕ) = 146 + 1 from rfl, p18_a_succ, p18_c147, p18_c146]
  norm_num

theorem p18_a148 : a 148 = 415 := by
  rw [show (148 : ℕ) = 147 + 1 from rfl, p18_a_succ, p18_c148, p18_c147]
  norm_num

theorem p18_a149 : a 149 = 446 := by
  rw [show (149 : ℕ) = 148 + 1 from rfl, p18_a_succ, p18_c149, p18_c148]
  norm_num

theorem p18_a150 : a 150 = 479 := by
  rw [show (150 : ℕ) = 149 + 1 from rfl, p18_a_succ, p18_c150, p18_c149]
  norm_num

theorem p18_a151 : a 151 = 455 := by
  rw [show (151 : ℕ) = 150 + 1 from rfl, p18_a_succ, p18_c151, p18_c150]
  norm_num

theorem p18_a152 : a 152 = 425 := by
  rw [show (152 : ℕ) = 151 + 1 from rfl, p18_a_succ, p18_c152, p18_c151]
  norm_num

theorem p18_a153 : a 153 = 428 := by
  rw [show (153 : ℕ) = 152 + 1 from rfl, p18_a_succ, p18_c153, p18_c152]
  norm_num

theorem p18_a154 : a 154 = 461 := by
  rw [show (154 : ℕ) = 153 + 1 from rfl, p18_a_succ, p18_c154, p18_c153]
  norm_num

theorem p18_a155 : a 155 = 495 := by
  rw [show (155 : ℕ) = 154 + 1 from rfl, p18_a_succ, p18_c155, p18_c154]
  norm_num

theorem p18_a156 : a 156 = 471 := by
  rw [show (156 : ℕ) = 155 + 1 from rfl, p18_a_succ, p18_c156, p18_c155]
  norm_num

theorem p18_a157 : a 157 = 440 := by
  rw [show (157 : ℕ) = 156 + 1 from rfl, p18_a_succ, p18_c157, p18_c156]
  norm_num

theorem p18_a158 : a 158 = 441 := by
  rw [show (158 : ℕ) = 157 + 1 from rfl, p18_a_succ, p18_c158, p18_c157]
  norm_num

theorem p18_a159 : a 159 = 477 := by
  rw [show (159 : ℕ) = 158 + 1 from rfl, p18_a_succ, p18_c159, p18_c158]
  norm_num

theorem p18_a160 : a 160 = 511 := by
  rw [show (160 : ℕ) = 159 + 1 from rfl, p18_a_succ, p18_c160, p18_c159]
  norm_num

theorem p18_a161 : a 161 = 484 := by
  rw [show (161 : ℕ) = 160 + 1 from rfl, p18_a_succ, p18_c161, p18_c160]
  norm_num

theorem p18_a162 : a 162 = 455 := by
  rw [show (162 : ℕ) = 161 + 1 from rfl, p18_a_succ, p18_c162, p18_c161]
  norm_num

theorem p18_a163 : a 163 = 455 := by
  rw [show (163 : ℕ) = 162 + 1 from rfl, p18_a_succ, p18_c163, p18_c162]
  norm_num

theorem p18_a164 : a 164 = 491 := by
  rw [show (164 : ℕ) = 163 + 1 from rfl, p18_a_succ, p18_c164, p18_c163]
  norm_num

theorem p18_a165 : a 165 = 528 := by
  rw [show (165 : ℕ) = 164 + 1 from rfl, p18_a_succ, p18_c165, p18_c164]
  norm_num

theorem p18_a166 : a 166 = 499 := by
  rw [show (166 : ℕ) = 165 + 1 from rfl, p18_a_succ, p18_c166, p18_c165]
  norm_num

theorem p18_a167 : a 167 = 469 := by
  rw [show (167 : ℕ) = 166 + 1 from rfl, p18_a_succ, p18_c167, p18_c166]
  norm_num

theorem p18_a168 : a 168 = 469 := by
  rw [show (168 : ℕ) = 167 + 1 from rfl, p18_a_succ, p18_c168, p18_c167]
  norm_num

theorem p18_a169 : a 169 = 506 := by
  rw [show (169 : ℕ) = 168 + 1 from rfl, p18_a_succ, p18_c169, p18_c168]
  norm_num

theorem p18_a170 : a 170 = 545 := by
  rw [show (170 : ℕ) = 169 + 1 from rfl, p18_a_succ, p18_c170, p18_c169]
  norm_num

theorem p18_a171 : a 171 = 513 := by
  rw [show (171 : ℕ) = 170 + 1 from rfl, p18_a_succ, p18_c171, p18_c170]
  norm_num

theorem p18_a172 : a 172 = 483 := by
  rw [show (172 : ℕ) = 171 + 1 from rfl, p18_a_succ, p18_c172, p18_c171]
  norm_num

theorem p18_a173 : a 173 = 484 := by
  rw [show (173 : ℕ) = 172 + 1 from rfl, p18_a_succ, p18_c173, p18_c172]
  norm_num

theorem p18_a174 : a 174 = 519 := by
  rw [show (174 : ℕ) = 173 + 1 from rfl, p18_a_succ, p18_c174, p18_c173]
  norm_num

theorem p18_a175 : a 175 = 561 := by
  rw [show (175 : ℕ) = 174 + 1 from rfl, p18_a_succ, p18_c175, p18_c174]
  norm_num

theorem p18_a176 : a 176 = 529 := by
  rw [show (176 : ℕ) = 175 + 1 from rfl, p18_a_succ, p18_c176, p18_c175]
  norm_num

theorem p18_a177 : a 177 = 496 := by
  rw [show (177 : ℕ) = 176 + 1 from rfl, p18_a_succ, p18_c177, p18_c176]
  norm_num

theorem p18_a178 : a 178 = 499 := by
  rw [show (178 : ℕ) = 177 + 1 from rfl, p18_a_succ, p18_c178, p18_c177]
  norm_num

theorem p18_a179 : a 179 = 535 := by
  rw [show (179 : ℕ) = 178 + 1 from rfl, p18_a_succ, p18_c179, p18_c178]
  norm_num

theorem p18_a180 : a 180 = 577 := by
  rw [show (180 : ℕ) = 179 + 1 from rfl, p18_a_succ, p18_c180, p18_c179]
  norm_num

theorem p18_a181 : a 181 = 544 := by
  rw [show (181 : ℕ) = 180 + 1 from rfl, p18_a_succ, p18_c181, p18_c180]
  norm_num

theorem p18_a182 : a 182 = 509 := by
  rw [show (182 : ℕ) = 181 + 1 from rfl, p18_a_succ, p18_c182, p18_c181]
  norm_num

theorem p18_a183 : a 183 = 513 := by
  rw [show (183 : ℕ) = 182 + 1 from rfl, p18_a_succ, p18_c183, p18_c182]
  norm_num

theorem p18_a184 : a 184 = 549 := by
  rw [show (184 : ℕ) = 183 + 1 from rfl, p18_a_succ, p18_c184, p18_c183]
  norm_num

theorem p18_a185 : a 185 = 592 := by
  rw [show (185 : ℕ) = 184 + 1 from rfl, p18_a_succ, p18_c185, p18_c184]
  norm_num

theorem p18_a186 : a 186 = 561 := by
  rw [show (186 : ℕ) = 185 + 1 from rfl, p18_a_succ, p18_c186, p18_c185]
  norm_num

theorem p18_a187 : a 187 = 523 := by
  rw [show (187 : ℕ) = 186 + 1 from rfl, p18_a_succ, p18_c187, p18_c186]
  norm_num

theorem p18_a188 : a 188 = 527 := by
  rw [show (188 : ℕ) = 187 + 1 from rfl, p18_a_succ, p18_c188, p18_c187]
  norm_num

theorem p18_a189 : a 189 = 566 := by
  rw [show (189 : ℕ) = 188 + 1 from rfl, p18_a_succ, p18_c189, p18_c188]
  norm_num

theorem p18_a190 : a 190 = 607 := by
  rw [show (190 : ℕ) = 189 + 1 from rfl, p18_a_succ, p18_c190, p18_c189]
  norm_num

theorem p18_a191 : a 191 = 575 := by
  rw [show (191 : ℕ) = 190 + 1 from rfl, p18_a_succ, p18_c191, p18_c190]
  norm_num

theorem p18_a192 : a 192 = 537 := by
  rw [show (192 : ℕ) = 191 + 1 from rfl, p18_a_succ, p18_c192, p18_c191]
  norm_num

theorem p18_a193 : a 193 = 540 := by
  rw [show (193 : ℕ) = 192 + 1 from rfl, p18_a_succ, p18_c193, p18_c192]
  norm_num

theorem p18_a194 : a 194 = 581 := by
  rw [show (194 : ℕ) = 193 + 1 from rfl, p18_a_succ, p18_c194, p18_c193]
  norm_num

theorem p18_a195 : a 195 = 623 := by
  rw [show (195 : ℕ) = 194 + 1 from rfl, p18_a_succ, p18_c195, p18_c194]
  norm_num

theorem p18_a196 : a 196 = 591 := by
  rw [show (196 : ℕ) = 195 + 1 from rfl, p18_a_succ, p18_c196, p18_c195]
  norm_num

theorem p18_a197 : a 197 = 552 := by
  rw [show (197 : ℕ) = 196 + 1 from rfl, p18_a_succ, p18_c197, p18_c196]
  norm_num

theorem p18_a198 : a 198 = 553 := by
  rw [show (198 : ℕ) = 197 + 1 from rfl, p18_a_succ, p18_c198, p18_c197]
  norm_num

theorem p18_a199 : a 199 = 597 := by
  rw [show (199 : ℕ) = 198 + 1 from rfl, p18_a_succ, p18_c199, p18_c198]
  norm_num

theorem p18_a200 : a 200 = 639 := by
  rw [show (200 : ℕ) = 199 + 1 from rfl, p18_a_succ, p18_c200, p18_c199]
  norm_num

theorem p18_a201 : a 201 = 604 := by
  rw [show (201 : ℕ) = 200 + 1 from rfl, p18_a_succ, p18_c201, p18_c200]
  norm_num

theorem p18_a202 : a 202 = 567 := by
  rw [show (202 : ℕ) = 201 + 1 from rfl, p18_a_succ, p18_c202, p18_c201]
  norm_num

theorem p18_a203 : a 203 = 567 := by
  rw [show (203 : ℕ) = 202 + 1 from rfl, p18_a_succ, p18_c203, p18_c202]
  norm_num

theorem p18_a204 : a 204 = 611 := by
  rw [show (204 : ℕ) = 203 + 1 from rfl, p18_a_succ, p18_c204, p18_c203]
  norm_num

theorem p18_a205 : a 205 = 656 := by
  rw [show (205 : ℕ) = 204 + 1 from rfl, p18_a_succ, p18_c205, p18_c204]
  norm_num

theorem p18_a206 : a 206 = 619 := by
  rw [show (206 : ℕ) = 205 + 1 from rfl, p18_a_succ, p18_c206, p18_c205]
  norm_num

theorem p18_a207 : a 207 = 581 := by
  rw [show (207 : ℕ) = 206 + 1 from rfl, p18_a_succ, p18_c207, p18_c206]
  norm_num

theorem p18_a208 : a 208 = 581 := by
  rw [show (208 : ℕ) = 207 + 1 from rfl, p18_a_succ, p18_c208, p18_c207]
  norm_num

theorem p18_a209 : a 209 = 626 := by
  rw [show (209 : ℕ) = 208 + 1 from rfl, p18_a_succ, p18_c209, p18_c208]
  norm_num

theorem p18_a210 : a 210 = 673 := by
  rw [show (210 : ℕ) = 209 + 1 from rfl, p18_a_succ, p18_c210, p18_c209]
  norm_num

theorem p18_a211 : a 211 = 633 := by
  rw [show (211 : ℕ) = 210 + 1 from rfl, p18_a_succ, p18_c211, p18_c210]
  norm_num

theorem p18_a212 : a 212 = 595 := by
  rw [show (212 : ℕ) = 211 + 1 from rfl, p18_a_succ, p18_c212, p18_c211]
  norm_num

theorem p18_a213 : a 213 = 596 := by
  rw [show (213 : ℕ) = 212 + 1 from rfl, p18_a_succ, p18_c213, p18_c212]
  norm_num

theorem p18_a214 : a 214 = 639 := by
  rw [show (214 : ℕ) = 213 + 1 from rfl, p18_a_succ, p18_c214, p18_c213]
  norm_num

theorem p18_a215 : a 215 = 689 := by
  rw [show (215 : ℕ) = 214 + 1 from rfl, p18_a_succ, p18_c215, p18_c214]
  norm_num

theorem p18_a216 : a 216 = 649 := by
  rw [show (216 : ℕ) = 215 + 1 from rfl, p18_a_succ, p18_c216, p18_c215]
  norm_num

theorem p18_a217 : a 217 = 608 := by
  rw [show (217 : ℕ) = 216 + 1 from rfl, p18_a_succ, p18_c217, p18_c216]
  norm_num

theorem p18_a218 : a 218 = 611 := by
  rw [show (218 : ℕ) = 217 + 1 from rfl, p18_a_succ, p18_c218, p18_c217]
  norm_num

theorem p18_a219 : a 219 = 655 := by
  rw [show (219 : ℕ) = 218 + 1 from rfl, p18_a_succ, p18_c219, p18_c218]
  norm_num

theorem p18_a220 : a 220 = 705 := by
  rw [show (220 : ℕ) = 219 + 1 from rfl, p18_a_succ, p18_c220, p18_c219]
  norm_num

theorem p18_a221 : a 221 = 664 := by
  rw [show (221 : ℕ) = 220 + 1 from rfl, p18_a_succ, p18_c221, p18_c220]
  norm_num

theorem p18_a222 : a 222 = 621 := by
  rw [show (222 : ℕ) = 221 + 1 from rfl, p18_a_succ, p18_c222, p18_c221]
  norm_num

theorem p18_a223 : a 223 = 625 := by
  rw [show (223 : ℕ) = 222 + 1 from rfl, p18_a_succ, p18_c223, p18_c222]
  norm_num

theorem p18_a224 : a 224 = 669 := by
  rw [show (224 : ℕ) = 223 + 1 from rfl, p18_a_succ, p18_c224, p18_c223]
  norm_num

theorem p18_a225 : a 225 = 720 := by
  rw [show (225 : ℕ) = 224 + 1 from rfl, p18_a_succ, p18_c225, p18_c224]
  norm_num

theorem p18_a226 : a 226 = 681 := by
  rw [show (226 : ℕ) = 225 + 1 from rfl, p18_a_succ, p18_c226, p18_c225]
  norm_num

theorem p18_a227 : a 227 = 635 := by
  rw [show (227 : ℕ) = 226 + 1 from rfl, p18_a_succ, p18_c227, p18_c226]
  norm_num

theorem p18_a228 : a 228 = 639 := by
  rw [show (228 : ℕ) = 227 + 1 from rfl, p18_a_succ, p18_c228, p18_c227]
  norm_num

theorem p18_a229 : a 229 = 686 := by
  rw [show (229 : ℕ) = 228 + 1 from rfl, p18_a_succ, p18_c229, p18_c228]
  norm_num

theorem p18_a230 : a 230 = 735 := by
  rw [show (230 : ℕ) = 229 + 1 from rfl, p18_a_succ, p18_c230, p18_c229]
  norm_num

theorem p18_a231 : a 231 = 695 := by
  rw [show (231 : ℕ) = 230 + 1 from rfl, p18_a_succ, p18_c231, p18_c230]
  norm_num

theorem p18_a232 : a 232 = 649 := by
  rw [show (232 : ℕ) = 231 + 1 from rfl, p18_a_succ, p18_c232, p18_c231]
  norm_num

theorem p18_a233 : a 233 = 652 := by
  rw [show (233 : ℕ) = 232 + 1 from rfl, p18_a_succ, p18_c233, p18_c232]
  norm_num

theorem p18_a234 : a 234 = 701 := by
  rw [show (234 : ℕ) = 233 + 1 from rfl, p18_a_succ, p18_c234, p18_c233]
  norm_num

theorem p18_a235 : a 235 = 751 := by
  rw [show (235 : ℕ) = 234 + 1 from rfl, p18_a_succ, p18_c235, p18_c234]
  norm_num

theorem p18_a236 : a 236 = 711 := by
  rw [show (236 : ℕ) = 235 + 1 from rfl, p18_a_succ, p18_c236, p18_c235]
  norm_num

theorem p18_a237 : a 237 = 664 := by
  rw [show (237 : ℕ) = 236 + 1 from rfl, p18_a_succ, p18_c237, p18_c236]
  norm_num

theorem p18_a238 : a 238 = 665 := by
  rw [show (238 : ℕ) = 237 + 1 from rfl, p18_a_succ, p18_c238, p18_c237]
  norm_num

theorem p18_a239 : a 239 = 717 := by
  rw [show (239 : ℕ) = 238 + 1 from rfl, p18_a_succ, p18_c239, p18_c238]
  norm_num

theorem p18_a240 : a 240 = 767 := by
  rw [show (240 : ℕ) = 239 + 1 from rfl, p18_a_succ, p18_c240, p18_c239]
  norm_num

theorem p18_a241 : a 241 = 724 := by
  rw [show (241 : ℕ) = 240 + 1 from rfl, p18_a_succ, p18_c241, p18_c240]
  norm_num

theorem p18_a242 : a 242 = 679 := by
  rw [show (242 : ℕ) = 241 + 1 from rfl, p18_a_succ, p18_c242, p18_c241]
  norm_num

theorem p18_a243 : a 243 = 679 := by
  rw [show (243 : ℕ) = 242 + 1 from rfl, p18_a_succ, p18_c243, p18_c242]
  norm_num

theorem p18_a244 : a 244 = 731 := by
  rw [show (244 : ℕ) = 243 + 1 from rfl, p18_a_succ, p18_c244, p18_c243]
  norm_num

theorem p18_a245 : a 245 = 784 := by
  rw [show (245 : ℕ) = 244 + 1 from rfl, p18_a_succ, p18_c245, p18_c244]
  norm_num

theorem p18_a246 : a 246 = 739 := by
  rw [show (246 : ℕ) = 245 + 1 from rfl, p18_a_succ, p18_c246, p18_c245]
  norm_num

theorem p18_a247 : a 247 = 693 := by
  rw [show (247 : ℕ) = 246 + 1 from rfl, p18_a_succ, p18_c247, p18_c246]
  norm_num

theorem p18_a248 : a 248 = 693 := by
  rw [show (248 : ℕ) = 247 + 1 from rfl, p18_a_succ, p18_c248, p18_c247]
  norm_num

theorem p18_a249 : a 249 = 746 := by
  rw [show (249 : ℕ) = 248 + 1 from rfl, p18_a_succ, p18_c249, p18_c248]
  norm_num

theorem p18_a250 : a 250 = 801 := by
  rw [show (250 : ℕ) = 249 + 1 from rfl, p18_a_succ, p18_c250, p18_c249]
  norm_num

theorem p18_a251 : a 251 = 753 := by
  rw [show (251 : ℕ) = 250 + 1 from rfl, p18_a_succ, p18_c251, p18_c250]
  norm_num

theorem p18_a252 : a 252 = 707 := by
  rw [show (252 : ℕ) = 251 + 1 from rfl, p18_a_succ, p18_c252, p18_c251]
  norm_num

theorem p18_a253 : a 253 = 708 := by
  rw [show (253 : ℕ) = 252 + 1 from rfl, p18_a_succ, p18_c253, p18_c252]
  norm_num

theorem p18_a254 : a 254 = 759 := by
  rw [show (254 : ℕ) = 253 + 1 from rfl, p18_a_succ, p18_c254, p18_c253]
  norm_num

theorem p18_a255 : a 255 = 817 := by
  rw [show (255 : ℕ) = 254 + 1 from rfl, p18_a_succ, p18_c255, p18_c254]
  norm_num

theorem p18_a256 : a 256 = 769 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl, p18_a_succ, p18_c256, p18_c255]
  norm_num

theorem p18_a257 : a 257 = 720 := by
  rw [show (257 : ℕ) = 256 + 1 from rfl, p18_a_succ, p18_c257, p18_c256]
  norm_num

theorem p18_a258 : a 258 = 723 := by
  rw [show (258 : ℕ) = 257 + 1 from rfl, p18_a_succ, p18_c258, p18_c257]
  norm_num

theorem p18_a259 : a 259 = 775 := by
  rw [show (259 : ℕ) = 258 + 1 from rfl, p18_a_succ, p18_c259, p18_c258]
  norm_num

theorem p18_a260 : a 260 = 833 := by
  rw [show (260 : ℕ) = 259 + 1 from rfl, p18_a_succ, p18_c260, p18_c259]
  norm_num

theorem p18_a261 : a 261 = 784 := by
  rw [show (261 : ℕ) = 260 + 1 from rfl, p18_a_succ, p18_c261, p18_c260]
  norm_num

theorem p18_a262 : a 262 = 733 := by
  rw [show (262 : ℕ) = 261 + 1 from rfl, p18_a_succ, p18_c262, p18_c261]
  norm_num

theorem p18_a263 : a 263 = 737 := by
  rw [show (263 : ℕ) = 262 + 1 from rfl, p18_a_succ, p18_c263, p18_c262]
  norm_num

theorem p18_a264 : a 264 = 789 := by
  rw [show (264 : ℕ) = 263 + 1 from rfl, p18_a_succ, p18_c264, p18_c263]
  norm_num

theorem p18_a265 : a 265 = 848 := by
  rw [show (265 : ℕ) = 264 + 1 from rfl, p18_a_succ, p18_c265, p18_c264]
  norm_num

theorem p18_a266 : a 266 = 801 := by
  rw [show (266 : ℕ) = 265 + 1 from rfl, p18_a_succ, p18_c266, p18_c265]
  norm_num

theorem p18_a267 : a 267 = 747 := by
  rw [show (267 : ℕ) = 266 + 1 from rfl, p18_a_succ, p18_c267, p18_c266]
  norm_num

theorem p18_a268 : a 268 = 751 := by
  rw [show (268 : ℕ) = 267 + 1 from rfl, p18_a_succ, p18_c268, p18_c267]
  norm_num

theorem p18_a269 : a 269 = 806 := by
  rw [show (269 : ℕ) = 268 + 1 from rfl, p18_a_succ, p18_c269, p18_c268]
  norm_num

theorem p18_a270 : a 270 = 863 := by
  rw [show (270 : ℕ) = 269 + 1 from rfl, p18_a_succ, p18_c270, p18_c269]
  norm_num

theorem p18_a271 : a 271 = 815 := by
  rw [show (271 : ℕ) = 270 + 1 from rfl, p18_a_succ, p18_c271, p18_c270]
  norm_num

theorem p18_a272 : a 272 = 761 := by
  rw [show (272 : ℕ) = 271 + 1 from rfl, p18_a_succ, p18_c272, p18_c271]
  norm_num

theorem p18_a273 : a 273 = 764 := by
  rw [show (273 : ℕ) = 272 + 1 from rfl, p18_a_succ, p18_c273, p18_c272]
  norm_num

theorem p18_a274 : a 274 = 821 := by
  rw [show (274 : ℕ) = 273 + 1 from rfl, p18_a_succ, p18_c274, p18_c273]
  norm_num

theorem p18_a275 : a 275 = 879 := by
  rw [show (275 : ℕ) = 274 + 1 from rfl, p18_a_succ, p18_c275, p18_c274]
  norm_num

theorem p18_a276 : a 276 = 831 := by
  rw [show (276 : ℕ) = 275 + 1 from rfl, p18_a_succ, p18_c276, p18_c275]
  norm_num

theorem p18_a277 : a 277 = 776 := by
  rw [show (277 : ℕ) = 276 + 1 from rfl, p18_a_succ, p18_c277, p18_c276]
  norm_num

theorem p18_a278 : a 278 = 777 := by
  rw [show (278 : ℕ) = 277 + 1 from rfl, p18_a_succ, p18_c278, p18_c277]
  norm_num

theorem p18_a279 : a 279 = 837 := by
  rw [show (279 : ℕ) = 278 + 1 from rfl, p18_a_succ, p18_c279, p18_c278]
  norm_num

theorem p18_a280 : a 280 = 895 := by
  rw [show (280 : ℕ) = 279 + 1 from rfl, p18_a_succ, p18_c280, p18_c279]
  norm_num

theorem p18_a281 : a 281 = 844 := by
  rw [show (281 : ℕ) = 280 + 1 from rfl, p18_a_succ, p18_c281, p18_c280]
  norm_num

theorem p18_a282 : a 282 = 791 := by
  rw [show (282 : ℕ) = 281 + 1 from rfl, p18_a_succ, p18_c282, p18_c281]
  norm_num

theorem p18_a283 : a 283 = 791 := by
  rw [show (283 : ℕ) = 282 + 1 from rfl, p18_a_succ, p18_c283, p18_c282]
  norm_num

theorem p18_a284 : a 284 = 851 := by
  rw [show (284 : ℕ) = 283 + 1 from rfl, p18_a_succ, p18_c284, p18_c283]
  norm_num

theorem p18_a285 : a 285 = 912 := by
  rw [show (285 : ℕ) = 284 + 1 from rfl, p18_a_succ, p18_c285, p18_c284]
  norm_num

theorem p18_a286 : a 286 = 859 := by
  rw [show (286 : ℕ) = 285 + 1 from rfl, p18_a_succ, p18_c286, p18_c285]
  norm_num

theorem p18_a287 : a 287 = 805 := by
  rw [show (287 : ℕ) = 286 + 1 from rfl, p18_a_succ, p18_c287, p18_c286]
  norm_num

theorem p18_a288 : a 288 = 805 := by
  rw [show (288 : ℕ) = 287 + 1 from rfl, p18_a_succ, p18_c288, p18_c287]
  norm_num

theorem p18_a289 : a 289 = 866 := by
  rw [show (289 : ℕ) = 288 + 1 from rfl, p18_a_succ, p18_c289, p18_c288]
  norm_num

theorem p18_a290 : a 290 = 929 := by
  rw [show (290 : ℕ) = 289 + 1 from rfl, p18_a_succ, p18_c290, p18_c289]
  norm_num

theorem p18_a291 : a 291 = 873 := by
  rw [show (291 : ℕ) = 290 + 1 from rfl, p18_a_succ, p18_c291, p18_c290]
  norm_num

theorem p18_a292 : a 292 = 819 := by
  rw [show (292 : ℕ) = 291 + 1 from rfl, p18_a_succ, p18_c292, p18_c291]
  norm_num

theorem p18_a293 : a 293 = 820 := by
  rw [show (293 : ℕ) = 292 + 1 from rfl, p18_a_succ, p18_c293, p18_c292]
  norm_num

theorem p18_r0 : a 21 = a 20 - a 19 + a 18 - 2 * a 17 + 3 * a 16 - 3 * a 15 + 3 * a 14 - 3 * a 13 + 4 * a 12 - 3 * a 11 + 3 * a 10 - 3 * a 9 + 3 * a 8 - 2 * a 7 + a 6 - a 5 + a 4 - a 3 := by
  rw [p18_a21, p18_a20, p18_a19, p18_a18, p18_a17, p18_a16, p18_a15, p18_a14, p18_a13, p18_a12, p18_a11, p18_a10, p18_a9, p18_a8, p18_a7, p18_a6, p18_a5, p18_a4, p18_a3]
  norm_num

theorem p18_r1 : a 22 = a 21 - a 20 + a 19 - 2 * a 18 + 3 * a 17 - 3 * a 16 + 3 * a 15 - 3 * a 14 + 4 * a 13 - 3 * a 12 + 3 * a 11 - 3 * a 10 + 3 * a 9 - 2 * a 8 + a 7 - a 6 + a 5 - a 4 := by
  rw [p18_a22, p18_a21, p18_a20, p18_a19, p18_a18, p18_a17, p18_a16, p18_a15, p18_a14, p18_a13, p18_a12, p18_a11, p18_a10, p18_a9, p18_a8, p18_a7, p18_a6, p18_a5, p18_a4]
  norm_num

theorem p18_r2 : a 23 = a 22 - a 21 + a 20 - 2 * a 19 + 3 * a 18 - 3 * a 17 + 3 * a 16 - 3 * a 15 + 4 * a 14 - 3 * a 13 + 3 * a 12 - 3 * a 11 + 3 * a 10 - 2 * a 9 + a 8 - a 7 + a 6 - a 5 := by
  rw [p18_a23, p18_a22, p18_a21, p18_a20, p18_a19, p18_a18, p18_a17, p18_a16, p18_a15, p18_a14, p18_a13, p18_a12, p18_a11, p18_a10, p18_a9, p18_a8, p18_a7, p18_a6, p18_a5]
  norm_num

theorem p18_r3 : a 24 = a 23 - a 22 + a 21 - 2 * a 20 + 3 * a 19 - 3 * a 18 + 3 * a 17 - 3 * a 16 + 4 * a 15 - 3 * a 14 + 3 * a 13 - 3 * a 12 + 3 * a 11 - 2 * a 10 + a 9 - a 8 + a 7 - a 6 := by
  rw [p18_a24, p18_a23, p18_a22, p18_a21, p18_a20, p18_a19, p18_a18, p18_a17, p18_a16, p18_a15, p18_a14, p18_a13, p18_a12, p18_a11, p18_a10, p18_a9, p18_a8, p18_a7, p18_a6]
  norm_num

theorem p18_r4 : a 25 = a 24 - a 23 + a 22 - 2 * a 21 + 3 * a 20 - 3 * a 19 + 3 * a 18 - 3 * a 17 + 4 * a 16 - 3 * a 15 + 3 * a 14 - 3 * a 13 + 3 * a 12 - 2 * a 11 + a 10 - a 9 + a 8 - a 7 := by
  rw [p18_a25, p18_a24, p18_a23, p18_a22, p18_a21, p18_a20, p18_a19, p18_a18, p18_a17, p18_a16, p18_a15, p18_a14, p18_a13, p18_a12, p18_a11, p18_a10, p18_a9, p18_a8, p18_a7]
  norm_num

theorem p18_r5 : a 26 = a 25 - a 24 + a 23 - 2 * a 22 + 3 * a 21 - 3 * a 20 + 3 * a 19 - 3 * a 18 + 4 * a 17 - 3 * a 16 + 3 * a 15 - 3 * a 14 + 3 * a 13 - 2 * a 12 + a 11 - a 10 + a 9 - a 8 := by
  rw [p18_a26, p18_a25, p18_a24, p18_a23, p18_a22, p18_a21, p18_a20, p18_a19, p18_a18, p18_a17, p18_a16, p18_a15, p18_a14, p18_a13, p18_a12, p18_a11, p18_a10, p18_a9, p18_a8]
  norm_num

theorem p18_r6 : a 27 = a 26 - a 25 + a 24 - 2 * a 23 + 3 * a 22 - 3 * a 21 + 3 * a 20 - 3 * a 19 + 4 * a 18 - 3 * a 17 + 3 * a 16 - 3 * a 15 + 3 * a 14 - 2 * a 13 + a 12 - a 11 + a 10 - a 9 := by
  rw [p18_a27, p18_a26, p18_a25, p18_a24, p18_a23, p18_a22, p18_a21, p18_a20, p18_a19, p18_a18, p18_a17, p18_a16, p18_a15, p18_a14, p18_a13, p18_a12, p18_a11, p18_a10, p18_a9]
  norm_num

theorem p18_r7 : a 28 = a 27 - a 26 + a 25 - 2 * a 24 + 3 * a 23 - 3 * a 22 + 3 * a 21 - 3 * a 20 + 4 * a 19 - 3 * a 18 + 3 * a 17 - 3 * a 16 + 3 * a 15 - 2 * a 14 + a 13 - a 12 + a 11 - a 10 := by
  rw [p18_a28, p18_a27, p18_a26, p18_a25, p18_a24, p18_a23, p18_a22, p18_a21, p18_a20, p18_a19, p18_a18, p18_a17, p18_a16, p18_a15, p18_a14, p18_a13, p18_a12, p18_a11, p18_a10]
  norm_num

theorem p18_r8 : a 29 = a 28 - a 27 + a 26 - 2 * a 25 + 3 * a 24 - 3 * a 23 + 3 * a 22 - 3 * a 21 + 4 * a 20 - 3 * a 19 + 3 * a 18 - 3 * a 17 + 3 * a 16 - 2 * a 15 + a 14 - a 13 + a 12 - a 11 := by
  rw [p18_a29, p18_a28, p18_a27, p18_a26, p18_a25, p18_a24, p18_a23, p18_a22, p18_a21, p18_a20, p18_a19, p18_a18, p18_a17, p18_a16, p18_a15, p18_a14, p18_a13, p18_a12, p18_a11]
  norm_num

theorem p18_r9 : a 30 = a 29 - a 28 + a 27 - 2 * a 26 + 3 * a 25 - 3 * a 24 + 3 * a 23 - 3 * a 22 + 4 * a 21 - 3 * a 20 + 3 * a 19 - 3 * a 18 + 3 * a 17 - 2 * a 16 + a 15 - a 14 + a 13 - a 12 := by
  rw [p18_a30, p18_a29, p18_a28, p18_a27, p18_a26, p18_a25, p18_a24, p18_a23, p18_a22, p18_a21, p18_a20, p18_a19, p18_a18, p18_a17, p18_a16, p18_a15, p18_a14, p18_a13, p18_a12]
  norm_num

theorem p18_r10 : a 31 = a 30 - a 29 + a 28 - 2 * a 27 + 3 * a 26 - 3 * a 25 + 3 * a 24 - 3 * a 23 + 4 * a 22 - 3 * a 21 + 3 * a 20 - 3 * a 19 + 3 * a 18 - 2 * a 17 + a 16 - a 15 + a 14 - a 13 := by
  rw [p18_a31, p18_a30, p18_a29, p18_a28, p18_a27, p18_a26, p18_a25, p18_a24, p18_a23, p18_a22, p18_a21, p18_a20, p18_a19, p18_a18, p18_a17, p18_a16, p18_a15, p18_a14, p18_a13]
  norm_num

theorem p18_r11 : a 32 = a 31 - a 30 + a 29 - 2 * a 28 + 3 * a 27 - 3 * a 26 + 3 * a 25 - 3 * a 24 + 4 * a 23 - 3 * a 22 + 3 * a 21 - 3 * a 20 + 3 * a 19 - 2 * a 18 + a 17 - a 16 + a 15 - a 14 := by
  rw [p18_a32, p18_a31, p18_a30, p18_a29, p18_a28, p18_a27, p18_a26, p18_a25, p18_a24, p18_a23, p18_a22, p18_a21, p18_a20, p18_a19, p18_a18, p18_a17, p18_a16, p18_a15, p18_a14]
  norm_num

theorem p18_r12 : a 33 = a 32 - a 31 + a 30 - 2 * a 29 + 3 * a 28 - 3 * a 27 + 3 * a 26 - 3 * a 25 + 4 * a 24 - 3 * a 23 + 3 * a 22 - 3 * a 21 + 3 * a 20 - 2 * a 19 + a 18 - a 17 + a 16 - a 15 := by
  rw [p18_a33, p18_a32, p18_a31, p18_a30, p18_a29, p18_a28, p18_a27, p18_a26, p18_a25, p18_a24, p18_a23, p18_a22, p18_a21, p18_a20, p18_a19, p18_a18, p18_a17, p18_a16, p18_a15]
  norm_num

theorem p18_r13 : a 34 = a 33 - a 32 + a 31 - 2 * a 30 + 3 * a 29 - 3 * a 28 + 3 * a 27 - 3 * a 26 + 4 * a 25 - 3 * a 24 + 3 * a 23 - 3 * a 22 + 3 * a 21 - 2 * a 20 + a 19 - a 18 + a 17 - a 16 := by
  rw [p18_a34, p18_a33, p18_a32, p18_a31, p18_a30, p18_a29, p18_a28, p18_a27, p18_a26, p18_a25, p18_a24, p18_a23, p18_a22, p18_a21, p18_a20, p18_a19, p18_a18, p18_a17, p18_a16]
  norm_num

theorem p18_r14 : a 35 = a 34 - a 33 + a 32 - 2 * a 31 + 3 * a 30 - 3 * a 29 + 3 * a 28 - 3 * a 27 + 4 * a 26 - 3 * a 25 + 3 * a 24 - 3 * a 23 + 3 * a 22 - 2 * a 21 + a 20 - a 19 + a 18 - a 17 := by
  rw [p18_a35, p18_a34, p18_a33, p18_a32, p18_a31, p18_a30, p18_a29, p18_a28, p18_a27, p18_a26, p18_a25, p18_a24, p18_a23, p18_a22, p18_a21, p18_a20, p18_a19, p18_a18, p18_a17]
  norm_num

theorem p18_r15 : a 36 = a 35 - a 34 + a 33 - 2 * a 32 + 3 * a 31 - 3 * a 30 + 3 * a 29 - 3 * a 28 + 4 * a 27 - 3 * a 26 + 3 * a 25 - 3 * a 24 + 3 * a 23 - 2 * a 22 + a 21 - a 20 + a 19 - a 18 := by
  rw [p18_a36, p18_a35, p18_a34, p18_a33, p18_a32, p18_a31, p18_a30, p18_a29, p18_a28, p18_a27, p18_a26, p18_a25, p18_a24, p18_a23, p18_a22, p18_a21, p18_a20, p18_a19, p18_a18]
  norm_num

theorem p18_r16 : a 37 = a 36 - a 35 + a 34 - 2 * a 33 + 3 * a 32 - 3 * a 31 + 3 * a 30 - 3 * a 29 + 4 * a 28 - 3 * a 27 + 3 * a 26 - 3 * a 25 + 3 * a 24 - 2 * a 23 + a 22 - a 21 + a 20 - a 19 := by
  rw [p18_a37, p18_a36, p18_a35, p18_a34, p18_a33, p18_a32, p18_a31, p18_a30, p18_a29, p18_a28, p18_a27, p18_a26, p18_a25, p18_a24, p18_a23, p18_a22, p18_a21, p18_a20, p18_a19]
  norm_num

theorem p18_r17 : a 38 = a 37 - a 36 + a 35 - 2 * a 34 + 3 * a 33 - 3 * a 32 + 3 * a 31 - 3 * a 30 + 4 * a 29 - 3 * a 28 + 3 * a 27 - 3 * a 26 + 3 * a 25 - 2 * a 24 + a 23 - a 22 + a 21 - a 20 := by
  rw [p18_a38, p18_a37, p18_a36, p18_a35, p18_a34, p18_a33, p18_a32, p18_a31, p18_a30, p18_a29, p18_a28, p18_a27, p18_a26, p18_a25, p18_a24, p18_a23, p18_a22, p18_a21, p18_a20]
  norm_num

theorem p18_r18 : a 39 = a 38 - a 37 + a 36 - 2 * a 35 + 3 * a 34 - 3 * a 33 + 3 * a 32 - 3 * a 31 + 4 * a 30 - 3 * a 29 + 3 * a 28 - 3 * a 27 + 3 * a 26 - 2 * a 25 + a 24 - a 23 + a 22 - a 21 := by
  rw [p18_a39, p18_a38, p18_a37, p18_a36, p18_a35, p18_a34, p18_a33, p18_a32, p18_a31, p18_a30, p18_a29, p18_a28, p18_a27, p18_a26, p18_a25, p18_a24, p18_a23, p18_a22, p18_a21]
  norm_num

theorem p18_r19 : a 40 = a 39 - a 38 + a 37 - 2 * a 36 + 3 * a 35 - 3 * a 34 + 3 * a 33 - 3 * a 32 + 4 * a 31 - 3 * a 30 + 3 * a 29 - 3 * a 28 + 3 * a 27 - 2 * a 26 + a 25 - a 24 + a 23 - a 22 := by
  rw [p18_a40, p18_a39, p18_a38, p18_a37, p18_a36, p18_a35, p18_a34, p18_a33, p18_a32, p18_a31, p18_a30, p18_a29, p18_a28, p18_a27, p18_a26, p18_a25, p18_a24, p18_a23, p18_a22]
  norm_num

theorem p18_r20 : a 41 = a 40 - a 39 + a 38 - 2 * a 37 + 3 * a 36 - 3 * a 35 + 3 * a 34 - 3 * a 33 + 4 * a 32 - 3 * a 31 + 3 * a 30 - 3 * a 29 + 3 * a 28 - 2 * a 27 + a 26 - a 25 + a 24 - a 23 := by
  rw [p18_a41, p18_a40, p18_a39, p18_a38, p18_a37, p18_a36, p18_a35, p18_a34, p18_a33, p18_a32, p18_a31, p18_a30, p18_a29, p18_a28, p18_a27, p18_a26, p18_a25, p18_a24, p18_a23]
  norm_num

theorem p18_r21 : a 42 = a 41 - a 40 + a 39 - 2 * a 38 + 3 * a 37 - 3 * a 36 + 3 * a 35 - 3 * a 34 + 4 * a 33 - 3 * a 32 + 3 * a 31 - 3 * a 30 + 3 * a 29 - 2 * a 28 + a 27 - a 26 + a 25 - a 24 := by
  rw [p18_a42, p18_a41, p18_a40, p18_a39, p18_a38, p18_a37, p18_a36, p18_a35, p18_a34, p18_a33, p18_a32, p18_a31, p18_a30, p18_a29, p18_a28, p18_a27, p18_a26, p18_a25, p18_a24]
  norm_num

theorem p18_r22 : a 43 = a 42 - a 41 + a 40 - 2 * a 39 + 3 * a 38 - 3 * a 37 + 3 * a 36 - 3 * a 35 + 4 * a 34 - 3 * a 33 + 3 * a 32 - 3 * a 31 + 3 * a 30 - 2 * a 29 + a 28 - a 27 + a 26 - a 25 := by
  rw [p18_a43, p18_a42, p18_a41, p18_a40, p18_a39, p18_a38, p18_a37, p18_a36, p18_a35, p18_a34, p18_a33, p18_a32, p18_a31, p18_a30, p18_a29, p18_a28, p18_a27, p18_a26, p18_a25]
  norm_num

theorem p18_r23 : a 44 = a 43 - a 42 + a 41 - 2 * a 40 + 3 * a 39 - 3 * a 38 + 3 * a 37 - 3 * a 36 + 4 * a 35 - 3 * a 34 + 3 * a 33 - 3 * a 32 + 3 * a 31 - 2 * a 30 + a 29 - a 28 + a 27 - a 26 := by
  rw [p18_a44, p18_a43, p18_a42, p18_a41, p18_a40, p18_a39, p18_a38, p18_a37, p18_a36, p18_a35, p18_a34, p18_a33, p18_a32, p18_a31, p18_a30, p18_a29, p18_a28, p18_a27, p18_a26]
  norm_num

theorem p18_r24 : a 45 = a 44 - a 43 + a 42 - 2 * a 41 + 3 * a 40 - 3 * a 39 + 3 * a 38 - 3 * a 37 + 4 * a 36 - 3 * a 35 + 3 * a 34 - 3 * a 33 + 3 * a 32 - 2 * a 31 + a 30 - a 29 + a 28 - a 27 := by
  rw [p18_a45, p18_a44, p18_a43, p18_a42, p18_a41, p18_a40, p18_a39, p18_a38, p18_a37, p18_a36, p18_a35, p18_a34, p18_a33, p18_a32, p18_a31, p18_a30, p18_a29, p18_a28, p18_a27]
  norm_num

theorem p18_r25 : a 46 = a 45 - a 44 + a 43 - 2 * a 42 + 3 * a 41 - 3 * a 40 + 3 * a 39 - 3 * a 38 + 4 * a 37 - 3 * a 36 + 3 * a 35 - 3 * a 34 + 3 * a 33 - 2 * a 32 + a 31 - a 30 + a 29 - a 28 := by
  rw [p18_a46, p18_a45, p18_a44, p18_a43, p18_a42, p18_a41, p18_a40, p18_a39, p18_a38, p18_a37, p18_a36, p18_a35, p18_a34, p18_a33, p18_a32, p18_a31, p18_a30, p18_a29, p18_a28]
  norm_num

theorem p18_r26 : a 47 = a 46 - a 45 + a 44 - 2 * a 43 + 3 * a 42 - 3 * a 41 + 3 * a 40 - 3 * a 39 + 4 * a 38 - 3 * a 37 + 3 * a 36 - 3 * a 35 + 3 * a 34 - 2 * a 33 + a 32 - a 31 + a 30 - a 29 := by
  rw [p18_a47, p18_a46, p18_a45, p18_a44, p18_a43, p18_a42, p18_a41, p18_a40, p18_a39, p18_a38, p18_a37, p18_a36, p18_a35, p18_a34, p18_a33, p18_a32, p18_a31, p18_a30, p18_a29]
  norm_num

theorem p18_r27 : a 48 = a 47 - a 46 + a 45 - 2 * a 44 + 3 * a 43 - 3 * a 42 + 3 * a 41 - 3 * a 40 + 4 * a 39 - 3 * a 38 + 3 * a 37 - 3 * a 36 + 3 * a 35 - 2 * a 34 + a 33 - a 32 + a 31 - a 30 := by
  rw [p18_a48, p18_a47, p18_a46, p18_a45, p18_a44, p18_a43, p18_a42, p18_a41, p18_a40, p18_a39, p18_a38, p18_a37, p18_a36, p18_a35, p18_a34, p18_a33, p18_a32, p18_a31, p18_a30]
  norm_num

theorem p18_r28 : a 49 = a 48 - a 47 + a 46 - 2 * a 45 + 3 * a 44 - 3 * a 43 + 3 * a 42 - 3 * a 41 + 4 * a 40 - 3 * a 39 + 3 * a 38 - 3 * a 37 + 3 * a 36 - 2 * a 35 + a 34 - a 33 + a 32 - a 31 := by
  rw [p18_a49, p18_a48, p18_a47, p18_a46, p18_a45, p18_a44, p18_a43, p18_a42, p18_a41, p18_a40, p18_a39, p18_a38, p18_a37, p18_a36, p18_a35, p18_a34, p18_a33, p18_a32, p18_a31]
  norm_num

theorem p18_r29 : a 50 = a 49 - a 48 + a 47 - 2 * a 46 + 3 * a 45 - 3 * a 44 + 3 * a 43 - 3 * a 42 + 4 * a 41 - 3 * a 40 + 3 * a 39 - 3 * a 38 + 3 * a 37 - 2 * a 36 + a 35 - a 34 + a 33 - a 32 := by
  rw [p18_a50, p18_a49, p18_a48, p18_a47, p18_a46, p18_a45, p18_a44, p18_a43, p18_a42, p18_a41, p18_a40, p18_a39, p18_a38, p18_a37, p18_a36, p18_a35, p18_a34, p18_a33, p18_a32]
  norm_num

theorem p18_r30 : a 51 = a 50 - a 49 + a 48 - 2 * a 47 + 3 * a 46 - 3 * a 45 + 3 * a 44 - 3 * a 43 + 4 * a 42 - 3 * a 41 + 3 * a 40 - 3 * a 39 + 3 * a 38 - 2 * a 37 + a 36 - a 35 + a 34 - a 33 := by
  rw [p18_a51, p18_a50, p18_a49, p18_a48, p18_a47, p18_a46, p18_a45, p18_a44, p18_a43, p18_a42, p18_a41, p18_a40, p18_a39, p18_a38, p18_a37, p18_a36, p18_a35, p18_a34, p18_a33]
  norm_num

theorem p18_r31 : a 52 = a 51 - a 50 + a 49 - 2 * a 48 + 3 * a 47 - 3 * a 46 + 3 * a 45 - 3 * a 44 + 4 * a 43 - 3 * a 42 + 3 * a 41 - 3 * a 40 + 3 * a 39 - 2 * a 38 + a 37 - a 36 + a 35 - a 34 := by
  rw [p18_a52, p18_a51, p18_a50, p18_a49, p18_a48, p18_a47, p18_a46, p18_a45, p18_a44, p18_a43, p18_a42, p18_a41, p18_a40, p18_a39, p18_a38, p18_a37, p18_a36, p18_a35, p18_a34]
  norm_num

theorem p18_r32 : a 53 = a 52 - a 51 + a 50 - 2 * a 49 + 3 * a 48 - 3 * a 47 + 3 * a 46 - 3 * a 45 + 4 * a 44 - 3 * a 43 + 3 * a 42 - 3 * a 41 + 3 * a 40 - 2 * a 39 + a 38 - a 37 + a 36 - a 35 := by
  rw [p18_a53, p18_a52, p18_a51, p18_a50, p18_a49, p18_a48, p18_a47, p18_a46, p18_a45, p18_a44, p18_a43, p18_a42, p18_a41, p18_a40, p18_a39, p18_a38, p18_a37, p18_a36, p18_a35]
  norm_num

theorem p18_r33 : a 54 = a 53 - a 52 + a 51 - 2 * a 50 + 3 * a 49 - 3 * a 48 + 3 * a 47 - 3 * a 46 + 4 * a 45 - 3 * a 44 + 3 * a 43 - 3 * a 42 + 3 * a 41 - 2 * a 40 + a 39 - a 38 + a 37 - a 36 := by
  rw [p18_a54, p18_a53, p18_a52, p18_a51, p18_a50, p18_a49, p18_a48, p18_a47, p18_a46, p18_a45, p18_a44, p18_a43, p18_a42, p18_a41, p18_a40, p18_a39, p18_a38, p18_a37, p18_a36]
  norm_num

theorem p18_r34 : a 55 = a 54 - a 53 + a 52 - 2 * a 51 + 3 * a 50 - 3 * a 49 + 3 * a 48 - 3 * a 47 + 4 * a 46 - 3 * a 45 + 3 * a 44 - 3 * a 43 + 3 * a 42 - 2 * a 41 + a 40 - a 39 + a 38 - a 37 := by
  rw [p18_a55, p18_a54, p18_a53, p18_a52, p18_a51, p18_a50, p18_a49, p18_a48, p18_a47, p18_a46, p18_a45, p18_a44, p18_a43, p18_a42, p18_a41, p18_a40, p18_a39, p18_a38, p18_a37]
  norm_num

theorem p18_r35 : a 56 = a 55 - a 54 + a 53 - 2 * a 52 + 3 * a 51 - 3 * a 50 + 3 * a 49 - 3 * a 48 + 4 * a 47 - 3 * a 46 + 3 * a 45 - 3 * a 44 + 3 * a 43 - 2 * a 42 + a 41 - a 40 + a 39 - a 38 := by
  rw [p18_a56, p18_a55, p18_a54, p18_a53, p18_a52, p18_a51, p18_a50, p18_a49, p18_a48, p18_a47, p18_a46, p18_a45, p18_a44, p18_a43, p18_a42, p18_a41, p18_a40, p18_a39, p18_a38]
  norm_num

theorem p18_r36 : a 57 = a 56 - a 55 + a 54 - 2 * a 53 + 3 * a 52 - 3 * a 51 + 3 * a 50 - 3 * a 49 + 4 * a 48 - 3 * a 47 + 3 * a 46 - 3 * a 45 + 3 * a 44 - 2 * a 43 + a 42 - a 41 + a 40 - a 39 := by
  rw [p18_a57, p18_a56, p18_a55, p18_a54, p18_a53, p18_a52, p18_a51, p18_a50, p18_a49, p18_a48, p18_a47, p18_a46, p18_a45, p18_a44, p18_a43, p18_a42, p18_a41, p18_a40, p18_a39]
  norm_num

theorem p18_r37 : a 58 = a 57 - a 56 + a 55 - 2 * a 54 + 3 * a 53 - 3 * a 52 + 3 * a 51 - 3 * a 50 + 4 * a 49 - 3 * a 48 + 3 * a 47 - 3 * a 46 + 3 * a 45 - 2 * a 44 + a 43 - a 42 + a 41 - a 40 := by
  rw [p18_a58, p18_a57, p18_a56, p18_a55, p18_a54, p18_a53, p18_a52, p18_a51, p18_a50, p18_a49, p18_a48, p18_a47, p18_a46, p18_a45, p18_a44, p18_a43, p18_a42, p18_a41, p18_a40]
  norm_num

theorem p18_r38 : a 59 = a 58 - a 57 + a 56 - 2 * a 55 + 3 * a 54 - 3 * a 53 + 3 * a 52 - 3 * a 51 + 4 * a 50 - 3 * a 49 + 3 * a 48 - 3 * a 47 + 3 * a 46 - 2 * a 45 + a 44 - a 43 + a 42 - a 41 := by
  rw [p18_a59, p18_a58, p18_a57, p18_a56, p18_a55, p18_a54, p18_a53, p18_a52, p18_a51, p18_a50, p18_a49, p18_a48, p18_a47, p18_a46, p18_a45, p18_a44, p18_a43, p18_a42, p18_a41]
  norm_num

theorem p18_r39 : a 60 = a 59 - a 58 + a 57 - 2 * a 56 + 3 * a 55 - 3 * a 54 + 3 * a 53 - 3 * a 52 + 4 * a 51 - 3 * a 50 + 3 * a 49 - 3 * a 48 + 3 * a 47 - 2 * a 46 + a 45 - a 44 + a 43 - a 42 := by
  rw [p18_a60, p18_a59, p18_a58, p18_a57, p18_a56, p18_a55, p18_a54, p18_a53, p18_a52, p18_a51, p18_a50, p18_a49, p18_a48, p18_a47, p18_a46, p18_a45, p18_a44, p18_a43, p18_a42]
  norm_num

theorem p18_r40 : a 61 = a 60 - a 59 + a 58 - 2 * a 57 + 3 * a 56 - 3 * a 55 + 3 * a 54 - 3 * a 53 + 4 * a 52 - 3 * a 51 + 3 * a 50 - 3 * a 49 + 3 * a 48 - 2 * a 47 + a 46 - a 45 + a 44 - a 43 := by
  rw [p18_a61, p18_a60, p18_a59, p18_a58, p18_a57, p18_a56, p18_a55, p18_a54, p18_a53, p18_a52, p18_a51, p18_a50, p18_a49, p18_a48, p18_a47, p18_a46, p18_a45, p18_a44, p18_a43]
  norm_num

theorem p18_r41 : a 62 = a 61 - a 60 + a 59 - 2 * a 58 + 3 * a 57 - 3 * a 56 + 3 * a 55 - 3 * a 54 + 4 * a 53 - 3 * a 52 + 3 * a 51 - 3 * a 50 + 3 * a 49 - 2 * a 48 + a 47 - a 46 + a 45 - a 44 := by
  rw [p18_a62, p18_a61, p18_a60, p18_a59, p18_a58, p18_a57, p18_a56, p18_a55, p18_a54, p18_a53, p18_a52, p18_a51, p18_a50, p18_a49, p18_a48, p18_a47, p18_a46, p18_a45, p18_a44]
  norm_num

theorem p18_r42 : a 63 = a 62 - a 61 + a 60 - 2 * a 59 + 3 * a 58 - 3 * a 57 + 3 * a 56 - 3 * a 55 + 4 * a 54 - 3 * a 53 + 3 * a 52 - 3 * a 51 + 3 * a 50 - 2 * a 49 + a 48 - a 47 + a 46 - a 45 := by
  rw [p18_a63, p18_a62, p18_a61, p18_a60, p18_a59, p18_a58, p18_a57, p18_a56, p18_a55, p18_a54, p18_a53, p18_a52, p18_a51, p18_a50, p18_a49, p18_a48, p18_a47, p18_a46, p18_a45]
  norm_num

theorem p18_r43 : a 64 = a 63 - a 62 + a 61 - 2 * a 60 + 3 * a 59 - 3 * a 58 + 3 * a 57 - 3 * a 56 + 4 * a 55 - 3 * a 54 + 3 * a 53 - 3 * a 52 + 3 * a 51 - 2 * a 50 + a 49 - a 48 + a 47 - a 46 := by
  rw [p18_a64, p18_a63, p18_a62, p18_a61, p18_a60, p18_a59, p18_a58, p18_a57, p18_a56, p18_a55, p18_a54, p18_a53, p18_a52, p18_a51, p18_a50, p18_a49, p18_a48, p18_a47, p18_a46]
  norm_num

theorem p18_r44 : a 65 = a 64 - a 63 + a 62 - 2 * a 61 + 3 * a 60 - 3 * a 59 + 3 * a 58 - 3 * a 57 + 4 * a 56 - 3 * a 55 + 3 * a 54 - 3 * a 53 + 3 * a 52 - 2 * a 51 + a 50 - a 49 + a 48 - a 47 := by
  rw [p18_a65, p18_a64, p18_a63, p18_a62, p18_a61, p18_a60, p18_a59, p18_a58, p18_a57, p18_a56, p18_a55, p18_a54, p18_a53, p18_a52, p18_a51, p18_a50, p18_a49, p18_a48, p18_a47]
  norm_num

theorem p18_r45 : a 66 = a 65 - a 64 + a 63 - 2 * a 62 + 3 * a 61 - 3 * a 60 + 3 * a 59 - 3 * a 58 + 4 * a 57 - 3 * a 56 + 3 * a 55 - 3 * a 54 + 3 * a 53 - 2 * a 52 + a 51 - a 50 + a 49 - a 48 := by
  rw [p18_a66, p18_a65, p18_a64, p18_a63, p18_a62, p18_a61, p18_a60, p18_a59, p18_a58, p18_a57, p18_a56, p18_a55, p18_a54, p18_a53, p18_a52, p18_a51, p18_a50, p18_a49, p18_a48]
  norm_num

theorem p18_r46 : a 67 = a 66 - a 65 + a 64 - 2 * a 63 + 3 * a 62 - 3 * a 61 + 3 * a 60 - 3 * a 59 + 4 * a 58 - 3 * a 57 + 3 * a 56 - 3 * a 55 + 3 * a 54 - 2 * a 53 + a 52 - a 51 + a 50 - a 49 := by
  rw [p18_a67, p18_a66, p18_a65, p18_a64, p18_a63, p18_a62, p18_a61, p18_a60, p18_a59, p18_a58, p18_a57, p18_a56, p18_a55, p18_a54, p18_a53, p18_a52, p18_a51, p18_a50, p18_a49]
  norm_num

theorem p18_r47 : a 68 = a 67 - a 66 + a 65 - 2 * a 64 + 3 * a 63 - 3 * a 62 + 3 * a 61 - 3 * a 60 + 4 * a 59 - 3 * a 58 + 3 * a 57 - 3 * a 56 + 3 * a 55 - 2 * a 54 + a 53 - a 52 + a 51 - a 50 := by
  rw [p18_a68, p18_a67, p18_a66, p18_a65, p18_a64, p18_a63, p18_a62, p18_a61, p18_a60, p18_a59, p18_a58, p18_a57, p18_a56, p18_a55, p18_a54, p18_a53, p18_a52, p18_a51, p18_a50]
  norm_num

theorem p18_r48 : a 69 = a 68 - a 67 + a 66 - 2 * a 65 + 3 * a 64 - 3 * a 63 + 3 * a 62 - 3 * a 61 + 4 * a 60 - 3 * a 59 + 3 * a 58 - 3 * a 57 + 3 * a 56 - 2 * a 55 + a 54 - a 53 + a 52 - a 51 := by
  rw [p18_a69, p18_a68, p18_a67, p18_a66, p18_a65, p18_a64, p18_a63, p18_a62, p18_a61, p18_a60, p18_a59, p18_a58, p18_a57, p18_a56, p18_a55, p18_a54, p18_a53, p18_a52, p18_a51]
  norm_num

theorem p18_r49 : a 70 = a 69 - a 68 + a 67 - 2 * a 66 + 3 * a 65 - 3 * a 64 + 3 * a 63 - 3 * a 62 + 4 * a 61 - 3 * a 60 + 3 * a 59 - 3 * a 58 + 3 * a 57 - 2 * a 56 + a 55 - a 54 + a 53 - a 52 := by
  rw [p18_a70, p18_a69, p18_a68, p18_a67, p18_a66, p18_a65, p18_a64, p18_a63, p18_a62, p18_a61, p18_a60, p18_a59, p18_a58, p18_a57, p18_a56, p18_a55, p18_a54, p18_a53, p18_a52]
  norm_num

theorem p18_r50 : a 71 = a 70 - a 69 + a 68 - 2 * a 67 + 3 * a 66 - 3 * a 65 + 3 * a 64 - 3 * a 63 + 4 * a 62 - 3 * a 61 + 3 * a 60 - 3 * a 59 + 3 * a 58 - 2 * a 57 + a 56 - a 55 + a 54 - a 53 := by
  rw [p18_a71, p18_a70, p18_a69, p18_a68, p18_a67, p18_a66, p18_a65, p18_a64, p18_a63, p18_a62, p18_a61, p18_a60, p18_a59, p18_a58, p18_a57, p18_a56, p18_a55, p18_a54, p18_a53]
  norm_num

theorem p18_r51 : a 72 = a 71 - a 70 + a 69 - 2 * a 68 + 3 * a 67 - 3 * a 66 + 3 * a 65 - 3 * a 64 + 4 * a 63 - 3 * a 62 + 3 * a 61 - 3 * a 60 + 3 * a 59 - 2 * a 58 + a 57 - a 56 + a 55 - a 54 := by
  rw [p18_a72, p18_a71, p18_a70, p18_a69, p18_a68, p18_a67, p18_a66, p18_a65, p18_a64, p18_a63, p18_a62, p18_a61, p18_a60, p18_a59, p18_a58, p18_a57, p18_a56, p18_a55, p18_a54]
  norm_num

theorem p18_r52 : a 73 = a 72 - a 71 + a 70 - 2 * a 69 + 3 * a 68 - 3 * a 67 + 3 * a 66 - 3 * a 65 + 4 * a 64 - 3 * a 63 + 3 * a 62 - 3 * a 61 + 3 * a 60 - 2 * a 59 + a 58 - a 57 + a 56 - a 55 := by
  rw [p18_a73, p18_a72, p18_a71, p18_a70, p18_a69, p18_a68, p18_a67, p18_a66, p18_a65, p18_a64, p18_a63, p18_a62, p18_a61, p18_a60, p18_a59, p18_a58, p18_a57, p18_a56, p18_a55]
  norm_num

theorem p18_r53 : a 74 = a 73 - a 72 + a 71 - 2 * a 70 + 3 * a 69 - 3 * a 68 + 3 * a 67 - 3 * a 66 + 4 * a 65 - 3 * a 64 + 3 * a 63 - 3 * a 62 + 3 * a 61 - 2 * a 60 + a 59 - a 58 + a 57 - a 56 := by
  rw [p18_a74, p18_a73, p18_a72, p18_a71, p18_a70, p18_a69, p18_a68, p18_a67, p18_a66, p18_a65, p18_a64, p18_a63, p18_a62, p18_a61, p18_a60, p18_a59, p18_a58, p18_a57, p18_a56]
  norm_num

theorem p18_r54 : a 75 = a 74 - a 73 + a 72 - 2 * a 71 + 3 * a 70 - 3 * a 69 + 3 * a 68 - 3 * a 67 + 4 * a 66 - 3 * a 65 + 3 * a 64 - 3 * a 63 + 3 * a 62 - 2 * a 61 + a 60 - a 59 + a 58 - a 57 := by
  rw [p18_a75, p18_a74, p18_a73, p18_a72, p18_a71, p18_a70, p18_a69, p18_a68, p18_a67, p18_a66, p18_a65, p18_a64, p18_a63, p18_a62, p18_a61, p18_a60, p18_a59, p18_a58, p18_a57]
  norm_num

theorem p18_r55 : a 76 = a 75 - a 74 + a 73 - 2 * a 72 + 3 * a 71 - 3 * a 70 + 3 * a 69 - 3 * a 68 + 4 * a 67 - 3 * a 66 + 3 * a 65 - 3 * a 64 + 3 * a 63 - 2 * a 62 + a 61 - a 60 + a 59 - a 58 := by
  rw [p18_a76, p18_a75, p18_a74, p18_a73, p18_a72, p18_a71, p18_a70, p18_a69, p18_a68, p18_a67, p18_a66, p18_a65, p18_a64, p18_a63, p18_a62, p18_a61, p18_a60, p18_a59, p18_a58]
  norm_num

theorem p18_r56 : a 77 = a 76 - a 75 + a 74 - 2 * a 73 + 3 * a 72 - 3 * a 71 + 3 * a 70 - 3 * a 69 + 4 * a 68 - 3 * a 67 + 3 * a 66 - 3 * a 65 + 3 * a 64 - 2 * a 63 + a 62 - a 61 + a 60 - a 59 := by
  rw [p18_a77, p18_a76, p18_a75, p18_a74, p18_a73, p18_a72, p18_a71, p18_a70, p18_a69, p18_a68, p18_a67, p18_a66, p18_a65, p18_a64, p18_a63, p18_a62, p18_a61, p18_a60, p18_a59]
  norm_num

theorem p18_r57 : a 78 = a 77 - a 76 + a 75 - 2 * a 74 + 3 * a 73 - 3 * a 72 + 3 * a 71 - 3 * a 70 + 4 * a 69 - 3 * a 68 + 3 * a 67 - 3 * a 66 + 3 * a 65 - 2 * a 64 + a 63 - a 62 + a 61 - a 60 := by
  rw [p18_a78, p18_a77, p18_a76, p18_a75, p18_a74, p18_a73, p18_a72, p18_a71, p18_a70, p18_a69, p18_a68, p18_a67, p18_a66, p18_a65, p18_a64, p18_a63, p18_a62, p18_a61, p18_a60]
  norm_num

theorem p18_r58 : a 79 = a 78 - a 77 + a 76 - 2 * a 75 + 3 * a 74 - 3 * a 73 + 3 * a 72 - 3 * a 71 + 4 * a 70 - 3 * a 69 + 3 * a 68 - 3 * a 67 + 3 * a 66 - 2 * a 65 + a 64 - a 63 + a 62 - a 61 := by
  rw [p18_a79, p18_a78, p18_a77, p18_a76, p18_a75, p18_a74, p18_a73, p18_a72, p18_a71, p18_a70, p18_a69, p18_a68, p18_a67, p18_a66, p18_a65, p18_a64, p18_a63, p18_a62, p18_a61]
  norm_num

theorem p18_r59 : a 80 = a 79 - a 78 + a 77 - 2 * a 76 + 3 * a 75 - 3 * a 74 + 3 * a 73 - 3 * a 72 + 4 * a 71 - 3 * a 70 + 3 * a 69 - 3 * a 68 + 3 * a 67 - 2 * a 66 + a 65 - a 64 + a 63 - a 62 := by
  rw [p18_a80, p18_a79, p18_a78, p18_a77, p18_a76, p18_a75, p18_a74, p18_a73, p18_a72, p18_a71, p18_a70, p18_a69, p18_a68, p18_a67, p18_a66, p18_a65, p18_a64, p18_a63, p18_a62]
  norm_num

theorem p18_r60 : a 81 = a 80 - a 79 + a 78 - 2 * a 77 + 3 * a 76 - 3 * a 75 + 3 * a 74 - 3 * a 73 + 4 * a 72 - 3 * a 71 + 3 * a 70 - 3 * a 69 + 3 * a 68 - 2 * a 67 + a 66 - a 65 + a 64 - a 63 := by
  rw [p18_a81, p18_a80, p18_a79, p18_a78, p18_a77, p18_a76, p18_a75, p18_a74, p18_a73, p18_a72, p18_a71, p18_a70, p18_a69, p18_a68, p18_a67, p18_a66, p18_a65, p18_a64, p18_a63]
  norm_num

theorem p18_r61 : a 82 = a 81 - a 80 + a 79 - 2 * a 78 + 3 * a 77 - 3 * a 76 + 3 * a 75 - 3 * a 74 + 4 * a 73 - 3 * a 72 + 3 * a 71 - 3 * a 70 + 3 * a 69 - 2 * a 68 + a 67 - a 66 + a 65 - a 64 := by
  rw [p18_a82, p18_a81, p18_a80, p18_a79, p18_a78, p18_a77, p18_a76, p18_a75, p18_a74, p18_a73, p18_a72, p18_a71, p18_a70, p18_a69, p18_a68, p18_a67, p18_a66, p18_a65, p18_a64]
  norm_num

theorem p18_r62 : a 83 = a 82 - a 81 + a 80 - 2 * a 79 + 3 * a 78 - 3 * a 77 + 3 * a 76 - 3 * a 75 + 4 * a 74 - 3 * a 73 + 3 * a 72 - 3 * a 71 + 3 * a 70 - 2 * a 69 + a 68 - a 67 + a 66 - a 65 := by
  rw [p18_a83, p18_a82, p18_a81, p18_a80, p18_a79, p18_a78, p18_a77, p18_a76, p18_a75, p18_a74, p18_a73, p18_a72, p18_a71, p18_a70, p18_a69, p18_a68, p18_a67, p18_a66, p18_a65]
  norm_num

theorem p18_r63 : a 84 = a 83 - a 82 + a 81 - 2 * a 80 + 3 * a 79 - 3 * a 78 + 3 * a 77 - 3 * a 76 + 4 * a 75 - 3 * a 74 + 3 * a 73 - 3 * a 72 + 3 * a 71 - 2 * a 70 + a 69 - a 68 + a 67 - a 66 := by
  rw [p18_a84, p18_a83, p18_a82, p18_a81, p18_a80, p18_a79, p18_a78, p18_a77, p18_a76, p18_a75, p18_a74, p18_a73, p18_a72, p18_a71, p18_a70, p18_a69, p18_a68, p18_a67, p18_a66]
  norm_num

theorem p18_r64 : a 85 = a 84 - a 83 + a 82 - 2 * a 81 + 3 * a 80 - 3 * a 79 + 3 * a 78 - 3 * a 77 + 4 * a 76 - 3 * a 75 + 3 * a 74 - 3 * a 73 + 3 * a 72 - 2 * a 71 + a 70 - a 69 + a 68 - a 67 := by
  rw [p18_a85, p18_a84, p18_a83, p18_a82, p18_a81, p18_a80, p18_a79, p18_a78, p18_a77, p18_a76, p18_a75, p18_a74, p18_a73, p18_a72, p18_a71, p18_a70, p18_a69, p18_a68, p18_a67]
  norm_num

theorem p18_r65 : a 86 = a 85 - a 84 + a 83 - 2 * a 82 + 3 * a 81 - 3 * a 80 + 3 * a 79 - 3 * a 78 + 4 * a 77 - 3 * a 76 + 3 * a 75 - 3 * a 74 + 3 * a 73 - 2 * a 72 + a 71 - a 70 + a 69 - a 68 := by
  rw [p18_a86, p18_a85, p18_a84, p18_a83, p18_a82, p18_a81, p18_a80, p18_a79, p18_a78, p18_a77, p18_a76, p18_a75, p18_a74, p18_a73, p18_a72, p18_a71, p18_a70, p18_a69, p18_a68]
  norm_num

theorem p18_r66 : a 87 = a 86 - a 85 + a 84 - 2 * a 83 + 3 * a 82 - 3 * a 81 + 3 * a 80 - 3 * a 79 + 4 * a 78 - 3 * a 77 + 3 * a 76 - 3 * a 75 + 3 * a 74 - 2 * a 73 + a 72 - a 71 + a 70 - a 69 := by
  rw [p18_a87, p18_a86, p18_a85, p18_a84, p18_a83, p18_a82, p18_a81, p18_a80, p18_a79, p18_a78, p18_a77, p18_a76, p18_a75, p18_a74, p18_a73, p18_a72, p18_a71, p18_a70, p18_a69]
  norm_num

theorem p18_r67 : a 88 = a 87 - a 86 + a 85 - 2 * a 84 + 3 * a 83 - 3 * a 82 + 3 * a 81 - 3 * a 80 + 4 * a 79 - 3 * a 78 + 3 * a 77 - 3 * a 76 + 3 * a 75 - 2 * a 74 + a 73 - a 72 + a 71 - a 70 := by
  rw [p18_a88, p18_a87, p18_a86, p18_a85, p18_a84, p18_a83, p18_a82, p18_a81, p18_a80, p18_a79, p18_a78, p18_a77, p18_a76, p18_a75, p18_a74, p18_a73, p18_a72, p18_a71, p18_a70]
  norm_num

theorem p18_r68 : a 89 = a 88 - a 87 + a 86 - 2 * a 85 + 3 * a 84 - 3 * a 83 + 3 * a 82 - 3 * a 81 + 4 * a 80 - 3 * a 79 + 3 * a 78 - 3 * a 77 + 3 * a 76 - 2 * a 75 + a 74 - a 73 + a 72 - a 71 := by
  rw [p18_a89, p18_a88, p18_a87, p18_a86, p18_a85, p18_a84, p18_a83, p18_a82, p18_a81, p18_a80, p18_a79, p18_a78, p18_a77, p18_a76, p18_a75, p18_a74, p18_a73, p18_a72, p18_a71]
  norm_num

theorem p18_r69 : a 90 = a 89 - a 88 + a 87 - 2 * a 86 + 3 * a 85 - 3 * a 84 + 3 * a 83 - 3 * a 82 + 4 * a 81 - 3 * a 80 + 3 * a 79 - 3 * a 78 + 3 * a 77 - 2 * a 76 + a 75 - a 74 + a 73 - a 72 := by
  rw [p18_a90, p18_a89, p18_a88, p18_a87, p18_a86, p18_a85, p18_a84, p18_a83, p18_a82, p18_a81, p18_a80, p18_a79, p18_a78, p18_a77, p18_a76, p18_a75, p18_a74, p18_a73, p18_a72]
  norm_num

theorem p18_r70 : a 91 = a 90 - a 89 + a 88 - 2 * a 87 + 3 * a 86 - 3 * a 85 + 3 * a 84 - 3 * a 83 + 4 * a 82 - 3 * a 81 + 3 * a 80 - 3 * a 79 + 3 * a 78 - 2 * a 77 + a 76 - a 75 + a 74 - a 73 := by
  rw [p18_a91, p18_a90, p18_a89, p18_a88, p18_a87, p18_a86, p18_a85, p18_a84, p18_a83, p18_a82, p18_a81, p18_a80, p18_a79, p18_a78, p18_a77, p18_a76, p18_a75, p18_a74, p18_a73]
  norm_num

theorem p18_r71 : a 92 = a 91 - a 90 + a 89 - 2 * a 88 + 3 * a 87 - 3 * a 86 + 3 * a 85 - 3 * a 84 + 4 * a 83 - 3 * a 82 + 3 * a 81 - 3 * a 80 + 3 * a 79 - 2 * a 78 + a 77 - a 76 + a 75 - a 74 := by
  rw [p18_a92, p18_a91, p18_a90, p18_a89, p18_a88, p18_a87, p18_a86, p18_a85, p18_a84, p18_a83, p18_a82, p18_a81, p18_a80, p18_a79, p18_a78, p18_a77, p18_a76, p18_a75, p18_a74]
  norm_num

theorem p18_r72 : a 93 = a 92 - a 91 + a 90 - 2 * a 89 + 3 * a 88 - 3 * a 87 + 3 * a 86 - 3 * a 85 + 4 * a 84 - 3 * a 83 + 3 * a 82 - 3 * a 81 + 3 * a 80 - 2 * a 79 + a 78 - a 77 + a 76 - a 75 := by
  rw [p18_a93, p18_a92, p18_a91, p18_a90, p18_a89, p18_a88, p18_a87, p18_a86, p18_a85, p18_a84, p18_a83, p18_a82, p18_a81, p18_a80, p18_a79, p18_a78, p18_a77, p18_a76, p18_a75]
  norm_num

theorem p18_r73 : a 94 = a 93 - a 92 + a 91 - 2 * a 90 + 3 * a 89 - 3 * a 88 + 3 * a 87 - 3 * a 86 + 4 * a 85 - 3 * a 84 + 3 * a 83 - 3 * a 82 + 3 * a 81 - 2 * a 80 + a 79 - a 78 + a 77 - a 76 := by
  rw [p18_a94, p18_a93, p18_a92, p18_a91, p18_a90, p18_a89, p18_a88, p18_a87, p18_a86, p18_a85, p18_a84, p18_a83, p18_a82, p18_a81, p18_a80, p18_a79, p18_a78, p18_a77, p18_a76]
  norm_num

theorem p18_r74 : a 95 = a 94 - a 93 + a 92 - 2 * a 91 + 3 * a 90 - 3 * a 89 + 3 * a 88 - 3 * a 87 + 4 * a 86 - 3 * a 85 + 3 * a 84 - 3 * a 83 + 3 * a 82 - 2 * a 81 + a 80 - a 79 + a 78 - a 77 := by
  rw [p18_a95, p18_a94, p18_a93, p18_a92, p18_a91, p18_a90, p18_a89, p18_a88, p18_a87, p18_a86, p18_a85, p18_a84, p18_a83, p18_a82, p18_a81, p18_a80, p18_a79, p18_a78, p18_a77]
  norm_num

theorem p18_r75 : a 96 = a 95 - a 94 + a 93 - 2 * a 92 + 3 * a 91 - 3 * a 90 + 3 * a 89 - 3 * a 88 + 4 * a 87 - 3 * a 86 + 3 * a 85 - 3 * a 84 + 3 * a 83 - 2 * a 82 + a 81 - a 80 + a 79 - a 78 := by
  rw [p18_a96, p18_a95, p18_a94, p18_a93, p18_a92, p18_a91, p18_a90, p18_a89, p18_a88, p18_a87, p18_a86, p18_a85, p18_a84, p18_a83, p18_a82, p18_a81, p18_a80, p18_a79, p18_a78]
  norm_num

theorem p18_r76 : a 97 = a 96 - a 95 + a 94 - 2 * a 93 + 3 * a 92 - 3 * a 91 + 3 * a 90 - 3 * a 89 + 4 * a 88 - 3 * a 87 + 3 * a 86 - 3 * a 85 + 3 * a 84 - 2 * a 83 + a 82 - a 81 + a 80 - a 79 := by
  rw [p18_a97, p18_a96, p18_a95, p18_a94, p18_a93, p18_a92, p18_a91, p18_a90, p18_a89, p18_a88, p18_a87, p18_a86, p18_a85, p18_a84, p18_a83, p18_a82, p18_a81, p18_a80, p18_a79]
  norm_num

theorem p18_r77 : a 98 = a 97 - a 96 + a 95 - 2 * a 94 + 3 * a 93 - 3 * a 92 + 3 * a 91 - 3 * a 90 + 4 * a 89 - 3 * a 88 + 3 * a 87 - 3 * a 86 + 3 * a 85 - 2 * a 84 + a 83 - a 82 + a 81 - a 80 := by
  rw [p18_a98, p18_a97, p18_a96, p18_a95, p18_a94, p18_a93, p18_a92, p18_a91, p18_a90, p18_a89, p18_a88, p18_a87, p18_a86, p18_a85, p18_a84, p18_a83, p18_a82, p18_a81, p18_a80]
  norm_num

theorem p18_r78 : a 99 = a 98 - a 97 + a 96 - 2 * a 95 + 3 * a 94 - 3 * a 93 + 3 * a 92 - 3 * a 91 + 4 * a 90 - 3 * a 89 + 3 * a 88 - 3 * a 87 + 3 * a 86 - 2 * a 85 + a 84 - a 83 + a 82 - a 81 := by
  rw [p18_a99, p18_a98, p18_a97, p18_a96, p18_a95, p18_a94, p18_a93, p18_a92, p18_a91, p18_a90, p18_a89, p18_a88, p18_a87, p18_a86, p18_a85, p18_a84, p18_a83, p18_a82, p18_a81]
  norm_num

theorem p18_r79 : a 100 = a 99 - a 98 + a 97 - 2 * a 96 + 3 * a 95 - 3 * a 94 + 3 * a 93 - 3 * a 92 + 4 * a 91 - 3 * a 90 + 3 * a 89 - 3 * a 88 + 3 * a 87 - 2 * a 86 + a 85 - a 84 + a 83 - a 82 := by
  rw [p18_a100, p18_a99, p18_a98, p18_a97, p18_a96, p18_a95, p18_a94, p18_a93, p18_a92, p18_a91, p18_a90, p18_a89, p18_a88, p18_a87, p18_a86, p18_a85, p18_a84, p18_a83, p18_a82]
  norm_num

theorem p18_r80 : a 101 = a 100 - a 99 + a 98 - 2 * a 97 + 3 * a 96 - 3 * a 95 + 3 * a 94 - 3 * a 93 + 4 * a 92 - 3 * a 91 + 3 * a 90 - 3 * a 89 + 3 * a 88 - 2 * a 87 + a 86 - a 85 + a 84 - a 83 := by
  rw [p18_a101, p18_a100, p18_a99, p18_a98, p18_a97, p18_a96, p18_a95, p18_a94, p18_a93, p18_a92, p18_a91, p18_a90, p18_a89, p18_a88, p18_a87, p18_a86, p18_a85, p18_a84, p18_a83]
  norm_num

theorem p18_r81 : a 102 = a 101 - a 100 + a 99 - 2 * a 98 + 3 * a 97 - 3 * a 96 + 3 * a 95 - 3 * a 94 + 4 * a 93 - 3 * a 92 + 3 * a 91 - 3 * a 90 + 3 * a 89 - 2 * a 88 + a 87 - a 86 + a 85 - a 84 := by
  rw [p18_a102, p18_a101, p18_a100, p18_a99, p18_a98, p18_a97, p18_a96, p18_a95, p18_a94, p18_a93, p18_a92, p18_a91, p18_a90, p18_a89, p18_a88, p18_a87, p18_a86, p18_a85, p18_a84]
  norm_num

theorem p18_r82 : a 103 = a 102 - a 101 + a 100 - 2 * a 99 + 3 * a 98 - 3 * a 97 + 3 * a 96 - 3 * a 95 + 4 * a 94 - 3 * a 93 + 3 * a 92 - 3 * a 91 + 3 * a 90 - 2 * a 89 + a 88 - a 87 + a 86 - a 85 := by
  rw [p18_a103, p18_a102, p18_a101, p18_a100, p18_a99, p18_a98, p18_a97, p18_a96, p18_a95, p18_a94, p18_a93, p18_a92, p18_a91, p18_a90, p18_a89, p18_a88, p18_a87, p18_a86, p18_a85]
  norm_num

theorem p18_r83 : a 104 = a 103 - a 102 + a 101 - 2 * a 100 + 3 * a 99 - 3 * a 98 + 3 * a 97 - 3 * a 96 + 4 * a 95 - 3 * a 94 + 3 * a 93 - 3 * a 92 + 3 * a 91 - 2 * a 90 + a 89 - a 88 + a 87 - a 86 := by
  rw [p18_a104, p18_a103, p18_a102, p18_a101, p18_a100, p18_a99, p18_a98, p18_a97, p18_a96, p18_a95, p18_a94, p18_a93, p18_a92, p18_a91, p18_a90, p18_a89, p18_a88, p18_a87, p18_a86]
  norm_num

theorem p18_r84 : a 105 = a 104 - a 103 + a 102 - 2 * a 101 + 3 * a 100 - 3 * a 99 + 3 * a 98 - 3 * a 97 + 4 * a 96 - 3 * a 95 + 3 * a 94 - 3 * a 93 + 3 * a 92 - 2 * a 91 + a 90 - a 89 + a 88 - a 87 := by
  rw [p18_a105, p18_a104, p18_a103, p18_a102, p18_a101, p18_a100, p18_a99, p18_a98, p18_a97, p18_a96, p18_a95, p18_a94, p18_a93, p18_a92, p18_a91, p18_a90, p18_a89, p18_a88, p18_a87]
  norm_num

theorem p18_r85 : a 106 = a 105 - a 104 + a 103 - 2 * a 102 + 3 * a 101 - 3 * a 100 + 3 * a 99 - 3 * a 98 + 4 * a 97 - 3 * a 96 + 3 * a 95 - 3 * a 94 + 3 * a 93 - 2 * a 92 + a 91 - a 90 + a 89 - a 88 := by
  rw [p18_a106, p18_a105, p18_a104, p18_a103, p18_a102, p18_a101, p18_a100, p18_a99, p18_a98, p18_a97, p18_a96, p18_a95, p18_a94, p18_a93, p18_a92, p18_a91, p18_a90, p18_a89, p18_a88]
  norm_num

theorem p18_r86 : a 107 = a 106 - a 105 + a 104 - 2 * a 103 + 3 * a 102 - 3 * a 101 + 3 * a 100 - 3 * a 99 + 4 * a 98 - 3 * a 97 + 3 * a 96 - 3 * a 95 + 3 * a 94 - 2 * a 93 + a 92 - a 91 + a 90 - a 89 := by
  rw [p18_a107, p18_a106, p18_a105, p18_a104, p18_a103, p18_a102, p18_a101, p18_a100, p18_a99, p18_a98, p18_a97, p18_a96, p18_a95, p18_a94, p18_a93, p18_a92, p18_a91, p18_a90, p18_a89]
  norm_num

theorem p18_r87 : a 108 = a 107 - a 106 + a 105 - 2 * a 104 + 3 * a 103 - 3 * a 102 + 3 * a 101 - 3 * a 100 + 4 * a 99 - 3 * a 98 + 3 * a 97 - 3 * a 96 + 3 * a 95 - 2 * a 94 + a 93 - a 92 + a 91 - a 90 := by
  rw [p18_a108, p18_a107, p18_a106, p18_a105, p18_a104, p18_a103, p18_a102, p18_a101, p18_a100, p18_a99, p18_a98, p18_a97, p18_a96, p18_a95, p18_a94, p18_a93, p18_a92, p18_a91, p18_a90]
  norm_num

theorem p18_r88 : a 109 = a 108 - a 107 + a 106 - 2 * a 105 + 3 * a 104 - 3 * a 103 + 3 * a 102 - 3 * a 101 + 4 * a 100 - 3 * a 99 + 3 * a 98 - 3 * a 97 + 3 * a 96 - 2 * a 95 + a 94 - a 93 + a 92 - a 91 := by
  rw [p18_a109, p18_a108, p18_a107, p18_a106, p18_a105, p18_a104, p18_a103, p18_a102, p18_a101, p18_a100, p18_a99, p18_a98, p18_a97, p18_a96, p18_a95, p18_a94, p18_a93, p18_a92, p18_a91]
  norm_num

theorem p18_r89 : a 110 = a 109 - a 108 + a 107 - 2 * a 106 + 3 * a 105 - 3 * a 104 + 3 * a 103 - 3 * a 102 + 4 * a 101 - 3 * a 100 + 3 * a 99 - 3 * a 98 + 3 * a 97 - 2 * a 96 + a 95 - a 94 + a 93 - a 92 := by
  rw [p18_a110, p18_a109, p18_a108, p18_a107, p18_a106, p18_a105, p18_a104, p18_a103, p18_a102, p18_a101, p18_a100, p18_a99, p18_a98, p18_a97, p18_a96, p18_a95, p18_a94, p18_a93, p18_a92]
  norm_num

theorem p18_r90 : a 111 = a 110 - a 109 + a 108 - 2 * a 107 + 3 * a 106 - 3 * a 105 + 3 * a 104 - 3 * a 103 + 4 * a 102 - 3 * a 101 + 3 * a 100 - 3 * a 99 + 3 * a 98 - 2 * a 97 + a 96 - a 95 + a 94 - a 93 := by
  rw [p18_a111, p18_a110, p18_a109, p18_a108, p18_a107, p18_a106, p18_a105, p18_a104, p18_a103, p18_a102, p18_a101, p18_a100, p18_a99, p18_a98, p18_a97, p18_a96, p18_a95, p18_a94, p18_a93]
  norm_num

theorem p18_r91 : a 112 = a 111 - a 110 + a 109 - 2 * a 108 + 3 * a 107 - 3 * a 106 + 3 * a 105 - 3 * a 104 + 4 * a 103 - 3 * a 102 + 3 * a 101 - 3 * a 100 + 3 * a 99 - 2 * a 98 + a 97 - a 96 + a 95 - a 94 := by
  rw [p18_a112, p18_a111, p18_a110, p18_a109, p18_a108, p18_a107, p18_a106, p18_a105, p18_a104, p18_a103, p18_a102, p18_a101, p18_a100, p18_a99, p18_a98, p18_a97, p18_a96, p18_a95, p18_a94]
  norm_num

theorem p18_r92 : a 113 = a 112 - a 111 + a 110 - 2 * a 109 + 3 * a 108 - 3 * a 107 + 3 * a 106 - 3 * a 105 + 4 * a 104 - 3 * a 103 + 3 * a 102 - 3 * a 101 + 3 * a 100 - 2 * a 99 + a 98 - a 97 + a 96 - a 95 := by
  rw [p18_a113, p18_a112, p18_a111, p18_a110, p18_a109, p18_a108, p18_a107, p18_a106, p18_a105, p18_a104, p18_a103, p18_a102, p18_a101, p18_a100, p18_a99, p18_a98, p18_a97, p18_a96, p18_a95]
  norm_num

theorem p18_r93 : a 114 = a 113 - a 112 + a 111 - 2 * a 110 + 3 * a 109 - 3 * a 108 + 3 * a 107 - 3 * a 106 + 4 * a 105 - 3 * a 104 + 3 * a 103 - 3 * a 102 + 3 * a 101 - 2 * a 100 + a 99 - a 98 + a 97 - a 96 := by
  rw [p18_a114, p18_a113, p18_a112, p18_a111, p18_a110, p18_a109, p18_a108, p18_a107, p18_a106, p18_a105, p18_a104, p18_a103, p18_a102, p18_a101, p18_a100, p18_a99, p18_a98, p18_a97, p18_a96]
  norm_num

theorem p18_r94 : a 115 = a 114 - a 113 + a 112 - 2 * a 111 + 3 * a 110 - 3 * a 109 + 3 * a 108 - 3 * a 107 + 4 * a 106 - 3 * a 105 + 3 * a 104 - 3 * a 103 + 3 * a 102 - 2 * a 101 + a 100 - a 99 + a 98 - a 97 := by
  rw [p18_a115, p18_a114, p18_a113, p18_a112, p18_a111, p18_a110, p18_a109, p18_a108, p18_a107, p18_a106, p18_a105, p18_a104, p18_a103, p18_a102, p18_a101, p18_a100, p18_a99, p18_a98, p18_a97]
  norm_num

theorem p18_r95 : a 116 = a 115 - a 114 + a 113 - 2 * a 112 + 3 * a 111 - 3 * a 110 + 3 * a 109 - 3 * a 108 + 4 * a 107 - 3 * a 106 + 3 * a 105 - 3 * a 104 + 3 * a 103 - 2 * a 102 + a 101 - a 100 + a 99 - a 98 := by
  rw [p18_a116, p18_a115, p18_a114, p18_a113, p18_a112, p18_a111, p18_a110, p18_a109, p18_a108, p18_a107, p18_a106, p18_a105, p18_a104, p18_a103, p18_a102, p18_a101, p18_a100, p18_a99, p18_a98]
  norm_num

theorem p18_r96 : a 117 = a 116 - a 115 + a 114 - 2 * a 113 + 3 * a 112 - 3 * a 111 + 3 * a 110 - 3 * a 109 + 4 * a 108 - 3 * a 107 + 3 * a 106 - 3 * a 105 + 3 * a 104 - 2 * a 103 + a 102 - a 101 + a 100 - a 99 := by
  rw [p18_a117, p18_a116, p18_a115, p18_a114, p18_a113, p18_a112, p18_a111, p18_a110, p18_a109, p18_a108, p18_a107, p18_a106, p18_a105, p18_a104, p18_a103, p18_a102, p18_a101, p18_a100, p18_a99]
  norm_num

theorem p18_r97 : a 118 = a 117 - a 116 + a 115 - 2 * a 114 + 3 * a 113 - 3 * a 112 + 3 * a 111 - 3 * a 110 + 4 * a 109 - 3 * a 108 + 3 * a 107 - 3 * a 106 + 3 * a 105 - 2 * a 104 + a 103 - a 102 + a 101 - a 100 := by
  rw [p18_a118, p18_a117, p18_a116, p18_a115, p18_a114, p18_a113, p18_a112, p18_a111, p18_a110, p18_a109, p18_a108, p18_a107, p18_a106, p18_a105, p18_a104, p18_a103, p18_a102, p18_a101, p18_a100]
  norm_num

theorem p18_r98 : a 119 = a 118 - a 117 + a 116 - 2 * a 115 + 3 * a 114 - 3 * a 113 + 3 * a 112 - 3 * a 111 + 4 * a 110 - 3 * a 109 + 3 * a 108 - 3 * a 107 + 3 * a 106 - 2 * a 105 + a 104 - a 103 + a 102 - a 101 := by
  rw [p18_a119, p18_a118, p18_a117, p18_a116, p18_a115, p18_a114, p18_a113, p18_a112, p18_a111, p18_a110, p18_a109, p18_a108, p18_a107, p18_a106, p18_a105, p18_a104, p18_a103, p18_a102, p18_a101]
  norm_num

theorem p18_r99 : a 120 = a 119 - a 118 + a 117 - 2 * a 116 + 3 * a 115 - 3 * a 114 + 3 * a 113 - 3 * a 112 + 4 * a 111 - 3 * a 110 + 3 * a 109 - 3 * a 108 + 3 * a 107 - 2 * a 106 + a 105 - a 104 + a 103 - a 102 := by
  rw [p18_a120, p18_a119, p18_a118, p18_a117, p18_a116, p18_a115, p18_a114, p18_a113, p18_a112, p18_a111, p18_a110, p18_a109, p18_a108, p18_a107, p18_a106, p18_a105, p18_a104, p18_a103, p18_a102]
  norm_num

theorem p18_r100 : a 121 = a 120 - a 119 + a 118 - 2 * a 117 + 3 * a 116 - 3 * a 115 + 3 * a 114 - 3 * a 113 + 4 * a 112 - 3 * a 111 + 3 * a 110 - 3 * a 109 + 3 * a 108 - 2 * a 107 + a 106 - a 105 + a 104 - a 103 := by
  rw [p18_a121, p18_a120, p18_a119, p18_a118, p18_a117, p18_a116, p18_a115, p18_a114, p18_a113, p18_a112, p18_a111, p18_a110, p18_a109, p18_a108, p18_a107, p18_a106, p18_a105, p18_a104, p18_a103]
  norm_num

theorem p18_r101 : a 122 = a 121 - a 120 + a 119 - 2 * a 118 + 3 * a 117 - 3 * a 116 + 3 * a 115 - 3 * a 114 + 4 * a 113 - 3 * a 112 + 3 * a 111 - 3 * a 110 + 3 * a 109 - 2 * a 108 + a 107 - a 106 + a 105 - a 104 := by
  rw [p18_a122, p18_a121, p18_a120, p18_a119, p18_a118, p18_a117, p18_a116, p18_a115, p18_a114, p18_a113, p18_a112, p18_a111, p18_a110, p18_a109, p18_a108, p18_a107, p18_a106, p18_a105, p18_a104]
  norm_num

theorem p18_r102 : a 123 = a 122 - a 121 + a 120 - 2 * a 119 + 3 * a 118 - 3 * a 117 + 3 * a 116 - 3 * a 115 + 4 * a 114 - 3 * a 113 + 3 * a 112 - 3 * a 111 + 3 * a 110 - 2 * a 109 + a 108 - a 107 + a 106 - a 105 := by
  rw [p18_a123, p18_a122, p18_a121, p18_a120, p18_a119, p18_a118, p18_a117, p18_a116, p18_a115, p18_a114, p18_a113, p18_a112, p18_a111, p18_a110, p18_a109, p18_a108, p18_a107, p18_a106, p18_a105]
  norm_num

theorem p18_r103 : a 124 = a 123 - a 122 + a 121 - 2 * a 120 + 3 * a 119 - 3 * a 118 + 3 * a 117 - 3 * a 116 + 4 * a 115 - 3 * a 114 + 3 * a 113 - 3 * a 112 + 3 * a 111 - 2 * a 110 + a 109 - a 108 + a 107 - a 106 := by
  rw [p18_a124, p18_a123, p18_a122, p18_a121, p18_a120, p18_a119, p18_a118, p18_a117, p18_a116, p18_a115, p18_a114, p18_a113, p18_a112, p18_a111, p18_a110, p18_a109, p18_a108, p18_a107, p18_a106]
  norm_num

theorem p18_r104 : a 125 = a 124 - a 123 + a 122 - 2 * a 121 + 3 * a 120 - 3 * a 119 + 3 * a 118 - 3 * a 117 + 4 * a 116 - 3 * a 115 + 3 * a 114 - 3 * a 113 + 3 * a 112 - 2 * a 111 + a 110 - a 109 + a 108 - a 107 := by
  rw [p18_a125, p18_a124, p18_a123, p18_a122, p18_a121, p18_a120, p18_a119, p18_a118, p18_a117, p18_a116, p18_a115, p18_a114, p18_a113, p18_a112, p18_a111, p18_a110, p18_a109, p18_a108, p18_a107]
  norm_num

theorem p18_r105 : a 126 = a 125 - a 124 + a 123 - 2 * a 122 + 3 * a 121 - 3 * a 120 + 3 * a 119 - 3 * a 118 + 4 * a 117 - 3 * a 116 + 3 * a 115 - 3 * a 114 + 3 * a 113 - 2 * a 112 + a 111 - a 110 + a 109 - a 108 := by
  rw [p18_a126, p18_a125, p18_a124, p18_a123, p18_a122, p18_a121, p18_a120, p18_a119, p18_a118, p18_a117, p18_a116, p18_a115, p18_a114, p18_a113, p18_a112, p18_a111, p18_a110, p18_a109, p18_a108]
  norm_num

theorem p18_r106 : a 127 = a 126 - a 125 + a 124 - 2 * a 123 + 3 * a 122 - 3 * a 121 + 3 * a 120 - 3 * a 119 + 4 * a 118 - 3 * a 117 + 3 * a 116 - 3 * a 115 + 3 * a 114 - 2 * a 113 + a 112 - a 111 + a 110 - a 109 := by
  rw [p18_a127, p18_a126, p18_a125, p18_a124, p18_a123, p18_a122, p18_a121, p18_a120, p18_a119, p18_a118, p18_a117, p18_a116, p18_a115, p18_a114, p18_a113, p18_a112, p18_a111, p18_a110, p18_a109]
  norm_num

theorem p18_r107 : a 128 = a 127 - a 126 + a 125 - 2 * a 124 + 3 * a 123 - 3 * a 122 + 3 * a 121 - 3 * a 120 + 4 * a 119 - 3 * a 118 + 3 * a 117 - 3 * a 116 + 3 * a 115 - 2 * a 114 + a 113 - a 112 + a 111 - a 110 := by
  rw [p18_a128, p18_a127, p18_a126, p18_a125, p18_a124, p18_a123, p18_a122, p18_a121, p18_a120, p18_a119, p18_a118, p18_a117, p18_a116, p18_a115, p18_a114, p18_a113, p18_a112, p18_a111, p18_a110]
  norm_num

theorem p18_r108 : a 129 = a 128 - a 127 + a 126 - 2 * a 125 + 3 * a 124 - 3 * a 123 + 3 * a 122 - 3 * a 121 + 4 * a 120 - 3 * a 119 + 3 * a 118 - 3 * a 117 + 3 * a 116 - 2 * a 115 + a 114 - a 113 + a 112 - a 111 := by
  rw [p18_a129, p18_a128, p18_a127, p18_a126, p18_a125, p18_a124, p18_a123, p18_a122, p18_a121, p18_a120, p18_a119, p18_a118, p18_a117, p18_a116, p18_a115, p18_a114, p18_a113, p18_a112, p18_a111]
  norm_num

theorem p18_r109 : a 130 = a 129 - a 128 + a 127 - 2 * a 126 + 3 * a 125 - 3 * a 124 + 3 * a 123 - 3 * a 122 + 4 * a 121 - 3 * a 120 + 3 * a 119 - 3 * a 118 + 3 * a 117 - 2 * a 116 + a 115 - a 114 + a 113 - a 112 := by
  rw [p18_a130, p18_a129, p18_a128, p18_a127, p18_a126, p18_a125, p18_a124, p18_a123, p18_a122, p18_a121, p18_a120, p18_a119, p18_a118, p18_a117, p18_a116, p18_a115, p18_a114, p18_a113, p18_a112]
  norm_num

theorem p18_r110 : a 131 = a 130 - a 129 + a 128 - 2 * a 127 + 3 * a 126 - 3 * a 125 + 3 * a 124 - 3 * a 123 + 4 * a 122 - 3 * a 121 + 3 * a 120 - 3 * a 119 + 3 * a 118 - 2 * a 117 + a 116 - a 115 + a 114 - a 113 := by
  rw [p18_a131, p18_a130, p18_a129, p18_a128, p18_a127, p18_a126, p18_a125, p18_a124, p18_a123, p18_a122, p18_a121, p18_a120, p18_a119, p18_a118, p18_a117, p18_a116, p18_a115, p18_a114, p18_a113]
  norm_num

theorem p18_r111 : a 132 = a 131 - a 130 + a 129 - 2 * a 128 + 3 * a 127 - 3 * a 126 + 3 * a 125 - 3 * a 124 + 4 * a 123 - 3 * a 122 + 3 * a 121 - 3 * a 120 + 3 * a 119 - 2 * a 118 + a 117 - a 116 + a 115 - a 114 := by
  rw [p18_a132, p18_a131, p18_a130, p18_a129, p18_a128, p18_a127, p18_a126, p18_a125, p18_a124, p18_a123, p18_a122, p18_a121, p18_a120, p18_a119, p18_a118, p18_a117, p18_a116, p18_a115, p18_a114]
  norm_num

theorem p18_r112 : a 133 = a 132 - a 131 + a 130 - 2 * a 129 + 3 * a 128 - 3 * a 127 + 3 * a 126 - 3 * a 125 + 4 * a 124 - 3 * a 123 + 3 * a 122 - 3 * a 121 + 3 * a 120 - 2 * a 119 + a 118 - a 117 + a 116 - a 115 := by
  rw [p18_a133, p18_a132, p18_a131, p18_a130, p18_a129, p18_a128, p18_a127, p18_a126, p18_a125, p18_a124, p18_a123, p18_a122, p18_a121, p18_a120, p18_a119, p18_a118, p18_a117, p18_a116, p18_a115]
  norm_num

theorem p18_r113 : a 134 = a 133 - a 132 + a 131 - 2 * a 130 + 3 * a 129 - 3 * a 128 + 3 * a 127 - 3 * a 126 + 4 * a 125 - 3 * a 124 + 3 * a 123 - 3 * a 122 + 3 * a 121 - 2 * a 120 + a 119 - a 118 + a 117 - a 116 := by
  rw [p18_a134, p18_a133, p18_a132, p18_a131, p18_a130, p18_a129, p18_a128, p18_a127, p18_a126, p18_a125, p18_a124, p18_a123, p18_a122, p18_a121, p18_a120, p18_a119, p18_a118, p18_a117, p18_a116]
  norm_num

theorem p18_r114 : a 135 = a 134 - a 133 + a 132 - 2 * a 131 + 3 * a 130 - 3 * a 129 + 3 * a 128 - 3 * a 127 + 4 * a 126 - 3 * a 125 + 3 * a 124 - 3 * a 123 + 3 * a 122 - 2 * a 121 + a 120 - a 119 + a 118 - a 117 := by
  rw [p18_a135, p18_a134, p18_a133, p18_a132, p18_a131, p18_a130, p18_a129, p18_a128, p18_a127, p18_a126, p18_a125, p18_a124, p18_a123, p18_a122, p18_a121, p18_a120, p18_a119, p18_a118, p18_a117]
  norm_num

theorem p18_r115 : a 136 = a 135 - a 134 + a 133 - 2 * a 132 + 3 * a 131 - 3 * a 130 + 3 * a 129 - 3 * a 128 + 4 * a 127 - 3 * a 126 + 3 * a 125 - 3 * a 124 + 3 * a 123 - 2 * a 122 + a 121 - a 120 + a 119 - a 118 := by
  rw [p18_a136, p18_a135, p18_a134, p18_a133, p18_a132, p18_a131, p18_a130, p18_a129, p18_a128, p18_a127, p18_a126, p18_a125, p18_a124, p18_a123, p18_a122, p18_a121, p18_a120, p18_a119, p18_a118]
  norm_num

theorem p18_r116 : a 137 = a 136 - a 135 + a 134 - 2 * a 133 + 3 * a 132 - 3 * a 131 + 3 * a 130 - 3 * a 129 + 4 * a 128 - 3 * a 127 + 3 * a 126 - 3 * a 125 + 3 * a 124 - 2 * a 123 + a 122 - a 121 + a 120 - a 119 := by
  rw [p18_a137, p18_a136, p18_a135, p18_a134, p18_a133, p18_a132, p18_a131, p18_a130, p18_a129, p18_a128, p18_a127, p18_a126, p18_a125, p18_a124, p18_a123, p18_a122, p18_a121, p18_a120, p18_a119]
  norm_num

theorem p18_r117 : a 138 = a 137 - a 136 + a 135 - 2 * a 134 + 3 * a 133 - 3 * a 132 + 3 * a 131 - 3 * a 130 + 4 * a 129 - 3 * a 128 + 3 * a 127 - 3 * a 126 + 3 * a 125 - 2 * a 124 + a 123 - a 122 + a 121 - a 120 := by
  rw [p18_a138, p18_a137, p18_a136, p18_a135, p18_a134, p18_a133, p18_a132, p18_a131, p18_a130, p18_a129, p18_a128, p18_a127, p18_a126, p18_a125, p18_a124, p18_a123, p18_a122, p18_a121, p18_a120]
  norm_num

theorem p18_r118 : a 139 = a 138 - a 137 + a 136 - 2 * a 135 + 3 * a 134 - 3 * a 133 + 3 * a 132 - 3 * a 131 + 4 * a 130 - 3 * a 129 + 3 * a 128 - 3 * a 127 + 3 * a 126 - 2 * a 125 + a 124 - a 123 + a 122 - a 121 := by
  rw [p18_a139, p18_a138, p18_a137, p18_a136, p18_a135, p18_a134, p18_a133, p18_a132, p18_a131, p18_a130, p18_a129, p18_a128, p18_a127, p18_a126, p18_a125, p18_a124, p18_a123, p18_a122, p18_a121]
  norm_num

theorem p18_r119 : a 140 = a 139 - a 138 + a 137 - 2 * a 136 + 3 * a 135 - 3 * a 134 + 3 * a 133 - 3 * a 132 + 4 * a 131 - 3 * a 130 + 3 * a 129 - 3 * a 128 + 3 * a 127 - 2 * a 126 + a 125 - a 124 + a 123 - a 122 := by
  rw [p18_a140, p18_a139, p18_a138, p18_a137, p18_a136, p18_a135, p18_a134, p18_a133, p18_a132, p18_a131, p18_a130, p18_a129, p18_a128, p18_a127, p18_a126, p18_a125, p18_a124, p18_a123, p18_a122]
  norm_num

theorem p18_r120 : a 141 = a 140 - a 139 + a 138 - 2 * a 137 + 3 * a 136 - 3 * a 135 + 3 * a 134 - 3 * a 133 + 4 * a 132 - 3 * a 131 + 3 * a 130 - 3 * a 129 + 3 * a 128 - 2 * a 127 + a 126 - a 125 + a 124 - a 123 := by
  rw [p18_a141, p18_a140, p18_a139, p18_a138, p18_a137, p18_a136, p18_a135, p18_a134, p18_a133, p18_a132, p18_a131, p18_a130, p18_a129, p18_a128, p18_a127, p18_a126, p18_a125, p18_a124, p18_a123]
  norm_num

theorem p18_r121 : a 142 = a 141 - a 140 + a 139 - 2 * a 138 + 3 * a 137 - 3 * a 136 + 3 * a 135 - 3 * a 134 + 4 * a 133 - 3 * a 132 + 3 * a 131 - 3 * a 130 + 3 * a 129 - 2 * a 128 + a 127 - a 126 + a 125 - a 124 := by
  rw [p18_a142, p18_a141, p18_a140, p18_a139, p18_a138, p18_a137, p18_a136, p18_a135, p18_a134, p18_a133, p18_a132, p18_a131, p18_a130, p18_a129, p18_a128, p18_a127, p18_a126, p18_a125, p18_a124]
  norm_num

theorem p18_r122 : a 143 = a 142 - a 141 + a 140 - 2 * a 139 + 3 * a 138 - 3 * a 137 + 3 * a 136 - 3 * a 135 + 4 * a 134 - 3 * a 133 + 3 * a 132 - 3 * a 131 + 3 * a 130 - 2 * a 129 + a 128 - a 127 + a 126 - a 125 := by
  rw [p18_a143, p18_a142, p18_a141, p18_a140, p18_a139, p18_a138, p18_a137, p18_a136, p18_a135, p18_a134, p18_a133, p18_a132, p18_a131, p18_a130, p18_a129, p18_a128, p18_a127, p18_a126, p18_a125]
  norm_num

theorem p18_r123 : a 144 = a 143 - a 142 + a 141 - 2 * a 140 + 3 * a 139 - 3 * a 138 + 3 * a 137 - 3 * a 136 + 4 * a 135 - 3 * a 134 + 3 * a 133 - 3 * a 132 + 3 * a 131 - 2 * a 130 + a 129 - a 128 + a 127 - a 126 := by
  rw [p18_a144, p18_a143, p18_a142, p18_a141, p18_a140, p18_a139, p18_a138, p18_a137, p18_a136, p18_a135, p18_a134, p18_a133, p18_a132, p18_a131, p18_a130, p18_a129, p18_a128, p18_a127, p18_a126]
  norm_num

theorem p18_r124 : a 145 = a 144 - a 143 + a 142 - 2 * a 141 + 3 * a 140 - 3 * a 139 + 3 * a 138 - 3 * a 137 + 4 * a 136 - 3 * a 135 + 3 * a 134 - 3 * a 133 + 3 * a 132 - 2 * a 131 + a 130 - a 129 + a 128 - a 127 := by
  rw [p18_a145, p18_a144, p18_a143, p18_a142, p18_a141, p18_a140, p18_a139, p18_a138, p18_a137, p18_a136, p18_a135, p18_a134, p18_a133, p18_a132, p18_a131, p18_a130, p18_a129, p18_a128, p18_a127]
  norm_num

theorem p18_r125 : a 146 = a 145 - a 144 + a 143 - 2 * a 142 + 3 * a 141 - 3 * a 140 + 3 * a 139 - 3 * a 138 + 4 * a 137 - 3 * a 136 + 3 * a 135 - 3 * a 134 + 3 * a 133 - 2 * a 132 + a 131 - a 130 + a 129 - a 128 := by
  rw [p18_a146, p18_a145, p18_a144, p18_a143, p18_a142, p18_a141, p18_a140, p18_a139, p18_a138, p18_a137, p18_a136, p18_a135, p18_a134, p18_a133, p18_a132, p18_a131, p18_a130, p18_a129, p18_a128]
  norm_num

theorem p18_r126 : a 147 = a 146 - a 145 + a 144 - 2 * a 143 + 3 * a 142 - 3 * a 141 + 3 * a 140 - 3 * a 139 + 4 * a 138 - 3 * a 137 + 3 * a 136 - 3 * a 135 + 3 * a 134 - 2 * a 133 + a 132 - a 131 + a 130 - a 129 := by
  rw [p18_a147, p18_a146, p18_a145, p18_a144, p18_a143, p18_a142, p18_a141, p18_a140, p18_a139, p18_a138, p18_a137, p18_a136, p18_a135, p18_a134, p18_a133, p18_a132, p18_a131, p18_a130, p18_a129]
  norm_num

theorem p18_r127 : a 148 = a 147 - a 146 + a 145 - 2 * a 144 + 3 * a 143 - 3 * a 142 + 3 * a 141 - 3 * a 140 + 4 * a 139 - 3 * a 138 + 3 * a 137 - 3 * a 136 + 3 * a 135 - 2 * a 134 + a 133 - a 132 + a 131 - a 130 := by
  rw [p18_a148, p18_a147, p18_a146, p18_a145, p18_a144, p18_a143, p18_a142, p18_a141, p18_a140, p18_a139, p18_a138, p18_a137, p18_a136, p18_a135, p18_a134, p18_a133, p18_a132, p18_a131, p18_a130]
  norm_num

theorem p18_r128 : a 149 = a 148 - a 147 + a 146 - 2 * a 145 + 3 * a 144 - 3 * a 143 + 3 * a 142 - 3 * a 141 + 4 * a 140 - 3 * a 139 + 3 * a 138 - 3 * a 137 + 3 * a 136 - 2 * a 135 + a 134 - a 133 + a 132 - a 131 := by
  rw [p18_a149, p18_a148, p18_a147, p18_a146, p18_a145, p18_a144, p18_a143, p18_a142, p18_a141, p18_a140, p18_a139, p18_a138, p18_a137, p18_a136, p18_a135, p18_a134, p18_a133, p18_a132, p18_a131]
  norm_num

theorem p18_r129 : a 150 = a 149 - a 148 + a 147 - 2 * a 146 + 3 * a 145 - 3 * a 144 + 3 * a 143 - 3 * a 142 + 4 * a 141 - 3 * a 140 + 3 * a 139 - 3 * a 138 + 3 * a 137 - 2 * a 136 + a 135 - a 134 + a 133 - a 132 := by
  rw [p18_a150, p18_a149, p18_a148, p18_a147, p18_a146, p18_a145, p18_a144, p18_a143, p18_a142, p18_a141, p18_a140, p18_a139, p18_a138, p18_a137, p18_a136, p18_a135, p18_a134, p18_a133, p18_a132]
  norm_num

theorem p18_r130 : a 151 = a 150 - a 149 + a 148 - 2 * a 147 + 3 * a 146 - 3 * a 145 + 3 * a 144 - 3 * a 143 + 4 * a 142 - 3 * a 141 + 3 * a 140 - 3 * a 139 + 3 * a 138 - 2 * a 137 + a 136 - a 135 + a 134 - a 133 := by
  rw [p18_a151, p18_a150, p18_a149, p18_a148, p18_a147, p18_a146, p18_a145, p18_a144, p18_a143, p18_a142, p18_a141, p18_a140, p18_a139, p18_a138, p18_a137, p18_a136, p18_a135, p18_a134, p18_a133]
  norm_num

theorem p18_r131 : a 152 = a 151 - a 150 + a 149 - 2 * a 148 + 3 * a 147 - 3 * a 146 + 3 * a 145 - 3 * a 144 + 4 * a 143 - 3 * a 142 + 3 * a 141 - 3 * a 140 + 3 * a 139 - 2 * a 138 + a 137 - a 136 + a 135 - a 134 := by
  rw [p18_a152, p18_a151, p18_a150, p18_a149, p18_a148, p18_a147, p18_a146, p18_a145, p18_a144, p18_a143, p18_a142, p18_a141, p18_a140, p18_a139, p18_a138, p18_a137, p18_a136, p18_a135, p18_a134]
  norm_num

theorem p18_r132 : a 153 = a 152 - a 151 + a 150 - 2 * a 149 + 3 * a 148 - 3 * a 147 + 3 * a 146 - 3 * a 145 + 4 * a 144 - 3 * a 143 + 3 * a 142 - 3 * a 141 + 3 * a 140 - 2 * a 139 + a 138 - a 137 + a 136 - a 135 := by
  rw [p18_a153, p18_a152, p18_a151, p18_a150, p18_a149, p18_a148, p18_a147, p18_a146, p18_a145, p18_a144, p18_a143, p18_a142, p18_a141, p18_a140, p18_a139, p18_a138, p18_a137, p18_a136, p18_a135]
  norm_num

theorem p18_r133 : a 154 = a 153 - a 152 + a 151 - 2 * a 150 + 3 * a 149 - 3 * a 148 + 3 * a 147 - 3 * a 146 + 4 * a 145 - 3 * a 144 + 3 * a 143 - 3 * a 142 + 3 * a 141 - 2 * a 140 + a 139 - a 138 + a 137 - a 136 := by
  rw [p18_a154, p18_a153, p18_a152, p18_a151, p18_a150, p18_a149, p18_a148, p18_a147, p18_a146, p18_a145, p18_a144, p18_a143, p18_a142, p18_a141, p18_a140, p18_a139, p18_a138, p18_a137, p18_a136]
  norm_num

theorem p18_r134 : a 155 = a 154 - a 153 + a 152 - 2 * a 151 + 3 * a 150 - 3 * a 149 + 3 * a 148 - 3 * a 147 + 4 * a 146 - 3 * a 145 + 3 * a 144 - 3 * a 143 + 3 * a 142 - 2 * a 141 + a 140 - a 139 + a 138 - a 137 := by
  rw [p18_a155, p18_a154, p18_a153, p18_a152, p18_a151, p18_a150, p18_a149, p18_a148, p18_a147, p18_a146, p18_a145, p18_a144, p18_a143, p18_a142, p18_a141, p18_a140, p18_a139, p18_a138, p18_a137]
  norm_num

theorem p18_r135 : a 156 = a 155 - a 154 + a 153 - 2 * a 152 + 3 * a 151 - 3 * a 150 + 3 * a 149 - 3 * a 148 + 4 * a 147 - 3 * a 146 + 3 * a 145 - 3 * a 144 + 3 * a 143 - 2 * a 142 + a 141 - a 140 + a 139 - a 138 := by
  rw [p18_a156, p18_a155, p18_a154, p18_a153, p18_a152, p18_a151, p18_a150, p18_a149, p18_a148, p18_a147, p18_a146, p18_a145, p18_a144, p18_a143, p18_a142, p18_a141, p18_a140, p18_a139, p18_a138]
  norm_num

theorem p18_r136 : a 157 = a 156 - a 155 + a 154 - 2 * a 153 + 3 * a 152 - 3 * a 151 + 3 * a 150 - 3 * a 149 + 4 * a 148 - 3 * a 147 + 3 * a 146 - 3 * a 145 + 3 * a 144 - 2 * a 143 + a 142 - a 141 + a 140 - a 139 := by
  rw [p18_a157, p18_a156, p18_a155, p18_a154, p18_a153, p18_a152, p18_a151, p18_a150, p18_a149, p18_a148, p18_a147, p18_a146, p18_a145, p18_a144, p18_a143, p18_a142, p18_a141, p18_a140, p18_a139]
  norm_num

theorem p18_r137 : a 158 = a 157 - a 156 + a 155 - 2 * a 154 + 3 * a 153 - 3 * a 152 + 3 * a 151 - 3 * a 150 + 4 * a 149 - 3 * a 148 + 3 * a 147 - 3 * a 146 + 3 * a 145 - 2 * a 144 + a 143 - a 142 + a 141 - a 140 := by
  rw [p18_a158, p18_a157, p18_a156, p18_a155, p18_a154, p18_a153, p18_a152, p18_a151, p18_a150, p18_a149, p18_a148, p18_a147, p18_a146, p18_a145, p18_a144, p18_a143, p18_a142, p18_a141, p18_a140]
  norm_num

theorem p18_r138 : a 159 = a 158 - a 157 + a 156 - 2 * a 155 + 3 * a 154 - 3 * a 153 + 3 * a 152 - 3 * a 151 + 4 * a 150 - 3 * a 149 + 3 * a 148 - 3 * a 147 + 3 * a 146 - 2 * a 145 + a 144 - a 143 + a 142 - a 141 := by
  rw [p18_a159, p18_a158, p18_a157, p18_a156, p18_a155, p18_a154, p18_a153, p18_a152, p18_a151, p18_a150, p18_a149, p18_a148, p18_a147, p18_a146, p18_a145, p18_a144, p18_a143, p18_a142, p18_a141]
  norm_num

theorem p18_r139 : a 160 = a 159 - a 158 + a 157 - 2 * a 156 + 3 * a 155 - 3 * a 154 + 3 * a 153 - 3 * a 152 + 4 * a 151 - 3 * a 150 + 3 * a 149 - 3 * a 148 + 3 * a 147 - 2 * a 146 + a 145 - a 144 + a 143 - a 142 := by
  rw [p18_a160, p18_a159, p18_a158, p18_a157, p18_a156, p18_a155, p18_a154, p18_a153, p18_a152, p18_a151, p18_a150, p18_a149, p18_a148, p18_a147, p18_a146, p18_a145, p18_a144, p18_a143, p18_a142]
  norm_num

theorem p18_r140 : a 161 = a 160 - a 159 + a 158 - 2 * a 157 + 3 * a 156 - 3 * a 155 + 3 * a 154 - 3 * a 153 + 4 * a 152 - 3 * a 151 + 3 * a 150 - 3 * a 149 + 3 * a 148 - 2 * a 147 + a 146 - a 145 + a 144 - a 143 := by
  rw [p18_a161, p18_a160, p18_a159, p18_a158, p18_a157, p18_a156, p18_a155, p18_a154, p18_a153, p18_a152, p18_a151, p18_a150, p18_a149, p18_a148, p18_a147, p18_a146, p18_a145, p18_a144, p18_a143]
  norm_num

theorem p18_r141 : a 162 = a 161 - a 160 + a 159 - 2 * a 158 + 3 * a 157 - 3 * a 156 + 3 * a 155 - 3 * a 154 + 4 * a 153 - 3 * a 152 + 3 * a 151 - 3 * a 150 + 3 * a 149 - 2 * a 148 + a 147 - a 146 + a 145 - a 144 := by
  rw [p18_a162, p18_a161, p18_a160, p18_a159, p18_a158, p18_a157, p18_a156, p18_a155, p18_a154, p18_a153, p18_a152, p18_a151, p18_a150, p18_a149, p18_a148, p18_a147, p18_a146, p18_a145, p18_a144]
  norm_num

theorem p18_r142 : a 163 = a 162 - a 161 + a 160 - 2 * a 159 + 3 * a 158 - 3 * a 157 + 3 * a 156 - 3 * a 155 + 4 * a 154 - 3 * a 153 + 3 * a 152 - 3 * a 151 + 3 * a 150 - 2 * a 149 + a 148 - a 147 + a 146 - a 145 := by
  rw [p18_a163, p18_a162, p18_a161, p18_a160, p18_a159, p18_a158, p18_a157, p18_a156, p18_a155, p18_a154, p18_a153, p18_a152, p18_a151, p18_a150, p18_a149, p18_a148, p18_a147, p18_a146, p18_a145]
  norm_num

theorem p18_r143 : a 164 = a 163 - a 162 + a 161 - 2 * a 160 + 3 * a 159 - 3 * a 158 + 3 * a 157 - 3 * a 156 + 4 * a 155 - 3 * a 154 + 3 * a 153 - 3 * a 152 + 3 * a 151 - 2 * a 150 + a 149 - a 148 + a 147 - a 146 := by
  rw [p18_a164, p18_a163, p18_a162, p18_a161, p18_a160, p18_a159, p18_a158, p18_a157, p18_a156, p18_a155, p18_a154, p18_a153, p18_a152, p18_a151, p18_a150, p18_a149, p18_a148, p18_a147, p18_a146]
  norm_num

theorem p18_r144 : a 165 = a 164 - a 163 + a 162 - 2 * a 161 + 3 * a 160 - 3 * a 159 + 3 * a 158 - 3 * a 157 + 4 * a 156 - 3 * a 155 + 3 * a 154 - 3 * a 153 + 3 * a 152 - 2 * a 151 + a 150 - a 149 + a 148 - a 147 := by
  rw [p18_a165, p18_a164, p18_a163, p18_a162, p18_a161, p18_a160, p18_a159, p18_a158, p18_a157, p18_a156, p18_a155, p18_a154, p18_a153, p18_a152, p18_a151, p18_a150, p18_a149, p18_a148, p18_a147]
  norm_num

theorem p18_r145 : a 166 = a 165 - a 164 + a 163 - 2 * a 162 + 3 * a 161 - 3 * a 160 + 3 * a 159 - 3 * a 158 + 4 * a 157 - 3 * a 156 + 3 * a 155 - 3 * a 154 + 3 * a 153 - 2 * a 152 + a 151 - a 150 + a 149 - a 148 := by
  rw [p18_a166, p18_a165, p18_a164, p18_a163, p18_a162, p18_a161, p18_a160, p18_a159, p18_a158, p18_a157, p18_a156, p18_a155, p18_a154, p18_a153, p18_a152, p18_a151, p18_a150, p18_a149, p18_a148]
  norm_num

theorem p18_r146 : a 167 = a 166 - a 165 + a 164 - 2 * a 163 + 3 * a 162 - 3 * a 161 + 3 * a 160 - 3 * a 159 + 4 * a 158 - 3 * a 157 + 3 * a 156 - 3 * a 155 + 3 * a 154 - 2 * a 153 + a 152 - a 151 + a 150 - a 149 := by
  rw [p18_a167, p18_a166, p18_a165, p18_a164, p18_a163, p18_a162, p18_a161, p18_a160, p18_a159, p18_a158, p18_a157, p18_a156, p18_a155, p18_a154, p18_a153, p18_a152, p18_a151, p18_a150, p18_a149]
  norm_num

theorem p18_r147 : a 168 = a 167 - a 166 + a 165 - 2 * a 164 + 3 * a 163 - 3 * a 162 + 3 * a 161 - 3 * a 160 + 4 * a 159 - 3 * a 158 + 3 * a 157 - 3 * a 156 + 3 * a 155 - 2 * a 154 + a 153 - a 152 + a 151 - a 150 := by
  rw [p18_a168, p18_a167, p18_a166, p18_a165, p18_a164, p18_a163, p18_a162, p18_a161, p18_a160, p18_a159, p18_a158, p18_a157, p18_a156, p18_a155, p18_a154, p18_a153, p18_a152, p18_a151, p18_a150]
  norm_num

theorem p18_r148 : a 169 = a 168 - a 167 + a 166 - 2 * a 165 + 3 * a 164 - 3 * a 163 + 3 * a 162 - 3 * a 161 + 4 * a 160 - 3 * a 159 + 3 * a 158 - 3 * a 157 + 3 * a 156 - 2 * a 155 + a 154 - a 153 + a 152 - a 151 := by
  rw [p18_a169, p18_a168, p18_a167, p18_a166, p18_a165, p18_a164, p18_a163, p18_a162, p18_a161, p18_a160, p18_a159, p18_a158, p18_a157, p18_a156, p18_a155, p18_a154, p18_a153, p18_a152, p18_a151]
  norm_num

theorem p18_r149 : a 170 = a 169 - a 168 + a 167 - 2 * a 166 + 3 * a 165 - 3 * a 164 + 3 * a 163 - 3 * a 162 + 4 * a 161 - 3 * a 160 + 3 * a 159 - 3 * a 158 + 3 * a 157 - 2 * a 156 + a 155 - a 154 + a 153 - a 152 := by
  rw [p18_a170, p18_a169, p18_a168, p18_a167, p18_a166, p18_a165, p18_a164, p18_a163, p18_a162, p18_a161, p18_a160, p18_a159, p18_a158, p18_a157, p18_a156, p18_a155, p18_a154, p18_a153, p18_a152]
  norm_num

theorem p18_r150 : a 171 = a 170 - a 169 + a 168 - 2 * a 167 + 3 * a 166 - 3 * a 165 + 3 * a 164 - 3 * a 163 + 4 * a 162 - 3 * a 161 + 3 * a 160 - 3 * a 159 + 3 * a 158 - 2 * a 157 + a 156 - a 155 + a 154 - a 153 := by
  rw [p18_a171, p18_a170, p18_a169, p18_a168, p18_a167, p18_a166, p18_a165, p18_a164, p18_a163, p18_a162, p18_a161, p18_a160, p18_a159, p18_a158, p18_a157, p18_a156, p18_a155, p18_a154, p18_a153]
  norm_num

theorem p18_r151 : a 172 = a 171 - a 170 + a 169 - 2 * a 168 + 3 * a 167 - 3 * a 166 + 3 * a 165 - 3 * a 164 + 4 * a 163 - 3 * a 162 + 3 * a 161 - 3 * a 160 + 3 * a 159 - 2 * a 158 + a 157 - a 156 + a 155 - a 154 := by
  rw [p18_a172, p18_a171, p18_a170, p18_a169, p18_a168, p18_a167, p18_a166, p18_a165, p18_a164, p18_a163, p18_a162, p18_a161, p18_a160, p18_a159, p18_a158, p18_a157, p18_a156, p18_a155, p18_a154]
  norm_num

theorem p18_r152 : a 173 = a 172 - a 171 + a 170 - 2 * a 169 + 3 * a 168 - 3 * a 167 + 3 * a 166 - 3 * a 165 + 4 * a 164 - 3 * a 163 + 3 * a 162 - 3 * a 161 + 3 * a 160 - 2 * a 159 + a 158 - a 157 + a 156 - a 155 := by
  rw [p18_a173, p18_a172, p18_a171, p18_a170, p18_a169, p18_a168, p18_a167, p18_a166, p18_a165, p18_a164, p18_a163, p18_a162, p18_a161, p18_a160, p18_a159, p18_a158, p18_a157, p18_a156, p18_a155]
  norm_num

theorem p18_r153 : a 174 = a 173 - a 172 + a 171 - 2 * a 170 + 3 * a 169 - 3 * a 168 + 3 * a 167 - 3 * a 166 + 4 * a 165 - 3 * a 164 + 3 * a 163 - 3 * a 162 + 3 * a 161 - 2 * a 160 + a 159 - a 158 + a 157 - a 156 := by
  rw [p18_a174, p18_a173, p18_a172, p18_a171, p18_a170, p18_a169, p18_a168, p18_a167, p18_a166, p18_a165, p18_a164, p18_a163, p18_a162, p18_a161, p18_a160, p18_a159, p18_a158, p18_a157, p18_a156]
  norm_num

theorem p18_r154 : a 175 = a 174 - a 173 + a 172 - 2 * a 171 + 3 * a 170 - 3 * a 169 + 3 * a 168 - 3 * a 167 + 4 * a 166 - 3 * a 165 + 3 * a 164 - 3 * a 163 + 3 * a 162 - 2 * a 161 + a 160 - a 159 + a 158 - a 157 := by
  rw [p18_a175, p18_a174, p18_a173, p18_a172, p18_a171, p18_a170, p18_a169, p18_a168, p18_a167, p18_a166, p18_a165, p18_a164, p18_a163, p18_a162, p18_a161, p18_a160, p18_a159, p18_a158, p18_a157]
  norm_num

theorem p18_r155 : a 176 = a 175 - a 174 + a 173 - 2 * a 172 + 3 * a 171 - 3 * a 170 + 3 * a 169 - 3 * a 168 + 4 * a 167 - 3 * a 166 + 3 * a 165 - 3 * a 164 + 3 * a 163 - 2 * a 162 + a 161 - a 160 + a 159 - a 158 := by
  rw [p18_a176, p18_a175, p18_a174, p18_a173, p18_a172, p18_a171, p18_a170, p18_a169, p18_a168, p18_a167, p18_a166, p18_a165, p18_a164, p18_a163, p18_a162, p18_a161, p18_a160, p18_a159, p18_a158]
  norm_num

theorem p18_r156 : a 177 = a 176 - a 175 + a 174 - 2 * a 173 + 3 * a 172 - 3 * a 171 + 3 * a 170 - 3 * a 169 + 4 * a 168 - 3 * a 167 + 3 * a 166 - 3 * a 165 + 3 * a 164 - 2 * a 163 + a 162 - a 161 + a 160 - a 159 := by
  rw [p18_a177, p18_a176, p18_a175, p18_a174, p18_a173, p18_a172, p18_a171, p18_a170, p18_a169, p18_a168, p18_a167, p18_a166, p18_a165, p18_a164, p18_a163, p18_a162, p18_a161, p18_a160, p18_a159]
  norm_num

theorem p18_r157 : a 178 = a 177 - a 176 + a 175 - 2 * a 174 + 3 * a 173 - 3 * a 172 + 3 * a 171 - 3 * a 170 + 4 * a 169 - 3 * a 168 + 3 * a 167 - 3 * a 166 + 3 * a 165 - 2 * a 164 + a 163 - a 162 + a 161 - a 160 := by
  rw [p18_a178, p18_a177, p18_a176, p18_a175, p18_a174, p18_a173, p18_a172, p18_a171, p18_a170, p18_a169, p18_a168, p18_a167, p18_a166, p18_a165, p18_a164, p18_a163, p18_a162, p18_a161, p18_a160]
  norm_num

theorem p18_r158 : a 179 = a 178 - a 177 + a 176 - 2 * a 175 + 3 * a 174 - 3 * a 173 + 3 * a 172 - 3 * a 171 + 4 * a 170 - 3 * a 169 + 3 * a 168 - 3 * a 167 + 3 * a 166 - 2 * a 165 + a 164 - a 163 + a 162 - a 161 := by
  rw [p18_a179, p18_a178, p18_a177, p18_a176, p18_a175, p18_a174, p18_a173, p18_a172, p18_a171, p18_a170, p18_a169, p18_a168, p18_a167, p18_a166, p18_a165, p18_a164, p18_a163, p18_a162, p18_a161]
  norm_num

theorem p18_r159 : a 180 = a 179 - a 178 + a 177 - 2 * a 176 + 3 * a 175 - 3 * a 174 + 3 * a 173 - 3 * a 172 + 4 * a 171 - 3 * a 170 + 3 * a 169 - 3 * a 168 + 3 * a 167 - 2 * a 166 + a 165 - a 164 + a 163 - a 162 := by
  rw [p18_a180, p18_a179, p18_a178, p18_a177, p18_a176, p18_a175, p18_a174, p18_a173, p18_a172, p18_a171, p18_a170, p18_a169, p18_a168, p18_a167, p18_a166, p18_a165, p18_a164, p18_a163, p18_a162]
  norm_num

theorem p18_r160 : a 181 = a 180 - a 179 + a 178 - 2 * a 177 + 3 * a 176 - 3 * a 175 + 3 * a 174 - 3 * a 173 + 4 * a 172 - 3 * a 171 + 3 * a 170 - 3 * a 169 + 3 * a 168 - 2 * a 167 + a 166 - a 165 + a 164 - a 163 := by
  rw [p18_a181, p18_a180, p18_a179, p18_a178, p18_a177, p18_a176, p18_a175, p18_a174, p18_a173, p18_a172, p18_a171, p18_a170, p18_a169, p18_a168, p18_a167, p18_a166, p18_a165, p18_a164, p18_a163]
  norm_num

theorem p18_r161 : a 182 = a 181 - a 180 + a 179 - 2 * a 178 + 3 * a 177 - 3 * a 176 + 3 * a 175 - 3 * a 174 + 4 * a 173 - 3 * a 172 + 3 * a 171 - 3 * a 170 + 3 * a 169 - 2 * a 168 + a 167 - a 166 + a 165 - a 164 := by
  rw [p18_a182, p18_a181, p18_a180, p18_a179, p18_a178, p18_a177, p18_a176, p18_a175, p18_a174, p18_a173, p18_a172, p18_a171, p18_a170, p18_a169, p18_a168, p18_a167, p18_a166, p18_a165, p18_a164]
  norm_num

theorem p18_r162 : a 183 = a 182 - a 181 + a 180 - 2 * a 179 + 3 * a 178 - 3 * a 177 + 3 * a 176 - 3 * a 175 + 4 * a 174 - 3 * a 173 + 3 * a 172 - 3 * a 171 + 3 * a 170 - 2 * a 169 + a 168 - a 167 + a 166 - a 165 := by
  rw [p18_a183, p18_a182, p18_a181, p18_a180, p18_a179, p18_a178, p18_a177, p18_a176, p18_a175, p18_a174, p18_a173, p18_a172, p18_a171, p18_a170, p18_a169, p18_a168, p18_a167, p18_a166, p18_a165]
  norm_num

theorem p18_r163 : a 184 = a 183 - a 182 + a 181 - 2 * a 180 + 3 * a 179 - 3 * a 178 + 3 * a 177 - 3 * a 176 + 4 * a 175 - 3 * a 174 + 3 * a 173 - 3 * a 172 + 3 * a 171 - 2 * a 170 + a 169 - a 168 + a 167 - a 166 := by
  rw [p18_a184, p18_a183, p18_a182, p18_a181, p18_a180, p18_a179, p18_a178, p18_a177, p18_a176, p18_a175, p18_a174, p18_a173, p18_a172, p18_a171, p18_a170, p18_a169, p18_a168, p18_a167, p18_a166]
  norm_num

theorem p18_r164 : a 185 = a 184 - a 183 + a 182 - 2 * a 181 + 3 * a 180 - 3 * a 179 + 3 * a 178 - 3 * a 177 + 4 * a 176 - 3 * a 175 + 3 * a 174 - 3 * a 173 + 3 * a 172 - 2 * a 171 + a 170 - a 169 + a 168 - a 167 := by
  rw [p18_a185, p18_a184, p18_a183, p18_a182, p18_a181, p18_a180, p18_a179, p18_a178, p18_a177, p18_a176, p18_a175, p18_a174, p18_a173, p18_a172, p18_a171, p18_a170, p18_a169, p18_a168, p18_a167]
  norm_num

theorem p18_r165 : a 186 = a 185 - a 184 + a 183 - 2 * a 182 + 3 * a 181 - 3 * a 180 + 3 * a 179 - 3 * a 178 + 4 * a 177 - 3 * a 176 + 3 * a 175 - 3 * a 174 + 3 * a 173 - 2 * a 172 + a 171 - a 170 + a 169 - a 168 := by
  rw [p18_a186, p18_a185, p18_a184, p18_a183, p18_a182, p18_a181, p18_a180, p18_a179, p18_a178, p18_a177, p18_a176, p18_a175, p18_a174, p18_a173, p18_a172, p18_a171, p18_a170, p18_a169, p18_a168]
  norm_num

theorem p18_r166 : a 187 = a 186 - a 185 + a 184 - 2 * a 183 + 3 * a 182 - 3 * a 181 + 3 * a 180 - 3 * a 179 + 4 * a 178 - 3 * a 177 + 3 * a 176 - 3 * a 175 + 3 * a 174 - 2 * a 173 + a 172 - a 171 + a 170 - a 169 := by
  rw [p18_a187, p18_a186, p18_a185, p18_a184, p18_a183, p18_a182, p18_a181, p18_a180, p18_a179, p18_a178, p18_a177, p18_a176, p18_a175, p18_a174, p18_a173, p18_a172, p18_a171, p18_a170, p18_a169]
  norm_num

theorem p18_r167 : a 188 = a 187 - a 186 + a 185 - 2 * a 184 + 3 * a 183 - 3 * a 182 + 3 * a 181 - 3 * a 180 + 4 * a 179 - 3 * a 178 + 3 * a 177 - 3 * a 176 + 3 * a 175 - 2 * a 174 + a 173 - a 172 + a 171 - a 170 := by
  rw [p18_a188, p18_a187, p18_a186, p18_a185, p18_a184, p18_a183, p18_a182, p18_a181, p18_a180, p18_a179, p18_a178, p18_a177, p18_a176, p18_a175, p18_a174, p18_a173, p18_a172, p18_a171, p18_a170]
  norm_num

theorem p18_r168 : a 189 = a 188 - a 187 + a 186 - 2 * a 185 + 3 * a 184 - 3 * a 183 + 3 * a 182 - 3 * a 181 + 4 * a 180 - 3 * a 179 + 3 * a 178 - 3 * a 177 + 3 * a 176 - 2 * a 175 + a 174 - a 173 + a 172 - a 171 := by
  rw [p18_a189, p18_a188, p18_a187, p18_a186, p18_a185, p18_a184, p18_a183, p18_a182, p18_a181, p18_a180, p18_a179, p18_a178, p18_a177, p18_a176, p18_a175, p18_a174, p18_a173, p18_a172, p18_a171]
  norm_num

theorem p18_r169 : a 190 = a 189 - a 188 + a 187 - 2 * a 186 + 3 * a 185 - 3 * a 184 + 3 * a 183 - 3 * a 182 + 4 * a 181 - 3 * a 180 + 3 * a 179 - 3 * a 178 + 3 * a 177 - 2 * a 176 + a 175 - a 174 + a 173 - a 172 := by
  rw [p18_a190, p18_a189, p18_a188, p18_a187, p18_a186, p18_a185, p18_a184, p18_a183, p18_a182, p18_a181, p18_a180, p18_a179, p18_a178, p18_a177, p18_a176, p18_a175, p18_a174, p18_a173, p18_a172]
  norm_num

theorem p18_r170 : a 191 = a 190 - a 189 + a 188 - 2 * a 187 + 3 * a 186 - 3 * a 185 + 3 * a 184 - 3 * a 183 + 4 * a 182 - 3 * a 181 + 3 * a 180 - 3 * a 179 + 3 * a 178 - 2 * a 177 + a 176 - a 175 + a 174 - a 173 := by
  rw [p18_a191, p18_a190, p18_a189, p18_a188, p18_a187, p18_a186, p18_a185, p18_a184, p18_a183, p18_a182, p18_a181, p18_a180, p18_a179, p18_a178, p18_a177, p18_a176, p18_a175, p18_a174, p18_a173]
  norm_num

theorem p18_r171 : a 192 = a 191 - a 190 + a 189 - 2 * a 188 + 3 * a 187 - 3 * a 186 + 3 * a 185 - 3 * a 184 + 4 * a 183 - 3 * a 182 + 3 * a 181 - 3 * a 180 + 3 * a 179 - 2 * a 178 + a 177 - a 176 + a 175 - a 174 := by
  rw [p18_a192, p18_a191, p18_a190, p18_a189, p18_a188, p18_a187, p18_a186, p18_a185, p18_a184, p18_a183, p18_a182, p18_a181, p18_a180, p18_a179, p18_a178, p18_a177, p18_a176, p18_a175, p18_a174]
  norm_num

theorem p18_r172 : a 193 = a 192 - a 191 + a 190 - 2 * a 189 + 3 * a 188 - 3 * a 187 + 3 * a 186 - 3 * a 185 + 4 * a 184 - 3 * a 183 + 3 * a 182 - 3 * a 181 + 3 * a 180 - 2 * a 179 + a 178 - a 177 + a 176 - a 175 := by
  rw [p18_a193, p18_a192, p18_a191, p18_a190, p18_a189, p18_a188, p18_a187, p18_a186, p18_a185, p18_a184, p18_a183, p18_a182, p18_a181, p18_a180, p18_a179, p18_a178, p18_a177, p18_a176, p18_a175]
  norm_num

theorem p18_r173 : a 194 = a 193 - a 192 + a 191 - 2 * a 190 + 3 * a 189 - 3 * a 188 + 3 * a 187 - 3 * a 186 + 4 * a 185 - 3 * a 184 + 3 * a 183 - 3 * a 182 + 3 * a 181 - 2 * a 180 + a 179 - a 178 + a 177 - a 176 := by
  rw [p18_a194, p18_a193, p18_a192, p18_a191, p18_a190, p18_a189, p18_a188, p18_a187, p18_a186, p18_a185, p18_a184, p18_a183, p18_a182, p18_a181, p18_a180, p18_a179, p18_a178, p18_a177, p18_a176]
  norm_num

theorem p18_r174 : a 195 = a 194 - a 193 + a 192 - 2 * a 191 + 3 * a 190 - 3 * a 189 + 3 * a 188 - 3 * a 187 + 4 * a 186 - 3 * a 185 + 3 * a 184 - 3 * a 183 + 3 * a 182 - 2 * a 181 + a 180 - a 179 + a 178 - a 177 := by
  rw [p18_a195, p18_a194, p18_a193, p18_a192, p18_a191, p18_a190, p18_a189, p18_a188, p18_a187, p18_a186, p18_a185, p18_a184, p18_a183, p18_a182, p18_a181, p18_a180, p18_a179, p18_a178, p18_a177]
  norm_num

theorem p18_r175 : a 196 = a 195 - a 194 + a 193 - 2 * a 192 + 3 * a 191 - 3 * a 190 + 3 * a 189 - 3 * a 188 + 4 * a 187 - 3 * a 186 + 3 * a 185 - 3 * a 184 + 3 * a 183 - 2 * a 182 + a 181 - a 180 + a 179 - a 178 := by
  rw [p18_a196, p18_a195, p18_a194, p18_a193, p18_a192, p18_a191, p18_a190, p18_a189, p18_a188, p18_a187, p18_a186, p18_a185, p18_a184, p18_a183, p18_a182, p18_a181, p18_a180, p18_a179, p18_a178]
  norm_num

theorem p18_r176 : a 197 = a 196 - a 195 + a 194 - 2 * a 193 + 3 * a 192 - 3 * a 191 + 3 * a 190 - 3 * a 189 + 4 * a 188 - 3 * a 187 + 3 * a 186 - 3 * a 185 + 3 * a 184 - 2 * a 183 + a 182 - a 181 + a 180 - a 179 := by
  rw [p18_a197, p18_a196, p18_a195, p18_a194, p18_a193, p18_a192, p18_a191, p18_a190, p18_a189, p18_a188, p18_a187, p18_a186, p18_a185, p18_a184, p18_a183, p18_a182, p18_a181, p18_a180, p18_a179]
  norm_num

theorem p18_r177 : a 198 = a 197 - a 196 + a 195 - 2 * a 194 + 3 * a 193 - 3 * a 192 + 3 * a 191 - 3 * a 190 + 4 * a 189 - 3 * a 188 + 3 * a 187 - 3 * a 186 + 3 * a 185 - 2 * a 184 + a 183 - a 182 + a 181 - a 180 := by
  rw [p18_a198, p18_a197, p18_a196, p18_a195, p18_a194, p18_a193, p18_a192, p18_a191, p18_a190, p18_a189, p18_a188, p18_a187, p18_a186, p18_a185, p18_a184, p18_a183, p18_a182, p18_a181, p18_a180]
  norm_num

theorem p18_r178 : a 199 = a 198 - a 197 + a 196 - 2 * a 195 + 3 * a 194 - 3 * a 193 + 3 * a 192 - 3 * a 191 + 4 * a 190 - 3 * a 189 + 3 * a 188 - 3 * a 187 + 3 * a 186 - 2 * a 185 + a 184 - a 183 + a 182 - a 181 := by
  rw [p18_a199, p18_a198, p18_a197, p18_a196, p18_a195, p18_a194, p18_a193, p18_a192, p18_a191, p18_a190, p18_a189, p18_a188, p18_a187, p18_a186, p18_a185, p18_a184, p18_a183, p18_a182, p18_a181]
  norm_num

theorem p18_r179 : a 200 = a 199 - a 198 + a 197 - 2 * a 196 + 3 * a 195 - 3 * a 194 + 3 * a 193 - 3 * a 192 + 4 * a 191 - 3 * a 190 + 3 * a 189 - 3 * a 188 + 3 * a 187 - 2 * a 186 + a 185 - a 184 + a 183 - a 182 := by
  rw [p18_a200, p18_a199, p18_a198, p18_a197, p18_a196, p18_a195, p18_a194, p18_a193, p18_a192, p18_a191, p18_a190, p18_a189, p18_a188, p18_a187, p18_a186, p18_a185, p18_a184, p18_a183, p18_a182]
  norm_num

theorem p18_r180 : a 201 = a 200 - a 199 + a 198 - 2 * a 197 + 3 * a 196 - 3 * a 195 + 3 * a 194 - 3 * a 193 + 4 * a 192 - 3 * a 191 + 3 * a 190 - 3 * a 189 + 3 * a 188 - 2 * a 187 + a 186 - a 185 + a 184 - a 183 := by
  rw [p18_a201, p18_a200, p18_a199, p18_a198, p18_a197, p18_a196, p18_a195, p18_a194, p18_a193, p18_a192, p18_a191, p18_a190, p18_a189, p18_a188, p18_a187, p18_a186, p18_a185, p18_a184, p18_a183]
  norm_num

theorem p18_r181 : a 202 = a 201 - a 200 + a 199 - 2 * a 198 + 3 * a 197 - 3 * a 196 + 3 * a 195 - 3 * a 194 + 4 * a 193 - 3 * a 192 + 3 * a 191 - 3 * a 190 + 3 * a 189 - 2 * a 188 + a 187 - a 186 + a 185 - a 184 := by
  rw [p18_a202, p18_a201, p18_a200, p18_a199, p18_a198, p18_a197, p18_a196, p18_a195, p18_a194, p18_a193, p18_a192, p18_a191, p18_a190, p18_a189, p18_a188, p18_a187, p18_a186, p18_a185, p18_a184]
  norm_num

theorem p18_r182 : a 203 = a 202 - a 201 + a 200 - 2 * a 199 + 3 * a 198 - 3 * a 197 + 3 * a 196 - 3 * a 195 + 4 * a 194 - 3 * a 193 + 3 * a 192 - 3 * a 191 + 3 * a 190 - 2 * a 189 + a 188 - a 187 + a 186 - a 185 := by
  rw [p18_a203, p18_a202, p18_a201, p18_a200, p18_a199, p18_a198, p18_a197, p18_a196, p18_a195, p18_a194, p18_a193, p18_a192, p18_a191, p18_a190, p18_a189, p18_a188, p18_a187, p18_a186, p18_a185]
  norm_num

theorem p18_r183 : a 204 = a 203 - a 202 + a 201 - 2 * a 200 + 3 * a 199 - 3 * a 198 + 3 * a 197 - 3 * a 196 + 4 * a 195 - 3 * a 194 + 3 * a 193 - 3 * a 192 + 3 * a 191 - 2 * a 190 + a 189 - a 188 + a 187 - a 186 := by
  rw [p18_a204, p18_a203, p18_a202, p18_a201, p18_a200, p18_a199, p18_a198, p18_a197, p18_a196, p18_a195, p18_a194, p18_a193, p18_a192, p18_a191, p18_a190, p18_a189, p18_a188, p18_a187, p18_a186]
  norm_num

theorem p18_r184 : a 205 = a 204 - a 203 + a 202 - 2 * a 201 + 3 * a 200 - 3 * a 199 + 3 * a 198 - 3 * a 197 + 4 * a 196 - 3 * a 195 + 3 * a 194 - 3 * a 193 + 3 * a 192 - 2 * a 191 + a 190 - a 189 + a 188 - a 187 := by
  rw [p18_a205, p18_a204, p18_a203, p18_a202, p18_a201, p18_a200, p18_a199, p18_a198, p18_a197, p18_a196, p18_a195, p18_a194, p18_a193, p18_a192, p18_a191, p18_a190, p18_a189, p18_a188, p18_a187]
  norm_num

theorem p18_r185 : a 206 = a 205 - a 204 + a 203 - 2 * a 202 + 3 * a 201 - 3 * a 200 + 3 * a 199 - 3 * a 198 + 4 * a 197 - 3 * a 196 + 3 * a 195 - 3 * a 194 + 3 * a 193 - 2 * a 192 + a 191 - a 190 + a 189 - a 188 := by
  rw [p18_a206, p18_a205, p18_a204, p18_a203, p18_a202, p18_a201, p18_a200, p18_a199, p18_a198, p18_a197, p18_a196, p18_a195, p18_a194, p18_a193, p18_a192, p18_a191, p18_a190, p18_a189, p18_a188]
  norm_num

theorem p18_r186 : a 207 = a 206 - a 205 + a 204 - 2 * a 203 + 3 * a 202 - 3 * a 201 + 3 * a 200 - 3 * a 199 + 4 * a 198 - 3 * a 197 + 3 * a 196 - 3 * a 195 + 3 * a 194 - 2 * a 193 + a 192 - a 191 + a 190 - a 189 := by
  rw [p18_a207, p18_a206, p18_a205, p18_a204, p18_a203, p18_a202, p18_a201, p18_a200, p18_a199, p18_a198, p18_a197, p18_a196, p18_a195, p18_a194, p18_a193, p18_a192, p18_a191, p18_a190, p18_a189]
  norm_num

theorem p18_r187 : a 208 = a 207 - a 206 + a 205 - 2 * a 204 + 3 * a 203 - 3 * a 202 + 3 * a 201 - 3 * a 200 + 4 * a 199 - 3 * a 198 + 3 * a 197 - 3 * a 196 + 3 * a 195 - 2 * a 194 + a 193 - a 192 + a 191 - a 190 := by
  rw [p18_a208, p18_a207, p18_a206, p18_a205, p18_a204, p18_a203, p18_a202, p18_a201, p18_a200, p18_a199, p18_a198, p18_a197, p18_a196, p18_a195, p18_a194, p18_a193, p18_a192, p18_a191, p18_a190]
  norm_num

theorem p18_r188 : a 209 = a 208 - a 207 + a 206 - 2 * a 205 + 3 * a 204 - 3 * a 203 + 3 * a 202 - 3 * a 201 + 4 * a 200 - 3 * a 199 + 3 * a 198 - 3 * a 197 + 3 * a 196 - 2 * a 195 + a 194 - a 193 + a 192 - a 191 := by
  rw [p18_a209, p18_a208, p18_a207, p18_a206, p18_a205, p18_a204, p18_a203, p18_a202, p18_a201, p18_a200, p18_a199, p18_a198, p18_a197, p18_a196, p18_a195, p18_a194, p18_a193, p18_a192, p18_a191]
  norm_num

theorem p18_r189 : a 210 = a 209 - a 208 + a 207 - 2 * a 206 + 3 * a 205 - 3 * a 204 + 3 * a 203 - 3 * a 202 + 4 * a 201 - 3 * a 200 + 3 * a 199 - 3 * a 198 + 3 * a 197 - 2 * a 196 + a 195 - a 194 + a 193 - a 192 := by
  rw [p18_a210, p18_a209, p18_a208, p18_a207, p18_a206, p18_a205, p18_a204, p18_a203, p18_a202, p18_a201, p18_a200, p18_a199, p18_a198, p18_a197, p18_a196, p18_a195, p18_a194, p18_a193, p18_a192]
  norm_num

theorem p18_r190 : a 211 = a 210 - a 209 + a 208 - 2 * a 207 + 3 * a 206 - 3 * a 205 + 3 * a 204 - 3 * a 203 + 4 * a 202 - 3 * a 201 + 3 * a 200 - 3 * a 199 + 3 * a 198 - 2 * a 197 + a 196 - a 195 + a 194 - a 193 := by
  rw [p18_a211, p18_a210, p18_a209, p18_a208, p18_a207, p18_a206, p18_a205, p18_a204, p18_a203, p18_a202, p18_a201, p18_a200, p18_a199, p18_a198, p18_a197, p18_a196, p18_a195, p18_a194, p18_a193]
  norm_num

theorem p18_r191 : a 212 = a 211 - a 210 + a 209 - 2 * a 208 + 3 * a 207 - 3 * a 206 + 3 * a 205 - 3 * a 204 + 4 * a 203 - 3 * a 202 + 3 * a 201 - 3 * a 200 + 3 * a 199 - 2 * a 198 + a 197 - a 196 + a 195 - a 194 := by
  rw [p18_a212, p18_a211, p18_a210, p18_a209, p18_a208, p18_a207, p18_a206, p18_a205, p18_a204, p18_a203, p18_a202, p18_a201, p18_a200, p18_a199, p18_a198, p18_a197, p18_a196, p18_a195, p18_a194]
  norm_num

theorem p18_r192 : a 213 = a 212 - a 211 + a 210 - 2 * a 209 + 3 * a 208 - 3 * a 207 + 3 * a 206 - 3 * a 205 + 4 * a 204 - 3 * a 203 + 3 * a 202 - 3 * a 201 + 3 * a 200 - 2 * a 199 + a 198 - a 197 + a 196 - a 195 := by
  rw [p18_a213, p18_a212, p18_a211, p18_a210, p18_a209, p18_a208, p18_a207, p18_a206, p18_a205, p18_a204, p18_a203, p18_a202, p18_a201, p18_a200, p18_a199, p18_a198, p18_a197, p18_a196, p18_a195]
  norm_num

theorem p18_r193 : a 214 = a 213 - a 212 + a 211 - 2 * a 210 + 3 * a 209 - 3 * a 208 + 3 * a 207 - 3 * a 206 + 4 * a 205 - 3 * a 204 + 3 * a 203 - 3 * a 202 + 3 * a 201 - 2 * a 200 + a 199 - a 198 + a 197 - a 196 := by
  rw [p18_a214, p18_a213, p18_a212, p18_a211, p18_a210, p18_a209, p18_a208, p18_a207, p18_a206, p18_a205, p18_a204, p18_a203, p18_a202, p18_a201, p18_a200, p18_a199, p18_a198, p18_a197, p18_a196]
  norm_num

theorem p18_r194 : a 215 = a 214 - a 213 + a 212 - 2 * a 211 + 3 * a 210 - 3 * a 209 + 3 * a 208 - 3 * a 207 + 4 * a 206 - 3 * a 205 + 3 * a 204 - 3 * a 203 + 3 * a 202 - 2 * a 201 + a 200 - a 199 + a 198 - a 197 := by
  rw [p18_a215, p18_a214, p18_a213, p18_a212, p18_a211, p18_a210, p18_a209, p18_a208, p18_a207, p18_a206, p18_a205, p18_a204, p18_a203, p18_a202, p18_a201, p18_a200, p18_a199, p18_a198, p18_a197]
  norm_num

theorem p18_r195 : a 216 = a 215 - a 214 + a 213 - 2 * a 212 + 3 * a 211 - 3 * a 210 + 3 * a 209 - 3 * a 208 + 4 * a 207 - 3 * a 206 + 3 * a 205 - 3 * a 204 + 3 * a 203 - 2 * a 202 + a 201 - a 200 + a 199 - a 198 := by
  rw [p18_a216, p18_a215, p18_a214, p18_a213, p18_a212, p18_a211, p18_a210, p18_a209, p18_a208, p18_a207, p18_a206, p18_a205, p18_a204, p18_a203, p18_a202, p18_a201, p18_a200, p18_a199, p18_a198]
  norm_num

theorem p18_r196 : a 217 = a 216 - a 215 + a 214 - 2 * a 213 + 3 * a 212 - 3 * a 211 + 3 * a 210 - 3 * a 209 + 4 * a 208 - 3 * a 207 + 3 * a 206 - 3 * a 205 + 3 * a 204 - 2 * a 203 + a 202 - a 201 + a 200 - a 199 := by
  rw [p18_a217, p18_a216, p18_a215, p18_a214, p18_a213, p18_a212, p18_a211, p18_a210, p18_a209, p18_a208, p18_a207, p18_a206, p18_a205, p18_a204, p18_a203, p18_a202, p18_a201, p18_a200, p18_a199]
  norm_num

theorem p18_r197 : a 218 = a 217 - a 216 + a 215 - 2 * a 214 + 3 * a 213 - 3 * a 212 + 3 * a 211 - 3 * a 210 + 4 * a 209 - 3 * a 208 + 3 * a 207 - 3 * a 206 + 3 * a 205 - 2 * a 204 + a 203 - a 202 + a 201 - a 200 := by
  rw [p18_a218, p18_a217, p18_a216, p18_a215, p18_a214, p18_a213, p18_a212, p18_a211, p18_a210, p18_a209, p18_a208, p18_a207, p18_a206, p18_a205, p18_a204, p18_a203, p18_a202, p18_a201, p18_a200]
  norm_num

theorem p18_r198 : a 219 = a 218 - a 217 + a 216 - 2 * a 215 + 3 * a 214 - 3 * a 213 + 3 * a 212 - 3 * a 211 + 4 * a 210 - 3 * a 209 + 3 * a 208 - 3 * a 207 + 3 * a 206 - 2 * a 205 + a 204 - a 203 + a 202 - a 201 := by
  rw [p18_a219, p18_a218, p18_a217, p18_a216, p18_a215, p18_a214, p18_a213, p18_a212, p18_a211, p18_a210, p18_a209, p18_a208, p18_a207, p18_a206, p18_a205, p18_a204, p18_a203, p18_a202, p18_a201]
  norm_num

theorem p18_r199 : a 220 = a 219 - a 218 + a 217 - 2 * a 216 + 3 * a 215 - 3 * a 214 + 3 * a 213 - 3 * a 212 + 4 * a 211 - 3 * a 210 + 3 * a 209 - 3 * a 208 + 3 * a 207 - 2 * a 206 + a 205 - a 204 + a 203 - a 202 := by
  rw [p18_a220, p18_a219, p18_a218, p18_a217, p18_a216, p18_a215, p18_a214, p18_a213, p18_a212, p18_a211, p18_a210, p18_a209, p18_a208, p18_a207, p18_a206, p18_a205, p18_a204, p18_a203, p18_a202]
  norm_num

theorem p18_r200 : a 221 = a 220 - a 219 + a 218 - 2 * a 217 + 3 * a 216 - 3 * a 215 + 3 * a 214 - 3 * a 213 + 4 * a 212 - 3 * a 211 + 3 * a 210 - 3 * a 209 + 3 * a 208 - 2 * a 207 + a 206 - a 205 + a 204 - a 203 := by
  rw [p18_a221, p18_a220, p18_a219, p18_a218, p18_a217, p18_a216, p18_a215, p18_a214, p18_a213, p18_a212, p18_a211, p18_a210, p18_a209, p18_a208, p18_a207, p18_a206, p18_a205, p18_a204, p18_a203]
  norm_num

theorem p18_r201 : a 222 = a 221 - a 220 + a 219 - 2 * a 218 + 3 * a 217 - 3 * a 216 + 3 * a 215 - 3 * a 214 + 4 * a 213 - 3 * a 212 + 3 * a 211 - 3 * a 210 + 3 * a 209 - 2 * a 208 + a 207 - a 206 + a 205 - a 204 := by
  rw [p18_a222, p18_a221, p18_a220, p18_a219, p18_a218, p18_a217, p18_a216, p18_a215, p18_a214, p18_a213, p18_a212, p18_a211, p18_a210, p18_a209, p18_a208, p18_a207, p18_a206, p18_a205, p18_a204]
  norm_num

theorem p18_r202 : a 223 = a 222 - a 221 + a 220 - 2 * a 219 + 3 * a 218 - 3 * a 217 + 3 * a 216 - 3 * a 215 + 4 * a 214 - 3 * a 213 + 3 * a 212 - 3 * a 211 + 3 * a 210 - 2 * a 209 + a 208 - a 207 + a 206 - a 205 := by
  rw [p18_a223, p18_a222, p18_a221, p18_a220, p18_a219, p18_a218, p18_a217, p18_a216, p18_a215, p18_a214, p18_a213, p18_a212, p18_a211, p18_a210, p18_a209, p18_a208, p18_a207, p18_a206, p18_a205]
  norm_num

theorem p18_r203 : a 224 = a 223 - a 222 + a 221 - 2 * a 220 + 3 * a 219 - 3 * a 218 + 3 * a 217 - 3 * a 216 + 4 * a 215 - 3 * a 214 + 3 * a 213 - 3 * a 212 + 3 * a 211 - 2 * a 210 + a 209 - a 208 + a 207 - a 206 := by
  rw [p18_a224, p18_a223, p18_a222, p18_a221, p18_a220, p18_a219, p18_a218, p18_a217, p18_a216, p18_a215, p18_a214, p18_a213, p18_a212, p18_a211, p18_a210, p18_a209, p18_a208, p18_a207, p18_a206]
  norm_num

theorem p18_r204 : a 225 = a 224 - a 223 + a 222 - 2 * a 221 + 3 * a 220 - 3 * a 219 + 3 * a 218 - 3 * a 217 + 4 * a 216 - 3 * a 215 + 3 * a 214 - 3 * a 213 + 3 * a 212 - 2 * a 211 + a 210 - a 209 + a 208 - a 207 := by
  rw [p18_a225, p18_a224, p18_a223, p18_a222, p18_a221, p18_a220, p18_a219, p18_a218, p18_a217, p18_a216, p18_a215, p18_a214, p18_a213, p18_a212, p18_a211, p18_a210, p18_a209, p18_a208, p18_a207]
  norm_num

theorem p18_r205 : a 226 = a 225 - a 224 + a 223 - 2 * a 222 + 3 * a 221 - 3 * a 220 + 3 * a 219 - 3 * a 218 + 4 * a 217 - 3 * a 216 + 3 * a 215 - 3 * a 214 + 3 * a 213 - 2 * a 212 + a 211 - a 210 + a 209 - a 208 := by
  rw [p18_a226, p18_a225, p18_a224, p18_a223, p18_a222, p18_a221, p18_a220, p18_a219, p18_a218, p18_a217, p18_a216, p18_a215, p18_a214, p18_a213, p18_a212, p18_a211, p18_a210, p18_a209, p18_a208]
  norm_num

theorem p18_r206 : a 227 = a 226 - a 225 + a 224 - 2 * a 223 + 3 * a 222 - 3 * a 221 + 3 * a 220 - 3 * a 219 + 4 * a 218 - 3 * a 217 + 3 * a 216 - 3 * a 215 + 3 * a 214 - 2 * a 213 + a 212 - a 211 + a 210 - a 209 := by
  rw [p18_a227, p18_a226, p18_a225, p18_a224, p18_a223, p18_a222, p18_a221, p18_a220, p18_a219, p18_a218, p18_a217, p18_a216, p18_a215, p18_a214, p18_a213, p18_a212, p18_a211, p18_a210, p18_a209]
  norm_num

theorem p18_r207 : a 228 = a 227 - a 226 + a 225 - 2 * a 224 + 3 * a 223 - 3 * a 222 + 3 * a 221 - 3 * a 220 + 4 * a 219 - 3 * a 218 + 3 * a 217 - 3 * a 216 + 3 * a 215 - 2 * a 214 + a 213 - a 212 + a 211 - a 210 := by
  rw [p18_a228, p18_a227, p18_a226, p18_a225, p18_a224, p18_a223, p18_a222, p18_a221, p18_a220, p18_a219, p18_a218, p18_a217, p18_a216, p18_a215, p18_a214, p18_a213, p18_a212, p18_a211, p18_a210]
  norm_num

theorem p18_r208 : a 229 = a 228 - a 227 + a 226 - 2 * a 225 + 3 * a 224 - 3 * a 223 + 3 * a 222 - 3 * a 221 + 4 * a 220 - 3 * a 219 + 3 * a 218 - 3 * a 217 + 3 * a 216 - 2 * a 215 + a 214 - a 213 + a 212 - a 211 := by
  rw [p18_a229, p18_a228, p18_a227, p18_a226, p18_a225, p18_a224, p18_a223, p18_a222, p18_a221, p18_a220, p18_a219, p18_a218, p18_a217, p18_a216, p18_a215, p18_a214, p18_a213, p18_a212, p18_a211]
  norm_num

theorem p18_r209 : a 230 = a 229 - a 228 + a 227 - 2 * a 226 + 3 * a 225 - 3 * a 224 + 3 * a 223 - 3 * a 222 + 4 * a 221 - 3 * a 220 + 3 * a 219 - 3 * a 218 + 3 * a 217 - 2 * a 216 + a 215 - a 214 + a 213 - a 212 := by
  rw [p18_a230, p18_a229, p18_a228, p18_a227, p18_a226, p18_a225, p18_a224, p18_a223, p18_a222, p18_a221, p18_a220, p18_a219, p18_a218, p18_a217, p18_a216, p18_a215, p18_a214, p18_a213, p18_a212]
  norm_num

theorem p18_r210 : a 231 = a 230 - a 229 + a 228 - 2 * a 227 + 3 * a 226 - 3 * a 225 + 3 * a 224 - 3 * a 223 + 4 * a 222 - 3 * a 221 + 3 * a 220 - 3 * a 219 + 3 * a 218 - 2 * a 217 + a 216 - a 215 + a 214 - a 213 := by
  rw [p18_a231, p18_a230, p18_a229, p18_a228, p18_a227, p18_a226, p18_a225, p18_a224, p18_a223, p18_a222, p18_a221, p18_a220, p18_a219, p18_a218, p18_a217, p18_a216, p18_a215, p18_a214, p18_a213]
  norm_num

theorem p18_r211 : a 232 = a 231 - a 230 + a 229 - 2 * a 228 + 3 * a 227 - 3 * a 226 + 3 * a 225 - 3 * a 224 + 4 * a 223 - 3 * a 222 + 3 * a 221 - 3 * a 220 + 3 * a 219 - 2 * a 218 + a 217 - a 216 + a 215 - a 214 := by
  rw [p18_a232, p18_a231, p18_a230, p18_a229, p18_a228, p18_a227, p18_a226, p18_a225, p18_a224, p18_a223, p18_a222, p18_a221, p18_a220, p18_a219, p18_a218, p18_a217, p18_a216, p18_a215, p18_a214]
  norm_num

theorem p18_r212 : a 233 = a 232 - a 231 + a 230 - 2 * a 229 + 3 * a 228 - 3 * a 227 + 3 * a 226 - 3 * a 225 + 4 * a 224 - 3 * a 223 + 3 * a 222 - 3 * a 221 + 3 * a 220 - 2 * a 219 + a 218 - a 217 + a 216 - a 215 := by
  rw [p18_a233, p18_a232, p18_a231, p18_a230, p18_a229, p18_a228, p18_a227, p18_a226, p18_a225, p18_a224, p18_a223, p18_a222, p18_a221, p18_a220, p18_a219, p18_a218, p18_a217, p18_a216, p18_a215]
  norm_num

theorem p18_r213 : a 234 = a 233 - a 232 + a 231 - 2 * a 230 + 3 * a 229 - 3 * a 228 + 3 * a 227 - 3 * a 226 + 4 * a 225 - 3 * a 224 + 3 * a 223 - 3 * a 222 + 3 * a 221 - 2 * a 220 + a 219 - a 218 + a 217 - a 216 := by
  rw [p18_a234, p18_a233, p18_a232, p18_a231, p18_a230, p18_a229, p18_a228, p18_a227, p18_a226, p18_a225, p18_a224, p18_a223, p18_a222, p18_a221, p18_a220, p18_a219, p18_a218, p18_a217, p18_a216]
  norm_num

theorem p18_r214 : a 235 = a 234 - a 233 + a 232 - 2 * a 231 + 3 * a 230 - 3 * a 229 + 3 * a 228 - 3 * a 227 + 4 * a 226 - 3 * a 225 + 3 * a 224 - 3 * a 223 + 3 * a 222 - 2 * a 221 + a 220 - a 219 + a 218 - a 217 := by
  rw [p18_a235, p18_a234, p18_a233, p18_a232, p18_a231, p18_a230, p18_a229, p18_a228, p18_a227, p18_a226, p18_a225, p18_a224, p18_a223, p18_a222, p18_a221, p18_a220, p18_a219, p18_a218, p18_a217]
  norm_num

theorem p18_r215 : a 236 = a 235 - a 234 + a 233 - 2 * a 232 + 3 * a 231 - 3 * a 230 + 3 * a 229 - 3 * a 228 + 4 * a 227 - 3 * a 226 + 3 * a 225 - 3 * a 224 + 3 * a 223 - 2 * a 222 + a 221 - a 220 + a 219 - a 218 := by
  rw [p18_a236, p18_a235, p18_a234, p18_a233, p18_a232, p18_a231, p18_a230, p18_a229, p18_a228, p18_a227, p18_a226, p18_a225, p18_a224, p18_a223, p18_a222, p18_a221, p18_a220, p18_a219, p18_a218]
  norm_num

theorem p18_r216 : a 237 = a 236 - a 235 + a 234 - 2 * a 233 + 3 * a 232 - 3 * a 231 + 3 * a 230 - 3 * a 229 + 4 * a 228 - 3 * a 227 + 3 * a 226 - 3 * a 225 + 3 * a 224 - 2 * a 223 + a 222 - a 221 + a 220 - a 219 := by
  rw [p18_a237, p18_a236, p18_a235, p18_a234, p18_a233, p18_a232, p18_a231, p18_a230, p18_a229, p18_a228, p18_a227, p18_a226, p18_a225, p18_a224, p18_a223, p18_a222, p18_a221, p18_a220, p18_a219]
  norm_num

theorem p18_r217 : a 238 = a 237 - a 236 + a 235 - 2 * a 234 + 3 * a 233 - 3 * a 232 + 3 * a 231 - 3 * a 230 + 4 * a 229 - 3 * a 228 + 3 * a 227 - 3 * a 226 + 3 * a 225 - 2 * a 224 + a 223 - a 222 + a 221 - a 220 := by
  rw [p18_a238, p18_a237, p18_a236, p18_a235, p18_a234, p18_a233, p18_a232, p18_a231, p18_a230, p18_a229, p18_a228, p18_a227, p18_a226, p18_a225, p18_a224, p18_a223, p18_a222, p18_a221, p18_a220]
  norm_num

theorem p18_r218 : a 239 = a 238 - a 237 + a 236 - 2 * a 235 + 3 * a 234 - 3 * a 233 + 3 * a 232 - 3 * a 231 + 4 * a 230 - 3 * a 229 + 3 * a 228 - 3 * a 227 + 3 * a 226 - 2 * a 225 + a 224 - a 223 + a 222 - a 221 := by
  rw [p18_a239, p18_a238, p18_a237, p18_a236, p18_a235, p18_a234, p18_a233, p18_a232, p18_a231, p18_a230, p18_a229, p18_a228, p18_a227, p18_a226, p18_a225, p18_a224, p18_a223, p18_a222, p18_a221]
  norm_num

theorem p18_r219 : a 240 = a 239 - a 238 + a 237 - 2 * a 236 + 3 * a 235 - 3 * a 234 + 3 * a 233 - 3 * a 232 + 4 * a 231 - 3 * a 230 + 3 * a 229 - 3 * a 228 + 3 * a 227 - 2 * a 226 + a 225 - a 224 + a 223 - a 222 := by
  rw [p18_a240, p18_a239, p18_a238, p18_a237, p18_a236, p18_a235, p18_a234, p18_a233, p18_a232, p18_a231, p18_a230, p18_a229, p18_a228, p18_a227, p18_a226, p18_a225, p18_a224, p18_a223, p18_a222]
  norm_num

theorem p18_r220 : a 241 = a 240 - a 239 + a 238 - 2 * a 237 + 3 * a 236 - 3 * a 235 + 3 * a 234 - 3 * a 233 + 4 * a 232 - 3 * a 231 + 3 * a 230 - 3 * a 229 + 3 * a 228 - 2 * a 227 + a 226 - a 225 + a 224 - a 223 := by
  rw [p18_a241, p18_a240, p18_a239, p18_a238, p18_a237, p18_a236, p18_a235, p18_a234, p18_a233, p18_a232, p18_a231, p18_a230, p18_a229, p18_a228, p18_a227, p18_a226, p18_a225, p18_a224, p18_a223]
  norm_num

theorem p18_r221 : a 242 = a 241 - a 240 + a 239 - 2 * a 238 + 3 * a 237 - 3 * a 236 + 3 * a 235 - 3 * a 234 + 4 * a 233 - 3 * a 232 + 3 * a 231 - 3 * a 230 + 3 * a 229 - 2 * a 228 + a 227 - a 226 + a 225 - a 224 := by
  rw [p18_a242, p18_a241, p18_a240, p18_a239, p18_a238, p18_a237, p18_a236, p18_a235, p18_a234, p18_a233, p18_a232, p18_a231, p18_a230, p18_a229, p18_a228, p18_a227, p18_a226, p18_a225, p18_a224]
  norm_num

theorem p18_r222 : a 243 = a 242 - a 241 + a 240 - 2 * a 239 + 3 * a 238 - 3 * a 237 + 3 * a 236 - 3 * a 235 + 4 * a 234 - 3 * a 233 + 3 * a 232 - 3 * a 231 + 3 * a 230 - 2 * a 229 + a 228 - a 227 + a 226 - a 225 := by
  rw [p18_a243, p18_a242, p18_a241, p18_a240, p18_a239, p18_a238, p18_a237, p18_a236, p18_a235, p18_a234, p18_a233, p18_a232, p18_a231, p18_a230, p18_a229, p18_a228, p18_a227, p18_a226, p18_a225]
  norm_num

theorem p18_r223 : a 244 = a 243 - a 242 + a 241 - 2 * a 240 + 3 * a 239 - 3 * a 238 + 3 * a 237 - 3 * a 236 + 4 * a 235 - 3 * a 234 + 3 * a 233 - 3 * a 232 + 3 * a 231 - 2 * a 230 + a 229 - a 228 + a 227 - a 226 := by
  rw [p18_a244, p18_a243, p18_a242, p18_a241, p18_a240, p18_a239, p18_a238, p18_a237, p18_a236, p18_a235, p18_a234, p18_a233, p18_a232, p18_a231, p18_a230, p18_a229, p18_a228, p18_a227, p18_a226]
  norm_num

theorem p18_r224 : a 245 = a 244 - a 243 + a 242 - 2 * a 241 + 3 * a 240 - 3 * a 239 + 3 * a 238 - 3 * a 237 + 4 * a 236 - 3 * a 235 + 3 * a 234 - 3 * a 233 + 3 * a 232 - 2 * a 231 + a 230 - a 229 + a 228 - a 227 := by
  rw [p18_a245, p18_a244, p18_a243, p18_a242, p18_a241, p18_a240, p18_a239, p18_a238, p18_a237, p18_a236, p18_a235, p18_a234, p18_a233, p18_a232, p18_a231, p18_a230, p18_a229, p18_a228, p18_a227]
  norm_num

theorem p18_r225 : a 246 = a 245 - a 244 + a 243 - 2 * a 242 + 3 * a 241 - 3 * a 240 + 3 * a 239 - 3 * a 238 + 4 * a 237 - 3 * a 236 + 3 * a 235 - 3 * a 234 + 3 * a 233 - 2 * a 232 + a 231 - a 230 + a 229 - a 228 := by
  rw [p18_a246, p18_a245, p18_a244, p18_a243, p18_a242, p18_a241, p18_a240, p18_a239, p18_a238, p18_a237, p18_a236, p18_a235, p18_a234, p18_a233, p18_a232, p18_a231, p18_a230, p18_a229, p18_a228]
  norm_num

theorem p18_r226 : a 247 = a 246 - a 245 + a 244 - 2 * a 243 + 3 * a 242 - 3 * a 241 + 3 * a 240 - 3 * a 239 + 4 * a 238 - 3 * a 237 + 3 * a 236 - 3 * a 235 + 3 * a 234 - 2 * a 233 + a 232 - a 231 + a 230 - a 229 := by
  rw [p18_a247, p18_a246, p18_a245, p18_a244, p18_a243, p18_a242, p18_a241, p18_a240, p18_a239, p18_a238, p18_a237, p18_a236, p18_a235, p18_a234, p18_a233, p18_a232, p18_a231, p18_a230, p18_a229]
  norm_num

theorem p18_r227 : a 248 = a 247 - a 246 + a 245 - 2 * a 244 + 3 * a 243 - 3 * a 242 + 3 * a 241 - 3 * a 240 + 4 * a 239 - 3 * a 238 + 3 * a 237 - 3 * a 236 + 3 * a 235 - 2 * a 234 + a 233 - a 232 + a 231 - a 230 := by
  rw [p18_a248, p18_a247, p18_a246, p18_a245, p18_a244, p18_a243, p18_a242, p18_a241, p18_a240, p18_a239, p18_a238, p18_a237, p18_a236, p18_a235, p18_a234, p18_a233, p18_a232, p18_a231, p18_a230]
  norm_num

theorem p18_r228 : a 249 = a 248 - a 247 + a 246 - 2 * a 245 + 3 * a 244 - 3 * a 243 + 3 * a 242 - 3 * a 241 + 4 * a 240 - 3 * a 239 + 3 * a 238 - 3 * a 237 + 3 * a 236 - 2 * a 235 + a 234 - a 233 + a 232 - a 231 := by
  rw [p18_a249, p18_a248, p18_a247, p18_a246, p18_a245, p18_a244, p18_a243, p18_a242, p18_a241, p18_a240, p18_a239, p18_a238, p18_a237, p18_a236, p18_a235, p18_a234, p18_a233, p18_a232, p18_a231]
  norm_num

theorem p18_r229 : a 250 = a 249 - a 248 + a 247 - 2 * a 246 + 3 * a 245 - 3 * a 244 + 3 * a 243 - 3 * a 242 + 4 * a 241 - 3 * a 240 + 3 * a 239 - 3 * a 238 + 3 * a 237 - 2 * a 236 + a 235 - a 234 + a 233 - a 232 := by
  rw [p18_a250, p18_a249, p18_a248, p18_a247, p18_a246, p18_a245, p18_a244, p18_a243, p18_a242, p18_a241, p18_a240, p18_a239, p18_a238, p18_a237, p18_a236, p18_a235, p18_a234, p18_a233, p18_a232]
  norm_num

theorem p18_r230 : a 251 = a 250 - a 249 + a 248 - 2 * a 247 + 3 * a 246 - 3 * a 245 + 3 * a 244 - 3 * a 243 + 4 * a 242 - 3 * a 241 + 3 * a 240 - 3 * a 239 + 3 * a 238 - 2 * a 237 + a 236 - a 235 + a 234 - a 233 := by
  rw [p18_a251, p18_a250, p18_a249, p18_a248, p18_a247, p18_a246, p18_a245, p18_a244, p18_a243, p18_a242, p18_a241, p18_a240, p18_a239, p18_a238, p18_a237, p18_a236, p18_a235, p18_a234, p18_a233]
  norm_num

theorem p18_r231 : a 252 = a 251 - a 250 + a 249 - 2 * a 248 + 3 * a 247 - 3 * a 246 + 3 * a 245 - 3 * a 244 + 4 * a 243 - 3 * a 242 + 3 * a 241 - 3 * a 240 + 3 * a 239 - 2 * a 238 + a 237 - a 236 + a 235 - a 234 := by
  rw [p18_a252, p18_a251, p18_a250, p18_a249, p18_a248, p18_a247, p18_a246, p18_a245, p18_a244, p18_a243, p18_a242, p18_a241, p18_a240, p18_a239, p18_a238, p18_a237, p18_a236, p18_a235, p18_a234]
  norm_num

theorem p18_r232 : a 253 = a 252 - a 251 + a 250 - 2 * a 249 + 3 * a 248 - 3 * a 247 + 3 * a 246 - 3 * a 245 + 4 * a 244 - 3 * a 243 + 3 * a 242 - 3 * a 241 + 3 * a 240 - 2 * a 239 + a 238 - a 237 + a 236 - a 235 := by
  rw [p18_a253, p18_a252, p18_a251, p18_a250, p18_a249, p18_a248, p18_a247, p18_a246, p18_a245, p18_a244, p18_a243, p18_a242, p18_a241, p18_a240, p18_a239, p18_a238, p18_a237, p18_a236, p18_a235]
  norm_num

theorem p18_r233 : a 254 = a 253 - a 252 + a 251 - 2 * a 250 + 3 * a 249 - 3 * a 248 + 3 * a 247 - 3 * a 246 + 4 * a 245 - 3 * a 244 + 3 * a 243 - 3 * a 242 + 3 * a 241 - 2 * a 240 + a 239 - a 238 + a 237 - a 236 := by
  rw [p18_a254, p18_a253, p18_a252, p18_a251, p18_a250, p18_a249, p18_a248, p18_a247, p18_a246, p18_a245, p18_a244, p18_a243, p18_a242, p18_a241, p18_a240, p18_a239, p18_a238, p18_a237, p18_a236]
  norm_num

theorem p18_r234 : a 255 = a 254 - a 253 + a 252 - 2 * a 251 + 3 * a 250 - 3 * a 249 + 3 * a 248 - 3 * a 247 + 4 * a 246 - 3 * a 245 + 3 * a 244 - 3 * a 243 + 3 * a 242 - 2 * a 241 + a 240 - a 239 + a 238 - a 237 := by
  rw [p18_a255, p18_a254, p18_a253, p18_a252, p18_a251, p18_a250, p18_a249, p18_a248, p18_a247, p18_a246, p18_a245, p18_a244, p18_a243, p18_a242, p18_a241, p18_a240, p18_a239, p18_a238, p18_a237]
  norm_num

theorem p18_r235 : a 256 = a 255 - a 254 + a 253 - 2 * a 252 + 3 * a 251 - 3 * a 250 + 3 * a 249 - 3 * a 248 + 4 * a 247 - 3 * a 246 + 3 * a 245 - 3 * a 244 + 3 * a 243 - 2 * a 242 + a 241 - a 240 + a 239 - a 238 := by
  rw [p18_a256, p18_a255, p18_a254, p18_a253, p18_a252, p18_a251, p18_a250, p18_a249, p18_a248, p18_a247, p18_a246, p18_a245, p18_a244, p18_a243, p18_a242, p18_a241, p18_a240, p18_a239, p18_a238]
  norm_num

theorem p18_r236 : a 257 = a 256 - a 255 + a 254 - 2 * a 253 + 3 * a 252 - 3 * a 251 + 3 * a 250 - 3 * a 249 + 4 * a 248 - 3 * a 247 + 3 * a 246 - 3 * a 245 + 3 * a 244 - 2 * a 243 + a 242 - a 241 + a 240 - a 239 := by
  rw [p18_a257, p18_a256, p18_a255, p18_a254, p18_a253, p18_a252, p18_a251, p18_a250, p18_a249, p18_a248, p18_a247, p18_a246, p18_a245, p18_a244, p18_a243, p18_a242, p18_a241, p18_a240, p18_a239]
  norm_num

theorem p18_r237 : a 258 = a 257 - a 256 + a 255 - 2 * a 254 + 3 * a 253 - 3 * a 252 + 3 * a 251 - 3 * a 250 + 4 * a 249 - 3 * a 248 + 3 * a 247 - 3 * a 246 + 3 * a 245 - 2 * a 244 + a 243 - a 242 + a 241 - a 240 := by
  rw [p18_a258, p18_a257, p18_a256, p18_a255, p18_a254, p18_a253, p18_a252, p18_a251, p18_a250, p18_a249, p18_a248, p18_a247, p18_a246, p18_a245, p18_a244, p18_a243, p18_a242, p18_a241, p18_a240]
  norm_num

theorem p18_r238 : a 259 = a 258 - a 257 + a 256 - 2 * a 255 + 3 * a 254 - 3 * a 253 + 3 * a 252 - 3 * a 251 + 4 * a 250 - 3 * a 249 + 3 * a 248 - 3 * a 247 + 3 * a 246 - 2 * a 245 + a 244 - a 243 + a 242 - a 241 := by
  rw [p18_a259, p18_a258, p18_a257, p18_a256, p18_a255, p18_a254, p18_a253, p18_a252, p18_a251, p18_a250, p18_a249, p18_a248, p18_a247, p18_a246, p18_a245, p18_a244, p18_a243, p18_a242, p18_a241]
  norm_num

theorem p18_r239 : a 260 = a 259 - a 258 + a 257 - 2 * a 256 + 3 * a 255 - 3 * a 254 + 3 * a 253 - 3 * a 252 + 4 * a 251 - 3 * a 250 + 3 * a 249 - 3 * a 248 + 3 * a 247 - 2 * a 246 + a 245 - a 244 + a 243 - a 242 := by
  rw [p18_a260, p18_a259, p18_a258, p18_a257, p18_a256, p18_a255, p18_a254, p18_a253, p18_a252, p18_a251, p18_a250, p18_a249, p18_a248, p18_a247, p18_a246, p18_a245, p18_a244, p18_a243, p18_a242]
  norm_num

theorem p18_r240 : a 261 = a 260 - a 259 + a 258 - 2 * a 257 + 3 * a 256 - 3 * a 255 + 3 * a 254 - 3 * a 253 + 4 * a 252 - 3 * a 251 + 3 * a 250 - 3 * a 249 + 3 * a 248 - 2 * a 247 + a 246 - a 245 + a 244 - a 243 := by
  rw [p18_a261, p18_a260, p18_a259, p18_a258, p18_a257, p18_a256, p18_a255, p18_a254, p18_a253, p18_a252, p18_a251, p18_a250, p18_a249, p18_a248, p18_a247, p18_a246, p18_a245, p18_a244, p18_a243]
  norm_num

theorem p18_r241 : a 262 = a 261 - a 260 + a 259 - 2 * a 258 + 3 * a 257 - 3 * a 256 + 3 * a 255 - 3 * a 254 + 4 * a 253 - 3 * a 252 + 3 * a 251 - 3 * a 250 + 3 * a 249 - 2 * a 248 + a 247 - a 246 + a 245 - a 244 := by
  rw [p18_a262, p18_a261, p18_a260, p18_a259, p18_a258, p18_a257, p18_a256, p18_a255, p18_a254, p18_a253, p18_a252, p18_a251, p18_a250, p18_a249, p18_a248, p18_a247, p18_a246, p18_a245, p18_a244]
  norm_num

theorem p18_r242 : a 263 = a 262 - a 261 + a 260 - 2 * a 259 + 3 * a 258 - 3 * a 257 + 3 * a 256 - 3 * a 255 + 4 * a 254 - 3 * a 253 + 3 * a 252 - 3 * a 251 + 3 * a 250 - 2 * a 249 + a 248 - a 247 + a 246 - a 245 := by
  rw [p18_a263, p18_a262, p18_a261, p18_a260, p18_a259, p18_a258, p18_a257, p18_a256, p18_a255, p18_a254, p18_a253, p18_a252, p18_a251, p18_a250, p18_a249, p18_a248, p18_a247, p18_a246, p18_a245]
  norm_num

theorem p18_r243 : a 264 = a 263 - a 262 + a 261 - 2 * a 260 + 3 * a 259 - 3 * a 258 + 3 * a 257 - 3 * a 256 + 4 * a 255 - 3 * a 254 + 3 * a 253 - 3 * a 252 + 3 * a 251 - 2 * a 250 + a 249 - a 248 + a 247 - a 246 := by
  rw [p18_a264, p18_a263, p18_a262, p18_a261, p18_a260, p18_a259, p18_a258, p18_a257, p18_a256, p18_a255, p18_a254, p18_a253, p18_a252, p18_a251, p18_a250, p18_a249, p18_a248, p18_a247, p18_a246]
  norm_num

theorem p18_r244 : a 265 = a 264 - a 263 + a 262 - 2 * a 261 + 3 * a 260 - 3 * a 259 + 3 * a 258 - 3 * a 257 + 4 * a 256 - 3 * a 255 + 3 * a 254 - 3 * a 253 + 3 * a 252 - 2 * a 251 + a 250 - a 249 + a 248 - a 247 := by
  rw [p18_a265, p18_a264, p18_a263, p18_a262, p18_a261, p18_a260, p18_a259, p18_a258, p18_a257, p18_a256, p18_a255, p18_a254, p18_a253, p18_a252, p18_a251, p18_a250, p18_a249, p18_a248, p18_a247]
  norm_num

theorem p18_r245 : a 266 = a 265 - a 264 + a 263 - 2 * a 262 + 3 * a 261 - 3 * a 260 + 3 * a 259 - 3 * a 258 + 4 * a 257 - 3 * a 256 + 3 * a 255 - 3 * a 254 + 3 * a 253 - 2 * a 252 + a 251 - a 250 + a 249 - a 248 := by
  rw [p18_a266, p18_a265, p18_a264, p18_a263, p18_a262, p18_a261, p18_a260, p18_a259, p18_a258, p18_a257, p18_a256, p18_a255, p18_a254, p18_a253, p18_a252, p18_a251, p18_a250, p18_a249, p18_a248]
  norm_num

theorem p18_r246 : a 267 = a 266 - a 265 + a 264 - 2 * a 263 + 3 * a 262 - 3 * a 261 + 3 * a 260 - 3 * a 259 + 4 * a 258 - 3 * a 257 + 3 * a 256 - 3 * a 255 + 3 * a 254 - 2 * a 253 + a 252 - a 251 + a 250 - a 249 := by
  rw [p18_a267, p18_a266, p18_a265, p18_a264, p18_a263, p18_a262, p18_a261, p18_a260, p18_a259, p18_a258, p18_a257, p18_a256, p18_a255, p18_a254, p18_a253, p18_a252, p18_a251, p18_a250, p18_a249]
  norm_num

theorem p18_r247 : a 268 = a 267 - a 266 + a 265 - 2 * a 264 + 3 * a 263 - 3 * a 262 + 3 * a 261 - 3 * a 260 + 4 * a 259 - 3 * a 258 + 3 * a 257 - 3 * a 256 + 3 * a 255 - 2 * a 254 + a 253 - a 252 + a 251 - a 250 := by
  rw [p18_a268, p18_a267, p18_a266, p18_a265, p18_a264, p18_a263, p18_a262, p18_a261, p18_a260, p18_a259, p18_a258, p18_a257, p18_a256, p18_a255, p18_a254, p18_a253, p18_a252, p18_a251, p18_a250]
  norm_num

theorem p18_r248 : a 269 = a 268 - a 267 + a 266 - 2 * a 265 + 3 * a 264 - 3 * a 263 + 3 * a 262 - 3 * a 261 + 4 * a 260 - 3 * a 259 + 3 * a 258 - 3 * a 257 + 3 * a 256 - 2 * a 255 + a 254 - a 253 + a 252 - a 251 := by
  rw [p18_a269, p18_a268, p18_a267, p18_a266, p18_a265, p18_a264, p18_a263, p18_a262, p18_a261, p18_a260, p18_a259, p18_a258, p18_a257, p18_a256, p18_a255, p18_a254, p18_a253, p18_a252, p18_a251]
  norm_num

theorem p18_r249 : a 270 = a 269 - a 268 + a 267 - 2 * a 266 + 3 * a 265 - 3 * a 264 + 3 * a 263 - 3 * a 262 + 4 * a 261 - 3 * a 260 + 3 * a 259 - 3 * a 258 + 3 * a 257 - 2 * a 256 + a 255 - a 254 + a 253 - a 252 := by
  rw [p18_a270, p18_a269, p18_a268, p18_a267, p18_a266, p18_a265, p18_a264, p18_a263, p18_a262, p18_a261, p18_a260, p18_a259, p18_a258, p18_a257, p18_a256, p18_a255, p18_a254, p18_a253, p18_a252]
  norm_num

theorem p18_r250 : a 271 = a 270 - a 269 + a 268 - 2 * a 267 + 3 * a 266 - 3 * a 265 + 3 * a 264 - 3 * a 263 + 4 * a 262 - 3 * a 261 + 3 * a 260 - 3 * a 259 + 3 * a 258 - 2 * a 257 + a 256 - a 255 + a 254 - a 253 := by
  rw [p18_a271, p18_a270, p18_a269, p18_a268, p18_a267, p18_a266, p18_a265, p18_a264, p18_a263, p18_a262, p18_a261, p18_a260, p18_a259, p18_a258, p18_a257, p18_a256, p18_a255, p18_a254, p18_a253]
  norm_num

theorem p18_r251 : a 272 = a 271 - a 270 + a 269 - 2 * a 268 + 3 * a 267 - 3 * a 266 + 3 * a 265 - 3 * a 264 + 4 * a 263 - 3 * a 262 + 3 * a 261 - 3 * a 260 + 3 * a 259 - 2 * a 258 + a 257 - a 256 + a 255 - a 254 := by
  rw [p18_a272, p18_a271, p18_a270, p18_a269, p18_a268, p18_a267, p18_a266, p18_a265, p18_a264, p18_a263, p18_a262, p18_a261, p18_a260, p18_a259, p18_a258, p18_a257, p18_a256, p18_a255, p18_a254]
  norm_num

theorem p18_r252 : a 273 = a 272 - a 271 + a 270 - 2 * a 269 + 3 * a 268 - 3 * a 267 + 3 * a 266 - 3 * a 265 + 4 * a 264 - 3 * a 263 + 3 * a 262 - 3 * a 261 + 3 * a 260 - 2 * a 259 + a 258 - a 257 + a 256 - a 255 := by
  rw [p18_a273, p18_a272, p18_a271, p18_a270, p18_a269, p18_a268, p18_a267, p18_a266, p18_a265, p18_a264, p18_a263, p18_a262, p18_a261, p18_a260, p18_a259, p18_a258, p18_a257, p18_a256, p18_a255]
  norm_num

theorem p18_r253 : a 274 = a 273 - a 272 + a 271 - 2 * a 270 + 3 * a 269 - 3 * a 268 + 3 * a 267 - 3 * a 266 + 4 * a 265 - 3 * a 264 + 3 * a 263 - 3 * a 262 + 3 * a 261 - 2 * a 260 + a 259 - a 258 + a 257 - a 256 := by
  rw [p18_a274, p18_a273, p18_a272, p18_a271, p18_a270, p18_a269, p18_a268, p18_a267, p18_a266, p18_a265, p18_a264, p18_a263, p18_a262, p18_a261, p18_a260, p18_a259, p18_a258, p18_a257, p18_a256]
  norm_num

theorem p18_r254 : a 275 = a 274 - a 273 + a 272 - 2 * a 271 + 3 * a 270 - 3 * a 269 + 3 * a 268 - 3 * a 267 + 4 * a 266 - 3 * a 265 + 3 * a 264 - 3 * a 263 + 3 * a 262 - 2 * a 261 + a 260 - a 259 + a 258 - a 257 := by
  rw [p18_a275, p18_a274, p18_a273, p18_a272, p18_a271, p18_a270, p18_a269, p18_a268, p18_a267, p18_a266, p18_a265, p18_a264, p18_a263, p18_a262, p18_a261, p18_a260, p18_a259, p18_a258, p18_a257]
  norm_num

theorem p18_r255 : a 276 = a 275 - a 274 + a 273 - 2 * a 272 + 3 * a 271 - 3 * a 270 + 3 * a 269 - 3 * a 268 + 4 * a 267 - 3 * a 266 + 3 * a 265 - 3 * a 264 + 3 * a 263 - 2 * a 262 + a 261 - a 260 + a 259 - a 258 := by
  rw [p18_a276, p18_a275, p18_a274, p18_a273, p18_a272, p18_a271, p18_a270, p18_a269, p18_a268, p18_a267, p18_a266, p18_a265, p18_a264, p18_a263, p18_a262, p18_a261, p18_a260, p18_a259, p18_a258]
  norm_num

theorem p18_r256 : a 277 = a 276 - a 275 + a 274 - 2 * a 273 + 3 * a 272 - 3 * a 271 + 3 * a 270 - 3 * a 269 + 4 * a 268 - 3 * a 267 + 3 * a 266 - 3 * a 265 + 3 * a 264 - 2 * a 263 + a 262 - a 261 + a 260 - a 259 := by
  rw [p18_a277, p18_a276, p18_a275, p18_a274, p18_a273, p18_a272, p18_a271, p18_a270, p18_a269, p18_a268, p18_a267, p18_a266, p18_a265, p18_a264, p18_a263, p18_a262, p18_a261, p18_a260, p18_a259]
  norm_num

theorem p18_r257 : a 278 = a 277 - a 276 + a 275 - 2 * a 274 + 3 * a 273 - 3 * a 272 + 3 * a 271 - 3 * a 270 + 4 * a 269 - 3 * a 268 + 3 * a 267 - 3 * a 266 + 3 * a 265 - 2 * a 264 + a 263 - a 262 + a 261 - a 260 := by
  rw [p18_a278, p18_a277, p18_a276, p18_a275, p18_a274, p18_a273, p18_a272, p18_a271, p18_a270, p18_a269, p18_a268, p18_a267, p18_a266, p18_a265, p18_a264, p18_a263, p18_a262, p18_a261, p18_a260]
  norm_num

theorem p18_r258 : a 279 = a 278 - a 277 + a 276 - 2 * a 275 + 3 * a 274 - 3 * a 273 + 3 * a 272 - 3 * a 271 + 4 * a 270 - 3 * a 269 + 3 * a 268 - 3 * a 267 + 3 * a 266 - 2 * a 265 + a 264 - a 263 + a 262 - a 261 := by
  rw [p18_a279, p18_a278, p18_a277, p18_a276, p18_a275, p18_a274, p18_a273, p18_a272, p18_a271, p18_a270, p18_a269, p18_a268, p18_a267, p18_a266, p18_a265, p18_a264, p18_a263, p18_a262, p18_a261]
  norm_num

theorem p18_r259 : a 280 = a 279 - a 278 + a 277 - 2 * a 276 + 3 * a 275 - 3 * a 274 + 3 * a 273 - 3 * a 272 + 4 * a 271 - 3 * a 270 + 3 * a 269 - 3 * a 268 + 3 * a 267 - 2 * a 266 + a 265 - a 264 + a 263 - a 262 := by
  rw [p18_a280, p18_a279, p18_a278, p18_a277, p18_a276, p18_a275, p18_a274, p18_a273, p18_a272, p18_a271, p18_a270, p18_a269, p18_a268, p18_a267, p18_a266, p18_a265, p18_a264, p18_a263, p18_a262]
  norm_num

theorem p18_r260 : a 281 = a 280 - a 279 + a 278 - 2 * a 277 + 3 * a 276 - 3 * a 275 + 3 * a 274 - 3 * a 273 + 4 * a 272 - 3 * a 271 + 3 * a 270 - 3 * a 269 + 3 * a 268 - 2 * a 267 + a 266 - a 265 + a 264 - a 263 := by
  rw [p18_a281, p18_a280, p18_a279, p18_a278, p18_a277, p18_a276, p18_a275, p18_a274, p18_a273, p18_a272, p18_a271, p18_a270, p18_a269, p18_a268, p18_a267, p18_a266, p18_a265, p18_a264, p18_a263]
  norm_num

theorem p18_r261 : a 282 = a 281 - a 280 + a 279 - 2 * a 278 + 3 * a 277 - 3 * a 276 + 3 * a 275 - 3 * a 274 + 4 * a 273 - 3 * a 272 + 3 * a 271 - 3 * a 270 + 3 * a 269 - 2 * a 268 + a 267 - a 266 + a 265 - a 264 := by
  rw [p18_a282, p18_a281, p18_a280, p18_a279, p18_a278, p18_a277, p18_a276, p18_a275, p18_a274, p18_a273, p18_a272, p18_a271, p18_a270, p18_a269, p18_a268, p18_a267, p18_a266, p18_a265, p18_a264]
  norm_num

theorem p18_r262 : a 283 = a 282 - a 281 + a 280 - 2 * a 279 + 3 * a 278 - 3 * a 277 + 3 * a 276 - 3 * a 275 + 4 * a 274 - 3 * a 273 + 3 * a 272 - 3 * a 271 + 3 * a 270 - 2 * a 269 + a 268 - a 267 + a 266 - a 265 := by
  rw [p18_a283, p18_a282, p18_a281, p18_a280, p18_a279, p18_a278, p18_a277, p18_a276, p18_a275, p18_a274, p18_a273, p18_a272, p18_a271, p18_a270, p18_a269, p18_a268, p18_a267, p18_a266, p18_a265]
  norm_num

theorem p18_r263 : a 284 = a 283 - a 282 + a 281 - 2 * a 280 + 3 * a 279 - 3 * a 278 + 3 * a 277 - 3 * a 276 + 4 * a 275 - 3 * a 274 + 3 * a 273 - 3 * a 272 + 3 * a 271 - 2 * a 270 + a 269 - a 268 + a 267 - a 266 := by
  rw [p18_a284, p18_a283, p18_a282, p18_a281, p18_a280, p18_a279, p18_a278, p18_a277, p18_a276, p18_a275, p18_a274, p18_a273, p18_a272, p18_a271, p18_a270, p18_a269, p18_a268, p18_a267, p18_a266]
  norm_num

theorem p18_r264 : a 285 = a 284 - a 283 + a 282 - 2 * a 281 + 3 * a 280 - 3 * a 279 + 3 * a 278 - 3 * a 277 + 4 * a 276 - 3 * a 275 + 3 * a 274 - 3 * a 273 + 3 * a 272 - 2 * a 271 + a 270 - a 269 + a 268 - a 267 := by
  rw [p18_a285, p18_a284, p18_a283, p18_a282, p18_a281, p18_a280, p18_a279, p18_a278, p18_a277, p18_a276, p18_a275, p18_a274, p18_a273, p18_a272, p18_a271, p18_a270, p18_a269, p18_a268, p18_a267]
  norm_num

theorem p18_r265 : a 286 = a 285 - a 284 + a 283 - 2 * a 282 + 3 * a 281 - 3 * a 280 + 3 * a 279 - 3 * a 278 + 4 * a 277 - 3 * a 276 + 3 * a 275 - 3 * a 274 + 3 * a 273 - 2 * a 272 + a 271 - a 270 + a 269 - a 268 := by
  rw [p18_a286, p18_a285, p18_a284, p18_a283, p18_a282, p18_a281, p18_a280, p18_a279, p18_a278, p18_a277, p18_a276, p18_a275, p18_a274, p18_a273, p18_a272, p18_a271, p18_a270, p18_a269, p18_a268]
  norm_num

theorem p18_r266 : a 287 = a 286 - a 285 + a 284 - 2 * a 283 + 3 * a 282 - 3 * a 281 + 3 * a 280 - 3 * a 279 + 4 * a 278 - 3 * a 277 + 3 * a 276 - 3 * a 275 + 3 * a 274 - 2 * a 273 + a 272 - a 271 + a 270 - a 269 := by
  rw [p18_a287, p18_a286, p18_a285, p18_a284, p18_a283, p18_a282, p18_a281, p18_a280, p18_a279, p18_a278, p18_a277, p18_a276, p18_a275, p18_a274, p18_a273, p18_a272, p18_a271, p18_a270, p18_a269]
  norm_num

theorem p18_r267 : a 288 = a 287 - a 286 + a 285 - 2 * a 284 + 3 * a 283 - 3 * a 282 + 3 * a 281 - 3 * a 280 + 4 * a 279 - 3 * a 278 + 3 * a 277 - 3 * a 276 + 3 * a 275 - 2 * a 274 + a 273 - a 272 + a 271 - a 270 := by
  rw [p18_a288, p18_a287, p18_a286, p18_a285, p18_a284, p18_a283, p18_a282, p18_a281, p18_a280, p18_a279, p18_a278, p18_a277, p18_a276, p18_a275, p18_a274, p18_a273, p18_a272, p18_a271, p18_a270]
  norm_num

theorem p18_r268 : a 289 = a 288 - a 287 + a 286 - 2 * a 285 + 3 * a 284 - 3 * a 283 + 3 * a 282 - 3 * a 281 + 4 * a 280 - 3 * a 279 + 3 * a 278 - 3 * a 277 + 3 * a 276 - 2 * a 275 + a 274 - a 273 + a 272 - a 271 := by
  rw [p18_a289, p18_a288, p18_a287, p18_a286, p18_a285, p18_a284, p18_a283, p18_a282, p18_a281, p18_a280, p18_a279, p18_a278, p18_a277, p18_a276, p18_a275, p18_a274, p18_a273, p18_a272, p18_a271]
  norm_num

theorem p18_r269 : a 290 = a 289 - a 288 + a 287 - 2 * a 286 + 3 * a 285 - 3 * a 284 + 3 * a 283 - 3 * a 282 + 4 * a 281 - 3 * a 280 + 3 * a 279 - 3 * a 278 + 3 * a 277 - 2 * a 276 + a 275 - a 274 + a 273 - a 272 := by
  rw [p18_a290, p18_a289, p18_a288, p18_a287, p18_a286, p18_a285, p18_a284, p18_a283, p18_a282, p18_a281, p18_a280, p18_a279, p18_a278, p18_a277, p18_a276, p18_a275, p18_a274, p18_a273, p18_a272]
  norm_num

theorem p18_r270 : a 291 = a 290 - a 289 + a 288 - 2 * a 287 + 3 * a 286 - 3 * a 285 + 3 * a 284 - 3 * a 283 + 4 * a 282 - 3 * a 281 + 3 * a 280 - 3 * a 279 + 3 * a 278 - 2 * a 277 + a 276 - a 275 + a 274 - a 273 := by
  rw [p18_a291, p18_a290, p18_a289, p18_a288, p18_a287, p18_a286, p18_a285, p18_a284, p18_a283, p18_a282, p18_a281, p18_a280, p18_a279, p18_a278, p18_a277, p18_a276, p18_a275, p18_a274, p18_a273]
  norm_num

theorem p18_r271 : a 292 = a 291 - a 290 + a 289 - 2 * a 288 + 3 * a 287 - 3 * a 286 + 3 * a 285 - 3 * a 284 + 4 * a 283 - 3 * a 282 + 3 * a 281 - 3 * a 280 + 3 * a 279 - 2 * a 278 + a 277 - a 276 + a 275 - a 274 := by
  rw [p18_a292, p18_a291, p18_a290, p18_a289, p18_a288, p18_a287, p18_a286, p18_a285, p18_a284, p18_a283, p18_a282, p18_a281, p18_a280, p18_a279, p18_a278, p18_a277, p18_a276, p18_a275, p18_a274]
  norm_num

theorem p18_r272 : a 293 = a 292 - a 291 + a 290 - 2 * a 289 + 3 * a 288 - 3 * a 287 + 3 * a 286 - 3 * a 285 + 4 * a 284 - 3 * a 283 + 3 * a 282 - 3 * a 281 + 3 * a 280 - 2 * a 279 + a 278 - a 277 + a 276 - a 275 := by
  rw [p18_a293, p18_a292, p18_a291, p18_a290, p18_a289, p18_a288, p18_a287, p18_a286, p18_a285, p18_a284, p18_a283, p18_a282, p18_a281, p18_a280, p18_a279, p18_a278, p18_a277, p18_a276, p18_a275]
  norm_num

theorem p18_base_0 (m : ℕ) (h1 : 0 ≤ m) (h2 : m < 40) : a (m + 21) = a (m + 20) - a (m + 19) + a (m + 18) - 2 * a (m + 17) + 3 * a (m + 16) - 3 * a (m + 15) + 3 * a (m + 14) - 3 * a (m + 13) + 4 * a (m + 12) - 3 * a (m + 11) + 3 * a (m + 10) - 3 * a (m + 9) + 3 * a (m + 8) - 2 * a (m + 7) + a (m + 6) - a (m + 5) + a (m + 4) - a (m + 3) := by
  interval_cases m
  · exact p18_r0
  · exact p18_r1
  · exact p18_r2
  · exact p18_r3
  · exact p18_r4
  · exact p18_r5
  · exact p18_r6
  · exact p18_r7
  · exact p18_r8
  · exact p18_r9
  · exact p18_r10
  · exact p18_r11
  · exact p18_r12
  · exact p18_r13
  · exact p18_r14
  · exact p18_r15
  · exact p18_r16
  · exact p18_r17
  · exact p18_r18
  · exact p18_r19
  · exact p18_r20
  · exact p18_r21
  · exact p18_r22
  · exact p18_r23
  · exact p18_r24
  · exact p18_r25
  · exact p18_r26
  · exact p18_r27
  · exact p18_r28
  · exact p18_r29
  · exact p18_r30
  · exact p18_r31
  · exact p18_r32
  · exact p18_r33
  · exact p18_r34
  · exact p18_r35
  · exact p18_r36
  · exact p18_r37
  · exact p18_r38
  · exact p18_r39

theorem p18_base_1 (m : ℕ) (h1 : 40 ≤ m) (h2 : m < 80) : a (m + 21) = a (m + 20) - a (m + 19) + a (m + 18) - 2 * a (m + 17) + 3 * a (m + 16) - 3 * a (m + 15) + 3 * a (m + 14) - 3 * a (m + 13) + 4 * a (m + 12) - 3 * a (m + 11) + 3 * a (m + 10) - 3 * a (m + 9) + 3 * a (m + 8) - 2 * a (m + 7) + a (m + 6) - a (m + 5) + a (m + 4) - a (m + 3) := by
  interval_cases m
  · exact p18_r40
  · exact p18_r41
  · exact p18_r42
  · exact p18_r43
  · exact p18_r44
  · exact p18_r45
  · exact p18_r46
  · exact p18_r47
  · exact p18_r48
  · exact p18_r49
  · exact p18_r50
  · exact p18_r51
  · exact p18_r52
  · exact p18_r53
  · exact p18_r54
  · exact p18_r55
  · exact p18_r56
  · exact p18_r57
  · exact p18_r58
  · exact p18_r59
  · exact p18_r60
  · exact p18_r61
  · exact p18_r62
  · exact p18_r63
  · exact p18_r64
  · exact p18_r65
  · exact p18_r66
  · exact p18_r67
  · exact p18_r68
  · exact p18_r69
  · exact p18_r70
  · exact p18_r71
  · exact p18_r72
  · exact p18_r73
  · exact p18_r74
  · exact p18_r75
  · exact p18_r76
  · exact p18_r77
  · exact p18_r78
  · exact p18_r79

theorem p18_base_2 (m : ℕ) (h1 : 80 ≤ m) (h2 : m < 120) : a (m + 21) = a (m + 20) - a (m + 19) + a (m + 18) - 2 * a (m + 17) + 3 * a (m + 16) - 3 * a (m + 15) + 3 * a (m + 14) - 3 * a (m + 13) + 4 * a (m + 12) - 3 * a (m + 11) + 3 * a (m + 10) - 3 * a (m + 9) + 3 * a (m + 8) - 2 * a (m + 7) + a (m + 6) - a (m + 5) + a (m + 4) - a (m + 3) := by
  interval_cases m
  · exact p18_r80
  · exact p18_r81
  · exact p18_r82
  · exact p18_r83
  · exact p18_r84
  · exact p18_r85
  · exact p18_r86
  · exact p18_r87
  · exact p18_r88
  · exact p18_r89
  · exact p18_r90
  · exact p18_r91
  · exact p18_r92
  · exact p18_r93
  · exact p18_r94
  · exact p18_r95
  · exact p18_r96
  · exact p18_r97
  · exact p18_r98
  · exact p18_r99
  · exact p18_r100
  · exact p18_r101
  · exact p18_r102
  · exact p18_r103
  · exact p18_r104
  · exact p18_r105
  · exact p18_r106
  · exact p18_r107
  · exact p18_r108
  · exact p18_r109
  · exact p18_r110
  · exact p18_r111
  · exact p18_r112
  · exact p18_r113
  · exact p18_r114
  · exact p18_r115
  · exact p18_r116
  · exact p18_r117
  · exact p18_r118
  · exact p18_r119

theorem p18_base_3 (m : ℕ) (h1 : 120 ≤ m) (h2 : m < 160) : a (m + 21) = a (m + 20) - a (m + 19) + a (m + 18) - 2 * a (m + 17) + 3 * a (m + 16) - 3 * a (m + 15) + 3 * a (m + 14) - 3 * a (m + 13) + 4 * a (m + 12) - 3 * a (m + 11) + 3 * a (m + 10) - 3 * a (m + 9) + 3 * a (m + 8) - 2 * a (m + 7) + a (m + 6) - a (m + 5) + a (m + 4) - a (m + 3) := by
  interval_cases m
  · exact p18_r120
  · exact p18_r121
  · exact p18_r122
  · exact p18_r123
  · exact p18_r124
  · exact p18_r125
  · exact p18_r126
  · exact p18_r127
  · exact p18_r128
  · exact p18_r129
  · exact p18_r130
  · exact p18_r131
  · exact p18_r132
  · exact p18_r133
  · exact p18_r134
  · exact p18_r135
  · exact p18_r136
  · exact p18_r137
  · exact p18_r138
  · exact p18_r139
  · exact p18_r140
  · exact p18_r141
  · exact p18_r142
  · exact p18_r143
  · exact p18_r144
  · exact p18_r145
  · exact p18_r146
  · exact p18_r147
  · exact p18_r148
  · exact p18_r149
  · exact p18_r150
  · exact p18_r151
  · exact p18_r152
  · exact p18_r153
  · exact p18_r154
  · exact p18_r155
  · exact p18_r156
  · exact p18_r157
  · exact p18_r158
  · exact p18_r159

theorem p18_base_4 (m : ℕ) (h1 : 160 ≤ m) (h2 : m < 200) : a (m + 21) = a (m + 20) - a (m + 19) + a (m + 18) - 2 * a (m + 17) + 3 * a (m + 16) - 3 * a (m + 15) + 3 * a (m + 14) - 3 * a (m + 13) + 4 * a (m + 12) - 3 * a (m + 11) + 3 * a (m + 10) - 3 * a (m + 9) + 3 * a (m + 8) - 2 * a (m + 7) + a (m + 6) - a (m + 5) + a (m + 4) - a (m + 3) := by
  interval_cases m
  · exact p18_r160
  · exact p18_r161
  · exact p18_r162
  · exact p18_r163
  · exact p18_r164
  · exact p18_r165
  · exact p18_r166
  · exact p18_r167
  · exact p18_r168
  · exact p18_r169
  · exact p18_r170
  · exact p18_r171
  · exact p18_r172
  · exact p18_r173
  · exact p18_r174
  · exact p18_r175
  · exact p18_r176
  · exact p18_r177
  · exact p18_r178
  · exact p18_r179
  · exact p18_r180
  · exact p18_r181
  · exact p18_r182
  · exact p18_r183
  · exact p18_r184
  · exact p18_r185
  · exact p18_r186
  · exact p18_r187
  · exact p18_r188
  · exact p18_r189
  · exact p18_r190
  · exact p18_r191
  · exact p18_r192
  · exact p18_r193
  · exact p18_r194
  · exact p18_r195
  · exact p18_r196
  · exact p18_r197
  · exact p18_r198
  · exact p18_r199

theorem p18_base_5 (m : ℕ) (h1 : 200 ≤ m) (h2 : m < 240) : a (m + 21) = a (m + 20) - a (m + 19) + a (m + 18) - 2 * a (m + 17) + 3 * a (m + 16) - 3 * a (m + 15) + 3 * a (m + 14) - 3 * a (m + 13) + 4 * a (m + 12) - 3 * a (m + 11) + 3 * a (m + 10) - 3 * a (m + 9) + 3 * a (m + 8) - 2 * a (m + 7) + a (m + 6) - a (m + 5) + a (m + 4) - a (m + 3) := by
  interval_cases m
  · exact p18_r200
  · exact p18_r201
  · exact p18_r202
  · exact p18_r203
  · exact p18_r204
  · exact p18_r205
  · exact p18_r206
  · exact p18_r207
  · exact p18_r208
  · exact p18_r209
  · exact p18_r210
  · exact p18_r211
  · exact p18_r212
  · exact p18_r213
  · exact p18_r214
  · exact p18_r215
  · exact p18_r216
  · exact p18_r217
  · exact p18_r218
  · exact p18_r219
  · exact p18_r220
  · exact p18_r221
  · exact p18_r222
  · exact p18_r223
  · exact p18_r224
  · exact p18_r225
  · exact p18_r226
  · exact p18_r227
  · exact p18_r228
  · exact p18_r229
  · exact p18_r230
  · exact p18_r231
  · exact p18_r232
  · exact p18_r233
  · exact p18_r234
  · exact p18_r235
  · exact p18_r236
  · exact p18_r237
  · exact p18_r238
  · exact p18_r239

theorem p18_base_6 (m : ℕ) (h1 : 240 ≤ m) (h2 : m < 273) : a (m + 21) = a (m + 20) - a (m + 19) + a (m + 18) - 2 * a (m + 17) + 3 * a (m + 16) - 3 * a (m + 15) + 3 * a (m + 14) - 3 * a (m + 13) + 4 * a (m + 12) - 3 * a (m + 11) + 3 * a (m + 10) - 3 * a (m + 9) + 3 * a (m + 8) - 2 * a (m + 7) + a (m + 6) - a (m + 5) + a (m + 4) - a (m + 3) := by
  interval_cases m
  · exact p18_r240
  · exact p18_r241
  · exact p18_r242
  · exact p18_r243
  · exact p18_r244
  · exact p18_r245
  · exact p18_r246
  · exact p18_r247
  · exact p18_r248
  · exact p18_r249
  · exact p18_r250
  · exact p18_r251
  · exact p18_r252
  · exact p18_r253
  · exact p18_r254
  · exact p18_r255
  · exact p18_r256
  · exact p18_r257
  · exact p18_r258
  · exact p18_r259
  · exact p18_r260
  · exact p18_r261
  · exact p18_r262
  · exact p18_r263
  · exact p18_r264
  · exact p18_r265
  · exact p18_r266
  · exact p18_r267
  · exact p18_r268
  · exact p18_r269
  · exact p18_r270
  · exact p18_r271
  · exact p18_r272

theorem p18_base (m : ℕ) (h : m < 273) : a (m + 21) = a (m + 20) - a (m + 19) + a (m + 18) - 2 * a (m + 17) + 3 * a (m + 16) - 3 * a (m + 15) + 3 * a (m + 14) - 3 * a (m + 13) + 4 * a (m + 12) - 3 * a (m + 11) + 3 * a (m + 10) - 3 * a (m + 9) + 3 * a (m + 8) - 2 * a (m + 7) + a (m + 6) - a (m + 5) + a (m + 4) - a (m + 3) := by
  by_cases c0 : m < 40
  · exact p18_base_0 m (by omega) c0
  by_cases c1 : m < 80
  · exact p18_base_1 m (by omega) c1
  by_cases c2 : m < 120
  · exact p18_base_2 m (by omega) c2
  by_cases c3 : m < 160
  · exact p18_base_3 m (by omega) c3
  by_cases c4 : m < 200
  · exact p18_base_4 m (by omega) c4
  by_cases c5 : m < 240
  · exact p18_base_5 m (by omega) c5
  by_cases c6 : m < 273
  · exact p18_base_6 m (by omega) c6
  omega

theorem p18_aQ (j : ℕ) (hj : 35 ≤ j) : 2 * a (j + 1) = p18Q ((j : ℤ) + 1) - p18Q (j : ℤ) := by
  have h1 := p18_cardQ (j + 1) (by omega)
  have h0 := p18_cardQ j hj
  rw [p18_a_succ]
  push_cast at h1
  linarith

theorem p18_ddA (i : ℕ) (hi : 36 ≤ i) : a (i + 240) = 2 * a (i + 120) - a i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have b0 : 35 ≤ j := by omega
  have b1 : 35 ≤ j + 120 := by omega
  have b2 : 35 ≤ j + 240 := by omega
  have e1 : ((j + 120 : ℕ) : ℤ) + 1 = (j : ℤ) + 1 + 120 := by omega
  have e2 : ((j + 120 : ℕ) : ℤ) = (j : ℤ) + 120 := by omega
  have e3 : ((j + 240 : ℕ) : ℤ) + 1 = (j : ℤ) + 1 + 120 + 120 := by omega
  have e4 : ((j + 240 : ℕ) : ℤ) = (j : ℤ) + 120 + 120 := by omega
  have e5 : j + 1 + 240 = j + 240 + 1 := by ring
  have e6 : j + 1 + 120 = j + 120 + 1 := by ring
  have a0 := p18_aQ j b0
  have a1 := p18_aQ (j + 120) b1
  have a2 := p18_aQ (j + 240) b2
  have d0 := p18_dd (j : ℤ)
  have d1 := p18_dd ((j : ℤ) + 1)
  rw [e1, e2] at a1
  rw [e3, e4] at a2
  rw [e5, e6]
  linarith

theorem p18_rec (m : ℕ) : a (m + 21) = a (m + 20) - a (m + 19) + a (m + 18) - 2 * a (m + 17) + 3 * a (m + 16) - 3 * a (m + 15) + 3 * a (m + 14) - 3 * a (m + 13) + 4 * a (m + 12) - 3 * a (m + 11) + 3 * a (m + 10) - 3 * a (m + 9) + 3 * a (m + 8) - 2 * a (m + 7) + a (m + 6) - a (m + 5) + a (m + 4) - a (m + 3) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h : m < 273
    · exact p18_base m h
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 240 := ⟨m - 240, by omega⟩
      have hk : 33 ≤ k := by omega
      have l1 : k + 120 < k + 240 := by omega
      have l0 : k < k + 240 := by omega
      have e3 : k + 240 + 3 = k + 3 + 240 := by ring
      have f3 : k + 120 + 3 = k + 3 + 120 := by ring
      have e4 : k + 240 + 4 = k + 4 + 240 := by ring
      have f4 : k + 120 + 4 = k + 4 + 120 := by ring
      have e5 : k + 240 + 5 = k + 5 + 240 := by ring
      have f5 : k + 120 + 5 = k + 5 + 120 := by ring
      have e6 : k + 240 + 6 = k + 6 + 240 := by ring
      have f6 : k + 120 + 6 = k + 6 + 120 := by ring
      have e7 : k + 240 + 7 = k + 7 + 240 := by ring
      have f7 : k + 120 + 7 = k + 7 + 120 := by ring
      have e8 : k + 240 + 8 = k + 8 + 240 := by ring
      have f8 : k + 120 + 8 = k + 8 + 120 := by ring
      have e9 : k + 240 + 9 = k + 9 + 240 := by ring
      have f9 : k + 120 + 9 = k + 9 + 120 := by ring
      have e10 : k + 240 + 10 = k + 10 + 240 := by ring
      have f10 : k + 120 + 10 = k + 10 + 120 := by ring
      have e11 : k + 240 + 11 = k + 11 + 240 := by ring
      have f11 : k + 120 + 11 = k + 11 + 120 := by ring
      have e12 : k + 240 + 12 = k + 12 + 240 := by ring
      have f12 : k + 120 + 12 = k + 12 + 120 := by ring
      have e13 : k + 240 + 13 = k + 13 + 240 := by ring
      have f13 : k + 120 + 13 = k + 13 + 120 := by ring
      have e14 : k + 240 + 14 = k + 14 + 240 := by ring
      have f14 : k + 120 + 14 = k + 14 + 120 := by ring
      have e15 : k + 240 + 15 = k + 15 + 240 := by ring
      have f15 : k + 120 + 15 = k + 15 + 120 := by ring
      have e16 : k + 240 + 16 = k + 16 + 240 := by ring
      have f16 : k + 120 + 16 = k + 16 + 120 := by ring
      have e17 : k + 240 + 17 = k + 17 + 240 := by ring
      have f17 : k + 120 + 17 = k + 17 + 120 := by ring
      have e18 : k + 240 + 18 = k + 18 + 240 := by ring
      have f18 : k + 120 + 18 = k + 18 + 120 := by ring
      have e19 : k + 240 + 19 = k + 19 + 240 := by ring
      have f19 : k + 120 + 19 = k + 19 + 120 := by ring
      have e20 : k + 240 + 20 = k + 20 + 240 := by ring
      have f20 : k + 120 + 20 = k + 20 + 120 := by ring
      have e21 : k + 240 + 21 = k + 21 + 240 := by ring
      have f21 : k + 120 + 21 = k + 21 + 120 := by ring
      have b3 : 36 ≤ k + 3 := Nat.le_trans (by norm_num : 36 ≤ 33 + 3) (Nat.add_le_add_right hk 3)
      have b4 : 36 ≤ k + 4 := Nat.le_trans (by norm_num : 36 ≤ 33 + 4) (Nat.add_le_add_right hk 4)
      have b5 : 36 ≤ k + 5 := Nat.le_trans (by norm_num : 36 ≤ 33 + 5) (Nat.add_le_add_right hk 5)
      have b6 : 36 ≤ k + 6 := Nat.le_trans (by norm_num : 36 ≤ 33 + 6) (Nat.add_le_add_right hk 6)
      have b7 : 36 ≤ k + 7 := Nat.le_trans (by norm_num : 36 ≤ 33 + 7) (Nat.add_le_add_right hk 7)
      have b8 : 36 ≤ k + 8 := Nat.le_trans (by norm_num : 36 ≤ 33 + 8) (Nat.add_le_add_right hk 8)
      have b9 : 36 ≤ k + 9 := Nat.le_trans (by norm_num : 36 ≤ 33 + 9) (Nat.add_le_add_right hk 9)
      have b10 : 36 ≤ k + 10 := Nat.le_trans (by norm_num : 36 ≤ 33 + 10) (Nat.add_le_add_right hk 10)
      have b11 : 36 ≤ k + 11 := Nat.le_trans (by norm_num : 36 ≤ 33 + 11) (Nat.add_le_add_right hk 11)
      have b12 : 36 ≤ k + 12 := Nat.le_trans (by norm_num : 36 ≤ 33 + 12) (Nat.add_le_add_right hk 12)
      have b13 : 36 ≤ k + 13 := Nat.le_trans (by norm_num : 36 ≤ 33 + 13) (Nat.add_le_add_right hk 13)
      have b14 : 36 ≤ k + 14 := Nat.le_trans (by norm_num : 36 ≤ 33 + 14) (Nat.add_le_add_right hk 14)
      have b15 : 36 ≤ k + 15 := Nat.le_trans (by norm_num : 36 ≤ 33 + 15) (Nat.add_le_add_right hk 15)
      have b16 : 36 ≤ k + 16 := Nat.le_trans (by norm_num : 36 ≤ 33 + 16) (Nat.add_le_add_right hk 16)
      have b17 : 36 ≤ k + 17 := Nat.le_trans (by norm_num : 36 ≤ 33 + 17) (Nat.add_le_add_right hk 17)
      have b18 : 36 ≤ k + 18 := Nat.le_trans (by norm_num : 36 ≤ 33 + 18) (Nat.add_le_add_right hk 18)
      have b19 : 36 ≤ k + 19 := Nat.le_trans (by norm_num : 36 ≤ 33 + 19) (Nat.add_le_add_right hk 19)
      have b20 : 36 ≤ k + 20 := Nat.le_trans (by norm_num : 36 ≤ 33 + 20) (Nat.add_le_add_right hk 20)
      have b21 : 36 ≤ k + 21 := Nat.le_trans (by norm_num : 36 ≤ 33 + 21) (Nat.add_le_add_right hk 21)
      have h1 := ih (k + 120) l1
      have h0 := ih k l0
      have d3 := p18_ddA (k + 3) b3
      have d4 := p18_ddA (k + 4) b4
      have d5 := p18_ddA (k + 5) b5
      have d6 := p18_ddA (k + 6) b6
      have d7 := p18_ddA (k + 7) b7
      have d8 := p18_ddA (k + 8) b8
      have d9 := p18_ddA (k + 9) b9
      have d10 := p18_ddA (k + 10) b10
      have d11 := p18_ddA (k + 11) b11
      have d12 := p18_ddA (k + 12) b12
      have d13 := p18_ddA (k + 13) b13
      have d14 := p18_ddA (k + 14) b14
      have d15 := p18_ddA (k + 15) b15
      have d16 := p18_ddA (k + 16) b16
      have d17 := p18_ddA (k + 17) b17
      have d18 := p18_ddA (k + 18) b18
      have d19 := p18_ddA (k + 19) b19
      have d20 := p18_ddA (k + 20) b20
      have d21 := p18_ddA (k + 21) b21
      rw [e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21]
      rw [f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21] at h1
      linarith

theorem p18_gf_small (n : ℕ) (h : n < 21) : lag n 0 - lag n 1 + lag n 2 - lag n 3 +
      2 * lag n 4 - 3 * lag n 5 + 3 * lag n 6 - 3 * lag n 7 +
      3 * lag n 8 - 4 * lag n 9 + 3 * lag n 10 - 3 * lag n 11 +
      3 * lag n 12 - 3 * lag n 13 + 2 * lag n 14 - lag n 15 +
      lag n 16 - lag n 17 + lag n 18 = numerator n := by
  interval_cases n <;> simp [lag, numerator, p18_a0, p18_a1, p18_a2, p18_a3, p18_a4, p18_a5, p18_a6, p18_a7, p18_a8, p18_a9, p18_a10, p18_a11, p18_a12, p18_a13, p18_a14, p18_a15, p18_a16, p18_a17, p18_a18, p18_a19, p18_a20]

theorem p18_lag (m d : ℕ) (hd : d ≤ 18) : lag (m + 21) d = a (m + 21 - d) := by
  unfold lag
  rw [if_pos (by omega)]

theorem p18_num (m : ℕ) : numerator (m + 21) = 0 := by
  simp [numerator]

theorem p18_sub0 (m : ℕ) : m + 21 - 0 = m + 21 := by omega

theorem p18_sub1 (m : ℕ) : m + 21 - 1 = m + 20 := by omega

theorem p18_sub2 (m : ℕ) : m + 21 - 2 = m + 19 := by omega

theorem p18_sub3 (m : ℕ) : m + 21 - 3 = m + 18 := by omega

theorem p18_sub4 (m : ℕ) : m + 21 - 4 = m + 17 := by omega

theorem p18_sub5 (m : ℕ) : m + 21 - 5 = m + 16 := by omega

theorem p18_sub6 (m : ℕ) : m + 21 - 6 = m + 15 := by omega

theorem p18_sub7 (m : ℕ) : m + 21 - 7 = m + 14 := by omega

theorem p18_sub8 (m : ℕ) : m + 21 - 8 = m + 13 := by omega

theorem p18_sub9 (m : ℕ) : m + 21 - 9 = m + 12 := by omega

theorem p18_sub10 (m : ℕ) : m + 21 - 10 = m + 11 := by omega

theorem p18_sub11 (m : ℕ) : m + 21 - 11 = m + 10 := by omega

theorem p18_sub12 (m : ℕ) : m + 21 - 12 = m + 9 := by omega

theorem p18_sub13 (m : ℕ) : m + 21 - 13 = m + 8 := by omega

theorem p18_sub14 (m : ℕ) : m + 21 - 14 = m + 7 := by omega

theorem p18_sub15 (m : ℕ) : m + 21 - 15 = m + 6 := by omega

theorem p18_sub16 (m : ℕ) : m + 21 - 16 = m + 5 := by omega

theorem p18_sub17 (m : ℕ) : m + 21 - 17 = m + 4 := by omega

theorem p18_sub18 (m : ℕ) : m + 21 - 18 = m + 3 := by omega

theorem p18_gf_big (m : ℕ) : lag (m + 21) 0 - lag (m + 21) 1 + lag (m + 21) 2 - lag (m + 21) 3 +
      2 * lag (m + 21) 4 - 3 * lag (m + 21) 5 + 3 * lag (m + 21) 6 - 3 * lag (m + 21) 7 +
      3 * lag (m + 21) 8 - 4 * lag (m + 21) 9 + 3 * lag (m + 21) 10 - 3 * lag (m + 21) 11 +
      3 * lag (m + 21) 12 - 3 * lag (m + 21) 13 + 2 * lag (m + 21) 14 - lag (m + 21) 15 +
      lag (m + 21) 16 - lag (m + 21) 17 + lag (m + 21) 18 = numerator (m + 21) := by
  have hr := p18_rec m
  rw [p18_lag m 0 (by norm_num), p18_lag m 1 (by norm_num), p18_lag m 2 (by norm_num), p18_lag m 3 (by norm_num), p18_lag m 4 (by norm_num), p18_lag m 5 (by norm_num), p18_lag m 6 (by norm_num), p18_lag m 7 (by norm_num), p18_lag m 8 (by norm_num), p18_lag m 9 (by norm_num), p18_lag m 10 (by norm_num), p18_lag m 11 (by norm_num), p18_lag m 12 (by norm_num), p18_lag m 13 (by norm_num), p18_lag m 14 (by norm_num), p18_lag m 15 (by norm_num), p18_lag m 16 (by norm_num), p18_lag m 17 (by norm_num), p18_lag m 18 (by norm_num), p18_num, p18_sub0 m, p18_sub1 m, p18_sub2 m, p18_sub3 m, p18_sub4 m, p18_sub5 m, p18_sub6 m, p18_sub7 m, p18_sub8 m, p18_sub9 m, p18_sub10 m, p18_sub11 m, p18_sub12 m, p18_sub13 m, p18_sub14 m, p18_sub15 m, p18_sub16 m, p18_sub17 m, p18_sub18 m]
  linarith

theorem p18_rec_big (m : ℕ) : a (m + 21) = a ((m + 21)-1) - a ((m + 21)-2) + a ((m + 21)-3) - 2 * a ((m + 21)-4) +
      3 * a ((m + 21)-5) - 3 * a ((m + 21)-6) + 3 * a ((m + 21)-7) - 3 * a ((m + 21)-8) +
      4 * a ((m + 21)-9) - 3 * a ((m + 21)-10) + 3 * a ((m + 21)-11) - 3 * a ((m + 21)-12) +
      3 * a ((m + 21)-13) - 2 * a ((m + 21)-14) + a ((m + 21)-15) - a ((m + 21)-16) +
      a ((m + 21)-17) - a ((m + 21)-18) := by
  have hr := p18_rec m
  rw [p18_sub1 m, p18_sub2 m, p18_sub3 m, p18_sub4 m, p18_sub5 m, p18_sub6 m, p18_sub7 m, p18_sub8 m, p18_sub9 m, p18_sub10 m, p18_sub11 m, p18_sub12 m, p18_sub13 m, p18_sub14 m, p18_sub15 m, p18_sub16 m, p18_sub17 m, p18_sub18 m]
  linarith

end A298794Corrected

open OMA.S_oeis_a298794 A298794Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a298794.main := by
  refine ⟨fun n => ?_, fun n hn => ?_⟩
  · rcases Nat.lt_or_ge n 21 with h | h
    · exact p18_gf_small n h
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 21 := ⟨n - 21, by omega⟩
      exact p18_gf_big m
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 21 := ⟨n - 21, by omega⟩
    exact p18_rec_big m

