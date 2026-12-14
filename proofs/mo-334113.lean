import OMAStatements.S_mo_334113

import Mathlib

/-!
# MathOverflow 334113: the extended peg-solitaire board has 12n² + 16n + 5 cells

The board is the union of two (2n+1) × (4n+3) rectangles meeting in a (2n+1) × (2n+1) square.
-/

namespace MO334113Corrected
open OMA.S_mo_334113

lemma p112_board_eq (n : ℕ) : board n =
    (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(2 * (n : ℤ) + 1)) (2 * n + 1)) ∪
      (Finset.Icc (-(2 * (n : ℤ) + 1)) (2 * n + 1) ×ˢ Finset.Icc (-(n : ℤ)) n) := by
  ext ⟨a, b⟩
  simp only [board, Finset.mem_union, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton,
    Prod.mk.injEq]
  omega

lemma p112_inter_eq (n : ℕ) :
    (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(2 * (n : ℤ) + 1)) (2 * n + 1)) ∩
      (Finset.Icc (-(2 * (n : ℤ) + 1)) (2 * n + 1) ×ˢ Finset.Icc (-(n : ℤ)) n) =
    Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n := by
  ext ⟨a, b⟩
  simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_Icc]
  omega

lemma p112_card_small (n : ℕ) : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by
  rw [Int.card_Icc]
  omega

lemma p112_card_big (n : ℕ) :
    (Finset.Icc (-(2 * (n : ℤ) + 1)) (2 * n + 1)).card = 4 * n + 3 := by
  rw [Int.card_Icc]
  omega

end MO334113Corrected

open OMA.S_mo_334113 MO334113Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_334113.main := by
  intro n
  have h := Finset.card_union_add_card_inter
    (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(2 * (n : ℤ) + 1)) (2 * n + 1))
    (Finset.Icc (-(2 * (n : ℤ) + 1)) (2 * n + 1) ×ˢ Finset.Icc (-(n : ℤ)) n)
  rw [p112_inter_eq, ← p112_board_eq] at h
  simp only [Finset.card_product, p112_card_small, p112_card_big] at h
  have e : (2 * n + 1) * (4 * n + 3) + (4 * n + 3) * (2 * n + 1) =
      12 * n ^ 2 + 16 * n + 5 + (2 * n + 1) * (2 * n + 1) := by ring
  omega
