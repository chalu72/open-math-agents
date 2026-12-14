import OMAStatements.S_mo_410564

import Mathlib

/-!
# MathOverflow 410564: d(A,B) ≤ 2 log σ[A ∪ B] + ½ log(|A ∪ B|/|A|) + ½ log(|A ∪ B|/|B|)

With U = A ∪ B: A - B ⊆ U - U, and Ruzsa's triangle inequality gives |U - U| |U| ≤ |U + U|²; taking logarithms gives
the estimate.
-/

namespace MO410564Corrected
open OMA.S_mo_410564 Pointwise

theorem p76_card : ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A B : Finset G),
    (A - B).card * (A ∪ B).card ≤ ((A ∪ B) + (A ∪ B)).card ^ 2 := by
  intro G _ _ A B
  have h1 : (A - B).card ≤ ((A ∪ B) - (A ∪ B)).card :=
    Finset.card_le_card (Finset.sub_subset_sub Finset.subset_union_left Finset.subset_union_right)
  have h2 := Finset.ruzsa_triangle_inequality_sub_add_add (A ∪ B) (A ∪ B) (A ∪ B)
  calc (A - B).card * (A ∪ B).card ≤ ((A ∪ B) - (A ∪ B)).card * (A ∪ B).card :=
        Nat.mul_le_mul_right _ h1
    _ ≤ ((A ∪ B) + (A ∪ B)).card * ((A ∪ B) + (A ∪ B)).card := h2
    _ = ((A ∪ B) + (A ∪ B)).card ^ 2 := (sq _).symm

end MO410564Corrected

open OMA.S_mo_410564 MO410564Corrected Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_410564.main := by
  intro G _ _ A B hA hB
  have hU : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
  have ha : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hb : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hu : (0 : ℝ) < ((A ∪ B).card : ℝ) := by exact_mod_cast hU.card_pos
  have hs : (0 : ℝ) < (((A ∪ B) + (A ∪ B)).card : ℝ) := by
    exact_mod_cast (hU.add hU).card_pos
  have hd : (0 : ℝ) < ((A - B).card : ℝ) := by exact_mod_cast (hA.sub hB).card_pos
  have hc : ((A - B).card : ℝ) * ((A ∪ B).card : ℝ) ≤ (((A ∪ B) + (A ∪ B)).card : ℝ) ^ 2 := by
    exact_mod_cast p76_card G A B
  have hl : Real.log ((A - B).card : ℝ) + Real.log ((A ∪ B).card : ℝ) ≤
      2 * Real.log (((A ∪ B) + (A ∪ B)).card : ℝ) := by
    have e : Real.log ((((A ∪ B) + (A ∪ B)).card : ℝ) ^ 2) =
        2 * Real.log (((A ∪ B) + (A ∪ B)).card : ℝ) := by
      rw [Real.log_pow]; norm_num
    rw [← Real.log_mul hd.ne' hu.ne', ← e]
    exact Real.log_le_log (mul_pos hd hu) hc
  have hq : Real.log (Real.sqrt ((A.card : ℝ) * (B.card : ℝ))) =
      (Real.log (A.card : ℝ) + Real.log (B.card : ℝ)) / 2 := by
    rw [Real.log_sqrt (mul_pos ha hb).le, Real.log_mul ha.ne' hb.ne']
  have hsq : 0 < Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := Real.sqrt_pos.mpr (mul_pos ha hb)
  rw [Real.log_div hd.ne' hsq.ne', hq, Real.log_div hs.ne' hu.ne', Real.log_div hu.ne' ha.ne',
    Real.log_div hu.ne' hb.ne']
  linarith
