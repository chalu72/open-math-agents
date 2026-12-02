import OMAStatements.S_oeis_a052736

import Mathlib

/-!
# OEIS A052736: Mathar's formula with the boundary term removed

The large Schroeder series satisfies S = 1 + X S + X S^2; the witness 1 - X - 2 X S is the formal
square root of 1 - 6X + X^2, and the identity becomes a ring identity.
-/

namespace A052736Corrected
open OMA.S_oeis_a052736 PowerSeries


/-- The recursion of the large Schroeder numbers as a convolution over the antidiagonal. -/
lemma a052736_ls_succ (n : ℕ) : (largeSchroeder (n + 1) : ℚ) = (largeSchroeder n : ℚ) +
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (largeSchroeder p.1 : ℚ) * (largeSchroeder p.2 : ℚ) := by
  have h : largeSchroeder (n + 1) =
      largeSchroeder n + ∑ i : Fin (n + 1), largeSchroeder i * largeSchroeder (n - i) := by
    rw [largeSchroeder]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (largeSchroeder i : ℚ) * (largeSchroeder j : ℚ)) n,
    ← Fin.sum_univ_eq_sum_range (fun i => (largeSchroeder i : ℚ) * (largeSchroeder (n - i) : ℚ)) (n + 1),
    h]
  push_cast
  rfl

/-- The functional equation `S = 1 + X S + X S^2` of the generating series of the large Schroeder numbers. -/
lemma a052736_fe :
    PowerSeries.mk (fun n => (largeSchroeder n : ℚ)) =
      1 + PowerSeries.X * PowerSeries.mk (fun n => (largeSchroeder n : ℚ))
        + PowerSeries.X * PowerSeries.mk (fun n => (largeSchroeder n : ℚ)) ^ 2 := by
  ext n
  cases n with
  | zero =>
    have h0 : largeSchroeder 0 = 1 := by rw [largeSchroeder]
    simp [h0]
  | succ n =>
    rw [map_add, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, pow_two,
      PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)]
    simp only [PowerSeries.coeff_mk]
    rw [a052736_ls_succ]
    ring

end A052736Corrected

open OMA.S_oeis_a052736 A052736Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a052736.main := by
  have h2 : (PowerSeries.C (2 : ℚ) : PowerSeries ℚ) = 2 := map_ofNat PowerSeries.C 2
  have h3 : (PowerSeries.C (3 : ℚ) : PowerSeries ℚ) = 3 := map_ofNat PowerSeries.C 3
  have h6 : (PowerSeries.C (6 : ℚ) : PowerSeries ℚ) = 6 := map_ofNat PowerSeries.C 6
  have hfe := a052736_fe
  refine ⟨1 - PowerSeries.X - 2 * PowerSeries.X * PowerSeries.mk (fun n => (largeSchroeder n : ℚ)),
    ?_, ?_, ?_⟩
  · simp
  · rw [h6]
    linear_combination (-4 * (PowerSeries.X : PowerSeries ℚ)) * hfe
  · unfold royalSeries
    rw [h2, h3]
    ring

