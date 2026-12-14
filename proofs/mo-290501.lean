import OMAStatements.S_mo_290501

import Mathlib

/-!
# MathOverflow 290501: Euler's pentagonal recurrence for the partition function, over all integers i

The pentagonal number theorem times the generating function of partitions is 1; compare coefficients.
-/

namespace MO290501Corrected
open OMA.S_mo_290501

open scoped PowerSeries.WithPiTopology in
theorem p107_PQ : PowerSeries.pentagonalSeries ℤ *
    PowerSeries.mk (fun n => (Fintype.card (Nat.Partition n) : ℤ)) = 1 := by
  have hP := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ
  have hQ := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ (fun _ => True)
  have hR : (fun n => ((Nat.Partition.restricted n (fun _ => True)).card : ℤ)) =
      fun n => (Fintype.card (Nat.Partition n) : ℤ) := by
    funext n
    rw [Nat.Partition.restricted, Finset.filter_true_of_mem (fun _ _ _ _ => trivial),
      Finset.card_univ]
  rw [hR] at hQ
  have h1 := hP.mul hQ
  have hfun : (fun i : ℕ => (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ) *
      (if True then ∑' j : ℕ, PowerSeries.X ^ ((i + 1) * j) else 1)) = fun _ => 1 := by
    funext i
    rw [if_pos trivial]
    simp_rw [pow_mul]
    exact PowerSeries.WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero
      (by rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero i)])
  rw [hfun] at h1
  exact h1.unique hasProd_one

theorem p107_ge (j : ℤ) : j.natAbs ≤ pentagonal j := by
  have h := two_mul_natCast_pentagonal j
  have h2 : (j.natAbs : ℤ) ≤ (pentagonal j : ℤ) := by
    rw [Int.natCast_natAbs]
    rcases abs_cases j with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> nlinarith
  exact_mod_cast h2

theorem p107_g (i : ℤ) : g i = (pentagonal i : ℤ) := by
  rw [natCast_pentagonal, g]
  congr 1
  ring

theorem p107_main (k : ℕ) : ∑ i ∈ Finset.Icc (-(k : ℤ)) k, (-1 : ℤ) ^ i.natAbs * (p ((k : ℤ) - g i) : ℤ) =
      if k = 0 then 1 else 0 := by
  have hc := congrArg (PowerSeries.coeff k) p107_PQ
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a (PowerSeries.pentagonalSeries ℤ) *
        PowerSeries.coeff b (PowerSeries.mk (fun n => (Fintype.card (Nat.Partition n) : ℤ))))] at hc
  rw [← hc]
  set h : ℕ → ℤ := fun m => PowerSeries.coeff m (PowerSeries.pentagonalSeries ℤ) *
    (p ((k : ℤ) - m) : ℤ) with hh
  have hA : ∀ a ∈ Finset.range k.succ, PowerSeries.coeff a (PowerSeries.pentagonalSeries ℤ) *
      PowerSeries.coeff (k - a) (PowerSeries.mk (fun n => (Fintype.card (Nat.Partition n) : ℤ)))
      = h a := by
    intro a ha
    rw [Finset.mem_range] at ha
    rw [hh]
    beta_reduce
    rw [PowerSeries.coeff_mk]
    unfold p
    rw [if_neg (by omega), show ((k : ℤ) - (a : ℤ)).toNat = k - a by omega]
  have hB : ∀ i ∈ Finset.Icc (-(k : ℤ)) k,
      (-1 : ℤ) ^ i.natAbs * (p ((k : ℤ) - g i) : ℤ) = h (pentagonal i) := by
    intro i _
    rw [hh]
    beta_reduce
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, p107_g]
  rw [Finset.sum_congr rfl hA, Finset.sum_congr rfl hB,
    ← Finset.sum_image (fun x _ y _ hxy => pentagonal_injective hxy)]
  have hU1 : Finset.image pentagonal (Finset.Icc (-(k : ℤ)) k) ⊆
      Finset.image pentagonal (Finset.Icc (-(k : ℤ)) k) ∪ Finset.range k.succ :=
    Finset.subset_union_left
  have hU2 : Finset.range k.succ ⊆
      Finset.image pentagonal (Finset.Icc (-(k : ℤ)) k) ∪ Finset.range k.succ :=
    Finset.subset_union_right
  rw [Finset.sum_subset hU1, Finset.sum_subset hU2]
  · intro x _ hx2
    show PowerSeries.coeff x (PowerSeries.pentagonalSeries ℤ) * (p ((k : ℤ) - x) : ℤ) = 0
    rw [Finset.mem_range] at hx2
    unfold p
    rw [if_pos (by omega), Nat.cast_zero, mul_zero]
  · intro x hx hx2
    have hxr : x < k.succ := by
      rcases Finset.mem_union.mp hx with hx3 | hx3
      · exact absurd hx3 hx2
      · exact Finset.mem_range.mp hx3
    show PowerSeries.coeff x (PowerSeries.pentagonalSeries ℤ) * (p ((k : ℤ) - x) : ℤ) = 0
    rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ, zero_mul]
    rintro ⟨j, rfl⟩
    apply hx2
    have hj := p107_ge j
    refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩

end MO290501Corrected

open OMA.S_mo_290501 MO290501Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_290501.main := by
  intro k
  exact p107_main k
