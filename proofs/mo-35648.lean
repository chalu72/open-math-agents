import OMAStatements.S_mo_35648

import Mathlib

/-!
# The asymptotic of ₂F₁(-m, m; 1/2 - m; β) for β > 1/2 (MathOverflow 35648)

Divide the terminating series by its leading term: for m ≥ 1, gaussSeries m β = (4β)^m / 2 · Σ_{j ≤ m} c_{m,j} β^(-j), where
c_{m,j} is the product of the first j coefficient ratios. For fixed i the ratio tends to (1/2)(i + 1/2)/(i + 1), so each term
tends to the corresponding term of the binomial series of (1 − z)^(−1/2) at z = 1/(2β). For 1 ≤ i < m the ratio is at most
1/2 and for i = 0 at most 1, hence c_{m,j} ≤ 2·(1/2)^j and 2 z^j is a summable majorant because β > 1/2 gives z < 1.
Tannery's theorem gives the limit, and the real binomial series identifies it as (1 − 1/(2β))^(−1/2), which is nonzero.
-/

namespace Mo35648Corrected
open OMA.S_mo_35648 Filter Finset

open Filter
open scoped Topology

/-- Recurrence of the generalized binomial coefficients. -/
theorem mo35648_choose_succ (r : ℝ) (n : ℕ) :
    Ring.choose r (n + 1) = Ring.choose r n * ((r - n) / (n + 1)) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast, Nat.factorial_succ]
  simp only [smul_eq_mul, pow_one, pow_zero, nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  field_simp

/-- The coefficients of the binomial series of `(1 - z) ^ (-1/2)`. -/
theorem mo35648_coeff (z : ℝ) (n : ℕ) :
    Ring.choose (-(1 / 2 : ℝ)) n * (-z) ^ n =
      ∏ i ∈ Finset.range n, ((i : ℝ) + 1 / 2) / (i + 1) * z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, mo35648_choose_succ, pow_succ]
    ring

/-- The binomial series of `(1 - z) ^ (-1/2)`. -/
theorem mo35648_hasSum (z : ℝ) (h0 : 0 < z) (h1 : z < 1) :
    HasSum (fun n : ℕ ↦ ∏ i ∈ Finset.range n, ((i : ℝ) + 1 / 2) / (i + 1) * z)
      ((1 - z) ^ (-(1 / 2 : ℝ))) := by
  have hz : (-z) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, norm_neg,
      Real.norm_of_nonneg h0.le]
    exact ENNReal.ofReal_lt_one.2 h1
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -(1 / 2 : ℝ))).hasSum hz
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun ?_
  intro n
  rw [← mo35648_coeff, binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]

/-- For fixed `i` the coefficient ratio tends to half of the binomial one. -/
theorem mo35648_ratio_tendsto (i : ℕ) :
    Tendsto (fun m : ℕ ↦ reverseRatio m i) atTop
      (𝓝 (((i : ℝ) + 1 / 2) / (i + 1) * (1 / 2))) := by
  have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have h1 : Tendsto (fun m : ℕ ↦ (1 - (i : ℝ) * (m : ℝ)⁻¹) / (2 - (1 + (i : ℝ)) * (m : ℝ)⁻¹)
      * ((i : ℝ) + 1 / 2) / (i + 1)) atTop
      (𝓝 ((1 - (i : ℝ) * 0) / (2 - (1 + (i : ℝ)) * 0) * ((i : ℝ) + 1 / 2) / (i + 1))) :=
    (((tendsto_const_nhds.sub (hinv.const_mul _)).div
      (tendsto_const_nhds.sub (hinv.const_mul _)) (by norm_num)).mul_const _).div_const _
  have h2 : (1 - (i : ℝ) * 0) / (2 - (1 + (i : ℝ)) * 0) * ((i : ℝ) + 1 / 2) / (i + 1) =
      ((i : ℝ) + 1 / 2) / (i + 1) * (1 / 2) := by
    rw [mul_zero, mul_zero, sub_zero, sub_zero]; ring
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have e1 : (m : ℝ) - i = m * (1 - (i : ℝ) * (m : ℝ)⁻¹) := by field_simp
  have e2 : 2 * (m : ℝ) - 1 - i = m * (2 - (1 + (i : ℝ)) * (m : ℝ)⁻¹) := by field_simp; ring
  rw [reverseRatio, e1, e2, mul_div_mul_left _ _ hm']

/-- Bounds for the coefficient ratio: at most `1/2`, except for `i = 0`. -/
theorem mo35648_ratio_bound (m i : ℕ) (h : i < m) :
    0 ≤ reverseRatio m i ∧ reverseRatio m i ≤ (if i = 0 then 2 else 1) * (1 / 2) := by
  have hc : (i : ℝ) + 1 ≤ m := by exact_mod_cast h
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hd : (0 : ℝ) < 2 * m - 1 - i := by linarith
  have hq0 : 0 ≤ ((m : ℝ) - i) / (2 * m - 1 - i) := div_nonneg (by linarith) hd.le
  have hp0 : 0 ≤ ((i : ℝ) + 1 / 2) / (i + 1) := by positivity
  have hp1 : ((i : ℝ) + 1 / 2) / (i + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hq1 : ((m : ℝ) - i) / (2 * m - 1 - i) ≤ (if i = 0 then 2 else 1) * (1 / 2) := by
    rw [div_le_iff₀ hd]
    split_ifs with h0
    · linarith
    · have : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      linarith
  rw [reverseRatio, mul_div_assoc]
  exact ⟨mul_nonneg hq0 hp0, (mul_le_of_le_one_right hq0 hp1).trans hq1⟩

/-- The geometric majorant of the coefficients. -/
theorem mo35648_prod_bound (m j : ℕ) (h : j ≤ m) :
    0 ≤ ∏ i ∈ Finset.range j, reverseRatio m i ∧
      ∏ i ∈ Finset.range j, reverseRatio m i ≤ 2 * (1 / 2 : ℝ) ^ j := by
  refine ⟨Finset.prod_nonneg fun i hi ↦
    (mo35648_ratio_bound m i ((Finset.mem_range.1 hi).trans_le h)).1, ?_⟩
  rcases j with _ | j
  · norm_num
  · refine (Finset.prod_le_prod (fun i hi ↦
      (mo35648_ratio_bound m i ((Finset.mem_range.1 hi).trans_le h)).1) (fun i hi ↦
      (mo35648_ratio_bound m i ((Finset.mem_range.1 hi).trans_le h)).2)).trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      Finset.prod_ite_eq_of_mem' (Finset.range (j + 1)) 0 (fun _ ↦ (2 : ℝ))
        (Finset.mem_range.2 j.succ_pos)]

/-- The normalized sums converge to the binomial series (Tannery). -/
theorem mo35648_tendsto (β : ℝ) (hβ : 1 / 2 < β) :
    Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range (m + 1),
      (∏ i ∈ Finset.range j, reverseRatio m i) * (1 / β) ^ j) atTop
      (𝓝 ((1 - 1 / (2 * β)) ^ (-(1 / 2 : ℝ)))) := by
  have hb : 0 < β := by linarith
  have hz0 : 0 < 1 / (2 * β) := by positivity
  have hz1 : 1 / (2 * β) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hx : (1 / 2 : ℝ) * (1 / β) = 1 / (2 * β) := by field_simp
  have key := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter ℕ))
    (f := fun m j : ℕ ↦ if j ∈ Finset.range (m + 1) then
      (∏ i ∈ Finset.range j, reverseRatio m i) * (1 / β) ^ j else 0)
    (g := fun j : ℕ ↦ ∏ i ∈ Finset.range j, ((i : ℝ) + 1 / 2) / (i + 1) * (1 / (2 * β)))
    (bound := fun j : ℕ ↦ 2 * (1 / (2 * β)) ^ j)
    ((summable_geometric_of_lt_one hz0.le hz1).mul_left 2) ?_ ?_
  · rw [(mo35648_hasSum _ hz0 hz1).tsum_eq] at key
    refine key.congr fun m ↦ ?_
    rw [tsum_eq_sum (s := Finset.range (m + 1)) (fun j hj ↦ if_neg hj)]
    exact Finset.sum_congr rfl fun j hj ↦ if_pos hj
  · intro j
    have h1 : Tendsto (fun m : ℕ ↦ (∏ i ∈ Finset.range j, reverseRatio m i) * (1 / β) ^ j) atTop
        (𝓝 ((∏ i ∈ Finset.range j, ((i : ℝ) + 1 / 2) / (i + 1) * (1 / 2)) * (1 / β) ^ j)) :=
      (tendsto_finsetProd _ fun i _ ↦ mo35648_ratio_tendsto i).mul_const _
    have h2 : (∏ i ∈ Finset.range j, ((i : ℝ) + 1 / 2) / (i + 1) * (1 / 2)) * (1 / β) ^ j =
        ∏ i ∈ Finset.range j, ((i : ℝ) + 1 / 2) / (i + 1) * (1 / (2 * β)) := by
      rw [← hx, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_const, Finset.card_range, mul_pow, mul_assoc]
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop j] with m hm
    exact (if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le hm))).symm
  · refine Eventually.of_forall fun m j ↦ ?_
    have hp : (0 : ℝ) ≤ (1 / β) ^ j := by positivity
    by_cases hj : j ∈ Finset.range (m + 1)
    · obtain ⟨h1, h2⟩ := mo35648_prod_bound m j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
      rw [if_pos hj, Real.norm_of_nonneg (mul_nonneg h1 hp), ← hx, mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 hp
    · rw [if_neg hj, norm_zero]
      positivity

/-- Normalization of the Gauss series by its leading term. -/
theorem mo35648_gauss (β : ℝ) (hb : 0 < β) (m : ℕ) (hm : m ≠ 0) :
    gaussSeries m β = (∑ j ∈ Finset.range (m + 1),
      (∏ i ∈ Finset.range j, reverseRatio m i) * (1 / β) ^ j) / 2 * |4 * β| ^ m := by
  rw [gaussSeries, if_neg hm, abs_of_pos (by positivity), Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have e : β ^ (m - j) = (1 / β) ^ j * β ^ m := by
    rw [pow_sub₀ _ hb.ne' hj', one_div, inv_pow, mul_comm]
  rw [e, mul_pow]
  ring

end Mo35648Corrected

open OMA.S_mo_35648 Mo35648Corrected Filter Finset in
theorem OMA.solution : type_of% @OMA.S_mo_35648.main := by
  intro β hβ
  have hb : 0 < β := by linarith
  have hz1 : 1 / (2 * β) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hL : (1 - 1 / (2 * β)) ^ (-(1 / 2 : ℝ)) / 2 ≠ 0 :=
    (div_pos (Real.rpow_pos_of_pos (by linarith) _) two_pos).ne'
  have h1 := (Asymptotics.isEquivalent_const_iff_tendsto hL).2
    ((mo35648_tendsto β hβ).div_const 2)
  refine (h1.mul (Asymptotics.IsEquivalent.refl (u := fun m : ℕ ↦ |4 * β| ^ m))).congr_left ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  exact (mo35648_gauss β hb m hm).symm
