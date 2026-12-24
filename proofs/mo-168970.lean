import OMAStatements.S_mo_168970

import Mathlib

/-!
# MathOverflow 168970: an isonormal process has a modification with Borel paths

Take a dense sequence d in H and let N k h be the first index n with ‖h − d n‖ < (1/4)^k; it is a Borel function of h with
values in ℕ. Put W' h ω = limsup_k W (d (N k h)) ω. It is measurable in ω for every h and measurable in h for EVERY ω.
For fixed h the difference W h − W (d (N k h)) is centred Gaussian with variance below (1/4)^(2k), so by Chebyshev
P(|W h − W (d (N k h))| ≥ (1/2)^k) ≤ (1/2)^k, and by Borel–Cantelli W (d (N k h)) → W h almost surely. Hence
W' h = W h almost surely.
-/

namespace Mo168970Corrected
open OMA.S_mo_168970 MeasureTheory ProbabilityTheory

/-- Chebyshev's inequality for a centered real Gaussian law (the degenerate case included). -/
theorem isoP_gauss_tail (v : NNReal) {c : ℝ} (hc : 0 < c) :
    ProbabilityTheory.gaussianReal 0 v {x : ℝ | c ≤ |x|} ≤ ENNReal.ofReal ((v : ℝ) / c ^ 2) := by
  have h := ProbabilityTheory.meas_ge_le_variance_div_sq
    (μ := ProbabilityTheory.gaussianReal 0 v) (X := id)
    (ProbabilityTheory.memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top) hc
  rw [ProbabilityTheory.variance_id_gaussianReal] at h
  simpa only [ProbabilityTheory.integral_id_gaussianReal, id_eq, sub_zero] using h

/-- The construction: approximate `h` by the first point of a dense sequence within `(1/4)^k`,
and take the `limsup` over `k` of the values of the process at these points. -/
theorem isoP_core {H : Type} [NormedAddCommGroup H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (W : H → Ω → ℝ)
    (hW : ∀ h, Measurable (W h))
    (hG : ∀ h g : H, MeasureTheory.Measure.map (fun ω => W h ω - W g ω) P
      = ProbabilityTheory.gaussianReal 0 (‖h - g‖₊ ^ 2)) :
    ∃ W' : H → Ω → ℝ, (∀ h, Measurable (W' h)) ∧ (∀ h, W' h =ᵐ[P] W h) ∧
      ∀ ω, Measurable (fun h => W' h ω) := by
  classical
  let d : ℕ → H := TopologicalSpace.denseSeq H
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq H
  have hex : ∀ (k : ℕ) (h : H), ∃ n, ‖h - d n‖ < (1 / 4 : ℝ) ^ k := by
    intro k h
    obtain ⟨n, hn⟩ := hd.exists_dist_lt h (show (0 : ℝ) < (1 / 4) ^ k by positivity)
    exact ⟨n, by rwa [_root_.dist_eq_norm] at hn⟩
  have hN : ∀ k, Measurable (fun h => Nat.find (hex k h)) := by
    intro k
    refine measurable_find (hex k) ?_
    intro n
    exact _root_.measurableSet_lt (by fun_prop) measurable_const
  have hNs : ∀ k h, ‖h - d (Nat.find (hex k h))‖ < (1 / 4 : ℝ) ^ k :=
    fun k h => Nat.find_spec (hex k h)
  refine ⟨fun h ω => Filter.limsup (fun k => W (d (Nat.find (hex k h))) ω) Filter.atTop,
    ?_, ?_, ?_⟩
  · intro h
    exact Measurable.limsup (fun k => hW (d (Nat.find (hex k h))))
  · intro h
    have hb : ∀ k, P {ω | (1 / 2 : ℝ) ^ k ≤ |W h ω - W (d (Nat.find (hex k h))) ω|}
        ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      intro k
      have hm : Measurable (fun ω => W h ω - W (d (Nat.find (hex k h))) ω) :=
        (hW h).sub (hW _)
      have hset : MeasurableSet {x : ℝ | (1 / 2 : ℝ) ^ k ≤ |x|} :=
        _root_.measurableSet_le measurable_const (by fun_prop)
      have e : P {ω | (1 / 2 : ℝ) ^ k ≤ |W h ω - W (d (Nat.find (hex k h))) ω|}
          = MeasureTheory.Measure.map (fun ω => W h ω - W (d (Nat.find (hex k h))) ω) P
            {x : ℝ | (1 / 2 : ℝ) ^ k ≤ |x|} := by
        rw [MeasureTheory.Measure.map_apply hm hset]
        rfl
      rw [e, hG]
      refine (isoP_gauss_tail _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 := hNs k h
      have h0 := norm_nonneg (h - d (Nat.find (hex k h)))
      have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
      have hp1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h4 : (1 / 4 : ℝ) ^ k = (1 / 2) ^ k * (1 / 2) ^ k := by
        rw [← mul_pow]
        norm_num
      have h1' : ‖h - d (Nat.find (hex k h))‖ < (1 / 2 : ℝ) ^ k * (1 / 2) ^ k :=
        lt_of_lt_of_eq h1 h4
      rw [div_le_iff₀ (by positivity)]
      simp only [NNReal.coe_pow, _root_.coe_nnnorm]
      calc ‖h - d (Nat.find (hex k h))‖ ^ 2
          ≤ ((1 / 2 : ℝ) ^ k * (1 / 2) ^ k) ^ 2 := pow_le_pow_left₀ h0 h1'.le 2
        _ = (1 / 2 : ℝ) ^ k * ((1 / 2) ^ k) ^ 2 * (1 / 2) ^ k := by ring
        _ ≤ (1 / 2 : ℝ) ^ k * ((1 / 2) ^ k) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hp1 (by positivity)
        _ = (1 / 2 : ℝ) ^ k * ((1 / 2) ^ k) ^ 2 := mul_one _
    have hs : (∑' k, P {ω | (1 / 2 : ℝ) ^ k ≤ |W h ω - W (d (Nat.find (hex k h))) ω|})
        ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) summable_geometric_two]
      exact ENNReal.ofReal_ne_top
    have hae := MeasureTheory.ae_eventually_notMem hs
    filter_upwards [hae] with ω hω
    apply Filter.Tendsto.limsup_eq
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
        Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0))
    filter_upwards [hω] with k hk
    simp only [not_le] at hk
    rw [Real.dist_eq, abs_sub_comm]
    exact hk.le
  · intro ω
    exact Measurable.limsup (fun k =>
      (measurable_from_nat (f := fun m => W (d m) ω)).comp (hN k))

end Mo168970Corrected

open OMA.S_mo_168970 Mo168970Corrected MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_168970.main := by
  intro H _ _ _ _ _ _ Ω _ P _ W _ hW hG
  obtain ⟨W', h1, h2, h3⟩ := isoP_core P W hW (fun h g => by
    have key := hG 2 ![h, g] ![1, -1]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul,
      one_smul, neg_smul, ← sub_eq_add_neg] at key
    exact key)
  exact ⟨W', h1, h2, Filter.Eventually.of_forall h3⟩
