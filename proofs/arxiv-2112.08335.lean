import OMAStatements.S_arxiv_2112_08335

import Mathlib

/-!
# arxiv-2112.08335: covering lemma with the diameter condition

Constant 1/200. By the Vitali covering lemma there are finitely many points of K with pairwise disjoint closed
ε-balls whose 4ε-balls cover K; the ε-neighbourhood lies in the union of the 5ε-balls. Around each such point,
connectedness and diam K ≥ ε give points of K at distances 2δε·j, j < ⌈1/(8δ)⌉, whose δε-balls are disjoint and lie
in the closed ε-ball.
-/

namespace Arxiv2112_08335Corrected
open OMA.S_arxiv_2112_08335 MeasureTheory

-- MODULE 0: area of a disc in the plane, as ENNReal.ofReal of a real number
theorem p547_ball (a : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    MeasureTheory.volume (Metric.ball a r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  have hpi : (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  rw [Complex.volume_ball, hpi, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 2),
    mul_comm (r ^ 2) Real.pi]

-- MODULE 1: a connected set of diameter at least eps meets every circle of radius s <= eps/4 around its points
theorem p547_pt (K : Set ℂ) (hc : IsConnected K) (ε : ℝ) (hε : 0 < ε) (hd : ε ≤ Metric.diam K)
    (x : ℂ) (hx : x ∈ K) (s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ ε / 4) : ∃ y ∈ K, dist x y = s := by
  have hz : ∃ z ∈ K, ε / 4 < dist x z := by
    by_contra hcon
    have hall : ∀ y ∈ K, dist x y ≤ ε / 4 := fun y hy => not_lt.mp (fun h => hcon ⟨y, hy, h⟩)
    have hle : Metric.diam K ≤ ε / 2 := by
      refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
      intro a ha b hb
      have h1 := dist_triangle a x b
      have h2 := hall a ha
      have h3 := hall b hb
      rw [dist_comm] at h2
      linarith
    linarith
  obtain ⟨z, hzK, hz⟩ := hz
  have hcont : ContinuousOn (fun y : ℂ => dist x y) K :=
    Continuous.continuousOn (Continuous.dist continuous_const continuous_id')
  have himg := hc.isPreconnected.intermediate_value hx hzK hcont
  have hmem : s ∈ Set.Icc (dist x x) (dist x z) :=
    Set.mem_Icc.mpr ⟨by rw [dist_self]; exact hs0, by linarith⟩
  obtain ⟨y, hyK, hy⟩ := himg hmem
  exact ⟨y, hyK, hy⟩

-- MODULE 2: local lower bound: near each point of K the small neighbourhood has area at least pi*delta*eps^2/8
theorem p547_local (K : Set ℂ) (hc : IsConnected K) (ε : ℝ) (hε : 0 < ε) (hd : ε ≤ Metric.diam K)
    (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (x : ℂ) (hx : x ∈ K) :
    ENNReal.ofReal (Real.pi * δ * ε ^ 2 / 8) ≤
      MeasureTheory.volume (Metric.thickening (δ * ε) K ∩ Metric.closedBall x ε) := by
  have hδε : 0 < δ * ε := mul_pos hδ hε
  have hδε2 : δ * ε < ε / 2 := by nlinarith
  have h8 : (0 : ℝ) < 8 * δ := by linarith
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℕ, 1 / (8 * δ) ≤ (N : ℝ) ∧ (N : ℝ) < 1 / (8 * δ) + 1 :=
    ⟨Nat.ceil (1 / (8 * δ)), Nat.le_ceil _, Nat.ceil_lt_add_one (div_nonneg zero_le_one h8.le)⟩
  have hN3 : 1 ≤ (N : ℝ) * (8 * δ) := (div_le_iff₀ h8).mp hN1
  have hex : ∀ j : ℕ, ∃ y : ℂ, j < N →
      y ∈ K ∧ dist x y = 2 * δ * ε * (j : ℝ) ∧ 2 * δ * ε * (j : ℝ) ≤ ε / 4 := by
    intro j
    by_cases hj : j < N
    · have hj1 : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
      have hj2 : (j : ℝ) < 1 / (8 * δ) := by linarith
      have hj3 : (j : ℝ) * (8 * δ) < 1 := (lt_div_iff₀ h8).mp hj2
      have hj4 : 2 * δ * ε * (j : ℝ) ≤ ε / 4 := by nlinarith [mul_pos hε (sub_pos.mpr hj3)]
      have hj5 : 0 ≤ 2 * δ * ε * (j : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hδ.le) hε.le) (Nat.cast_nonneg j)
      obtain ⟨y, hyK, hy⟩ := p547_pt K hc ε hε hd x hx (2 * δ * ε * (j : ℝ)) hj5 hj4
      exact ⟨y, fun _ => ⟨hyK, hy, hj4⟩⟩
    · exact ⟨x, fun h => absurd h hj⟩
  choose y hy using hex
  have hsub : (⋃ j ∈ Finset.range N, Metric.ball (y j) (δ * ε)) ⊆
      Metric.thickening (δ * ε) K ∩ Metric.closedBall x ε := by
    intro w hw
    obtain ⟨j, hj, hwj⟩ := Set.mem_iUnion₂.mp hw
    have hjN : j < N := Finset.mem_range.mp hj
    obtain ⟨hyK, hyd, hyb⟩ := hy j hjN
    refine ⟨Metric.ball_subset_thickening hyK (δ * ε) hwj, ?_⟩
    rw [Metric.mem_closedBall]
    have h1 := dist_triangle w (y j) x
    have h2 : dist w (y j) < δ * ε := Metric.mem_ball.mp hwj
    have h3 : dist (y j) x = 2 * δ * ε * (j : ℝ) := by rw [dist_comm]; exact hyd
    linarith
  have key : ∀ i j : ℕ, i < j → j < N →
      Disjoint (Metric.ball (y i) (δ * ε)) (Metric.ball (y j) (δ * ε)) := by
    intro i j hij hjN
    obtain ⟨-, hdi, -⟩ := hy i (lt_trans hij hjN)
    obtain ⟨-, hdj, -⟩ := hy j hjN
    apply Metric.ball_disjoint_ball
    have h1 := dist_triangle x (y i) (y j)
    have h2 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    have h3 := mul_le_mul_of_nonneg_left h2 hδε.le
    nlinarith
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) (fun j => Metric.ball (y j) (δ * ε)) := by
    intro i hi j hj hij
    have hiN : i < N := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hjN : j < N := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h hjN
    · exact (key j i h hiN).symm
  have hmeas : MeasureTheory.volume (⋃ j ∈ Finset.range N, Metric.ball (y j) (δ * ε)) =
      ∑ j ∈ Finset.range N, MeasureTheory.volume (Metric.ball (y j) (δ * ε)) :=
    MeasureTheory.measure_biUnion_finset hdisj (fun j _ => measurableSet_ball)
  have hb : ∀ j ∈ Finset.range N, MeasureTheory.volume (Metric.ball (y j) (δ * ε)) =
      ENNReal.ofReal (Real.pi * (δ * ε) ^ 2) := fun j _ => p547_ball (y j) (δ * ε) hδε.le
  have hsum : ∑ j ∈ Finset.range N, MeasureTheory.volume (Metric.ball (y j) (δ * ε)) =
      ENNReal.ofReal ((N : ℝ) * (Real.pi * (δ * ε) ^ 2)) := by
    rw [Finset.sum_congr rfl hb, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
  have hreal : Real.pi * δ * ε ^ 2 / 8 ≤ (N : ℝ) * (Real.pi * (δ * ε) ^ 2) := by
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hδ.le) (sq_nonneg ε)) (sub_nonneg.mpr hN3)]
  calc ENNReal.ofReal (Real.pi * δ * ε ^ 2 / 8)
      ≤ ENNReal.ofReal ((N : ℝ) * (Real.pi * (δ * ε) ^ 2)) := ENNReal.ofReal_le_ofReal hreal
    _ = MeasureTheory.volume (⋃ j ∈ Finset.range N, Metric.ball (y j) (δ * ε)) := by rw [hmeas, hsum]
    _ ≤ MeasureTheory.volume (Metric.thickening (δ * ε) K ∩ Metric.closedBall x ε) :=
        MeasureTheory.measure_mono hsub

-- MODULE 3: finitely many points of K with disjoint closed eps-balls whose closed 4eps-balls cover K
theorem p547_cover (K : Set ℂ) (hk : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ u : Finset ℂ, (↑u : Set ℂ) ⊆ K ∧
      Set.PairwiseDisjoint (↑u : Set ℂ) (fun a => Metric.closedBall a ε) ∧
      K ⊆ ⋃ b ∈ u, Metric.closedBall b (4 * ε) := by
  obtain ⟨t, htK, htfin, htcov⟩ := hk.finite_cover_balls hε
  obtain ⟨u, hut, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall t
    (fun a : ℂ => a) (fun _ => ε) ε (fun _ _ => le_refl ε) 4 (by norm_num)
  obtain ⟨uf, huf⟩ := (htfin.subset hut).exists_finset_coe
  refine ⟨uf, ?_, ?_, ?_⟩
  · rw [huf]
    exact hut.trans htK
  · rw [huf]
    exact hdisj
  · intro k hkK
    obtain ⟨a, ha, hka⟩ := Set.mem_iUnion₂.mp (htcov hkK)
    obtain ⟨b, hb, hsub⟩ := hcov a ha
    have hbu : b ∈ uf := by
      rw [← Finset.mem_coe, huf]
      exact hb
    exact Set.mem_iUnion₂.mpr ⟨b, hbu, hsub (Metric.ball_subset_closedBall hka)⟩

-- MODULE 4: the inequality with the constant 1/200
theorem p547_main (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (K : Set ℂ)
    (hc : IsConnected K) (hk : IsCompact K) (hd : ε ≤ Metric.diam K) :
    ENNReal.ofReal (1 / 200 * δ) * MeasureTheory.volume (Metric.thickening ε K) ≤
      MeasureTheory.volume (Metric.thickening (δ * ε) K) := by
  obtain ⟨u, huK, hdisj, hcov⟩ := p547_cover K hk ε hε
  have hup : MeasureTheory.volume (Metric.thickening ε K) ≤
      ∑ b ∈ u, ENNReal.ofReal (25 * Real.pi * ε ^ 2) := by
    have hsub : Metric.thickening ε K ⊆ ⋃ b ∈ u, Metric.ball b (5 * ε) := by
      intro w hw
      obtain ⟨k, hkK, hwk⟩ := Metric.mem_thickening_iff.mp hw
      obtain ⟨b, hb, hkb⟩ := Set.mem_iUnion₂.mp (hcov hkK)
      refine Set.mem_iUnion₂.mpr ⟨b, hb, ?_⟩
      rw [Metric.mem_ball]
      have h1 := dist_triangle w k b
      have h2 : dist k b ≤ 4 * ε := Metric.mem_closedBall.mp hkb
      linarith
    have hle : MeasureTheory.volume (⋃ b ∈ u, Metric.ball b (5 * ε)) ≤
        ∑ b ∈ u, MeasureTheory.volume (Metric.ball b (5 * ε)) :=
      MeasureTheory.measure_biUnion_finset_le u (fun b => Metric.ball b (5 * ε))
    have heq : ∑ b ∈ u, MeasureTheory.volume (Metric.ball b (5 * ε)) =
        ∑ b ∈ u, ENNReal.ofReal (25 * Real.pi * ε ^ 2) := by
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [p547_ball b (5 * ε) (by linarith)]
      congr 1
      ring
    exact ((MeasureTheory.measure_mono hsub).trans hle).trans (le_of_eq heq)
  have hlow : ∑ b ∈ u, ENNReal.ofReal (Real.pi * δ * ε ^ 2 / 8) ≤
      MeasureTheory.volume (Metric.thickening (δ * ε) K) := by
    have hsub : (⋃ b ∈ u, (Metric.thickening (δ * ε) K ∩ Metric.closedBall b ε)) ⊆
        Metric.thickening (δ * ε) K := by
      intro w hw
      obtain ⟨b, -, hwb⟩ := Set.mem_iUnion₂.mp hw
      exact hwb.1
    have hd2 : Set.PairwiseDisjoint (↑u : Set ℂ)
        (fun b => Metric.thickening (δ * ε) K ∩ Metric.closedBall b ε) := by
      intro a ha b hb hab
      have h : Disjoint (Metric.closedBall a ε) (Metric.closedBall b ε) := hdisj ha hb hab
      exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right h
    have hm : ∀ b ∈ u, MeasurableSet (Metric.thickening (δ * ε) K ∩ Metric.closedBall b ε) :=
      fun b _ => MeasurableSet.inter (IsOpen.measurableSet Metric.isOpen_thickening) measurableSet_closedBall
    calc ∑ b ∈ u, ENNReal.ofReal (Real.pi * δ * ε ^ 2 / 8)
        ≤ ∑ b ∈ u, MeasureTheory.volume (Metric.thickening (δ * ε) K ∩ Metric.closedBall b ε) :=
          Finset.sum_le_sum (fun b hb => p547_local K hc ε hε hd δ hδ hδ2 b (huK (Finset.mem_coe.mpr hb)))
      _ = MeasureTheory.volume (⋃ b ∈ u, (Metric.thickening (δ * ε) K ∩ Metric.closedBall b ε)) :=
          (MeasureTheory.measure_biUnion_finset hd2 hm).symm
      _ ≤ MeasureTheory.volume (Metric.thickening (δ * ε) K) := MeasureTheory.measure_mono hsub
  have hc0 : (0 : ℝ) ≤ 1 / 200 * δ := by linarith
  calc ENNReal.ofReal (1 / 200 * δ) * MeasureTheory.volume (Metric.thickening ε K)
      ≤ ENNReal.ofReal (1 / 200 * δ) * ∑ b ∈ u, ENNReal.ofReal (25 * Real.pi * ε ^ 2) :=
        mul_le_mul' (le_refl _) hup
    _ = ∑ b ∈ u, ENNReal.ofReal (Real.pi * δ * ε ^ 2 / 8) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [← ENNReal.ofReal_mul hc0]
        congr 1
        ring
    _ ≤ MeasureTheory.volume (Metric.thickening (δ * ε) K) := hlow

end Arxiv2112_08335Corrected

open OMA.S_arxiv_2112_08335 Arxiv2112_08335Corrected MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_08335.main := by
  refine ⟨1 / 200, by norm_num, ?_⟩
  intro ε hε δ hδ hδ2 K hc hk hd
  exact p547_main ε hε δ hδ hδ2 K hc hk hd
