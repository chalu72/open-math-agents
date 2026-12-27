import OMAStatements.S_mo_272391

import Mathlib

/-!
# Rays meeting a closed rectifiable curve: one ray can meet it infinitely often, but not every ray

Second part (the answer is fedja's, as quoted in issue 266135). Let d > 0 be the distance from P to the
curve and f(t) = Im(γ t - P) / (|Re(γ t - P)| + |Im(γ t - P)|). The map behind f is Lipschitz on the points at
distance at least d from P, so f has finite variation V. Every curve point on the ray of direction
(1 - y) + i y, 0 ≤ y ≤ 1, has f = y. A function of finite variation takes almost every value only finitely
often: cutting the interval into n equal pieces, the number of pieces whose image closure contains y has
integral at most V, so the set of y taken at K points with pairwise gaps above (b - a)/n has measure at
most V / K; let n and then K grow. Hence almost every direction of this family meets the curve finitely often.
First part (the idea of the curve is from a comment by Cameron-Lyons in the same issue): the upper arc is
the graph over [0, 1] of the distance to the set {0} ∪ {1/(n+1)}, the lower arc is the graph of
-min(x, 1 - x); the two arcs meet only at 0 and 1. The ray from -1 along the real axis meets the curve
exactly in that countable set, which contains no segment, so every point of it is an isolated hit.
-/

namespace Mo272391Corrected
open OMA.S_mo_272391 Set

-- MODULE 1: a real function of finite variation on [a, b] has infinite fibres only over a null set of values
theorem p465_vol_le (f : ℝ → ℝ) (s : Set ℝ) :
    MeasureTheory.volume (closure (f '' s)) ≤ eVariationOn f s := by
  refine le_trans (Real.volume_le_diam _) ?_
  rw [Metric.ediam_closure]
  refine Metric.ediam_le ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact eVariationOn.edist_le f hx hy

theorem p465_markov (B : ℕ → Set ℝ) (hB : ∀ j, MeasurableSet (B j)) (n K : ℕ) :
    (K : ENNReal) * MeasureTheory.volume
        {y : ℝ | (K : ENNReal) ≤ ∑ j ∈ Finset.range n, Set.indicator (B j) (1 : ℝ → ENNReal) y}
      ≤ ∑ j ∈ Finset.range n, MeasureTheory.volume (B j) := by
  have hm : ∀ j ∈ Finset.range n, Measurable (Set.indicator (B j) (1 : ℝ → ENNReal)) :=
    fun j _ => measurable_one.indicator (hB j)
  refine le_trans (MeasureTheory.mul_meas_ge_le_lintegral (Finset.measurable_fun_sum _ hm) _) ?_
  rw [MeasureTheory.lintegral_finsetSum _ hm]
  exact le_of_eq (Finset.sum_congr rfl fun j _ => MeasureTheory.lintegral_indicator_one (hB j))

def p465_u (a h : ℝ) (j : ℕ) : ℝ := a + (j : ℝ) * h

theorem p465_cover (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    ∃ j, j < n ∧ x ∈ Set.Icc (p465_u a ((b - a) / n) j) (p465_u a ((b - a) / n) (j + 1)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hh : 0 < (b - a) / n := div_pos (sub_pos.mpr hab) hn'
  have hnh : (n : ℝ) * ((b - a) / n) = b - a := by field_simp
  unfold p465_u
  rcases eq_or_lt_of_le hx.2 with h | h
  · refine ⟨n - 1, Nat.sub_lt hn Nat.one_pos, ?_, ?_⟩
    · have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
      rw [h1]
      nlinarith
    · have h1 : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by rw [Nat.sub_add_cancel hn]
      rw [h1]
      linarith
  · have h0 : 0 ≤ (x - a) / ((b - a) / n) := div_nonneg (sub_nonneg.mpr hx.1) hh.le
    refine ⟨⌊(x - a) / ((b - a) / n)⌋₊, ?_, ?_, ?_⟩
    · rw [Nat.floor_lt h0, div_lt_iff₀ hh]
      linarith
    · have h1 := Nat.floor_le h0
      rw [le_div_iff₀ hh] at h1
      linarith
    · have h1 := Nat.lt_floor_add_one ((x - a) / ((b - a) / n))
      rw [div_lt_iff₀ hh] at h1
      push_cast
      linarith

theorem p465_count (f : ℝ → ℝ) (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) (y : ℝ) (T : Finset ℝ)
    (hT : ∀ x ∈ T, x ∈ Set.Icc a b ∧ f x = y)
    (hgap : ∀ x ∈ T, ∀ x' ∈ T, x ≠ x' → (b - a) / n < |x - x'|) :
    (T.card : ENNReal) ≤ ∑ j ∈ Finset.range n, Set.indicator
      (closure (f '' Set.Icc (p465_u a ((b - a) / n) j) (p465_u a ((b - a) / n) (j + 1)))) (1 : ℝ → ENNReal) y := by
  have hc : ∀ x : ℝ, ∃ j : ℕ, x ∈ T →
      j < n ∧ x ∈ Set.Icc (p465_u a ((b - a) / n) j) (p465_u a ((b - a) / n) (j + 1)) := by
    intro x
    by_cases hx : x ∈ T
    · obtain ⟨j, hj, hj'⟩ := p465_cover a b hab n hn x (hT x hx).1
      exact ⟨j, fun _ => ⟨hj, hj'⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose φ hφ using hc
  have hinj : Set.InjOn φ (T : Set ℝ) := by
    intro x hx x' hx' he
    by_contra hne
    have h1 := (hφ x hx).2
    have h2 := (hφ x' hx').2
    rw [← he] at h2
    have h3 := hgap x hx x' hx' hne
    have hstep : p465_u a ((b - a) / n) (φ x + 1) - p465_u a ((b - a) / n) (φ x) = (b - a) / n := by
      unfold p465_u
      push_cast
      ring
    have h4 : |x - x'| ≤ (b - a) / n := by
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    linarith
  have hsub : Finset.image φ T ⊆ Finset.range n := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (hφ x hx).1
  calc (T.card : ENNReal) = ((Finset.image φ T).card : ENNReal) := by rw [Finset.card_image_of_injOn hinj]
    _ = ∑ j ∈ Finset.image φ T, (1 : ENNReal) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ j ∈ Finset.image φ T, Set.indicator
          (closure (f '' Set.Icc (p465_u a ((b - a) / n) j) (p465_u a ((b - a) / n) (j + 1)))) (1 : ℝ → ENNReal) y := by
        refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
        have hmem : y ∈ closure (f '' Set.Icc (p465_u a ((b - a) / n) (φ x)) (p465_u a ((b - a) / n) (φ x + 1))) :=
          subset_closure ⟨x, (hφ x hx).2, (hT x hx).2⟩
        rw [Set.indicator_of_mem hmem]
        rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

def p465_G (f : ℝ → ℝ) (a b : ℝ) (K n : ℕ) : Set ℝ :=
  {y | ∃ T : Finset ℝ, T.card = K ∧ (∀ x ∈ T, x ∈ Set.Icc a b ∧ f x = y) ∧
    ∀ x ∈ T, ∀ x' ∈ T, x ≠ x' → (b - a) / n < |x - x'|}

theorem p465_G_le (f : ℝ → ℝ) (a b : ℝ) (hab : a < b) (K n : ℕ) (hn : 0 < n) :
    (K : ENNReal) * MeasureTheory.volume (p465_G f a b K n) ≤ eVariationOn f (Set.Icc a b) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmono : Monotone (p465_u a ((b - a) / n)) := by
    intro i j hij
    unfold p465_u
    have h1 : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
    have hh : 0 ≤ (b - a) / n := (div_pos (sub_pos.mpr hab) hn').le
    nlinarith
  have hsub : p465_G f a b K n ⊆ {y : ℝ | (K : ENNReal) ≤ ∑ j ∈ Finset.range n, Set.indicator
      (closure (f '' Set.Icc (p465_u a ((b - a) / n) j) (p465_u a ((b - a) / n) (j + 1)))) (1 : ℝ → ENNReal) y} := by
    rintro y ⟨T, hK, hT, hgap⟩
    have h := p465_count f a b hab n hn y T hT hgap
    rw [hK] at h
    exact h
  have h0 : p465_u a ((b - a) / n) 0 = a := by
    unfold p465_u
    rw [Nat.cast_zero, zero_mul, add_zero]
  have h1 : p465_u a ((b - a) / n) n = b := by
    unfold p465_u
    field_simp
    ring
  calc (K : ENNReal) * MeasureTheory.volume (p465_G f a b K n)
      ≤ (K : ENNReal) * MeasureTheory.volume {y : ℝ | (K : ENNReal) ≤ ∑ j ∈ Finset.range n, Set.indicator
          (closure (f '' Set.Icc (p465_u a ((b - a) / n) j) (p465_u a ((b - a) / n) (j + 1)))) (1 : ℝ → ENNReal) y} := by
        gcongr
    _ ≤ ∑ j ∈ Finset.range n, MeasureTheory.volume
          (closure (f '' Set.Icc (p465_u a ((b - a) / n) j) (p465_u a ((b - a) / n) (j + 1)))) :=
        p465_markov (fun j => closure (f '' Set.Icc (p465_u a ((b - a) / n) j) (p465_u a ((b - a) / n) (j + 1))))
          (fun j => isClosed_closure.measurableSet) n K
    _ ≤ ∑ j ∈ Finset.range n, eVariationOn f (Set.Icc (p465_u a ((b - a) / n) j) (p465_u a ((b - a) / n) (j + 1))) :=
        Finset.sum_le_sum fun j _ => p465_vol_le f _
    _ = eVariationOn f (Set.Icc (p465_u a ((b - a) / n) 0) (p465_u a ((b - a) / n) n)) := eVariationOn.sum' f hmono
    _ = eVariationOn f (Set.Icc a b) := by rw [h0, h1]

theorem p465_fibre (f : ℝ → ℝ) (a b : ℝ) (hab : a < b) (hV : eVariationOn f (Set.Icc a b) ≠ ⊤) :
    MeasureTheory.volume {y : ℝ | (Set.Icc a b ∩ f ⁻¹' {y}).Infinite} = 0 := by
  by_contra h0
  obtain ⟨K, hK⟩ := ENNReal.exists_nat_mul_gt h0 hV
  have hmono : Monotone (fun n : ℕ => p465_G f a b K (n + 1)) := by
    intro n m hnm y
    rintro ⟨T, hT1, hT2, hgap⟩
    refine ⟨T, hT1, hT2, fun x hx x' hx' hne => lt_of_le_of_lt ?_ (hgap x hx x' hx' hne)⟩
    have h1 : ((n + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.succ_le_succ hnm)
    exact div_le_div_of_nonneg_left (sub_pos.mpr hab).le (Nat.cast_pos.mpr (Nat.succ_pos n)) h1
  have hsub : {y : ℝ | (Set.Icc a b ∩ f ⁻¹' {y}).Infinite} ⊆ ⋃ n : ℕ, p465_G f a b K (n + 1) := by
    intro y hy
    obtain ⟨T, hTs, hTc⟩ := Set.Infinite.exists_subset_card_eq hy K
    obtain ⟨M, hM⟩ := Finset.bddAbove (Finset.image (fun p : ℝ × ℝ => (b - a) / |p.1 - p.2|) (T ×ˢ T))
    obtain ⟨n, hn⟩ := exists_nat_gt M
    refine Set.mem_iUnion.mpr ⟨n, T, hTc, fun x hx => ?_, fun x hx x' hx' hne => ?_⟩
    · have h1 := hTs (Finset.mem_coe.mpr hx)
      exact ⟨h1.1, h1.2⟩
    · have h1 : (b - a) / |x - x'| ≤ M :=
        hM (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(x, x'), Finset.mem_product.mpr ⟨hx, hx'⟩, rfl⟩))
      have hpos : 0 < |x - x'| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have h2 : (b - a) / |x - x'| < ((n + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      rw [div_lt_iff₀ hpos] at h2
      rw [div_lt_iff₀ hn1]
      linarith [mul_comm ((n + 1 : ℕ) : ℝ) |x - x'|]
  have hle : (K : ENNReal) * MeasureTheory.volume {y : ℝ | (Set.Icc a b ∩ f ⁻¹' {y}).Infinite}
      ≤ eVariationOn f (Set.Icc a b) := by
    calc (K : ENNReal) * MeasureTheory.volume {y : ℝ | (Set.Icc a b ∩ f ⁻¹' {y}).Infinite}
        ≤ (K : ENNReal) * MeasureTheory.volume (⋃ n : ℕ, p465_G f a b K (n + 1)) := by gcongr
      _ = (K : ENNReal) * ⨆ n : ℕ, MeasureTheory.volume (p465_G f a b K (n + 1)) := by rw [hmono.measure_iUnion]
      _ = ⨆ n : ℕ, (K : ENNReal) * MeasureTheory.volume (p465_G f a b K (n + 1)) := ENNReal.mul_iSup _ _
      _ ≤ eVariationOn f (Set.Icc a b) := iSup_le fun n => p465_G_le f a b hab K (n + 1) (Nat.succ_pos n)
  exact absurd hK (not_lt.mpr hle)

-- MODULE 2: the direction function has finite variation; some ray from P has finitely many hits
theorem p465_real (A B p q e d : ℝ) (hd : 0 < d) (hp : d ≤ p) (hq : d ≤ q) (hA : |A| ≤ p) (hAB : |A - B| ≤ e)
    (hpq : |p - q| ≤ 2 * e) : |A / p - B / q| ≤ 3 / d * e := by
  have hp0 : 0 < p := lt_of_lt_of_le hd hp
  have hq0 : 0 < q := lt_of_lt_of_le hd hq
  have he : 0 ≤ e := le_trans (abs_nonneg _) hAB
  obtain ⟨hA1, hA2⟩ := abs_le.mp hA
  obtain ⟨hAB1, hAB2⟩ := abs_le.mp hAB
  obtain ⟨hpq1, hpq2⟩ := abs_le.mp hpq
  have m1 : 0 ≤ (p - A) * (2 * e + (q - p)) := mul_nonneg (by linarith) (by linarith)
  have m2 : 0 ≤ (p + A) * (2 * e - (q - p)) := mul_nonneg (by linarith) (by linarith)
  have m3 : 0 ≤ (p - A) * (2 * e - (q - p)) := mul_nonneg (by linarith) (by linarith)
  have m4 : 0 ≤ (p + A) * (2 * e + (q - p)) := mul_nonneg (by linarith) (by linarith)
  have m5 : 0 ≤ p * (e - (A - B)) := mul_nonneg hp0.le (by linarith)
  have m6 : 0 ≤ p * (e + (A - B)) := mul_nonneg hp0.le (by linarith)
  have h1 : |A * q - p * B| ≤ 3 * p * e := by
    rw [abs_le]
    constructor <;> nlinarith
  have hqd : 1 ≤ q / d := (one_le_div hd).mpr hq
  have h2 : 3 / d * e * (p * q) = 3 * p * e * (q / d) := by
    field_simp
  have h3 : 3 * p * e * 1 ≤ 3 * p * e * (q / d) :=
    mul_le_mul_of_nonneg_left hqd (mul_nonneg (mul_nonneg (by norm_num) hp0.le) he)
  rw [div_sub_div _ _ hp0.ne' hq0.ne', abs_div, abs_of_pos (mul_pos hp0 hq0), div_le_iff₀ (mul_pos hp0 hq0), h2]
  linarith

theorem p465_lip (P : ℂ) (d : ℝ) (hd : 0 < d) : LipschitzOnWith (Real.toNNReal (3 / d))
    (fun z : ℂ => (z - P).im / (|(z - P).re| + |(z - P).im|)) {z : ℂ | d ≤ ‖z - P‖} := by
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro z hz z' hz'
  have hz1 : d ≤ ‖z - P‖ := hz
  have hz2 : d ≤ ‖z' - P‖ := hz'
  have huw : z - z' = (z - P) - (z' - P) := by ring
  rw [Real.coe_toNNReal _ (div_pos (by norm_num) hd).le, Real.dist_eq, dist_eq_norm, huw]
  generalize z - P = u at hz1 ⊢
  generalize z' - P = w at hz2 ⊢
  have e1 := Complex.norm_le_abs_re_add_abs_im u
  have e2 := Complex.norm_le_abs_re_add_abs_im w
  have e3 : |u.re - w.re| ≤ ‖u - w‖ := by
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have e4 : |u.im - w.im| ≤ ‖u - w‖ := by
    rw [← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  have e5 : |u.im| ≤ |u.re| + |u.im| := by linarith [abs_nonneg u.re]
  have e6 : |(|u.re| + |u.im|) - (|w.re| + |w.im|)| ≤ 2 * ‖u - w‖ := by
    obtain ⟨a1, a2⟩ := abs_le.mp (le_trans (abs_abs_sub_abs_le_abs_sub u.re w.re) e3)
    obtain ⟨b1, b2⟩ := abs_le.mp (le_trans (abs_abs_sub_abs_le_abs_sub u.im w.im) e4)
    rw [abs_le]
    constructor <;> linarith
  exact p465_real u.im w.im (|u.re| + |u.im|) (|w.re| + |w.im|) ‖u - w‖ d hd (le_trans hz1 e1) (le_trans hz2 e2) e5 e4 e6

theorem p465_bv (γ : ℝ → ℂ) (a b : ℝ) (hab : a < b) (hc : ContinuousOn γ (Set.Icc a b)) (P : ℂ)
    (hP : P ∉ γ '' Set.Icc a b) (hV : eVariationOn γ (Set.Icc a b) ≠ ⊤) :
    eVariationOn (fun t => (γ t - P).im / (|(γ t - P).re| + |(γ t - P).im|)) (Set.Icc a b) ≠ ⊤ := by
  have hcn : ContinuousOn (fun t => ‖γ t - P‖) (Set.Icc a b) := (hc.sub continuousOn_const).norm
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le) hcn
  have hd : 0 < ‖γ t0 - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hP ⟨t0, ht0, h⟩))
  have hmaps : Set.MapsTo γ (Set.Icc a b) {z : ℂ | ‖γ t0 - P‖ ≤ ‖z - P‖} := fun t ht => hmin ht
  have h : eVariationOn (fun t => (γ t - P).im / (|(γ t - P).re| + |(γ t - P).im|)) (Set.Icc a b)
      ≤ (Real.toNNReal (3 / ‖γ t0 - P‖) : ENNReal) * eVariationOn γ (Set.Icc a b) :=
    (p465_lip P _ hd).comp_eVariationOn_le hmaps
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hV) h

theorem p465_conj2 (γ : ℝ → ℂ) (a b : ℝ) (hab : a < b) (hc : ContinuousOn γ (Set.Icc a b))
    (hV : eVariationOn γ (Set.Icc a b) ≠ ⊤) (P : ℂ) (hP : P ∉ γ '' Set.Icc a b) :
    ∃ v : ℂ, v ≠ 0 ∧ ¬ (OMA.S_mo_272391.isolatedHits (γ '' Set.Icc a b) (OMA.S_mo_272391.ray P v)).Infinite := by
  by_contra hcon
  have hall : ∀ v : ℂ, v ≠ 0 →
      (OMA.S_mo_272391.isolatedHits (γ '' Set.Icc a b) (OMA.S_mo_272391.ray P v)).Infinite := by
    intro v hv
    by_contra hni
    exact hcon ⟨v, hv, hni⟩
  have hf := p465_fibre (fun t => (γ t - P).im / (|(γ t - P).re| + |(γ t - P).im|)) a b hab
    (p465_bv γ a b hab hc P hP hV)
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ {y : ℝ | (Set.Icc a b ∩
      (fun t => (γ t - P).im / (|(γ t - P).re| + |(γ t - P).im|)) ⁻¹' {y}).Infinite} := by
    intro y hy
    have hv : (((1 - y : ℝ) : ℂ) + ((y : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      have him := congrArg Complex.im h0
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, Complex.zero_re,
        Complex.zero_im] at hre him
      linarith
    have hinf := hall _ hv
    by_contra hfin
    have hfin' : (Set.Icc a b ∩ (fun t => (γ t - P).im / (|(γ t - P).re| + |(γ t - P).im|)) ⁻¹' {y}).Finite :=
      Set.not_infinite.mp hfin
    refine hinf (Set.Finite.subset (Set.Finite.image γ hfin') ?_)
    rintro z ⟨⟨⟨t, ht, rfl⟩, ⟨s, hs, hz⟩⟩, -⟩
    refine ⟨t, ⟨ht, ?_⟩, rfl⟩
    have hs0 : s ≠ 0 := by
      rintro rfl
      apply hP
      refine ⟨t, ht, ?_⟩
      rw [hz, Complex.ofReal_zero, zero_mul, add_zero]
    have hd : γ t - P = (s : ℂ) * (((1 - y : ℝ) : ℂ) + ((y : ℝ) : ℂ) * Complex.I) := by
      rw [hz]
      ring
    have hre : (γ t - P).re = s * (1 - y) := by
      rw [hd]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    have him : (γ t - P).im = s * y := by
      rw [hd]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    have hsum : s * (1 - y) + s * y = s := by ring
    show (γ t - P).im / (|(γ t - P).re| + |(γ t - P).im|) = y
    rw [hre, him, abs_of_nonneg (mul_nonneg hs (sub_nonneg.mpr hy.2)), abs_of_nonneg (mul_nonneg hs hy.1), hsum,
      mul_div_cancel_left₀ y hs0]
  have hle := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
  rw [hf, Real.volume_Icc, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  linarith

-- MODULE 3: a simple closed Lipschitz curve meeting one ray in infinitely many points, none on a common segment
def p465_K : Set ℝ := insert 2 (insert 0 (Set.range (fun n : ℕ => 1 / ((n : ℝ) + 1))))

noncomputable def p465_D (t : ℝ) : ℝ := Metric.infDist t p465_K

noncomputable def p465_c (t : ℝ) : ℂ :=
  ((1 - |t - 1| : ℝ) : ℂ) + ((p465_D (min t 1) - p465_D (max t 1) : ℝ) : ℂ) * Complex.I

theorem p465_K_closed : IsClosed p465_K :=
  ((tendsto_one_div_add_atTop_nhds_zero_nat).isCompact_insert_range.insert 2).isClosed

theorem p465_K_countable : p465_K.Countable := ((Set.countable_range _).insert 0).insert 2

theorem p465_D_zero (t : ℝ) : p465_D t = 0 ↔ t ∈ p465_K :=
  (p465_K_closed.mem_iff_infDist_zero ⟨2, Set.mem_insert _ _⟩).symm

theorem p465_D_nonneg (t : ℝ) : 0 ≤ p465_D t := Metric.infDist_nonneg

theorem p465_D_lip (s t : ℝ) : |p465_D s - p465_D t| ≤ |s - t| := by
  have h := (Metric.lipschitz_infDist_pt p465_K).dist_le_mul s t
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
  exact h

theorem p465_K_inv (n : ℕ) : 1 / ((n : ℝ) + 1) ∈ p465_K :=
  Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨n, rfl⟩)

theorem p465_K_le (t : ℝ) (ht : t ∈ p465_K) : t = 2 ∨ t ≤ 1 := by
  rcases ht with h | h | ⟨n, rfl⟩
  · exact Or.inl h
  · exact Or.inr (by rw [h]; norm_num)
  · refine Or.inr ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [div_le_one (by linarith)]
    linarith

theorem p465_D_one : p465_D 1 = 0 := by
  rw [p465_D_zero]
  have h := p465_K_inv 0
  rw [Nat.cast_zero, zero_add, div_one] at h
  exact h

theorem p465_c_re (t : ℝ) : (p465_c t).re = 1 - |t - 1| := by
  unfold p465_c
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

theorem p465_c_im (t : ℝ) : (p465_c t).im = p465_D (min t 1) - p465_D (max t 1) := by
  unfold p465_c
  simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]

theorem p465_c_re_le (t : ℝ) (ht : t ≤ 1) : (p465_c t).re = t := by
  rw [p465_c_re, abs_of_nonpos (by linarith)]
  ring

theorem p465_c_im_le (t : ℝ) (ht : t ≤ 1) : (p465_c t).im = p465_D t := by
  rw [p465_c_im, min_eq_left ht, max_eq_right ht, p465_D_one, sub_zero]

theorem p465_c_re_ge (t : ℝ) (ht : 1 ≤ t) : (p465_c t).re = 2 - t := by
  rw [p465_c_re, abs_of_nonneg (by linarith)]
  ring

theorem p465_c_im_ge (t : ℝ) (ht : 1 ≤ t) : (p465_c t).im = - p465_D t := by
  rw [p465_c_im, min_eq_right ht, max_eq_left ht, p465_D_one, zero_sub]

theorem p465_c_lip : LipschitzWith 3 p465_c := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro s t
  rw [dist_eq_norm, Real.dist_eq]
  have h0 := Complex.norm_le_abs_re_add_abs_im (p465_c s - p465_c t)
  rw [Complex.sub_re, Complex.sub_im, p465_c_re, p465_c_re, p465_c_im, p465_c_im] at h0
  have e : (s - 1) - (t - 1) = s - t := by ring
  have h1 := abs_abs_sub_abs_le_abs_sub (s - 1) (t - 1)
  rw [e] at h1
  have h2 : |min s 1 - min t 1| ≤ |s - t| := by
    have h := abs_min_sub_min_le_max s 1 t 1
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h
    exact h
  have h3 := abs_max_sub_max_le_abs s t 1
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp (le_trans (p465_D_lip (min s 1) (min t 1)) h2)
  obtain ⟨c1, c2⟩ := abs_le.mp (le_trans (p465_D_lip (max s 1) (max t 1)) h3)
  have h4 : |1 - |s - 1| - (1 - |t - 1|)| ≤ |s - t| := by
    rw [abs_le]
    constructor <;> linarith
  have h5 : |p465_D (min s 1) - p465_D (max s 1) - (p465_D (min t 1) - p465_D (max t 1))| ≤ 2 * |s - t| := by
    rw [abs_le]
    constructor <;> linarith
  have h6 : ((3 : NNReal) : ℝ) = 3 := by norm_num
  rw [h6]
  linarith

theorem p465_c_bv : eVariationOn p465_c (Set.Icc 0 2) ≠ ⊤ := by
  have h : eVariationOn (p465_c ∘ fun t : ℝ => t) (Set.Icc 0 2) ≤ ((3 : NNReal) : ENNReal) * eVariationOn (fun t : ℝ => t) (Set.Icc 0 2) :=
    p465_c_lip.lipschitzOnWith.comp_eVariationOn_le (Set.mapsTo_univ _ _)
  have hm : MonotoneOn (fun t : ℝ => t) (Set.univ : Set ℝ) := fun x _ y _ hxy => hxy
  have h2 := hm.eVariationOn_eq (a := (0 : ℝ)) (b := 2) (Set.mem_univ _) (Set.mem_univ _)
  rw [Set.univ_inter] at h2
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ?_) h
  rw [h2]
  exact ENNReal.ofReal_ne_top

theorem p465_seg (x y : ℂ) (hxy : x ≠ y) : ¬ (segment ℝ x y).Countable := by
  intro h
  rw [segment_eq_image'] at h
  have hinj : Set.InjOn (fun θ : ℝ => x + θ • (y - x)) (Set.Icc (0 : ℝ) 1) := by
    intro θ _ θ' _ he
    exact smul_left_injective ℝ (sub_ne_zero.mpr hxy.symm) (add_left_cancel he)
  have hc := Set.countable_of_injective_of_countable_image hinj h
  rw [Cardinal.Real.Icc_countable_iff] at hc
  linarith

theorem p465_axis (t : ℝ) (h : (p465_c t).im = 0) : t ∈ p465_K := by
  rw [← p465_D_zero]
  rcases le_total t 1 with ht | ht
  · rw [p465_c_im_le t ht] at h
    exact h
  · rw [p465_c_im_ge t ht] at h
    linarith

theorem p465_conj1 : ∃ (γ : ℝ → ℂ) (a b : ℝ), a < b ∧ ContinuousOn γ (Set.Icc a b) ∧ γ a = γ b ∧
    Set.InjOn γ (Set.Ico a b) ∧ eVariationOn γ (Set.Icc a b) ≠ ⊤ ∧ ∃ P : ℂ, P ∉ γ '' Set.Icc a b ∧
    ∃ v : ℂ, v ≠ 0 ∧ (OMA.S_mo_272391.isolatedHits (γ '' Set.Icc a b) (OMA.S_mo_272391.ray P v)).Infinite := by
  have hK0 : (0 : ℝ) ∈ p465_K := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hK2 : (2 : ℝ) ∈ p465_K := Set.mem_insert _ _
  refine ⟨p465_c, 0, 2, by norm_num, p465_c_lip.continuous.continuousOn, ?_, ?_, p465_c_bv, -1, ?_, 1, one_ne_zero, ?_⟩
  · apply Complex.ext
    · rw [p465_c_re_le 0 (by norm_num), p465_c_re_ge 2 (by norm_num)]
      norm_num
    · rw [p465_c_im_le 0 (by norm_num), p465_c_im_ge 2 (by norm_num), (p465_D_zero 0).mpr hK0, (p465_D_zero 2).mpr hK2,
        neg_zero]
  · intro s hs t ht h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    rcases le_or_gt s 1 with hs1 | hs1 <;> rcases le_or_gt t 1 with ht1 | ht1
    · rw [p465_c_re_le s hs1, p465_c_re_le t ht1] at hre
      exact hre
    · rw [p465_c_im_le s hs1, p465_c_im_ge t ht1.le] at him
      have h0 : p465_D t = 0 := le_antisymm (by linarith [p465_D_nonneg s]) (p465_D_nonneg t)
      rcases p465_K_le t ((p465_D_zero t).mp h0) with h2 | h2
      · exact absurd h2 (ne_of_lt ht.2)
      · linarith
    · rw [p465_c_im_ge s hs1.le, p465_c_im_le t ht1] at him
      have h0 : p465_D s = 0 := le_antisymm (by linarith [p465_D_nonneg t]) (p465_D_nonneg s)
      rcases p465_K_le s ((p465_D_zero s).mp h0) with h2 | h2
      · exact absurd h2 (ne_of_lt hs.2)
      · linarith
    · rw [p465_c_re_ge s hs1.le, p465_c_re_ge t ht1.le] at hre
      linarith
  · rintro ⟨t, ht, h⟩
    have hre := congrArg Complex.re h
    rw [p465_c_re, Complex.neg_re, Complex.one_re] at hre
    have h1 : |t - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith
  · have hinj : Function.Injective (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) := by
      intro n m h
      have h1 : 1 / ((n : ℝ) + 1) = 1 / ((m : ℝ) + 1) := Complex.ofReal_injective h
      rw [one_div, one_div, inv_inj] at h1
      exact Nat.cast_injective (add_right_cancel h1)
    refine Set.infinite_of_injective_forall_mem hinj ?_
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hpos : 0 < 1 / ((n : ℝ) + 1) := div_pos one_pos (by linarith)
    have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    refine ⟨⟨⟨1 / ((n : ℝ) + 1), ⟨hpos.le, by linarith⟩, ?_⟩, ⟨1 + 1 / ((n : ℝ) + 1), by linarith, ?_⟩⟩, ?_⟩
    · apply Complex.ext
      · rw [p465_c_re_le _ hle1, Complex.ofReal_re]
      · rw [p465_c_im_le _ hle1, Complex.ofReal_im, (p465_D_zero _).mpr (p465_K_inv n)]
    · rw [mul_one, Complex.ofReal_add, Complex.ofReal_one]
      ring
    · rintro ⟨x, y, hxy, -, hseg⟩
      refine p465_seg x y hxy (Set.Countable.mono ?_ (p465_K_countable.image p465_c))
      intro w hw
      obtain ⟨⟨t, -, rfl⟩, ⟨s, -, hz⟩⟩ := hseg hw
      refine ⟨t, p465_axis t ?_, rfl⟩
      rw [hz]
      simp only [Complex.add_im, Complex.neg_im, Complex.one_im, Complex.im_ofReal_mul, mul_zero, neg_zero, add_zero]

end Mo272391Corrected

open OMA.S_mo_272391 Mo272391Corrected Set in
theorem OMA.solution : type_of% @OMA.S_mo_272391.main := by
  refine ⟨p465_conj1, ?_⟩
  intro γ a b hab hc _ _ hV P hP
  exact p465_conj2 γ a b hab hc hV P hP
