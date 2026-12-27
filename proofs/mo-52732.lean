import OMAStatements.S_mo_52732

import Mathlib

/-!
# Gauge and Lebesgue integrability agree for nonnegative functions on the unit square

First conjunct: Mathlib's `MeasureTheory.IntegrableOn.hasBoxIntegral` and the fact that the half-open box and
the closed square differ by a null set.

Second conjunct. Let r be a gauge for ε from the definition of the Henstock integral.

* Key estimate: among the boxes of the uniform grid of side 1/n, take those containing a point with f ≤ p and
  r ≥ 1/n and also a point with f ≥ q and r ≥ 1/n. Tag them in the two ways; both tagged families are
  Henstock and subordinate to r, so by the Henstock-Sacks inequality their Riemann sums differ by at most 2ε.
  Hence (q - p) times the total volume of these boxes is at most 2ε.
* Letting n grow: measurable supersets of {f < p} and {f > q} meet in a set of volume ≤ 2ε/(q - p) for
  every ε, hence in a null set. So f is almost everywhere measurable on the square.
* Finiteness: min f N is bounded and a.e. measurable, hence Lebesgue and Henstock integrable with the same
  value, at most the Henstock integral of f; monotone convergence gives a finite Lebesgue integral of f.
-/

namespace Mo52732Corrected
open OMA.S_mo_52732

/-- A prepartition whose boxes have diameter at most `d` and all meet `S`, where the gauge is at
least `d` on `S`, can be tagged by points of `S` so that it is Henstock and subordinate. -/
theorem p423_tagged (I : BoxIntegral.Box (Fin 2)) (π0 : BoxIntegral.Prepartition I)
    (S : Set (Fin 2 → ℝ)) (r : (Fin 2 → ℝ) → Set.Ioi (0 : ℝ)) (d : ℝ)
    (hd : ∀ J ∈ π0, Metric.diam (BoxIntegral.Box.Icc J) ≤ d)
    (hS : ∀ J ∈ π0, ∃ x ∈ J, x ∈ S) (hr : ∀ x ∈ S, d ≤ (r x : ℝ)) :
    ∃ π : BoxIntegral.TaggedPrepartition I, π.toPrepartition = π0 ∧ (∀ J ∈ π0, π.tag J ∈ S) ∧
      BoxIntegral.IntegrationParams.MemBaseSet BoxIntegral.IntegrationParams.Henstock I 0 r π := by
  classical
  have htag : ∀ J (h : J ∈ π0),
      (fun J => if h : J ∈ π0 then (hS J h).choose else I.upper) J = (hS J h).choose := by
    intro J h
    exact dif_pos h
  have hmem : ∀ J, (fun J => if h : J ∈ π0 then (hS J h).choose else I.upper) J ∈
      BoxIntegral.Box.Icc I := by
    intro J
    by_cases h : J ∈ π0
    · rw [htag J h]
      exact BoxIntegral.Box.coe_subset_Icc (π0.le_of_mem h (hS J h).choose_spec.1)
    · have : (fun J => if h : J ∈ π0 then (hS J h).choose else I.upper) J = I.upper := dif_neg h
      rw [this]
      exact I.upper_mem_Icc
  refine ⟨⟨π0, fun J => if h : J ∈ π0 then (hS J h).choose else I.upper, hmem⟩, rfl, ?_, ?_⟩
  · intro J h
    show (fun J => if h : J ∈ π0 then (hS J h).choose else I.upper) J ∈ S
    rw [htag J h]
    exact (hS J h).choose_spec.2
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro J hJ y hy
      have hJ' : J ∈ π0 := hJ
      show y ∈ Metric.closedBall ((fun J => if h : J ∈ π0 then (hS J h).choose else I.upper) J)
        (r ((fun J => if h : J ∈ π0 then (hS J h).choose else I.upper) J))
      rw [htag J hJ', Metric.mem_closedBall]
      have h1 := Metric.dist_le_diam_of_mem (BoxIntegral.Box.isBounded_Icc J) hy
        (BoxIntegral.Box.coe_subset_Icc (hS J hJ').choose_spec.1)
      exact h1.trans ((hd J hJ').trans (hr _ (hS J hJ').choose_spec.2))
    · intro _ J hJ
      have hJ' : J ∈ π0 := hJ
      show (fun J => if h : J ∈ π0 then (hS J h).choose else I.upper) J ∈ BoxIntegral.Box.Icc J
      rw [htag J hJ']
      exact BoxIntegral.Box.coe_subset_Icc (hS J hJ').choose_spec.1
    · intro h
      exact (Bool.false_ne_true h).elim
    · intro h
      exact (Bool.false_ne_true h).elim

/-- Key estimate: the grid boxes of side `1 / n` that meet both `SA` (where `f ≤ p` and the gauge
is at least `1 / n`) and `SB` (where `q ≤ f` and the gauge is at least `1 / n`) have total volume
at most `2 ε / (q - p)`. -/
theorem p423_key (I : BoxIntegral.Box (Fin 2)) (f : (Fin 2 → ℝ) → ℝ)
    (hf : BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Henstock f
      BoxIntegral.BoxAdditiveMap.volume)
    (p q ε : ℝ) (hε : 0 < ε) (n : ℕ) [NeZero n] (SA SB : Set (Fin 2 → ℝ))
    (hA : ∀ x ∈ SA, f x ≤ p ∧ 1 / (n : ℝ) ≤ (hf.convergenceR ε 0 x : ℝ))
    (hB : ∀ y ∈ SB, q ≤ f y ∧ 1 / (n : ℝ) ≤ (hf.convergenceR ε 0 y : ℝ)) :
    (q - p) * MeasureTheory.volume.real
      ((BoxIntegral.unitPartition.prepartition n I).toPrepartition.filter
        (fun J => (∃ x ∈ J, x ∈ SA) ∧ ∃ y ∈ J, y ∈ SB)).iUnion ≤ 2 * ε := by
  classical
  have hmemf : ∀ J, J ∈ (BoxIntegral.unitPartition.prepartition n I).toPrepartition.filter
        (fun J => (∃ x ∈ J, x ∈ SA) ∧ ∃ y ∈ J, y ∈ SB) →
      J ∈ (BoxIntegral.unitPartition.prepartition n I).toPrepartition ∧
        ((∃ x ∈ J, x ∈ SA) ∧ ∃ y ∈ J, y ∈ SB) := fun J hJ =>
    (BoxIntegral.Prepartition.mem_filter _).1 hJ
  generalize hπ0 : (BoxIntegral.unitPartition.prepartition n I).toPrepartition.filter
        (fun J => (∃ x ∈ J, x ∈ SA) ∧ ∃ y ∈ J, y ∈ SB) = π0 at hmemf ⊢
  have hd : ∀ J ∈ π0, Metric.diam (BoxIntegral.Box.Icc J) ≤ 1 / (n : ℝ) := by
    intro J hJ
    obtain ⟨ν, _, rfl⟩ := BoxIntegral.unitPartition.mem_prepartition_iff.1 (hmemf J hJ).1
    exact BoxIntegral.unitPartition.diam_boxIcc n ν
  obtain ⟨πA, hA1, hA2, hA3⟩ := p423_tagged I π0 SA (hf.convergenceR ε 0) (1 / (n : ℝ)) hd
    (fun J hJ => (hmemf J hJ).2.1) (fun x hx => (hA x hx).2)
  obtain ⟨πB, hB1, hB2, hB3⟩ := p423_tagged I π0 SB (hf.convergenceR ε 0) (1 / (n : ℝ)) hd
    (fun J hJ => (hmemf J hJ).2.2) (fun x hx => (hB x hx).2)
  have hbA : πA.boxes = π0.boxes := congrArg BoxIntegral.Prepartition.boxes hA1
  have hbB : πB.boxes = π0.boxes := congrArg BoxIntegral.Prepartition.boxes hB1
  have eA := hf.dist_integralSum_sum_integral_le_of_memBaseSet hε hA3
  have eB := hf.dist_integralSum_sum_integral_le_of_memBaseSet hε hB3
  unfold BoxIntegral.integralSum at eA eB
  rw [hbA, Real.dist_eq, abs_le] at eA
  rw [hbB, Real.dist_eq, abs_le] at eB
  have hvol : ∀ (J : BoxIntegral.Box (Fin 2)) (y : ℝ),
      (BoxIntegral.BoxAdditiveMap.volume J) y =
        MeasureTheory.volume.real (J : Set (Fin 2 → ℝ)) * y := fun J y => rfl
  have hsum : ∑ J ∈ π0.boxes, (q - p) * MeasureTheory.volume.real (J : Set (Fin 2 → ℝ)) ≤
      ∑ J ∈ π0.boxes, ((BoxIntegral.BoxAdditiveMap.volume J) (f (πB.tag J)) -
        (BoxIntegral.BoxAdditiveMap.volume J) (f (πA.tag J))) := by
    apply Finset.sum_le_sum
    intro J hJ
    have hJ' : J ∈ π0 := hJ
    have h1 := (hA _ (hA2 J hJ')).1
    have h2 := (hB _ (hB2 J hJ')).1
    have h3 : 0 ≤ MeasureTheory.volume.real (J : Set (Fin 2 → ℝ)) := MeasureTheory.measureReal_nonneg
    rw [hvol, hvol]
    nlinarith
  rw [Finset.sum_sub_distrib] at hsum
  rw [BoxIntegral.Prepartition.measure_iUnion_toReal, Finset.mul_sum]
  linarith [eA.1, eA.2, eB.1, eB.2]

/-- Measure theory: if `A ⊆ ⋃ a n`, `B ⊆ ⋃ b n` with `a`, `b` increasing sequences of measurable
sets and `μ (a n ∩ b n) ≤ C` for all `n`, then the measurable hulls of `A` and `B` meet in a set
of measure at most `C`. -/
theorem p423_hull {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (A B : Set α)
    (hA : μ A ≠ ⊤) (hB : μ B ≠ ⊤) (a b : ℕ → Set α)
    (ha : ∀ n, MeasurableSet (a n)) (hb : ∀ n, MeasurableSet (b n))
    (ham : Monotone a) (hbm : Monotone b) (hAa : A ⊆ ⋃ n, a n) (hBb : B ⊆ ⋃ n, b n)
    (C : ENNReal) (hC : ∀ n, μ (a n ∩ b n) ≤ C) :
    μ (MeasureTheory.toMeasurable μ A ∩ MeasureTheory.toMeasurable μ B) ≤ C := by
  have hNA : μ (MeasureTheory.toMeasurable μ A ∩ (⋃ n, a n)ᶜ) = 0 := by
    rw [MeasureTheory.Measure.measure_toMeasurable_inter (MeasurableSet.iUnion ha).compl hA,
      ← Set.sdiff_eq, Set.sdiff_eq_empty.2 hAa, MeasureTheory.measure_empty]
  have hNB : μ (MeasureTheory.toMeasurable μ B ∩ (⋃ n, b n)ᶜ) = 0 := by
    rw [MeasureTheory.Measure.measure_toMeasurable_inter (MeasurableSet.iUnion hb).compl hB,
      ← Set.sdiff_eq, Set.sdiff_eq_empty.2 hBb, MeasureTheory.measure_empty]
  have hmono : Monotone (fun n => a n ∩ b n) := fun n m hnm =>
    Set.inter_subset_inter (ham hnm) (hbm hnm)
  have hU : μ (⋃ n, a n ∩ b n) ≤ C := by
    rw [hmono.measure_iUnion]
    exact iSup_le hC
  have hsub : MeasureTheory.toMeasurable μ A ∩ MeasureTheory.toMeasurable μ B ⊆
      ((MeasureTheory.toMeasurable μ A ∩ (⋃ n, a n)ᶜ) ∪
        (MeasureTheory.toMeasurable μ B ∩ (⋃ n, b n)ᶜ)) ∪ ⋃ n, a n ∩ b n := by
    rintro x ⟨hxA, hxB⟩
    by_cases h1 : x ∈ ⋃ n, a n
    · by_cases h2 : x ∈ ⋃ n, b n
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h1
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h2
        exact Or.inr (Set.mem_iUnion.2 ⟨max n k, ham (le_max_left n k) hn,
          hbm (le_max_right n k) hk⟩)
      · exact Or.inl (Or.inr ⟨hxB, h2⟩)
    · exact Or.inl (Or.inl ⟨hxA, h1⟩)
  calc μ (MeasureTheory.toMeasurable μ A ∩ MeasureTheory.toMeasurable μ B)
      ≤ μ (((MeasureTheory.toMeasurable μ A ∩ (⋃ n, a n)ᶜ) ∪
        (MeasureTheory.toMeasurable μ B ∩ (⋃ n, b n)ᶜ)) ∪ ⋃ n, a n ∩ b n) :=
        MeasureTheory.measure_mono hsub
    _ ≤ μ ((MeasureTheory.toMeasurable μ A ∩ (⋃ n, a n)ᶜ) ∪
        (MeasureTheory.toMeasurable μ B ∩ (⋃ n, b n)ᶜ)) + μ (⋃ n, a n ∩ b n) :=
        MeasureTheory.measure_union_le _ _
    _ ≤ (μ (MeasureTheory.toMeasurable μ A ∩ (⋃ n, a n)ᶜ) +
        μ (MeasureTheory.toMeasurable μ B ∩ (⋃ n, b n)ᶜ)) + μ (⋃ n, a n ∩ b n) :=
        add_le_add_left (MeasureTheory.measure_union_le _ _) _
    _ ≤ C := by rw [hNA, hNB, add_zero, zero_add]; exact hU

/-- The union of the grid boxes of side `1 / n` in `I` that meet `S`. -/
noncomputable def p423_U (n : ℕ) [NeZero n] (I : BoxIntegral.Box (Fin 2))
    (S : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ) :=
  ((BoxIntegral.unitPartition.prepartition n I).toPrepartition.filter
    (fun J => ∃ x ∈ J, x ∈ S)).iUnion

theorem p423_U_meas (n : ℕ) [NeZero n] (I : BoxIntegral.Box (Fin 2)) (S : Set (Fin 2 → ℝ)) :
    MeasurableSet (p423_U n I S) := by
  unfold p423_U
  rw [BoxIntegral.Prepartition.iUnion_def']
  exact Finset.measurableSet_biUnion _ (fun J _ => J.measurableSet_coe)

theorem p423_U_sub (n : ℕ) [NeZero n] (I : BoxIntegral.Box (Fin 2))
    (hI : BoxIntegral.hasIntegralVertices I) (S : Set (Fin 2 → ℝ)) (hS : ∀ x ∈ S, x ∈ I) :
    S ⊆ p423_U n I S := by
  intro x hx
  obtain ⟨J, hJ, hxJ⟩ := BoxIntegral.unitPartition.prepartition_isPartition n hI x (hS x hx)
  unfold p423_U
  rw [BoxIntegral.Prepartition.mem_iUnion]
  exact ⟨J, (BoxIntegral.Prepartition.mem_filter _).2 ⟨hJ, x, hxJ, hx⟩, hxJ⟩

theorem p423_U_inter (n : ℕ) [NeZero n] (I : BoxIntegral.Box (Fin 2))
    (SA SB : Set (Fin 2 → ℝ)) :
    p423_U n I SA ∩ p423_U n I SB ⊆
      ((BoxIntegral.unitPartition.prepartition n I).toPrepartition.filter
        (fun J => (∃ x ∈ J, x ∈ SA) ∧ ∃ y ∈ J, y ∈ SB)).iUnion := by
  rintro x ⟨h1, h2⟩
  unfold p423_U at h1 h2
  rw [BoxIntegral.Prepartition.mem_iUnion] at h1 h2 ⊢
  obtain ⟨J1, hJ1, hx1⟩ := h1
  obtain ⟨J2, hJ2, hx2⟩ := h2
  have m1 := (BoxIntegral.Prepartition.mem_filter _).1 hJ1
  have m2 := (BoxIntegral.Prepartition.mem_filter _).1 hJ2
  have heq : J1 = J2 := BoxIntegral.Prepartition.eq_of_mem_of_mem _ m1.1 m2.1 hx1 hx2
  subst heq
  exact ⟨J1, (BoxIntegral.Prepartition.mem_filter _).2 ⟨m1.1, m1.2, m2.2⟩, hx1⟩

/-- For `p < q` the measurable hulls of `{f < p}` and `{q < f}` (inside `I`) meet in a null set. -/
theorem p423_null (I : BoxIntegral.Box (Fin 2)) (hI : BoxIntegral.hasIntegralVertices I)
    (f : (Fin 2 → ℝ) → ℝ)
    (hf : BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Henstock f
      BoxIntegral.BoxAdditiveMap.volume) (p q : ℝ) (hpq : p < q) :
    MeasureTheory.volume
      (MeasureTheory.toMeasurable MeasureTheory.volume {x : Fin 2 → ℝ | x ∈ I ∧ f x < p} ∩
        MeasureTheory.toMeasurable MeasureTheory.volume {x : Fin 2 → ℝ | x ∈ I ∧ q < f x}) = 0 := by
  have hfin : ∀ S : Set (Fin 2 → ℝ), (∀ x ∈ S, x ∈ I) →
      MeasureTheory.volume S ≠ ⊤ := fun S hS =>
    ((MeasureTheory.measure_mono (fun x hx => hS x hx)).trans_lt
      (I.measure_coe_lt_top MeasureTheory.volume)).ne
  have hqp : 0 < q - p := sub_pos.2 hpq
  apply nonpos_iff_eq_zero.1
  apply ENNReal.le_of_forall_pos_le_add
  intro e he _
  rw [zero_add]
  have hε : 0 < (e : ℝ) * (q - p) / 2 := by
    have : (0 : ℝ) < e := NNReal.coe_pos.2 he
    positivity
  generalize hεdef : (e : ℝ) * (q - p) / 2 = ε at hε
  let SA : ℕ → Set (Fin 2 → ℝ) := fun j =>
    {x | x ∈ I ∧ f x < p ∧ 1 / ((j + 1 : ℕ) : ℝ) ≤ (hf.convergenceR ε 0 x : ℝ)}
  let SB : ℕ → Set (Fin 2 → ℝ) := fun j =>
    {x | x ∈ I ∧ q < f x ∧ 1 / ((j + 1 : ℕ) : ℝ) ≤ (hf.convergenceR ε 0 x : ℝ)}
  have hSAI : ∀ j, ∀ x ∈ SA j, x ∈ I := fun j x hx => hx.1
  have hSBI : ∀ j, ∀ x ∈ SB j, x ∈ I := fun j x hx => hx.1
  have hSAm : ∀ n j, n ≤ j → SA n ⊆ SA j := by
    intro n j hnj x hx
    refine ⟨hx.1, hx.2.1, le_trans ?_ hx.2.2⟩
    apply one_div_le_one_div_of_le
    · exact_mod_cast Nat.succ_pos n
    · exact_mod_cast Nat.succ_le_succ hnj
  have hSBm : ∀ n j, n ≤ j → SB n ⊆ SB j := by
    intro n j hnj x hx
    refine ⟨hx.1, hx.2.1, le_trans ?_ hx.2.2⟩
    apply one_div_le_one_div_of_le
    · exact_mod_cast Nat.succ_pos n
    · exact_mod_cast Nat.succ_le_succ hnj
  let a : ℕ → Set (Fin 2 → ℝ) := fun n => ⋂ j, ⋂ (_ : n ≤ j), p423_U (j + 1) I (SA j)
  let b : ℕ → Set (Fin 2 → ℝ) := fun n => ⋂ j, ⋂ (_ : n ≤ j), p423_U (j + 1) I (SB j)
  have ha : ∀ n, MeasurableSet (a n) := fun n =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => p423_U_meas (j + 1) I (SA j)
  have hb : ∀ n, MeasurableSet (b n) := fun n =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => p423_U_meas (j + 1) I (SB j)
  have ham : Monotone a := by
    intro n m hnm x hx
    simp only [a, Set.mem_iInter] at hx ⊢
    exact fun j hj => hx j (le_trans hnm hj)
  have hbm : Monotone b := by
    intro n m hnm x hx
    simp only [b, Set.mem_iInter] at hx ⊢
    exact fun j hj => hx j (le_trans hnm hj)
  have hAa : {x : Fin 2 → ℝ | x ∈ I ∧ f x < p} ⊆ ⋃ n, a n := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) (hf.convergenceR ε 0 x).2
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    simp only [a, Set.mem_iInter]
    intro j hj
    apply p423_U_sub (j + 1) I hI (SA j) (hSAI j)
    apply hSAm n j hj
    refine ⟨hx.1, hx.2, ?_⟩
    push_cast
    exact hn.le
  have hBb : {x : Fin 2 → ℝ | x ∈ I ∧ q < f x} ⊆ ⋃ n, b n := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) (hf.convergenceR ε 0 x).2
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    simp only [b, Set.mem_iInter]
    intro j hj
    apply p423_U_sub (j + 1) I hI (SB j) (hSBI j)
    apply hSBm n j hj
    refine ⟨hx.1, hx.2, ?_⟩
    push_cast
    exact hn.le
  have hC : ∀ n, MeasureTheory.volume (a n ∩ b n) ≤ (e : ENNReal) := by
    intro n
    have h1 : a n ∩ b n ⊆ p423_U (n + 1) I (SA n) ∩ p423_U (n + 1) I (SB n) := by
      rintro x ⟨hxa, hxb⟩
      simp only [a, b, Set.mem_iInter] at hxa hxb
      exact ⟨hxa n le_rfl, hxb n le_rfl⟩
    have h2 := h1.trans (p423_U_inter (n + 1) I (SA n) (SB n))
    have h3 := p423_key I f hf p q ε hε (n + 1) (SA n) (SB n)
      (fun x hx => ⟨hx.2.1.le, hx.2.2⟩) (fun x hx => ⟨hx.2.1.le, hx.2.2⟩)
    refine (MeasureTheory.measure_mono h2).trans ?_
    have hne : MeasureTheory.volume
        ((BoxIntegral.unitPartition.prepartition (n + 1) I).toPrepartition.filter
          (fun J => (∃ x ∈ J, x ∈ SA n) ∧ ∃ y ∈ J, y ∈ SB n)).iUnion ≠ ⊤ :=
      hfin _ (fun x hx => BoxIntegral.Prepartition.iUnion_subset _ hx)
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.le_ofReal_iff_toReal_le hne (NNReal.coe_nonneg e)]
    rw [MeasureTheory.measureReal_def] at h3
    rw [← hεdef] at h3
    nlinarith
  exact p423_hull MeasureTheory.volume _ _ (hfin _ (fun x hx => hx.1)) (hfin _ (fun x hx => hx.1))
    a b ha hb ham hbm hAa hBb e hC

/-- A nonnegative Henstock integrable function is almost everywhere measurable on the box. -/
theorem p423_aemeas (I : BoxIntegral.Box (Fin 2)) (hI : BoxIntegral.hasIntegralVertices I)
    (f : (Fin 2 → ℝ) → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hf : BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Henstock f
      BoxIntegral.BoxAdditiveMap.volume) :
    AEMeasurable f (MeasureTheory.volume.restrict (I : Set (Fin 2 → ℝ))) := by
  have h1 : AEMeasurable (fun x => ENNReal.ofReal (f x))
      (MeasureTheory.volume.restrict (I : Set (Fin 2 → ℝ))) := by
    apply ENNReal.aemeasurable_of_exist_almost_disjoint_supersets
    intro p q hpq
    have hmI : MeasurableSet ((I : Set (Fin 2 → ℝ))ᶜ) := I.measurableSet_coe.compl
    refine ⟨MeasureTheory.toMeasurable MeasureTheory.volume
        {x : Fin 2 → ℝ | x ∈ I ∧ f x < (p : ℝ)} ∪ (I : Set (Fin 2 → ℝ))ᶜ,
      MeasureTheory.toMeasurable MeasureTheory.volume
        {x : Fin 2 → ℝ | x ∈ I ∧ (q : ℝ) < f x} ∪ (I : Set (Fin 2 → ℝ))ᶜ,
      (MeasureTheory.measurableSet_toMeasurable _ _).union hmI,
      (MeasureTheory.measurableSet_toMeasurable _ _).union hmI, ?_, ?_, ?_⟩
    · intro x hx
      by_cases hxI : x ∈ I
      · exact Or.inl (MeasureTheory.subset_toMeasurable _ _
          ⟨hxI, (ENNReal.ofReal_lt_coe_iff (hf0 x)).1 hx⟩)
      · exact Or.inr hxI
    · intro x hx
      by_cases hxI : x ∈ I
      · have hx' : ENNReal.ofReal (q : ℝ) < ENNReal.ofReal (f x) := by
          rw [ENNReal.ofReal_coe_nnreal]
          exact hx
        exact Or.inl (MeasureTheory.subset_toMeasurable _ _
          ⟨hxI, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg q)).1 hx'⟩)
      · exact Or.inr hxI
    · rw [MeasureTheory.Measure.restrict_apply
        (((MeasureTheory.measurableSet_toMeasurable _ _).union hmI).inter
          ((MeasureTheory.measurableSet_toMeasurable _ _).union hmI))]
      refine MeasureTheory.measure_mono_null ?_
        (p423_null I hI f hf (p : ℝ) (q : ℝ) (NNReal.coe_lt_coe.2 hpq))
      rintro x ⟨⟨h1 | h1, h2 | h2⟩, h3⟩
      · exact ⟨h1, h2⟩
      · exact absurd h3 h2
      · exact absurd h3 h1
      · exact absurd h3 h1
  have h2 := h1.ennreal_toReal
  have h3 : (fun x => (ENNReal.ofReal (f x)).toReal) = f :=
    funext fun x => ENNReal.toReal_ofReal (hf0 x)
  rw [h3] at h2
  exact h2

/-- The truncations `min f N` are Lebesgue integrable on the box, with integral at most the
Henstock integral of `f`. -/
theorem p423_trunc (I : BoxIntegral.Box (Fin 2)) (f : (Fin 2 → ℝ) → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hf : BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Henstock f
      BoxIntegral.BoxAdditiveMap.volume)
    (hm : AEMeasurable f (MeasureTheory.volume.restrict (I : Set (Fin 2 → ℝ)))) (N : ℕ) :
    MeasureTheory.IntegrableOn (fun x => min (f x) (N : ℝ)) (I : Set (Fin 2 → ℝ))
        MeasureTheory.volume ∧
      ∫ x in (I : Set (Fin 2 → ℝ)), min (f x) (N : ℝ) ≤
        BoxIntegral.integral I BoxIntegral.IntegrationParams.Henstock f
          BoxIntegral.BoxAdditiveMap.volume := by
  have hg : MeasureTheory.IntegrableOn (fun x => min (f x) (N : ℝ)) (I : Set (Fin 2 → ℝ))
      MeasureTheory.volume := by
    refine MeasureTheory.IntegrableOn.of_bound (I.measure_coe_lt_top MeasureTheory.volume)
      (hm.min aemeasurable_const).aestronglyMeasurable (N : ℝ) (MeasureTheory.ae_of_all _ ?_)
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hf0 x) (Nat.cast_nonneg N))]
    exact min_le_right _ _
  refine ⟨hg, ?_⟩
  have hbox := hg.hasBoxIntegral BoxIntegral.IntegrationParams.Henstock rfl
  have hf' : BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Henstock f
      (MeasureTheory.volume : MeasureTheory.Measure (Fin 2 → ℝ)).toBoxAdditive.toSMul := hf
  have hnn := BoxIntegral.integral_nonneg (I := I) (l := BoxIntegral.IntegrationParams.Henstock)
    (g := f - fun x => min (f x) (N : ℝ))
    (fun x _ => sub_nonneg.2 (min_le_left (f x) (N : ℝ)))
    (MeasureTheory.volume : MeasureTheory.Measure (Fin 2 → ℝ))
  rw [BoxIntegral.integral_sub hf' hbox.integrable, hbox.integral_eq] at hnn
  have hdef : BoxIntegral.integral I BoxIntegral.IntegrationParams.Henstock f
      BoxIntegral.BoxAdditiveMap.volume =
    BoxIntegral.integral I BoxIntegral.IntegrationParams.Henstock f
      (MeasureTheory.volume : MeasureTheory.Measure (Fin 2 → ℝ)).toBoxAdditive.toSMul := rfl
  rw [hdef]
  linarith

/-- A nonnegative Henstock integrable function is Lebesgue integrable on the box. -/
theorem p423_int (I : BoxIntegral.Box (Fin 2)) (hI : BoxIntegral.hasIntegralVertices I)
    (f : (Fin 2 → ℝ) → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hf : BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Henstock f
      BoxIntegral.BoxAdditiveMap.volume) :
    MeasureTheory.IntegrableOn f (I : Set (Fin 2 → ℝ)) MeasureTheory.volume := by
  have hm := p423_aemeas I hI f hf0 hf
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [MeasureTheory.hasFiniteIntegral_iff_ofReal (MeasureTheory.ae_of_all _ hf0)]
  have hsup : ∀ x, ENNReal.ofReal (f x) = ⨆ N : ℕ, ENNReal.ofReal (min (f x) (N : ℝ)) := by
    intro x
    apply le_antisymm
    · obtain ⟨N, hN⟩ := exists_nat_ge (f x)
      refine le_iSup_of_le N ?_
      rw [min_eq_left hN]
    · exact iSup_le fun N => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  rw [MeasureTheory.lintegral_congr hsup,
    MeasureTheory.lintegral_iSup' (fun N => (hm.min aemeasurable_const).ennreal_ofReal)
      (MeasureTheory.ae_of_all _ fun x N M hNM =>
        ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.2 hNM)))]
  refine lt_of_le_of_lt (iSup_le fun N => ?_)
    (ENNReal.ofReal_lt_top (r := BoxIntegral.integral I BoxIntegral.IntegrationParams.Henstock f
      BoxIntegral.BoxAdditiveMap.volume))
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (p423_trunc I f hf0 hf hm N).1
    (MeasureTheory.ae_of_all _ fun x => le_min (hf0 x) (Nat.cast_nonneg N))]
  exact ENNReal.ofReal_le_ofReal (p423_trunc I f hf0 hf hm N).2

end Mo52732Corrected

open OMA.S_mo_52732 Mo52732Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_52732.main := by
  have hIcc : (unitSquare : Set (Fin 2 → ℝ)) =ᵐ[MeasureTheory.volume]
      Set.Icc (0 : Fin 2 → ℝ) 1 := BoxIntegral.Box.coe_ae_eq_Icc (I := unitSquare)
  have hV : BoxIntegral.hasIntegralVertices unitSquare :=
    ⟨fun _ => 0, fun _ => 1, fun _ => Int.cast_zero.symm, fun _ => Int.cast_one.symm⟩
  constructor
  · intro f _ hfi
    have h1 : MeasureTheory.IntegrableOn f (unitSquare : Set (Fin 2 → ℝ)) MeasureTheory.volume :=
      hfi.congr_set_ae hIcc
    have h2 := h1.hasBoxIntegral BoxIntegral.IntegrationParams.Henstock rfl
    rw [MeasureTheory.setIntegral_congr_set hIcc] at h2
    exact h2
  · intro f hf0 hf
    exact (p423_int unitSquare hV f hf0 hf).congr_set_ae hIcc.symm
