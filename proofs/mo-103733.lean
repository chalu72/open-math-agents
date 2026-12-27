import OMAStatements.S_mo_103733

import Mathlib

/-!
# Conjugation-invariant and quasi-invariant identity neighbourhoods; the modular function decides the overlap property

The criterion and the construction are from a comment by ckpxgfnksd-max in issue 233157.
Write c for the factor with μ(gEg⁻¹) = c μ(E). If c < 1 the overlap is at most c μ(V), so the property fails
for ε < 1 - c. If c ≥ 1, take an open W of finite measure whose first N conjugates by g⁻¹ lie in U, and let
V_k be the union of the first k + 1 of these conjugates. Their measures grow at most linearly in k, so for
some k < N the ratio μ(V_(k+1)) / μ(V_k) is below 1 + ε/c; since V_k minus its conjugate by g lies in the
conjugate of V_(k+1) minus V_k, the part of V_k outside gV_kg⁻¹ has measure below ε μ(V_k).
First part: the tube lemma for (k, x) ↦ k x k⁻¹ over the compact subgroup. Second part: inclusion and the
scaling of Haar measure under conjugation.
-/

namespace Mo103733Corrected
open OMA.S_mo_103733 MeasureTheory

-- MODULE 1: conjugation scales Haar measure by the modular function; the second conjunct
theorem p461_conj_image {G : Type} [Group G] (g : G) (E : Set G) :
    (fun x => g * x * g⁻¹) '' E = (fun x => g⁻¹ * x * g) ⁻¹' E := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h : g⁻¹ * (g * x * g⁻¹) * g = x := by group
    show g⁻¹ * (g * x * g⁻¹) * g ∈ E
    rw [h]
    exact hx
  · intro hy
    exact ⟨g⁻¹ * y * g, hy, by group⟩

theorem p461_conj_measure {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : MeasureTheory.Measure G) [MeasureTheory.Measure.IsHaarMeasure μ] [MeasureTheory.Measure.InnerRegular μ]
    (g : G) (E : Set G) (hE : MeasurableSet E) :
    μ ((fun x => g * x * g⁻¹) '' E) = (MeasureTheory.Measure.modularCharacterFun g : ENNReal) * μ E := by
  rw [p461_conj_image]
  have h1 : (fun x => g⁻¹ * x * g) ⁻¹' E = (fun x => g⁻¹ * x) ⁻¹' ((fun x => x * g) ⁻¹' E) := rfl
  rw [h1, MeasureTheory.measure_preimage_mul]
  have h2 : MeasureTheory.Measure.map (fun x => x * g) μ E = μ ((fun x => x * g) ⁻¹' E) :=
    MeasureTheory.Measure.map_apply (measurable_mul_const g) hE
  rw [← h2, MeasureTheory.Measure.map_right_mul_eq_modularCharacterFun_smul μ g]
  exact MeasureTheory.Measure.nnreal_smul_coe_apply _ μ E

theorem p461_c2 (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : MeasureTheory.Measure G) [MeasureTheory.Measure.IsHaarMeasure μ] [MeasureTheory.Measure.InnerRegular μ]
    (g : G) (ε : ENNReal) (V : Set G) (hV : MeasurableSet V)
    (h : (MeasureTheory.Measure.modularCharacterFun g : ENNReal) < 1 - ε) :
    ¬ (1 - ε) * μ V < μ (V ∩ ((fun x => g * x * g⁻¹) '' V)) := by
  rw [not_lt]
  calc μ (V ∩ ((fun x => g * x * g⁻¹) '' V)) ≤ μ ((fun x => g * x * g⁻¹) '' V) :=
        MeasureTheory.measure_mono Set.inter_subset_right
    _ = (MeasureTheory.Measure.modularCharacterFun g : ENNReal) * μ V := p461_conj_measure μ g V hV
    _ ≤ (1 - ε) * μ V := mul_le_mul' (le_of_lt h) (le_refl _)

-- MODULE 2: the first conjunct (tube lemma over the compact subgroup)
theorem p461_c1 (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup G) (hK : IsCompact (K : Set G)) (U : Set G) (hU : U ∈ nhds (1 : G)) :
    ∃ V : Set G, IsOpen V ∧ 1 ∈ V ∧ V ⊆ U ∧ ∀ g ∈ K, (fun x => g * x * g⁻¹) '' V = V := by
  have hcont : Continuous (fun p : G × G => p.1 * p.2 * p.1⁻¹) := by fun_prop
  have hn : IsOpen ((fun p : G × G => p.1 * p.2 * p.1⁻¹) ⁻¹' interior U) := isOpen_interior.preimage hcont
  have hp : (K : Set G) ×ˢ ({1} : Set G) ⊆ (fun p : G × G => p.1 * p.2 * p.1⁻¹) ⁻¹' interior U := by
    rintro ⟨k, x⟩ ⟨hk, hx⟩
    have hx1 : x = 1 := hx
    have h4 : k * x * k⁻¹ = 1 := by rw [hx1]; group
    show k * x * k⁻¹ ∈ interior U
    rw [h4]
    exact mem_interior_iff_mem_nhds.mpr hU
  obtain ⟨u, v, hu, hv, hKu, h1v, huv⟩ := generalized_tube_lemma hK isCompact_singleton hn hp
  refine ⟨⋃ k ∈ (K : Set G), (fun y => k⁻¹ * y * k) ⁻¹' v, ?_, ?_, ?_, ?_⟩
  · exact isOpen_biUnion (fun k _ => hv.preimage (by fun_prop))
  · refine Set.mem_iUnion₂.mpr ⟨1, K.one_mem, ?_⟩
    have h4 : (1 : G)⁻¹ * 1 * 1 = 1 := by group
    show (1 : G)⁻¹ * 1 * 1 ∈ v
    rw [h4]
    exact h1v rfl
  · intro y hy
    obtain ⟨k, hk, hkv⟩ := Set.mem_iUnion₂.mp hy
    have h2 : (k, k⁻¹ * y * k) ∈ u ×ˢ v := ⟨hKu hk, hkv⟩
    have h5 : k * (k⁻¹ * y * k) * k⁻¹ ∈ interior U := huv h2
    have h4 : k * (k⁻¹ * y * k) * k⁻¹ = y := by group
    rw [h4] at h5
    exact interior_subset h5
  · intro g hg
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨k, hk, hkv⟩ := Set.mem_iUnion₂.mp hx
      refine Set.mem_iUnion₂.mpr ⟨g * k, K.mul_mem hg hk, ?_⟩
      have h4 : (g * k)⁻¹ * (g * x * g⁻¹) * (g * k) = k⁻¹ * x * k := by group
      show (g * k)⁻¹ * (g * x * g⁻¹) * (g * k) ∈ v
      rw [h4]
      exact hkv
    · intro hy
      obtain ⟨k, hk, hkv⟩ := Set.mem_iUnion₂.mp hy
      refine ⟨g⁻¹ * y * g, Set.mem_iUnion₂.mpr ⟨g⁻¹ * k, K.mul_mem (K.inv_mem hg) hk, ?_⟩, by group⟩
      have h4 : (g⁻¹ * k)⁻¹ * (g⁻¹ * y * g) * (g⁻¹ * k) = k⁻¹ * y * k := by group
      show (g⁻¹ * k)⁻¹ * (g⁻¹ * y * g) * (g⁻¹ * k) ∈ v
      rw [h4]
      exact hkv

-- MODULE 3: real arithmetic (growth of (1 + η)^N against N + 1, multiplicative pigeonhole)
theorem p461_R1 (η : ℝ) (hη : 0 < η) : ∃ N : ℕ, ((N : ℝ) + 1) < (1 + η) ^ N := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / η ^ 2)
  refine ⟨2 * M, ?_⟩
  have hη2 : 0 < η ^ 2 := pow_pos hη 2
  have h1 : 2 < (M : ℝ) * η ^ 2 := by
    rw [div_lt_iff₀ hη2] at hM
    exact hM
  have hMpos : 0 < (M : ℝ) := by
    by_contra h
    have h' : (M : ℝ) ≤ 0 := not_lt.mp h
    nlinarith
  have h2 : 1 + (M : ℝ) * η ≤ (1 + η) ^ M := one_add_mul_le_pow (by linarith) M
  have h3 : (1 + (M : ℝ) * η) ^ 2 ≤ ((1 + η) ^ M) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h4 : ((1 + η) ^ M) ^ 2 = (1 + η) ^ (2 * M) := by rw [← pow_mul, mul_comm]
  rw [← h4]
  push_cast
  nlinarith [mul_pos hMpos hη, mul_pos hMpos (sub_pos.mpr h1)]

theorem p461_R2 (η : ℝ) (N : ℕ) (hN : ((N : ℝ) + 1) < (1 + η) ^ N) (hη : 0 < η) (a : ℕ → ℝ) (h0 : 0 < a 0)
    (hN2 : a N ≤ ((N : ℝ) + 1) * a 0) : ∃ k, k < N ∧ a (k + 1) < (1 + η) * a k := by
  by_contra hcon0
  have hcon : ∀ k, k < N → (1 + η) * a k ≤ a (k + 1) := fun k hk => not_lt.mp (fun h => hcon0 ⟨k, hk, h⟩)
  have key : ∀ k, k ≤ N → (1 + η) ^ k * a 0 ≤ a k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [pow_zero, one_mul]
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := hcon k hk
      calc (1 + η) ^ (k + 1) * a 0 = (1 + η) * ((1 + η) ^ k * a 0) := by ring
        _ ≤ (1 + η) * a k := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ ≤ a (k + 1) := h2
  have h3 := key N le_rfl
  have h4 := mul_lt_mul_of_pos_right hN h0
  linarith

-- MODULE 4: the sets A_j = β^j W, V_k = ⋃_{j ≤ k} A_j and their measures
def p461_A {G : Type} [Group G] (g : G) (W : Set G) (j : ℕ) : Set G :=
  (fun x => g ^ j * x * (g ^ j)⁻¹) ⁻¹' W

def p461_V {G : Type} [Group G] (g : G) (W : Set G) (k : ℕ) : Set G :=
  ⋃ j ∈ Finset.range (k + 1), p461_A g W j

def p461_W {G : Type} [Group G] (g : G) (U0 : Set G) (N : ℕ) : Set G :=
  ⋂ j ∈ Finset.range (N + 1), (fun y => (g ^ j)⁻¹ * y * g ^ j) ⁻¹' U0

theorem p461_A_open {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (g : G) (W : Set G)
    (hW : IsOpen W) (j : ℕ) : IsOpen (p461_A g W j) :=
  hW.preimage (by fun_prop)

theorem p461_V_open {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (g : G) (W : Set G)
    (hW : IsOpen W) (k : ℕ) : IsOpen (p461_V g W k) :=
  isOpen_biUnion (fun j _ => p461_A_open g W hW j)

theorem p461_W_open {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (g : G) (U0 : Set G)
    (hU0 : IsOpen U0) (N : ℕ) : IsOpen (p461_W g U0 N) :=
  isOpen_biInter_finset (fun j _ => hU0.preimage (by fun_prop))

theorem p461_one_mem_W {G : Type} [Group G] (g : G) (U0 : Set G) (h1 : (1 : G) ∈ U0) (N : ℕ) :
    (1 : G) ∈ p461_W g U0 N := by
  refine Set.mem_iInter₂.mpr (fun j _ => ?_)
  have h4 : (g ^ j)⁻¹ * 1 * g ^ j = 1 := by group
  show (g ^ j)⁻¹ * 1 * g ^ j ∈ U0
  rw [h4]
  exact h1

theorem p461_W_sub {G : Type} [Group G] (g : G) (U0 : Set G) (N : ℕ) : p461_W g U0 N ⊆ U0 := by
  intro y hy
  have h := Set.mem_iInter₂.mp hy 0 (Finset.mem_range.mpr (Nat.succ_pos N))
  have h4 : (g ^ 0)⁻¹ * y * g ^ 0 = y := by group
  have h5 : (g ^ 0)⁻¹ * y * g ^ 0 ∈ U0 := h
  rw [h4] at h5
  exact h5

theorem p461_A_sub {G : Type} [Group G] (g : G) (U0 : Set G) (N j : ℕ) (hj : j ≤ N) :
    p461_A g (p461_W g U0 N) j ⊆ U0 := by
  intro x hx
  have hx' : g ^ j * x * (g ^ j)⁻¹ ∈ p461_W g U0 N := hx
  have h := Set.mem_iInter₂.mp hx' j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have h4 : (g ^ j)⁻¹ * (g ^ j * x * (g ^ j)⁻¹) * g ^ j = x := by group
  have h5 : (g ^ j)⁻¹ * (g ^ j * x * (g ^ j)⁻¹) * g ^ j ∈ U0 := h
  rw [h4] at h5
  exact h5

theorem p461_V_sub {G : Type} [Group G] (g : G) (U0 : Set G) (N k : ℕ) (hk : k ≤ N) :
    p461_V g (p461_W g U0 N) k ⊆ U0 := by
  intro x hx
  obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx
  exact p461_A_sub g U0 N j (le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hk) hxj

theorem p461_W_sub_V {G : Type} [Group G] (g : G) (W : Set G) (k : ℕ) : W ⊆ p461_V g W k := by
  intro x hx
  refine Set.mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), ?_⟩
  have h4 : g ^ 0 * x * (g ^ 0)⁻¹ = x := by group
  show g ^ 0 * x * (g ^ 0)⁻¹ ∈ W
  rw [h4]
  exact hx

theorem p461_V_mono {G : Type} [Group G] (g : G) (W : Set G) (k : ℕ) : p461_V g W k ⊆ p461_V g W (k + 1) := by
  intro x hx
  obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), hxj⟩

theorem p461_one_le_pow {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (g : G) (hc : 1 ≤ MeasureTheory.Measure.modularCharacterFun g) (j : ℕ) :
    1 ≤ MeasureTheory.Measure.modularCharacterFun (g ^ j) := by
  induction j with
  | zero =>
    rw [pow_zero, MeasureTheory.Measure.modularCharacterFun_map_one]
  | succ j ih =>
    rw [pow_succ, MeasureTheory.Measure.modularCharacterFun_map_mul]
    exact one_le_mul_of_one_le_of_one_le ih hc

theorem p461_A_measure {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : MeasureTheory.Measure G) [MeasureTheory.Measure.IsHaarMeasure μ] [MeasureTheory.Measure.InnerRegular μ]
    (g : G) (hc : 1 ≤ MeasureTheory.Measure.modularCharacterFun g) (W : Set G) (hW : IsOpen W) (j : ℕ) :
    μ (p461_A g W j) ≤ μ W := by
  have him : (fun x => g ^ j * x * (g ^ j)⁻¹) '' (p461_A g W j) = W := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      have h4 : g ^ j * ((g ^ j)⁻¹ * y * g ^ j) * (g ^ j)⁻¹ = y := by group
      refine ⟨(g ^ j)⁻¹ * y * g ^ j, ?_, h4⟩
      show g ^ j * ((g ^ j)⁻¹ * y * g ^ j) * (g ^ j)⁻¹ ∈ W
      rw [h4]
      exact hy
  have hm := p461_conj_measure μ (g ^ j) (p461_A g W j) (p461_A_open g W hW j).measurableSet
  rw [him] at hm
  rw [hm]
  have h1 : (1 : ENNReal) ≤ (MeasureTheory.Measure.modularCharacterFun (g ^ j) : ENNReal) :=
    ENNReal.one_le_coe_iff.mpr (p461_one_le_pow g hc j)
  calc μ (p461_A g W j) = 1 * μ (p461_A g W j) := (one_mul _).symm
    _ ≤ (MeasureTheory.Measure.modularCharacterFun (g ^ j) : ENNReal) * μ (p461_A g W j) := mul_le_mul' h1 (le_refl _)

theorem p461_V_measure {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : MeasureTheory.Measure G) [MeasureTheory.Measure.IsHaarMeasure μ] [MeasureTheory.Measure.InnerRegular μ]
    (g : G) (hc : 1 ≤ MeasureTheory.Measure.modularCharacterFun g) (W : Set G) (hW : IsOpen W) (k : ℕ) :
    μ (p461_V g W k) ≤ ((k : ENNReal) + 1) * μ W := by
  calc μ (p461_V g W k) ≤ ∑ j ∈ Finset.range (k + 1), μ (p461_A g W j) :=
        MeasureTheory.measure_biUnion_finset_le (Finset.range (k + 1)) (p461_A g W)
    _ ≤ ∑ _j ∈ Finset.range (k + 1), μ W := Finset.sum_le_sum (fun j _ => p461_A_measure μ g hc W hW j)
    _ = ((k : ENNReal) + 1) * μ W := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem p461_key {G : Type} [Group G] (g : G) (W : Set G) (k : ℕ) :
    p461_V g W k \ ((fun x => g * x * g⁻¹) '' p461_V g W k) ⊆
      (fun x => g * x * g⁻¹) '' (p461_V g W (k + 1) \ p461_V g W k) := by
  rintro x ⟨hx, hnx⟩
  have hax : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
  refine ⟨g⁻¹ * x * g, ⟨?_, ?_⟩, hax⟩
  · obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx
    refine Set.mem_iUnion₂.mpr ⟨j + 1, Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hj)), ?_⟩
    have h4 : g ^ (j + 1) * (g⁻¹ * x * g) * (g ^ (j + 1))⁻¹ = g ^ j * x * (g ^ j)⁻¹ := by
      rw [pow_succ]
      group
    show g ^ (j + 1) * (g⁻¹ * x * g) * (g ^ (j + 1))⁻¹ ∈ W
    rw [h4]
    exact hxj
  · intro hy
    exact hnx ⟨g⁻¹ * x * g, hy, hax⟩

theorem p461_est {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : MeasureTheory.Measure G) [MeasureTheory.Measure.IsHaarMeasure μ] [MeasureTheory.Measure.InnerRegular μ]
    (g : G) (W : Set G) (hW : IsOpen W) (k : ℕ) :
    μ (p461_V g W k) ≤ μ (p461_V g W k ∩ ((fun x => g * x * g⁻¹) '' p461_V g W k)) +
      (MeasureTheory.Measure.modularCharacterFun g : ENNReal) * μ (p461_V g W (k + 1) \ p461_V g W k) := by
  have hm : MeasurableSet (p461_V g W (k + 1) \ p461_V g W k) :=
    (p461_V_open g W hW (k + 1)).measurableSet.diff (p461_V_open g W hW k).measurableSet
  calc μ (p461_V g W k) ≤ μ (p461_V g W k ∩ ((fun x => g * x * g⁻¹) '' p461_V g W k)) +
        μ (p461_V g W k \ ((fun x => g * x * g⁻¹) '' p461_V g W k)) :=
        MeasureTheory.measure_le_inter_add_sdiff μ _ _
    _ ≤ μ (p461_V g W k ∩ ((fun x => g * x * g⁻¹) '' p461_V g W k)) +
        μ ((fun x => g * x * g⁻¹) '' (p461_V g W (k + 1) \ p461_V g W k)) :=
        add_le_add (le_refl _) (MeasureTheory.measure_mono (p461_key g W k))
    _ = μ (p461_V g W k ∩ ((fun x => g * x * g⁻¹) '' p461_V g W k)) +
        (MeasureTheory.Measure.modularCharacterFun g : ENNReal) * μ (p461_V g W (k + 1) \ p461_V g W k) := by
        rw [p461_conj_measure μ g _ hm]

theorem p461_split {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : MeasureTheory.Measure G) (g : G) (W : Set G) (hW : IsOpen W) (k : ℕ) :
    μ (p461_V g W (k + 1) \ p461_V g W k) + μ (p461_V g W k) = μ (p461_V g W (k + 1)) := by
  have h := MeasureTheory.measure_sdiff_add_inter (μ := μ) (p461_V g W (k + 1)) (p461_V_open g W hW k).measurableSet
  rw [Set.inter_eq_self_of_subset_right (p461_V_mono g W k)] at h
  exact h

-- MODULE 5: the third conjunct
theorem p461_fwd_small (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : MeasureTheory.Measure G) [MeasureTheory.Measure.IsHaarMeasure μ] [MeasureTheory.Measure.InnerRegular μ]
    (g : G) (hc : 1 ≤ MeasureTheory.Measure.modularCharacterFun g) (ε : ENNReal) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (U : Set G) (hU : U ∈ nhds (1 : G)) :
    ∃ V : Set G, IsOpen V ∧ 1 ∈ V ∧ V ⊆ U ∧ μ V ≠ ⊤ ∧
      (1 - ε) * μ V < μ (V ∩ ((fun x => g * x * g⁻¹) '' V)) := by
  obtain ⟨K0, hK0, hK0U, hK0c⟩ := local_compact_nhds hU
  have hεtop : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hε1
  have he : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) hεtop
  have hcr : (1 : ℝ) ≤ ((MeasureTheory.Measure.modularCharacterFun g : NNReal) : ℝ) := by exact_mod_cast hc
  have hcpos : (0 : ℝ) < ((MeasureTheory.Measure.modularCharacterFun g : NNReal) : ℝ) := by linarith
  have hη : 0 < ε.toReal / ((MeasureTheory.Measure.modularCharacterFun g : NNReal) : ℝ) := div_pos he hcpos
  obtain ⟨N, hN⟩ := p461_R1 _ hη
  have h1U0 : (1 : G) ∈ interior K0 := mem_interior_iff_mem_nhds.mpr hK0
  have hU0fin : μ (interior K0) ≠ ⊤ :=
    ne_top_of_le_ne_top hK0c.measure_ne_top (MeasureTheory.measure_mono interior_subset)
  have hWo : IsOpen (p461_W g (interior K0) N) := p461_W_open g _ isOpen_interior N
  have h1W : (1 : G) ∈ p461_W g (interior K0) N := p461_one_mem_W g _ h1U0 N
  have hWfin : μ (p461_W g (interior K0) N) ≠ ⊤ :=
    ne_top_of_le_ne_top hU0fin (MeasureTheory.measure_mono (p461_W_sub g _ N))
  have hnat : ∀ k : ℕ, ((k : ENNReal) + 1) ≠ ⊤ := fun k =>
    ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩
  have hVfin : ∀ k, μ (p461_V g (p461_W g (interior K0) N) k) ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (hnat k) hWfin) (p461_V_measure μ g hc _ hWo k)
  have hV0pos : μ (p461_V g (p461_W g (interior K0) N) 0) ≠ 0 :=
    (p461_V_open g _ hWo 0).measure_ne_zero μ ⟨1, p461_W_sub_V g _ 0 h1W⟩
  have ha0 : 0 < (μ (p461_V g (p461_W g (interior K0) N) 0)).toReal := ENNReal.toReal_pos hV0pos (hVfin 0)
  have haN : (μ (p461_V g (p461_W g (interior K0) N) N)).toReal ≤
      ((N : ℝ) + 1) * (μ (p461_V g (p461_W g (interior K0) N) 0)).toReal := by
    have h1 : μ (p461_V g (p461_W g (interior K0) N) N) ≤
        ((N : ENNReal) + 1) * μ (p461_V g (p461_W g (interior K0) N) 0) :=
      le_trans (p461_V_measure μ g hc _ hWo N)
        (mul_le_mul' (le_refl _) (MeasureTheory.measure_mono (p461_W_sub_V g _ 0)))
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (hnat N) (hVfin 0)) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.natCast_ne_top N) ENNReal.one_ne_top,
      ENNReal.toReal_natCast, ENNReal.toReal_one] at h2
    exact h2
  obtain ⟨k, hkN, hk⟩ := p461_R2 _ N hN hη (fun k => (μ (p461_V g (p461_W g (interior K0) N) k)).toReal) ha0 haN
  refine ⟨p461_V g (p461_W g (interior K0) N) k, p461_V_open g _ hWo k, p461_W_sub_V g _ k h1W,
    (p461_V_sub g _ N k (le_of_lt hkN)).trans (interior_subset.trans hK0U), hVfin k, ?_⟩
  have hest := p461_est μ g _ hWo k
  have hsplit := p461_split μ g _ hWo k
  have hdfin : μ (p461_V g (p461_W g (interior K0) N) (k + 1) \ p461_V g (p461_W g (interior K0) N) k) ≠ ⊤ :=
    ne_top_of_le_ne_top (hVfin (k + 1)) (MeasureTheory.measure_mono Set.sdiff_subset)
  have hifin : μ (p461_V g (p461_W g (interior K0) N) k ∩
      ((fun x => g * x * g⁻¹) '' p461_V g (p461_W g (interior K0) N) k)) ≠ ⊤ :=
    ne_top_of_le_ne_top (hVfin k) (MeasureTheory.measure_mono Set.inter_subset_left)
  generalize μ (p461_V g (p461_W g (interior K0) N) k ∩
      ((fun x => g * x * g⁻¹) '' p461_V g (p461_W g (interior K0) N) k)) = i at hest hifin ⊢
  generalize μ (p461_V g (p461_W g (interior K0) N) (k + 1) \ p461_V g (p461_W g (interior K0) N) k) = d
    at hest hsplit hdfin
  have hvfin := hVfin k
  have hv'fin := hVfin (k + 1)
  have hk' : (μ (p461_V g (p461_W g (interior K0) N) (k + 1))).toReal <
      (1 + ε.toReal / ((MeasureTheory.Measure.modularCharacterFun g : NNReal) : ℝ)) *
        (μ (p461_V g (p461_W g (interior K0) N) k)).toReal := hk
  generalize μ (p461_V g (p461_W g (interior K0) N) (k + 1)) = v' at hsplit hv'fin hk'
  generalize μ (p461_V g (p461_W g (interior K0) N) k) = v at hest hsplit hvfin hk' ⊢
  generalize MeasureTheory.Measure.modularCharacterFun g = c at hest hk' hcpos
  have hcd : (c : ENNReal) * d ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hdfin
  have r1 : v.toReal ≤ i.toReal + (c : ℝ) * d.toReal := by
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hifin, hcd⟩) hest
    rw [ENNReal.toReal_add hifin hcd, ENNReal.toReal_mul, ENNReal.coe_toReal] at h2
    exact h2
  have r2 : d.toReal + v.toReal = v'.toReal := by
    rw [← ENNReal.toReal_add hdfin hvfin, hsplit]
  have r3 : (c : ℝ) * (v'.toReal - v.toReal) < ε.toReal * v.toReal := by
    have h3 : (c : ℝ) * v'.toReal < (c : ℝ) * ((1 + ε.toReal / (c : ℝ)) * v.toReal) :=
      mul_lt_mul_of_pos_left hk' hcpos
    have h4 : (c : ℝ) * ((1 + ε.toReal / (c : ℝ)) * v.toReal) = (c : ℝ) * v.toReal + ε.toReal * v.toReal := by
      field_simp
    linarith
  have r4 : (1 - ε.toReal) * v.toReal < i.toReal := by
    have h5 : (c : ℝ) * d.toReal = (c : ℝ) * (v'.toReal - v.toReal) := by
      rw [← r2]
      ring
    linarith
  have r5 : ((1 - ε) * v).toReal = (1 - ε.toReal) * v.toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hε1 ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [← r5] at r4
  exact (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top) hvfin) hifin).mp r4

theorem p461_fwd (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : MeasureTheory.Measure G) [MeasureTheory.Measure.IsHaarMeasure μ] [MeasureTheory.Measure.InnerRegular μ]
    (g : G) (hc : 1 ≤ MeasureTheory.Measure.modularCharacterFun g) (ε : ENNReal) (hε : 0 < ε)
    (U : Set G) (hU : U ∈ nhds (1 : G)) :
    ∃ V : Set G, IsOpen V ∧ 1 ∈ V ∧ V ⊆ U ∧ μ V ≠ ⊤ ∧
      (1 - ε) * μ V < μ (V ∩ ((fun x => g * x * g⁻¹) '' V)) := by
  obtain ⟨V, hVo, h1V, hVU, hVfin, hV⟩ :=
    p461_fwd_small G μ g hc (min ε 1) (lt_min hε zero_lt_one) (min_le_right ε 1) U hU
  refine ⟨V, hVo, h1V, hVU, hVfin, lt_of_le_of_lt ?_ hV⟩
  exact mul_le_mul' (tsub_le_tsub_left (min_le_left ε 1) 1) (le_refl _)

theorem p461_bwd (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : MeasureTheory.Measure G) [MeasureTheory.Measure.IsHaarMeasure μ] [MeasureTheory.Measure.InnerRegular μ]
    (g : G)
    (h : ∀ ε : ENNReal, 0 < ε → ∀ U : Set G, U ∈ nhds (1 : G) →
      ∃ V : Set G, IsOpen V ∧ 1 ∈ V ∧ V ⊆ U ∧ μ V ≠ ⊤ ∧
        (1 - ε) * μ V < μ (V ∩ ((fun x => g * x * g⁻¹) '' V))) :
    1 ≤ MeasureTheory.Measure.modularCharacterFun g := by
  by_contra hc
  have hc1 : (MeasureTheory.Measure.modularCharacterFun g : ENNReal) < 1 :=
    ENNReal.coe_lt_one_iff.mpr (not_le.mp hc)
  obtain ⟨d, hcd, hd1⟩ := exists_between hc1
  have hlt : (MeasureTheory.Measure.modularCharacterFun g : ENNReal) < 1 - (1 - d) := by
    rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top (le_of_lt hd1)]
    exact hcd
  obtain ⟨V, hVo, _, _, _, hV⟩ := h (1 - d) (tsub_pos_iff_lt.mpr hd1) Set.univ Filter.univ_mem
  exact p461_c2 G μ g (1 - d) V hVo.measurableSet hlt hV

end Mo103733Corrected

open OMA.S_mo_103733 Mo103733Corrected MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_103733.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ _ K hK U hU
    exact p461_c1 G K hK U hU
  · intro G _ _ _ _ _ _ μ _ _ g ε V hV _ _ h
    exact p461_c2 G μ g ε V hV h
  · intro G _ _ _ _ _ _ μ _ _ g
    exact ⟨fun hc ε hε U hU => p461_fwd G μ g hc ε hε U hU, p461_bwd G μ g⟩
