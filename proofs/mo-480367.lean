import OMAStatements.S_mo_480367

import Mathlib

/-!
# MathOverflow 480367 with the point at infinity in S_t: the lemma holds

Let π(k, g) = [k, q_k(g)] be the quotient map from OnePoint ℕ × Γ to the bundle. The indicator χ_g of S_g satisfies
χ_g(π(k, h)) = 1 iff q_k(g) = q_k(h). It is continuous: Γ is discrete, so only the limit n → ∞ for fixed h matters; for
g = h the values are constantly 1, and for g ≠ h the points [∞, g], [∞, h] are different (the subgroup at infinity is
trivial) and are separated by disjoint open sets, which contain [n, g] and [n, h] for large n, so the values are
eventually 0. S_g is the continuous image of the compact space OnePoint ℕ, so χ_g has compact support. L is the linear
extension; L a at [k, z] is the coefficient at z of the image of a in the group algebra of Γ ⧸ N k. Injectivity is read
off at k = ∞, multiplicativity is multiplication in that group algebra, and the star clause is checked termwise.
The hypotheses that the subgroups decrease and have finite index are not used.
-/

namespace Mo480367Corrected
open OMA.S_mo_480367

-- The quotient map (k, g) -> [k, q_k g] is continuous (the topology is coinduced).
theorem mo480367_cont_point {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (N : OnePoint ℕ → Subgroup Γ) [∀ k, (N k).Normal] :
    Continuous (fun p : OnePoint ℕ × Γ => point N p.1 p.2) :=
  continuous_coinduced_rng

-- A map out of the bundle is continuous iff its composition with the quotient map is.
theorem mo480367_cont_iff {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (N : OnePoint ℕ → Subgroup Γ) [∀ k, (N k).Normal] {Y : Type*} [TopologicalSpace Y]
    (f : Bundle N → Y) :
    Continuous f ↔ Continuous (fun p : OnePoint ℕ × Γ => f (point N p.1 p.2)) :=
  continuous_coinduced_dom

-- Membership in the section set, fibrewise.
theorem mo480367_mem_section {Γ : Type*} [Group Γ] (N : OnePoint ℕ → Subgroup Γ)
    [∀ k, (N k).Normal] (g : Γ) (x : Bundle N) :
    x ∈ sectionSet N g ↔ QuotientGroup.mk' (N x.1) g = x.2 := by
  obtain ⟨k, z⟩ := x
  constructor
  · rintro ⟨k', hk'⟩
    obtain ⟨h1, h2⟩ := Sigma.mk.inj hk'
    subst h1
    exact eq_of_heq h2
  · intro h
    exact ⟨k, congrArg (Sigma.mk k) h⟩

-- With the trivial subgroup at infinity the fibre map at infinity is injective.
theorem mo480367_inj_infty {Γ : Type*} [Group Γ] (N : OnePoint ℕ → Subgroup Γ)
    [∀ k, (N k).Normal] (hinf : N OnePoint.infty = ⊥) :
    Function.Injective (QuotientGroup.mk' (N OnePoint.infty)) := by
  intro g h hgh
  have h1 : g⁻¹ * h ∈ N OnePoint.infty := QuotientGroup.eq.mp hgh
  rw [hinf, Subgroup.mem_bot] at h1
  exact inv_mul_eq_one.mp h1

-- The indicator of the section set (with the point at infinity) is continuous.
theorem mo480367_cont_indicator {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    (N : OnePoint ℕ → Subgroup Γ) [∀ k, (N k).Normal] (hinf : N OnePoint.infty = ⊥)
    [T2Space (Bundle N)] (g : Γ) :
    Continuous ((sectionSet N g).indicator (fun _ => (1 : ℂ))) := by
  rw [mo480367_cont_iff, continuous_prod_of_discrete_right]
  intro h
  rw [OnePoint.continuous_iff_from_nat]
  by_cases hgh : g = h
  · subst hgh
    have h1 : ∀ k : OnePoint ℕ,
        (sectionSet N g).indicator (fun _ => (1 : ℂ)) (point N k g) = 1 :=
      fun k => Set.indicator_of_mem (Set.mem_range_self k) _
    simp only [h1]
    exact tendsto_const_nhds
  · have hne : point N OnePoint.infty g ≠ point N OnePoint.infty h := by
      intro heq
      have h2 : QuotientGroup.mk' (N OnePoint.infty) g = QuotientGroup.mk' (N OnePoint.infty) h :=
        (mo480367_mem_section N g (point N OnePoint.infty h)).mp ⟨OnePoint.infty, heq⟩
      exact hgh (mo480367_inj_infty N hinf h2)
    obtain ⟨U, V, hU, hV, hgU, hhV, hUV⟩ := t2_separation hne
    have hcg : Continuous (fun k : OnePoint ℕ => point N k g) :=
      (mo480367_cont_point N).comp (Continuous.prodMk_left g)
    have hch : Continuous (fun k : OnePoint ℕ => point N k h) :=
      (mo480367_cont_point N).comp (Continuous.prodMk_left h)
    have tg := (OnePoint.continuous_iff_from_nat _).mp hcg
    have th := (OnePoint.continuous_iff_from_nat _).mp hch
    have e1 : ∀ᶠ n : ℕ in Filter.atTop, point N (n : OnePoint ℕ) g ∈ U :=
      tg (hU.mem_nhds hgU)
    have e2 : ∀ᶠ n : ℕ in Filter.atTop, point N (n : OnePoint ℕ) h ∈ V :=
      th (hV.mem_nhds hhV)
    have hval : (sectionSet N g).indicator (fun _ => (1 : ℂ)) (point N OnePoint.infty h) = 0 := by
      apply Set.indicator_of_notMem
      intro hmem
      exact hgh (mo480367_inj_infty N hinf ((mo480367_mem_section N g (point N OnePoint.infty h)).mp hmem))
    rw [hval]
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [e1, e2] with n hn1 hn2
    symm
    apply Set.indicator_of_notMem
    intro hmem
    have h3 : QuotientGroup.mk' (N (n : OnePoint ℕ)) g = QuotientGroup.mk' (N (n : OnePoint ℕ)) h :=
      (mo480367_mem_section N g (point N (n : OnePoint ℕ) h)).mp hmem
    have h4 : point N (n : OnePoint ℕ) g = point N (n : OnePoint ℕ) h := by
      unfold point
      rw [h3]
    rw [h4] at hn1
    exact Set.disjoint_left.mp hUV hn1 hn2

-- The indicator has compact support: the section set is a continuous image of OnePoint ℕ.
theorem mo480367_compact_indicator {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (N : OnePoint ℕ → Subgroup Γ) [∀ k, (N k).Normal]
    [T2Space (Bundle N)] (g : Γ) :
    HasCompactSupport ((sectionSet N g).indicator (fun _ => (1 : ℂ))) := by
  have hcg : Continuous (fun k : OnePoint ℕ => point N k g) :=
    (mo480367_cont_point N).comp (Continuous.prodMk_left g)
  have hK : IsCompact (sectionSet N g) := isCompact_range hcg
  exact HasCompactSupport.intro hK (fun x hx => Set.indicator_of_notMem hx _)

-- The indicator of the section set as a compactly supported continuous function.
noncomputable def mo480367_chi {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    (N : OnePoint ℕ → Subgroup Γ) [∀ k, (N k).Normal] (hinf : N OnePoint.infty = ⊥)
    [T2Space (Bundle N)] (g : Γ) : CompactlySupportedContinuousMap (Bundle N) ℂ :=
  { toFun := (sectionSet N g).indicator (fun _ => (1 : ℂ))
    continuous_toFun := mo480367_cont_indicator N hinf g
    hasCompactSupport' := mo480367_compact_indicator N g }

theorem mo480367_chi_apply {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    (N : OnePoint ℕ → Subgroup Γ) [∀ k, (N k).Normal] (hinf : N OnePoint.infty = ⊥)
    [T2Space (Bundle N)] (g : Γ) (x : Bundle N) :
    mo480367_chi N hinf g x = (sectionSet N g).indicator (fun _ => (1 : ℂ)) x := rfl

-- The linear extension.
noncomputable def mo480367_L {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    (N : OnePoint ℕ → Subgroup Γ) [∀ k, (N k).Normal] (hinf : N OnePoint.infty = ⊥)
    [T2Space (Bundle N)] :
    MonoidAlgebra ℂ Γ →ₗ[ℂ] CompactlySupportedContinuousMap (Bundle N) ℂ :=
  (Finsupp.linearCombination ℂ (mo480367_chi N hinf)).comp
    (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

theorem mo480367_L_single {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    (N : OnePoint ℕ → Subgroup Γ) [∀ k, (N k).Normal] (hinf : N OnePoint.infty = ⊥)
    [T2Space (Bundle N)] (g : Γ) (r : ℂ) :
    mo480367_L N hinf (MonoidAlgebra.single g r) = r • mo480367_chi N hinf g := by
  show Finsupp.linearCombination ℂ (mo480367_chi N hinf) (Finsupp.single g r) = _
  exact Finsupp.linearCombination_single ℂ r g

-- Value of L on a basis element with a coefficient.
theorem mo480367_L_single_apply {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    (N : OnePoint ℕ → Subgroup Γ) [∀ k, (N k).Normal] (hinf : N OnePoint.infty = ⊥)
    [T2Space (Bundle N)] (g : Γ) (r : ℂ) (x : Bundle N) :
    mo480367_L N hinf (MonoidAlgebra.single g r) x =
      r * (sectionSet N g).indicator (fun _ => (1 : ℂ)) x := by
  rw [mo480367_L_single, CompactlySupportedContinuousMap.smul_apply, mo480367_chi_apply,
    smul_eq_mul]

-- Fibrewise formula: L a at [k, z] is the z-coefficient of the image of a in the group
-- algebra of the quotient.
theorem mo480367_L_apply {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    (N : OnePoint ℕ → Subgroup Γ) [∀ k, (N k).Normal] (hinf : N OnePoint.infty = ⊥)
    [T2Space (Bundle N)] (a : MonoidAlgebra ℂ Γ) (x : Bundle N) :
    mo480367_L N hinf a x =
      (MonoidAlgebra.mapDomain (QuotientGroup.mk' (N x.1)) a).coeff x.2 := by
  classical
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, MonoidAlgebra.mapDomain_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    rfl
  | add a b ha hb =>
    rw [map_add, CompactlySupportedContinuousMap.add_apply, ha, hb, MonoidAlgebra.mapDomain_add,
      MonoidAlgebra.coeff_add, Finsupp.add_apply]
  | single m r =>
    rw [mo480367_L_single_apply, MonoidAlgebra.mapDomain_single, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases h : QuotientGroup.mk' (N x.1) m = x.2
    · rw [if_pos h, Set.indicator_of_mem ((mo480367_mem_section N m x).mpr h), mul_one]
    · rw [if_neg h, Set.indicator_of_notMem (fun hm => h ((mo480367_mem_section N m x).mp hm)),
        mul_zero]

-- Injectivity: the fibre at infinity is the group itself.
theorem mo480367_L_inj {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    (N : OnePoint ℕ → Subgroup Γ) [∀ k, (N k).Normal] (hinf : N OnePoint.infty = ⊥)
    [T2Space (Bundle N)] : Function.Injective (mo480367_L N hinf) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  apply MonoidAlgebra.coeff_injective
  refine Finsupp.ext (fun g => ?_)
  have h0 : mo480367_L N hinf a (point N OnePoint.infty g) =
      (0 : CompactlySupportedContinuousMap (Bundle N) ℂ) (point N OnePoint.infty g) :=
    DFunLike.congr_fun ha _
  have h1 : mo480367_L N hinf a (point N OnePoint.infty g) =
      Finsupp.mapDomain (QuotientGroup.mk' (N OnePoint.infty)) a.coeff
        (QuotientGroup.mk' (N OnePoint.infty) g) :=
    mo480367_L_apply N hinf a (point N OnePoint.infty g)
  rw [Finsupp.mapDomain_apply (mo480367_inj_infty N hinf)] at h1
  rw [← h1, h0]
  rfl

-- Multiplicativity: fibrewise convolution.
theorem mo480367_L_mul {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    (N : OnePoint ℕ → Subgroup Γ) [∀ k, (N k).Normal] (hinf : N OnePoint.infty = ⊥)
    [T2Space (Bundle N)] (a b : MonoidAlgebra ℂ Γ) (k : OnePoint ℕ) (z : Γ ⧸ N k) :
    mo480367_L N hinf (a * b) ⟨k, z⟩ = finsum (fun h : Γ ⧸ N k =>
      mo480367_L N hinf a ⟨k, h⟩ * mo480367_L N hinf b ⟨k, h⁻¹ * z⟩) := by
  have e2 : (fun h : Γ ⧸ N k =>
      mo480367_L N hinf a ⟨k, h⟩ * mo480367_L N hinf b ⟨k, h⁻¹ * z⟩) =
      (fun h : Γ ⧸ N k => (MonoidAlgebra.mapDomain (QuotientGroup.mk' (N k)) a).coeff h *
        (MonoidAlgebra.mapDomain (QuotientGroup.mk' (N k)) b).coeff (h⁻¹ * z)) :=
    funext (fun h => congrArg₂ (fun u v : ℂ => u * v) (mo480367_L_apply N hinf a ⟨k, h⟩)
      (mo480367_L_apply N hinf b ⟨k, h⁻¹ * z⟩))
  have e3 : (MonoidAlgebra.mapDomain (QuotientGroup.mk' (N k)) (a * b)).coeff z =
      finsum (fun h : Γ ⧸ N k => (MonoidAlgebra.mapDomain (QuotientGroup.mk' (N k)) a).coeff h *
        (MonoidAlgebra.mapDomain (QuotientGroup.mk' (N k)) b).coeff (h⁻¹ * z)) := by
    rw [MonoidAlgebra.mapDomain_mul, MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    symm
    apply finsum_eq_finsetSum_of_support_subset
    intro h hh
    rw [Function.mem_support] at hh
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h0
    exact hh (by rw [h0, zero_mul])
  exact (mo480367_L_apply N hinf (a * b) ⟨k, z⟩).trans (e3.trans (congrArg finsum e2).symm)

-- L on a finitely supported combination of basis elements, evaluated at a point.
theorem mo480367_L_sum {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    (N : OnePoint ℕ → Subgroup Γ) [∀ k, (N k).Normal] (hinf : N OnePoint.infty = ⊥)
    [T2Space (Bundle N)] (c : Γ →₀ ℂ) (f : ℂ → ℂ) (e : Γ → Γ) (x : Bundle N) :
    mo480367_L N hinf (c.sum (fun g w => f w • MonoidAlgebra.of ℂ Γ (e g))) x =
      c.sum (fun g w => f w * (sectionSet N (e g)).indicator (fun _ => (1 : ℂ)) x) := by
  unfold Finsupp.sum
  rw [map_sum, CompactlySupportedContinuousMap.sum_apply]
  apply Finset.sum_congr rfl
  intro g _
  show mo480367_L N hinf (f (c g) • MonoidAlgebra.of ℂ Γ (e g)) x =
    f (c g) * (sectionSet N (e g)).indicator (fun _ => (1 : ℂ)) x
  rw [MonoidAlgebra.smul_of, mo480367_L_single_apply]

-- The indicator at [k, z] for g⁻¹ against the indicator at [k, z⁻¹] for g.
theorem mo480367_ind_inv {Γ : Type*} [Group Γ] (N : OnePoint ℕ → Subgroup Γ)
    [∀ k, (N k).Normal] (g : Γ) (k : OnePoint ℕ) (z : Γ ⧸ N k) :
    (sectionSet N g⁻¹).indicator (fun _ => (1 : ℂ)) (⟨k, z⟩ : Bundle N) =
      star ((sectionSet N g).indicator (fun _ => (1 : ℂ)) (⟨k, z⁻¹⟩ : Bundle N)) := by
  have hiff : QuotientGroup.mk' (N k) g⁻¹ = z ↔ QuotientGroup.mk' (N k) g = z⁻¹ := by
    rw [map_inv, inv_eq_iff_eq_inv]
  by_cases h : QuotientGroup.mk' (N k) g = z⁻¹
  · have m1 : (⟨k, z⟩ : Bundle N) ∈ sectionSet N g⁻¹ :=
      (mo480367_mem_section N g⁻¹ ⟨k, z⟩).mpr (hiff.mpr h)
    have m2 : (⟨k, z⁻¹⟩ : Bundle N) ∈ sectionSet N g :=
      (mo480367_mem_section N g ⟨k, z⁻¹⟩).mpr h
    exact (Set.indicator_of_mem m1 _).trans
      ((star_one ℂ).symm.trans (congrArg star (Set.indicator_of_mem m2 (fun _ => (1 : ℂ))).symm))
  · have m1 : (⟨k, z⟩ : Bundle N) ∉ sectionSet N g⁻¹ :=
      fun hm => h (hiff.mp ((mo480367_mem_section N g⁻¹ ⟨k, z⟩).mp hm))
    have m2 : (⟨k, z⁻¹⟩ : Bundle N) ∉ sectionSet N g :=
      fun hm => h ((mo480367_mem_section N g ⟨k, z⁻¹⟩).mp hm)
    exact (Set.indicator_of_notMem m1 _).trans
      ((star_zero ℂ).symm.trans (congrArg star (Set.indicator_of_notMem m2 (fun _ => (1 : ℂ))).symm))

-- The involution law.
theorem mo480367_L_star {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    (N : OnePoint ℕ → Subgroup Γ) [∀ k, (N k).Normal] (hinf : N OnePoint.infty = ⊥)
    [T2Space (Bundle N)] (c : Γ →₀ ℂ) (k : OnePoint ℕ) (z : Γ ⧸ N k) :
    mo480367_L N hinf (c.sum (fun g w => star w • MonoidAlgebra.of ℂ Γ (g⁻¹))) ⟨k, z⟩ =
      star (mo480367_L N hinf (c.sum (fun g w => w • MonoidAlgebra.of ℂ Γ g)) ⟨k, z⁻¹⟩) := by
  have e1 := mo480367_L_sum N hinf c (fun w => star w) (fun g => g⁻¹) ⟨k, z⟩
  have e2 := mo480367_L_sum N hinf c (fun w => w) (fun g => g) ⟨k, z⁻¹⟩
  have e3 : c.sum (fun g w => star w *
        (sectionSet N g⁻¹).indicator (fun _ => (1 : ℂ)) (⟨k, z⟩ : Bundle N)) =
      star (c.sum (fun g w => w *
        (sectionSet N g).indicator (fun _ => (1 : ℂ)) (⟨k, z⁻¹⟩ : Bundle N))) := by
    unfold Finsupp.sum
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro g _
    exact (congrArg (fun u : ℂ => star (c g) * u) (mo480367_ind_inv N g k z)).trans
      (star_mul' (c g) _).symm
  exact e1.trans (e3.trans (congrArg star e2).symm)

end Mo480367Corrected

open OMA.S_mo_480367 Mo480367Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_480367.main := by
  intro Γ _ _ _ N _ hbot _ _ hT2
  have hinf : N OnePoint.infty = ⊥ := hbot OnePoint.infty (fun n => OnePoint.coe_ne_infty n)
  refine ⟨mo480367_L N hinf, mo480367_L_inj N hinf, ?_, mo480367_L_mul N hinf,
    mo480367_L_star N hinf⟩
  intro g x
  exact (mo480367_L_single_apply N hinf g 1 x).trans (one_mul _)
