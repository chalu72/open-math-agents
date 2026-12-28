import OMAStatements.S_mo_78157

import Mathlib

/-!
# MO 78157: the sphere is covered at a finite stage

Let a be the vector with ⟨a, n_i⟩ = 1 for the three normals. A reflection in a violated wall raises ⟨a, ·⟩. By induction over
subfamilies J of walls there is N with: every point is taken into the cone of J by at most N reflections in walls of J.
Step: near a unit point p of span(J) inside the cone, the walls through p form a proper subfamily and their reflections fix p,
so a ball around p is handled by the induction hypothesis; on the compact remainder some reflection raises ⟨a, ·⟩ by at least
a fixed ε > 0, so after boundedly many reflections the point enters the handled part. With the cyclic sequence 0, 1, 2, 0, …
every word of length L is a subsequence of the first 3L steps, so region (3N) is the whole sphere.
-/

namespace Mo78157Corrected
open OMA.S_mo_78157

-- MODULE 1: reflections, words, the potential formula
noncomputable def p501_r (n : Fin 3 → E) (i : Fin 3) : E ≃ₗᵢ[ℝ] E :=
  (Submodule.span ℝ ({n i} : Set E)).orthogonal.reflection

noncomputable def p501_W (n : Fin 3 → E) : List (Fin 3) → (E ≃ₗᵢ[ℝ] E)
  | [] => LinearIsometryEquiv.refl ℝ E
  | i :: l => (p501_r n i).trans (p501_W n l)

def p501_Reach (n : Fin 3 → E) (J : Finset (Fin 3)) (N : ℕ) (x : E) : Prop :=
  ∃ l : List (Fin 3), l.length ≤ N ∧ (∀ i ∈ l, i ∈ J) ∧ ∀ i ∈ J, 0 ≤ @inner ℝ E _ (n i) (p501_W n l x)

theorem p501_r_apply (n : Fin 3 → E) (i : Fin 3) (x : E) :
    p501_r n i x = x - (2 * @inner ℝ E _ (n i) x / @inner ℝ E _ (n i) (n i)) • n i := by
  unfold p501_r
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, real_inner_self_eq_norm_sq]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [neg_sub, two_smul, ← add_smul, ← two_mul, mul_div_assoc]

theorem p501_r_inner (n : Fin 3 → E) (i : Fin 3) (a x : E) :
    @inner ℝ E _ a (p501_r n i x) =
      @inner ℝ E _ a x - 2 * @inner ℝ E _ (n i) x / @inner ℝ E _ (n i) (n i) * @inner ℝ E _ a (n i) := by
  rw [p501_r_apply, inner_sub_right, inner_smul_right]

theorem p501_r_fix (n : Fin 3 → E) (i : Fin 3) (p : E) (h : @inner ℝ E _ (n i) p = 0) : p501_r n i p = p := by
  rw [p501_r_apply, h, mul_zero, zero_div, zero_smul, sub_zero]

theorem p501_W_cons (n : Fin 3 → E) (i : Fin 3) (l : List (Fin 3)) (x : E) :
    p501_W n (i :: l) x = p501_W n l (p501_r n i x) := rfl

theorem p501_W_nil (n : Fin 3 → E) (x : E) : p501_W n [] x = x := rfl

theorem p501_W_fix (n : Fin 3 → E) (p : E) (l : List (Fin 3)) (h : ∀ i ∈ l, @inner ℝ E _ (n i) p = 0) :
    p501_W n l p = p := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [p501_W_cons, p501_r_fix n i p (h i List.mem_cons_self)]
    exact ih (fun j hj => h j (List.mem_cons_of_mem i hj))

theorem p501_Reach_mono (n : Fin 3 → E) (J : Finset (Fin 3)) (N N' : ℕ) (hN : N ≤ N') (x : E)
    (h : p501_Reach n J N x) : p501_Reach n J N' x := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, le_trans h1 hN, h2, h3⟩

-- MODULE 2: local lemma (T1)
theorem p501_local (n : Fin 3 → E) (J : Finset (Fin 3)) (M : ℕ)
    (hM : ∀ t : Finset (Fin 3), t ⊂ J → ∀ x : E, p501_Reach n t M x)
    (p : E) (hpS : p ∈ Submodule.span ℝ (n '' (J : Set (Fin 3)))) (hp1 : ‖p‖ = 1)
    (hpC : ∀ i ∈ J, 0 ≤ @inner ℝ E _ (n i) p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : E, dist x p < δ → p501_Reach n J M x := by
  classical
  have hsub : J.filter (fun i => @inner ℝ E _ (n i) p = 0) ⊂ J := by
    refine Finset.filter_ssubset.2 ?_
    by_contra hcon0
    have hcon : ∀ i ∈ J, @inner ℝ E _ (n i) p = 0 := fun i hi => by_contra (fun h => hcon0 ⟨i, hi, h⟩)
    have hle : Submodule.span ℝ (n '' (J : Set (Fin 3))) ≤ (Submodule.span ℝ ({p} : Set E)).orthogonal := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, hi, rfl⟩
      refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
      rw [real_inner_comm]
      exact hcon i (Finset.mem_coe.1 hi)
    have h0 : @inner ℝ E _ p p = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hpS)
    rw [real_inner_self_eq_norm_sq, hp1] at h0
    rw [one_pow] at h0
    exact one_ne_zero h0
  have hV : IsOpen (⋂ i ∈ J, {y : E | @inner ℝ E _ (n i) p = 0 ∨ 0 < @inner ℝ E _ (n i) y}) := by
    refine isOpen_biInter_finset (fun i _ => ?_)
    by_cases h : @inner ℝ E _ (n i) p = 0
    · have h' : {y : E | @inner ℝ E _ (n i) p = 0 ∨ 0 < @inner ℝ E _ (n i) y} = Set.univ :=
        Set.eq_univ_of_forall (fun y => Or.inl h)
      rw [h']
      exact isOpen_univ
    · have h' : {y : E | @inner ℝ E _ (n i) p = 0 ∨ 0 < @inner ℝ E _ (n i) y} = {y : E | 0 < @inner ℝ E _ (n i) y} := by
        ext y
        simp only [Set.mem_ofPred_eq, h, false_or]
      rw [h']
      exact isOpen_lt continuous_const (Continuous.inner continuous_const continuous_id)
  have hpV : p ∈ ⋂ i ∈ J, {y : E | @inner ℝ E _ (n i) p = 0 ∨ 0 < @inner ℝ E _ (n i) y} := by
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro i hi
    rcases (hpC i hi).eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV p hpV
  refine ⟨δ, hδ, fun x hx => ?_⟩
  obtain ⟨l, h1, h2, h3⟩ := hM _ hsub x
  have hfix : p501_W n l p = p := p501_W_fix n p l (fun i hi => (Finset.mem_filter.1 (h2 i hi)).2)
  have hd : dist (p501_W n l x) p < δ := by
    have h4 := LinearIsometryEquiv.dist_map (p501_W n l) x p
    rw [hfix] at h4
    rw [h4]
    exact hx
  have hin := hball (Metric.mem_ball.2 hd)
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hin
  refine ⟨l, h1, fun i hi => (Finset.mem_filter.1 (h2 i hi)).1, fun i hi => ?_⟩
  rcases hin i hi with h | h
  · exact h3 i (Finset.mem_filter.2 ⟨hi, h⟩)
  · exact h.le

-- MODULE 3: the gap (T2)
noncomputable def p501_psi (n : Fin 3 → E) (a : E) (J : Finset (Fin 3)) (y : E) : ℝ :=
  ∑ i ∈ J, max (@inner ℝ E _ a (p501_r n i y) - @inner ℝ E _ a y) 0

theorem p501_psi_cont (n : Fin 3 → E) (a : E) (J : Finset (Fin 3)) : Continuous (p501_psi n a J) := by
  unfold p501_psi
  refine continuous_finsetSum J (fun i _ => ?_)
  exact Continuous.max (Continuous.sub (Continuous.inner continuous_const (p501_r n i).continuous)
    (Continuous.inner continuous_const continuous_id)) continuous_const

theorem p501_rise (n : Fin 3 → E) (a : E) (ha : ∀ i, 0 < @inner ℝ E _ a (n i)) (i : Fin 3) (y : E)
    (hy : @inner ℝ E _ (n i) y < 0) : 0 < @inner ℝ E _ a (p501_r n i y) - @inner ℝ E _ a y := by
  rw [p501_r_inner]
  have hne : n i ≠ 0 := by
    intro h0
    have h1 := ha i
    rw [h0, inner_zero_right] at h1
    exact lt_irrefl _ h1
  have hd : 0 < @inner ℝ E _ (n i) (n i) := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 hne) 2
  have h2 : 2 * @inner ℝ E _ (n i) y / @inner ℝ E _ (n i) (n i) * @inner ℝ E _ a (n i) < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) hd) (ha i)
  linarith

theorem p501_gap (n : Fin 3 → E) (a : E) (ha : ∀ i, 0 < @inner ℝ E _ a (n i)) (J : Finset (Fin 3)) (K : Set E)
    (hK : IsCompact K) (hviol : ∀ y ∈ K, ∃ i ∈ J, @inner ℝ E _ (n i) y < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ K, ∃ i ∈ J, @inner ℝ E _ a y + ε ≤ @inner ℝ E _ a (p501_r n i y) := by
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1, one_pos, fun y hy => ?_⟩
    rw [hKe] at hy
    exact absurd hy (Set.notMem_empty y)
  obtain ⟨y0, hy0, hmin⟩ := hK.exists_isMinOn hKne (p501_psi_cont n a J).continuousOn
  have hpos : ∀ y ∈ K, 0 < p501_psi n a J y := by
    intro y hy
    obtain ⟨i, hi, hlt⟩ := hviol y hy
    have hterm : 0 < max (@inner ℝ E _ a (p501_r n i y) - @inner ℝ E _ a y) 0 :=
      lt_max_of_lt_left (p501_rise n a ha i y hlt)
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun j => max (@inner ℝ E _ a (p501_r n j y) - @inner ℝ E _ a y) 0)
        (fun j _ => le_max_right _ _) hi)
  have hm : 0 < p501_psi n a J y0 := hpos y0 hy0
  refine ⟨p501_psi n a J y0 / 4, by linarith, fun y hy => ?_⟩
  by_contra hcon
  have hall : ∀ i ∈ J, max (@inner ℝ E _ a (p501_r n i y) - @inner ℝ E _ a y) 0 ≤ p501_psi n a J y0 / 4 := by
    intro i hi
    have h1 : ¬ (@inner ℝ E _ a y + p501_psi n a J y0 / 4 ≤ @inner ℝ E _ a (p501_r n i y)) :=
      fun h => hcon ⟨i, hi, h⟩
    exact max_le (by linarith) (by linarith)
  have hsum : p501_psi n a J y ≤ J.card • (p501_psi n a J y0 / 4) := Finset.sum_le_card_nsmul J _ _ hall
  have hcard : J.card ≤ 3 := (Finset.card_le_univ J).trans (le_of_eq (Fintype.card_fin 3))
  have hge : p501_psi n a J y0 ≤ p501_psi n a J y := isMinOn_iff.1 hmin y hy
  rw [nsmul_eq_mul] at hsum
  have hc : (J.card : ℝ) ≤ 3 := by exact_mod_cast hcard
  nlinarith

-- MODULE 4: iteration on the unit sphere of the span (T3)
theorem p501_r_mem (n : Fin 3 → E) (J : Finset (Fin 3)) (i : Fin 3) (hi : i ∈ J) (x : E)
    (hx : x ∈ Submodule.span ℝ (n '' (J : Set (Fin 3)))) :
    p501_r n i x ∈ Submodule.span ℝ (n '' (J : Set (Fin 3))) := by
  rw [p501_r_apply]
  exact Submodule.sub_mem _ hx (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_coe.2 hi, rfl⟩))

theorem p501_iter (n : Fin 3 → E) (a : E) (J : Finset (Fin 3)) (M : ℕ) (ε : ℝ)
    (hstep : ∀ x : E, x ∈ Submodule.span ℝ (n '' (J : Set (Fin 3))) → ‖x‖ = 1 →
      p501_Reach n J M x ∨ ∃ i ∈ J, @inner ℝ E _ a x + ε ≤ @inner ℝ E _ a (p501_r n i x)) :
    ∀ k : ℕ, ∀ x : E, x ∈ Submodule.span ℝ (n '' (J : Set (Fin 3))) → ‖x‖ = 1 →
      ‖a‖ - (k : ℝ) * ε < @inner ℝ E _ a x → p501_Reach n J (k + M) x := by
  intro k
  induction k with
  | zero =>
    intro x hxS hx1 hlt
    exfalso
    have h1 := real_inner_le_norm a x
    rw [hx1, mul_one] at h1
    rw [Nat.cast_zero, zero_mul, sub_zero] at hlt
    linarith
  | succ k ih =>
    intro x hxS hx1 hlt
    rcases hstep x hxS hx1 with h | ⟨i, hi, hrise⟩
    · exact p501_Reach_mono n J M (k + 1 + M) (by omega) x h
    · have hlt' : ‖a‖ - (k : ℝ) * ε < @inner ℝ E _ a (p501_r n i x) := by
        rw [Nat.cast_succ] at hlt
        linarith
      have hn1 : ‖p501_r n i x‖ = 1 := by
        rw [LinearIsometryEquiv.norm_map]
        exact hx1
      obtain ⟨l, h1, h2, h3⟩ := ih (p501_r n i x) (p501_r_mem n J i hi x hxS) hn1 hlt'
      refine ⟨i :: l, ?_, ?_, ?_⟩
      · rw [List.length_cons]
        omega
      · intro j hj
        rcases List.mem_cons.1 hj with h | h
        · rw [h]
          exact hi
        · exact h2 j h
      · intro j hj
        rw [p501_W_cons]
        exact h3 j hj

theorem p501_sph (n : Fin 3 → E) (a : E) (ha : ∀ i, 0 < @inner ℝ E _ a (n i)) (J : Finset (Fin 3)) (M : ℕ)
    (hM : ∀ t : Finset (Fin 3), t ⊂ J → ∀ x : E, p501_Reach n t M x) :
    ∃ N : ℕ, ∀ x : E, x ∈ Submodule.span ℝ (n '' (J : Set (Fin 3))) → ‖x‖ = 1 → p501_Reach n J N x := by
  have hcl : IsClosed {x : E | x ∈ Submodule.span ℝ (n '' (J : Set (Fin 3))) ∧ ‖x‖ = 1} :=
    IsClosed.inter (Submodule.closed_of_finiteDimensional _) (isClosed_eq continuous_norm continuous_const)
  have hS : IsCompact {x : E | x ∈ Submodule.span ℝ (n '' (J : Set (Fin 3))) ∧ ‖x‖ = 1} :=
    IsCompact.of_isClosed_subset (isCompact_sphere (0 : E) 1) hcl (fun x hx => mem_sphere_zero_iff_norm.2 hx.2)
  have hK : IsCompact ({x : E | x ∈ Submodule.span ℝ (n '' (J : Set (Fin 3))) ∧ ‖x‖ = 1} \
      interior {x : E | p501_Reach n J M x}) := IsCompact.diff hS isOpen_interior
  have hviol : ∀ y ∈ ({x : E | x ∈ Submodule.span ℝ (n '' (J : Set (Fin 3))) ∧ ‖x‖ = 1} \
      interior {x : E | p501_Reach n J M x}), ∃ i ∈ J, @inner ℝ E _ (n i) y < 0 := by
    intro y hy
    by_contra hcon
    have hC : ∀ i ∈ J, 0 ≤ @inner ℝ E _ (n i) y := fun i hi => not_lt.1 (fun h => hcon ⟨i, hi, h⟩)
    obtain ⟨δ, hδ, hb⟩ := p501_local n J M hM y hy.1.1 hy.1.2 hC
    exact hy.2 (mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (Metric.ball_mem_nhds y hδ)
      (fun x hx => hb x (Metric.mem_ball.1 hx))))
  obtain ⟨ε, hε, hgap⟩ := p501_gap n a ha J _ hK hviol
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * ‖a‖ / ε)
  refine ⟨k + M, fun x hxS hx1 => p501_iter n a J M ε ?_ k x hxS hx1 ?_⟩
  · intro x hxS hx1
    by_cases hin : x ∈ interior {x : E | p501_Reach n J M x}
    · have h6 : x ∈ {x : E | p501_Reach n J M x} := interior_subset hin
      exact Or.inl h6
    · exact Or.inr (hgap x ⟨⟨hxS, hx1⟩, hin⟩)
  · have h1 := abs_real_inner_le_norm a x
    rw [hx1, mul_one] at h1
    have h2 := neg_le_of_abs_le h1
    have h3 : 2 * ‖a‖ < (k : ℝ) * ε := (div_lt_iff₀ hε).1 hk
    linarith

-- MODULE 5: extension to all vectors (T4) and the induction over subfamilies of walls (T)
theorem p501_ext (n : Fin 3 → E) (J : Finset (Fin 3)) (N : ℕ)
    (h : ∀ x : E, x ∈ Submodule.span ℝ (n '' (J : Set (Fin 3))) → ‖x‖ = 1 → p501_Reach n J N x) (x : E) :
    p501_Reach n J N x := by
  obtain ⟨y, hy, z, hz, rfl⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := Submodule.span ℝ (n '' (J : Set (Fin 3)))) x
  have hz0 : ∀ i ∈ J, @inner ℝ E _ (n i) z = 0 := fun i hi =>
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_image_of_mem n (Finset.mem_coe.2 hi))) hz
  by_cases hy0 : y = 0
  · refine ⟨[], Nat.zero_le _, fun i hi => absurd hi List.not_mem_nil, fun i hi => ?_⟩
    rw [p501_W_nil, hy0, zero_add, hz0 i hi]
  · have hn : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have hu1 : ‖‖y‖⁻¹ • y‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    obtain ⟨l, h1, h2, h3⟩ := h (‖y‖⁻¹ • y) (Submodule.smul_mem _ _ hy) hu1
    refine ⟨l, h1, h2, fun i hi => ?_⟩
    have hWz : p501_W n l z = z := p501_W_fix n z l (fun j hj => hz0 j (h2 j hj))
    have hy' : ‖y‖ • (‖y‖⁻¹ • y) = y := by
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have h5 : p501_W n l (‖y‖ • (‖y‖⁻¹ • y)) = ‖y‖ • p501_W n l (‖y‖⁻¹ • y) := map_smul _ _ _
    rw [hy'] at h5
    rw [map_add, hWz, h5, inner_add_right, inner_smul_right, hz0 i hi, add_zero]
    exact mul_nonneg hn.le (h3 i hi)

theorem p501_all (n : Fin 3 → E) (a : E) (ha : ∀ i, 0 < @inner ℝ E _ a (n i)) :
    ∀ J : Finset (Fin 3), ∃ N : ℕ, ∀ x : E, p501_Reach n J N x := by
  intro J
  induction J using Finset.strongInduction with
  | H J IH =>
    have h1 : ∀ t : Finset (Fin 3), ∃ N : ℕ, t ⊂ J → ∀ x : E, p501_Reach n t N x := by
      intro t
      by_cases ht : t ⊂ J
      · obtain ⟨N, hN⟩ := IH t ht
        exact ⟨N, fun _ => hN⟩
      · exact ⟨0, fun h => absurd h ht⟩
    choose f hf using h1
    have hM : ∀ t : Finset (Fin 3), t ⊂ J → ∀ x : E, p501_Reach n t (Finset.univ.sum f) x := fun t ht x =>
      p501_Reach_mono n t (f t) _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)) x (hf t ht x)
    obtain ⟨N, hN⟩ := p501_sph n a ha J _ hM
    exact ⟨N, p501_ext n J N hN⟩

-- MODULE 6: a vector with positive inner products with the three normals (A)
theorem p501_exists_a (n : Fin 3 → E) (hn : LinearIndependent ℝ n) : ∃ a : E, ∀ i, 0 < @inner ℝ E _ a (n i) := by
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace]
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin 3) ℝ E, ∀ i, b i = n i :=
    ⟨basisOfLinearIndependentOfCardEqFinrank hn hcard,
      fun i => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hn hcard) i⟩
  refine ⟨(InnerProductSpace.toDual ℝ E).symm
    (LinearMap.toContinuousLinearMap (Module.Basis.constr b ℝ (fun _ : Fin 3 => (1 : ℝ)))), fun i => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap', ← hb i, Module.Basis.constr_basis]
  exact one_pos

-- MODULE 7: the recursive region and words (R), the finite stage
def p501_s (k : ℕ) : Fin 3 := ⟨k % 3, Nat.mod_lt k (Nat.succ_pos 2)⟩

theorem p501_region_succ (n : Fin 3 → E) (s : ℕ → Fin 3) (k : ℕ) :
    region n s (k + 1) = region n s k ∪ ((fun x : E => p501_r n (s k) x) '' region n s k) := rfl

theorem p501_region_sphere (n : Fin 3 → E) (s : ℕ → Fin 3) : ∀ (k : ℕ) (x : E), x ∈ region n s k → ‖x‖ = 1 := by
  intro k
  induction k with
  | zero =>
    intro x hx
    exact hx.1
  | succ k ih =>
    intro x hx
    rw [p501_region_succ] at hx
    rcases hx with hx | ⟨y, hy, hyx⟩
    · exact ih x hx
    · rw [← hyx]
      show ‖p501_r n (s k) y‖ = 1
      rw [LinearIsometryEquiv.norm_map]
      exact ih y hy

theorem p501_region_mono (n : Fin 3 → E) (s : ℕ → Fin 3) (k : ℕ) : ∀ j : ℕ, region n s k ⊆ region n s (k + j) := by
  intro j
  induction j with
  | zero => exact subset_rfl
  | succ j ih =>
    intro x hx
    rw [← add_assoc, p501_region_succ]
    exact Or.inl (ih hx)

theorem p501_region_refl (n : Fin 3 → E) (s : ℕ → Fin 3) (k : ℕ) (x : E) (h : p501_r n (s k) x ∈ region n s k) :
    x ∈ region n s (k + 1) := by
  rw [p501_region_succ]
  exact Or.inr ⟨p501_r n (s k) x, h, Submodule.reflection_reflection _ x⟩

theorem p501_word (n : Fin 3 → E) : ∀ (l : List (Fin 3)) (x : E),
    p501_W n l x ∈ region n p501_s 0 → x ∈ region n p501_s (3 * l.length) := by
  intro l
  induction l with
  | nil =>
    intro x hx
    exact hx
  | cons i l ih =>
    intro x hx
    rw [p501_W_cons] at hx
    have h2 := p501_region_mono n p501_s (3 * l.length) i.val (ih _ hx)
    have hs : p501_s (3 * l.length + i.val) = i := by
      apply Fin.ext
      show (3 * l.length + i.val) % 3 = i.val
      have hi := i.isLt
      omega
    have h3 : p501_r n (p501_s (3 * l.length + i.val)) x ∈ region n p501_s (3 * l.length + i.val) := by
      rw [hs]
      exact h2
    have h4 := p501_region_mono n p501_s (3 * l.length + i.val + 1) (2 - i.val)
      (p501_region_refl n p501_s (3 * l.length + i.val) x h3)
    have he : 3 * l.length + i.val + 1 + (2 - i.val) = 3 * (i :: l).length := by
      rw [List.length_cons]
      have hi := i.isLt
      omega
    rw [he] at h4
    exact h4

theorem p501_final (n : Fin 3 → E) (hn : LinearIndependent ℝ n) :
    ∃ K : ℕ, region n p501_s K = Metric.sphere (0 : E) 1 := by
  obtain ⟨a, ha⟩ := p501_exists_a n hn
  obtain ⟨N, hN⟩ := p501_all n a ha Finset.univ
  refine ⟨3 * N, Set.Subset.antisymm
    (fun x hx => mem_sphere_zero_iff_norm.2 (p501_region_sphere n p501_s _ x hx)) (fun x hx => ?_)⟩
  obtain ⟨l, h1, _, h3⟩ := hN x
  have hn1 : ‖p501_W n l x‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.1 hx
  have h0 : p501_W n l x ∈ region n p501_s 0 := ⟨hn1, fun i => h3 i (Finset.mem_univ i)⟩
  have h4 := p501_region_mono n p501_s (3 * l.length) (3 * N - 3 * l.length) (p501_word n l x h0)
  have he : 3 * l.length + (3 * N - 3 * l.length) = 3 * N := by omega
  rw [he] at h4
  exact h4

end Mo78157Corrected

open OMA.S_mo_78157 Mo78157Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_78157.main := by
  have key : ∀ n : Fin 3 → E, LinearIndependent ℝ n →
      ∃ s : ℕ → Fin 3, ∃ K : ℕ, region n s K = Metric.sphere (0 : E) 1 :=
    fun n hn => ⟨p501_s, p501_final n hn⟩
  refine ⟨fun n hn => ?_, key⟩
  obtain ⟨s, K, hK⟩ := key n hn
  refine ⟨s, Set.Subset.antisymm (Set.iUnion_subset
    (fun k x hx => mem_sphere_zero_iff_norm.2 (p501_region_sphere n s k x hx))) ?_⟩
  rw [← hK]
  exact Set.subset_iUnion (fun k => region n s k) K
