import OMAStatements.S_mo_425001

import Mathlib

/-!
# mo-425001: relative polynomial approximation of a linear family of analytic functions

First part: exp(p z) - 1 with p = 2 pi i (m+1) has m+2 zeros in the unit disc. Second part: for one function, the
number of zeros near U is bounded through the maximum modulus principle by the ratio of an upper bound on a larger
disc and a lower bound on a circle; dividing out the zeros leaves a zero-free factor bounded above and below. The
bounds are stable under small changes of the parameter, and the unit sphere of a complement of the kernel of
p ↦ f(·, p) is compact, which gives uniform constants; homogeneity does the rest.
-/

namespace Mo425001Corrected
open OMA.S_mo_425001

-- MODULE 1: products of linear factors over a multiset of roots
noncomputable def p541_P (s : Multiset ℂ) (z : ℂ) : ℂ := (Multiset.map (fun w => z - w) s).prod

noncomputable def p541_filt (A : Set ℂ) (s : Multiset ℂ) : Multiset ℂ :=
  @Multiset.filter ℂ (fun w => w ∈ A) (fun w => Classical.propDecidable (w ∈ A)) s

theorem p541_P_zero (z : ℂ) : p541_P 0 z = 1 := by
  unfold p541_P; rw [Multiset.map_zero, Multiset.prod_zero]

theorem p541_P_cons (w : ℂ) (s : Multiset ℂ) (z : ℂ) : p541_P (w ::ₘ s) z = (z - w) * p541_P s z := by
  unfold p541_P; rw [Multiset.map_cons, Multiset.prod_cons]

theorem p541_P_add (s t : Multiset ℂ) (z : ℂ) : p541_P (s + t) z = p541_P s z * p541_P t z := by
  unfold p541_P; rw [Multiset.map_add, Multiset.prod_add]

theorem p541_P_norm_le (s : Multiset ℂ) (z : ℂ) (D : ℝ) (hD : 0 ≤ D) (h : ∀ w ∈ s, ‖z - w‖ ≤ D) :
    ‖p541_P s z‖ ≤ D ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => rw [p541_P_zero, Multiset.card_zero, pow_zero, norm_one]
  | cons w s ih =>
    rw [p541_P_cons, Multiset.card_cons, norm_mul, pow_succ, mul_comm ‖z - w‖]
    exact mul_le_mul (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))) (h w (Multiset.mem_cons_self w s))
      (norm_nonneg _) (pow_nonneg hD _)

theorem p541_P_norm_ge (s : Multiset ℂ) (z : ℂ) (d : ℝ) (hd : 0 ≤ d) (h : ∀ w ∈ s, d ≤ ‖z - w‖) :
    d ^ Multiset.card s ≤ ‖p541_P s z‖ := by
  induction s using Multiset.induction_on with
  | empty => rw [p541_P_zero, Multiset.card_zero, pow_zero, norm_one]
  | cons w s ih =>
    rw [p541_P_cons, Multiset.card_cons, norm_mul, pow_succ, mul_comm (‖z - w‖)]
    exact mul_le_mul (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))) (h w (Multiset.mem_cons_self w s))
      hd (norm_nonneg _)

theorem p541_P_diff (s : Multiset ℂ) : Differentiable ℂ (p541_P s) := by
  induction s using Multiset.induction_on with
  | empty =>
    have h0 : p541_P 0 = fun _ => (1 : ℂ) := funext p541_P_zero
    rw [h0]; exact differentiable_const _
  | cons w s ih =>
    have h0 : p541_P (w ::ₘ s) = fun z => (z - w) * p541_P s z := funext (p541_P_cons w s)
    rw [h0]; exact (differentiable_id.sub_const w).mul ih

theorem p541_P_eval (s : Multiset ℂ) (z : ℂ) :
    Polynomial.eval z (Multiset.map (fun w => Polynomial.X - Polynomial.C w) s).prod = p541_P s z := by
  unfold p541_P
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro w _
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

theorem p541_P_natDegree (s : Multiset ℂ) :
    (Multiset.map (fun w => (Polynomial.X : Polynomial ℂ) - Polynomial.C w) s).prod.natDegree = Multiset.card s :=
  Polynomial.natDegree_multiset_prod_X_sub_C_eq_card s

theorem p541_filt_mem (A : Set ℂ) (s : Multiset ℂ) (w : ℂ) (h : w ∈ p541_filt A s) : w ∈ A ∧ w ∈ s := by
  unfold p541_filt at h
  have h1 := (@Multiset.mem_filter ℂ (fun w => w ∈ A) (fun w => Classical.propDecidable (w ∈ A)) w s).mp h
  exact ⟨h1.2, h1.1⟩

theorem p541_filt_split (A : Set ℂ) (s : Multiset ℂ) : ∃ s' : Multiset ℂ, s = p541_filt A s + s' := by
  unfold p541_filt
  exact ⟨_, (@Multiset.filter_add_not ℂ (fun w => w ∈ A) (fun w => Classical.propDecidable (w ∈ A)) s).symm⟩

theorem p541_filt_card_cons (A : Set ℂ) (s : Multiset ℂ) (w : ℂ) :
    Multiset.card (p541_filt A s) ≤ Multiset.card (p541_filt A (w ::ₘ s)) ∧
    (w ∈ A → Multiset.card (p541_filt A s) + 1 ≤ Multiset.card (p541_filt A (w ::ₘ s))) := by
  unfold p541_filt
  by_cases hw : w ∈ A
  · rw [@Multiset.filter_cons_of_pos ℂ (fun w => w ∈ A) (fun w => Classical.propDecidable (w ∈ A)) w s hw, Multiset.card_cons]
    exact ⟨Nat.le_succ _, fun _ => le_refl _⟩
  · rw [@Multiset.filter_cons_of_neg ℂ (fun w => w ∈ A) (fun w => Classical.propDecidable (w ∈ A)) w s hw]
    exact ⟨le_refl _, fun h => absurd h hw⟩

theorem p541_card_le (t : Finset ℂ) (A : ℂ → Set ℂ) (s : Multiset ℂ) (h : ∀ w ∈ s, ∃ a ∈ t, w ∈ A a) :
    Multiset.card s ≤ ∑ a ∈ t, Multiset.card (p541_filt (A a) s) := by
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.card_zero]; exact Nat.zero_le _
  | cons w s ih =>
    obtain ⟨a0, ha0, hwa0⟩ := h w (Multiset.mem_cons_self w s)
    have ih' := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    rw [Multiset.card_cons]
    have h1 : ∑ a ∈ t, Multiset.card (p541_filt (A a) s) + 1 ≤
        ∑ a ∈ t, Multiset.card (p541_filt (A a) (w ::ₘ s)) := by
      rw [← Finset.add_sum_erase t _ ha0, ← Finset.add_sum_erase t _ ha0]
      have h2 := (p541_filt_card_cons (A a0) s w).2 hwa0
      have h3 : ∑ a ∈ t.erase a0, Multiset.card (p541_filt (A a) s) ≤
          ∑ a ∈ t.erase a0, Multiset.card (p541_filt (A a) (w ::ₘ s)) :=
        Finset.sum_le_sum (fun a _ => (p541_filt_card_cons (A a) s w).1)
      omega
    omega

-- MODULE 2: maximum modulus on a ball, the disc bound for the number of roots, a root is far from large values
theorem p541_maxmod (a : ℂ) (R C : ℝ) (hR : 0 < R) (h : ℂ → ℂ) (V : Set ℂ) (hV : Metric.closedBall a R ⊆ V)
    (hh : DifferentiableOn ℂ h V) (hC : ∀ z ∈ Metric.sphere a R, ‖h z‖ ≤ C) (z : ℂ)
    (hz : z ∈ Metric.closedBall a R) : ‖h z‖ ≤ C := by
  have hd : DiffContOnCl ℂ h (Metric.ball a R) := hh.diffContOnCl_ball hV
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd ?_ ?_
  · intro w hw
    rw [frontier_ball a hR.ne'] at hw
    exact hC w hw
  · rw [closure_ball a hR.ne']; exact hz

theorem p541_tri (z w a : ℂ) : ‖z - a‖ ≤ ‖z - w‖ + ‖w - a‖ := by
  have h := norm_add_le (z - w) (w - a)
  rwa [sub_add_sub_cancel] at h

theorem p541_disc_bound (V : Set ℂ) (f h : ℂ → ℂ) (a : ℂ) (r M η : ℝ) (s : Multiset ℂ) (hr : 0 < r)
    (hV : Metric.closedBall a (5 * r) ⊆ V) (hh : DifferentiableOn ℂ h V)
    (hf : ∀ z ∈ V, f z = p541_P s z * h z) (hs : ∀ w ∈ s, w ∈ Metric.closedBall a r)
    (hM : ∀ z ∈ Metric.closedBall a (5 * r), ‖f z‖ ≤ M) (hη : ∀ z ∈ Metric.sphere a r, η ≤ ‖f z‖) :
    2 ^ Multiset.card s * η ≤ M := by
  have h4 : (0:ℝ) < (4 * r) ^ Multiset.card s := pow_pos (by linarith) _
  have hfr : ∀ z ∈ Metric.sphere a (5 * r), ‖h z‖ ≤ M / (4 * r) ^ Multiset.card s := by
    intro z hz
    have hzc : z ∈ Metric.closedBall a (5 * r) := Metric.sphere_subset_closedBall hz
    have hP : (4 * r) ^ Multiset.card s ≤ ‖p541_P s z‖ := by
      apply p541_P_norm_ge s z (4 * r) (by linarith)
      intro w hw
      have h1 := hs w hw
      rw [mem_closedBall_iff_norm] at h1
      rw [mem_sphere_iff_norm] at hz
      have h2 := p541_tri z w a
      linarith
    have h1 := hM z hzc
    rw [hf z (hV hzc), norm_mul] at h1
    rw [le_div_iff₀ h4]
    calc ‖h z‖ * (4 * r) ^ Multiset.card s ≤ ‖h z‖ * ‖p541_P s z‖ := mul_le_mul_of_nonneg_left hP (norm_nonneg _)
      _ = ‖p541_P s z‖ * ‖h z‖ := mul_comm _ _
      _ ≤ M := h1
  have hnr : ‖a + (r:ℂ) - a‖ = r := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hz0 : a + (r:ℂ) ∈ Metric.sphere a r := by
    rw [mem_sphere_iff_norm]; exact hnr
  have hz0c : a + (r:ℂ) ∈ Metric.closedBall a (5 * r) := by
    rw [mem_closedBall_iff_norm, hnr]; linarith
  have hh0 := p541_maxmod a (5 * r) _ (by linarith) h V hV hh hfr _ hz0c
  have hP0 : ‖p541_P s (a + (r:ℂ))‖ ≤ (2 * r) ^ Multiset.card s := by
    apply p541_P_norm_le s _ (2 * r) (by linarith)
    intro w hw
    have h1 := hs w hw
    rw [mem_closedBall_iff_norm] at h1
    have h2 := p541_tri (a + (r:ℂ)) a w
    rw [hnr, norm_sub_rev a w] at h2
    linarith
  have h5 := hη _ hz0
  rw [hf _ (hV hz0c), norm_mul] at h5
  have h6 : (4 * r) ^ Multiset.card s = 2 ^ Multiset.card s * (2 * r) ^ Multiset.card s := by
    rw [← mul_pow]; congr 1; ring
  rw [le_div_iff₀ h4, h6] at hh0
  have h7 : η ≤ (2 * r) ^ Multiset.card s * ‖h (a + (r:ℂ))‖ :=
    h5.trans (mul_le_mul_of_nonneg_right hP0 (norm_nonneg _))
  have h8 : 2 ^ Multiset.card s * η ≤ 2 ^ Multiset.card s * ((2 * r) ^ Multiset.card s * ‖h (a + (r:ℂ))‖) :=
    mul_le_mul_of_nonneg_left h7 (pow_nonneg (by norm_num) _)
  calc 2 ^ Multiset.card s * η ≤ 2 ^ Multiset.card s * ((2 * r) ^ Multiset.card s * ‖h (a + (r:ℂ))‖) := h8
    _ = ‖h (a + (r:ℂ))‖ * (2 ^ Multiset.card s * (2 * r) ^ Multiset.card s) := by ring
    _ ≤ M := hh0

theorem p541_root_far (V : Set ℂ) (f k : ℂ → ℂ) (a w z0 : ℂ) (r M η : ℝ) (hr : 0 < r)
    (hV : Metric.closedBall a (5 * r) ⊆ V) (hk : DifferentiableOn ℂ k V)
    (hf : ∀ z ∈ V, f z = (z - w) * k z) (hw : w ∈ Metric.closedBall a r)
    (hM : ∀ z ∈ Metric.closedBall a (5 * r), ‖f z‖ ≤ M) (hη0 : 0 < η) (hηM : η ≤ M) (hη : η ≤ ‖f z0‖) :
    4 * r * η / M ≤ ‖z0 - w‖ := by
  have hMp : 0 < M := lt_of_lt_of_le hη0 hηM
  have h4r : (0:ℝ) < 4 * r := by linarith
  rw [mem_closedBall_iff_norm] at hw
  rw [div_le_iff₀ hMp]
  by_cases hz : z0 ∈ Metric.closedBall a (5 * r)
  · have hfr : ∀ z ∈ Metric.sphere a (5 * r), ‖k z‖ ≤ M / (4 * r) := by
      intro z hz'
      have hzc := Metric.sphere_subset_closedBall hz'
      rw [mem_sphere_iff_norm] at hz'
      have h2 := p541_tri z w a
      have h1 := hM z hzc
      rw [hf z (hV hzc), norm_mul] at h1
      rw [le_div_iff₀ h4r]
      have h3 : (4 * r) * ‖k z‖ ≤ ‖z - w‖ * ‖k z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      linarith
    have h0 := p541_maxmod a (5 * r) _ (by linarith) k V hV hk hfr z0 hz
    rw [le_div_iff₀ h4r] at h0
    rw [hf z0 (hV hz), norm_mul] at hη
    have h3 : ‖z0 - w‖ * (‖k z0‖ * (4 * r)) ≤ ‖z0 - w‖ * M := mul_le_mul_of_nonneg_left h0 (norm_nonneg _)
    have h4 : η * (4 * r) ≤ ‖z0 - w‖ * ‖k z0‖ * (4 * r) := mul_le_mul_of_nonneg_right hη (by linarith)
    linarith
  · rw [mem_closedBall_iff_norm, not_le] at hz
    have h2 := p541_tri z0 w a
    have h3 : 4 * r * η ≤ 4 * r * M := mul_le_mul_of_nonneg_left hηM (by linarith)
    have h4 : 4 * r * M ≤ ‖z0 - w‖ * M := mul_le_mul_of_nonneg_right (by linarith) hMp.le
    linarith

-- MODULE 3: maximal factorisation
theorem p541_maxfact (V T : Set ℂ) (hV : IsOpen V) (hT : T ⊆ V) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f V) (N : ℕ)
    (hN : ∀ (s : Multiset ℂ) (h : ℂ → ℂ), (∀ w ∈ s, w ∈ T) → DifferentiableOn ℂ h V →
      (∀ z ∈ V, f z = p541_P s z * h z) → Multiset.card s ≤ N) :
    ∃ (s : Multiset ℂ) (g : ℂ → ℂ), (∀ w ∈ s, w ∈ T) ∧ DifferentiableOn ℂ g V ∧
      (∀ z ∈ V, f z = p541_P s z * g z) ∧ ∀ z ∈ T, g z ≠ 0 := by
  have key : ∀ k : ℕ, (∃ (s : Multiset ℂ) (g : ℂ → ℂ), (∀ w ∈ s, w ∈ T) ∧ DifferentiableOn ℂ g V ∧
      (∀ z ∈ V, f z = p541_P s z * g z) ∧ ∀ z ∈ T, g z ≠ 0) ∨
      (∃ (s : Multiset ℂ) (g : ℂ → ℂ), (∀ w ∈ s, w ∈ T) ∧ DifferentiableOn ℂ g V ∧
      (∀ z ∈ V, f z = p541_P s z * g z) ∧ Multiset.card s = k) := by
    intro k
    induction k with
    | zero =>
      right
      refine ⟨0, f, fun w hw => absurd hw (Multiset.notMem_zero w), hf, fun z _ => ?_, Multiset.card_zero⟩
      rw [p541_P_zero, one_mul]
    | succ k ih =>
      rcases ih with ih | ⟨s, g, hs, hg, hfg, hc⟩
      · exact Or.inl ih
      · by_cases hz : ∀ z ∈ T, g z ≠ 0
        · exact Or.inl ⟨s, g, hs, hg, hfg, hz⟩
        · right
          obtain ⟨w, hw'⟩ := not_forall.mp hz
          obtain ⟨hw, hgw'⟩ := Classical.not_imp.mp hw'
          have hgw : g w = 0 := not_not.mp hgw'
          refine ⟨w ::ₘ s, dslope g w, ?_, ?_, ?_, ?_⟩
          · intro x hx
            rcases Multiset.mem_cons.mp hx with hxw | hx
            · rw [hxw]; exact hw
            · exact hs x hx
          · exact (Complex.differentiableOn_dslope (hV.mem_nhds (hT hw))).mpr hg
          · intro z hz
            have h1 := sub_smul_dslope g w z
            rw [hgw, sub_zero, smul_eq_mul] at h1
            rw [hfg z hz, p541_P_cons, ← h1]; ring
          · rw [Multiset.card_cons, hc]
  rcases key (N + 1) with h | ⟨s, g, hs, hg, hfg, hc⟩
  · exact h
  · have h1 := hN s g hs hg hfg
    omega

-- MODULE 4: the core lemma (uniform constants for all functions with the bounds M, η on a fixed system of discs)
theorem p541_core_bound (V : Set ℂ) (t : Finset ℂ) (r : ℂ → ℝ) (hr : ∀ a ∈ t, 0 < r a)
    (hball : ∀ a ∈ t, Metric.closedBall a (5 * r a) ⊆ V) (M η : ℝ) (hη : 0 < η) (N0 : ℕ) (hN0 : M < 2 ^ N0 * η)
    (f : ℂ → ℂ) (hM : ∀ a ∈ t, ∀ z ∈ Metric.closedBall a (5 * r a), ‖f z‖ ≤ M)
    (hηf : ∀ a ∈ t, ∀ z ∈ Metric.sphere a (r a), η ≤ ‖f z‖)
    (s : Multiset ℂ) (h : ℂ → ℂ) (hs : ∀ w ∈ s, w ∈ ⋃ a ∈ t, Metric.closedBall a (r a))
    (hh : DifferentiableOn ℂ h V) (hf : ∀ z ∈ V, f z = p541_P s z * h z) :
    Multiset.card s ≤ t.card * N0 := by
  have h1 := p541_card_le t (fun a => Metric.closedBall a (r a)) s (fun w hw => by
    have h0 := hs w hw
    rw [Set.mem_iUnion₂] at h0
    obtain ⟨a, ha, hwa⟩ := h0
    exact ⟨a, ha, hwa⟩)
  have h2 : ∑ a ∈ t, Multiset.card (p541_filt (Metric.closedBall a (r a)) s) ≤ ∑ a ∈ t, N0 := by
    apply Finset.sum_le_sum
    intro a ha
    obtain ⟨s', hs'⟩ := p541_filt_split (Metric.closedBall a (r a)) s
    have hfac : ∀ z ∈ V, f z = p541_P (p541_filt (Metric.closedBall a (r a)) s) z * (p541_P s' z * h z) := by
      intro z hz
      rw [hf z hz, ← mul_assoc, ← p541_P_add, ← hs']
    have h3 := p541_disc_bound V f (fun z => p541_P s' z * h z) a (r a) M η
      (p541_filt (Metric.closedBall a (r a)) s) (hr a ha) (hball a ha)
      (((p541_P_diff s').differentiableOn).mul hh) hfac
      (fun w hw => (p541_filt_mem _ s w hw).1) (hM a ha) (hηf a ha)
    by_contra hcon
    rw [not_le] at hcon
    have h4 : (2:ℝ) ^ N0 ≤ 2 ^ Multiset.card (p541_filt (Metric.closedBall a (r a)) s) :=
      pow_le_pow_right₀ (by norm_num) hcon.le
    have h5 := mul_le_mul_of_nonneg_right h4 hη.le
    linarith
  rw [Finset.sum_const, smul_eq_mul] at h2
  exact h1.trans h2

theorem p541_core_lower (V : Set ℂ) (a : ℂ) (ra E η : ℝ) (N : ℕ) (hra : 0 < ra) (hE : 1 ≤ E) (hη : 0 < η)
    (hball : Metric.closedBall a ra ⊆ V) (hDist : ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ E)
    (f g : ℂ → ℂ) (s : Multiset ℂ) (hsV : ∀ w ∈ s, w ∈ V) (hsN : Multiset.card s ≤ N)
    (hg : DifferentiableOn ℂ g V) (hfg : ∀ z ∈ V, f z = p541_P s z * g z)
    (hg0 : ∀ z ∈ Metric.closedBall a ra, g z ≠ 0)
    (hηf : ∀ z ∈ Metric.sphere a ra, η ≤ ‖f z‖) (z : ℂ) (hz : z ∈ Metric.closedBall a ra) :
    η / E ^ N ≤ ‖g z‖ := by
  have hE0 : (0:ℝ) < E := by linarith
  have hEN : (0:ℝ) < E ^ N := pow_pos hE0 N
  have hd : DifferentiableOn ℂ (fun z => (g z)⁻¹) (Metric.closedBall a ra) := (hg.mono hball).fun_inv hg0
  have hfr : ∀ x ∈ Metric.sphere a ra, ‖(g x)⁻¹‖ ≤ E ^ N / η := by
    intro x hx
    have hxV := hball (Metric.sphere_subset_closedBall hx)
    have h1 := hηf x hx
    rw [hfg x hxV, norm_mul] at h1
    have hP : ‖p541_P s x‖ ≤ E ^ N := by
      refine (p541_P_norm_le s x E hE0.le (fun w hw => ?_)).trans (pow_le_pow_right₀ hE hsN)
      rw [← dist_eq_norm]; exact hDist x hxV w (hsV w hw)
    have hgp : 0 < ‖g x‖ := norm_pos_iff.mpr (hg0 x (Metric.sphere_subset_closedBall hx))
    rw [norm_inv, inv_le_comm₀ hgp (div_pos hEN hη), inv_div, div_le_iff₀ hEN]
    calc η ≤ ‖p541_P s x‖ * ‖g x‖ := h1
      _ ≤ E ^ N * ‖g x‖ := mul_le_mul_of_nonneg_right hP hgp.le
      _ = ‖g x‖ * E ^ N := mul_comm _ _
  have h0 := p541_maxmod a ra _ hra (fun z => (g z)⁻¹) (Metric.closedBall a ra) (Set.Subset.refl _) hd hfr z hz
  have hgp : 0 < ‖g z‖ := norm_pos_iff.mpr (hg0 z hz)
  have h0' : ‖g z‖⁻¹ ≤ E ^ N / η := by rw [← norm_inv]; exact h0
  rw [inv_le_comm₀ hgp (div_pos hEN hη), inv_div] at h0'
  exact h0'

theorem p541_core_upper (V : Set ℂ) (a : ℂ) (ra d M : ℝ) (N : ℕ) (hra : 0 < ra) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hball : Metric.closedBall a ra ⊆ V)
    (f g : ℂ → ℂ) (s : Multiset ℂ) (hsN : Multiset.card s ≤ N)
    (hg : DifferentiableOn ℂ g V) (hfg : ∀ z ∈ V, f z = p541_P s z * g z)
    (hfar : ∀ z ∈ Metric.sphere a ra, ∀ w ∈ s, d ≤ ‖z - w‖)
    (hM : ∀ z ∈ Metric.sphere a ra, ‖f z‖ ≤ M) (z : ℂ) (hz : z ∈ Metric.closedBall a ra) :
    ‖g z‖ ≤ M / d ^ N := by
  have hdN : (0:ℝ) < d ^ N := pow_pos hd0 N
  refine p541_maxmod a ra _ hra g V hball hg (fun x hx => ?_) z hz
  have hxV := hball (Metric.sphere_subset_closedBall hx)
  have h1 := hM x hx
  rw [hfg x hxV, norm_mul] at h1
  have hP : d ^ N ≤ ‖p541_P s x‖ :=
    (pow_le_pow_of_le_one hd0.le hd1 hsN).trans (p541_P_norm_ge s x d hd0.le (hfar x hx))
  rw [le_div_iff₀ hdN]
  calc ‖g x‖ * d ^ N ≤ ‖g x‖ * ‖p541_P s x‖ := mul_le_mul_of_nonneg_left hP (norm_nonneg _)
    _ = ‖p541_P s x‖ * ‖g x‖ := mul_comm _ _
    _ ≤ M := h1

theorem p541_min_radius (t : Finset ℂ) (r : ℂ → ℝ) (hr : ∀ a ∈ t, 0 < r a) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ a ∈ t, ρ ≤ r a := by
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert a t ha ih =>
    obtain ⟨ρ, hρ, hρt⟩ := ih (fun b hb => hr b (Finset.mem_insert_of_mem hb))
    refine ⟨min ρ (r a), lt_min hρ (hr a (Finset.mem_insert_self a t)), fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with hba | hb
    · rw [hba]; exact min_le_right _ _
    · exact (min_le_left _ _).trans (hρt b hb)

theorem p541_core_far (V : Set ℂ) (t : Finset ℂ) (r : ℂ → ℝ) (hr : ∀ a ∈ t, 0 < r a)
    (hball : ∀ a ∈ t, Metric.closedBall a (5 * r a) ⊆ V) (M η ρ : ℝ) (hη : 0 < η) (hηM : η ≤ M)
    (hρ : ∀ a ∈ t, ρ ≤ r a)
    (f g : ℂ → ℂ) (hM : ∀ a ∈ t, ∀ z ∈ Metric.closedBall a (5 * r a), ‖f z‖ ≤ M)
    (s : Multiset ℂ) (hs : ∀ w ∈ s, w ∈ ⋃ a ∈ t, Metric.closedBall a (r a))
    (hg : DifferentiableOn ℂ g V) (hfg : ∀ z ∈ V, f z = p541_P s z * g z)
    (x : ℂ) (hx : η ≤ ‖f x‖) (w : ℂ) (hw : w ∈ s) : min 1 (4 * ρ * η / M) ≤ ‖x - w‖ := by
  have hMp : 0 < M := lt_of_lt_of_le hη hηM
  have h0 := hs w hw
  rw [Set.mem_iUnion₂] at h0
  obtain ⟨b, hb, hwb⟩ := h0
  obtain ⟨s', hs'⟩ := Multiset.exists_cons_of_mem hw
  have hfac : ∀ z ∈ V, f z = (z - w) * (p541_P s' z * g z) := by
    intro z hz
    rw [hfg z hz, hs', p541_P_cons, mul_assoc]
  have h1 := p541_root_far V f (fun z => p541_P s' z * g z) b w x (r b) M η (hr b hb) (hball b hb)
    (((p541_P_diff s').differentiableOn).mul hg) hfac hwb (hM b hb) hη hηM hx
  have h2 : 4 * ρ * η / M ≤ 4 * r b * η / M :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hρ b hb) (by norm_num)) hη.le) hMp.le
  exact (min_le_right _ _).trans (h2.trans h1)

theorem p541_core (V U : Set ℂ) (hV : IsOpen V) (D : ℝ) (hD : ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ D)
    (t : Finset ℂ) (r : ℂ → ℝ) (hr : ∀ a ∈ t, 0 < r a) (hball : ∀ a ∈ t, Metric.closedBall a (5 * r a) ⊆ V)
    (hU : U ⊆ ⋃ a ∈ t, Metric.ball a (r a)) (M η : ℝ) (hη : 0 < η) :
    ∃ (m : ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ ∀ f : ℂ → ℂ, DifferentiableOn ℂ f V →
      (∀ a ∈ t, ∀ z ∈ Metric.closedBall a (5 * r a), ‖f z‖ ≤ M) →
      (∀ a ∈ t, ∀ z ∈ Metric.sphere a (r a), η ≤ ‖f z‖) →
      ∃ Q : Polynomial ℂ, Q.natDegree ≤ m ∧
        ∀ z ∈ U, c₁ * ‖Polynomial.eval z Q‖ ≤ ‖f z‖ ∧ ‖f z‖ ≤ c₂ * ‖Polynomial.eval z Q‖ := by
  have hηM : η ≤ max M η := le_max_right _ _
  have hMp : 0 < max M η := lt_of_lt_of_le hη hηM
  obtain ⟨N0, hN0'⟩ := pow_unbounded_of_one_lt (max M η / η) (by norm_num : (1:ℝ) < 2)
  have hN0 : max M η < 2 ^ N0 * η := (div_lt_iff₀ hη).mp hN0'
  obtain ⟨ρ, hρ0, hρ⟩ := p541_min_radius t r hr
  have hd0 : 0 < min 1 (4 * ρ * η / max M η) :=
    lt_min one_pos (div_pos (mul_pos (mul_pos (by norm_num) hρ0) hη) hMp)
  have hEN : (0:ℝ) < max 1 D ^ (t.card * N0) := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  refine ⟨t.card * N0, η / max 1 D ^ (t.card * N0), max M η / min 1 (4 * ρ * η / max M η) ^ (t.card * N0),
    div_pos hη hEN, ?_⟩
  intro f hf hM hηf
  have hM' : ∀ a ∈ t, ∀ z ∈ Metric.closedBall a (5 * r a), ‖f z‖ ≤ max M η :=
    fun a ha z hz => (hM a ha z hz).trans (le_max_left _ _)
  have hTV : (⋃ a ∈ t, Metric.closedBall a (r a)) ⊆ V := by
    intro z hz
    rw [Set.mem_iUnion₂] at hz
    obtain ⟨a, ha, hza⟩ := hz
    exact hball a ha (Metric.closedBall_subset_closedBall (by linarith [hr a ha]) hza)
  obtain ⟨s, g, hs, hg, hfg, hg0⟩ := p541_maxfact V (⋃ a ∈ t, Metric.closedBall a (r a)) hV hTV f hf (t.card * N0)
    (fun s h hs hh hfh => p541_core_bound V t r hr hball (max M η) η hη N0 hN0 f hM' hηf s h hs hh hfh)
  have hsN : Multiset.card s ≤ t.card * N0 :=
    p541_core_bound V t r hr hball (max M η) η hη N0 hN0 f hM' hηf s g hs hg hfg
  refine ⟨(Multiset.map (fun w => Polynomial.X - Polynomial.C w) s).prod, ?_, ?_⟩
  · rw [p541_P_natDegree]; exact hsN
  intro z hz
  rw [p541_P_eval]
  have hz' := hU hz
  rw [Set.mem_iUnion₂] at hz'
  obtain ⟨a, ha, hza⟩ := hz'
  have hzc : z ∈ Metric.closedBall a (r a) := Metric.ball_subset_closedBall hza
  have hbr : Metric.closedBall a (r a) ⊆ V := fun x hx => hTV (Set.mem_iUnion₂.mpr ⟨a, ha, hx⟩)
  have hlow := p541_core_lower V a (r a) (max 1 D) η (t.card * N0) (hr a ha) (le_max_left _ _) hη hbr
    (fun x hx y hy => (hD x hx y hy).trans (le_max_right _ _)) f g s (fun w hw => hTV (hs w hw)) hsN hg hfg
    (fun x hx => hg0 x (Set.mem_iUnion₂.mpr ⟨a, ha, hx⟩)) (hηf a ha) z hzc
  have hup := p541_core_upper V a (r a) (min 1 (4 * ρ * η / max M η)) (max M η) (t.card * N0) (hr a ha) hd0
    (min_le_left _ _) hbr f g s hsN hg hfg
    (fun x hx w hw => p541_core_far V t r hr hball (max M η) η ρ hη hηM hρ f g hM' s hs hg hfg x (hηf a ha x hx) w hw)
    (fun x hx => hM' a ha x (Metric.closedBall_subset_closedBall (by linarith [hr a ha])
      (Metric.sphere_subset_closedBall hx))) z hzc
  rw [hfg z (hbr hzc), norm_mul]
  exact ⟨(mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hlow (norm_nonneg _)),
    (mul_le_mul_of_nonneg_left hup (norm_nonneg _)).trans_eq (mul_comm _ _)⟩

-- MODULE 5: a finite system of discs for one analytic function that is not identically zero
theorem p541_radius (V : Set ℂ) (hV : IsOpen V) (hVc : IsPreconnected V) (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f V)
    (z1 : ℂ) (hz1 : z1 ∈ V) (hfz1 : f z1 ≠ 0) (a : ℂ) (ha : a ∈ V) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall a (5 * r) ⊆ V ∧ ∀ z ∈ Metric.sphere a r, f z ≠ 0 := by
  rcases (hf a ha).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · exact absurd (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hVc ha h0 hz1) hfz1
  · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne
    obtain ⟨δ, hδ, hδf⟩ := hne
    obtain ⟨δ', hδ', hδV⟩ := Metric.isOpen_iff.mp hV a ha
    have hm : 0 < min δ δ' := lt_min hδ hδ'
    have hm1 : min δ δ' ≤ δ := min_le_left δ δ'
    have hm2 : min δ δ' ≤ δ' := min_le_right δ δ'
    refine ⟨min δ δ' / 6, div_pos hm (by norm_num), ?_, ?_⟩
    · intro z hz
      apply hδV
      rw [Metric.mem_closedBall] at hz
      rw [Metric.mem_ball]
      linarith
    · intro z hz
      rw [Metric.mem_sphere] at hz
      apply hδf
      · rw [hz]; linarith
      · rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro hza
        rw [hza, dist_self] at hz
        linarith

theorem p541_min_pos (K : Set ℂ) (hK : IsCompact K) (f : ℂ → ℂ) (hf : ContinuousOn f K) (h0 : ∀ z ∈ K, f z ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ z ∈ K, η ≤ ‖f z‖ := by
  rcases K.eq_empty_or_nonempty with hE | hne
  · exact ⟨1, one_pos, fun z hz => by rw [hE] at hz; exact absurd hz (Set.notMem_empty z)⟩
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hf.norm
    exact ⟨‖f x‖, norm_pos_iff.mpr (h0 x hx), fun z hz => isMinOn_iff.mp hmin z hz⟩

theorem p541_discs (V U : Set ℂ) (hV : IsOpen V) (hVc : IsPreconnected V) (hU : IsCompact U) (hUV : U ⊆ V)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f V) (z1 : ℂ) (hz1 : z1 ∈ V) (hfz1 : f z1 ≠ 0) :
    ∃ (t : Finset ℂ) (r : ℂ → ℝ) (M η : ℝ), 0 < η ∧ (∀ a ∈ t, 0 < r a) ∧
      (∀ a ∈ t, Metric.closedBall a (5 * r a) ⊆ V) ∧ U ⊆ ⋃ a ∈ t, Metric.ball a (r a) ∧
      (∀ a ∈ t, ∀ z ∈ Metric.closedBall a (5 * r a), ‖f z‖ ≤ M) ∧
      (∀ a ∈ t, ∀ z ∈ Metric.sphere a (r a), η ≤ ‖f z‖) := by
  have hrad : ∀ a, a ∈ V → ∃ r : ℝ, 0 < r ∧ Metric.closedBall a (5 * r) ⊆ V ∧ ∀ z ∈ Metric.sphere a r, f z ≠ 0 :=
    fun a ha => p541_radius V hV hVc f hf z1 hz1 hfz1 a ha
  choose! r hr0 hrV hrf using hrad
  obtain ⟨t, htU, hcov⟩ := hU.elim_nhds_subcover (fun a => Metric.ball a (r a))
    (fun a ha => Metric.ball_mem_nhds a (hr0 a (hUV ha)))
  have htV : ∀ a ∈ t, a ∈ V := fun a ha => hUV (htU a ha)
  have hcont : ContinuousOn f V := hf.continuousOn
  have hK : IsCompact (⋃ a ∈ t, Metric.closedBall a (5 * r a)) :=
    t.isCompact_biUnion (fun a _ => ProperSpace.isCompact_closedBall a _)
  have hC : IsCompact (⋃ a ∈ t, Metric.sphere a (r a)) :=
    t.isCompact_biUnion (fun a _ => isCompact_sphere a _)
  have hKV : (⋃ a ∈ t, Metric.closedBall a (5 * r a)) ⊆ V := by
    intro z hz
    rw [Set.mem_iUnion₂] at hz
    obtain ⟨a, ha, hza⟩ := hz
    exact hrV a (htV a ha) hza
  have hCV : (⋃ a ∈ t, Metric.sphere a (r a)) ⊆ V := by
    intro z hz
    rw [Set.mem_iUnion₂] at hz
    obtain ⟨a, ha, hza⟩ := hz
    exact hrV a (htV a ha) (Metric.closedBall_subset_closedBall (by linarith [hr0 a (htV a ha)])
      (Metric.sphere_subset_closedBall hza))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hcont.mono hKV)
  obtain ⟨η, hη, hηf⟩ := p541_min_pos _ hC f (hcont.mono hCV) (by
    intro z hz
    rw [Set.mem_iUnion₂] at hz
    obtain ⟨a, ha, hza⟩ := hz
    exact hrf a (htV a ha) z hza)
  exact ⟨t, r, M, η, hη, fun a ha => hr0 a (htV a ha), fun a ha => hrV a (htV a ha), hcov,
    fun a ha z hz => hM z (Set.mem_iUnion₂.mpr ⟨a, ha, hz⟩),
    fun a ha z hz => hηf z (Set.mem_iUnion₂.mpr ⟨a, ha, hz⟩)⟩

-- MODULE 6: uniform constants for all parameters near a parameter c0 whose function is not identically zero
theorem p541_fam_analytic (V : Set ℂ) (e : ℕ) (v : Fin e → ℂ → ℂ) (hv : ∀ k, AnalyticOnNhd ℂ (v k) V)
    (p : Fin e → ℂ) : AnalyticOnNhd ℂ (fun z => ∑ k, p k * v k z) V :=
  Finset.analyticOnNhd_fun_sum Finset.univ (fun k _ z hz => analyticAt_const.mul (hv k z hz))

theorem p541_diff_bound (e : ℕ) (v : Fin e → ℂ → ℂ) (p c0 : Fin e → ℂ) (z : ℂ) :
    ‖(∑ k, p k * v k z) - ∑ k, c0 k * v k z‖ ≤ ‖p - c0‖ * ∑ k, ‖v k z‖ := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm (p - c0) k) (norm_nonneg _)

theorem p541_local (V U : Set ℂ) (e : ℕ) (hV : IsOpen V) (hVb : Bornology.IsBounded V) (hVc : IsPreconnected V)
    (hU : IsCompact U) (hUV : U ⊆ V) (v : Fin e → ℂ → ℂ) (hv : ∀ k, AnalyticOnNhd ℂ (v k) V)
    (c0 : Fin e → ℂ) (z1 : ℂ) (hz1 : z1 ∈ V) (hc0 : ∑ k, c0 k * v k z1 ≠ 0) :
    ∃ (ε : ℝ) (m : ℕ) (c₁ c₂ : ℝ), 0 < ε ∧ 0 < c₁ ∧ ∀ p : Fin e → ℂ, ‖p - c0‖ < ε →
      ∃ Q : Polynomial ℂ, Q.natDegree ≤ m ∧ ∀ z ∈ U,
        c₁ * ‖Polynomial.eval z Q‖ ≤ ‖∑ k, p k * v k z‖ ∧ ‖∑ k, p k * v k z‖ ≤ c₂ * ‖Polynomial.eval z Q‖ := by
  obtain ⟨t, r, M0, η0, hη0, hr, hball, hcov, hM0, hηf0⟩ :=
    p541_discs V U hV hVc hU hUV (fun z => ∑ k, c0 k * v k z) (p541_fam_analytic V e v hv c0) z1 hz1 hc0
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hVb
  have hK : IsCompact (⋃ a ∈ t, Metric.closedBall a (5 * r a)) :=
    t.isCompact_biUnion (fun a _ => ProperSpace.isCompact_closedBall a _)
  have hKV : (⋃ a ∈ t, Metric.closedBall a (5 * r a)) ⊆ V := by
    intro z hz
    rw [Set.mem_iUnion₂] at hz
    obtain ⟨a, ha, hza⟩ := hz
    exact hball a ha hza
  have hcs : ContinuousOn (fun z => ∑ k, ‖v k z‖) V :=
    continuousOn_finsetSum Finset.univ (fun k _ => ((hv k).continuousOn).norm)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hcs.mono hKV)
  obtain ⟨m, c1, c2, hc1, hcore⟩ := p541_core V U hV D (fun x hx y hy => hD hx hy) t r hr hball hcov
    (M0 + η0) (η0 / 2) (by linarith)
  have hB1 : 0 < |B| + 1 := by linarith [abs_nonneg B]
  refine ⟨η0 / (2 * (|B| + 1)), m, c1, c2, div_pos hη0 (by linarith), hc1, fun p hp => ?_⟩
  have hsmall : ∀ a ∈ t, ∀ z ∈ Metric.closedBall a (5 * r a),
      ‖(∑ k, p k * v k z) - ∑ k, c0 k * v k z‖ ≤ η0 / 2 := by
    intro a ha z hz
    have h1 := p541_diff_bound e v p c0 z
    have h2 : ‖∑ k, ‖v k z‖‖ ≤ B := hB z (Set.mem_iUnion₂.mpr ⟨a, ha, hz⟩)
    rw [Real.norm_eq_abs] at h2
    have h3 : ∑ k, ‖v k z‖ ≤ |B| + 1 := by linarith [le_abs_self (∑ k, ‖v k z‖), le_abs_self B]
    have h4 : ‖p - c0‖ * ∑ k, ‖v k z‖ ≤ η0 / (2 * (|B| + 1)) * (|B| + 1) :=
      mul_le_mul hp.le h3 (Finset.sum_nonneg (fun k _ => norm_nonneg _)) (div_pos hη0 (by linarith)).le
    have hne : |B| + 1 ≠ 0 := hB1.ne'
    have h5 : η0 / (2 * (|B| + 1)) * (|B| + 1) = η0 / 2 := by
      field_simp
    linarith
  apply hcore (fun z => ∑ k, p k * v k z) ((p541_fam_analytic V e v hv p).differentiableOn)
  · intro a ha z hz
    have h1 := hsmall a ha z hz
    have h2 : ‖∑ k, c0 k * v k z‖ ≤ M0 := hM0 a ha z hz
    have h3 := norm_sub_norm_le (∑ k, p k * v k z) (∑ k, c0 k * v k z)
    show ‖∑ k, p k * v k z‖ ≤ M0 + η0
    linarith
  · intro a ha z hz
    have hzc : z ∈ Metric.closedBall a (5 * r a) :=
      Metric.closedBall_subset_closedBall (by linarith [hr a ha]) (Metric.sphere_subset_closedBall hz)
    have h1 := hsmall a ha z hzc
    rw [norm_sub_rev] at h1
    have h2 : η0 ≤ ‖∑ k, c0 k * v k z‖ := hηf0 a ha z hz
    have h3 := norm_sub_norm_le (∑ k, c0 k * v k z) (∑ k, p k * v k z)
    show η0 / 2 ≤ ‖∑ k, p k * v k z‖
    linarith

-- MODULE 7: the theorem for linear families (second conjunct)
def p541_ker (V : Set ℂ) (e : ℕ) (v : Fin e → ℂ → ℂ) : Submodule ℂ (Fin e → ℂ) where
  carrier := {p | ∀ z ∈ V, ∑ k, p k * v k z = 0}
  add_mem' := by
    intro p q hp hq z hz
    have h1 : ∑ k, (p + q) k * v k z = ∑ k, p k * v k z + ∑ k, q k * v k z := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => by rw [Pi.add_apply, add_mul])
    rw [h1, hp z hz, hq z hz, add_zero]
  zero_mem' := by
    intro z hz
    exact Finset.sum_eq_zero (fun k _ => by rw [Pi.zero_apply, zero_mul])
  smul_mem' := by
    intro c p hp z hz
    have h1 : ∑ k, (c • p) k * v k z = c * ∑ k, p k * v k z := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc])
    rw [h1, hp z hz, mul_zero]

theorem p541_mem_ker (V : Set ℂ) (e : ℕ) (v : Fin e → ℂ → ℂ) (p : Fin e → ℂ) :
    p ∈ p541_ker V e v ↔ ∀ z ∈ V, ∑ k, p k * v k z = 0 := Iff.rfl

theorem p541_scale (U : Set ℂ) (F G : ℂ → ℂ) (lam : ℝ) (hlam : 0 ≤ lam) (hFG : ∀ z ∈ U, G z = (lam:ℂ) * F z)
    (m : ℕ) (c1 c2 : ℝ)
    (h : ∃ Q : Polynomial ℂ, Q.natDegree ≤ m ∧
      ∀ z ∈ U, c1 * ‖Polynomial.eval z Q‖ ≤ ‖F z‖ ∧ ‖F z‖ ≤ c2 * ‖Polynomial.eval z Q‖) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ m ∧
      ∀ z ∈ U, c1 * ‖Polynomial.eval z Q‖ ≤ ‖G z‖ ∧ ‖G z‖ ≤ c2 * ‖Polynomial.eval z Q‖ := by
  obtain ⟨Q, hQ, hb⟩ := h
  refine ⟨Polynomial.C (lam:ℂ) * Q, (Polynomial.natDegree_C_mul_le _ _).trans hQ, fun z hz => ?_⟩
  rw [Polynomial.eval_C_mul, hFG z hz, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlam]
  obtain ⟨h1, h2⟩ := hb z hz
  constructor
  · calc c1 * (lam * ‖Polynomial.eval z Q‖) = lam * (c1 * ‖Polynomial.eval z Q‖) := by ring
      _ ≤ lam * ‖F z‖ := mul_le_mul_of_nonneg_left h1 hlam
  · calc lam * ‖F z‖ ≤ lam * (c2 * ‖Polynomial.eval z Q‖) := mul_le_mul_of_nonneg_left h2 hlam
      _ = c2 * (lam * ‖Polynomial.eval z Q‖) := by ring

theorem p541_unif (V U : Set ℂ) (e : ℕ) (hV : IsOpen V) (hVb : Bornology.IsBounded V) (hVc : IsPreconnected V)
    (hU : IsCompact U) (hUV : U ⊆ V) (v : Fin e → ℂ → ℂ) (hv : ∀ k, AnalyticOnNhd ℂ (v k) V)
    (S : Set (Fin e → ℂ)) (hS : IsCompact S) (hS0 : ∀ c0 ∈ S, ∃ z1 ∈ V, ∑ k, c0 k * v k z1 ≠ 0) :
    ∃ (m : ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ ∀ p ∈ S,
      ∃ Q : Polynomial ℂ, Q.natDegree ≤ m ∧ ∀ z ∈ U,
        c₁ * ‖Polynomial.eval z Q‖ ≤ ‖∑ k, p k * v k z‖ ∧ ‖∑ k, p k * v k z‖ ≤ c₂ * ‖Polynomial.eval z Q‖ := by
  refine IsCompact.induction_on (p := fun A : Set (Fin e → ℂ) => ∃ (m : ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ ∀ p ∈ A,
      ∃ Q : Polynomial ℂ, Q.natDegree ≤ m ∧ ∀ z ∈ U,
        c₁ * ‖Polynomial.eval z Q‖ ≤ ‖∑ k, p k * v k z‖ ∧ ‖∑ k, p k * v k z‖ ≤ c₂ * ‖Polynomial.eval z Q‖)
      hS ?_ ?_ ?_ ?_
  · exact ⟨0, 1, 1, one_pos, fun p hp => absurd hp (Set.notMem_empty p)⟩
  · intro A A' hAA' hA'
    obtain ⟨m, c1, c2, hc1, h⟩ := hA'
    exact ⟨m, c1, c2, hc1, fun p hp => h p (hAA' hp)⟩
  · intro A A' hA hA'
    obtain ⟨m, c1, c2, hc1, h⟩ := hA
    obtain ⟨m', c1', c2', hc1', h'⟩ := hA'
    refine ⟨max m m', min c1 c1', max c2 c2', lt_min hc1 hc1', fun p hp => ?_⟩
    rcases hp with hp | hp
    · obtain ⟨Q, hQ, hb⟩ := h p hp
      refine ⟨Q, hQ.trans (le_max_left _ _), fun z hz => ⟨?_, ?_⟩⟩
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans (hb z hz).1
      · exact (hb z hz).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · obtain ⟨Q, hQ, hb⟩ := h' p hp
      refine ⟨Q, hQ.trans (le_max_right _ _), fun z hz => ⟨?_, ?_⟩⟩
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans (hb z hz).1
      · exact (hb z hz).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · intro x hx
    obtain ⟨z1, hz1, hne⟩ := hS0 x hx
    obtain ⟨ε, m, c1, c2, hε, hc1, h⟩ := p541_local V U e hV hVb hVc hU hUV v hv x z1 hz1 hne
    refine ⟨Metric.ball x ε, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε), m, c1, c2, hc1, fun p hp => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hp
    exact h p hp

theorem p541_linear (V U : Set ℂ) (e : ℕ) (hV : IsOpen V) (hVb : Bornology.IsBounded V) (hVc : IsConnected V)
    (hU : IsCompact U) (hUV : U ⊆ V) (v : Fin e → ℂ → ℂ) (hv : ∀ k, AnalyticOnNhd ℂ (v k) V) :
    ∃ (m : ℕ) (c₁ c₂ : ℝ) (Q : (Fin e → ℂ) → Polynomial ℂ),
      0 < c₁ ∧ c₁ ≤ c₂ ∧ (∀ p, (Q p).natDegree ≤ m) ∧
        ∀ z ∈ U, ∀ p,
          c₁ * ‖(Q p).eval z‖ ≤ ‖∑ k, p k * v k z‖ ∧ ‖∑ k, p k * v k z‖ ≤ c₂ * ‖(Q p).eval z‖ := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (p541_ker V e v)
  have hScomp : IsCompact ((C : Set (Fin e → ℂ)) ∩ Metric.sphere (0 : Fin e → ℂ) 1) :=
    (isCompact_sphere (0 : Fin e → ℂ) 1).inter_left (Submodule.closed_of_finiteDimensional C)
  have hS0 : ∀ c0 ∈ (C : Set (Fin e → ℂ)) ∩ Metric.sphere (0 : Fin e → ℂ) 1,
      ∃ z1 ∈ V, ∑ k, c0 k * v k z1 ≠ 0 := by
    intro c0 hc0
    by_contra hcon
    have hker : c0 ∈ p541_ker V e v := by
      rw [p541_mem_ker]
      intro z hz
      by_contra hne
      exact hcon ⟨z, hz, hne⟩
    have h0 : c0 = 0 := Submodule.disjoint_def.mp hC.disjoint c0 hker hc0.1
    have h1 := hc0.2
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨m, c1, c2, hc1, hunif⟩ := p541_unif V U e hV hVb hVc.isPreconnected hU hUV v hv _ hScomp hS0
  have hall : ∀ p : Fin e → ℂ, ∃ Q : Polynomial ℂ, Q.natDegree ≤ m ∧ ∀ z ∈ U,
      c1 * ‖Polynomial.eval z Q‖ ≤ ‖∑ k, p k * v k z‖ ∧
      ‖∑ k, p k * v k z‖ ≤ max c2 c1 * ‖Polynomial.eval z Q‖ := by
    intro p
    have hp : p ∈ p541_ker V e v ⊔ C := by rw [hC.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨n, hn, c, hc, hnc⟩ := Submodule.mem_sup.mp hp
    rw [p541_mem_ker] at hn
    have hpc : ∀ z ∈ V, ∑ k, p k * v k z = ∑ k, c k * v k z := by
      intro z hz
      rw [← hnc]
      have h1 : ∑ k, (n + c) k * v k z = ∑ k, n k * v k z + ∑ k, c k * v k z := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun k _ => by rw [Pi.add_apply, add_mul])
      rw [h1, hn z hz, zero_add]
    by_cases hc0 : c = 0
    · refine ⟨0, by rw [Polynomial.natDegree_zero]; exact Nat.zero_le m, fun z hz => ?_⟩
      have h1 : ∑ k, p k * v k z = 0 := by
        rw [hpc z (hUV hz), hc0]
        exact Finset.sum_eq_zero (fun k _ => by rw [Pi.zero_apply, zero_mul])
      rw [h1, Polynomial.eval_zero, norm_zero, mul_zero, mul_zero]
      exact ⟨le_refl _, le_refl _⟩
    · have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc0
      have hu : ((‖c‖:ℂ)⁻¹) • c ∈ (C : Set (Fin e → ℂ)) ∩ Metric.sphere (0 : Fin e → ℂ) 1 := by
        refine ⟨C.smul_mem _ hc, ?_⟩
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hcn.ne']
      obtain ⟨Q, hQ, hb⟩ := hunif _ hu
      have hsc := p541_scale U (fun z => ∑ k, (((‖c‖:ℂ)⁻¹) • c) k * v k z) (fun z => ∑ k, p k * v k z) ‖c‖ hcn.le
        (fun z hz => by
          show ∑ k, p k * v k z = (‖c‖:ℂ) * ∑ k, (((‖c‖:ℂ)⁻¹) • c) k * v k z
          rw [hpc z (hUV hz), Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          have hne : (‖c‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcn.ne'
          rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hne, one_mul])
        m c1 c2 ⟨Q, hQ, hb⟩
      obtain ⟨Q', hQ', hb'⟩ := hsc
      refine ⟨Q', hQ', fun z hz => ⟨(hb' z hz).1, ?_⟩⟩
      exact (hb' z hz).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  choose Q hQ using hall
  exact ⟨m, c1, max c2 c1, Q, hc1, le_max_right _ _, fun p => (hQ p).1, fun z hz p => (hQ p).2 z hz⟩

-- MODULE 8: the counterexample exp(p z) - 1 for families that are not linear in p (first conjunct)
theorem p541_real_ball (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : (x:ℂ) ∈ Metric.closedBall (0:ℂ) 1 := by
  rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

theorem p541_counter :
    ¬ ∀ (V U : Set ℂ) (e : ℕ), IsOpen V → Bornology.IsBounded V → IsConnected V →
      IsCompact U → U ⊆ V → 0 < e →
      ∀ f : ℂ × (Fin e → ℂ) → ℂ, AnalyticOnNhd ℂ f (V ×ˢ Set.univ) →
        ∃ (m : ℕ) (c₁ c₂ : ℝ) (Q : (Fin e → ℂ) → Polynomial ℂ),
          0 < c₁ ∧ c₁ ≤ c₂ ∧ (∀ p, (Q p).natDegree ≤ m) ∧
            ∀ z ∈ U, ∀ p,
              c₁ * ‖(Q p).eval z‖ ≤ ‖f (z, p)‖ ∧ ‖f (z, p)‖ ≤ c₂ * ‖(Q p).eval z‖ := by
  intro H
  have hconn : IsConnected (Metric.ball (0:ℂ) 2) :=
    ⟨Metric.nonempty_ball.mpr (by norm_num), (convex_ball (0:ℂ) 2).isPreconnected⟩
  have han : AnalyticOnNhd ℂ (fun q : ℂ × (Fin 1 → ℂ) => Complex.exp (q.2 0 * q.1) - 1)
      (Metric.ball (0:ℂ) 2 ×ˢ Set.univ) := by
    intro q _
    have h1 : AnalyticAt ℂ (fun q : ℂ × (Fin 1 → ℂ) => q.2 0) q :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp
        (ContinuousLinearMap.snd ℂ ℂ (Fin 1 → ℂ))).analyticAt q
    exact ((h1.mul analyticAt_fst).cexp').sub analyticAt_const
  obtain ⟨m, c1, c2, Q, hc1, hc12, hdeg, hb⟩ := H (Metric.ball (0:ℂ) 2) (Metric.closedBall (0:ℂ) 1) 1
    Metric.isOpen_ball Metric.isBounded_ball hconn (ProperSpace.isCompact_closedBall (0:ℂ) 1)
    (Metric.closedBall_subset_ball (by norm_num)) Nat.one_pos _ han
  obtain ⟨p, hp0⟩ : ∃ p : Fin 1 → ℂ, p 0 = 2 * (Real.pi:ℂ) * Complex.I * ((m:ℂ) + 1) := ⟨fun _ => _, rfl⟩
  have hm : (m:ℂ) + 1 ≠ 0 := by
    have h : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rwa [Nat.cast_add, Nat.cast_one] at h
  have hmr : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have hroot : ∀ k : ℕ, k ≤ m + 1 → Polynomial.eval ((k:ℂ) / ((m:ℂ) + 1)) (Q p) = 0 := by
    intro k hk
    have hz : (k:ℂ) / ((m:ℂ) + 1) ∈ Metric.closedBall (0:ℂ) 1 := by
      have h1 : (k:ℂ) / ((m:ℂ) + 1) = (((k:ℝ) / ((m:ℝ) + 1) : ℝ) : ℂ) := by
        simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
      rw [h1]
      apply p541_real_ball _ (by positivity)
      rw [div_le_one hmr]
      exact_mod_cast hk
    have h : c1 * ‖Polynomial.eval ((k:ℂ) / ((m:ℂ) + 1)) (Q p)‖ ≤ ‖Complex.exp (p 0 * ((k:ℂ) / ((m:ℂ) + 1))) - 1‖ :=
      (hb _ hz p).1
    have harg : p 0 * ((k:ℂ) / ((m:ℂ) + 1)) = (k:ℂ) * (2 * (Real.pi:ℂ) * Complex.I) := by
      rw [hp0]
      calc 2 * (Real.pi:ℂ) * Complex.I * ((m:ℂ) + 1) * ((k:ℂ) / ((m:ℂ) + 1))
          = (k:ℂ) * (2 * (Real.pi:ℂ) * Complex.I) * (((m:ℂ) + 1) / ((m:ℂ) + 1)) := by ring
        _ = (k:ℂ) * (2 * (Real.pi:ℂ) * Complex.I) := by rw [div_self hm, mul_one]
    rw [harg, Complex.exp_nat_mul_two_pi_mul_I, sub_self, norm_zero] at h
    have h2 := norm_nonneg (Polynomial.eval ((k:ℂ) / ((m:ℂ) + 1)) (Q p))
    have h3 : ‖Polynomial.eval ((k:ℂ) / ((m:ℂ) + 1)) (Q p)‖ = 0 := by
      by_contra hne
      have hx : 0 < ‖Polynomial.eval ((k:ℂ) / ((m:ℂ) + 1)) (Q p)‖ := lt_of_le_of_ne h2 (Ne.symm hne)
      have h4 := mul_pos hc1 hx
      linarith
    exact norm_eq_zero.mp h3
  have hQ0 : Q p = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (Q p)
      (f := fun i : Fin (m + 2) => ((i:ℕ):ℂ) / ((m:ℂ) + 1)) ?_ ?_ ?_
    · intro i j hij
      have h1 : ((i:ℕ):ℂ) = ((j:ℕ):ℂ) := (div_left_inj' hm).mp hij
      exact Fin.ext (Nat.cast_injective h1)
    · intro i
      exact hroot i (Nat.lt_succ_iff.mp i.isLt)
    · rw [Fintype.card_fin]
      exact lt_of_le_of_lt (hdeg p) (by omega)
  have hz : (1:ℂ) / (2 * ((m:ℂ) + 1)) ∈ Metric.closedBall (0:ℂ) 1 := by
    have h1 : (1:ℂ) / (2 * ((m:ℂ) + 1)) = (((1:ℝ) / (2 * ((m:ℝ) + 1)) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_add,
        Complex.ofReal_natCast, Complex.ofReal_one]
    have h2m : (0:ℝ) < 2 * ((m:ℝ) + 1) := by linarith
    rw [h1]
    apply p541_real_ball _ (div_pos one_pos h2m).le
    rw [div_le_one h2m]
    linarith
  have h : ‖Complex.exp (p 0 * ((1:ℂ) / (2 * ((m:ℂ) + 1)))) - 1‖ ≤
      c2 * ‖Polynomial.eval ((1:ℂ) / (2 * ((m:ℂ) + 1))) (Q p)‖ := (hb _ hz p).2
  have harg : p 0 * ((1:ℂ) / (2 * ((m:ℂ) + 1))) = (Real.pi:ℂ) * Complex.I := by
    rw [hp0]
    have h2m' : 2 * ((m:ℂ) + 1) ≠ 0 := mul_ne_zero two_ne_zero hm
    calc 2 * (Real.pi:ℂ) * Complex.I * ((m:ℂ) + 1) * ((1:ℂ) / (2 * ((m:ℂ) + 1)))
        = (Real.pi:ℂ) * Complex.I * ((2 * ((m:ℂ) + 1)) / (2 * ((m:ℂ) + 1))) := by ring
      _ = (Real.pi:ℂ) * Complex.I := by rw [div_self h2m', mul_one]
  rw [harg, Complex.exp_pi_mul_I, hQ0, Polynomial.eval_zero, norm_zero, mul_zero] at h
  have h2 : ‖(-1:ℂ) - 1‖ = 2 := by
    rw [show (-1:ℂ) - 1 = -2 by norm_num, norm_neg, Complex.norm_two]
  rw [h2] at h
  linarith

end Mo425001Corrected

open OMA.S_mo_425001 Mo425001Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_425001.main := by
  refine ⟨p541_counter, ?_⟩
  intro V U e hV hVb hVc hU hUV _ v hv
  exact p541_linear V U e hV hVb hVc hU hUV v hv
