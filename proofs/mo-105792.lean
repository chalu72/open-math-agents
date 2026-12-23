import OMAStatements.S_mo_105792

import Mathlib

/-!
# A nonclosed weak graph limit of symmetric operators, with norm-convergent inputs (MathOverflow 105792)

On ℓ²(ℕ ⊕ ℕ) let e_k be the basis vector at `inl k` and g_n the one at `inr n`, let k(n) be the first component of the
unpairing of n (every k occurs infinitely often) and c_k = (k+1)². A_n = c_{k(n)} (|g_n⟩⟨e_{k(n)}| + |e_{k(n)}⟩⟨g_n|) is
bounded and symmetric. B = 0 on D = {x : sup_k c_k |x(e_k)| < ∞}, which is dense and proper, so graph B = D × {0} is not
closed. If u_n → x in norm and A_n u_n ⇀ y, then ‖A_n u_n‖ is bounded (Banach–Steinhaus), which gives x ∈ D, and every
coordinate of A_n u_n tends to 0, so y = 0. Conversely for x ∈ D take u_n = x − x(g_n) g_n; then A_n u_n is a bounded
scalar times an orthonormal sequence and tends weakly to 0.
-/

namespace Mo105792Corrected
open OMA.S_mo_105792

/-- Basis vector at the index `i`. -/
noncomputable def p178E (i : ℕ ⊕ ℕ) : H := lp.single 2 i (1 : ℂ)

/-- The weights. -/
def p178c (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ 2

theorem p178c_pos (k : ℕ) : 0 < p178c k := by unfold p178c; positivity

theorem p178E_self (i : ℕ ⊕ ℕ) : p178E i i = 1 :=
  lp.single_apply_self (E := fun _ : ℕ ⊕ ℕ => ℂ) 2 i (1 : ℂ)

theorem p178E_ne {i j : ℕ ⊕ ℕ} (h : j ≠ i) : p178E i j = 0 :=
  lp.single_apply_ne (E := fun _ : ℕ ⊕ ℕ => ℂ) 2 i (1 : ℂ) h

theorem p178_inner_left (i : ℕ ⊕ ℕ) (x : H) : inner ℂ (p178E i) x = x i := by
  unfold p178E
  rw [lp.inner_single_left]
  simp

theorem p178_inner_right (i : ℕ ⊕ ℕ) (x : H) :
    inner ℂ x (p178E i) = (starRingEnd ℂ) (x i) := by
  rw [← inner_conj_symm, p178_inner_left]

theorem p178E_norm (i : ℕ ⊕ ℕ) : ‖p178E i‖ = 1 := by
  unfold p178E
  rw [lp.norm_single (by norm_num)]
  exact norm_one

theorem p178_coord_le (x : H) (i : ℕ ⊕ ℕ) : ‖x i‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by norm_num) x i

/-- The operators: rank two, exchanging the `n`-th right basis vector and the left basis vector
with index `n.unpair.1`, multiplied by the weight. -/
noncomputable def p178A (n : ℕ) : H →L[ℂ] H :=
  ((p178c n.unpair.1 : ℝ) : ℂ) •
    ((innerSL ℂ (p178E (Sum.inl n.unpair.1))).smulRight (p178E (Sum.inr n)) +
      (innerSL ℂ (p178E (Sum.inr n))).smulRight (p178E (Sum.inl n.unpair.1)))

theorem p178A_apply (n : ℕ) (x : H) :
    p178A n x = ((p178c n.unpair.1 : ℝ) : ℂ) •
      (x (Sum.inl n.unpair.1) • p178E (Sum.inr n) +
        x (Sum.inr n) • p178E (Sum.inl n.unpair.1)) := by
  change ((p178c n.unpair.1 : ℝ) : ℂ) •
      (inner ℂ (p178E (Sum.inl n.unpair.1)) x • p178E (Sum.inr n) +
        inner ℂ (p178E (Sum.inr n)) x • p178E (Sum.inl n.unpair.1)) = _
  rw [p178_inner_left, p178_inner_left]

theorem p178A_symm (n : ℕ) : (p178A n).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℂ (p178A n x) y = inner ℂ x (p178A n y)
  rw [p178A_apply, p178A_apply]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    p178_inner_left, p178_inner_right, Complex.conj_ofReal]
  ring

theorem p178A_coord (n : ℕ) (x : H) (i : ℕ ⊕ ℕ) :
    p178A n x i = ((p178c n.unpair.1 : ℝ) : ℂ) *
      (x (Sum.inl n.unpair.1) * p178E (Sum.inr n) i +
        x (Sum.inr n) * p178E (Sum.inl n.unpair.1) i) := by
  rw [p178A_apply]
  rfl

/-- Weak convergence tested with inner products. -/
theorem p178_weak_iff (v : ℕ → H) (y : H) :
    Filter.Tendsto (fun n => toWeakSpace ℂ H (v n)) Filter.atTop (nhds (toWeakSpace ℂ H y)) ↔
      ∀ w : H, Filter.Tendsto (fun n => inner ℂ w (v n)) Filter.atTop (nhds (inner ℂ w y)) := by
  constructor
  · intro h w
    exact ((WeakBilin.eval_continuous (topDualPairing ℂ H).flip (innerSL ℂ w)).tendsto _).comp h
  · intro h
    have hinj : Function.Injective (topDualPairing ℂ H).flip := by
      intro a b hab
      refine ext_inner_left ℂ fun w => ?_
      exact DFunLike.congr_fun hab (innerSL ℂ w)
    refine (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℂ H).flip hinj).mpr ?_
    intro f
    have hf : ∀ x : H, inner ℂ ((InnerProductSpace.toDual ℂ H).symm f) x = f x := fun x =>
      InnerProductSpace.toDual_symm_apply
    have h1 := h ((InnerProductSpace.toDual ℂ H).symm f)
    simp only [hf] at h1
    exact h1

/-- A weakly convergent sequence is bounded. -/
theorem p178_bounded (v : ℕ → H) (y : H)
    (h : ∀ w : H, Filter.Tendsto (fun n => inner ℂ w (v n)) Filter.atTop (nhds (inner ℂ w y))) :
    ∃ M : ℝ, ∀ n, ‖v n‖ ≤ M := by
  obtain ⟨M, hM⟩ := banach_steinhaus (g := fun n => innerSL ℂ (v n)) (fun w => by
    obtain ⟨C, hC⟩ := (h w).norm.bddAbove_range
    refine ⟨C, fun n => ?_⟩
    rw [innerSL_apply_apply, norm_inner_symm]
    exact hC (Set.mem_range_self n))
  exact ⟨M, fun n => by simpa only [innerSL_apply_norm] using hM n⟩

/-- The coordinates of a fixed vector along the right index set tend to zero. -/
theorem p178_coord_zero (x : H) :
    Filter.Tendsto (fun n : ℕ => x (Sum.inr n)) Filter.atTop (nhds 0) := by
  have hs : Summable fun i => ‖x i‖ ^ (2 : ℝ) := by
    simpa using (lp.memℓp x).summable (by norm_num)
  have h1 := (hs.comp_injective (Sum.inr_injective (α := ℕ) (β := ℕ))).tendsto_atTop_zero
  have h2 := h1.rpow_const (p := (1 / 2 : ℝ)) (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num)] at h2
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (h2.congr fun n => ?_)
  simp only [Function.comp]
  rw [← Real.rpow_mul (norm_nonneg _)]
  norm_num

/-- The domain of the limit. -/
def p178D : Submodule ℂ H where
  carrier := {x | ∃ M : ℝ, ∀ k : ℕ, p178c k * ‖x (Sum.inl k)‖ ≤ M}
  zero_mem' := ⟨0, fun k => by
    change p178c k * ‖(0 : ℂ)‖ ≤ 0
    rw [norm_zero, mul_zero]⟩
  add_mem' := by
    rintro x y ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨M + N, fun k => ?_⟩
    change p178c k * ‖x (Sum.inl k) + y (Sum.inl k)‖ ≤ M + N
    have h1 := mul_le_mul_of_nonneg_left (norm_add_le (x (Sum.inl k)) (y (Sum.inl k)))
      (p178c_pos k).le
    linarith [hM k, hN k]
  smul_mem' := by
    rintro a x ⟨M, hM⟩
    refine ⟨‖a‖ * M, fun k => ?_⟩
    change p178c k * ‖a * x (Sum.inl k)‖ ≤ ‖a‖ * M
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hM k) (norm_nonneg a)

theorem p178D_mem (x : H) :
    x ∈ p178D ↔ ∃ M : ℝ, ∀ k : ℕ, p178c k * ‖x (Sum.inl k)‖ ≤ M := Iff.rfl

theorem p178D_single (i : ℕ ⊕ ℕ) (a : ℂ) : lp.single 2 i a ∈ p178D := by
  have h : (lp.single 2 i a : H) = a • p178E i := by
    unfold p178E
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [h]
  refine p178D.smul_mem a ?_
  rw [p178D_mem]
  rcases i with j | j
  · refine ⟨p178c j, fun k => ?_⟩
    by_cases hk : k = j
    · subst hk
      rw [p178E_self, norm_one, mul_one]
    · rw [p178E_ne (fun h => hk (Sum.inl_injective h)), norm_zero, mul_zero]
      exact (p178c_pos j).le
  · refine ⟨0, fun k => ?_⟩
    rw [p178E_ne (by simp), norm_zero, mul_zero]

theorem p178D_dense : Dense (p178D : Set H) := by
  intro x
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num) x)
    (Filter.Eventually.of_forall fun s => ?_)
  exact p178D.sum_mem fun i _ => p178D_single i (x i)

theorem p178D_ne : ∃ x : H, x ∉ p178D := by
  have hs : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa only [Nat.cast_add, Nat.cast_one] using this
  let f : ℕ ⊕ ℕ → ℂ := Sum.elim (fun k => ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) (fun _ => 0)
  have hf : Memℓp f 2 := by
    refine memℓp_gen ?_
    refine (Summable.sum _ ?_ ?_)
    · refine hs.congr fun k => ?_
      have h0 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
      simp only [f, Function.comp, Sum.elim_inl, Complex.norm_real, Real.norm_of_nonneg h0,
        ENNReal.toReal_ofNat, Real.rpow_ofNat, div_pow, one_pow]
    · refine summable_zero.congr fun k => ?_
      simp [f]
  refine ⟨⟨f, hf⟩, ?_⟩
  rintro ⟨M, hM⟩
  obtain ⟨k, hk⟩ := exists_nat_gt M
  have h1 : p178c k * ‖(((1 / ((k : ℝ) + 1) : ℝ) : ℂ))‖ ≤ M := hM k
  have h0 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
  rw [Complex.norm_real, Real.norm_of_nonneg h0] at h1
  have h2 : p178c k * (1 / ((k : ℝ) + 1)) = (k : ℝ) + 1 := by
    unfold p178c
    field_simp
  linarith

/-- Members of the graph limit: the first component is in the domain. -/
theorem p178_fst (u : ℕ → H) (x : H) (hu : Filter.Tendsto u Filter.atTop (nhds x))
    (M : ℝ) (hM : ∀ n, ‖p178A n (u n)‖ ≤ M) : x ∈ p178D := by
  refine ⟨M, fun k => ?_⟩
  have hp : Filter.Tendsto (fun m => Nat.pair k m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun m => Nat.right_le_pair k m) Filter.tendsto_id
  have h1 : Filter.Tendsto (fun m => u (Nat.pair k m) (Sum.inl k)) Filter.atTop
      (nhds (x (Sum.inl k))) := by
    have h2 := ((innerSL ℂ (p178E (Sum.inl k))).continuous.tendsto x).comp (hu.comp hp)
    simpa only [Function.comp_def, innerSL_apply_apply, p178_inner_left] using h2
  refine le_of_tendsto (h1.norm.const_mul (p178c k)) (Filter.Eventually.of_forall fun m => ?_)
  have h3 := (p178_coord_le _ (Sum.inr (Nat.pair k m))).trans (hM (Nat.pair k m))
  rw [p178A_coord, p178E_self, p178E_ne (by simp), Nat.unpair_pair, mul_zero, add_zero, mul_one,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (p178c_pos _).le] at h3
  exact h3

/-- Members of the graph limit: the second component is zero. -/
theorem p178_snd (u : ℕ → H) (x y : H) (hu : Filter.Tendsto u Filter.atTop (nhds x))
    (h : ∀ w : H, Filter.Tendsto (fun n => inner ℂ w (p178A n (u n))) Filter.atTop
      (nhds (inner ℂ w y))) : y = 0 := by
  have hc : ∀ i, Filter.Tendsto (fun n => p178A n (u n) i) Filter.atTop (nhds (y i)) := by
    intro i
    simpa only [p178_inner_left] using h (p178E i)
  have hg : Filter.Tendsto (fun n => u n (Sum.inr n)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n => (u n - x) (Sum.inr n)) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (fun n => p178_coord_le (u n - x) (Sum.inr n)) ?_
      exact tendsto_iff_norm_sub_tendsto_zero.mp hu
    have h2 := h1.add (p178_coord_zero x)
    rw [add_zero] at h2
    refine h2.congr fun n => ?_
    change u n (Sum.inr n) - x (Sum.inr n) + x (Sum.inr n) = _
    ring
  refine lp.ext (funext fun i => ?_)
  change y i = 0
  refine tendsto_nhds_unique (hc i) ?_
  rcases i with j | j
  · refine squeeze_zero_norm (a := fun n => p178c j * ‖u n (Sum.inr n)‖) (fun n => ?_) ?_
    · rw [p178A_coord, p178E_ne (i := Sum.inr n) (by simp), mul_zero, zero_add]
      by_cases hj : j = n.unpair.1
      · rw [← hj, p178E_self, mul_one, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (p178c_pos _).le]
      · rw [p178E_ne (fun h => hj (Sum.inl_injective h)), mul_zero, mul_zero, norm_zero]
        exact mul_nonneg (p178c_pos j).le (norm_nonneg _)
    · simpa only [norm_zero, mul_zero] using hg.norm.const_mul (p178c j)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop j] with n hn
    rw [p178A_coord, p178E_ne (i := Sum.inr n) (fun h => hn.ne (Sum.inr_injective h)),
      p178E_ne (i := Sum.inl _) (by simp), mul_zero, mul_zero, add_zero, mul_zero]

/-- Every vector of the domain is reached with images tending weakly to zero. -/
theorem p178_reach (x : H) (hx : x ∈ p178D) : ∃ u : ℕ → H,
    Filter.Tendsto u Filter.atTop (nhds x) ∧
    ∀ w : H, Filter.Tendsto (fun n => inner ℂ w (p178A n (u n))) Filter.atTop
      (nhds (inner ℂ w (0 : H))) := by
  obtain ⟨M, hM⟩ := hx
  refine ⟨fun n => x - x (Sum.inr n) • p178E (Sum.inr n), ?_, fun w => ?_⟩
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine (tendsto_zero_iff_norm_tendsto_zero.mp (p178_coord_zero x)).congr fun n => ?_
    rw [sub_sub_cancel_left, norm_neg, norm_smul, p178E_norm, mul_one]
  · rw [inner_zero_right]
    have hw := (p178_coord_zero w).norm.const_mul M
    rw [norm_zero, mul_zero] at hw
    refine squeeze_zero_norm (fun n => ?_) hw
    have h1 : (x - x (Sum.inr n) • p178E (Sum.inr n)) (Sum.inr n) = 0 := by
      change x (Sum.inr n) - x (Sum.inr n) * p178E (Sum.inr n) (Sum.inr n) = 0
      rw [p178E_self, mul_one, sub_self]
    have h2 : (x - x (Sum.inr n) • p178E (Sum.inr n)) (Sum.inl n.unpair.1) =
        x (Sum.inl n.unpair.1) := by
      change x (Sum.inl n.unpair.1) - x (Sum.inr n) * p178E (Sum.inr n) (Sum.inl n.unpair.1) = _
      rw [p178E_ne (by simp), mul_zero, sub_zero]
    rw [p178A_apply, h1, h2, zero_smul, add_zero, inner_smul_right, inner_smul_right,
      p178_inner_right, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (p178c_pos _).le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)

/-- The limit operator: zero on the domain. -/
noncomputable def p178B : H →ₗ.[ℂ] H := ⟨p178D, 0⟩

theorem p178B_graph (p : H × H) : p ∈ p178B.graph ↔ p.1 ∈ p178D ∧ p.2 = 0 := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨y, h1, h2⟩
    exact ⟨h1 ▸ y.2, h2.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨p.1, h1⟩, rfl, h2.symm⟩

theorem p178B_not_closed : ¬ IsClosed (p178B.graph : Set (H × H)) := by
  intro h
  have h1 : IsClosed (p178D : Set H) := by
    have h2 := h.preimage (f := fun x : H => (x, (0 : H))) (by fun_prop)
    convert h2 using 1
    ext x
    exact ⟨fun hx => (p178B_graph (x, 0)).mpr ⟨hx, rfl⟩, fun hx => ((p178B_graph (x, 0)).mp hx).1⟩
  obtain ⟨x, hx⟩ := p178D_ne
  have h3 := p178D_dense x
  rw [h1.closure_eq] at h3
  exact hx h3

end Mo105792Corrected

open OMA.S_mo_105792 Mo105792Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_105792.main := by
  refine ⟨p178A, p178B, p178A_symm, p178D_dense, ?_, p178B_not_closed⟩
  ext ⟨x, y⟩
  constructor
  · rintro ⟨u, hu, hv⟩
    have hw := (p178_weak_iff _ _).mp hv
    obtain ⟨M, hM⟩ := p178_bounded _ _ hw
    exact (p178B_graph (x, y)).mpr ⟨p178_fst u x hu M hM, p178_snd u x y hu hw⟩
  · intro h
    obtain ⟨hx, hy⟩ := (p178B_graph (x, y)).mp h
    obtain ⟨u, hu, hw⟩ := p178_reach x hx
    refine ⟨u, hu, (p178_weak_iff _ _).mpr ?_⟩
    change y = 0 at hy
    change ∀ w : H, Filter.Tendsto _ _ (nhds (inner ℂ w y))
    rw [hy]
    exact hw
