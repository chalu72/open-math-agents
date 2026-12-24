import OMAStatements.S_mo_290345

import Mathlib

/-!
# MathOverflow 290345 with monomials excluded: only monomials have the whole skeleton as maximum set

`only_monomials`: for every n, an entire f on ℂⁿ with `maximumSet f r = skeleton n r` for all r ≥ 0 is
c·z_1^{k_1}⋯z_n^{k_n}. Only r = 1 is used: |f| is then constant on the unit torus.

One variable: an entire h with |h| = M > 0 on the unit circle has no zero off 0 (the product
h(w)·conj(h(1/conj w)) is holomorphic off 0 and equals M² on the circle, hence everywhere off 0); writing
h = w^j·e with e entire and zero-free, the maximum principle for e and 1/e gives e constant.
Several variables, induction on n: for z' on the unit torus of the remaining coordinates, w ↦ F(w, z') is
F(1, z')·w^{j(z')}; |F(2, z')| = M·2^{j(z')} is continuous on the connected torus, so j is constant; F(1, ·) is a
monomial by induction; the difference F(w, z') − w^J·F(1, z') vanishes on the torus, hence identically.
The disproof applies `only_monomials` at n = 1.
-/

namespace Mo290345Corrected
open OMA.S_mo_290345

/-- An entire function that does not vanish identically near `0` is `t ^ k * e t` with `e` entire
and `e 0 ≠ 0`. -/
theorem p284_glue (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hne : ¬ ∀ᶠ z in nhds (0 : ℂ), g z = 0) :
    ∃ (k : ℕ) (e : ℂ → ℂ), Differentiable ℂ e ∧ e 0 ≠ 0 ∧ ∀ t, g t = t ^ k * e t := by
  have han : AnalyticAt ℂ g 0 := hg.analyticAt 0
  obtain ⟨k, φ, hφ, hφ0, hev⟩ := han.exists_eventuallyEq_pow_smul_nonzero_iff.2 hne
  refine ⟨k, fun t => if t = 0 then φ 0 else g t / t ^ k, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t = 0
    · subst ht
      have h1 : (fun t => if t = 0 then φ 0 else g t / t ^ k) =ᶠ[nhds 0] φ := by
        filter_upwards [hev] with z hz
        by_cases hz0 : z = 0
        · simp only [hz0, if_pos]
        · simp only [if_neg hz0]
          rw [hz, sub_zero, smul_eq_mul]
          exact mul_div_cancel_left₀ _ (pow_ne_zero k hz0)
      exact hφ.differentiableAt.congr_of_eventuallyEq h1
    · have h1 : (fun t => if t = 0 then φ 0 else g t / t ^ k) =ᶠ[nhds t] fun t => g t / t ^ k := by
        filter_upwards [isOpen_ne.mem_nhds ht] with z hz
        simp only [if_neg hz]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
      exact (hg t).div (differentiableAt_id.pow k) (pow_ne_zero k ht)
  · simp only [if_pos]
    exact hφ0
  · intro t
    by_cases ht : t = 0
    · subst ht
      have h1 := hev.self_of_nhds
      simp only [if_pos]
      rw [h1, sub_zero, smul_eq_mul]
    · simp only [if_neg ht]
      exact (mul_div_cancel₀ _ (pow_ne_zero k ht)).symm

/-- A zero-free entire function of constant modulus on the unit circle is constant. -/
theorem p284_const (e : ℂ → ℂ) (he : Differentiable ℂ e) (hz : ∀ t, e t ≠ 0) (M : ℝ)
    (hM : ∀ t : ℂ, ‖t‖ = 1 → ‖e t‖ = M) : ∀ t, e t = e 0 := by
  have hfr : frontier (Metric.ball (0 : ℂ) 1) = Metric.sphere 0 1 := frontier_ball 0 one_ne_zero
  have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 := closure_ball 0 one_ne_zero
  have hMpos : 0 < M := by
    rw [← hM 1 norm_one]
    exact norm_pos_iff.2 (hz 1)
  have hup : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖e z‖ ≤ M := by
    intro z hz1
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)) he.diffContOnCl ?_ ?_
    · intro w hw
      rw [hfr, mem_sphere_zero_iff_norm] at hw
      exact (hM w hw).le
    · rw [hcl, mem_closedBall_zero_iff]
      exact hz1
  have hlo : ∀ z : ℂ, ‖z‖ ≤ 1 → M ≤ ‖e z‖ := by
    intro z hz1
    have h1 : ‖(e z)⁻¹‖ ≤ M⁻¹ := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun t => (e t)⁻¹)
        (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)) (he.inv hz).diffContOnCl ?_ ?_
      · intro w hw
        rw [hfr, mem_sphere_zero_iff_norm] at hw
        rw [norm_inv, hM w hw]
      · rw [hcl, mem_closedBall_zero_iff]
        exact hz1
    rw [norm_inv] at h1
    exact (inv_le_inv₀ (norm_pos_iff.2 (hz z)) hMpos).1 h1
  have heq : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖e z‖ = M := fun z hz1 => le_antisymm (hup z hz1) (hlo z hz1)
  have hmax : IsMaxOn (norm ∘ e) (Metric.ball (0 : ℂ) 1) 0 := by
    rw [isMaxOn_iff]
    intro z hz1
    rw [mem_ball_zero_iff] at hz1
    simp only [Function.comp_apply]
    rw [heq z hz1.le, heq 0 (by rw [norm_zero]; exact zero_le_one)]
  have hball := Complex.eqOn_closedBall_of_isMaxOn_norm he.diffContOnCl hmax
  have hfun : e = fun _ => e 0 := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := (0 : ℂ))
      (he.differentiableOn.analyticOnNhd isOpen_univ) analyticOnNhd_const ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with z hz1
    exact hball hz1
  intro t
  exact congrFun hfun t

/-- An entire function vanishing on the unit circle vanishes identically. -/
theorem p284_zero (h : ℂ → ℂ) (hh : Differentiable ℂ h) (h0 : ∀ w : ℂ, ‖w‖ = 1 → h w = 0) :
    ∀ w, h w = 0 := by
  have hball : ∀ z : ℂ, ‖z‖ ≤ 1 → h z = 0 := by
    intro z hz1
    have h1 : ‖h z‖ ≤ 0 := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le
        (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)) hh.diffContOnCl ?_ ?_
      · intro w hw
        rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hw
        rw [h0 w hw, norm_zero]
      · rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff]
        exact hz1
    exact norm_le_zero_iff.1 h1
  have hfun : h = fun _ => (0 : ℂ) := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := (0 : ℂ))
      (hh.differentiableOn.analyticOnNhd isOpen_univ) analyticOnNhd_const ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with z hz1
    exact hball z (mem_closedBall_zero_iff.1 hz1)
  intro w
  exact congrFun hfun w

/-- The point `1` is an accumulation point of the unit circle. -/
theorem p284_acc : ∃ᶠ z in nhdsWithin (1 : ℂ) {1}ᶜ, ‖z‖ = 1 := by
  have hcont : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have h1 : Filter.Tendsto (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h2 : Filter.Tendsto (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) (nhds 0)
        (nhds (Complex.exp (((0 : ℝ) : ℂ) * Complex.I))) := hcont.continuousAt
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have h4 : ∀ᶠ θ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      Complex.exp ((θ : ℂ) * Complex.I) ∈ ({1}ᶜ : Set ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with θ hθ
    intro h5
    have h5' : Complex.exp ((θ : ℂ) * Complex.I) = 1 := h5
    have h6 : (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ
    rw [h5', Complex.one_im] at h6
    have h7 := Real.sin_pos_of_pos_of_le_one hθ.1 hθ.2.le
    rw [← h6] at h7
    exact lt_irrefl _ h7
  have h8 := tendsto_nhdsWithin_iff.2 ⟨h1, h4⟩
  exact h8.frequently (Filter.Eventually.frequently
    (Filter.Eventually.of_forall fun θ => Complex.norm_exp_ofReal_mul_I θ))

/-- Reflection: an entire function of constant positive modulus on the unit circle has no zero
other than `0`. -/
theorem p284_refl (h : ℂ → ℂ) (hh : Differentiable ℂ h) (M : ℝ) (hM0 : 0 < M)
    (hM : ∀ w : ℂ, ‖w‖ = 1 → ‖h w‖ = M) : ∀ w : ℂ, w ≠ 0 → h w ≠ 0 := by
  have hH : Differentiable ℂ ((starRingEnd ℂ) ∘ h ∘ (starRingEnd ℂ)) := by
    intro y
    have h1 := (hh ((starRingEnd ℂ) y)).conj_conj
    rw [Complex.conj_conj] at h1
    exact h1
  have hq : DifferentiableOn ℂ
      (fun w : ℂ => h w * ((starRingEnd ℂ) ∘ h ∘ (starRingEnd ℂ)) w⁻¹) {0}ᶜ := by
    intro w hw
    have h1 : DifferentiableAt ℂ (fun w : ℂ => ((starRingEnd ℂ) ∘ h ∘ (starRingEnd ℂ)) w⁻¹) w :=
      DifferentiableAt.comp (g := (starRingEnd ℂ) ∘ h ∘ (starRingEnd ℂ)) w (hH w⁻¹)
        (differentiableAt_inv hw)
    exact ((hh w).mul h1).differentiableWithinAt
  have hEq : Set.EqOn (fun w : ℂ => h w * ((starRingEnd ℂ) ∘ h ∘ (starRingEnd ℂ)) w⁻¹)
      (fun _ => ((M ^ 2 : ℝ) : ℂ)) {0}ᶜ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (z₀ := (1 : ℂ))
      (hq.analyticOnNhd isOpen_compl_singleton) analyticOnNhd_const ?_ ?_ ?_
    · refine (isConnected_compl_singleton_of_one_lt_rank ?_ (0 : ℂ)).isPreconnected
      rw [Complex.rank_real_complex]
      exact Cardinal.one_lt_two
    · exact one_ne_zero
    · refine p284_acc.mono ?_
      intro w hw
      have h1 : (starRingEnd ℂ) w⁻¹ = w := by rw [Complex.inv_eq_conj hw, Complex.conj_conj]
      show h w * (starRingEnd ℂ) (h ((starRingEnd ℂ) w⁻¹)) = ((M ^ 2 : ℝ) : ℂ)
      rw [h1, Complex.mul_conj, Complex.normSq_eq_norm_sq, hM w hw]
  intro w hw h0
  have h1 : h w * ((starRingEnd ℂ) ∘ h ∘ (starRingEnd ℂ)) w⁻¹ = ((M ^ 2 : ℝ) : ℂ) := hEq hw
  rw [h0, zero_mul] at h1
  have h2 : (M ^ 2 : ℝ) = 0 := (Complex.ofReal_eq_zero.1 h1.symm)
  exact (pow_ne_zero 2 hM0.ne') h2

/-- An entire function of one variable of constant positive modulus on the unit circle is a
monomial. -/
theorem p284_circle (h : ℂ → ℂ) (hh : Differentiable ℂ h) (M : ℝ) (hM0 : 0 < M)
    (hM : ∀ w : ℂ, ‖w‖ = 1 → ‖h w‖ = M) : ∃ (c : ℂ) (j : ℕ), ∀ w, h w = c * w ^ j := by
  have hne : ¬ ∀ᶠ z in nhds (0 : ℂ), h z = 0 := by
    intro hev
    have hfun : h = fun _ => (0 : ℂ) :=
      AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := (0 : ℂ))
        (hh.differentiableOn.analyticOnNhd isOpen_univ) analyticOnNhd_const hev
    have h1 := hM 1 norm_one
    rw [congrFun hfun 1, norm_zero] at h1
    exact hM0.ne h1
  obtain ⟨k, e, he, he0, hge⟩ := p284_glue h hh hne
  have hez : ∀ t, e t ≠ 0 := by
    intro t
    by_cases ht : t = 0
    · rw [ht]
      exact he0
    · intro h0
      refine p284_refl h hh M hM0 hM t ht ?_
      rw [hge t, h0, mul_zero]
  have hconst := p284_const e he hez M (fun t ht => by
    have h1 := hM t ht
    rw [hge t, norm_mul, norm_pow, ht, one_pow, one_mul] at h1
    exact h1)
  exact ⟨e 0, k, fun t => by rw [hge t, hconst t, mul_comm]⟩

/-- Prepend a coordinate. -/
def p284_cons {n : ℕ} (w : ℂ) (z : Fin n → ℂ) : Fin (n + 1) → ℂ :=
  fun i => Fin.cases (motive := fun _ => ℂ) w z i

theorem p284_cons_zero {n : ℕ} (w : ℂ) (z : Fin n → ℂ) : p284_cons w z 0 = w := by
  simp only [p284_cons, Fin.cases_zero]

theorem p284_cons_succ {n : ℕ} (w : ℂ) (z : Fin n → ℂ) (i : Fin n) :
    p284_cons w z i.succ = z i := by
  simp only [p284_cons, Fin.cases_succ]

theorem p284_cons_eta {n : ℕ} (z : Fin (n + 1) → ℂ) :
    p284_cons (z 0) (fun i => z i.succ) = z := by
  funext i
  refine Fin.cases ?_ ?_ i
  · exact p284_cons_zero _ _
  · intro j
    exact p284_cons_succ _ _ j

theorem p284_cons_norm {n : ℕ} (w : ℂ) (z : Fin n → ℂ) (hw : ‖w‖ = 1) (hz : ∀ i, ‖z i‖ = 1) :
    ∀ i, ‖p284_cons w z i‖ = 1 := by
  intro i
  refine Fin.cases ?_ ?_ i
  · rw [p284_cons_zero]
    exact hw
  · intro j
    rw [p284_cons_succ]
    exact hz j

theorem p284_cons_diff1 {n : ℕ} (F : (Fin (n + 1) → ℂ) → ℂ) (hF : Differentiable ℂ F)
    (z : Fin n → ℂ) : Differentiable ℂ (fun w : ℂ => F (p284_cons w z)) := by
  refine hF.comp (differentiable_pi.2 fun i => ?_)
  refine Fin.cases ?_ ?_ i
  · simp only [p284_cons_zero]
    exact differentiable_id
  · intro j
    simp only [p284_cons_succ]
    exact differentiable_const _

theorem p284_cons_diff2 {n : ℕ} (F : (Fin (n + 1) → ℂ) → ℂ) (hF : Differentiable ℂ F)
    (w : ℂ) : Differentiable ℂ (fun z : Fin n → ℂ => F (p284_cons w z)) := by
  refine hF.comp (differentiable_pi.2 fun i => ?_)
  refine Fin.cases ?_ ?_ i
  · simp only [p284_cons_zero]
    exact differentiable_const _
  · intro j
    simp only [p284_cons_succ]
    exact differentiable_apply j

/-- An entire function of `n` variables vanishing on the unit torus vanishes identically. -/
theorem p284_torus_zero : ∀ (n : ℕ) (G : (Fin n → ℂ) → ℂ), Differentiable ℂ G →
    (∀ z, (∀ i, ‖z i‖ = 1) → G z = 0) → ∀ z, G z = 0 := by
  intro n
  induction n with
  | zero =>
    intro G _ h z
    exact h z (fun i => i.elim0)
  | succ n ih =>
    intro G hG h z
    have h1 : ∀ z' : Fin n → ℂ, (∀ i, ‖z' i‖ = 1) → ∀ w : ℂ, G (p284_cons w z') = 0 := by
      intro z' hz' w
      exact p284_zero (fun w => G (p284_cons w z')) (p284_cons_diff1 G hG z')
        (fun w hw => h _ (p284_cons_norm w z' hw hz')) w
    have h2 : G (p284_cons (z 0) (fun i => z i.succ)) = 0 :=
      ih (fun z' => G (p284_cons (z 0) z')) (p284_cons_diff2 G hG (z 0))
        (fun z' hz' => h1 z' hz' (z 0)) (fun i => z i.succ)
    rw [p284_cons_eta] at h2
    exact h2

/-- If a continuous function has modulus `M * 2 ^ j z` on the unit torus, the exponent `j` is
constant there (intermediate value theorem along the angle parametrisation). -/
theorem p284_exp_const (n : ℕ) (Φ : (Fin n → ℂ) → ℂ) (hΦ : Continuous Φ) (M : ℝ) (hM0 : 0 < M)
    (j : (Fin n → ℂ) → ℕ) (hj : ∀ z, (∀ i, ‖z i‖ = 1) → ‖Φ z‖ = M * 2 ^ j z) :
    ∀ z1 z2, (∀ i, ‖z1 i‖ = 1) → (∀ i, ‖z2 i‖ = 1) → j z1 = j z2 := by
  have hEc : Continuous (fun (θ : Fin n → ℝ) (i : Fin n) =>
      Complex.exp (((θ i : ℝ) : ℂ) * Complex.I)) :=
    continuous_pi fun i => Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const)
  have hEs : ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) →
      (fun i : Fin n => Complex.exp ((((z i).arg : ℝ) : ℂ) * Complex.I)) = z := by
    intro z hz
    funext i
    have h1 := Complex.norm_mul_exp_arg_mul_I (z i)
    rw [hz i, Complex.ofReal_one, one_mul] at h1
    exact h1
  have hc : Continuous (fun θ : Fin n → ℝ =>
      ‖Φ (fun i : Fin n => Complex.exp (((θ i : ℝ) : ℂ) * Complex.I))‖) := (hΦ.comp hEc).norm
  have key : ∀ z1 z2 : Fin n → ℂ, (∀ i, ‖z1 i‖ = 1) → (∀ i, ‖z2 i‖ = 1) → ¬ j z1 < j z2 := by
    intro z1 z2 h1 h2 hlt
    have hp : (0 : ℝ) < 2 ^ j z1 := pow_pos two_pos _
    have hv : M * 2 ^ j z1 * (3 / 2) ∈ Set.Icc
        (‖Φ (fun i : Fin n => Complex.exp ((((z1 i).arg : ℝ) : ℂ) * Complex.I))‖)
        (‖Φ (fun i : Fin n => Complex.exp ((((z2 i).arg : ℝ) : ℂ) * Complex.I))‖) := by
      rw [hEs z1 h1, hEs z2 h2, hj z1 h1, hj z2 h2]
      have h3 : (2 : ℝ) ^ (j z1 + 1) ≤ 2 ^ j z2 := pow_le_pow_right₀ one_le_two hlt
      rw [pow_succ] at h3
      constructor
      · nlinarith [mul_pos hM0 hp]
      · nlinarith [mul_pos hM0 hp, mul_le_mul_of_nonneg_left h3 hM0.le]
    obtain ⟨θ, hθ⟩ := intermediate_value_univ (fun i => (z1 i).arg) (fun i => (z2 i).arg) hc hv
    have hθ' : ‖Φ (fun i : Fin n => Complex.exp (((θ i : ℝ) : ℂ) * Complex.I))‖
        = M * 2 ^ j z1 * (3 / 2) := hθ
    rw [hj _ (fun i => Complex.norm_exp_ofReal_mul_I (θ i))] at hθ'
    have h3 : (2 : ℝ) ^ j (fun i : Fin n => Complex.exp (((θ i : ℝ) : ℂ) * Complex.I))
        = 2 ^ j z1 * (3 / 2) := by
      apply mul_left_cancel₀ hM0.ne'
      rw [hθ']
      ring
    rcases Nat.lt_or_ge (j z1) (j (fun i : Fin n => Complex.exp (((θ i : ℝ) : ℂ) * Complex.I)))
      with h4 | h4
    · have h5 : (2 : ℝ) ^ (j z1 + 1)
          ≤ 2 ^ j (fun i : Fin n => Complex.exp (((θ i : ℝ) : ℂ) * Complex.I)) :=
        pow_le_pow_right₀ one_le_two h4
      rw [pow_succ, h3] at h5
      linarith
    · have h5 : (2 : ℝ) ^ j (fun i : Fin n => Complex.exp (((θ i : ℝ) : ℂ) * Complex.I))
          ≤ 2 ^ j z1 := pow_le_pow_right₀ one_le_two h4
      rw [h3] at h5
      linarith
  intro z1 z2 h1 h2
  exact le_antisymm (not_lt.1 (key z2 z1 h2 h1)) (not_lt.1 (key z1 z2 h1 h2))

/-- An entire function of `n` variables of constant modulus on the unit torus is a monomial. -/
theorem p284_torus : ∀ (n : ℕ) (F : (Fin n → ℂ) → ℂ), Differentiable ℂ F → ∀ M : ℝ,
    (∀ z, (∀ i, ‖z i‖ = 1) → ‖F z‖ = M) →
    ∃ (c : ℂ) (k : Fin n → ℕ), ∀ z, F z = c * ∏ i, z i ^ k i := by
  intro n
  induction n with
  | zero =>
    intro F _ M _
    refine ⟨F (fun _ => 0), fun _ => 0, fun z => ?_⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact congrArg F (funext fun i => i.elim0)
  | succ n ih =>
    intro F hF M hM
    by_cases hM0 : M = 0
    · refine ⟨0, fun _ => 0, fun z => ?_⟩
      rw [zero_mul]
      exact p284_torus_zero (n + 1) F hF
        (fun y hy => norm_eq_zero.1 (by rw [hM y hy, hM0])) z
    · have hMpos : 0 < M := by
        have h1 := hM (fun _ => 1) (fun _ => norm_one)
        have h2 := norm_nonneg (F (fun _ => 1))
        rw [h1] at h2
        exact lt_of_le_of_ne h2 (Ne.symm hM0)
      have H : ∀ z' : Fin n → ℂ, (∀ i, ‖z' i‖ = 1) →
          ∃ (c : ℂ) (j : ℕ), ∀ w : ℂ, F (p284_cons w z') = c * w ^ j := by
        intro z' hz'
        exact p284_circle (fun w => F (p284_cons w z')) (p284_cons_diff1 F hF z') M hMpos
          (fun w hw => hM _ (p284_cons_norm w z' hw hz'))
      choose! c j hcj using H
      have hc : ∀ z' : Fin n → ℂ, (∀ i, ‖z' i‖ = 1) → c z' = F (p284_cons 1 z') := by
        intro z' hz'
        rw [hcj z' hz' 1, one_pow, mul_one]
      have hj : ∀ z1 z2 : Fin n → ℂ, (∀ i, ‖z1 i‖ = 1) → (∀ i, ‖z2 i‖ = 1) → j z1 = j z2 := by
        refine p284_exp_const n (fun z' => F (p284_cons 2 z'))
          (p284_cons_diff2 F hF 2).continuous M hMpos j ?_
        intro z' hz'
        show ‖F (p284_cons 2 z')‖ = M * 2 ^ j z'
        rw [hcj z' hz' 2, norm_mul, norm_pow, hc z' hz',
          hM _ (p284_cons_norm 1 z' norm_one hz'), Complex.norm_two]
      obtain ⟨c0, k, hk⟩ := ih (fun z' => F (p284_cons 1 z')) (p284_cons_diff2 F hF 1) M
        (fun z' hz' => hM _ (p284_cons_norm 1 z' norm_one hz'))
      have hall : ∀ (w : ℂ) (z' : Fin n → ℂ),
          F (p284_cons w z') = w ^ j (fun _ => 1) * F (p284_cons 1 z') := by
        intro w z'
        have h1 : F (p284_cons w z') - w ^ j (fun _ => 1) * F (p284_cons 1 z') = 0 := by
          refine p284_torus_zero n
            (fun y => F (p284_cons w y) - w ^ j (fun _ => 1) * F (p284_cons 1 y))
            ((p284_cons_diff2 F hF w).sub ((p284_cons_diff2 F hF 1).const_mul _)) ?_ z'
          intro y hy
          show F (p284_cons w y) - w ^ j (fun _ => 1) * F (p284_cons 1 y) = 0
          rw [hcj y hy w, hc y hy, hj y (fun _ => 1) hy (fun _ => norm_one), mul_comm, sub_self]
        exact sub_eq_zero.1 h1
      refine ⟨c0, fun i => Fin.cases (motive := fun _ => ℕ) (j (fun _ => 1)) k i, fun z => ?_⟩
      rw [Fin.prod_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ]
      have h1 := hall (z 0) (fun i => z i.succ)
      rw [p284_cons_eta] at h1
      have h2 : F (p284_cons 1 (fun i => z i.succ)) = c0 * ∏ i, z i.succ ^ k i :=
        hk (fun i => z i.succ)
      rw [h1, h2]
      ring

/-- For every `n`, only monomials have the whole skeleton as maximum set at every radius. -/
theorem only_monomials (n : ℕ) (f : (Fin n → ℂ) → ℂ) (hf : Differentiable ℂ f)
    (h : ∀ r : ℝ, 0 ≤ r → maximumSet f r = skeleton n r) :
    ∃ (c : ℂ) (k : Fin n → ℕ), ∀ z, f z = c * ∏ i, z i ^ k i := by
  have key : ∀ z w : Fin n → ℂ, (∀ i, ‖z i‖ = 1) → (∀ i, ‖w i‖ = 1) → ‖f w‖ ≤ ‖f z‖ := by
    intro z w hz hw
    have hmem : z ∈ maximumSet f 1 := by
      rw [h 1 zero_le_one]
      exact hz
    exact hmem.2 w (fun i => (hw i).le)
  exact p284_torus n f hf ‖f (fun _ => 1)‖
    (fun z hz => le_antisymm (key _ z (fun _ => norm_one) hz) (key z _ hz (fun _ => norm_one)))

end Mo290345Corrected

open OMA.S_mo_290345 Mo290345Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290345.main) := by
  intro h
  obtain ⟨f, hf, -, hnm, hmax⟩ := h 1 Nat.one_pos
  exact hnm (only_monomials 1 f hf hmax)
