import OMAStatements.S_mo_73015

import Mathlib

/-!
# MathOverflow 73015: the third-moment bound for the quadratic Taylor approximation of E g(X), smooth g

Lagrange's form of the Taylor remainder between the mean and X, then integration of the pointwise bound.
-/

namespace MO73015Corrected
open OMA.S_mo_73015 MeasureTheory

theorem mo73015_three_le (g : ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ 3 g :=
  hg.of_le (WithTop.coe_le_coe.mpr le_top)

theorem mo73015_pointwise (g : ℝ → ℝ) (hg : ContDiff ℝ 3 g) (m x M : ℝ)
    (hM : ∀ t ∈ Set.uIcc m x, |iteratedDeriv 3 g t| ≤ M) :
    |g x - quadraticTaylor g m x| ≤ M / 6 * |x - m| ^ 3 := by
  rcases eq_or_ne m x with h | hne
  · subst h
    have hq : quadraticTaylor g m m = g m := by
      show g m + deriv g m * (m - m) + iteratedDeriv 2 g m / 2 * (m - m) ^ 2 = g m
      ring
    rw [hq]
    simp
  · have hc : ContDiffOn ℝ (((2 : ℕ) : WithTop ℕ∞) + 1) g (Set.uIcc m x) :=
      (by exact_mod_cast hg : ContDiff ℝ (((2 : ℕ) : WithTop ℕ∞) + 1) g).contDiffOn
    obtain ⟨x', hx', h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hc
    have hu : UniqueDiffOn ℝ (Set.uIcc m x) := uniqueDiffOn_uIcc hne
    have hm : m ∈ Set.uIcc m x := Set.left_mem_uIcc
    have hk : ∀ k : ℕ, k ≤ 3 → iteratedDerivWithin k g (Set.uIcc m x) m = iteratedDeriv k g m := by
      intro k hk
      exact iteratedDerivWithin_eq_iteratedDeriv hu
        ((hg.of_le (by exact_mod_cast hk)).contDiffAt) hm
    have ht : taylorWithinEval g 2 (Set.uIcc m x) m x = quadraticTaylor g m x := by
      rw [taylor_within_apply]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, smul_eq_mul]
      rw [hk 0 (by norm_num), hk 1 (by norm_num), hk 2 (by norm_num)]
      show _ = g m + deriv g m * (x - m) + iteratedDeriv 2 g m / 2 * (x - m) ^ 2
      rw [iteratedDeriv_zero, iteratedDeriv_one]
      simp only [Nat.factorial]
      push_cast
      ring
    rw [ht] at h
    rw [h]
    have hx'' : x' ∈ Set.uIcc m x := by
      rcases hx' with ⟨h1, h2⟩
      exact ⟨h1.le, h2.le⟩
    have hb := hM x' hx''
    have h6 : ((2 + 1).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h6, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hp : 0 ≤ |x - m| ^ 3 := by positivity
    have : |iteratedDeriv (2 + 1) g x'| * |x - m| ^ 3 ≤ M * |x - m| ^ 3 :=
      mul_le_mul_of_nonneg_right hb hp
    linarith

theorem mo73015_quad_cont (g : ℝ → ℝ) (m : ℝ) : Continuous (fun x => quadraticTaylor g m x) := by
  show Continuous (fun x => g m + deriv g m * (x - m) + iteratedDeriv 2 g m / 2 * (x - m) ^ 2)
  fun_prop

end MO73015Corrected

open OMA.S_mo_73015 MO73015Corrected MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_73015.main := by
  intro Ω _ μ _ X hX g hg M hM m
  have hg3 : ContDiff ℝ 3 g := mo73015_three_le g hg
  have hXm : MemLp (fun ω => X ω - m) 3 μ := hX.sub (MeasureTheory.memLp_const m)
  have hXm2 : MemLp (fun ω => X ω - m) (2 : ℕ) μ :=
    hXm.mono_exponent (by norm_num)
  have hXm3 : MemLp (fun ω => X ω - m) (3 : ℕ) μ := by exact_mod_cast hXm
  have hI1 : Integrable (fun ω => X ω - m) μ := hXm.integrable (by norm_num)
  have hI2 : Integrable (fun ω => (X ω - m) ^ 2) μ := by
    have := hXm2.integrable_norm_pow'
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs, sq_abs]
  have hI3 : Integrable (fun ω => |X ω - m| ^ 3) μ := by
    have := hXm3.integrable_norm_pow'
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs]
  have hQ : Integrable (fun ω => quadraticTaylor g m (X ω)) μ := by
    have h := ((MeasureTheory.integrable_const (g m)).add (hI1.const_mul (deriv g m))).add
      (hI2.const_mul (iteratedDeriv 2 g m / 2))
    exact h
  have hXae : AEStronglyMeasurable X μ := hX.1
  have hmeasE : AEStronglyMeasurable (fun ω => g (X ω) - quadraticTaylor g m (X ω)) μ :=
    (hg3.continuous.comp_aestronglyMeasurable hXae).sub
      ((mo73015_quad_cont g m).comp_aestronglyMeasurable hXae)
  have hbd : ∀ᵐ ω ∂μ, |g (X ω) - quadraticTaylor g m (X ω)| ≤ M / 6 * |X ω - m| ^ 3 := by
    filter_upwards [hM] with ω hω
    exact mo73015_pointwise g hg3 m (X ω) M hω
  have hE : Integrable (fun ω => g (X ω) - quadraticTaylor g m (X ω)) μ := by
    refine MeasureTheory.Integrable.mono' (hI3.const_mul (M / 6)) hmeasE ?_
    filter_upwards [hbd] with ω hω
    simpa only [Real.norm_eq_abs] using hω
  have hG : Integrable (fun ω => g (X ω)) μ := by
    have h := hE.add hQ
    refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, sub_add_cancel]
  rw [← MeasureTheory.integral_sub hG hQ, ← MeasureTheory.integral_const_mul]
  refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
  exact MeasureTheory.integral_mono_ae hE.abs (hI3.const_mul (M / 6)) hbd
