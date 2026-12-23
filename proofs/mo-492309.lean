import OMAStatements.S_mo_492309

import Mathlib

/-!
# MathOverflow 492309 with smooth cutoffs

f(x,y) = sup_k ¼·A_k(y)·(1 + sin(2^k x)), where A_k is a tent on the band (2^-k/16, 2^-k/8). The bands are disjoint, so at
each height at most one frequency is active; f is 1-Lipschitz and vanishes on the x-axis. Differentiating under the integral,
g_j(x) = ∂_x f_{ε_j}(x,0) is bounded uniformly. For ε_j ≤ 1/2 choose m with 1/4 < 2^m ε_j ≤ 1/2; by Fubini and orthogonality
of cosines ∫_0^{2π} g_j(x) cos(2^m x) dx equals an integral of a nonnegative function against the kernel which is bounded
below on a box where η = 1, so it is at least 1/51200 for every such j. If g_j → 0 almost everywhere, dominated convergence
would force these integrals to 0.
-/

namespace Mo492309Corrected
open OMA.S_mo_492309 MeasureTheory

/-- tent supported in the dyadic band `(2^-k/16, 2^-k/8)` -/
noncomputable def q9A (k : ℕ) (y : ℝ) : ℝ :=
  max 0 ((1 / 2 : ℝ) ^ k / 32 - |y - 3 * (1 / 2 : ℝ) ^ k / 32|)

noncomputable def q9G (k : ℕ) (p : ℝ × ℝ) : ℝ :=
  1 / 4 * q9A k p.2 * (1 + Real.sin (2 ^ k * p.1))

/-- the counterexample -/
noncomputable def q9F (p : ℝ × ℝ) : ℝ := ⨆ k : ℕ, q9G k p

/-- its derivative in the first variable -/
noncomputable def q9D (p : ℝ × ℝ) : ℝ := deriv (fun t => q9F (t, p.2)) p.1

theorem q9_pow (k : ℕ) : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
  rw [← mul_pow]; norm_num

theorem q9A_nonneg (k : ℕ) (y : ℝ) : 0 ≤ q9A k y := le_max_left _ _

theorem q9A_le (k : ℕ) (y : ℝ) : q9A k y ≤ (1 / 2 : ℝ) ^ k / 32 := by
  have h : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  exact max_le (by linarith) (by linarith [abs_nonneg (y - 3 * (1 / 2 : ℝ) ^ k / 32)])

theorem q9A_mul_le (k : ℕ) (y : ℝ) : q9A k y * 2 ^ k ≤ 1 / 32 := by
  have h := mul_le_mul_of_nonneg_right (q9A_le k y) (by positivity : (0 : ℝ) ≤ 2 ^ k)
  linarith [q9_pow k]

theorem q9A_lip (k : ℕ) (y w : ℝ) : |q9A k y - q9A k w| ≤ |y - w| := by
  unfold q9A
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  refine max_le (by simp) ?_
  have h := abs_abs_sub_abs_le_abs_sub (w - 3 * (1 / 2 : ℝ) ^ k / 32) (y - 3 * (1 / 2 : ℝ) ^ k / 32)
  have e1 : (1 / 2 : ℝ) ^ k / 32 - |y - 3 * (1 / 2 : ℝ) ^ k / 32| -
      ((1 / 2 : ℝ) ^ k / 32 - |w - 3 * (1 / 2 : ℝ) ^ k / 32|) =
      |w - 3 * (1 / 2 : ℝ) ^ k / 32| - |y - 3 * (1 / 2 : ℝ) ^ k / 32| := by ring
  have e2 : w - 3 * (1 / 2 : ℝ) ^ k / 32 - (y - 3 * (1 / 2 : ℝ) ^ k / 32) = w - y := by ring
  rw [e2] at h
  rw [e1, abs_sub_comm y w]
  exact h

theorem q9A_act (k : ℕ) (y : ℝ) (h : q9A k y ≠ 0) :
    (1 / 2 : ℝ) ^ k / 16 < y ∧ y < (1 / 2 : ℝ) ^ k / 8 := by
  have h1 : |y - 3 * (1 / 2 : ℝ) ^ k / 32| < (1 / 2 : ℝ) ^ k / 32 := by
    by_contra h2
    exact h (max_eq_left (by linarith))
  rw [abs_lt] at h1
  constructor <;> linarith [h1.1, h1.2]

theorem q9_half (k l : ℕ) (h : k < l) : (1 / 2 : ℝ) ^ l ≤ (1 / 2 : ℝ) ^ k / 2 := by
  have h1 : (1 / 2 : ℝ) ^ l ≤ (1 / 2 : ℝ) ^ (k + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  rw [pow_succ] at h1
  linarith

theorem q9_band (y : ℝ) : ∃ k : ℕ, ∀ l : ℕ, l ≠ k → q9A l y = 0 := by
  by_cases h : ∃ k : ℕ, q9A k y ≠ 0
  · obtain ⟨k, hk⟩ := h
    refine ⟨k, fun l hl => ?_⟩
    by_contra hne
    have h1 := q9A_act k y hk
    have h2 := q9A_act l y hne
    rcases lt_or_gt_of_ne hl with h3 | h3
    · linarith [q9_half l k h3, h1.1, h1.2, h2.1, h2.2]
    · linarith [q9_half k l h3, h1.1, h1.2, h2.1, h2.2]
  · push Not at h
    exact ⟨0, fun l _ => h l⟩

theorem q9G_nonneg (k : ℕ) (p : ℝ × ℝ) : 0 ≤ q9G k p := by
  have h1 := q9A_nonneg k p.2
  have h2 := Real.neg_one_le_sin (2 ^ k * p.1)
  exact mul_nonneg (by linarith) (by linarith)

theorem q9G_le (k : ℕ) (p : ℝ × ℝ) : q9G k p ≤ 1 := by
  have h1 := q9A_nonneg k p.2
  have h2 := Real.neg_one_le_sin (2 ^ k * p.1)
  have h3 := Real.sin_le_one (2 ^ k * p.1)
  have h4 := q9A_le k p.2
  have h5 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold q9G
  nlinarith

theorem q9G_bdd (p : ℝ × ℝ) : BddAbove (Set.range fun k => q9G k p) :=
  ⟨1, by rintro _ ⟨k, rfl⟩; exact q9G_le k p⟩

theorem q9_abs_fst (p : ℝ × ℝ) : |p.1| ≤ eucNorm p :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg p.2])

theorem q9_abs_snd (p : ℝ × ℝ) : |p.2| ≤ eucNorm p :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg p.1])

theorem q9G_lip (k : ℕ) (p q : ℝ × ℝ) : q9G k p ≤ q9G k q + eucNorm (p - q) := by
  have e1 : |p.1 - q.1| ≤ eucNorm (p - q) := q9_abs_fst (p - q)
  have e2 : |p.2 - q.2| ≤ eucNorm (p - q) := q9_abs_snd (p - q)
  have a1 := q9A_lip k p.2 q.2
  have a2 := q9A_nonneg k q.2
  have a3 := q9A_mul_le k q.2
  have s1 := Real.abs_sin_sub_sin_le (2 ^ k * p.1) (2 ^ k * q.1)
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ k)] at s1
  have t1 : |1 + Real.sin (2 ^ k * p.1)| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [Real.neg_one_le_sin (2 ^ k * p.1), Real.sin_le_one (2 ^ k * p.1)]
  have m1 : (q9A k p.2 - q9A k q.2) * (1 + Real.sin (2 ^ k * p.1)) ≤ |p.2 - q.2| * 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul a1 t1 (abs_nonneg _) (abs_nonneg _)
  have m2 : q9A k q.2 * (Real.sin (2 ^ k * p.1) - Real.sin (2 ^ k * q.1)) ≤
      1 / 32 * |p.1 - q.1| := by
    calc _ ≤ q9A k q.2 * (2 ^ k * |p.1 - q.1|) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans s1) a2
      _ = (q9A k q.2 * 2 ^ k) * |p.1 - q.1| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right a3 (abs_nonneg _)
  have key : q9G k p - q9G k q = 1 / 4 * ((q9A k p.2 - q9A k q.2) * (1 + Real.sin (2 ^ k * p.1))
      + q9A k q.2 * (Real.sin (2 ^ k * p.1) - Real.sin (2 ^ k * q.1))) := by
    unfold q9G; ring
  linarith [abs_nonneg (p.1 - q.1), abs_nonneg (p.2 - q.2)]

theorem q9F_lip1 (p q : ℝ × ℝ) : q9F p ≤ q9F q + eucNorm (p - q) :=
  ciSup_le fun k => (q9G_lip k p q).trans (by
    have := le_ciSup (q9G_bdd q) k
    unfold q9F
    linarith)

theorem q9_symm (p q : ℝ × ℝ) : eucNorm (q - p) = eucNorm (p - q) := by
  unfold eucNorm
  congr 1
  simp only [Prod.fst_sub, Prod.snd_sub]
  ring

theorem q9F_lip (p q : ℝ × ℝ) : |q9F p - q9F q| ≤ eucNorm (p - q) := by
  have h1 := q9F_lip1 p q
  have h2 := q9F_lip1 q p
  rw [q9_symm] at h2
  rw [abs_le]
  constructor <;> linarith

theorem q9F_cont : Continuous q9F := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => ?_).continuous
  rw [Real.dist_eq]
  refine (q9F_lip p q).trans ?_
  have h1 : |(p - q).1| ≤ dist p q := by
    rw [Prod.dist_eq]; exact le_max_left (dist p.1 q.1) _
  have h2 : |(p - q).2| ≤ dist p q := by
    rw [Prod.dist_eq]; exact le_max_right _ (dist p.2 q.2)
  have h3 : (0 : ℝ) ≤ dist p q := dist_nonneg
  have h4 := sq_le_sq' (by linarith [abs_nonneg (p - q).1]) h1
  have h5 := sq_le_sq' (by linarith [abs_nonneg (p - q).2]) h2
  rw [sq_abs] at h4 h5
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h6 : (((2 : NNReal) : ℝ)) = 2 := rfl
  rw [h6]
  nlinarith

theorem q9F_eq (y : ℝ) (k : ℕ) (hk : ∀ l : ℕ, l ≠ k → q9A l y = 0) (x : ℝ) :
    q9F (x, y) = q9G k (x, y) := by
  refine le_antisymm (ciSup_le fun l => ?_) (le_ciSup (q9G_bdd (x, y)) k)
  by_cases h : l = k
  · rw [h]
  · have h0 : q9G l (x, y) = 0 := by
      show 1 / 4 * q9A l y * _ = 0
      rw [hk l h]; ring
    rw [h0]
    exact q9G_nonneg k _

theorem q9F_axis (x : ℝ) : q9F (x, 0) = 0 := by
  have h : ∀ l : ℕ, q9A l 0 = 0 := by
    intro l
    by_contra hne
    have h1 := (q9A_act l 0 hne).1
    have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ l := by positivity
    linarith
  rw [q9F_eq 0 0 fun l _ => h l]
  show 1 / 4 * q9A 0 0 * _ = 0
  rw [h 0]; ring

theorem q9F_deriv (y : ℝ) (k : ℕ) (hk : ∀ l : ℕ, l ≠ k → q9A l y = 0) (x : ℝ) :
    HasDerivAt (fun t => q9F (t, y)) (1 / 4 * q9A k y * (2 ^ k * Real.cos (2 ^ k * x))) x := by
  have h : (fun t => q9F (t, y)) = fun t => 1 / 4 * q9A k y * (1 + Real.sin (2 ^ k * t)) :=
    funext fun t => q9F_eq y k hk t
  rw [h]
  have h1 : HasDerivAt (fun t : ℝ => 2 ^ k * t) (2 ^ k) x := by
    simpa using (hasDerivAt_id x).const_mul ((2 : ℝ) ^ k)
  have h2 := ((h1.sin).const_add 1).const_mul (1 / 4 * q9A k y)
  exact h2.congr_deriv (by ring)

theorem q9D_eq (y : ℝ) (k : ℕ) (hk : ∀ l : ℕ, l ≠ k → q9A l y = 0) (x : ℝ) :
    q9D (x, y) = 1 / 4 * q9A k y * (2 ^ k * Real.cos (2 ^ k * x)) :=
  (q9F_deriv y k hk x).deriv

theorem q9D_has (y x : ℝ) : HasDerivAt (fun t => q9F (t, y)) (q9D (x, y)) x := by
  obtain ⟨k, hk⟩ := q9_band y
  rw [q9D_eq y k hk]
  exact q9F_deriv y k hk x

theorem q9D_abs (p : ℝ × ℝ) : |q9D p| ≤ 1 := by
  obtain ⟨x, y⟩ := p
  obtain ⟨k, hk⟩ := q9_band y
  rw [q9D_eq y k hk]
  have h1 := q9A_nonneg k y
  have h2 := q9A_mul_le k y
  have h3 := Real.abs_cos_le_one (2 ^ k * x)
  have h4 : 1 / 4 * q9A k y * (2 ^ k * Real.cos (2 ^ k * x)) =
      1 / 4 * (q9A k y * 2 ^ k) * Real.cos (2 ^ k * x) := by ring
  have h5 : 0 ≤ q9A k y * 2 ^ k := by positivity
  rw [h4, abs_mul, abs_of_nonneg (by linarith)]
  nlinarith [abs_nonneg (Real.cos (2 ^ k * x))]

theorem q9D_meas : Measurable q9D := by
  have h0 : Continuous (Function.uncurry fun y t : ℝ => q9F (t, y)) :=
    q9F_cont.comp (continuous_snd.prodMk continuous_fst)
  have h := measurable_deriv_with_param (𝕜 := ℝ) h0
  have h1 : q9D = (fun p : ℝ × ℝ => deriv ((fun y t : ℝ => q9F (t, y)) p.1) p.2) ∘
      (fun p : ℝ × ℝ => (p.2, p.1)) := rfl
  rw [h1]
  exact h.comp (measurable_snd.prodMk measurable_fst)

/-! Fourier integrals -/

theorem q9_cosint (n : ℤ) (hn : n ≠ 0) (b : ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (n * x - b) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x : ℝ => Real.sin (n * x - b) / n) (Real.cos (n * x - b)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (n : ℝ) * t - b) (n : ℝ) x := by
      simpa using ((hasDerivAt_id x).const_mul (n : ℝ)).sub_const b
    have h2 := (h1.sin).div_const (n : ℝ)
    exact h2.congr_deriv (mul_div_cancel_right₀ _ hn')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ => Real.cos (n * x - b)).intervalIntegrable _ _)]
  have h3 : (n : ℝ) * (2 * Real.pi) - b = -b + n * (2 * Real.pi) := by ring
  rw [h3, Real.sin_add_int_mul_two_pi]
  simp

theorem q9_prodint (m k : ℕ) (a : ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (2 ^ k * (x - a)) * Real.cos (2 ^ m * x) =
      if k = m then Real.pi * Real.cos (2 ^ m * a) else 0 := by
  have h0 : ∀ x : ℝ, Real.cos (2 ^ k * (x - a)) * Real.cos (2 ^ m * x) =
      1 / 2 * Real.cos (((2 ^ k + 2 ^ m : ℤ) : ℝ) * x - 2 ^ k * a) +
      1 / 2 * Real.cos (((2 ^ k - 2 ^ m : ℤ) : ℝ) * x - 2 ^ k * a) := by
    intro x
    push_cast
    have e1 : ((2 : ℝ) ^ k + 2 ^ m) * x - 2 ^ k * a = 2 ^ k * (x - a) + 2 ^ m * x := by ring
    have e2 : ((2 : ℝ) ^ k - 2 ^ m) * x - 2 ^ k * a = 2 ^ k * (x - a) - 2 ^ m * x := by ring
    rw [e1, e2, Real.cos_add, Real.cos_sub]
    ring
  simp only [h0]
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous fun x : ℝ =>
      1 / 2 * Real.cos (((2 ^ k + 2 ^ m : ℤ) : ℝ) * x - 2 ^ k * a)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x : ℝ =>
      1 / 2 * Real.cos (((2 ^ k - 2 ^ m : ℤ) : ℝ) * x - 2 ^ k * a)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    q9_cosint _ (by positivity)]
  split_ifs with h
  · subst h
    simp only [sub_self, Int.cast_zero, zero_mul, zero_sub, Real.cos_neg,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  · rw [q9_cosint _ (by
      intro h1
      have h2 : ((2 ^ k : ℕ) : ℤ) = ((2 ^ m : ℕ) : ℤ) := by
        push_cast
        exact sub_eq_zero.mp h1
      exact h (Nat.pow_right_injective le_rfl (Int.ofNat_inj.mp h2)))]
    ring

/-- the band projection -/
theorem q9_J (m : ℕ) (a y : ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), q9D (x - a, y) * Real.cos (2 ^ m * x) =
      1 / 4 * (q9A m y * 2 ^ m) * (Real.pi * Real.cos (2 ^ m * a)) := by
  obtain ⟨k, hk⟩ := q9_band y
  have h0 : ∀ x : ℝ, q9D (x - a, y) * Real.cos (2 ^ m * x) =
      1 / 4 * (q9A k y * 2 ^ k) * (Real.cos (2 ^ k * (x - a)) * Real.cos (2 ^ m * x)) := by
    intro x
    rw [q9D_eq y k hk]; ring
  simp only [h0]
  rw [intervalIntegral.integral_const_mul, q9_prodint]
  split_ifs with h
  · rw [h]
  · rw [hk m (Ne.symm h)]; ring

/-! Integrals over boxes -/

theorem q9_box (a b c d v : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ z : ℝ × ℝ, (Set.Icc a b ×ˢ Set.Icc c d).indicator (fun _ => v) z =
      (b - a) * (d - c) * v := by
  rw [MeasureTheory.integral_indicator_const v (measurableSet_Icc.prod measurableSet_Icc),
    MeasureTheory.Measure.volume_eq_prod, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith), smul_eq_mul]

theorem q9_boxint (a b c d v : ℝ) :
    MeasureTheory.Integrable
      ((Set.Icc a b ×ˢ Set.Icc c d).indicator (fun _ : ℝ × ℝ => v)) := by
  refine (MeasureTheory.integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr ?_
  exact MeasureTheory.integrableOn_const
    ((isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)

theorem q9_int (R : ℝ) (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ)
    (h : ∀ z : ℝ × ℝ, ¬(|z.1| ≤ R ∧ |z.2| ≤ R) → φ z = 0) :
    MeasureTheory.Integrable φ := by
  refine hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)) ?_)
  intro z hz
  by_contra h1
  refine hz (h z fun h2 => h1 ?_)
  exact ⟨abs_le.mp h2.1, abs_le.mp h2.2⟩

theorem q9_upper (R M : ℝ) (hR : 0 ≤ R) (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ)
    (hM : ∀ z, φ z ≤ M)
    (h : ∀ z : ℝ × ℝ, ¬(|z.1| ≤ R ∧ |z.2| ≤ R) → φ z = 0) :
    ∫ z, φ z ≤ 4 * R ^ 2 * M := by
  have h1 := MeasureTheory.integral_mono (q9_int R φ hφ h) (q9_boxint (-R) R (-R) R M) (by
    intro z
    by_cases hz : z ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R
    · rw [Set.indicator_of_mem hz]; exact hM z
    · rw [Set.indicator_of_notMem hz, h z fun h2 => hz ⟨abs_le.mp h2.1, abs_le.mp h2.2⟩])
  rw [q9_box _ _ _ _ _ (by linarith) (by linarith)] at h1
  linarith

theorem q9_lower (a b c d v : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (φ : ℝ × ℝ → ℝ)
    (hφ : MeasureTheory.Integrable φ) (h0 : ∀ z, 0 ≤ φ z)
    (h : ∀ z : ℝ × ℝ, a ≤ z.1 → z.1 ≤ b → c ≤ z.2 → z.2 ≤ d → v ≤ φ z) :
    (b - a) * (d - c) * v ≤ ∫ z, φ z := by
  rw [← q9_box a b c d v hab hcd]
  refine MeasureTheory.integral_mono (q9_boxint a b c d v) hφ ?_
  intro z
  by_cases hz : z ∈ Set.Icc a b ×ˢ Set.Icc c d
  · rw [Set.indicator_of_mem hz]; exact h z hz.1.1 hz.1.2 hz.2.1 hz.2.2
  · rw [Set.indicator_of_notMem hz]; exact h0 z

/-! The kernel -/

theorem q9_euc_cont : Continuous eucNorm := by
  unfold eucNorm; fun_prop

theorem q9_euc_lt (r : ℝ) (hr : 0 < r) (z : ℝ × ℝ) (h1 : |z.1| ≤ r / 2) (h2 : |z.2| ≤ r / 2) :
    eucNorm z < r := by
  have h4 := sq_le_sq' (by linarith [abs_nonneg z.1]) h1
  have h5 := sq_le_sq' (by linarith [abs_nonneg z.2]) h2
  rw [sq_abs] at h4 h5
  exact (Real.sqrt_lt' hr).mpr (by nlinarith)

theorem q9_eta_out (η : ℝ → ℝ) (h2 : ∀ r : ℝ, 2 ≤ |r| → η r = 0) (ε : ℝ) (hε : 0 < ε)
    (z : ℝ × ℝ) (hz : ¬(|z.1| ≤ 2 * ε ∧ |z.2| ≤ 2 * ε)) : η (eucNorm z / ε) = 0 := by
  apply h2
  refine le_trans ?_ (le_abs_self _)
  rw [le_div_iff₀ hε]
  by_contra h
  push Not at h
  exact hz ⟨(q9_abs_fst z).trans h.le, (q9_abs_snd z).trans h.le⟩

theorem q9_eta_in (η : ℝ → ℝ) (h1 : ∀ r : ℝ, |r| < 1 → η r = 1) (ε : ℝ) (hε : 0 < ε)
    (z : ℝ × ℝ) (hz1 : |z.1| ≤ ε / 2) (hz2 : |z.2| ≤ ε / 2) : η (eucNorm z / ε) = 1 := by
  apply h1
  have h3 : 0 ≤ eucNorm z := Real.sqrt_nonneg _
  rw [abs_of_nonneg (by positivity), div_lt_one hε]
  exact q9_euc_lt ε hε z hz1 hz2

theorem q9_C (η : ℝ → ℝ) (hc : Continuous η) (h0 : ∀ r : ℝ, 0 ≤ η r ∧ η r ≤ 1)
    (h1 : ∀ r : ℝ, |r| < 1 → η r = 1) (h2 : ∀ r : ℝ, 2 ≤ |r| → η r = 0) :
    1 ≤ (∫ z : ℝ × ℝ, η (eucNorm z)) ∧ (∫ z : ℝ × ℝ, η (eucNorm z)) ≤ 16 := by
  have hcc : Continuous fun z : ℝ × ℝ => η (eucNorm z) := hc.comp q9_euc_cont
  have ho : ∀ z : ℝ × ℝ, ¬(|z.1| ≤ 2 ∧ |z.2| ≤ 2) → η (eucNorm z) = 0 := by
    intro z hz
    have := q9_eta_out η h2 1 one_pos z (by simpa using hz)
    simpa using this
  constructor
  · have h := q9_lower (-(1 / 2)) (1 / 2) (-(1 / 2)) (1 / 2) 1 (by norm_num) (by norm_num) _
      (q9_int 2 _ hcc ho) (fun z => (h0 _).1) (by
        intro z a1 a2 a3 a4
        have := q9_eta_in η h1 1 one_pos z (abs_le.mpr ⟨a1, a2⟩) (abs_le.mpr ⟨a3, a4⟩)
        rw [div_one] at this
        exact this.ge)
    linarith
  · have h := q9_upper 2 1 (by norm_num) _ hcc (fun z => (h0 _).2) ho
    linarith

/-! Differentiation of the mollification -/

theorem q9_int_D (κ : ℝ × ℝ → ℝ) (hκ : MeasureTheory.Integrable κ) (x : ℝ) :
    HasDerivAt (fun t => ∫ z : ℝ × ℝ, q9F ((t, 0) - z) * κ z)
      (∫ z : ℝ × ℝ, q9D ((x, 0) - z) * κ z) x := by
  have hb : ∀ p : ℝ × ℝ, ‖q9F p‖ ≤ 1 := by
    intro p
    have h0 : 0 ≤ q9F p := (q9G_nonneg 0 p).trans (le_ciSup (q9G_bdd p) 0)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact ciSup_le fun k => q9G_le k p
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
    (F := fun (t : ℝ) (z : ℝ × ℝ) => q9F ((t, 0) - z) * κ z)
    (F' := fun (t : ℝ) (z : ℝ × ℝ) => q9D ((t, 0) - z) * κ z)
    (bound := fun z => ‖κ z‖) Filter.univ_mem ?_ ?_ ?_ ?_ hκ.norm ?_).2
  · refine Filter.Eventually.of_forall fun t => ?_
    exact (q9F_cont.comp (by fun_prop)).aestronglyMeasurable.mul hκ.aestronglyMeasurable
  · exact hκ.bdd_mul (q9F_cont.comp (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hb _)
  · exact (q9D_meas.comp (by fun_prop)).aestronglyMeasurable.mul hκ.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z t _ => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (q9D_abs _)
  · refine Filter.Eventually.of_forall fun z t _ => ?_
    have h := (q9D_has (0 - z.2) (t - z.1)).comp_sub_const t z.1
    exact h.mul_const (κ z)

theorem q9_swap (κ : ℝ × ℝ → ℝ) (hκ : MeasureTheory.Integrable κ) (m : ℕ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), (∫ z : ℝ × ℝ, q9D ((x, 0) - z) * κ z) * Real.cos (2 ^ m * x) =
      ∫ z : ℝ × ℝ, 1 / 4 * (q9A m (0 - z.2) * 2 ^ m) * (Real.pi * Real.cos (2 ^ m * z.1)) * κ z := by
  have h1 : ∀ x : ℝ, (∫ z : ℝ × ℝ, q9D ((x, 0) - z) * κ z) * Real.cos (2 ^ m * x) =
      ∫ z : ℝ × ℝ, q9D ((x, 0) - z) * κ z * Real.cos (2 ^ m * x) :=
    fun x => (MeasureTheory.integral_mul_const _ _).symm
  simp only [h1]
  rw [MeasureTheory.intervalIntegral_integral_swap]
  · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    show (∫ x in (0 : ℝ)..(2 * Real.pi), q9D (x - z.1, 0 - z.2) * κ z * Real.cos (2 ^ m * x)) =
      1 / 4 * (q9A m (0 - z.2) * 2 ^ m) * (Real.pi * Real.cos (2 ^ m * z.1)) * κ z
    rw [← q9_J m z.1 (0 - z.2), ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  · have h2 : MeasureTheory.Integrable (fun _ : ℝ => (1 : ℝ))
        (MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi))) :=
      MeasureTheory.integrableOn_const (by simp [Set.uIoc])
    have h3 := (h2.mul_prod hκ).norm
    refine h3.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have h4 := (h2.mul_prod hκ).aestronglyMeasurable
      have h5 : Measurable fun p : ℝ × (ℝ × ℝ) => q9D ((p.1, 0) - p.2) * Real.cos (2 ^ m * p.1) :=
        (q9D_meas.comp (by fun_prop)).mul (by fun_prop)
      refine (h5.aestronglyMeasurable.mul h4).congr (Filter.Eventually.of_forall fun p => ?_)
      simp only [Pi.mul_apply, Function.uncurry]
      ring
    · simp only [Function.uncurry, one_mul]
      rw [norm_mul, norm_mul, mul_assoc]
      have a1 : ‖q9D ((p.1, 0) - p.2)‖ ≤ 1 := q9D_abs _
      have a2 : ‖Real.cos (2 ^ m * p.1)‖ ≤ 1 := Real.abs_cos_le_one _
      exact (mul_le_of_le_one_left (by positivity) a1).trans
        (mul_le_of_le_one_right (norm_nonneg _) a2)

/-- Uniform bound and uniform lower bound of a Fourier coefficient. -/
theorem q9_key (ε : ℝ) (hε : 0 < ε) (κ : ℝ × ℝ → ℝ) (hc : Continuous κ)
    (k0 : ∀ z, 0 ≤ κ z) (k1 : ∀ z, κ z ≤ 1 / ε ^ 2)
    (k2 : ∀ z : ℝ × ℝ, ¬(|z.1| ≤ 2 * ε ∧ |z.2| ≤ 2 * ε) → κ z = 0)
    (k3 : ∀ z : ℝ × ℝ, |z.1| ≤ ε / 2 → |z.2| ≤ ε / 2 → 1 / (16 * ε ^ 2) ≤ κ z) :
    (∀ x, |deriv (fun t => ∫ z : ℝ × ℝ, q9F ((t, 0) - z) * κ z) x| ≤ 16) ∧
    (ε ≤ 1 / 2 → ∃ m : ℕ, 1 / 51200 ≤ ∫ x in (0 : ℝ)..(2 * Real.pi),
      deriv (fun t => ∫ z : ℝ × ℝ, q9F ((t, 0) - z) * κ z) x * Real.cos (2 ^ m * x)) := by
  have hκ := q9_int (2 * ε) κ hc k2
  have hd : ∀ x, deriv (fun t => ∫ z : ℝ × ℝ, q9F ((t, 0) - z) * κ z) x =
      ∫ z : ℝ × ℝ, q9D ((x, 0) - z) * κ z := fun x => (q9_int_D κ hκ x).deriv
  simp only [hd]
  constructor
  · intro x
    have h1 : ‖∫ z : ℝ × ℝ, q9D ((x, 0) - z) * κ z‖ ≤ ∫ z, κ z := by
      refine MeasureTheory.norm_integral_le_of_norm_le hκ (Filter.Eventually.of_forall fun z => ?_)
      rw [norm_mul, Real.norm_of_nonneg (k0 z)]
      exact mul_le_of_le_one_left (k0 z) (q9D_abs _)
    have h2 := q9_upper (2 * ε) (1 / ε ^ 2) (by linarith) κ hc k1 k2
    have h3 : 4 * (2 * ε) ^ 2 * (1 / ε ^ 2) = 16 := by field_simp; norm_num
    rw [h3] at h2
    exact h1.trans h2
  · intro hε2
    have hx : 1 ≤ 1 / (2 * ε) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
    rw [le_div_iff₀ (by linarith)] at hm1
    rw [div_lt_iff₀ (by linarith), pow_succ] at hm2
    refine ⟨m, ?_⟩
    rw [q9_swap κ hκ m]
    have hp := q9_pow m
    have hP : (0 : ℝ) < 2 ^ m := by positivity
    have hh : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
    generalize hH : (1 / 2 : ℝ) ^ m = H at hp hh
    have hH1 : 2 * ε ≤ H := by
      have := mul_le_mul_of_nonneg_right hm1 hh.le
      nlinarith
    have hH2 : H < 4 * ε := by
      have := mul_lt_mul_of_pos_right hm2 hh
      nlinarith
    have hcos : ∀ z : ℝ × ℝ, |z.1| ≤ 2 * ε → 1 / 2 ≤ Real.cos (2 ^ m * z.1) := by
      intro z hz
      have h1 : |2 ^ m * z.1| ≤ 1 := by
        rw [abs_mul, abs_of_pos hP]
        exact (mul_le_mul_of_nonneg_left hz hP.le).trans hm1
      have h2 : (2 ^ m * z.1) ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1
      linarith [Real.one_sub_sq_div_two_le_cos (x := 2 ^ m * z.1)]
    have hAc : Continuous (q9A m) := by unfold q9A; fun_prop
    have hpi := Real.pi_gt_three
    have hL := q9_lower (-(ε / 2)) (ε / 2) (-(7 * H / 64)) (-(5 * H / 64))
      (1 / 200 * (1 / (16 * ε ^ 2))) (by linarith) (by linarith)
      (fun z : ℝ × ℝ => 1 / 4 * (q9A m (0 - z.2) * 2 ^ m) * (Real.pi * Real.cos (2 ^ m * z.1)) * κ z)
      (q9_int (2 * ε) _ (by fun_prop) (by
        intro z hz
        simp only [k2 z hz, mul_zero])) (by
        intro z
        show 0 ≤ 1 / 4 * (q9A m (0 - z.2) * 2 ^ m) * (Real.pi * Real.cos (2 ^ m * z.1)) * κ z
        by_cases hz : |z.1| ≤ 2 * ε ∧ |z.2| ≤ 2 * ε
        · have h1 := hcos z hz.1
          have h2 := q9A_nonneg m (0 - z.2)
          have h3 := k0 z
          have h4 : 0 ≤ Real.cos (2 ^ m * z.1) := by linarith
          positivity
        · rw [k2 z hz, mul_zero]) (by
        intro z a1 a2 a3 a4
        have b1 : |z.1| ≤ ε / 2 := abs_le.mpr ⟨a1, a2⟩
        have b2 : |z.2| ≤ ε / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have h1 := hcos z (by linarith)
        have h3 := k3 z b1 b2
        have h4 : H / 64 ≤ q9A m (0 - z.2) := by
          unfold q9A
          rw [hH]
          refine le_trans ?_ (le_max_right _ _)
          have : |0 - z.2 - 3 * H / 32| ≤ H / 64 := abs_le.mpr ⟨by linarith, by linarith⟩
          linarith
        have h5 : 1 / 64 ≤ q9A m (0 - z.2) * 2 ^ m := by
          have := mul_le_mul_of_nonneg_right h4 hP.le
          nlinarith
        have h6 : 3 / 2 ≤ Real.pi * Real.cos (2 ^ m * z.1) := by nlinarith
        refine mul_le_mul ?_ h3 (by positivity) (by positivity)
        nlinarith)
    refine le_trans ?_ hL
    have e1 : (ε / 2 - -(ε / 2)) * (-(5 * H / 64) - -(7 * H / 64)) *
        (1 / 200 * (1 / (16 * ε ^ 2))) = H / (102400 * ε) := by
      field_simp; ring
    rw [e1, le_div_iff₀ (by positivity)]
    linarith

theorem q9_moll (η : ℝ → ℝ) (hc : Continuous η) (h0 : ∀ r : ℝ, 0 ≤ η r ∧ η r ≤ 1)
    (h1 : ∀ r : ℝ, |r| < 1 → η r = 1) (h2 : ∀ r : ℝ, 2 ≤ |r| → η r = 0) (ε : ℝ) (hε : 0 < ε) :
    (∀ x, |deriv (fun t => mollify η q9F ε (t, 0)) x| ≤ 16) ∧
    (ε ≤ 1 / 2 → ∃ m : ℕ, 1 / 51200 ≤ ∫ x in (0 : ℝ)..(2 * Real.pi),
      deriv (fun t => mollify η q9F ε (t, 0)) x * Real.cos (2 ^ m * x)) := by
  obtain ⟨c1, c2⟩ := q9_C η hc h0 h1 h2
  show (∀ x, |deriv (fun t => ∫ z : ℝ × ℝ, q9F ((t, 0) - z) *
      (η (eucNorm z / ε) / ((∫ z : ℝ × ℝ, η (eucNorm z)) * ε ^ 2))) x| ≤ 16) ∧
    (ε ≤ 1 / 2 → ∃ m : ℕ, 1 / 51200 ≤ ∫ x in (0 : ℝ)..(2 * Real.pi),
      deriv (fun t => ∫ z : ℝ × ℝ, q9F ((t, 0) - z) *
      (η (eucNorm z / ε) / ((∫ z : ℝ × ℝ, η (eucNorm z)) * ε ^ 2))) x * Real.cos (2 ^ m * x))
  generalize (∫ z : ℝ × ℝ, η (eucNorm z)) = C at c1 c2
  have hC : 0 < C := by linarith
  have he : 0 < ε ^ 2 := by positivity
  refine q9_key ε hε (fun z => η (eucNorm z / ε) / (C * ε ^ 2)) ?_ ?_ ?_ ?_ ?_
  · exact (hc.comp (q9_euc_cont.div_const ε)).div_const _
  · exact fun z => div_nonneg (h0 _).1 (by positivity)
  · exact fun z => div_le_div₀ zero_le_one (h0 _).2 he (by nlinarith)
  · intro z hz
    show η (eucNorm z / ε) / (C * ε ^ 2) = 0
    rw [q9_eta_out η h2 ε hε z hz, zero_div]
  · intro z a1 a2
    show 1 / (16 * ε ^ 2) ≤ η (eucNorm z / ε) / (C * ε ^ 2)
    rw [q9_eta_in η h1 ε hε z a1 a2]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

theorem q9_final (η : ℝ → ℝ) (hc : Continuous η) (h0 : ∀ r : ℝ, 0 ≤ η r ∧ η r ≤ 1)
    (h1 : ∀ r : ℝ, |r| < 1 → η r = 1) (h2 : ∀ r : ℝ, 2 ≤ |r| → η r = 0) (ε : ℕ → ℝ)
    (hε : ∀ j, 0 < ε j) (hlim : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hae : ∀ᵐ x : ℝ ∂MeasureTheory.volume,
      Filter.Tendsto (fun j => deriv (fun t => mollify η q9F (ε j) (t, 0)) x)
        Filter.atTop (nhds (deriv (fun t => q9F (t, 0)) x))) : False := by
  have hz : ∀ x : ℝ, deriv (fun t => q9F (t, 0)) x = 0 := by
    intro x
    simp only [q9F_axis, deriv_const]
  simp only [hz] at hae
  have hK := fun j => q9_moll η hc h0 h1 h2 (ε j) (hε j)
  have hex : ∀ j, ∃ m : ℕ, ε j ≤ 1 / 2 → 1 / 51200 ≤ ∫ x in (0 : ℝ)..(2 * Real.pi),
      deriv (fun t => mollify η q9F (ε j) (t, 0)) x * Real.cos (2 ^ m * x) := by
    intro j
    by_cases h : ε j ≤ 1 / 2
    · obtain ⟨m, hm⟩ := (hK j).2 h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose m hm using hex
  have hT : Filter.Tendsto (fun j => ∫ x in (0 : ℝ)..(2 * Real.pi),
      deriv (fun t => mollify η q9F (ε j) (t, 0)) x * Real.cos (2 ^ (m j) * x)) Filter.atTop
      (nhds (∫ _x in (0 : ℝ)..(2 * Real.pi), (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 16)
      ?_ ?_ intervalIntegrable_const ?_
    · refine Filter.Eventually.of_forall fun j => ?_
      exact ((measurable_deriv _).mul (by fun_prop)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun j => Filter.Eventually.of_forall fun x _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans ((hK j).1 x)
    · filter_upwards [hae] with x hx _
      refine squeeze_zero_norm (fun j => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp hx)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  rw [intervalIntegral.integral_zero] at hT
  have e1 := hT.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 51200))
  have e2 := hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨j, h3, h4⟩ := (e1.and e2).exists
  exact absurd (hm j h4.le) (not_le.mpr h3)

end Mo492309Corrected

open OMA.S_mo_492309 Mo492309Corrected MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_492309.main := by
  refine ⟨q9F, q9F_lip, q9F_axis, ?_⟩
  intro η hη ε hε hlim hae
  exact q9_final η hη.1.continuous hη.2.1 hη.2.2.1 hη.2.2.2.1 ε hε hlim hae
