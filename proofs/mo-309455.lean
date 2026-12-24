import OMAStatements.S_mo_309455

import Mathlib

/-!
# MathOverflow 309455 without atoms: a doubling ultrametric on the Cantor space with infinite log-energy

X = ℕ → Bool with d(x, y) = exp(−2ⁿ), where n is the first index at which x and y differ (and d(x, x) = 0), and μ
the product of fair coins.
- d is an ultrametric and induces the product topology, so X is compact, not discrete, and the Borel σ-algebra is
  the product σ-algebra.
- Every ball of positive radius is a cylinder of some length n, of measure 2⁻ⁿ; hence balls have positive finite
  measure and points have measure 0.
- Doubling with C = 2: since exp(−2ⁿ) ≥ 2·exp(−2ⁿ⁺¹), doubling the radius shortens the cylinder by at most one
  coordinate.
- U = univ. For every x and N the set of y that first differ from x at index N+1 contains a cylinder of measure
  2^−(N+2), on which log² d = 4^(N+1); so the inner integral is at least 2^N for every N, that is ⊤, and the outer
  integral over a probability measure is ⊤.
-/

namespace Mo309455Corrected
open OMA.S_mo_309455

/-- The scale `g n = exp (-2 ^ n)`. -/
noncomputable def p277g (n : ℕ) : ℝ := Real.exp (-(2 : ℝ) ^ n)

theorem p277g_pos (n : ℕ) : 0 < p277g n := Real.exp_pos _

theorem p277g_anti {m n : ℕ} (h : m ≤ n) : p277g n ≤ p277g m := by
  unfold p277g
  apply Real.exp_le_exp.mpr
  have h1 : (2 : ℝ) ^ m ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) h
  linarith

theorem p277g_lt {m n : ℕ} (h : p277g n < p277g m) : m < n := by
  by_contra hc
  exact absurd (p277g_anti (not_lt.mp hc)) (not_le.mpr h)

theorem p277g_half (n : ℕ) : 2 * p277g (n + 1) ≤ p277g n := by
  unfold p277g
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have h2 : -(2 : ℝ) ^ (n + 1) = -(2 : ℝ) ^ n + -(2 : ℝ) ^ n := by rw [pow_succ]; ring
  rw [h2, Real.exp_add]
  have h3 : Real.exp (-(2 : ℝ) ^ n) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have h4 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    have h6 := Real.add_one_le_exp (1 : ℝ)
    exact inv_anti₀ (by norm_num) (by linarith)
  have h5 := Real.exp_pos (-(2 : ℝ) ^ n)
  nlinarith

theorem p277g_small {r : ℝ} (hr : 0 < r) : ∃ n : ℕ, p277g n < r := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
  refine ⟨n, ?_⟩
  unfold p277g
  have h1 : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (2 : ℝ) ^ n + 1 ≤ Real.exp ((2 : ℝ) ^ n) := Real.add_one_le_exp _
  have h3 : r⁻¹ < Real.exp ((2 : ℝ) ^ n) := by
    rw [one_div] at hn
    linarith
  have h4 : 0 < Real.exp ((2 : ℝ) ^ n) := Real.exp_pos _
  rw [Real.exp_neg]
  exact (inv_lt_comm₀ h4 hr).mpr h3

open Classical in
/-- The ultrametric `d x y = exp (-2 ^ firstDiff x y)` on the Cantor space. -/
noncomputable def p277d (x y : ℕ → Bool) : ℝ :=
  if x = y then 0 else p277g (PiNat.firstDiff x y)

theorem p277d_self (x : ℕ → Bool) : p277d x x = 0 := by
  unfold p277d
  exact if_pos rfl

theorem p277d_ne {x y : ℕ → Bool} (h : x ≠ y) : p277d x y = p277g (PiNat.firstDiff x y) := by
  unfold p277d
  exact if_neg h

theorem p277d_comm (x y : ℕ → Bool) : p277d x y = p277d y x := by
  by_cases h : x = y
  · rw [h]
  · rw [p277d_ne h, p277d_ne (Ne.symm h), PiNat.firstDiff_comm]

theorem p277d_nonneg (x y : ℕ → Bool) : 0 ≤ p277d x y := by
  by_cases h : x = y
  · rw [h, p277d_self]
  · rw [p277d_ne h]
    exact (p277g_pos _).le

theorem p277d_eq_zero (x y : ℕ → Bool) (h : p277d x y = 0) : x = y := by
  by_contra hne
  rw [p277d_ne hne] at h
  exact absurd h (p277g_pos _).ne'

theorem p277d_triangle (x y z : ℕ → Bool) : p277d x z ≤ p277d x y + p277d y z := by
  by_cases hxz : x = z
  · rw [hxz, p277d_self]
    exact add_nonneg (p277d_nonneg _ _) (p277d_nonneg _ _)
  by_cases hxy : x = y
  · rw [hxy, p277d_self, zero_add]
  by_cases hyz : y = z
  · rw [hyz, p277d_self, add_zero]
  rw [p277d_ne hxz, p277d_ne hxy, p277d_ne hyz]
  have h := PiNat.min_firstDiff_le x y z hxz
  have h1 := p277g_pos (PiNat.firstDiff x y)
  have h2 := p277g_pos (PiNat.firstDiff y z)
  rcases min_le_iff.mp h with h' | h'
  · have h3 := p277g_anti h'
    linarith
  · have h3 := p277g_anti h'
    linarith

/-- Open balls of positive radius are cylinders; the length is the least `n` with `g n < r`. -/
theorem p277_ball (x : ℕ → Bool) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, (∀ y, p277d x y < r ↔ y ∈ PiNat.cylinder x n) ∧ p277g n < r ∧
      ∀ m < n, r ≤ p277g m := by
  classical
  have hex := p277g_small hr
  refine ⟨Nat.find hex, fun y => ?_, Nat.find_spec hex,
    fun m hm => not_lt.mp (Nat.find_min hex hm)⟩
  by_cases hxy : x = y
  · rw [← hxy, p277d_self]
    exact ⟨fun _ => PiNat.self_mem_cylinder _ _, fun _ => hr⟩
  · rw [p277d_ne hxy, PiNat.mem_cylinder_iff_le_firstDiff (Ne.symm hxy),
      PiNat.firstDiff_comm y x]
    constructor
    · intro h
      exact Nat.find_min' hex h
    · intro h
      exact lt_of_le_of_lt (p277g_anti h) (Nat.find_spec hex)

theorem p277_isOpen (s : Set (ℕ → Bool)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, p277d x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    obtain ⟨v, ⟨y, n, rfl⟩, h'x, h's⟩ :
        ∃ v ∈ { s | ∃ (x : ℕ → Bool) (n : ℕ), s = PiNat.cylinder x n }, x ∈ v ∧ v ⊆ s :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open hx hs
    rw [← PiNat.mem_cylinder_iff_eq.1 h'x] at h's
    refine ⟨p277g n, p277g_pos n, fun z hz => h's ?_⟩
    by_cases hxz : x = z
    · rw [← hxz]
      exact PiNat.self_mem_cylinder _ _
    · rw [p277d_ne hxz] at hz
      rw [PiNat.mem_cylinder_iff_le_firstDiff (Ne.symm hxz), PiNat.firstDiff_comm]
      exact (p277g_lt hz).le
  · intro h
    refine (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).isOpen_iff.2 fun x hx => ?_
    rcases h x hx with ⟨ε, εpos, hε⟩
    obtain ⟨n, hn, -⟩ := p277_ball x εpos
    exact ⟨PiNat.cylinder x n, ⟨x, n, rfl⟩, PiNat.self_mem_cylinder x n,
      fun y hy => hε y ((hn y).2 hy)⟩

/-- The metric space structure on `ℕ → Bool` with distance `p277d`; its topology is
definitionally the product topology. -/
noncomputable abbrev p277M : MetricSpace (ℕ → Bool) :=
  MetricSpace.ofDistTopology p277d p277d_self p277d_comm p277d_triangle p277_isOpen
    p277d_eq_zero

theorem p277_ball_eq (x : ℕ → Bool) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, @Metric.ball (ℕ → Bool) p277M.toPseudoMetricSpace x r = PiNat.cylinder x n ∧
      p277g n < r ∧ ∀ m < n, r ≤ p277g m := by
  obtain ⟨n, h1, h2, h3⟩ := p277_ball x hr
  refine ⟨n, ?_, h2, h3⟩
  ext y
  rw [← h1 y, p277d_comm]
  exact Iff.rfl

/-- The fair coin product measure. -/
noncomputable def p277mu : MeasureTheory.Measure (ℕ → Bool) :=
  MeasureTheory.Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)

theorem p277mu_cyl (x : ℕ → Bool) (n : ℕ) :
    p277mu (PiNat.cylinder x n) = (2⁻¹ : ENNReal) ^ n := by
  rw [PiNat.cylinder_eq_pi, p277mu,
    MeasureTheory.Measure.infinitePi_pi _ (fun i _ => MeasurableSet.singleton _)]
  simp only [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    PMF.uniformOfFintype_apply, Fintype.card_bool, Finset.prod_const, Finset.card_range,
    Nat.cast_ofNat]

theorem p277mu_singleton (x : ℕ → Bool) : p277mu {x} = 0 := by
  have h : ∀ n : ℕ, p277mu {x} ≤ (2⁻¹ : ENNReal) ^ n := fun n => by
    rw [← p277mu_cyl x n]
    exact MeasureTheory.measure_mono
      (Set.singleton_subset_iff.mpr (PiNat.self_mem_cylinder x n))
  have ht : Filter.Tendsto (fun n : ℕ => (2⁻¹ : ENNReal) ^ n) Filter.atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two)
  exact le_antisymm (ge_of_tendsto' ht h) zero_le

theorem p277_not_discrete : ¬ DiscreteTopology (ℕ → Bool) := fun h => by
  have h1 := h
  have h2 : Finite (ℕ → Bool) := finite_of_compact_of_discrete
  exact not_finite (ℕ → Bool)

theorem p277_inner (x : ℕ → Bool) :
    ∫⁻ y, ENNReal.ofReal (Real.log (p277d x y) ^ 2) ∂p277mu = ⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  obtain ⟨N, hN⟩ := exists_nat_ge (r : ℝ)
  have hS : MeasurableSet
      (PiNat.cylinder (Function.update x (N + 1) (!(x (N + 1)))) (N + 2)) :=
    (PiNat.isOpen_cylinder _ _ _).measurableSet
  have hval : ∀ y ∈ PiNat.cylinder (Function.update x (N + 1) (!(x (N + 1)))) (N + 2),
      Real.log (p277d x y) ^ 2 = ((2 : ℝ) ^ (N + 1)) ^ 2 := by
    intro y hy
    have hy1 : y (N + 1) ≠ x (N + 1) := by
      rw [hy (N + 1) (by omega), Function.update_self]
      cases x (N + 1) <;> decide
    have hne : x ≠ y := fun h => hy1 (by rw [h])
    have hfd : PiNat.firstDiff x y = N + 1 := by
      apply le_antisymm
      · by_contra hc
        exact hy1 (PiNat.apply_eq_of_lt_firstDiff (not_le.mp hc)).symm
      · rw [PiNat.firstDiff_comm, ← PiNat.mem_cylinder_iff_le_firstDiff (Ne.symm hne)]
        intro i hi
        rw [hy i (by omega), Function.update_of_ne (by omega)]
    rw [p277d_ne hne, hfd, p277g, Real.log_exp]
    ring
  have e1 : (2⁻¹ : ENNReal) ^ (N + 2) = ENNReal.ofReal ((2⁻¹ : ℝ) ^ (N + 2)) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  have e2 : ((2 : ℝ) ^ (N + 1)) ^ 2 * (2⁻¹ : ℝ) ^ (N + 2) = 2 ^ N := by
    have e4 : ((2 : ℝ) ^ (N + 1)) ^ 2 = 2 ^ N * 2 ^ (N + 2) := by ring
    have e5 : (2 : ℝ) ^ (N + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [inv_pow, e4, mul_assoc, mul_inv_cancel₀ e5, mul_one]
  have e3 : (N : ℝ) < 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self
  calc (r : ENNReal)
      ≤ ENNReal.ofReal (((2 : ℝ) ^ (N + 1)) ^ 2) * (2⁻¹ : ENNReal) ^ (N + 2) := by
        rw [e1, ← ENNReal.ofReal_mul (by positivity), e2, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = ∫⁻ y, (PiNat.cylinder (Function.update x (N + 1) (!(x (N + 1)))) (N + 2)).indicator
          (fun _ => ENNReal.ofReal (((2 : ℝ) ^ (N + 1)) ^ 2)) y ∂p277mu := by
        rw [MeasureTheory.lintegral_indicator_const hS, p277mu_cyl]
    _ ≤ ∫⁻ y, ENNReal.ofReal (Real.log (p277d x y) ^ 2) ∂p277mu := by
        refine MeasureTheory.lintegral_mono (fun y => ?_)
        by_cases hy : y ∈ PiNat.cylinder (Function.update x (N + 1) (!(x (N + 1)))) (N + 2)
        · rw [Set.indicator_of_mem hy, hval y hy]
        · rw [Set.indicator_of_notMem hy]
          exact zero_le

theorem p277_outer :
    ∫⁻ x in Set.univ, ∫⁻ y in Set.univ, ENNReal.ofReal (Real.log (p277d x y) ^ 2)
      ∂p277mu ∂p277mu = ⊤ := by
  have hu : p277mu Set.univ = 1 := by
    unfold p277mu
    exact MeasureTheory.measure_univ
  simp only [MeasureTheory.Measure.restrict_univ, p277_inner, MeasureTheory.lintegral_const,
    hu, mul_one]

end Mo309455Corrected

open OMA.S_mo_309455 Mo309455Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_309455.main := by
  refine ⟨ℕ → Bool, p277M, MeasurableSpace.pi,
    (show @BorelSpace (ℕ → Bool) Pi.topologicalSpace MeasurableSpace.pi from Pi.borelSpace),
    p277mu, p277mu_singleton, p277_not_discrete, ?_, ⟨2, ?_⟩, Set.univ, ?_, p277_outer⟩
  · intro x r hr
    obtain ⟨n, hb, -, -⟩ := p277_ball_eq x hr
    rw [hb, p277mu_cyl]
    exact ⟨ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) n,
      ENNReal.pow_lt_top (ENNReal.inv_lt_top.mpr (zero_lt_one.trans ENNReal.one_lt_two))⟩
  · intro x r
    rw [ENNReal.coe_ofNat]
    rcases le_or_gt r 0 with hr | hr
    · rw [(@Metric.ball_eq_empty (ℕ → Bool) p277M.toPseudoMetricSpace x (2 * r)).mpr
        (by linarith), MeasureTheory.measure_empty]
      exact zero_le
    · obtain ⟨n, hb, -, hn2⟩ := p277_ball_eq x hr
      obtain ⟨n', hb', hn1', -⟩ := p277_ball_eq x (show 0 < 2 * r by linarith)
      rw [hb, hb', p277mu_cyl, p277mu_cyl]
      have hle : n ≤ n' + 1 := by
        by_contra hc
        have h1 := hn2 (n' + 1) (by omega)
        have h2 := p277g_half n'
        linarith
      calc (2⁻¹ : ENNReal) ^ n' = 2 * 2⁻¹ ^ (n' + 1) := by
            rw [pow_succ, mul_comm, mul_assoc,
              ENNReal.inv_mul_cancel (zero_lt_one.trans ENNReal.one_lt_two).ne'
                ENNReal.ofNat_ne_top, mul_one]
        _ ≤ 2 * 2⁻¹ ^ n := by
            gcongr 2 * ?_
            exact pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.mpr ENNReal.one_lt_two.le) hle
  · rw [closure_univ]
    exact (isCompact_univ : @IsCompact (ℕ → Bool) Pi.topologicalSpace Set.univ)
