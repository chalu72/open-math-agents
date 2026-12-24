import OMAStatements.S_mo_328482

import Mathlib

/-!
# MathOverflow 328482 in the locally Lipschitz reading: the argmin map need not be locally Lipschitz

On the real line let F(x, y) = sqrt(x² + y²) − x + x² + y². F is convex and F ≥ x² + y², so it is supercoercive;
it is strictly convex in x, so every y has a unique minimiser G(y), and G(0) = 0. A finite convex function on a
finite-dimensional space is locally Lipschitz, which covers F and the minimum-value map (convex as a partial minimum
of a jointly convex function). G is not Lipschitz near 0: if |G(y)| ≤ K|y| for small y, then for y = t³ one has
y ≤ (2K + 1)·F(G(y), y) ≤ (2K + 1)·F(t², t³) ≤ (2K + 1)(3t⁴/2 + t⁶), which fails for small t. The example is
transported to the one-dimensional Hilbert space `EuclideanSpace ℝ PUnit` in the universe of the statement.
-/

namespace Mo328482Changed
open OMA.S_mo_328482

-- Counterexample on the real line: F(x, y) = sqrt(x^2 + y^2) - x + x^2 + y^2.
noncomputable def p262_F (x y : ℝ) : ℝ := Real.sqrt (x ^ 2 + y ^ 2) - x + x ^ 2 + y ^ 2

theorem p262_abs_le_sqrt (x y : ℝ) : |x| ≤ Real.sqrt (x ^ 2 + y ^ 2) :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg y])

theorem p262_F_ge (x y : ℝ) : x ^ 2 + y ^ 2 ≤ p262_F x y := by
  have h := le_trans (le_abs_self x) (p262_abs_le_sqrt x y)
  unfold p262_F
  linarith

-- Cauchy-Schwarz in the plane, in the form needed for the convexity of the Euclidean norm.
theorem p262_cs (x1 y1 x2 y2 s1 s2 a b : ℝ) (h1 : s1 ^ 2 = x1 ^ 2 + y1 ^ 2)
    (h2 : s2 ^ 2 = x2 ^ 2 + y2 ^ 2) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * x1 + b * x2) ^ 2 + (a * y1 + b * y2) ^ 2 ≤ (a * s1 + b * s2) ^ 2 := by
  have h0 : 0 ≤ s1 * s2 := mul_nonneg hs1 hs2
  have hsq : (x1 * x2 + y1 * y2) ^ 2 ≤ (s1 * s2) ^ 2 := by
    rw [mul_pow, h1, h2]
    nlinarith [sq_nonneg (x1 * y2 - x2 * y1)]
  have hk : x1 * x2 + y1 * y2 ≤ s1 * s2 := le_trans (le_abs_self _) (abs_le_of_sq_le_sq hsq h0)
  have h3 : a * b * (x1 * x2 + y1 * y2) ≤ a * b * (s1 * s2) :=
    mul_le_mul_of_nonneg_left hk (mul_nonneg ha hb)
  have e1 : a ^ 2 * s1 ^ 2 = a ^ 2 * (x1 ^ 2 + y1 ^ 2) := by rw [h1]
  have e2 : b ^ 2 * s2 ^ 2 = b ^ 2 * (x2 ^ 2 + y2 ^ 2) := by rw [h2]
  nlinarith [h3, e1, e2]

theorem p262_sqrt_convex (x1 y1 x2 y2 a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt ((a * x1 + b * x2) ^ 2 + (a * y1 + b * y2) ^ 2) ≤
      a * Real.sqrt (x1 ^ 2 + y1 ^ 2) + b * Real.sqrt (x2 ^ 2 + y2 ^ 2) := by
  rw [Real.sqrt_le_iff]
  exact ⟨add_nonneg (mul_nonneg ha (Real.sqrt_nonneg _)) (mul_nonneg hb (Real.sqrt_nonneg _)),
    p262_cs x1 y1 x2 y2 _ _ a b (Real.sq_sqrt (add_nonneg (sq_nonneg x1) (sq_nonneg y1)))
      (Real.sq_sqrt (add_nonneg (sq_nonneg x2) (sq_nonneg y2))) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) ha hb⟩

-- F is convex on the plane.
theorem p262_F_convex (x1 y1 x2 y2 a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    p262_F (a * x1 + b * x2) (a * y1 + b * y2) ≤ a * p262_F x1 y1 + b * p262_F x2 y2 := by
  have hs := p262_sqrt_convex x1 y1 x2 y2 a b ha hb
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hx := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x1 - x2))
  have hy := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (y1 - y2))
  unfold p262_F
  nlinarith [hs, hx, hy]

-- Midpoint inequality in x with the strict-convexity gain of the x^2 term.
theorem p262_mid (x x' y : ℝ) :
    p262_F ((x + x') / 2) y ≤ (p262_F x y + p262_F x' y) / 2 - (x - x') ^ 2 / 4 := by
  have hs := p262_sqrt_convex x y x' y (1 / 2) (1 / 2) (by norm_num) (by norm_num)
  have e1 : 1 / 2 * x + 1 / 2 * x' = (x + x') / 2 := by ring
  have e2 : 1 / 2 * y + 1 / 2 * y = y := by ring
  rw [e1, e2] at hs
  unfold p262_F
  nlinarith [hs]

-- For every y the function x -> F x y has a minimiser (compactness; F x y >= x^2).
theorem p262_exists_min (y : ℝ) : ∃ x0 : ℝ, ∀ x : ℝ, p262_F x0 y ≤ p262_F x y := by
  have hc : Continuous (fun x : ℝ => p262_F x y) := by
    unfold p262_F
    exact (((Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)).sub
      continuous_id).add (continuous_pow 2)).add continuous_const
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = p262_F 0 y + 1 := ⟨_, rfl⟩
  have h0 : 0 ≤ p262_F 0 y :=
    le_trans (add_nonneg (sq_nonneg (0 : ℝ)) (sq_nonneg y)) (p262_F_ge 0 y)
  have hRpos : 0 < R := by linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, by linarith⟩
  obtain ⟨x0, -, hmin⟩ :=
    (isCompact_Icc (a := -R) (b := R)).exists_isMinOn ⟨0, hmem⟩ hc.continuousOn
  refine ⟨x0, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (-R) R
  · exact isMinOn_iff.mp hmin x hx
  · have h1 : p262_F x0 y ≤ p262_F 0 y := isMinOn_iff.mp hmin 0 hmem
    have h2 := p262_F_ge x y
    have h3 : R ^ 2 < x ^ 2 := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · nlinarith [mul_pos (show 0 < -R - x by linarith) (show 0 < R - x by linarith)]
      · nlinarith [mul_pos (show 0 < x - R by linarith) (show 0 < x + R by linarith)]
    have h4 : p262_F 0 y < R ^ 2 := by
      rw [hR]
      nlinarith [mul_nonneg h0 h0]
    linarith [sq_nonneg y]

noncomputable def p262_G (y : ℝ) : ℝ := Classical.choose (p262_exists_min y)

theorem p262_G_min (y x : ℝ) : p262_F (p262_G y) y ≤ p262_F x y :=
  Classical.choose_spec (p262_exists_min y) x

theorem p262_G_unique (y x : ℝ) (h : p262_F x y ≤ p262_F (p262_G y) y) : x = p262_G y := by
  by_contra hne
  have h1 := p262_mid x (p262_G y) y
  have h2 := p262_G_min y ((x + p262_G y) / 2)
  have h3 : 0 < (x - p262_G y) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hne)))
  linarith

theorem p262_G_zero : p262_G 0 = 0 := by
  have h1 : p262_F 0 0 = 0 := by
    unfold p262_F
    rw [show ((0 : ℝ) ^ 2 + 0 ^ 2) = 0 by ring, Real.sqrt_zero]
    ring
  have h2 := p262_F_ge (p262_G 0) 0
  have h3 : p262_F 0 0 ≤ p262_F (p262_G 0) 0 := by
    rw [h1]
    nlinarith [sq_nonneg (p262_G 0)]
  exact (p262_G_unique 0 0 h3).symm

-- If |x| <= K y with y > 0 then F x y >= y / (2K + 1).
theorem p262_lower (K x y : ℝ) (hK : 0 ≤ K) (hy : 0 < y) (h1 : -(K * y) ≤ x) (h2 : x ≤ K * y) :
    y ≤ (2 * K + 1) * p262_F x y := by
  have hx2 : x ^ 2 ≤ (K * y) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ K * y - x by linarith) (show 0 ≤ K * y + x by linarith)]
  have hle : Real.sqrt (x ^ 2 + y ^ 2) ≤ (K + 1) * y := by
    rw [Real.sqrt_le_iff]
    constructor
    · exact mul_nonneg (by linarith) hy.le
    · nlinarith [mul_nonneg hK (sq_nonneg y)]
  have hge : x ≤ Real.sqrt (x ^ 2 + y ^ 2) := le_trans (le_abs_self x) (p262_abs_le_sqrt x y)
  have hsq : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))
  have h3 : y * y ≤ ((2 * K + 1) * (Real.sqrt (x ^ 2 + y ^ 2) - x)) * y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hge)
      (show 0 ≤ (2 * K + 1) * y - (Real.sqrt (x ^ 2 + y ^ 2) + x) by linarith), hsq]
  have h4 : y ≤ (2 * K + 1) * (Real.sqrt (x ^ 2 + y ^ 2) - x) := le_of_mul_le_mul_right h3 hy
  unfold p262_F
  nlinarith [mul_nonneg (show 0 ≤ 2 * K + 1 by linarith)
    (add_nonneg (sq_nonneg x) (sq_nonneg y))]

theorem p262_upper (t : ℝ) : p262_F (t ^ 2) (t ^ 3) ≤ 3 / 2 * t ^ 4 + t ^ 6 := by
  have h : Real.sqrt ((t ^ 2) ^ 2 + (t ^ 3) ^ 2) ≤ t ^ 2 + t ^ 4 / 2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [show (0 : ℝ) ≤ t ^ 8 by positivity]
  unfold p262_F
  nlinarith [h]

-- The minimiser G is not Lipschitz on any neighbourhood of 0 (test points y = t^3, x = t^2).
theorem p262_not_lip (K ε : ℝ) (hK : 0 ≤ K) (hε : 0 < ε)
    (h : ∀ y : ℝ, |y| < ε → |p262_G y| ≤ K * |y|) : False := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (min 1 (ε / 2)) (1 / (5 * (2 * K + 1))) := ⟨_, rfl⟩
  have hK1 : 0 < 5 * (2 * K + 1) := by linarith
  have ht0 : 0 < t := by
    rw [ht]
    exact lt_min (lt_min one_pos (by linarith)) (one_div_pos.mpr hK1)
  have ht1 : t ≤ 1 := by
    rw [ht]
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  have ht2 : t < ε := by
    have h' : t ≤ ε / 2 := by
      rw [ht]
      exact le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have ht3 : t * (5 * (2 * K + 1)) ≤ 1 := by
    have h' : t ≤ 1 / (5 * (2 * K + 1)) := by
      rw [ht]
      exact min_le_right _ _
    rwa [le_div_iff₀ hK1] at h'
  have ht4 : t ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (show (0 : ℝ) ≤ 1 + t by linarith)]
  have hy0 : 0 < t ^ 3 := by positivity
  have hy1 : t ^ 3 ≤ t := by
    nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr ht4)]
  have habs : |t ^ 3| = t ^ 3 := abs_of_pos hy0
  have hg := h (t ^ 3) (by rw [habs]; linarith)
  rw [habs, abs_le] at hg
  have hlow := p262_lower K (p262_G (t ^ 3)) (t ^ 3) hK hy0 hg.1 hg.2
  have hup := p262_upper t
  have hmin := p262_G_min (t ^ 3) (t ^ 2)
  have h5 : t ^ 3 ≤ (2 * K + 1) * (3 / 2 * t ^ 4 + t ^ 6) :=
    le_trans hlow (mul_le_mul_of_nonneg_left (le_trans hmin hup) (by linarith))
  have h6 : t ^ 6 ≤ t ^ 4 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ t ^ 4 by positivity) (sub_nonneg.mpr ht4)]
  have h7 : (2 * K + 1) * (3 / 2 * t ^ 4 + t ^ 6) ≤ (2 * K + 1) * (5 / 2 * t ^ 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h8 : (2 * K + 1) * (5 / 2 * t ^ 4) = 1 / 2 * ((t * (5 * (2 * K + 1))) * t ^ 3) := by ring
  have h9 : (t * (5 * (2 * K + 1))) * t ^ 3 ≤ 1 * t ^ 3 :=
    mul_le_mul_of_nonneg_right ht3 hy0.le
  linarith

-- Transfer to a real Hilbert space X with a linear isometric coordinate e : X -> R.
noncomputable def p262_f {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (e : X ≃ₗᵢ[ℝ] ℝ) (z : X × X) : ℝ := p262_F (e z.1) (e z.2)

noncomputable def p262_g {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (e : X ≃ₗᵢ[ℝ] ℝ) (y : X) : X := e.symm (p262_G (e y))

theorem p262_f_convex {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (e : X ≃ₗᵢ[ℝ] ℝ) : ConvexOn ℝ Set.univ (p262_f e) := by
  refine ⟨convex_univ, ?_⟩
  intro p _ q _ a b ha hb hab
  have h := p262_F_convex (e p.1) (e p.2) (e q.1) (e q.2) a b ha hb hab
  have e1 : e (a • p + b • q).1 = a * e p.1 + b * e q.1 := by
    simp only [Prod.fst_add, Prod.smul_fst, LinearIsometryEquiv.map_add,
      LinearIsometryEquiv.map_smul, smul_eq_mul]
  have e2 : e (a • p + b • q).2 = a * e p.2 + b * e q.2 := by
    simp only [Prod.snd_add, Prod.smul_snd, LinearIsometryEquiv.map_add,
      LinearIsometryEquiv.map_smul, smul_eq_mul]
  show p262_F (e (a • p + b • q).1) (e (a • p + b • q).2) ≤
    a • p262_F (e p.1) (e p.2) + b • p262_F (e q.1) (e q.2)
  rw [e1, e2, smul_eq_mul, smul_eq_mul]
  exact h

theorem p262_f_super {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (e : X ≃ₗᵢ[ℝ] ℝ) (C : ℝ) :
    ∃ R : ℝ, ∀ z : X × X, R ≤ ‖z‖ → C * ‖z‖ ≤ p262_f e z := by
  refine ⟨C, fun z hz => ?_⟩
  have h1 : (e z.1) ^ 2 + (e z.2) ^ 2 ≤ p262_f e z := p262_F_ge (e z.1) (e z.2)
  have n1 : ‖z.1‖ = |e z.1| := by rw [← Real.norm_eq_abs, e.norm_map]
  have n2 : ‖z.2‖ = |e z.2| := by rw [← Real.norm_eq_abs, e.norm_map]
  have h2 : ‖z‖ * ‖z‖ ≤ (e z.1) ^ 2 + (e z.2) ^ 2 := by
    rw [Prod.norm_def]
    rcases max_choice ‖z.1‖ ‖z.2‖ with hm | hm
    · rw [hm, n1, abs_mul_abs_self]
      nlinarith [sq_nonneg (e z.2)]
    · rw [hm, n2, abs_mul_abs_self]
      nlinarith [sq_nonneg (e z.1)]
  have h3 : C * ‖z‖ ≤ ‖z‖ * ‖z‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg z)
  exact le_trans h3 (le_trans h2 h1)

theorem p262_g_min {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (e : X ≃ₗᵢ[ℝ] ℝ) (y x : X) : p262_f e (p262_g e y, y) ≤ p262_f e (x, y) := by
  show p262_F (e (e.symm (p262_G (e y)))) (e y) ≤ p262_F (e x) (e y)
  rw [e.apply_symm_apply]
  exact p262_G_min _ _

theorem p262_g_unique {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (e : X ≃ₗᵢ[ℝ] ℝ) (y x : X) (h : p262_f e (x, y) ≤ p262_f e (p262_g e y, y)) :
    x = p262_g e y := by
  have h' : p262_F (e x) (e y) ≤ p262_F (e (e.symm (p262_G (e y)))) (e y) := h
  rw [e.apply_symm_apply] at h'
  have h2 := p262_G_unique _ _ h'
  show x = e.symm (p262_G (e y))
  rw [← h2, e.symm_apply_apply]

-- The minimum-value map is convex (hence locally Lipschitz in finite dimension).
theorem p262_m_convex {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (e : X ≃ₗᵢ[ℝ] ℝ) : ConvexOn ℝ Set.univ (fun y : X => p262_f e (p262_g e y, y)) := by
  refine ⟨convex_univ, ?_⟩
  intro y1 _ y2 _ a b ha hb hab
  have h1 := p262_g_min e (a • y1 + b • y2) (a • p262_g e y1 + b • p262_g e y2)
  have h2 := (p262_f_convex e).2 (Set.mem_univ (p262_g e y1, y1))
    (Set.mem_univ (p262_g e y2, y2)) ha hb hab
  exact le_trans h1 h2

theorem p262_g_not_lip {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (e : X ≃ₗᵢ[ℝ] ℝ) : ¬ LocallyLipschitz (p262_g e) := by
  intro hL
  obtain ⟨K, t, ht, hLip⟩ := hL 0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
  refine p262_not_lip (K : ℝ) ε K.coe_nonneg hε (fun y hy => ?_)
  have hn : ‖e.symm y‖ = |y| := by rw [e.symm.norm_map, Real.norm_eq_abs]
  have hY : e.symm y ∈ Metric.ball (0 : X) ε := by
    rw [mem_ball_zero_iff, hn]
    exact hy
  have h0 : (0 : X) ∈ Metric.ball (0 : X) ε := Metric.mem_ball_self hε
  have hd := hLip.dist_le_mul (e.symm y) (hball hY) 0 (hball h0)
  have hg0 : p262_g e 0 = 0 := by
    unfold p262_g
    rw [e.map_zero, p262_G_zero, e.symm.map_zero]
  have hgy : p262_g e (e.symm y) = e.symm (p262_G y) := by
    unfold p262_g
    rw [e.apply_symm_apply]
  rw [hg0, hgy, dist_zero_right, dist_zero_right, e.symm.norm_map, Real.norm_eq_abs, hn] at hd
  exact hd

theorem p262_core {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] (e : X ≃ₗᵢ[ℝ] ℝ)
    (h : ∀ (f : X × X → ℝ) (g : X → X) (m : X → ℝ),
      LocallyLipschitz f →
      (∀ C : ℝ, ∃ R : ℝ, ∀ z : X × X, R ≤ ‖z‖ → C * ‖z‖ ≤ f z) →
      ConvexOn ℝ Set.univ f →
      (∀ y x : X, f (g y, y) ≤ f (x, y)) →
      (∀ y x : X, f (x, y) ≤ f (g y, y) → x = g y) →
      (∀ y : X, m y = f (g y, y)) →
      LocallyLipschitz m →
      LocallyLipschitz g) : False :=
  p262_g_not_lip e (h (p262_f e) (p262_g e) (fun y => p262_f e (p262_g e y, y))
    (p262_f_convex e).locallyLipschitz (p262_f_super e) (p262_f_convex e)
    (p262_g_min e) (p262_g_unique e) (fun _ => rfl) (p262_m_convex e).locallyLipschitz)

-- The model space: a one-dimensional real Hilbert space in every universe.
noncomputable def p262_e.{u} : EuclideanSpace ℝ PUnit.{u + 1} ≃ₗᵢ[ℝ] ℝ where
  toFun x := x PUnit.unit
  invFun r := WithLp.toLp 2 (fun _ : PUnit.{u + 1} => r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    apply PiLp.ext
    intro i
    rfl
  right_inv _ := rfl
  norm_map' x := by
    have h : ‖x‖ = |x PUnit.unit| := by
      rw [EuclideanSpace.norm_eq, Fintype.sum_unique, Real.norm_eq_abs, sq_abs]
      exact Real.sqrt_sq_eq_abs _
    exact (Real.norm_eq_abs _).trans h.symm

end Mo328482Changed

open OMA.S_mo_328482 Mo328482Changed in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328482.main) := by
  intro h
  exact p262_core p262_e (h (EuclideanSpace ℝ PUnit))
