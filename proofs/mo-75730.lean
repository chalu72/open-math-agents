import OMAStatements.S_mo_75730

import Mathlib

/-!
# A smallest enclosing ellipse of the intersection of two overlapping ellipses exists

A symmetric matrix B = [[a, b], [b, e]] and a centre w are coded as a point p of ℝ⁵, so that the quadratic form of
B at x - w is a polynomial F(p, x). For positive definite B the area of the ellipse is a fixed constant divided
by √(det B) (explicit Cholesky factor and the change of variables formula), so smaller area means larger
determinant. Let K be the intersection and k an interior point; K contains k and k ± (ε/2) e_i. The set S of p
with a ≥ 0, det ≥ det W and F(p, x) ≤ 1 on K is closed, contains (W, c), and is bounded: the five points bound
a, e, b and the centre. So S is compact and det attains its maximum on S. An enclosing positive definite ellipse
either lies in S or has determinant below det W, so this maximum is the maximum over all candidates.
-/

namespace Mo75730Corrected
open OMA.S_mo_75730

def p407_F (p : Fin 5 → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  p 0 * (x 0 - p 3) ^ 2 + 2 * p 1 * (x 0 - p 3) * (x 1 - p 4) + p 2 * (x 1 - p 4) ^ 2

def p407_B (p : Fin 5 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![p 0, p 1; p 1, p 2]

def p407_w (p : Fin 5 → ℝ) : Fin 2 → ℝ := ![p 3, p 4]

def p407_par (B : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) : Fin 5 → ℝ :=
  ![B 0 0, B 0 1, B 1 1, w 0, w 1]

theorem p407_quad (W : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ) :
    OMA.S_mo_75730.quadratic W y
      = W 0 0 * y 0 ^ 2 + (W 0 1 + W 1 0) * y 0 * y 1 + W 1 1 * y 1 ^ 2 := by
  simp only [OMA.S_mo_75730.quadratic, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

theorem p407_mem (p : Fin 5 → ℝ) (x : Fin 2 → ℝ) :
    x ∈ OMA.S_mo_75730.ellipsoid (p407_B p) (p407_w p) ↔ p407_F p x ≤ 1 := by
  have e00 : p407_B p 0 0 = p 0 := rfl
  have e01 : p407_B p 0 1 = p 1 := rfl
  have e10 : p407_B p 1 0 = p 1 := rfl
  have e11 : p407_B p 1 1 = p 2 := rfl
  have w0 : p407_w p 0 = p 3 := rfl
  have w1 : p407_w p 1 = p 4 := rfl
  have h : OMA.S_mo_75730.quadratic (p407_B p) (x - p407_w p) = p407_F p x := by
    rw [p407_quad, Pi.sub_apply, Pi.sub_apply, e00, e01, e10, e11, w0, w1]
    unfold p407_F
    ring
  show OMA.S_mo_75730.quadratic (p407_B p) (x - p407_w p) ≤ 1 ↔ _
  rw [h]

theorem p407_B_par (B : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) (h : B 1 0 = B 0 1) :
    p407_B (p407_par B w) = B := by
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact h.symm
  · rfl

theorem p407_w_par (B : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) :
    p407_w (p407_par B w) = w := by
  ext i
  fin_cases i <;> rfl

theorem p407_par_apply (B : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) :
    p407_par B w 0 = B 0 0 ∧ p407_par B w 1 = B 0 1 ∧ p407_par B w 2 = B 1 1 :=
  ⟨rfl, rfl, rfl⟩

theorem p407_pos (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.PosDef) :
    B 1 0 = B 0 1 ∧ 0 < B 0 0 ∧ 0 < B 0 0 * B 1 1 - B 0 1 ^ 2 := by
  have hs : B 1 0 = B 0 1 := by
    have h1 := congrFun (congrFun hB.1 0) 1
    simpa only [Fin.isValue, Matrix.conjTranspose_apply, star_trivial] using h1
  have hq : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < OMA.S_mo_75730.quadratic B x := by
    intro x hx
    have h1 := hB.dotProduct_mulVec_pos hx
    simpa only [OMA.S_mo_75730.quadratic, star_trivial] using h1
  have h0 : 0 < B 0 0 := by
    have h1 := hq ![1, 0] (fun h => one_ne_zero (congrFun h 0))
    rw [p407_quad] at h1
    have h1' : 0 < B 0 0 * (1 : ℝ) ^ 2 + (B 0 1 + B 1 0) * 1 * 0 + B 1 1 * (0 : ℝ) ^ 2 := h1
    have h2 : B 0 0 * (1 : ℝ) ^ 2 + (B 0 1 + B 1 0) * 1 * 0 + B 1 1 * (0 : ℝ) ^ 2 = B 0 0 := by
      ring
    linarith
  refine ⟨hs, h0, ?_⟩
  have h1 := hq ![-B 0 1, B 0 0] (fun h => (ne_of_gt h0) (congrFun h 1))
  rw [p407_quad, hs] at h1
  have h1' : 0 < B 0 0 * (-B 0 1) ^ 2 + (B 0 1 + B 0 1) * (-B 0 1) * B 0 0
      + B 1 1 * B 0 0 ^ 2 := h1
  have h2 : B 0 0 * (-B 0 1) ^ 2 + (B 0 1 + B 0 1) * (-B 0 1) * B 0 0 + B 1 1 * B 0 0 ^ 2
      = B 0 0 * (B 0 0 * B 1 1 - B 0 1 ^ 2) := by ring
  have h3 : 0 < B 0 0 * (B 0 0 * B 1 1 - B 0 1 ^ 2) := by
    rw [← h2]
    exact h1'
  exact (mul_pos_iff_of_pos_left h0).mp h3

theorem p407_posdef (p : Fin 5 → ℝ) (h0 : 0 < p 0) (hd : 0 < p 0 * p 2 - p 1 ^ 2) :
    (p407_B p).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro x hx
    have h1 : dotProduct (star x) (Matrix.mulVec (p407_B p) x) = OMA.S_mo_75730.quadratic (p407_B p) x := by
      simp only [OMA.S_mo_75730.quadratic, star_trivial]
    rw [h1, p407_quad]
    show 0 < p 0 * x 0 ^ 2 + (p 1 + p 1) * x 0 * x 1 + p 2 * x 1 ^ 2
    have key : p 0 * (p 0 * x 0 ^ 2 + (p 1 + p 1) * x 0 * x 1 + p 2 * x 1 ^ 2)
        = (p 0 * x 0 + p 1 * x 1) ^ 2 + (p 0 * p 2 - p 1 ^ 2) * x 1 ^ 2 := by ring
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro h
        apply hx
        ext i
        fin_cases i
        · exact h
        · exact hx1
      rw [hx1]
      have h2 : 0 < p 0 * x 0 ^ 2 := mul_pos h0 (by positivity)
      linarith
    · have h2 : 0 < (p 0 * p 2 - p 1 ^ 2) * x 1 ^ 2 := mul_pos hd (by positivity)
      have h3 : 0 < p 0 * (p 0 * x 0 ^ 2 + (p 1 + p 1) * x 0 * x 1 + p 2 * x 1 ^ 2) := by
        rw [key]
        linarith [sq_nonneg (p 0 * x 0 + p 1 * x 1)]
      exact (mul_pos_iff_of_pos_left h0).mp h3

theorem p407_disc : OMA.S_mo_75730.ellipsoid (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
    = {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ 1} := by
  ext x
  show OMA.S_mo_75730.quadratic 1 (x - 0) ≤ 1 ↔ x 0 ^ 2 + x 1 ^ 2 ≤ 1
  rw [p407_quad]
  simp only [Matrix.one_apply_eq, Fin.isValue, Pi.sub_apply, Pi.zero_apply, sub_zero, _root_.one_mul, ne_eq,
    zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, one_ne_zero, add_zero, zero_mul]

theorem p407_alg (a b e s t X Y : ℝ) (hs : s ^ 2 = a) (ht : t ^ 2 = a * e - b ^ 2) (hs0 : s ≠ 0) :
    (s * X + b / s * Y) ^ 2 + (t / s * Y) ^ 2 = a * X ^ 2 + 2 * b * X * Y + e * Y ^ 2 := by
  subst hs
  have he : e = (t ^ 2 + b ^ 2) / s ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hs0)]
    linarith
  rw [he]
  field_simp
  ring

theorem p407_ball (k : Fin 2 → ℝ) (ε a b : ℝ) (hε : 0 < ε) (ha : |a| < ε) (hb : |b| < ε) :
    ![k 0 + a, k 1 + b] ∈ Metric.ball k ε := by
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  fin_cases i
  · show dist (k 0 + a) (k 0) < ε
    rw [Real.dist_eq, add_sub_cancel_left]
    exact ha
  · show dist (k 1 + b) (k 1) < ε
    rw [Real.dist_eq, add_sub_cancel_left]
    exact hb

theorem p407_vol (p : Fin 5 → ℝ) (h0 : 0 < p 0) (hd : 0 < p 0 * p 2 - p 1 ^ 2) :
    MeasureTheory.volume (OMA.S_mo_75730.ellipsoid (p407_B p) (p407_w p))
      = ENNReal.ofReal (1 / Real.sqrt (p 0 * p 2 - p 1 ^ 2))
        * MeasureTheory.volume (OMA.S_mo_75730.ellipsoid (1 : Matrix (Fin 2) (Fin 2) ℝ) 0) := by
  have hs : Real.sqrt (p 0) ^ 2 = p 0 := Real.sq_sqrt h0.le
  have ht : Real.sqrt (p 0 * p 2 - p 1 ^ 2) ^ 2 = p 0 * p 2 - p 1 ^ 2 := Real.sq_sqrt hd.le
  have hs0 : 0 < Real.sqrt (p 0) := Real.sqrt_pos.mpr h0
  have ht0 : 0 < Real.sqrt (p 0 * p 2 - p 1 ^ 2) := Real.sqrt_pos.mpr hd
  have hdet : Matrix.det (!![Real.sqrt (p 0), p 1 / Real.sqrt (p 0);
      0, Real.sqrt (p 0 * p 2 - p 1 ^ 2) / Real.sqrt (p 0)] : Matrix (Fin 2) (Fin 2) ℝ)
      = Real.sqrt (p 0 * p 2 - p 1 ^ 2) := by
    rw [Matrix.det_fin_two_of]
    field_simp
    ring
  have hset : OMA.S_mo_75730.ellipsoid (p407_B p) (p407_w p)
      = (fun x : Fin 2 → ℝ => x + (-p407_w p)) ⁻¹'
        ((Matrix.toLin' (!![Real.sqrt (p 0), p 1 / Real.sqrt (p 0);
          0, Real.sqrt (p 0 * p 2 - p 1 ^ 2) / Real.sqrt (p 0)] : Matrix (Fin 2) (Fin 2) ℝ)) ⁻¹'
          (OMA.S_mo_75730.ellipsoid (1 : Matrix (Fin 2) (Fin 2) ℝ) 0)) := by
    ext x
    have m0 : Matrix.mulVec (!![Real.sqrt (p 0), p 1 / Real.sqrt (p 0);
        0, Real.sqrt (p 0 * p 2 - p 1 ^ 2) / Real.sqrt (p 0)] : Matrix (Fin 2) (Fin 2) ℝ)
        (x + -p407_w p) 0
        = Real.sqrt (p 0) * (x 0 - p 3) + p 1 / Real.sqrt (p 0) * (x 1 - p 4) := by
      simp only [Matrix.mulVec, dotProduct, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, p407_w, Matrix.neg_cons, Matrix.neg_empty,
        Pi.add_apply, Fin.sum_univ_two, Matrix.cons_val_one]
      ring
    have m1 : Matrix.mulVec (!![Real.sqrt (p 0), p 1 / Real.sqrt (p 0);
        0, Real.sqrt (p 0 * p 2 - p 1 ^ 2) / Real.sqrt (p 0)] : Matrix (Fin 2) (Fin 2) ℝ)
        (x + -p407_w p) 1
        = Real.sqrt (p 0 * p 2 - p 1 ^ 2) / Real.sqrt (p 0) * (x 1 - p 4) := by
      simp only [Matrix.mulVec, dotProduct, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, p407_w, Matrix.neg_cons, Matrix.neg_empty,
        Pi.add_apply, Fin.sum_univ_two, Matrix.cons_val_one]
      ring
    rw [p407_mem, p407_disc, Set.mem_preimage, Set.mem_preimage, Matrix.toLin'_apply]
    show p407_F p x ≤ 1 ↔ Matrix.mulVec (!![Real.sqrt (p 0), p 1 / Real.sqrt (p 0);
        0, Real.sqrt (p 0 * p 2 - p 1 ^ 2) / Real.sqrt (p 0)] : Matrix (Fin 2) (Fin 2) ℝ)
        (x + -p407_w p) 0 ^ 2 + Matrix.mulVec (!![Real.sqrt (p 0), p 1 / Real.sqrt (p 0);
        0, Real.sqrt (p 0 * p 2 - p 1 ^ 2) / Real.sqrt (p 0)] : Matrix (Fin 2) (Fin 2) ℝ)
        (x + -p407_w p) 1 ^ 2 ≤ 1
    rw [m0, m1, p407_alg (p 0) (p 1) (p 2) _ _ _ _ hs ht (ne_of_gt hs0)]
    rfl
  have hmeas : MeasurableSet (OMA.S_mo_75730.ellipsoid (1 : Matrix (Fin 2) (Fin 2) ℝ) 0) := by
    rw [p407_disc]
    exact (isClosed_le (by fun_prop) continuous_const).measurableSet
  rw [hset, MeasureTheory.measure_preimage_add_right,
    ← MeasureTheory.Measure.map_apply
      (LinearMap.continuous_of_finiteDimensional _).measurable hmeas,
    Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hdet]; exact ne_of_gt ht0), hdet,
    MeasureTheory.Measure.smul_apply, smul_eq_mul, abs_of_pos (inv_pos.mpr ht0), one_div]

theorem p407_bound (K : Set (Fin 2 → ℝ)) (k : Fin 2 → ℝ) (ρ δ u v : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hu : u * ρ ^ 2 = 1) (hv : v * δ = u)
    (hk : k ∈ K) (h0p : ![k 0 + ρ, k 1] ∈ K) (h0m : ![k 0 - ρ, k 1] ∈ K)
    (h1p : ![k 0, k 1 + ρ] ∈ K) (h1m : ![k 0, k 1 - ρ] ∈ K)
    (p : Fin 5 → ℝ) (hp0 : 0 ≤ p 0) (hpd : δ ≤ p 0 * p 2 - p 1 ^ 2)
    (hpK : ∀ x ∈ K, p407_F p x ≤ 1) :
    ∀ i : Fin 5, |p i| ≤ u + |k 0| + |k 1| + 1 + v := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hu0 : 0 < u := by
    by_contra h
    have : u * ρ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hρ2.le
    linarith
  have hv0 : 0 < v := by
    by_contra h
    have : v * δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hδ.le
    linarith
  have ha : 0 < p 0 := by
    rcases hp0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hpd
      linarith [sq_nonneg (p 1)]
  have he : 0 < p 2 := by
    have h1 : 0 < p 0 * p 2 := by linarith [sq_nonneg (p 1)]
    exact (mul_pos_iff_of_pos_left ha).mp h1
  have f0 := hpK k hk
  have f1 := hpK _ h0p
  have f2 := hpK _ h0m
  have f3 := hpK _ h1p
  have f4 := hpK _ h1m
  simp only [p407_F, Matrix.cons_val_zero, Matrix.cons_val_one] at f0 f1 f2 f3 f4
  have hX : ∃ X : ℝ, X = k 0 - p 3 := ⟨_, rfl⟩
  have hY : ∃ Y : ℝ, Y = k 1 - p 4 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ := hX
  obtain ⟨Y, hY⟩ := hY
  have e1 : k 0 + ρ - p 3 = X + ρ := by rw [hX]; ring
  have e2 : k 0 - ρ - p 3 = X - ρ := by rw [hX]; ring
  have e3 : k 1 + ρ - p 4 = Y + ρ := by rw [hY]; ring
  have e4 : k 1 - ρ - p 4 = Y - ρ := by rw [hY]; ring
  rw [← hX, ← hY] at f0
  rw [e1, ← hY] at f1
  rw [e2, ← hY] at f2
  rw [← hX, e3] at f3
  rw [← hX, e4] at f4
  have hFa : p 0 * (p 0 * X ^ 2 + 2 * p 1 * X * Y + p 2 * Y ^ 2)
      = (p 0 * X + p 1 * Y) ^ 2 + (p 0 * p 2 - p 1 ^ 2) * Y ^ 2 := by ring
  have hFe : p 2 * (p 0 * X ^ 2 + 2 * p 1 * X * Y + p 2 * Y ^ 2)
      = (p 1 * X + p 2 * Y) ^ 2 + (p 0 * p 2 - p 1 ^ 2) * X ^ 2 := by ring
  have hdY : δ * Y ^ 2 ≤ (p 0 * p 2 - p 1 ^ 2) * Y ^ 2 :=
    mul_le_mul_of_nonneg_right hpd (sq_nonneg Y)
  have hdX : δ * X ^ 2 ≤ (p 0 * p 2 - p 1 ^ 2) * X ^ 2 :=
    mul_le_mul_of_nonneg_right hpd (sq_nonneg X)
  have hF0 : 0 ≤ p 0 * X ^ 2 + 2 * p 1 * X * Y + p 2 * Y ^ 2 := by
    have h1 : 0 ≤ p 0 * (p 0 * X ^ 2 + 2 * p 1 * X * Y + p 2 * Y ^ 2) := by
      rw [hFa]
      linarith [sq_nonneg (p 0 * X + p 1 * Y), mul_nonneg hδ.le (sq_nonneg Y)]
    exact nonneg_of_mul_nonneg_right h1 ha
  have hau : p 0 ≤ u := by
    have h1 : p 0 * ρ ^ 2 ≤ u * ρ ^ 2 := by
      rw [hu]
      have id1 : (p 0 * (X + ρ) ^ 2 + 2 * p 1 * (X + ρ) * Y + p 2 * Y ^ 2)
          + (p 0 * (X - ρ) ^ 2 + 2 * p 1 * (X - ρ) * Y + p 2 * Y ^ 2)
          = 2 * (p 0 * X ^ 2 + 2 * p 1 * X * Y + p 2 * Y ^ 2) + 2 * (p 0 * ρ ^ 2) := by ring
      linarith
    exact le_of_mul_le_mul_right h1 hρ2
  have heu : p 2 ≤ u := by
    have h1 : p 2 * ρ ^ 2 ≤ u * ρ ^ 2 := by
      rw [hu]
      have id1 : (p 0 * X ^ 2 + 2 * p 1 * X * (Y + ρ) + p 2 * (Y + ρ) ^ 2)
          + (p 0 * X ^ 2 + 2 * p 1 * X * (Y - ρ) + p 2 * (Y - ρ) ^ 2)
          = 2 * (p 0 * X ^ 2 + 2 * p 1 * X * Y + p 2 * Y ^ 2) + 2 * (p 2 * ρ ^ 2) := by ring
      linarith
    exact le_of_mul_le_mul_right h1 hρ2
  have hb : |p 1| ≤ u := by
    have h1 : p 1 ^ 2 ≤ u ^ 2 := by
      have h2 : p 0 * p 2 ≤ u * u := mul_le_mul hau heu he.le hu0.le
      have h3 : u ^ 2 = u * u := sq u
      linarith [sq_nonneg (p 1)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' h1 hu0.le)
  have hY2 : Y ^ 2 ≤ v := by
    have h1 : δ * Y ^ 2 ≤ δ * v := by
      have h2 : p 0 * (p 0 * X ^ 2 + 2 * p 1 * X * Y + p 2 * Y ^ 2) ≤ p 0 * 1 :=
        mul_le_mul_of_nonneg_left f0 ha.le
      have h3 : δ * v = u := by rw [mul_comm]; exact hv
      linarith [sq_nonneg (p 0 * X + p 1 * Y)]
    exact le_of_mul_le_mul_left h1 hδ
  have hX2 : X ^ 2 ≤ v := by
    have h1 : δ * X ^ 2 ≤ δ * v := by
      have h2 : p 2 * (p 0 * X ^ 2 + 2 * p 1 * X * Y + p 2 * Y ^ 2) ≤ p 2 * 1 :=
        mul_le_mul_of_nonneg_left f0 he.le
      have h3 : δ * v = u := by rw [mul_comm]; exact hv
      linarith [sq_nonneg (p 1 * X + p 2 * Y)]
    exact le_of_mul_le_mul_left h1 hδ
  have hXa : |X| ≤ 1 + v := by
    have h1 : |X| ≤ 1 + X ^ 2 := by
      rw [← sq_abs X]
      linarith [sq_nonneg (|X| - 1), sq_nonneg |X|]
    linarith
  have hYa : |Y| ≤ 1 + v := by
    have h1 : |Y| ≤ 1 + Y ^ 2 := by
      rw [← sq_abs Y]
      linarith [sq_nonneg (|Y| - 1), sq_nonneg |Y|]
    linarith
  have h3 : |p 3| ≤ |k 0| + |X| := by
    have h1 : p 3 = k 0 - X := by rw [hX]; ring
    rw [h1]
    exact abs_sub _ _
  have h4 : |p 4| ≤ |k 1| + |Y| := by
    have h1 : p 4 = k 1 - Y := by rw [hY]; ring
    rw [h1]
    exact abs_sub _ _
  have g0 : |p 0| ≤ u + |k 0| + |k 1| + 1 + v := by
    rw [abs_of_pos ha]
    linarith [abs_nonneg (k 0), abs_nonneg (k 1)]
  have g1 : |p 1| ≤ u + |k 0| + |k 1| + 1 + v := by
    linarith [abs_nonneg (k 0), abs_nonneg (k 1)]
  have g2 : |p 2| ≤ u + |k 0| + |k 1| + 1 + v := by
    rw [abs_of_pos he]
    linarith [abs_nonneg (k 0), abs_nonneg (k 1)]
  have g3 : |p 3| ≤ u + |k 0| + |k 1| + 1 + v := by
    linarith [abs_nonneg (k 0), abs_nonneg (k 1)]
  have g4 : |p 4| ≤ u + |k 0| + |k 1| + 1 + v := by
    linarith [abs_nonneg (k 0), abs_nonneg (k 1)]
  intro i
  fin_cases i
  exacts [g0, g1, g2, g3, g4]

theorem p407_core (K : Set (Fin 2 → ℝ)) (k : Fin 2 → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hk : k ∈ K) (h0p : ![k 0 + ρ, k 1] ∈ K) (h0m : ![k 0 - ρ, k 1] ∈ K)
    (h1p : ![k 0, k 1 + ρ] ∈ K) (h1m : ![k 0, k 1 - ρ] ∈ K)
    (p0 : Fin 5 → ℝ) (hp0 : 0 < p0 0) (hp0d : 0 < p0 0 * p0 2 - p0 1 ^ 2)
    (hp0K : ∀ x ∈ K, p407_F p0 x ≤ 1) :
    ∃ p : Fin 5 → ℝ, 0 < p 0 ∧ 0 < p 0 * p 2 - p 1 ^ 2 ∧ (∀ x ∈ K, p407_F p x ≤ 1) ∧
      ∀ q : Fin 5 → ℝ, 0 < q 0 → 0 < q 0 * q 2 - q 1 ^ 2 → (∀ x ∈ K, p407_F q x ≤ 1) →
        q 0 * q 2 - q 1 ^ 2 ≤ p 0 * p 2 - p 1 ^ 2 := by
  have hF : ∀ x : Fin 2 → ℝ, Continuous (fun p : Fin 5 → ℝ => p407_F p x) := by
    intro x
    unfold p407_F
    fun_prop
  have hdc : Continuous (fun p : Fin 5 → ℝ => p 0 * p 2 - p 1 ^ 2) := by fun_prop
  have hclosed : IsClosed {p : Fin 5 → ℝ | 0 ≤ p 0 ∧ p0 0 * p0 2 - p0 1 ^ 2 ≤ p 0 * p 2 - p 1 ^ 2
      ∧ ∀ x ∈ K, p407_F p x ≤ 1} := by
    have e : {p : Fin 5 → ℝ | 0 ≤ p 0 ∧ p0 0 * p0 2 - p0 1 ^ 2 ≤ p 0 * p 2 - p 1 ^ 2
        ∧ ∀ x ∈ K, p407_F p x ≤ 1}
        = {p : Fin 5 → ℝ | 0 ≤ p 0} ∩ ({p : Fin 5 → ℝ | p0 0 * p0 2 - p0 1 ^ 2 ≤ p 0 * p 2 - p 1 ^ 2}
          ∩ ⋂ x ∈ K, {p : Fin 5 → ℝ | p407_F p x ≤ 1}) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [e]
    exact (isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_le continuous_const hdc).inter
        (isClosed_biInter (fun x _ => isClosed_le (hF x) continuous_const)))
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hbdd : Bornology.IsBounded {p : Fin 5 → ℝ | 0 ≤ p 0
      ∧ p0 0 * p0 2 - p0 1 ^ 2 ≤ p 0 * p 2 - p 1 ^ 2 ∧ ∀ x ∈ K, p407_F p x ≤ 1} := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1 / ρ ^ 2 + |k 0| + |k 1| + 1 + 1 / ρ ^ 2 / (p0 0 * p0 2 - p0 1 ^ 2), ?_⟩
    intro p hp
    have hC : 0 ≤ 1 / ρ ^ 2 + |k 0| + |k 1| + 1 + 1 / ρ ^ 2 / (p0 0 * p0 2 - p0 1 ^ 2) := by
      positivity
    rw [pi_norm_le_iff_of_nonneg hC]
    intro i
    rw [Real.norm_eq_abs]
    exact p407_bound K k ρ (p0 0 * p0 2 - p0 1 ^ 2) (1 / ρ ^ 2)
      (1 / ρ ^ 2 / (p0 0 * p0 2 - p0 1 ^ 2)) hρ hp0d (by field_simp) (by field_simp)
      hk h0p h0m h1p h1m p hp.1 hp.2.1 hp.2.2 i
  have hcomp := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  obtain ⟨pm, hpm, hmax⟩ := hcomp.exists_isMaxOn ⟨p0, hp0.le, le_refl _, hp0K⟩ hdc.continuousOn
  have hpm0 : 0 < pm 0 := by
    rcases hpm.1.lt_or_eq with h | h
    · exact h
    · have h1 := hpm.2.1
      rw [← h] at h1
      rw [zero_mul] at h1
      linarith [sq_nonneg (pm 1)]
  have hmax0 : p0 0 * p0 2 - p0 1 ^ 2 ≤ pm 0 * pm 2 - pm 1 ^ 2 := hpm.2.1
  refine ⟨pm, hpm0, lt_of_lt_of_le hp0d hmax0, hpm.2.2, ?_⟩
  intro q hq0 hqd hqK
  by_cases hc : p0 0 * p0 2 - p0 1 ^ 2 ≤ q 0 * q 2 - q 1 ^ 2
  · exact hmax (show q ∈ {p : Fin 5 → ℝ | 0 ≤ p 0
      ∧ p0 0 * p0 2 - p0 1 ^ 2 ≤ p 0 * p 2 - p 1 ^ 2 ∧ ∀ x ∈ K, p407_F p x ≤ 1} from
      ⟨hq0.le, hc, hqK⟩)
  · exact (not_le.mp hc).le.trans hmax0

end Mo75730Corrected

open OMA.S_mo_75730 Mo75730Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_75730.main := by
  intro W V c d hW _ _ _ _ hint
  obtain ⟨k, hk⟩ := hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior k hk
  have hsub : Metric.ball k ε ⊆ OMA.S_mo_75730.ellipsoid W c ∩ OMA.S_mo_75730.ellipsoid V d :=
    hball.trans interior_subset
  have hε2 : 0 < ε / 2 := by linarith
  have habs : |ε / 2| < ε := by
    rw [abs_of_pos hε2]
    linarith
  have hz : |(0 : ℝ)| < ε := by
    rw [abs_zero]
    exact hε
  have habs' : |-(ε / 2)| < ε := by
    rw [abs_neg]
    exact habs
  have m0p : ![k 0 + ε / 2, k 1] ∈ Metric.ball k ε := by
    have h1 := p407_ball k ε (ε / 2) 0 hε habs hz
    simpa only [add_zero] using h1
  have m0m : ![k 0 - ε / 2, k 1] ∈ Metric.ball k ε := by
    have h1 := p407_ball k ε (-(ε / 2)) 0 hε habs' hz
    simpa only [add_zero, ← sub_eq_add_neg] using h1
  have m1p : ![k 0, k 1 + ε / 2] ∈ Metric.ball k ε := by
    have h1 := p407_ball k ε 0 (ε / 2) hε hz habs
    simpa only [add_zero] using h1
  have m1m : ![k 0, k 1 - ε / 2] ∈ Metric.ball k ε := by
    have h1 := p407_ball k ε 0 (-(ε / 2)) hε hz habs'
    simpa only [add_zero, ← sub_eq_add_neg] using h1
  obtain ⟨hWs, hW0, hWd⟩ := p407_pos W hW
  obtain ⟨a0, a1, a2⟩ := p407_par_apply W c
  have hWK : ∀ x ∈ OMA.S_mo_75730.ellipsoid W c ∩ OMA.S_mo_75730.ellipsoid V d,
      p407_F (p407_par W c) x ≤ 1 := by
    intro x hx
    rw [← p407_mem, p407_B_par W c hWs, p407_w_par]
    exact hx.1
  obtain ⟨p, hp0, hpd, hpK, hpmax⟩ := p407_core _ k (ε / 2) hε2
    (hsub (Metric.mem_ball_self hε)) (hsub m0p) (hsub m0m) (hsub m1p) (hsub m1m)
    (p407_par W c) (by rw [a0]; exact hW0) (by rw [a0, a1, a2]; exact hWd) hWK
  refine ⟨p407_B p, p407_w p, p407_posdef p hp0 hpd, fun x hx => (p407_mem p x).mpr (hpK x hx), ?_⟩
  intro B w hB hBK
  obtain ⟨hBs, hB0, hBd⟩ := p407_pos B hB
  obtain ⟨b0, b1, b2⟩ := p407_par_apply B w
  have hq0 : 0 < p407_par B w 0 := by rw [b0]; exact hB0
  have hqd : 0 < p407_par B w 0 * p407_par B w 2 - p407_par B w 1 ^ 2 := by
    rw [b0, b1, b2]; exact hBd
  have hq := hpmax (p407_par B w) hq0 hqd (by
    intro x hx
    rw [← p407_mem, p407_B_par B w hBs, p407_w_par]
    exact hBK hx)
  have hv : MeasureTheory.volume (OMA.S_mo_75730.ellipsoid B w)
      = MeasureTheory.volume (OMA.S_mo_75730.ellipsoid (p407_B (p407_par B w))
        (p407_w (p407_par B w))) := by
    rw [p407_B_par B w hBs, p407_w_par]
  rw [hv, p407_vol p hp0 hpd, p407_vol (p407_par B w) hq0 hqd]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hqd) (Real.sqrt_le_sqrt hq))) le_rfl
