import OMAStatements.S_mo_74165

import Mathlib

/-!
# MathOverflow 74165 with at least three circles on the sphere: the gradient at p vanishes

Work relative to p. A circle through p with centre a and tangent w at p (w ⊥ a, |w| = |a|) is the curve
x(t) = a(1 − cos t) + w sin t. Differentiating f(p + x(t)) = 0 twice at t = 0 gives L(w) = 0 and L(a) + H(w,w) = 0, where L
is the gradient and H the second derivative of f at p. Circles on the common sphere with centre c satisfy ⟨c,w⟩ = 0 and
⟨c,a⟩ = |a|², and three distinct ones through p and b have pairwise nonparallel tangents in the plane c^⊥. Two tangents
force L = λ⟨c,·⟩; then H(w,w) = −λ|w|² at three pairwise nonparallel vectors of c^⊥, hence on all of c^⊥. If λ ≠ 0, the
exceptional circle has its tangent in c^⊥ and ⟨c,a⟩ = |a|², which puts it on the common sphere - a contradiction. So
λ = 0. Irreducibility of f is not used.
-/

namespace Mo74165Changed
open OMA.S_mo_74165 MvPolynomial

/-- The dot product of two points, written out. -/
def tscDot (x y : Fin 3 → ℝ) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- The cross product, written out. -/
def tscCross (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

theorem tscCross_zero (x y : Fin 3 → ℝ) : tscCross x y 0 = x 1 * y 2 - x 2 * y 1 := rfl
theorem tscCross_one (x y : Fin 3 → ℝ) : tscCross x y 1 = x 2 * y 0 - x 0 * y 2 := rfl
theorem tscCross_two (x y : Fin 3 → ℝ) : tscCross x y 2 = x 0 * y 1 - x 1 * y 0 := rfl

theorem tscDot_self_eq_zero {x : Fin 3 → ℝ} (h : tscDot x x = 0) : x = 0 := by
  unfold tscDot at h
  have h0 : x 0 = 0 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
  have h1 : x 1 = 0 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
  have h2 : x 2 = 0 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Two nonparallel vectors orthogonal to `c ≠ 0` span the orthogonal complement of `c`. -/
theorem tsc_span_perp {c u v x : Fin 3 → ℝ} (hc : c ≠ 0) (huv : tscCross u v ≠ 0)
    (hu : tscDot c u = 0) (hv : tscDot c v = 0) (hx : tscDot c x = 0) :
    ∃ α β : ℝ, ∀ i, x i = α * u i + β * v i := by
  have hcc : tscDot c c ≠ 0 := fun h => hc (tscDot_self_eq_zero h)
  have hww : tscDot (tscCross u v) (tscCross u v) ≠ 0 := fun h => huv (tscDot_self_eq_zero h)
  have hT : tscDot (tscCross u v) x = 0 := by
    have h : tscDot c c * tscDot (tscCross u v) x = 0 := by
      simp only [tscDot, tscCross_zero, tscCross_one, tscCross_two] at *
      linear_combination (c 0 * (v 1 * x 2 - v 2 * x 1) + c 1 * (v 2 * x 0 - v 0 * x 2)
          + c 2 * (v 0 * x 1 - v 1 * x 0)) * hu
        + (c 0 * (x 1 * u 2 - x 2 * u 1) + c 1 * (x 2 * u 0 - x 0 * u 2)
          + c 2 * (x 0 * u 1 - x 1 * u 0)) * hv
        + (c 0 * (u 1 * v 2 - u 2 * v 1) + c 1 * (u 2 * v 0 - u 0 * v 2)
          + c 2 * (u 0 * v 1 - u 1 * v 0)) * hx
    exact (mul_eq_zero.mp h).resolve_left hcc
  -- expansion of `x` in the basis `u, v, u × v`
  refine ⟨tscDot (tscCross x v) (tscCross u v) / tscDot (tscCross u v) (tscCross u v),
    tscDot (tscCross u x) (tscCross u v) / tscDot (tscCross u v) (tscCross u v), fun i => ?_⟩
  have key : x i * tscDot (tscCross u v) (tscCross u v)
      = tscDot (tscCross x v) (tscCross u v) * u i + tscDot (tscCross u x) (tscCross u v) * v i := by
    have e : x i * tscDot (tscCross u v) (tscCross u v)
      = tscDot (tscCross x v) (tscCross u v) * u i + tscDot (tscCross u x) (tscCross u v) * v i + tscDot (tscCross u v) x * tscCross u v i := by
      fin_cases i
      · simp only [tscDot, tscCross_zero, tscCross_one, tscCross_two, Fin.zero_eta]; ring
      · simp only [tscDot, tscCross_zero, tscCross_one, tscCross_two, Fin.mk_one]; ring
      · simp only [tscDot, tscCross_zero, tscCross_one, tscCross_two, Fin.reduceFinMk]; ring
    rw [e, hT]; ring
  field_simp
  linarith [key]

/-- Chain rule for the evaluation of a polynomial along a curve. -/
theorem tsc_hasDerivAt_eval (f : MvPolynomial (Fin 3) ℝ) (γ : ℝ → Fin 3 → ℝ) (γ' : Fin 3 → ℝ) (t : ℝ)
    (h : ∀ i, HasDerivAt (fun s => γ s i) (γ' i) t) :
    HasDerivAt (fun s => MvPolynomial.eval (γ s) f)
      (∑ i, MvPolynomial.eval (γ t) (MvPolynomial.pderiv i f) * γ' i) t := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, zero_mul,
      Finset.sum_const_zero]
    exact hasDerivAt_const t a
  | add f g hf hg =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hf.add hg
  | mul_X f n hf =>
    have h1 := hf.mul (h n)
    have e : (∑ i, MvPolynomial.eval (γ t) (MvPolynomial.pderiv i (f * MvPolynomial.X n)) * γ' i)
        = (∑ i, MvPolynomial.eval (γ t) (MvPolynomial.pderiv i f) * γ' i) * γ t n
          + MvPolynomial.eval (γ t) f * γ' n := by
      have e1 : ∀ i, MvPolynomial.eval (γ t) (MvPolynomial.pderiv i (f * MvPolynomial.X n)) * γ' i
          = MvPolynomial.eval (γ t) (MvPolynomial.pderiv i f) * γ' i * γ t n
            + (if i = n then MvPolynomial.eval (γ t) f * γ' i else 0) := by
        intro i
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.eval_X]
        by_cases hin : i = n
        · subst hin
          rw [MvPolynomial.pderiv_X_self, map_one, if_pos rfl]; ring
        · rw [MvPolynomial.pderiv_X_of_ne (fun h => hin h.symm), map_zero, if_neg hin]; ring
      rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_add_distrib, Finset.sum_mul,
        Finset.sum_ite_eq' Finset.univ n, if_pos (Finset.mem_univ n)]
    rw [e]
    simp only [map_mul, MvPolynomial.eval_X]
    exact h1

/-- The gradient at `p`. -/
noncomputable def tscGrad (f : MvPolynomial (Fin 3) ℝ) (p : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  MvPolynomial.eval p (MvPolynomial.pderiv i f)

/-- The second derivative at `p`, as a bilinear form. -/
noncomputable def tscHess (f : MvPolynomial (Fin 3) ℝ) (p : Fin 3 → ℝ) (v w : Fin 3 → ℝ) : ℝ :=
  ∑ i, (∑ j, MvPolynomial.eval p (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) * v j) * w i

/-- First and second order conditions at `p` for a polynomial vanishing on a circle. -/
theorem tsc_circle_conditions (f : MvPolynomial (Fin 3) ℝ) (p a w : Fin 3 → ℝ)
    (h : ∀ t : ℝ, MvPolynomial.eval
      (fun i => p i + (a i * (1 - Real.cos t) + w i * Real.sin t)) f = 0) :
    tscDot (tscGrad f p) w = 0 ∧ tscDot (tscGrad f p) a + tscHess f p w w = 0 := by
  have hγ : ∀ (t : ℝ) (i : Fin 3),
      HasDerivAt (fun s : ℝ => p i + (a i * (1 - Real.cos s) + w i * Real.sin s))
        (a i * Real.sin t + w i * Real.cos t) t := by
    intro t i
    have h1 := ((((Real.hasDerivAt_cos t).const_sub 1).const_mul (a i)).add
      ((Real.hasDerivAt_sin t).const_mul (w i))).const_add (p i)
    refine h1.congr_deriv ?_
    ring
  have hγ' : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => a i * Real.sin s + w i * Real.cos s) (a i) 0 := by
    intro i
    have h1 := ((Real.hasDerivAt_sin 0).const_mul (a i)).add
      ((Real.hasDerivAt_cos 0).const_mul (w i))
    refine h1.congr_deriv ?_
    rw [Real.cos_zero, Real.sin_zero]; ring
  have hp : (fun i => p i + (a i * (1 - Real.cos 0) + w i * Real.sin 0)) = p := by
    funext i
    rw [Real.cos_zero, Real.sin_zero]; ring
  -- the first derivative vanishes identically
  have h1 : ∀ t : ℝ, ∑ i, MvPolynomial.eval
      (fun i => p i + (a i * (1 - Real.cos t) + w i * Real.sin t)) (MvPolynomial.pderiv i f)
        * (a i * Real.sin t + w i * Real.cos t) = 0 := by
    intro t
    have hd := tsc_hasDerivAt_eval f
      (fun s i => p i + (a i * (1 - Real.cos s) + w i * Real.sin s)) _ t (hγ t)
    have hz : (fun s : ℝ => MvPolynomial.eval
        (fun i => p i + (a i * (1 - Real.cos s) + w i * Real.sin s)) f) = fun _ => (0 : ℝ) :=
      funext h
    rw [hz] at hd
    exact hd.unique (hasDerivAt_const t (0 : ℝ))
  constructor
  · have h0 := h1 0
    rw [hp, Real.cos_zero, Real.sin_zero, Fin.sum_univ_three] at h0
    simp only [tscDot, tscGrad]
    linear_combination h0
  · have hd : HasDerivAt (fun s : ℝ => ∑ i, MvPolynomial.eval
        (fun i => p i + (a i * (1 - Real.cos s) + w i * Real.sin s)) (MvPolynomial.pderiv i f)
          * (a i * Real.sin s + w i * Real.cos s))
        (∑ i, ((∑ j, MvPolynomial.eval
            (fun i => p i + (a i * (1 - Real.cos 0) + w i * Real.sin 0))
              (MvPolynomial.pderiv j (MvPolynomial.pderiv i f))
              * (a j * Real.sin 0 + w j * Real.cos 0)) * (a i * Real.sin 0 + w i * Real.cos 0)
          + MvPolynomial.eval (fun i => p i + (a i * (1 - Real.cos 0) + w i * Real.sin 0))
              (MvPolynomial.pderiv i f) * a i)) 0 := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      exact (tsc_hasDerivAt_eval (MvPolynomial.pderiv i f)
        (fun s i => p i + (a i * (1 - Real.cos s) + w i * Real.sin s)) _ 0 (hγ 0)).mul (hγ' i)
    have hz := funext h1
    rw [hz] at hd
    have h2 := hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    rw [hp, Real.cos_zero, Real.sin_zero, Finset.sum_add_distrib] at h2
    simp only [mul_zero, mul_one, zero_add] at h2
    rw [Fin.sum_univ_three (fun i => MvPolynomial.eval p (MvPolynomial.pderiv i f) * a i)] at h2
    simp only [tscDot, tscGrad, tscHess]
    linear_combination h2

theorem tscHess_comb (f : MvPolynomial (Fin 3) ℝ) (p u v x : Fin 3 → ℝ) (α β : ℝ)
    (h : ∀ i, x i = α * u i + β * v i) :
    tscHess f p x x = α ^ 2 * tscHess f p u u + β ^ 2 * tscHess f p v v
      + α * β * (tscHess f p u v + tscHess f p v u) := by
  simp only [tscHess, Fin.sum_univ_three, h]
  ring

/-- A circle through `p`, in coordinates relative to `p`: `a` is the centre, `n` a normal and `w`
a tangent vector at `p` of the same length as `a`. -/
structure TscCircle (p : Fin 3 → ℝ) (s : Set (Fin 3 → ℝ)) (a n w : Fin 3 → ℝ) : Prop where
  n0 : n ≠ 0
  na : tscDot n a = 0
  nw : tscDot n w = 0
  aw : tscDot a w = 0
  ww : tscDot w w = tscDot a a
  a0 : 0 < tscDot a a
  mem : ∀ x : Fin 3 → ℝ, x ∈ s ↔
    tscDot (fun i => x i - p i) (fun i => x i - p i) = 2 * tscDot a (fun i => x i - p i)
      ∧ tscDot n (fun i => x i - p i) = 0

theorem tscCircle_exists {s : Set (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
    (hs : ∃ (center : Fin 3 → ℝ) (radius : ℝ) (normal : Fin 3 → ℝ), 0 < radius ∧ normal ≠ 0 ∧
      s = {x | ∑ i, (x i - center i) ^ 2 = radius ^ 2 ∧ ∑ i, normal i * (x i - center i) = 0})
    (hp : p ∈ s) : ∃ a n w, TscCircle p s a n w := by
  obtain ⟨m, r, n, hr, hn, rfl⟩ := hs
  obtain ⟨h1, h2⟩ := hp
  rw [Fin.sum_univ_three] at h1 h2
  have hnn : 0 < tscDot n n := by
    refine lt_of_le_of_ne ?_ (fun h => hn (tscDot_self_eq_zero h.symm))
    unfold tscDot
    nlinarith [mul_self_nonneg (n 0), mul_self_nonneg (n 1), mul_self_nonneg (n 2)]
  have hq : (Real.sqrt (tscDot n n))⁻¹ ^ 2 * tscDot n n = 1 := by
    rw [inv_pow, Real.sq_sqrt hnn.le]
    exact inv_mul_cancel₀ hnn.ne'
  set k := (Real.sqrt (tscDot n n))⁻¹ with hk
  have hr2 : 0 < r ^ 2 := by positivity
  have hna : tscDot n (fun i => m i - p i) = 0 := by
    simp only [tscDot]; linear_combination -h2
  refine ⟨fun i => m i - p i, n, fun i => k * tscCross n (fun i => m i - p i) i,
    ⟨hn, hna, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [tscDot, tscCross_zero, tscCross_one, tscCross_two]; ring
  · simp only [tscDot, tscCross_zero, tscCross_one, tscCross_two]; ring
  · have e : tscDot (fun i => k * tscCross n (fun i => m i - p i) i) (fun i => k * tscCross n (fun i => m i - p i) i)
        = (k ^ 2 * tscDot n n) * tscDot (fun i => m i - p i) (fun i => m i - p i)
          - k ^ 2 * tscDot n (fun i => m i - p i) ^ 2 := by
      simp only [tscDot, tscCross_zero, tscCross_one, tscCross_two]; ring
    rw [e, hq, hna]; ring
  · simp only [tscDot]; nlinarith
  · intro x
    change (∑ i, (x i - m i) ^ 2 = r ^ 2 ∧ ∑ i, n i * (x i - m i) = 0) ↔ _
    simp only [Fin.sum_univ_three, tscDot]
    constructor
    · rintro ⟨h3, h4⟩
      exact ⟨by linear_combination h3 - h1, by linear_combination h4 - h2⟩
    · rintro ⟨h3, h4⟩
      exact ⟨by linear_combination h3 + h1, by linear_combination h4 + h2⟩

theorem TscCircle.param {p : Fin 3 → ℝ} {s : Set (Fin 3 → ℝ)} {a n w : Fin 3 → ℝ} (D : TscCircle p s a n w)
    (t : ℝ) : (fun i => p i + (a i * (1 - Real.cos t) + w i * Real.sin t)) ∈ s := by
  have h1 := D.na
  have h2 := D.nw
  have h3 := D.aw
  have h4 := D.ww
  have h5 := Real.sin_sq_add_cos_sq t
  rw [D.mem]
  simp only [tscDot] at *
  constructor
  · linear_combination (2 * (1 - Real.cos t) * Real.sin t - 2 * Real.sin t) * h3
      + Real.sin t ^ 2 * h4 + (a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * h5
  · linear_combination (1 - Real.cos t) * h1 + Real.sin t * h2

theorem TscCircle.w0 {p : Fin 3 → ℝ} {s : Set (Fin 3 → ℝ)} {a n w : Fin 3 → ℝ} (D : TscCircle p s a n w) :
    w ≠ 0 := by
  rintro rfl
  have h1 := D.ww
  have h2 := D.a0
  rw [← h1] at h2
  simp only [tscDot, Pi.zero_apply, mul_zero, add_zero, lt_irrefl] at h2

/-- The vectors `a` and `w` are not parallel. -/
theorem TscCircle.aw0 {p : Fin 3 → ℝ} {s : Set (Fin 3 → ℝ)} {a n w : Fin 3 → ℝ} (D : TscCircle p s a n w) :
    tscCross a w ≠ 0 := by
  intro h
  have e : tscDot (tscCross a w) (tscCross a w) = tscDot a a * tscDot w w - tscDot a w ^ 2 := by
    simp only [tscDot, tscCross_zero, tscCross_one, tscCross_two]; ring
  have h1 := D.a0
  rw [h, D.ww, D.aw] at e
  have e0 : tscDot (0 : Fin 3 → ℝ) 0 = 0 := by simp only [tscDot, Pi.zero_apply, mul_zero, add_zero]
  rw [e0] at e
  nlinarith

/-- A circle through `p` lies on the sphere through `p` with centre `p + c` as soon as `c` has the
right products with `a` and `w`. -/
theorem TscCircle.sub_iff {p : Fin 3 → ℝ} {s : Set (Fin 3 → ℝ)} {a n w c : Fin 3 → ℝ}
    (D : TscCircle p s a n w) (h1 : tscDot c a = tscDot a a) (h2 : tscDot c w = 0) (x : Fin 3 → ℝ)
    (hx : tscDot n (fun i => x i - p i) = 0) :
    tscDot c (fun i => x i - p i) = tscDot a (fun i => x i - p i) := by
  obtain ⟨α, β, h⟩ := tsc_span_perp D.n0 D.aw0 D.na D.nw hx
  have h3 := D.aw
  have h0 := h 0
  have h1' := h 1
  have h2' := h 2
  simp only [tscDot] at *
  rw [h0, h1', h2']
  linear_combination α * h1 + β * h2 - β * h3

/-- Conversely, for a circle on the sphere. -/
theorem TscCircle.on_sphere {p : Fin 3 → ℝ} {s : Set (Fin 3 → ℝ)} {a n w c : Fin 3 → ℝ}
    (D : TscCircle p s a n w)
    (h : ∀ x ∈ s, tscDot (fun i => x i - p i) (fun i => x i - p i) = 2 * tscDot c (fun i => x i - p i)) :
    tscDot c a = tscDot a a ∧ tscDot c w = 0 := by
  have h1 := h _ (D.param Real.pi)
  have h2 := h _ (D.param (Real.pi / 2))
  rw [Real.cos_pi, Real.sin_pi] at h1
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two] at h2
  have h3 := D.aw
  have h4 := D.ww
  simp only [tscDot] at *
  have h5 : c 0 * a 0 + c 1 * a 1 + c 2 * a 2 = a 0 * a 0 + a 1 * a 1 + a 2 * a 2 := by
    linear_combination -h1 / 4
  refine ⟨h5, ?_⟩
  linear_combination -h2 / 2 + h3 + h4 / 2 - h5

theorem tsc_parallel_of_cross {u v : Fin 3 → ℝ} (hv : v ≠ 0) (h : tscCross u v = 0) :
    ∃ μ : ℝ, ∀ i, u i = μ * v i := by
  have hvv : tscDot v v ≠ 0 := fun h => hv (tscDot_self_eq_zero h)
  have h0 : u 1 * v 2 - u 2 * v 1 = 0 := congrFun h 0
  have h1 : u 2 * v 0 - u 0 * v 2 = 0 := congrFun h 1
  have h2 : u 0 * v 1 - u 1 * v 0 = 0 := congrFun h 2
  refine ⟨tscDot u v / tscDot v v, fun i => ?_⟩
  have key : u i * tscDot v v = tscDot u v * v i := by
    fin_cases i
    · simp only [tscDot, Fin.zero_eta]; linear_combination v 1 * h2 - v 2 * h1
    · simp only [tscDot, Fin.mk_one]; linear_combination v 2 * h0 - v 0 * h2
    · simp only [tscDot, Fin.reduceFinMk]; linear_combination v 0 * h1 - v 1 * h0
  field_simp
  linarith [key]

/-- Two circles on the sphere through `p` and `p + b` with parallel tangents at `p` coincide
(one inclusion). -/
theorem tsc_sub_of_parallel {p b c : Fin 3 → ℝ} {s s' : Set (Fin 3 → ℝ)} {a n w a' n' w' : Fin 3 → ℝ}
    (D : TscCircle p s a n w) (D' : TscCircle p s' a' n' w')
    (h1 : tscDot c a = tscDot a a) (h2 : tscDot c w = 0) (h1' : tscDot c a' = tscDot a' a') (h2' : tscDot c w' = 0)
    (hb : tscDot c b ≠ 0) (hnb : tscDot n b = 0) (hnb' : tscDot n' b = 0) (hw : tscCross w w' = 0) : s ⊆ s' := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := (D.mem x).mp hx
  have hbw : tscCross b w ≠ 0 := by
    intro h
    obtain ⟨μ, hμ⟩ := tsc_parallel_of_cross D.w0 h
    apply hb
    simp only [tscDot] at *
    rw [hμ 0, hμ 1, hμ 2]
    linear_combination μ * h2
  obtain ⟨α, β, h⟩ := tsc_span_perp D.n0 hbw hnb D.nw hx2
  obtain ⟨μ, hμ⟩ := tsc_parallel_of_cross D'.w0 hw
  have hx2' : tscDot n' (fun i => x i - p i) = 0 := by
    have h3 := D'.nw
    have k0 := h 0
    have k1 := h 1
    have k2 := h 2
    simp only [tscDot] at *
    rw [k0, k1, k2, hμ 0, hμ 1, hμ 2]
    linear_combination α * hnb' + β * μ * h3
  refine (D'.mem x).mpr ⟨?_, hx2'⟩
  rw [hx1, ← D.sub_iff h1 h2 x hx2, D'.sub_iff h1' h2' x hx2']

theorem tscCross_swap {u v : Fin 3 → ℝ} (h : tscCross u v = 0) : tscCross v u = 0 := by
  have h0 : u 1 * v 2 - u 2 * v 1 = 0 := congrFun h 0
  have h1 : u 2 * v 0 - u 0 * v 2 = 0 := congrFun h 1
  have h2 : u 0 * v 1 - u 1 * v 0 = 0 := congrFun h 2
  funext i
  fin_cases i
  · change v 1 * u 2 - v 2 * u 1 = 0
    linear_combination -h0
  · change v 2 * u 0 - v 0 * u 2 = 0
    linear_combination -h1
  · change v 0 * u 1 - v 1 * u 0 = 0
    linear_combination -h2

/-- The linear algebra: three pairwise nonparallel tangents in the plane `c^⊥`. -/
theorem tsc_core (f : MvPolynomial (Fin 3) ℝ) {p c a₁ w₁ a₂ w₂ a₃ w₃ a w : Fin 3 → ℝ} (hc : c ≠ 0)
    (h12 : tscCross w₁ w₂ ≠ 0) (h13 : tscCross w₁ w₃ ≠ 0) (h23 : tscCross w₂ w₃ ≠ 0)
    (c1 : tscDot c a₁ = tscDot a₁ a₁) (t1 : tscDot c w₁ = 0) (l1 : tscDot w₁ w₁ = tscDot a₁ a₁)
    (c2 : tscDot c a₂ = tscDot a₂ a₂) (t2 : tscDot c w₂ = 0) (l2 : tscDot w₂ w₂ = tscDot a₂ a₂)
    (c3 : tscDot c a₃ = tscDot a₃ a₃) (t3 : tscDot c w₃ = 0) (l3 : tscDot w₃ w₃ = tscDot a₃ a₃)
    (l : tscDot w w = tscDot a a)
    (e1 : tscDot (tscGrad f p) w₁ = 0 ∧ tscDot (tscGrad f p) a₁ + tscHess f p w₁ w₁ = 0)
    (e2 : tscDot (tscGrad f p) w₂ = 0 ∧ tscDot (tscGrad f p) a₂ + tscHess f p w₂ w₂ = 0)
    (e3 : tscDot (tscGrad f p) w₃ = 0 ∧ tscDot (tscGrad f p) a₃ + tscHess f p w₃ w₃ = 0)
    (e : tscDot (tscGrad f p) w = 0 ∧ tscDot (tscGrad f p) a + tscHess f p w w = 0)
    (hne : ¬ (tscDot c a = tscDot a a ∧ tscDot c w = 0)) : tscGrad f p = 0 := by
  have hcc : tscDot c c ≠ 0 := fun h => hc (tscDot_self_eq_zero h)
  -- the gradient is a multiple of `c`
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, ∀ i, tscGrad f p i = lam * c i := by
    refine ⟨tscDot (tscGrad f p) c / tscDot c c, ?_⟩
    set lam := tscDot (tscGrad f p) c / tscDot c c with hl
    have hl' : lam * tscDot c c = tscDot (tscGrad f p) c := by rw [hl]; field_simp
    have hv : tscDot c (fun i => tscGrad f p i - lam * c i) = 0 := by
      simp only [tscDot] at *; linear_combination -hl'
    obtain ⟨α, β, h⟩ := tsc_span_perp hc h12 t1 t2 hv
    have hz : (fun i => tscGrad f p i - lam * c i) = 0 := by
      apply tscDot_self_eq_zero
      have k1 := e1.1
      have k2 := e2.1
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      simp only [tscDot] at *
      linear_combination (tscGrad f p 0 - lam * c 0) * h0 + (tscGrad f p 1 - lam * c 1) * h1
        + (tscGrad f p 2 - lam * c 2) * h2 + α * k1 + β * k2 - lam * α * t1 - lam * β * t2
    intro i
    have := congrFun hz i
    simp only [Pi.zero_apply] at this
    linarith
  have hL : ∀ x, tscDot (tscGrad f p) x = lam * tscDot c x := by
    intro x
    simp only [tscDot, hlam]; ring
  have q1 : tscHess f p w₁ w₁ = -lam * tscDot w₁ w₁ := by
    have := e1.2
    rw [hL, c1, ← l1] at this; linarith
  have q2 : tscHess f p w₂ w₂ = -lam * tscDot w₂ w₂ := by
    have := e2.2
    rw [hL, c2, ← l2] at this; linarith
  have q3 : tscHess f p w₃ w₃ = -lam * tscDot w₃ w₃ := by
    have := e3.2
    rw [hL, c3, ← l3] at this; linarith
  have dcomb : ∀ (x : Fin 3 → ℝ) (α β : ℝ), (∀ i, x i = α * w₁ i + β * w₂ i) →
      tscDot x x = α ^ 2 * tscDot w₁ w₁ + β ^ 2 * tscDot w₂ w₂ + α * β * (2 * tscDot w₁ w₂) := by
    intro x α β h
    simp only [tscDot, h]; ring
  -- the mixed term vanishes because of the third circle
  have hmix : tscHess f p w₁ w₂ + tscHess f p w₂ w₁ + lam * (2 * tscDot w₁ w₂) = 0 := by
    obtain ⟨α, β, h⟩ := tsc_span_perp hc h12 t1 t2 t3
    have hα : α ≠ 0 := by
      rintro rfl
      apply h23
      funext i
      fin_cases i
      · change w₂ 1 * w₃ 2 - w₂ 2 * w₃ 1 = 0
        rw [h 1, h 2]; ring
      · change w₂ 2 * w₃ 0 - w₂ 0 * w₃ 2 = 0
        rw [h 0, h 2]; ring
      · change w₂ 0 * w₃ 1 - w₂ 1 * w₃ 0 = 0
        rw [h 0, h 1]; ring
    have hβ : β ≠ 0 := by
      rintro rfl
      apply h13
      funext i
      fin_cases i
      · change w₁ 1 * w₃ 2 - w₁ 2 * w₃ 1 = 0
        rw [h 1, h 2]; ring
      · change w₁ 2 * w₃ 0 - w₁ 0 * w₃ 2 = 0
        rw [h 0, h 2]; ring
      · change w₁ 0 * w₃ 1 - w₁ 1 * w₃ 0 = 0
        rw [h 0, h 1]; ring
    have k1 := tscHess_comb f p w₁ w₂ w₃ α β h
    rw [q1, q2, q3, dcomb w₃ α β h] at k1
    have k2 : α * β * (tscHess f p w₁ w₂ + tscHess f p w₂ w₁ + lam * (2 * tscDot w₁ w₂)) = 0 := by
      linear_combination -k1
    exact (mul_eq_zero.mp k2).resolve_left (mul_ne_zero hα hβ)
  -- the exceptional circle
  have hlam0 : lam = 0 := by
    by_contra hl
    apply hne
    have hw : tscDot c w = 0 := by
      have := e.1
      rw [hL] at this
      exact (mul_eq_zero.mp this).resolve_left hl
    refine ⟨?_, hw⟩
    obtain ⟨α, β, h⟩ := tsc_span_perp hc h12 t1 t2 hw
    have k1 := tscHess_comb f p w₁ w₂ w α β h
    have k2 := e.2
    have k3 := dcomb w α β h
    rw [hL, k1, q1, q2] at k2
    have k4 : lam * (tscDot c a - tscDot a a) = 0 := by
      rw [← l, k3]
      linear_combination k2 - α * β * hmix
    exact sub_eq_zero.mp ((mul_eq_zero.mp k4).resolve_left hl)
  funext i
  rw [hlam i, hlam0, zero_mul, Pi.zero_apply]

theorem tsc_three_of_encard {α : Type} {s : Set α} (h : 3 ≤ s.encard) :
    ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨t, hts, ht⟩ := Set.exists_subset_encard_eq h
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.mp ht
  exact ⟨x, hts (by simp), y, hts (by simp), z, hts (by simp), hxy, hxz, hyz⟩

end Mo74165Changed

open OMA.S_mo_74165 Mo74165Changed MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_74165.main := by
  intro f _ p b center radius circles exception hbp _ hexc hcard hall hsph hnot
  obtain ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, n12, n13, n23⟩ := tsc_three_of_encard hcard
  have hdat : ∀ s ∈ circles, ∃ a n w, TscCircle p s a n w := fun s hs =>
    tscCircle_exists (hall s hs).1 (hall s hs).2.1
  have hcond : ∀ s ∈ circles, ∀ a n w, TscCircle p s a n w →
      tscDot (tscGrad f p) w = 0 ∧ tscDot (tscGrad f p) a + tscHess f p w w = 0 := fun s hs a n w D =>
    tsc_circle_conditions f p a w (fun t => (hall s hs).2.2 _ (D.param t))
  -- the common sphere relative to `p`
  have hpS : (p 0 - center 0) ^ 2 + (p 1 - center 1) ^ 2 + (p 2 - center 2) ^ 2 = radius ^ 2 := by
    have h : ∑ i, (p i - center i) ^ 2 = radius ^ 2 := (hsph s₁ hs₁).2 (hall s₁ hs₁.1).2.1
    rwa [Fin.sum_univ_three] at h
  have hS : ∀ x : Fin 3 → ℝ, x ∈ Sphere center radius ↔
      tscDot (fun i => x i - p i) (fun i => x i - p i)
        = 2 * tscDot (fun i => center i - p i) (fun i => x i - p i) := by
    intro x
    change (∑ i, (x i - center i) ^ 2 = radius ^ 2) ↔ _
    rw [Fin.sum_univ_three]
    simp only [tscDot]
    constructor
    · intro h
      linear_combination h - hpS
    · intro h
      linear_combination h + hpS
  have hcb : tscDot (fun i => center i - p i) (fun i => b i - p i) ≠ 0 := by
    intro h
    have h1 := (hS b).mp ((hsph s₁ hs₁).2 (hsph s₁ hs₁).1)
    rw [h, mul_zero] at h1
    apply hbp
    funext i
    have h2 := congrFun (tscDot_self_eq_zero h1) i
    simp only [Pi.zero_apply] at h2
    linarith
  have hc0 : (fun i => center i - p i) ≠ 0 := by
    intro h
    apply hcb
    rw [h]
    simp only [tscDot, Pi.zero_apply, zero_mul, add_zero]
  have hon : ∀ s ∈ circles \ {exception}, ∀ a n w, TscCircle p s a n w →
      tscDot (fun i => center i - p i) a = tscDot a a ∧ tscDot (fun i => center i - p i) w = 0 :=
    fun s hs a n w D => D.on_sphere (fun x hx => (hS x).mp ((hsph s hs).2 hx))
  have hpar : ∀ s ∈ circles \ {exception}, ∀ s' ∈ circles \ {exception}, s ≠ s' →
      ∀ a n w a' n' w', TscCircle p s a n w → TscCircle p s' a' n' w' → tscCross w w' ≠ 0 := by
    intro s hs s' hs' hne a n w a' n' w' D D' h
    obtain ⟨h1, h2⟩ := hon s hs a n w D
    obtain ⟨h1', h2'⟩ := hon s' hs' a' n' w' D'
    have hb := ((D.mem b).mp (hsph s hs).1).2
    have hb' := ((D'.mem b).mp (hsph s' hs').1).2
    exact hne (Set.Subset.antisymm
      (tsc_sub_of_parallel D D' h1 h2 h1' h2' hcb hb hb' h)
      (tsc_sub_of_parallel D' D h1' h2' h1 h2 hcb hb' hb (tscCross_swap h)))
  obtain ⟨a₁, m₁, w₁, D₁⟩ := hdat s₁ hs₁.1
  obtain ⟨a₂, m₂, w₂, D₂⟩ := hdat s₂ hs₂.1
  obtain ⟨a₃, m₃, w₃, D₃⟩ := hdat s₃ hs₃.1
  obtain ⟨a, m, w, D⟩ := hdat exception hexc
  have hgr : tscGrad f p = 0 := by
    refine tsc_core f hc0 (hpar _ hs₁ _ hs₂ n12 _ _ _ _ _ _ D₁ D₂)
      (hpar _ hs₁ _ hs₃ n13 _ _ _ _ _ _ D₁ D₃) (hpar _ hs₂ _ hs₃ n23 _ _ _ _ _ _ D₂ D₃)
      (hon _ hs₁ _ _ _ D₁).1 (hon _ hs₁ _ _ _ D₁).2 D₁.ww
      (hon _ hs₂ _ _ _ D₂).1 (hon _ hs₂ _ _ _ D₂).2 D₂.ww
      (hon _ hs₃ _ _ _ D₃).1 (hon _ hs₃ _ _ _ D₃).2 D₃.ww D.ww
      (hcond _ hs₁.1 _ _ _ D₁) (hcond _ hs₂.1 _ _ _ D₂) (hcond _ hs₃.1 _ _ _ D₃)
      (hcond _ hexc _ _ _ D) ?_
    rintro ⟨h1, h2⟩
    apply hnot
    intro x hx
    obtain ⟨hx1, hx2⟩ := (D.mem x).mp hx
    rw [hS x, hx1, D.sub_iff h1 h2 x hx2]
  intro i
  exact congrFun hgr i
