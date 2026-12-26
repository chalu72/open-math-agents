import OMAStatements.S_mo_463152

import Mathlib

/-!
# A surjective harmonic map from ℝ³ to the sphere that is smooth everywhere

u is the inverse stereographic projection of f(z) = z + 1/z, z = x₀ + i x₁, independent of x₂. With x = x₀,
y = x₁, r = x² + y²: u = (N0, N1, N2) / D, N0 = 2x(r + 1), N1 = 2y(r - 1), N2 = r² + 2x² - 2y² + 1 - r,
D = r² + 3x² - y² + 1 > 0.

The partial derivatives of the statement are one-variable derivatives in the directions 0 and 1 and vanish in
direction 2; first and second derivatives of N / D come from the quotient rule. After clearing D the equation
reduces to polynomial identities proved by `ring`; N0² + N1² + N2² = D² gives the sphere. Surjectivity: for
v = (a, b, c) with c = 1 take z = 0; otherwise solve (1 - c)(z² + 1) = (a + i b) z in ℂ.
-/

namespace Mo463152Corrected
open OMA.S_mo_463152

theorem p399_poly (c0 c1 c2 c3 c4 x : ℝ) :
    HasDerivAt (fun t : ℝ => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4)
      (c1 + 2 * c2 * x + 3 * c3 * x ^ 2 + 4 * c4 * x ^ 3) x := by
  have h2 := (hasDerivAt_pow 2 x).const_mul c2
  have h3 := (hasDerivAt_pow 3 x).const_mul c3
  have h4 := (hasDerivAt_pow 4 x).const_mul c4
  have h := (((((hasDerivAt_id' x).const_mul c1).const_add c0).add h2).add h3).add h4
  refine h.congr_deriv ?_
  norm_num
  ring

theorem p399_q1 (N D : ℝ → ℝ) (N1 D1 x : ℝ) (hN : HasDerivAt N N1 x) (hD : HasDerivAt D D1 x)
    (h : D x ≠ 0) :
    HasDerivAt (fun t : ℝ => N t / D t) ((N1 * D x - N x * D1) / (D x * D x)) x := by
  refine (hN.fun_div hD h).congr_deriv ?_
  rw [sq]

theorem p399_q2 (N N1 D D1 : ℝ → ℝ) (N2 D2 x : ℝ) (hN : HasDerivAt N (N1 x) x)
    (hD : HasDerivAt D (D1 x) x) (hN1 : HasDerivAt N1 N2 x) (hD1 : HasDerivAt D1 D2 x)
    (h : D x ≠ 0) :
    HasDerivAt (fun t : ℝ => (N1 t * D t - N t * D1 t) / (D t * D t))
      (((N2 * D x - N x * D2) * (D x * D x) - (N1 x * D x - N x * D1 x) * (2 * D x * D1 x)) /
        ((D x * D x) * (D x * D x))) x := by
  have hM : HasDerivAt (fun t : ℝ => N1 t * D t - N t * D1 t)
      (N2 * D x + N1 x * D1 x - (N1 x * D1 x + N x * D2)) x := (hN1.mul hD).sub (hN.mul hD1)
  have hDD : HasDerivAt (fun t : ℝ => D t * D t) (D1 x * D x + D x * D1 x) x := hD.mul hD
  refine (hM.fun_div hDD (mul_ne_zero h h)).congr_deriv ?_
  rw [sq]
  congr 1
  ring

theorem p399_pd0 (G Gx : ℝ → ℝ → ℝ) (h : ∀ x y : ℝ, HasDerivAt (fun t : ℝ => G t y) (Gx x y) x) :
    OMA.S_mo_463152.partialD (fun p : Fin 3 → ℝ => G (p 0) (p 1)) 0 =
      fun p : Fin 3 → ℝ => Gx (p 0) (p 1) := by
  funext p
  unfold OMA.S_mo_463152.partialD
  have e : (fun t : ℝ => (fun p : Fin 3 → ℝ => G (p 0) (p 1)) (Function.update p 0 t)) =
      fun t : ℝ => G t (p 1) := by
    funext t
    simp only [Function.update_self, Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide)]
  rw [e]
  exact (h (p 0) (p 1)).deriv

theorem p399_pd1 (G Gy : ℝ → ℝ → ℝ) (h : ∀ x y : ℝ, HasDerivAt (fun t : ℝ => G x t) (Gy x y) y) :
    OMA.S_mo_463152.partialD (fun p : Fin 3 → ℝ => G (p 0) (p 1)) 1 =
      fun p : Fin 3 → ℝ => Gy (p 0) (p 1) := by
  funext p
  unfold OMA.S_mo_463152.partialD
  have e : (fun t : ℝ => (fun p : Fin 3 → ℝ => G (p 0) (p 1)) (Function.update p 1 t)) =
      fun t : ℝ => G (p 0) t := by
    funext t
    simp only [Function.update_self, Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide)]
  rw [e]
  exact (h (p 0) (p 1)).deriv

theorem p399_pd2 (G : ℝ → ℝ → ℝ) :
    OMA.S_mo_463152.partialD (fun p : Fin 3 → ℝ => G (p 0) (p 1)) 2 =
      fun _p : Fin 3 → ℝ => (0 : ℝ) := by
  funext p
  unfold OMA.S_mo_463152.partialD
  have e : (fun t : ℝ => (fun p : Fin 3 → ℝ => G (p 0) (p 1)) (Function.update p 2 t)) =
      fun _t : ℝ => G (p 0) (p 1) := by
    funext t
    simp only [Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
      Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide)]
  rw [e]
  exact deriv_const _ _

theorem p399_root (a b s : ℝ) (hs : s ≠ 0) :
    ∃ z : ℂ, (s : ℂ) * (z * z + 1) = ((a : ℂ) + (b : ℂ) * Complex.I) * z := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq
    (((a : ℂ) + (b : ℂ) * Complex.I) ^ 2 - 4 * (s : ℂ) ^ 2) (n := 2) (by norm_num)
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  refine ⟨(((a : ℂ) + (b : ℂ) * Complex.I) + t) / (2 * (s : ℂ)), ?_⟩
  have hz : 2 * (s : ℂ) * ((((a : ℂ) + (b : ℂ) * Complex.I) + t) / (2 * (s : ℂ))) =
      ((a : ℂ) + (b : ℂ) * Complex.I) + t := by
    field_simp
  have h4 : (4 * (s : ℂ)) * ((s : ℂ) * ((((a : ℂ) + (b : ℂ) * Complex.I) + t) / (2 * (s : ℂ)) *
      ((((a : ℂ) + (b : ℂ) * Complex.I) + t) / (2 * (s : ℂ))) + 1)) =
      (4 * (s : ℂ)) * (((a : ℂ) + (b : ℂ) * Complex.I) *
        ((((a : ℂ) + (b : ℂ) * Complex.I) + t) / (2 * (s : ℂ)))) := by
    linear_combination (2 * (s : ℂ) * ((((a : ℂ) + (b : ℂ) * Complex.I) + t) / (2 * (s : ℂ))) + t -
      ((a : ℂ) + (b : ℂ) * Complex.I)) * hz + ht
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hsC) h4

theorem p399_root_real (a b s : ℝ) (hs : s ≠ 0) :
    ∃ X Y : ℝ, s * (X ^ 2 - Y ^ 2 + 1) = a * X - b * Y ∧ s * (2 * X * Y) = a * Y + b * X := by
  obtain ⟨z, hz⟩ := p399_root a b s hs
  have h1 := congrArg Complex.re hz
  have h2 := congrArg Complex.im hz
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at h1 h2
  exact ⟨z.re, z.im, by linear_combination h1, by linear_combination h2⟩

noncomputable def p399_D (x y : ℝ) : ℝ := 1 - y^2 + y^4 + 3*x^2 + 2*x^2*y^2 + x^4

noncomputable def p399_Dx (x y : ℝ) : ℝ := 6*x + 4*x*y^2 + 4*x^3

noncomputable def p399_Dxx (x y : ℝ) : ℝ := 6 + 4*y^2 + 12*x^2

noncomputable def p399_Dy (x y : ℝ) : ℝ := -2*y + 4*y^3 + 4*x^2*y

noncomputable def p399_Dyy (x y : ℝ) : ℝ := -2 + 12*y^2 + 4*x^2

noncomputable def p399_N0 (x y : ℝ) : ℝ := 2*x + 2*x*y^2 + 2*x^3

noncomputable def p399_N0x (x y : ℝ) : ℝ := 2 + 2*y^2 + 6*x^2

noncomputable def p399_N0xx (x _y : ℝ) : ℝ := 12*x

noncomputable def p399_N0y (x y : ℝ) : ℝ := 4*x*y

noncomputable def p399_N0yy (x _y : ℝ) : ℝ := 4*x

noncomputable def p399_N1 (x y : ℝ) : ℝ := -2*y + 2*y^3 + 2*x^2*y

noncomputable def p399_N1x (x y : ℝ) : ℝ := 4*x*y

noncomputable def p399_N1xx (_x y : ℝ) : ℝ := 4*y

noncomputable def p399_N1y (x y : ℝ) : ℝ := -2 + 6*y^2 + 2*x^2

noncomputable def p399_N1yy (_x y : ℝ) : ℝ := 12*y

noncomputable def p399_N2 (x y : ℝ) : ℝ := 1 - 3*y^2 + y^4 + x^2 + 2*x^2*y^2 + x^4

noncomputable def p399_N2x (x y : ℝ) : ℝ := 2*x + 4*x*y^2 + 4*x^3

noncomputable def p399_N2xx (x y : ℝ) : ℝ := 2 + 4*y^2 + 12*x^2

noncomputable def p399_N2y (x y : ℝ) : ℝ := -6*y + 4*y^3 + 4*x^2*y

noncomputable def p399_N2yy (x y : ℝ) : ℝ := -6 + 12*y^2 + 4*x^2

noncomputable def p399_K (x y : ℝ) : ℝ := 8 + 16*y^2 + 8*y^4 - 16*x^2 + 16*x^2*y^2 + 8*x^4

theorem p399_hDx (x y : ℝ) : HasDerivAt (fun t : ℝ => p399_D t y) (p399_Dx x y) x := by
  have h := p399_poly (1 - y^2 + y^4) (0) (3 + 2*y^2) (0) (1) x
  have e : (fun t : ℝ => p399_D t y) =
      fun t : ℝ => (1 - y^2 + y^4) + (0) * t + (3 + 2*y^2) * t ^ 2 + (0) * t ^ 3 + (1) * t ^ 4 := by
    funext t
    unfold p399_D
    ring
  rw [e]
  refine h.congr_deriv ?_
  unfold p399_Dx
  ring

theorem p399_hDxx (x y : ℝ) : HasDerivAt (fun t : ℝ => p399_Dx t y) (p399_Dxx x y) x := by
  have h := p399_poly (0) (6 + 4*y^2) (0) (4) (0) x
  have e : (fun t : ℝ => p399_Dx t y) =
      fun t : ℝ => (0) + (6 + 4*y^2) * t + (0) * t ^ 2 + (4) * t ^ 3 + (0) * t ^ 4 := by
    funext t
    unfold p399_Dx
    ring
  rw [e]
  refine h.congr_deriv ?_
  unfold p399_Dxx
  ring

theorem p399_hDy (x y : ℝ) : HasDerivAt (fun t : ℝ => p399_D x t) (p399_Dy x y) y := by
  have h := p399_poly (1 + 3*x^2 + x^4) (0) (-1 + 2*x^2) (0) (1) y
  have e : (fun t : ℝ => p399_D x t) =
      fun t : ℝ => (1 + 3*x^2 + x^4) + (0) * t + (-1 + 2*x^2) * t ^ 2 + (0) * t ^ 3 + (1) * t ^ 4 := by
    funext t
    unfold p399_D
    ring
  rw [e]
  refine h.congr_deriv ?_
  unfold p399_Dy
  ring

theorem p399_hDyy (x y : ℝ) : HasDerivAt (fun t : ℝ => p399_Dy x t) (p399_Dyy x y) y := by
  have h := p399_poly (0) (-2 + 4*x^2) (0) (4) (0) y
  have e : (fun t : ℝ => p399_Dy x t) =
      fun t : ℝ => (0) + (-2 + 4*x^2) * t + (0) * t ^ 2 + (4) * t ^ 3 + (0) * t ^ 4 := by
    funext t
    unfold p399_Dy
    ring
  rw [e]
  refine h.congr_deriv ?_
  unfold p399_Dyy
  ring

theorem p399_hN0x (x y : ℝ) : HasDerivAt (fun t : ℝ => p399_N0 t y) (p399_N0x x y) x := by
  have h := p399_poly (0) (2 + 2*y^2) (0) (2) (0) x
  have e : (fun t : ℝ => p399_N0 t y) =
      fun t : ℝ => (0) + (2 + 2*y^2) * t + (0) * t ^ 2 + (2) * t ^ 3 + (0) * t ^ 4 := by
    funext t
    unfold p399_N0
    ring
  rw [e]
  refine h.congr_deriv ?_
  unfold p399_N0x
  ring

theorem p399_hN0xx (x y : ℝ) : HasDerivAt (fun t : ℝ => p399_N0x t y) (p399_N0xx x y) x := by
  have h := p399_poly (2 + 2*y^2) (0) (6) (0) (0) x
  have e : (fun t : ℝ => p399_N0x t y) =
      fun t : ℝ => (2 + 2*y^2) + (0) * t + (6) * t ^ 2 + (0) * t ^ 3 + (0) * t ^ 4 := by
    funext t
    unfold p399_N0x
    ring
  rw [e]
  refine h.congr_deriv ?_
  unfold p399_N0xx
  ring

theorem p399_hN0y (x y : ℝ) : HasDerivAt (fun t : ℝ => p399_N0 x t) (p399_N0y x y) y := by
  have h := p399_poly (2*x + 2*x^3) (0) (2*x) (0) (0) y
  have e : (fun t : ℝ => p399_N0 x t) =
      fun t : ℝ => (2*x + 2*x^3) + (0) * t + (2*x) * t ^ 2 + (0) * t ^ 3 + (0) * t ^ 4 := by
    funext t
    unfold p399_N0
    ring
  rw [e]
  refine h.congr_deriv ?_
  unfold p399_N0y
  ring

theorem p399_hN0yy (x y : ℝ) : HasDerivAt (fun t : ℝ => p399_N0y x t) (p399_N0yy x y) y := by
  have h := p399_poly (0) (4*x) (0) (0) (0) y
  have e : (fun t : ℝ => p399_N0y x t) =
      fun t : ℝ => (0) + (4*x) * t + (0) * t ^ 2 + (0) * t ^ 3 + (0) * t ^ 4 := by
    funext t
    unfold p399_N0y
    ring
  rw [e]
  refine h.congr_deriv ?_
  unfold p399_N0yy
  ring

theorem p399_hN1x (x y : ℝ) : HasDerivAt (fun t : ℝ => p399_N1 t y) (p399_N1x x y) x := by
  have h := p399_poly (-2*y + 2*y^3) (0) (2*y) (0) (0) x
  have e : (fun t : ℝ => p399_N1 t y) =
      fun t : ℝ => (-2*y + 2*y^3) + (0) * t + (2*y) * t ^ 2 + (0) * t ^ 3 + (0) * t ^ 4 := by
    funext t
    unfold p399_N1
    ring
  rw [e]
  refine h.congr_deriv ?_
  unfold p399_N1x
  ring

theorem p399_hN1xx (x y : ℝ) : HasDerivAt (fun t : ℝ => p399_N1x t y) (p399_N1xx x y) x := by
  have h := p399_poly (0) (4*y) (0) (0) (0) x
  have e : (fun t : ℝ => p399_N1x t y) =
      fun t : ℝ => (0) + (4*y) * t + (0) * t ^ 2 + (0) * t ^ 3 + (0) * t ^ 4 := by
    funext t
    unfold p399_N1x
    ring
  rw [e]
  refine h.congr_deriv ?_
  unfold p399_N1xx
  ring

theorem p399_hN1y (x y : ℝ) : HasDerivAt (fun t : ℝ => p399_N1 x t) (p399_N1y x y) y := by
  have h := p399_poly (0) (-2 + 2*x^2) (0) (2) (0) y
  have e : (fun t : ℝ => p399_N1 x t) =
      fun t : ℝ => (0) + (-2 + 2*x^2) * t + (0) * t ^ 2 + (2) * t ^ 3 + (0) * t ^ 4 := by
    funext t
    unfold p399_N1
    ring
  rw [e]
  refine h.congr_deriv ?_
  unfold p399_N1y
  ring

theorem p399_hN1yy (x y : ℝ) : HasDerivAt (fun t : ℝ => p399_N1y x t) (p399_N1yy x y) y := by
  have h := p399_poly (-2 + 2*x^2) (0) (6) (0) (0) y
  have e : (fun t : ℝ => p399_N1y x t) =
      fun t : ℝ => (-2 + 2*x^2) + (0) * t + (6) * t ^ 2 + (0) * t ^ 3 + (0) * t ^ 4 := by
    funext t
    unfold p399_N1y
    ring
  rw [e]
  refine h.congr_deriv ?_
  unfold p399_N1yy
  ring

theorem p399_hN2x (x y : ℝ) : HasDerivAt (fun t : ℝ => p399_N2 t y) (p399_N2x x y) x := by
  have h := p399_poly (1 - 3*y^2 + y^4) (0) (1 + 2*y^2) (0) (1) x
  have e : (fun t : ℝ => p399_N2 t y) =
      fun t : ℝ => (1 - 3*y^2 + y^4) + (0) * t + (1 + 2*y^2) * t ^ 2 + (0) * t ^ 3 + (1) * t ^ 4 := by
    funext t
    unfold p399_N2
    ring
  rw [e]
  refine h.congr_deriv ?_
  unfold p399_N2x
  ring

theorem p399_hN2xx (x y : ℝ) : HasDerivAt (fun t : ℝ => p399_N2x t y) (p399_N2xx x y) x := by
  have h := p399_poly (0) (2 + 4*y^2) (0) (4) (0) x
  have e : (fun t : ℝ => p399_N2x t y) =
      fun t : ℝ => (0) + (2 + 4*y^2) * t + (0) * t ^ 2 + (4) * t ^ 3 + (0) * t ^ 4 := by
    funext t
    unfold p399_N2x
    ring
  rw [e]
  refine h.congr_deriv ?_
  unfold p399_N2xx
  ring

theorem p399_hN2y (x y : ℝ) : HasDerivAt (fun t : ℝ => p399_N2 x t) (p399_N2y x y) y := by
  have h := p399_poly (1 + x^2 + x^4) (0) (-3 + 2*x^2) (0) (1) y
  have e : (fun t : ℝ => p399_N2 x t) =
      fun t : ℝ => (1 + x^2 + x^4) + (0) * t + (-3 + 2*x^2) * t ^ 2 + (0) * t ^ 3 + (1) * t ^ 4 := by
    funext t
    unfold p399_N2
    ring
  rw [e]
  refine h.congr_deriv ?_
  unfold p399_N2y
  ring

theorem p399_hN2yy (x y : ℝ) : HasDerivAt (fun t : ℝ => p399_N2y x t) (p399_N2yy x y) y := by
  have h := p399_poly (0) (-6 + 4*x^2) (0) (4) (0) y
  have e : (fun t : ℝ => p399_N2y x t) =
      fun t : ℝ => (0) + (-6 + 4*x^2) * t + (0) * t ^ 2 + (4) * t ^ 3 + (0) * t ^ 4 := by
    funext t
    unfold p399_N2y
    ring
  rw [e]
  refine h.congr_deriv ?_
  unfold p399_N2yy
  ring

noncomputable def p399_N : Fin 3 → ℝ → ℝ → ℝ
  | 0 => p399_N0
  | 1 => p399_N1
  | 2 => p399_N2

noncomputable def p399_Nx : Fin 3 → ℝ → ℝ → ℝ
  | 0 => p399_N0x
  | 1 => p399_N1x
  | 2 => p399_N2x

noncomputable def p399_Nxx : Fin 3 → ℝ → ℝ → ℝ
  | 0 => p399_N0xx
  | 1 => p399_N1xx
  | 2 => p399_N2xx

noncomputable def p399_Ny : Fin 3 → ℝ → ℝ → ℝ
  | 0 => p399_N0y
  | 1 => p399_N1y
  | 2 => p399_N2y

noncomputable def p399_Nyy : Fin 3 → ℝ → ℝ → ℝ
  | 0 => p399_N0yy
  | 1 => p399_N1yy
  | 2 => p399_N2yy

theorem p399_hNx : ∀ (a : Fin 3) (x y : ℝ), HasDerivAt (fun t : ℝ => p399_N a t y) (p399_Nx a x y) x
  | 0 => p399_hN0x
  | 1 => p399_hN1x
  | 2 => p399_hN2x

theorem p399_hNxx : ∀ (a : Fin 3) (x y : ℝ), HasDerivAt (fun t : ℝ => p399_Nx a t y) (p399_Nxx a x y) x
  | 0 => p399_hN0xx
  | 1 => p399_hN1xx
  | 2 => p399_hN2xx

theorem p399_hNy : ∀ (a : Fin 3) (x y : ℝ), HasDerivAt (fun t : ℝ => p399_N a x t) (p399_Ny a x y) y
  | 0 => p399_hN0y
  | 1 => p399_hN1y
  | 2 => p399_hN2y

theorem p399_hNyy : ∀ (a : Fin 3) (x y : ℝ), HasDerivAt (fun t : ℝ => p399_Ny a x t) (p399_Nyy a x y) y
  | 0 => p399_hN0yy
  | 1 => p399_hN1yy
  | 2 => p399_hN2yy

theorem p399_D_pos (x y : ℝ) : 0 < p399_D x y := by
  unfold p399_D
  nlinarith [sq_nonneg (y ^ 2 - 1 / 2), sq_nonneg x, sq_nonneg (x * y), sq_nonneg (x ^ 2)]

theorem p399_D_ne (x y : ℝ) : p399_D x y ≠ 0 := ne_of_gt (p399_D_pos x y)

noncomputable def p399_G (a : Fin 3) (x y : ℝ) : ℝ := p399_N a x y / p399_D x y

noncomputable def p399_Gx (a : Fin 3) (x y : ℝ) : ℝ :=
  (p399_Nx a x y * p399_D x y - p399_N a x y * p399_Dx x y) / (p399_D x y * p399_D x y)

noncomputable def p399_Gy (a : Fin 3) (x y : ℝ) : ℝ :=
  (p399_Ny a x y * p399_D x y - p399_N a x y * p399_Dy x y) / (p399_D x y * p399_D x y)

noncomputable def p399_Gxx (a : Fin 3) (x y : ℝ) : ℝ :=
  ((p399_Nxx a x y * p399_D x y - p399_N a x y * p399_Dxx x y) * (p399_D x y * p399_D x y) -
    (p399_Nx a x y * p399_D x y - p399_N a x y * p399_Dx x y) * (2 * p399_D x y * p399_Dx x y)) /
      ((p399_D x y * p399_D x y) * (p399_D x y * p399_D x y))

noncomputable def p399_Gyy (a : Fin 3) (x y : ℝ) : ℝ :=
  ((p399_Nyy a x y * p399_D x y - p399_N a x y * p399_Dyy x y) * (p399_D x y * p399_D x y) -
    (p399_Ny a x y * p399_D x y - p399_N a x y * p399_Dy x y) * (2 * p399_D x y * p399_Dy x y)) /
      ((p399_D x y * p399_D x y) * (p399_D x y * p399_D x y))

theorem p399_hGx (a : Fin 3) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => p399_G a t y) (p399_Gx a x y) x :=
  p399_q1 (fun t : ℝ => p399_N a t y) (fun t : ℝ => p399_D t y) (p399_Nx a x y) (p399_Dx x y) x
    (p399_hNx a x y) (p399_hDx x y) (p399_D_ne x y)

theorem p399_hGy (a : Fin 3) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => p399_G a x t) (p399_Gy a x y) y :=
  p399_q1 (fun t : ℝ => p399_N a x t) (fun t : ℝ => p399_D x t) (p399_Ny a x y) (p399_Dy x y) y
    (p399_hNy a x y) (p399_hDy x y) (p399_D_ne x y)

theorem p399_hGxx (a : Fin 3) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => p399_Gx a t y) (p399_Gxx a x y) x :=
  p399_q2 (fun t : ℝ => p399_N a t y) (fun t : ℝ => p399_Nx a t y) (fun t : ℝ => p399_D t y)
    (fun t : ℝ => p399_Dx t y) (p399_Nxx a x y) (p399_Dxx x y) x
    (p399_hNx a x y) (p399_hDx x y) (p399_hNxx a x y) (p399_hDxx x y) (p399_D_ne x y)

theorem p399_hGyy (a : Fin 3) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => p399_Gy a x t) (p399_Gyy a x y) y :=
  p399_q2 (fun t : ℝ => p399_N a x t) (fun t : ℝ => p399_Ny a x t) (fun t : ℝ => p399_D x t)
    (fun t : ℝ => p399_Dy x t) (p399_Nyy a x y) (p399_Dyy x y) y
    (p399_hNy a x y) (p399_hDy x y) (p399_hNyy a x y) (p399_hDyy x y) (p399_D_ne x y)

/-- The witness: inverse stereographic projection of `z + 1/z`, `z = x 0 + i x 1`. -/
noncomputable def p399_u (p : Fin 3 → ℝ) : Fin 3 → ℝ := fun a => p399_G a (p 0) (p 1)

theorem p399_pu0 (a : Fin 3) :
    OMA.S_mo_463152.partialD (fun y : Fin 3 → ℝ => p399_u y a) 0 =
      fun p : Fin 3 → ℝ => p399_Gx a (p 0) (p 1) :=
  p399_pd0 (p399_G a) (p399_Gx a) (p399_hGx a)

theorem p399_pu00 (a : Fin 3) :
    OMA.S_mo_463152.partialD (fun p : Fin 3 → ℝ => p399_Gx a (p 0) (p 1)) 0 =
      fun p : Fin 3 → ℝ => p399_Gxx a (p 0) (p 1) :=
  p399_pd0 (p399_Gx a) (p399_Gxx a) (p399_hGxx a)

theorem p399_pu1 (a : Fin 3) :
    OMA.S_mo_463152.partialD (fun y : Fin 3 → ℝ => p399_u y a) 1 =
      fun p : Fin 3 → ℝ => p399_Gy a (p 0) (p 1) :=
  p399_pd1 (p399_G a) (p399_Gy a) (p399_hGy a)

theorem p399_pu11 (a : Fin 3) :
    OMA.S_mo_463152.partialD (fun p : Fin 3 → ℝ => p399_Gy a (p 0) (p 1)) 1 =
      fun p : Fin 3 → ℝ => p399_Gyy a (p 0) (p 1) :=
  p399_pd1 (p399_Gy a) (p399_Gyy a) (p399_hGyy a)

theorem p399_pu2 (a : Fin 3) :
    OMA.S_mo_463152.partialD (fun y : Fin 3 → ℝ => p399_u y a) 2 =
      fun _p : Fin 3 → ℝ => (0 : ℝ) :=
  p399_pd2 (p399_G a)

theorem p399_pz :
    OMA.S_mo_463152.partialD (fun _p : Fin 3 → ℝ => (0 : ℝ)) 2 = fun _p : Fin 3 → ℝ => (0 : ℝ) :=
  p399_pd2 (fun _ _ => (0 : ℝ))

theorem p399_E0 (x y : ℝ) :
    p399_N 0 x y ^ 2 + p399_N 1 x y ^ 2 + p399_N 2 x y ^ 2 = p399_D x y ^ 2 := by
  simp only [p399_N, p399_N0, p399_N1, p399_N2, p399_D]
  ring

theorem p399_E1 (x y : ℝ) :
    (p399_Nx 0 x y * p399_D x y - p399_N 0 x y * p399_Dx x y) ^ 2 + (p399_Nx 1 x y * p399_D x y - p399_N 1 x y * p399_Dx x y) ^ 2 + (p399_Nx 2 x y * p399_D x y - p399_N 2 x y * p399_Dx x y) ^ 2 +
    (p399_Ny 0 x y * p399_D x y - p399_N 0 x y * p399_Dy x y) ^ 2 + (p399_Ny 1 x y * p399_D x y - p399_N 1 x y * p399_Dy x y) ^ 2 + (p399_Ny 2 x y * p399_D x y - p399_N 2 x y * p399_Dy x y) ^ 2 =
      p399_D x y ^ 2 * p399_K x y := by
  simp only [p399_N, p399_Nx, p399_Ny, p399_N0, p399_N0x, p399_N0y, p399_N1, p399_N1x, p399_N1y, p399_N2, p399_N2x, p399_N2y, p399_D, p399_Dx, p399_Dy, p399_K]
  ring

theorem p399_E2 : ∀ (a : Fin 3) (x y : ℝ),
    (p399_Nxx a x y * p399_D x y ^ 2 - p399_N a x y * p399_D x y * p399_Dxx x y - 2 * p399_Nx a x y * p399_D x y * p399_Dx x y + 2 * p399_N a x y * p399_Dx x y ^ 2) +
    (p399_Nyy a x y * p399_D x y ^ 2 - p399_N a x y * p399_D x y * p399_Dyy x y - 2 * p399_Ny a x y * p399_D x y * p399_Dy x y + 2 * p399_N a x y * p399_Dy x y ^ 2) +
      p399_K x y * p399_N a x y = 0
  | 0, x, y => by
    simp only [p399_N, p399_Nx, p399_Nxx, p399_Ny, p399_Nyy, p399_N0, p399_N0x, p399_N0xx, p399_N0y, p399_N0yy, p399_D, p399_Dx, p399_Dxx, p399_Dy, p399_Dyy, p399_K]
    ring
  | 1, x, y => by
    simp only [p399_N, p399_Nx, p399_Nxx, p399_Ny, p399_Nyy, p399_N1, p399_N1x, p399_N1xx, p399_N1y, p399_N1yy, p399_D, p399_Dx, p399_Dxx, p399_Dy, p399_Dyy, p399_K]
    ring
  | 2, x, y => by
    simp only [p399_N, p399_Nx, p399_Nxx, p399_Ny, p399_Nyy, p399_N2, p399_N2x, p399_N2xx, p399_N2y, p399_N2yy, p399_D, p399_Dx, p399_Dxx, p399_Dy, p399_Dyy, p399_K]
    ring

theorem p399_alg_abs (n nx nxx ny nyy d dx dxx dy dyy k n0 n0x n0y n1 n1x n1y n2 n2x n2y : ℝ)
    (hd : d ≠ 0)
    (E1 : (n0x * d - n0 * dx) ^ 2 + (n1x * d - n1 * dx) ^ 2 + (n2x * d - n2 * dx) ^ 2 +
      (n0y * d - n0 * dy) ^ 2 + (n1y * d - n1 * dy) ^ 2 + (n2y * d - n2 * dy) ^ 2 = d ^ 2 * k)
    (E2 : (nxx * d ^ 2 - n * d * dxx - 2 * nx * d * dx + 2 * n * dx ^ 2) +
      (nyy * d ^ 2 - n * d * dyy - 2 * ny * d * dy + 2 * n * dy ^ 2) + k * n = 0) :
    ((nxx * d - n * dxx) * (d * d) - (nx * d - n * dx) * (2 * d * dx)) / ((d * d) * (d * d)) +
      ((nyy * d - n * dyy) * (d * d) - (ny * d - n * dy) * (2 * d * dy)) / ((d * d) * (d * d)) +
      (((n0x * d - n0 * dx) / (d * d)) ^ 2 + ((n1x * d - n1 * dx) / (d * d)) ^ 2 +
        ((n2x * d - n2 * dx) / (d * d)) ^ 2 + ((n0y * d - n0 * dy) / (d * d)) ^ 2 +
        ((n1y * d - n1 * dy) / (d * d)) ^ 2 + ((n2y * d - n2 * dy) / (d * d)) ^ 2) * (n / d) = 0 := by
  have key : ((nxx * d - n * dxx) * (d * d) - (nx * d - n * dx) * (2 * d * dx)) / ((d * d) * (d * d)) +
      ((nyy * d - n * dyy) * (d * d) - (ny * d - n * dy) * (2 * d * dy)) / ((d * d) * (d * d)) +
      (((n0x * d - n0 * dx) / (d * d)) ^ 2 + ((n1x * d - n1 * dx) / (d * d)) ^ 2 +
        ((n2x * d - n2 * dx) / (d * d)) ^ 2 + ((n0y * d - n0 * dy) / (d * d)) ^ 2 +
        ((n1y * d - n1 * dy) / (d * d)) ^ 2 + ((n2y * d - n2 * dy) / (d * d)) ^ 2) * (n / d) =
      ((nxx * d ^ 2 - n * d * dxx - 2 * nx * d * dx + 2 * n * dx ^ 2) +
        (nyy * d ^ 2 - n * d * dyy - 2 * ny * d * dy + 2 * n * dy ^ 2) + k * n) / d ^ 3 +
      ((n0x * d - n0 * dx) ^ 2 + (n1x * d - n1 * dx) ^ 2 + (n2x * d - n2 * dx) ^ 2 +
        (n0y * d - n0 * dy) ^ 2 + (n1y * d - n1 * dy) ^ 2 + (n2y * d - n2 * dy) ^ 2 - d ^ 2 * k) *
        n / d ^ 5 := by
    field_simp
    ring
  rw [key, E2, sub_eq_zero.mpr E1, zero_div, zero_mul, zero_div, add_zero]

theorem p399_alg (a : Fin 3) (x y : ℝ) :
    p399_Gxx a x y + p399_Gyy a x y +
      (p399_Gx 0 x y ^ 2 + p399_Gx 1 x y ^ 2 + p399_Gx 2 x y ^ 2 + p399_Gy 0 x y ^ 2 +
        p399_Gy 1 x y ^ 2 + p399_Gy 2 x y ^ 2) * p399_G a x y = 0 :=
  p399_alg_abs (p399_N a x y) (p399_Nx a x y) (p399_Nxx a x y) (p399_Ny a x y) (p399_Nyy a x y)
    (p399_D x y) (p399_Dx x y) (p399_Dxx x y) (p399_Dy x y) (p399_Dyy x y) (p399_K x y)
    (p399_N 0 x y) (p399_Nx 0 x y) (p399_Ny 0 x y) (p399_N 1 x y) (p399_Nx 1 x y) (p399_Ny 1 x y)
    (p399_N 2 x y) (p399_Nx 2 x y) (p399_Ny 2 x y) (p399_D_ne x y) (p399_E1 x y) (p399_E2 a x y)

/-- The harmonic map equation of the statement, at every point. -/
theorem p399_eq (a : Fin 3) (x : Fin 3 → ℝ) :
    (∑ i, OMA.S_mo_463152.partialD (OMA.S_mo_463152.partialD (fun y => p399_u y a) i) i x) +
      (∑ i, ∑ b, (OMA.S_mo_463152.partialD (fun y => p399_u y b) i x) ^ 2) * p399_u x a = 0 := by
  simp only [Fin.sum_univ_three, p399_pu0, p399_pu00, p399_pu1, p399_pu11, p399_pu2, p399_pz]
  have h := p399_alg a (x 0) (x 1)
  have hu : p399_u x a = p399_G a (x 0) (x 1) := rfl
  rw [hu]
  linear_combination h

theorem p399_sphere (x : Fin 3 → ℝ) : ∑ a, (p399_u x a) ^ 2 = 1 := by
  rw [Fin.sum_univ_three]
  have hD := p399_D_ne (x 0) (x 1)
  have h := p399_E0 (x 0) (x 1)
  show (p399_N 0 (x 0) (x 1) / p399_D (x 0) (x 1)) ^ 2 +
    (p399_N 1 (x 0) (x 1) / p399_D (x 0) (x 1)) ^ 2 +
    (p399_N 2 (x 0) (x 1) / p399_D (x 0) (x 1)) ^ 2 = 1
  rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, h, div_self (pow_ne_zero 2 hD)]

theorem p399_cdD : ContDiff ℝ ⊤ (fun p : Fin 3 → ℝ => p399_D (p 0) (p 1)) := by
  unfold p399_D
  fun_prop

theorem p399_cdN : ∀ a : Fin 3, ContDiff ℝ ⊤ (fun p : Fin 3 → ℝ => p399_N a (p 0) (p 1))
  | 0 => by
    show ContDiff ℝ ⊤ (fun p : Fin 3 → ℝ => p399_N0 (p 0) (p 1))
    unfold p399_N0
    fun_prop
  | 1 => by
    show ContDiff ℝ ⊤ (fun p : Fin 3 → ℝ => p399_N1 (p 0) (p 1))
    unfold p399_N1
    fun_prop
  | 2 => by
    show ContDiff ℝ ⊤ (fun p : Fin 3 → ℝ => p399_N2 (p 0) (p 1))
    unfold p399_N2
    fun_prop

/-- The witness is real analytic on the whole space. -/
theorem p399_contDiff : ContDiff ℝ ⊤ p399_u := by
  refine contDiff_pi.2 fun a => ?_
  exact (p399_cdN a).div p399_cdD (fun p => p399_D_ne (p 0) (p 1))

noncomputable def p399_pt (X Y : ℝ) : Fin 3 → ℝ := fun i => if i = 0 then X else if i = 1 then Y else 1

theorem p399_pt_ne (X Y : ℝ) : p399_pt X Y ≠ 0 := by
  intro h
  have h2 : p399_pt X Y 2 = (0 : Fin 3 → ℝ) 2 := congrFun h 2
  have h3 : p399_pt X Y 2 = 1 := rfl
  rw [h3] at h2
  exact one_ne_zero h2

theorem p399_u_pt (X Y : ℝ) (a : Fin 3) : p399_u (p399_pt X Y) a = p399_G a X Y := rfl

theorem p399_core (a b c X Y : ℝ) (hv : a ^ 2 + b ^ 2 + c ^ 2 = 1) (hs : 1 - c ≠ 0)
    (h1 : (1 - c) * (X ^ 2 - Y ^ 2 + 1) = a * X - b * Y)
    (h2 : (1 - c) * (2 * X * Y) = a * Y + b * X) :
    p399_G 0 X Y = a ∧ p399_G 1 X Y = b ∧ p399_G 2 X Y = c := by
  have hD : (1 - c) * p399_D X Y = 2 * (X ^ 2 + Y ^ 2) := by
    have h : (1 - c) * ((1 - c) * p399_D X Y - 2 * (X ^ 2 + Y ^ 2)) = 0 := by
      unfold p399_D
      linear_combination ((1 - c) * (X ^ 2 - Y ^ 2 + 1) + (a * X - b * Y)) * h1 +
        ((1 - c) * (2 * X * Y) + (a * Y + b * X)) * h2 + (X ^ 2 + Y ^ 2) * hv
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hs
    · linarith
  have hN0 : (1 - c) * p399_N 0 X Y = 2 * a * (X ^ 2 + Y ^ 2) := by
    show (1 - c) * p399_N0 X Y = 2 * a * (X ^ 2 + Y ^ 2)
    unfold p399_N0
    linear_combination 2 * X * h1 + 2 * Y * h2
  have hN1 : (1 - c) * p399_N 1 X Y = 2 * b * (X ^ 2 + Y ^ 2) := by
    show (1 - c) * p399_N1 X Y = 2 * b * (X ^ 2 + Y ^ 2)
    unfold p399_N1
    linear_combination 2 * X * h2 - 2 * Y * h1
  have hN2 : (1 - c) * p399_N 2 X Y = 2 * c * (X ^ 2 + Y ^ 2) := by
    have h : (1 - c) * ((1 - c) * p399_N 2 X Y - 2 * c * (X ^ 2 + Y ^ 2)) = 0 := by
      show (1 - c) * ((1 - c) * p399_N2 X Y - 2 * c * (X ^ 2 + Y ^ 2)) = 0
      unfold p399_N2
      linear_combination ((1 - c) * (X ^ 2 - Y ^ 2 + 1) + (a * X - b * Y)) * h1 +
        ((1 - c) * (2 * X * Y) + (a * Y + b * X)) * h2 + (X ^ 2 + Y ^ 2) * hv
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hs
    · linarith
  have hDne := p399_D_ne X Y
  refine ⟨?_, ?_, ?_⟩
  · unfold p399_G
    rw [div_eq_iff hDne]
    have h : (1 - c) * (p399_N 0 X Y - a * p399_D X Y) = 0 := by linear_combination hN0 - a * hD
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hs
    · linarith
  · unfold p399_G
    rw [div_eq_iff hDne]
    have h : (1 - c) * (p399_N 1 X Y - b * p399_D X Y) = 0 := by linear_combination hN1 - b * hD
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hs
    · linarith
  · unfold p399_G
    rw [div_eq_iff hDne]
    have h : (1 - c) * (p399_N 2 X Y - c * p399_D X Y) = 0 := by linear_combination hN2 - c * hD
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hs
    · linarith

theorem p399_G00 : p399_G 0 0 0 = 0 ∧ p399_G 1 0 0 = 0 ∧ p399_G 2 0 0 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · show p399_N0 0 0 / p399_D 0 0 = 0
    unfold p399_N0 p399_D
    norm_num
  · show p399_N1 0 0 / p399_D 0 0 = 0
    unfold p399_N1 p399_D
    norm_num
  · show p399_N2 0 0 / p399_D 0 0 = 1
    unfold p399_N2 p399_D
    norm_num

/-- Every point of the unit sphere is a value of the witness on the punctured space. -/
theorem p399_surj (v : Fin 3 → ℝ) (hv : ∑ a, (v a) ^ 2 = 1) :
    ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ p399_u x = v := by
  rw [Fin.sum_univ_three] at hv
  by_cases hc : v 2 = 1
  · rw [hc] at hv
    have h0 : v 0 = 0 := by
      have h : v 0 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      exact (pow_eq_zero_iff (two_ne_zero)).mp h
    have h1 : v 1 = 0 := by
      have h : v 1 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      exact (pow_eq_zero_iff (two_ne_zero)).mp h
    obtain ⟨g0, g1, g2⟩ := p399_G00
    refine ⟨p399_pt 0 0, p399_pt_ne 0 0, ?_⟩
    funext a
    rw [p399_u_pt]
    fin_cases a
    · exact g0.trans h0.symm
    · exact g1.trans h1.symm
    · exact g2.trans hc.symm
  · have hs : 1 - v 2 ≠ 0 := fun h => hc (by linarith)
    obtain ⟨X, Y, e1, e2⟩ := p399_root_real (v 0) (v 1) (1 - v 2) hs
    obtain ⟨g0, g1, g2⟩ := p399_core (v 0) (v 1) (v 2) X Y hv hs e1 e2
    refine ⟨p399_pt X Y, p399_pt_ne X Y, ?_⟩
    funext a
    rw [p399_u_pt]
    fin_cases a
    · exact g0
    · exact g1
    · exact g2

theorem p399_noncst : p399_u (p399_pt 0 0) ≠ p399_u (p399_pt 1 0) := by
  intro h
  have h0 : p399_u (p399_pt 0 0) 0 = p399_u (p399_pt 1 0) 0 := congrFun h 0
  rw [p399_u_pt, p399_u_pt, p399_G00.1] at h0
  have h1 : (0 : ℝ) = p399_N0 1 0 / p399_D 1 0 := h0
  unfold p399_N0 p399_D at h1
  norm_num at h1

end Mo463152Corrected

open OMA.S_mo_463152 Mo463152Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_463152.main := by
  exact ⟨p399_u, p399_contDiff.contDiffOn, fun x _ => p399_sphere x, fun x _ a => p399_eq a x,
    p399_surj, p399_contDiff.of_le le_top, p399_pt 0 0, p399_pt_ne 0 0, p399_pt 1 0, p399_pt_ne 1 0,
    p399_noncst⟩
