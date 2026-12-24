import OMAStatements.S_mo_26719

import Mathlib

/-!
# MathOverflow 26719 for pairwise distinct circles: only finitely many unit equilateral triangles

For a triangle (a0, a1, a2) put z = a0 − o0, u = a1 − a0 and w = (a2 − a0)/u. Then u·conj u = 1, and w·conj w = 1,
w + conj w = 1, so w is one of the two roots of X² − X + 1. The conditions a1 ∈ c1, a2 ∈ c2 are two equations that are
linear in z and conj z with coefficients depending on u. If the centres are pairwise distinct, eliminating z with
z·conj z = r0² gives a polynomial equation of degree 6 in u whose leading coefficient
w(1 − w)·conj(d1 − d2)·conj d1·conj d2 (d_i = o_i − o0) is not zero; so u takes finitely many values, and for each of
them z lies on a line meeting the circle |z| = r0, unless both linear equations vanish identically, which forces
r0 = r1 = r2. If two centres coincide, their radii differ and the third centre is different; then t = z·conj u lies on
a line meeting a circle, and after that u does. The three positions of the coinciding pair are reduced to one by a
cyclic shift of the triangle. In every case the triangles lie in the image of a finite set of parameters (w, u, z).
-/

namespace Mo26719Changed
open OMA.S_mo_26719

-- ===== shared auxiliary definitions (complete) =====

-- unit equilateral triangles (a0, a1, a2) with a_i on the circle (o_i, r_i), as a set of triples
def p250_T (o0 o1 o2 : ℂ) (r0 r1 r2 : ℝ) : Set (ℂ × ℂ × ℂ) :=
  {p | ‖p.1 - o0‖ = r0 ∧ ‖p.2.1 - o1‖ = r1 ∧ ‖p.2.2 - o2‖ = r2 ∧
    ‖p.1 - p.2.1‖ = 1 ∧ ‖p.2.1 - p.2.2‖ = 1 ∧ ‖p.2.2 - p.1‖ = 1}

-- u * beta1 and u * beta2 as polynomials in u (R_i stands for r_i ^ 2, the letters ending in b for conjugates)
noncomputable def p250_pb1 (d1 d1b R0 R1 : ℂ) : Polynomial ℂ :=
  Polynomial.C (R0 - R1) * Polynomial.X +
    (1 - Polynomial.C d1b * Polynomial.X) * (Polynomial.X - Polynomial.C d1)

noncomputable def p250_pb2 (w wb d2 d2b R0 R2 : ℂ) : Polynomial ℂ :=
  Polynomial.C (R0 - R2) * Polynomial.X +
    (Polynomial.C wb - Polynomial.C d2b * Polynomial.X) * (Polynomial.C w * Polynomial.X - Polynomial.C d2)

-- the eliminant: a polynomial of degree 6 in u = a1 - a0 that vanishes for every triangle
noncomputable def p250_P (w wb d1 d1b d2 d2b R0 R1 R2 : ℂ) : Polynomial ℂ :=
  (p250_pb2 w wb d2 d2b R0 R2 * (Polynomial.X - Polynomial.C d1) -
      p250_pb1 d1 d1b R0 R1 * (Polynomial.C w * Polynomial.X - Polynomial.C d2)) *
    (p250_pb1 d1 d1b R0 R1 * (Polynomial.C wb - Polynomial.C d2b * Polynomial.X) -
      p250_pb2 w wb d2 d2b R0 R2 * (1 - Polynomial.C d1b * Polynomial.X)) -
  Polynomial.C R0 * Polynomial.X *
    ((1 - Polynomial.C d1b * Polynomial.X) * (Polynomial.C w * Polynomial.X - Polynomial.C d2) -
      (Polynomial.X - Polynomial.C d1) * (Polynomial.C wb - Polynomial.C d2b * Polynomial.X)) ^ 2

-- ===== MODULE M1: finiteness tools and coordinates =====

lemma p250_quad_fin (a b c : ℂ) (ha : a ≠ 0) : {z : ℂ | a * z ^ 2 + b * z + c = 0}.Finite := by
  have hp : (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c :
      Polynomial ℂ) ≠ 0 := by
    intro h
    have h2 := congrArg (fun p => Polynomial.coeff p 2) h
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one,
      Polynomial.coeff_mul_X, Polynomial.coeff_C_succ, add_zero, Polynomial.coeff_zero] at h2
    exact ha h2
  refine (Polynomial.roots (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
    Polynomial.C c : Polynomial ℂ)).toFinset.finite_toSet.subset ?_
  intro z (hz : a * z ^ 2 + b * z + c = 0)
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_roots hp, Polynomial.IsRoot.def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  exact hz

lemma p250_roots_fin (p : Polynomial ℂ) (hp : p ≠ 0) : {z : ℂ | Polynomial.eval z p = 0}.Finite := by
  refine (Polynomial.roots p).toFinset.finite_toSet.subset ?_
  intro z (hz : Polynomial.eval z p = 0)
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_roots hp, Polynomial.IsRoot.def]
  exact hz

-- a line meets a circle |z|^2 = c in finitely many points
lemma p250_line_fin (c A A' B : ℂ) (hA : A ≠ 0) :
    {z : ℂ | z * (starRingEnd ℂ) z = c ∧ A * z + A' * (starRingEnd ℂ) z + B = 0}.Finite := by
  refine (p250_quad_fin A B (A' * c) hA).subset ?_
  rintro z ⟨h1, h2⟩
  change A * z ^ 2 + B * z + A' * c = 0
  linear_combination z * h2 - A' * h1

-- the possible ratios (a2 - a0) / (a1 - a0)
lemma p250_W_fin : {w : ℂ | w * (starRingEnd ℂ) w = 1 ∧ w + (starRingEnd ℂ) w = 1}.Finite := by
  refine (p250_line_fin 1 1 1 (-1) one_ne_zero).subset ?_
  rintro w ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  linear_combination h2

lemma p250_fin3 (W : Set ℂ) (U : ℂ → Set ℂ) (S : ℂ → ℂ → Set ℂ) (hW : W.Finite)
    (hU : ∀ w ∈ W, (U w).Finite) (hS : ∀ w ∈ W, ∀ u ∈ U w, (S w u).Finite) :
    {q : ℂ × ℂ × ℂ | q.1 ∈ W ∧ q.2.1 ∈ U q.1 ∧ q.2.2 ∈ S q.1 q.2.1}.Finite := by
  have h : (⋃ w ∈ W, ⋃ u ∈ U w, (fun s : ℂ => ((w, u, s) : ℂ × ℂ × ℂ)) '' S w u).Finite :=
    hW.biUnion (fun w hw => (hU w hw).biUnion (fun u hu => (hS w hw u hu).image _))
  refine h.subset ?_
  rintro ⟨w, u, s⟩ ⟨h1, h2, h3⟩
  simp only [Set.mem_iUnion, Set.mem_image, Prod.mk.injEq, exists_prop]
  exact ⟨w, h1, u, h2, s, h3, rfl, rfl, rfl⟩

lemma p250_sq (x : ℂ) (r : ℝ) (h : ‖x‖ = r) : x * (starRingEnd ℂ) x = (r : ℂ) ^ 2 := by
  rw [Complex.mul_conj', h]

lemma p250_sq_inj (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (h : (r : ℂ) ^ 2 = (s : ℂ) ^ 2) : r = s := by
  have h' : r ^ 2 = s ^ 2 := by exact_mod_cast h
  have h2 : (r - s) * (r + s) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp h2 with h3 | h3
  · linarith
  · linarith

-- coordinates of a triangle: w = (a2 - a0) / (a1 - a0), u = a1 - a0, z = a0 - o0
lemma p250_coords (a0 a1 a2 o0 o1 o2 : ℂ) (r0 r1 r2 : ℝ)
    (hp : ((a0, a1, a2) : ℂ × ℂ × ℂ) ∈ p250_T o0 o1 o2 r0 r1 r2) :
    ∃ w u z : ℂ, a0 = o0 + z ∧ a1 = o0 + z + u ∧ a2 = o0 + z + w * u ∧
      u * (starRingEnd ℂ) u = 1 ∧ w * (starRingEnd ℂ) w = 1 ∧ w + (starRingEnd ℂ) w = 1 ∧
      z * (starRingEnd ℂ) z = (r0 : ℂ) ^ 2 ∧
      (z + u - (o1 - o0)) * ((starRingEnd ℂ) z + (starRingEnd ℂ) u - (starRingEnd ℂ) (o1 - o0)) =
        (r1 : ℂ) ^ 2 ∧
      (z + w * u - (o2 - o0)) *
        ((starRingEnd ℂ) z + (starRingEnd ℂ) w * (starRingEnd ℂ) u - (starRingEnd ℂ) (o2 - o0)) =
        (r2 : ℂ) ^ 2 := by
  obtain ⟨g0, g1, g2, f01, f12, f20⟩ := hp
  simp only at g0 g1 g2 f01 f12 f20
  have G0 := p250_sq _ _ g0
  have G1 := p250_sq _ _ g1
  have G2 := p250_sq _ _ g2
  have F01 := p250_sq _ _ f01
  have F12 := p250_sq _ _ f12
  have F20 := p250_sq _ _ f20
  simp only [map_sub, Complex.ofReal_one, one_pow] at G0 G1 G2 F01 F12 F20
  refine ⟨(a2 - a0) * (starRingEnd ℂ) (a1 - a0), a1 - a0, a0 - o0, by ring, by ring, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · simp only [map_sub]
    linear_combination (-(a2 - a0)) * F01
  · simp only [map_sub]
    linear_combination F01
  · simp only [map_sub, map_mul, Complex.conj_conj]
    linear_combination ((a1 - a0) * ((starRingEnd ℂ) a1 - (starRingEnd ℂ) a0)) * F20 + F01
  · simp only [map_sub, map_mul, Complex.conj_conj]
    linear_combination F01 + F20 - F12
  · simp only [map_sub]
    linear_combination G0
  · simp only [map_sub]
    linear_combination G1
  · simp only [map_sub, map_mul, Complex.conj_conj]
    linear_combination G2 +
      ((a2 - o2) * ((starRingEnd ℂ) a2 - (starRingEnd ℂ) a0) +
        (a2 - a0) * ((starRingEnd ℂ) a2 - (starRingEnd ℂ) o2) +
        (a2 - a0) * ((starRingEnd ℂ) a2 - (starRingEnd ℂ) a0) *
          ((a1 - a0) * ((starRingEnd ℂ) a1 - (starRingEnd ℂ) a0) - 1)) * F01

-- ===== MODULE M2: the eliminant (centres pairwise distinct) =====

lemma p250_elim_core (u z zb pa1 pa2 c1 c2 b1 b2 R0 : ℂ)
    (h1 : pa1 * z + u * c1 * zb + b1 = 0) (h2 : pa2 * z + u * c2 * zb + b2 = 0)
    (hz : z * zb = R0) :
    (b2 * c1 - b1 * c2) * (b1 * pa2 - b2 * pa1) - R0 * u * (pa1 * c2 - c1 * pa2) ^ 2 = 0 := by
  linear_combination u * (pa1 * c2 - c1 * pa2) ^ 2 * hz +
    (-(b1 * pa2 - b2 * pa1) * c2 + (pa1 * c2 - c1 * pa2) * z * pa2) * h1 +
    ((b1 * pa2 - b2 * pa1) * c1 - (pa1 * c2 - c1 * pa2) * z * pa1) * h2

lemma p250_P_eval (w wb d1 d1b d2 d2b R0 R1 R2 u ub z zb : ℂ) (huu : u * ub = 1)
    (hzz : z * zb = R0) (h1 : (z + u - d1) * (zb + ub - d1b) = R1)
    (h2 : (z + w * u - d2) * (zb + wb * ub - d2b) = R2) :
    Polynomial.eval u (p250_P w wb d1 d1b d2 d2b R0 R1 R2) = 0 := by
  have L1 : (1 - d1b * u) * z + u * (u - d1) * zb + ((R0 - R1) * u + (1 - d1b * u) * (u - d1)) = 0 := by
    linear_combination u * h1 - u * hzz - (z + u - d1) * huu
  have L2 : (wb - d2b * u) * z + u * (w * u - d2) * zb +
      ((R0 - R2) * u + (wb - d2b * u) * (w * u - d2)) = 0 := by
    linear_combination u * h2 - u * hzz - wb * (z + w * u - d2) * huu
  have key := p250_elim_core u z zb (1 - d1b * u) (wb - d2b * u) (u - d1) (w * u - d2)
    ((R0 - R1) * u + (1 - d1b * u) * (u - d1)) ((R0 - R2) * u + (wb - d2b * u) * (w * u - d2)) R0
    L1 L2 hzz
  simp only [p250_P, p250_pb1, p250_pb2, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
    Polynomial.eval_one]
  linear_combination key

lemma p250_P_ne (w wb d1 d1b d2 d2b R0 R1 R2 : ℂ) (hw0 : w ≠ 0) (hw1 : w ≠ 1) (h1 : d1b ≠ 0)
    (h2 : d2b ≠ 0) (h12 : d1b ≠ d2b) : p250_P w wb d1 d1b d2 d2b R0 R1 R2 ≠ 0 := by
  have hc : w * (1 - w) * (d1b - d2b) * d1b * d2b ≠ 0 := by
    have h3 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
    have h4 : d1b - d2b ≠ 0 := sub_ne_zero.mpr h12
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hw0 h3) h4) h1) h2
  have hdeg : Polynomial.natDegree (p250_P w wb d1 d1b d2 d2b R0 R1 R2) = 6 := by
    unfold p250_P p250_pb1 p250_pb2
    compute_degree
    case coeff_ne_zero =>
      intro h0
      exact hc (by linear_combination h0)
    all_goals norm_num
  intro h
  rw [h] at hdeg
  simp only [Polynomial.natDegree_zero, OfNat.zero_ne_ofNat] at hdeg

-- ===== MODULE M3: centres pairwise distinct =====

lemma p250_A_U (w d1 d2 R0 R1 R2 : ℂ)
    (hw : w * (starRingEnd ℂ) w = 1 ∧ w + (starRingEnd ℂ) w = 1) (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0)
    (hd12 : d1 ≠ d2) :
    {u : ℂ | Polynomial.eval u (p250_P w ((starRingEnd ℂ) w) d1 ((starRingEnd ℂ) d1) d2
      ((starRingEnd ℂ) d2) R0 R1 R2) = 0}.Finite := by
  apply p250_roots_fin
  apply p250_P_ne
  · rintro rfl
    have h := hw.1
    simp only [zero_mul] at h
    exact zero_ne_one h
  · rintro rfl
    have h := hw.2
    simp only [map_one] at h
    simp only [add_eq_left, one_ne_zero] at h
  · exact (map_ne_zero (starRingEnd ℂ)).mpr hd1
  · exact (map_ne_zero (starRingEnd ℂ)).mpr hd2
  · exact fun h => hd12 (RingHom.injective (starRingEnd ℂ) h)

lemma p250_A_fibre (w u d1 d2 : ℂ) (r0 r1 r2 : ℝ) (h0 : 0 < r0) (h1 : 0 < r1) (h2 : 0 < r2)
    (hr : ¬ (r0 = r1 ∧ r1 = r2)) :
    {z : ℂ | z * (starRingEnd ℂ) z = (r0 : ℂ) ^ 2 ∧
      (z + u - d1) * ((starRingEnd ℂ) z + (starRingEnd ℂ) u - (starRingEnd ℂ) d1) = (r1 : ℂ) ^ 2 ∧
      (z + w * u - d2) *
        ((starRingEnd ℂ) z + (starRingEnd ℂ) w * (starRingEnd ℂ) u - (starRingEnd ℂ) d2) =
        (r2 : ℂ) ^ 2}.Finite := by
  by_cases hA1 : (starRingEnd ℂ) u - (starRingEnd ℂ) d1 = 0
  · by_cases hA2 : (starRingEnd ℂ) w * (starRingEnd ℂ) u - (starRingEnd ℂ) d2 = 0
    · refine Set.finite_empty.subset ?_
      rintro z ⟨hz, e1, e2⟩
      exfalso
      apply hr
      have c1 : u - d1 = 0 := by
        have h := congrArg (starRingEnd ℂ) hA1
        simp only [map_sub, Complex.conj_conj, map_zero] at h
        exact h
      have c2 : w * u - d2 = 0 := by
        have h := congrArg (starRingEnd ℂ) hA2
        simp only [map_sub, map_mul, Complex.conj_conj, map_zero] at h
        exact h
      have q1 : (r0 : ℂ) ^ 2 = (r1 : ℂ) ^ 2 := by
        linear_combination e1 - hz - z * hA1 -
          ((starRingEnd ℂ) z + (starRingEnd ℂ) u - (starRingEnd ℂ) d1) * c1
      have q2 : (r0 : ℂ) ^ 2 = (r2 : ℂ) ^ 2 := by
        linear_combination e2 - hz - z * hA2 -
          ((starRingEnd ℂ) z + (starRingEnd ℂ) w * (starRingEnd ℂ) u - (starRingEnd ℂ) d2) * c2
      have t1 := p250_sq_inj r0 r1 h0 h1 q1
      have t2 := p250_sq_inj r0 r2 h0 h2 q2
      exact ⟨t1, by linarith⟩
    · refine (p250_line_fin ((r0 : ℂ) ^ 2) ((starRingEnd ℂ) w * (starRingEnd ℂ) u - (starRingEnd ℂ) d2)
        (w * u - d2) ((r0 : ℂ) ^ 2 - (r2 : ℂ) ^ 2 +
          ((starRingEnd ℂ) w * (starRingEnd ℂ) u - (starRingEnd ℂ) d2) * (w * u - d2)) hA2).subset ?_
      rintro z ⟨hz, e1, e2⟩
      refine ⟨hz, ?_⟩
      linear_combination e2 - hz
  · refine (p250_line_fin ((r0 : ℂ) ^ 2) ((starRingEnd ℂ) u - (starRingEnd ℂ) d1)
      (u - d1) ((r0 : ℂ) ^ 2 - (r1 : ℂ) ^ 2 +
        ((starRingEnd ℂ) u - (starRingEnd ℂ) d1) * (u - d1)) hA1).subset ?_
    rintro z ⟨hz, e1, e2⟩
    refine ⟨hz, ?_⟩
    linear_combination e1 - hz

lemma p250_caseA (o0 o1 o2 : ℂ) (r0 r1 r2 : ℝ) (h0 : 0 < r0) (h1 : 0 < r1) (h2 : 0 < r2)
    (h01 : o0 ≠ o1) (h02 : o0 ≠ o2) (h12 : o1 ≠ o2) (hr : ¬ (r0 = r1 ∧ r1 = r2)) :
    (p250_T o0 o1 o2 r0 r1 r2).Finite := by
  have hd1 : o1 - o0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h01)
  have hd2 : o2 - o0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h02)
  have hd12 : o1 - o0 ≠ o2 - o0 := fun h => h12 (by linear_combination h)
  have hK := p250_fin3 {w : ℂ | w * (starRingEnd ℂ) w = 1 ∧ w + (starRingEnd ℂ) w = 1}
    (fun w => {u : ℂ | Polynomial.eval u (p250_P w ((starRingEnd ℂ) w) (o1 - o0)
      ((starRingEnd ℂ) (o1 - o0)) (o2 - o0) ((starRingEnd ℂ) (o2 - o0))
      ((r0 : ℂ) ^ 2) ((r1 : ℂ) ^ 2) ((r2 : ℂ) ^ 2)) = 0})
    (fun w u => {z : ℂ | z * (starRingEnd ℂ) z = (r0 : ℂ) ^ 2 ∧
      (z + u - (o1 - o0)) * ((starRingEnd ℂ) z + (starRingEnd ℂ) u - (starRingEnd ℂ) (o1 - o0)) =
        (r1 : ℂ) ^ 2 ∧
      (z + w * u - (o2 - o0)) *
        ((starRingEnd ℂ) z + (starRingEnd ℂ) w * (starRingEnd ℂ) u - (starRingEnd ℂ) (o2 - o0)) =
        (r2 : ℂ) ^ 2})
    p250_W_fin
    (fun w hw => p250_A_U w (o1 - o0) (o2 - o0) _ _ _ hw hd1 hd2 hd12)
    (fun w _ u _ => p250_A_fibre w u (o1 - o0) (o2 - o0) r0 r1 r2 h0 h1 h2 hr)
  refine (hK.image (fun q : ℂ × ℂ × ℂ =>
    ((o0 + q.2.2, o0 + q.2.2 + q.2.1, o0 + q.2.2 + q.1 * q.2.1) : ℂ × ℂ × ℂ))).subset ?_
  rintro ⟨a0, a1, a2⟩ hp
  obtain ⟨w, u, z, e0, e1, e2, huu, hww, hw1, hzz, hE1, hE2⟩ :=
    p250_coords a0 a1 a2 o0 o1 o2 r0 r1 r2 hp
  refine ⟨(w, u, z), ⟨⟨hww, hw1⟩, ?_, ⟨hzz, hE1, hE2⟩⟩, ?_⟩
  · exact p250_P_eval w _ _ _ _ _ _ _ _ u _ z _ huu hzz hE1 hE2
  · change ((o0 + z, o0 + z + u, o0 + z + w * u) : ℂ × ℂ × ℂ) = (a0, a1, a2)
    rw [e0, e1, e2]

-- ===== MODULE M4: two centres coincide; cyclic renaming; functions and triples =====

lemma p250_B_R (r0 r1 : ℝ) :
    {t : ℂ | t * (starRingEnd ℂ) t = (r0 : ℂ) ^ 2 ∧
      t + (starRingEnd ℂ) t + ((r0 : ℂ) ^ 2 - (r1 : ℂ) ^ 2 + 1) = 0}.Finite := by
  refine (p250_line_fin ((r0 : ℂ) ^ 2) 1 1 ((r0 : ℂ) ^ 2 - (r1 : ℂ) ^ 2 + 1) one_ne_zero).subset ?_
  rintro t ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  linear_combination h2

lemma p250_B_fibre (w t d2 : ℂ) (r0 r1 r2 : ℝ) (h0 : 0 < r0) (h1 : 0 < r1) (hr : r0 ≠ r1)
    (hd2 : d2 ≠ 0) (hw : w + (starRingEnd ℂ) w = 1)
    (ht : t + (starRingEnd ℂ) t + ((r0 : ℂ) ^ 2 - (r1 : ℂ) ^ 2 + 1) = 0) :
    {u : ℂ | u * (starRingEnd ℂ) u = 1 ∧
      (-(t + w) * (starRingEnd ℂ) d2) * u +
        (-((starRingEnd ℂ) t + (starRingEnd ℂ) w) * d2) * (starRingEnd ℂ) u +
        ((t + w) * ((starRingEnd ℂ) t + (starRingEnd ℂ) w) + d2 * (starRingEnd ℂ) d2 -
          (r2 : ℂ) ^ 2) = 0}.Finite := by
  apply p250_line_fin
  have htw : t + w ≠ 0 := by
    intro h
    apply hr
    apply p250_sq_inj r0 r1 h0 h1
    have hc := congrArg (starRingEnd ℂ) h
    simp only [map_add, map_zero] at hc
    linear_combination ht - h - hc + hw
  exact mul_ne_zero (neg_ne_zero.mpr htw) ((map_ne_zero (starRingEnd ℂ)).mpr hd2)

lemma p250_caseB (o0 o2 : ℂ) (r0 r1 r2 : ℝ) (h0 : 0 < r0) (h1 : 0 < r1) (h02 : o0 ≠ o2)
    (hr : r0 ≠ r1) : (p250_T o0 o0 o2 r0 r1 r2).Finite := by
  have hd2 : o2 - o0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h02)
  have hK := p250_fin3 {w : ℂ | w * (starRingEnd ℂ) w = 1 ∧ w + (starRingEnd ℂ) w = 1}
    (fun _ => {t : ℂ | t * (starRingEnd ℂ) t = (r0 : ℂ) ^ 2 ∧
      t + (starRingEnd ℂ) t + ((r0 : ℂ) ^ 2 - (r1 : ℂ) ^ 2 + 1) = 0})
    (fun w t => {u : ℂ | u * (starRingEnd ℂ) u = 1 ∧
      (-(t + w) * (starRingEnd ℂ) (o2 - o0)) * u +
        (-((starRingEnd ℂ) t + (starRingEnd ℂ) w) * (o2 - o0)) * (starRingEnd ℂ) u +
        ((t + w) * ((starRingEnd ℂ) t + (starRingEnd ℂ) w) + (o2 - o0) * (starRingEnd ℂ) (o2 - o0) -
          (r2 : ℂ) ^ 2) = 0})
    p250_W_fin
    (fun _ _ => p250_B_R r0 r1)
    (fun w hw t ht => p250_B_fibre w t (o2 - o0) r0 r1 r2 h0 h1 hr hd2 hw.2 ht.2)
  refine (hK.image (fun q : ℂ × ℂ × ℂ =>
    ((o0 + q.2.1 * q.2.2, o0 + q.2.1 * q.2.2 + q.2.2, o0 + q.2.1 * q.2.2 + q.1 * q.2.2) :
      ℂ × ℂ × ℂ))).subset ?_
  rintro ⟨a0, a1, a2⟩ hp
  obtain ⟨w, u, z, e0, e1, e2, huu, hww, hw1, hzz, hE1, hE2⟩ :=
    p250_coords a0 a1 a2 o0 o0 o2 r0 r1 r2 hp
  simp only [sub_self, map_zero, sub_zero] at hE1
  have hz : z * (starRingEnd ℂ) u * u = z := by linear_combination z * huu
  refine ⟨(w, z * (starRingEnd ℂ) u, u), ⟨⟨hww, hw1⟩, ⟨?_, ?_⟩, ⟨huu, ?_⟩⟩, ?_⟩
  · simp only [map_mul, Complex.conj_conj]
    linear_combination (z * (starRingEnd ℂ) z) * huu + hzz
  · simp only [map_mul, Complex.conj_conj]
    linear_combination hE1 - hzz - huu
  · simp only [map_mul, Complex.conj_conj]
    linear_combination hE2 +
      ((z + w * u - (o2 - o0)) * (starRingEnd ℂ) z +
        z * ((starRingEnd ℂ) z + (starRingEnd ℂ) w * (starRingEnd ℂ) u - (starRingEnd ℂ) (o2 - o0)) +
        z * (starRingEnd ℂ) z * (u * (starRingEnd ℂ) u - 1) -
        (z * (starRingEnd ℂ) u + w) * ((starRingEnd ℂ) z * u + (starRingEnd ℂ) w)) * huu
  · change ((o0 + z * (starRingEnd ℂ) u * u, o0 + z * (starRingEnd ℂ) u * u + u,
      o0 + z * (starRingEnd ℂ) u * u + w * u) : ℂ × ℂ × ℂ) = (a0, a1, a2)
    rw [hz, e0, e1, e2]

-- cyclic renaming of the three circles
lemma p250_T_rot (o0 o1 o2 : ℂ) (r0 r1 r2 : ℝ) (h : (p250_T o1 o2 o0 r1 r2 r0).Finite) :
    (p250_T o0 o1 o2 r0 r1 r2).Finite := by
  refine Set.Finite.of_injOn (f := fun p : ℂ × ℂ × ℂ => ((p.2.1, p.2.2, p.1) : ℂ × ℂ × ℂ)) ?_ ?_ h
  · rintro ⟨a0, a1, a2⟩ ⟨g0, g1, g2, f01, f12, f20⟩
    exact ⟨g1, g2, g0, f12, f20, f01⟩
  · rintro ⟨a0, a1, a2⟩ _ ⟨b0, b1, b2⟩ _ hab
    simp only [Prod.mk.injEq] at hab ⊢
    exact ⟨hab.2.2, hab.1, hab.2.1⟩

-- from triples back to the functions Fin 3 → ℂ of the statement
lemma p250_fun_fin (o : Fin 3 → ℂ) (r : Fin 3 → ℝ)
    (h : (p250_T (o 0) (o 1) (o 2) (r 0) (r 1) (r 2)).Finite) :
    {a : Fin 3 → ℂ | (∀ i, a i ∈ Metric.sphere (o i) (r i)) ∧
      dist (a 0) (a 1) = 1 ∧ dist (a 1) (a 2) = 1 ∧ dist (a 2) (a 0) = 1}.Finite := by
  refine Set.Finite.of_injOn (f := fun a : Fin 3 → ℂ => ((a 0, a 1, a 2) : ℂ × ℂ × ℂ)) ?_ ?_ h
  · rintro a ⟨hs, h01, h12, h20⟩
    rw [Complex.dist_eq] at h01 h12 h20
    exact ⟨mem_sphere_iff_norm.mp (hs 0), mem_sphere_iff_norm.mp (hs 1),
      mem_sphere_iff_norm.mp (hs 2), h01, h12, h20⟩
  · rintro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    funext i
    fin_cases i
    · exact hab.1
    · exact hab.2.1
    · exact hab.2.2

end Mo26719Changed

open OMA.S_mo_26719 Mo26719Changed in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_26719.main) := by
  rintro ⟨o, r, hpos, hr, ho, hd, hinf⟩
  refine hinf (p250_fun_fin o r ?_)
  by_cases h01 : o 0 = o 1
  · rw [← h01]
    exact p250_caseB (o 0) (o 2) (r 0) (r 1) (r 2) (hpos 0) (hpos 1)
      (fun h => ho ⟨h01, h01.symm.trans h⟩) (fun h => hd 0 1 (by decide) ⟨h01, h⟩)
  · by_cases h12 : o 1 = o 2
    · apply p250_T_rot
      rw [← h12]
      exact p250_caseB (o 1) (o 0) (r 1) (r 2) (r 0) (hpos 1) (hpos 2)
        (fun h => h01 h.symm) (fun h => hd 1 2 (by decide) ⟨h12, h⟩)
    · by_cases h20 : o 2 = o 0
      · apply p250_T_rot
        apply p250_T_rot
        rw [← h20]
        exact p250_caseB (o 2) (o 1) (r 2) (r 0) (r 1) (hpos 2) (hpos 0)
          (fun h => h12 h.symm) (fun h => hd 2 0 (by decide) ⟨h20, h⟩)
      · exact p250_caseA (o 0) (o 1) (o 2) (r 0) (r 1) (r 2) (hpos 0) (hpos 1) (hpos 2)
          h01 (fun h => h20 h.symm) h12 hr
