import OMAStatements.S_mo_304307

import Mathlib

/-!
# MO 304307: conditional concurrency, and the second intersection of Question 1 need not exist

Second part (example of JavaStudentAlex, issue 387608): A, B, C the standard basis, D = (0, 3, 4)/5,
E = (−4, 0, 3)/5, F = (24, 7, 0)/25. The planes of (B, F, D) and (C, D, E) are 3x + 4y + 2z = 4 and −3x + 2y + 6z = 6;
adding, a common point X has ⟨D, X⟩ = 1, so a unit X equals D.
First part: in coordinates with respect to A, B, C the three planes n_i · w = c_i give functionals
φ1 = c2 n1 − c1 n2 (vanishing on D, X), φ2 = c3 n2 − c2 n3 (on E, Y), φ3 = c1 n3 − c3 n1 (on F, Z) with
c3 φ1 + c1 φ2 + c2 φ3 = 0; a common kernel vector lies on the three great circles. Coinciding planes are
treated separately.
-/

namespace Mo304307Corrected
open OMA.S_mo_304307

theorem p483_li {V : Type*} [AddCommGroup V] [Module ℝ V] {A B C : V} (h : LinearIndependent ℝ ![A, B, C])
    (a b c : ℝ) (h0 : a • A + b • B + c • C = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1 := Fintype.linearIndependent_iff.mp h ![a, b, c] (by rw [Fin.sum_univ_three]; exact h0)
  exact ⟨h1 0, h1 1, h1 2⟩

theorem p483_uniq {V : Type*} [AddCommGroup V] [Module ℝ V] {A B C : V} (h : LinearIndependent ℝ ![A, B, C])
    (a b c a' b' c' : ℝ) (h0 : a • A + b • B + c • C = a' • A + b' • B + c' • C) : a = a' ∧ b = b' ∧ c = c' := by
  have h1 := p483_li h (a - a') (b - b') (c - c') (by linear_combination (norm := module) h0)
  exact ⟨sub_eq_zero.mp h1.1, sub_eq_zero.mp h1.2.1, sub_eq_zero.mp h1.2.2⟩

theorem p483_aff {V : Type*} [AddCommGroup V] [Module ℝ V] {P Q R X : V}
    (h : X ∈ affineSpan ℝ ({P, Q, R} : Set V)) : ∃ s t : ℝ, X = P + s • (Q - P) + t • (R - P) := by
  have hle : affineSpan ℝ ({P, Q, R} : Set V) ≤
      AffineSubspace.mk' P (Submodule.span ℝ ({Q - P, R - P} : Set V)) := by
    refine affineSpan_le.mpr ?_
    intro v hv
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    rcases hv with rfl | rfl | rfl
    · rw [sub_self]; exact Submodule.zero_mem _
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h2 := hle h
  rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_pair] at h2
  obtain ⟨s, t, hst⟩ := h2
  exact ⟨s, t, by rw [add_assoc, hst]; abel⟩

theorem p483_plane {V : Type*} [AddCommGroup V] [Module ℝ V] {A B C P Q R X : V}
    (p1 p2 p3 q1 q2 q3 r1 r2 r3 : ℝ) (hP : P = p1 • A + p2 • B + p3 • C)
    (hQ : Q = q1 • A + q2 • B + q3 • C) (hR : R = r1 • A + r2 • B + r3 • C)
    (h : X ∈ affineSpan ℝ ({P, Q, R} : Set V)) :
    ∃ x1 x2 x3 : ℝ, X = x1 • A + x2 • B + x3 • C ∧
      (x1 - p1) * ((q2 - p2) * (r3 - p3) - (q3 - p3) * (r2 - p2))
        + (x2 - p2) * ((q3 - p3) * (r1 - p1) - (q1 - p1) * (r3 - p3))
        + (x3 - p3) * ((q1 - p1) * (r2 - p2) - (q2 - p2) * (r1 - p1)) = 0 := by
  obtain ⟨s, t, hst⟩ := p483_aff h
  refine ⟨p1 + s * (q1 - p1) + t * (r1 - p1), p2 + s * (q2 - p2) + t * (r2 - p2),
    p3 + s * (q3 - p3) + t * (r3 - p3), ?_, by ring⟩
  rw [hst, hP, hQ, hR]
  module

theorem p483_pm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {D X : V} (hD : ‖D‖ = 1)
    (hX : ‖X‖ = 1) (k : ℝ) (h : X = k • D) : k = 1 ∨ k = -1 := by
  have h1 : |k| = 1 := by
    have h2 := hX
    rw [h, norm_smul, hD, mul_one, Real.norm_eq_abs] at h2
    exact h2
  exact (abs_eq zero_le_one).mp h1

theorem p483_two {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P Q F : V} (hQ : ‖Q‖ = 1)
    (hF : ‖F‖ = 1) (a b : ℝ) (e : a • P + b • Q = F) (hne : F ≠ Q) (ha : a = 0) : b = -1 := by
  subst ha
  rw [zero_smul, zero_add] at e
  rcases p483_pm hQ hF b e.symm with h | h
  · exact absurd (by rw [← e, h, one_smul]) hne
  · exact h

theorem p483_two' {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P Q F : V} (hP : ‖P‖ = 1)
    (hF : ‖F‖ = 1) (a b : ℝ) (e : a • P + b • Q = F) (hne : F ≠ P) (hb : b = 0) : a = -1 := by
  subst hb
  rw [zero_smul, add_zero] at e
  rcases p483_pm hP hF a e.symm with h | h
  · exact absurd (by rw [← e, h, one_smul]) hne
  · exact h

theorem p483_sum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {B C D : V} (hB : ‖B‖ = 1)
    (hC : ‖C‖ = 1) (hD : ‖D‖ = 1) (d1 d2 : ℝ) (h : D = d1 • B + d2 • C) (hDB : D ≠ B) (hCD : C ≠ D) :
    d1 + d2 ≠ 1 := by
  intro hs
  have hBB : inner ℝ B B = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hB, one_pow]
  have hCC : inner ℝ C C = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hC, one_pow]
  have hDD : inner ℝ D D = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hD, one_pow]
  have e : d1 = 1 - d2 := by linarith
  subst e
  rw [h] at hDD
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hBB, hCC,
    real_inner_comm B C] at hDD
  have key : d2 * (1 - d2) * (1 - inner ℝ B C) = 0 := by linear_combination (-1 / 2 : ℝ) * hDD
  rcases mul_eq_zero.mp key with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · apply hDB
      rw [h, h2, sub_zero, one_smul, zero_smul, add_zero]
    · apply hCD
      have h3 : d2 = 1 := by linarith
      rw [h, h3, sub_self, zero_smul, zero_add, one_smul]
  · have hBC : B = C := (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hB hC).mp (by linarith)
    apply hDB
    rw [h, ← hBC, ← add_smul, sub_add_cancel, one_smul]

theorem p483_omega {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A B C D X : V} (hD : ‖D‖ = 1)
    (hX : ‖X‖ = 1) (hXD : X ≠ D) (hXD' : X ≠ -D) (d1 d2 d3 x1 x2 x3 : ℝ)
    (eD : D = d1 • A + d2 • B + d3 • C) (eX : X = x1 • A + x2 • B + x3 • C) :
    ¬((d2*x3 - d3*x2) = 0 ∧ (d3*x1 - d1*x3) = 0 ∧ (d1*x2 - d2*x1) = 0) := by
  rintro ⟨h1, h2, h3⟩
  have key : ∀ k : ℝ, x1 = k * d1 → x2 = k * d2 → x3 = k * d3 → False := by
    intro k e1 e2 e3
    have hk : X = k • D := by
      rw [eX, eD, e1, e2, e3]
      module
    rcases p483_pm hD hX k hk with h | h
    · exact hXD (by rw [hk, h, one_smul])
    · exact hXD' (by rw [hk, h, neg_smul, one_smul])
  by_cases c1 : d1 = 0
  · by_cases c2 : d2 = 0
    · by_cases c3 : d3 = 0
      · rw [eD, c1, c2, c3, zero_smul, zero_smul, zero_smul, add_zero, add_zero, norm_zero] at hD
        exact zero_ne_one hD
      · refine key (x3 / d3) ?_ ?_ ?_
        · rw [div_mul_eq_mul_div, eq_div_iff c3]; linear_combination h2
        · rw [div_mul_eq_mul_div, eq_div_iff c3]; linear_combination (-1 : ℝ) * h1
        · rw [div_mul_eq_mul_div, eq_div_iff c3]
    · refine key (x2 / d2) ?_ ?_ ?_
      · rw [div_mul_eq_mul_div, eq_div_iff c2]; linear_combination (-1 : ℝ) * h3
      · rw [div_mul_eq_mul_div, eq_div_iff c2]
      · rw [div_mul_eq_mul_div, eq_div_iff c2]; linear_combination h1
  · refine key (x1 / d1) ?_ ?_ ?_
    · rw [div_mul_eq_mul_div, eq_div_iff c1]
    · rw [div_mul_eq_mul_div, eq_div_iff c1]; linear_combination h3
    · rw [div_mul_eq_mul_div, eq_div_iff c1]; linear_combination (-1 : ℝ) * h2

theorem p483_unit {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : V} (h : P ≠ 0) :
    ‖(‖P‖⁻¹ : ℝ) • P‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem p483_sq (a1 a2 a3 : ℝ) (h : a1*a1 + a2*a2 + a3*a3 = 0) : a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  have q1 := mul_self_nonneg a1
  have q2 := mul_self_nonneg a2
  have q3 := mul_self_nonneg a3
  exact ⟨mul_self_eq_zero.mp (by linarith), mul_self_eq_zero.mp (by linarith), mul_self_eq_zero.mp (by linarith)⟩

theorem p483_par (a1 a2 a3 b1 b2 b3 : ℝ) (ha : ¬(a1 = 0 ∧ a2 = 0 ∧ a3 = 0))
    (h1 : (a2*b3 - a3*b2) = 0) (h2 : (a3*b1 - a1*b3) = 0) (h3 : (a1*b2 - a2*b1) = 0) :
    ∃ k : ℝ, b1 = k*a1 ∧ b2 = k*a2 ∧ b3 = k*a3 := by
  have hS : a1*a1 + a2*a2 + a3*a3 ≠ 0 := fun h => ha (p483_sq a1 a2 a3 h)
  refine ⟨(a1*b1 + a2*b2 + a3*b3)/(a1*a1 + a2*a2 + a3*a3), ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hS]; linear_combination (-a2)*h3 + a3*h2
  · rw [div_mul_eq_mul_div, eq_div_iff hS]; linear_combination (-a3)*h1 + a1*h3
  · rw [div_mul_eq_mul_div, eq_div_iff hS]; linear_combination (-a1)*h2 + a2*h1

theorem p483_perp (d1 d2 d3 x1 x2 x3 n1 n2 n3 : ℝ) (hw : ¬((d2*x3 - d3*x2) = 0 ∧ (d3*x1 - d1*x3) = 0 ∧ (d1*x2 - d2*x1) = 0))
    (hd : (n1*d1 + n2*d2 + n3*d3) = 0) (hx : (n1*x1 + n2*x2 + n3*x3) = 0) :
    ∃ k : ℝ, n1 = k*(d2*x3 - d3*x2) ∧ n2 = k*(d3*x1 - d1*x3) ∧ n3 = k*(d1*x2 - d2*x1) := by
  apply p483_par _ _ _ n1 n2 n3 hw
  · linear_combination x1*hd - d1*hx
  · linear_combination x2*hd - d2*hx
  · linear_combination x3*hd - d3*hx

theorem p483_K (s1 s2 s3 d1 d2 d3 x1 x2 x3 p1 p2 p3 : ℝ) (hs : ¬(s1 = 0 ∧ s2 = 0 ∧ s3 = 0))
    (hd : (s1*d1 + s2*d2 + s3*d3) = 0) (hx : (s1*x1 + s2*x2 + s3*x3) = 0) (hp : (s1*p1 + s2*p2 + s3*p3) = 0)
    (hw : ¬((d2*x3 - d3*x2) = 0 ∧ (d3*x1 - d1*x3) = 0 ∧ (d1*x2 - d2*x1) = 0)) :
    (∃ α β : ℝ, p1 = α*d1 + β*x1 ∧ p2 = α*d2 + β*x2 ∧ p3 = α*d3 + β*x3) := by
  obtain ⟨k, k1, k2, k3⟩ := p483_perp d1 d2 d3 x1 x2 x3 s1 s2 s3 hw hd hx
  subst k1 k2 k3
  have hk : k ≠ 0 := by
    rintro rfl
    exact hs ⟨by ring, by ring, by ring⟩
  have hwp : ((d2*x3 - d3*x2)*p1 + (d3*x1 - d1*x3)*p2 + (d1*x2 - d2*x1)*p3) = 0 := by
    have h : k * ((d2*x3 - d3*x2)*p1 + (d3*x1 - d1*x3)*p2 + (d1*x2 - d2*x1)*p3) = 0 := by linear_combination hp
    exact (mul_eq_zero.mp h).resolve_left hk
  have hS : ((d2*x3 - d3*x2)*(d2*x3 - d3*x2) + (d3*x1 - d1*x3)*(d3*x1 - d1*x3) + (d1*x2 - d2*x1)*(d1*x2 - d2*x1)) ≠ 0 := fun h => hw (p483_sq _ _ _ h)
  refine ⟨((p1*d1 + p2*d2 + p3*d3)*(x1*x1 + x2*x2 + x3*x3) - (p1*x1 + p2*x2 + p3*x3)*(d1*x1 + d2*x2 + d3*x3))/((d2*x3 - d3*x2)*(d2*x3 - d3*x2) + (d3*x1 - d1*x3)*(d3*x1 - d1*x3) +
        (d1*x2 - d2*x1)*(d1*x2 - d2*x1)),
    ((p1*x1 + p2*x2 + p3*x3)*(d1*d1 + d2*d2 + d3*d3) - (p1*d1 + p2*d2 + p3*d3)*(d1*x1 + d2*x2 + d3*x3))/((d2*x3 - d3*x2)*(d2*x3 - d3*x2) + (d3*x1 - d1*x3)*(d3*x1 - d1*x3) + (d1*x2
          - d2*x1)*(d1*x2 - d2*x1)), ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hS]; linear_combination (d2*x3 - d3*x2)*hwp
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hS]; linear_combination (d3*x1 - d1*x3)*hwp
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hS]; linear_combination (d1*x2 - d2*x1)*hwp

theorem p483_ker (s11 s12 s13 s21 s22 s23 s31 s32 s33 : ℝ) (h1 : ¬(s11 = 0 ∧ s12 = 0 ∧ s13 = 0))
    (hdet : s11*(s22*s33 - s23*s32) - s12*(s21*s33 - s23*s31) + s13*(s21*s32 - s22*s31) = 0) :
    ∃ p1 p2 p3 : ℝ, ¬(p1 = 0 ∧ p2 = 0 ∧ p3 = 0) ∧ (s11*p1 + s12*p2 + s13*p3) = 0 ∧ (s21*p1 + s22*p2 + s23*p3) = 0 ∧ (s31*p1 + s32*p2 + s33*p3) = 0 := by
  by_cases hA : ((s12*s23 - s13*s22) = 0 ∧ (s13*s21 - s11*s23) = 0 ∧ (s11*s22 - s12*s21) = 0)
  · obtain ⟨k, k1, k2, k3⟩ := p483_par s11 s12 s13 s21 s22 s23 h1 hA.1 hA.2.1 hA.2.2
    subst k1 k2 k3
    by_cases hB : ((s12*s33 - s13*s32) = 0 ∧ (s13*s31 - s11*s33) = 0 ∧ (s11*s32 - s12*s31) = 0)
    · obtain ⟨l, l1, l2, l3⟩ := p483_par s11 s12 s13 s31 s32 s33 h1 hB.1 hB.2.1 hB.2.2
      subst l1 l2 l3
      by_cases h0 : s11 = 0 ∧ s12 = 0
      · refine ⟨1, 0, 0, fun h => one_ne_zero h.1, ?_, ?_, ?_⟩
        · rw [h0.1]; ring
        · rw [h0.1]; ring
        · rw [h0.1]; ring
      · refine ⟨s12, -s11, 0, fun h => h0 ⟨neg_eq_zero.mp h.2.1, h.1⟩, by ring, by ring, by ring⟩
    · exact ⟨_, _, _, hB, by ring, by ring, by ring⟩
  · refine ⟨_, _, _, hA, by ring, by ring, ?_⟩
    linear_combination hdet

theorem p483_fin (s11 s12 s13 s21 s22 s23 s31 s32 s33 d1 d2 d3 e1 e2 e3 f1 f2 f3 x1 x2 x3 y1 y2 y3 z1 z2 z3 : ℝ)
    (h1 : ¬(s11 = 0 ∧ s12 = 0 ∧ s13 = 0)) (h2 : ¬(s21 = 0 ∧ s22 = 0 ∧ s23 = 0)) (h3 : ¬(s31 = 0 ∧ s32 = 0 ∧ s33 = 0))
    (h1d : (s11*d1 + s12*d2 + s13*d3) = 0) (h1x : (s11*x1 + s12*x2 + s13*x3) = 0) (h2e : (s21*e1 + s22*e2 + s23*e3) = 0) (h2y : (s21*y1 + s22*y2 + s23*y3) = 0)
    (h3f : (s31*f1 + s32*f2 + s33*f3) = 0) (h3z : (s31*z1 + s32*z2 + s33*z3) = 0)
    (hw1 : ¬((d2*x3 - d3*x2) = 0 ∧ (d3*x1 - d1*x3) = 0 ∧ (d1*x2 - d2*x1) = 0)) (hw2 : ¬((e2*y3 - e3*y2) = 0 ∧ (e3*y1 - e1*y3) = 0 ∧ (e1*y2 - e2*y1) = 0))
    (hw3 : ¬((f2*z3 - f3*z2) = 0 ∧ (f3*z1 - f1*z3) = 0 ∧ (f1*z2 - f2*z1) = 0))
    (hdet : s11*(s22*s33 - s23*s32) - s12*(s21*s33 - s23*s31) + s13*(s21*s32 - s22*s31) = 0) :
    ∃ p1 p2 p3 : ℝ, ¬(p1 = 0 ∧ p2 = 0 ∧ p3 = 0) ∧
    (∃ α β : ℝ, p1 = α*d1 + β*x1 ∧ p2 = α*d2 + β*x2 ∧ p3 = α*d3 + β*x3) ∧
    (∃ α β : ℝ, p1 = α*e1 + β*y1 ∧ p2 = α*e2 + β*y2 ∧ p3 = α*e3 + β*y3) ∧
    (∃ α β : ℝ, p1 = α*f1 + β*z1 ∧ p2 = α*f2 + β*z2 ∧ p3 = α*f3 + β*z3) := by
  obtain ⟨p1, p2, p3, hp, q1, q2, q3⟩ := p483_ker s11 s12 s13 s21 s22 s23 s31 s32 s33 h1 hdet
  exact ⟨p1, p2, p3, hp, p483_K s11 s12 s13 d1 d2 d3 x1 x2 x3 p1 p2 p3 h1 h1d h1x q1 hw1,
    p483_K s21 s22 s23 e1 e2 e3 y1 y2 y3 p1 p2 p3 h2 h2e h2y q2 hw2, p483_K s31 s32 s33 f1 f2 f3 z1 z2 z3 p1 p2 p3 h3 h3f h3z q3 hw3⟩

theorem p483_phi (n11 n12 n13 n21 n22 n23 c1 c2 d1 d2 d3 x1 x2 x3 : ℝ) (hw : ¬((d2*x3 - d3*x2) = 0 ∧ (d3*x1 - d1*x3) = 0 ∧ (d1*x2 - d2*x1) = 0))
    (hd1 : (n11*d1 + n12*d2 + n13*d3) = c1) (hx1 : (n11*x1 + n12*x2 + n13*x3) = c1) (hd2 : (n21*d1 + n22*d2 + n23*d3) = c2) (hx2 : (n21*x1 + n22*x2 + n23*x3) = c2)
    (hf : ((c2*n11 - c1*n21) = 0 ∧ (c2*n12 - c1*n22) = 0 ∧ (c2*n13 - c1*n23) = 0)) :
    ((n12*n23 - n13*n22) = 0 ∧ (n13*n21 - n11*n23) = 0 ∧ (n11*n22 - n12*n21) = 0) := by
  by_cases hc1 : c1 = 0
  · by_cases hc2 : c2 = 0
    · subst hc1 hc2
      obtain ⟨k, k1, k2, k3⟩ := p483_perp d1 d2 d3 x1 x2 x3 n11 n12 n13 hw hd1 hx1
      obtain ⟨l, l1, l2, l3⟩ := p483_perp d1 d2 d3 x1 x2 x3 n21 n22 n23 hw hd2 hx2
      subst k1 k2 k3 l1 l2 l3
      exact ⟨by ring, by ring, by ring⟩
    · refine ⟨?_, ?_, ?_⟩
      · have h : c2 * (n12*n23 - n13*n22) = 0 := by linear_combination n23*hf.2.1 - n22*hf.2.2
        exact (mul_eq_zero.mp h).resolve_left hc2
      · have h : c2 * (n13*n21 - n11*n23) = 0 := by linear_combination n21*hf.2.2 - n23*hf.1
        exact (mul_eq_zero.mp h).resolve_left hc2
      · have h : c2 * (n11*n22 - n12*n21) = 0 := by linear_combination n22*hf.1 - n21*hf.2.1
        exact (mul_eq_zero.mp h).resolve_left hc2
  · refine ⟨?_, ?_, ?_⟩
    · have h : c1 * (n12*n23 - n13*n22) = 0 := by linear_combination n13*hf.2.1 - n12*hf.2.2
      exact (mul_eq_zero.mp h).resolve_left hc1
    · have h : c1 * (n13*n21 - n11*n23) = 0 := by linear_combination n11*hf.2.2 - n13*hf.1
      exact (mul_eq_zero.mp h).resolve_left hc1
    · have h : c1 * (n11*n22 - n12*n21) = 0 := by linear_combination n12*hf.1 - n11*hf.2.1
      exact (mul_eq_zero.mp h).resolve_left hc1

theorem p483_A (n11 n12 n13 n21 n22 n23 n31 n32 n33 c1 c2 c3 d1 d2 d3 e1 e2 e3 f1 f2 f3 x1 x2 x3 y1 y2 y3 z1 z2 z3 : ℝ)
    (hn1 : ¬(n11 = 0 ∧ n12 = 0 ∧ n13 = 0)) (hw1 : ¬((d2*x3 - d3*x2) = 0 ∧ (d3*x1 - d1*x3) = 0 ∧ (d1*x2 - d2*x1) = 0)) (hw2 : ¬((e2*y3 - e3*y2) = 0 ∧ (e3*y1 - e1*y3) = 0 ∧ (e1*y2 -
          e2*y1) = 0))
    (hw3 : ¬((f2*z3 - f3*z2) = 0 ∧ (f3*z1 - f1*z3) = 0 ∧ (f1*z2 - f2*z1) = 0))
    (hd1 : (n11*d1 + n12*d2 + n13*d3) = c1) (hx1 : (n11*x1 + n12*x2 + n13*x3) = c1) (hf1 : (n11*f1 + n12*f2 + n13*f3) = c1) (hz1 : (n11*z1 + n12*z2 + n13*z3) = c1)
    (hd2 : (n21*d1 + n22*d2 + n23*d3) = c2) (hx2 : (n21*x1 + n22*x2 + n23*x3) = c2) (he2 : (n21*e1 + n22*e2 + n23*e3) = c2) (hy2 : (n21*y1 + n22*y2 + n23*y3) = c2)
    (he3 : (n31*e1 + n32*e2 + n33*e3) = c3) (hy3 : (n31*y1 + n32*y2 + n33*y3) = c3) (hf3 : (n31*f1 + n32*f2 + n33*f3) = c3) (hz3 : (n31*z1 + n32*z2 + n33*z3) = c3)
    (hf : ((c2*n11 - c1*n21) = 0 ∧ (c2*n12 - c1*n22) = 0 ∧ (c2*n13 - c1*n23) = 0))
    (hg : ¬((c3*n21 - c2*n31) = 0 ∧ (c3*n22 - c2*n32) = 0 ∧ (c3*n23 - c2*n33) = 0)) :
    ∃ p1 p2 p3 : ℝ, ¬(p1 = 0 ∧ p2 = 0 ∧ p3 = 0) ∧
    (∃ α β : ℝ, p1 = α*d1 + β*x1 ∧ p2 = α*d2 + β*x2 ∧ p3 = α*d3 + β*x3) ∧
    (∃ α β : ℝ, p1 = α*e1 + β*y1 ∧ p2 = α*e2 + β*y2 ∧ p3 = α*e3 + β*y3) ∧
    (∃ α β : ℝ, p1 = α*f1 + β*z1 ∧ p2 = α*f2 + β*z2 ∧ p3 = α*f3 + β*z3) := by
  obtain ⟨m1, m2, m3⟩ := p483_phi n11 n12 n13 n21 n22 n23 c1 c2 d1 d2 d3 x1 x2 x3 hw1 hd1 hx1 hd2 hx2 hf
  obtain ⟨k, k1, k2, k3⟩ := p483_par n11 n12 n13 n21 n22 n23 hn1 m1 m2 m3
  subst k1 k2 k3
  have hc : c2 = k*c1 := by linear_combination (-1)*hd2 + k*hd1
  have hf2 : (k*n11*f1 + k*n12*f2 + k*n13*f3) = c2 := by linear_combination k*hf1 - hc
  have hz2 : (k*n11*z1 + k*n12*z2 + k*n13*z3) = c2 := by linear_combination k*hz1 - hc
  refine p483_fin (d2*x3 - d3*x2) (d3*x1 - d1*x3) (d1*x2 - d2*x1) (c3*(k*n11) - c2*n31) (c3*(k*n12) - c2*n32) (c3*(k*n13) - c2*n33) (c3*(k*n11) - c2*n31) (c3*(k*n12) - c2*n32)
        (c3*(k*n13) - c2*n33) d1 d2 d3 e1 e2 e3 f1 f2 f3 x1 x2 x3 y1 y2 y3 z1 z2 z3 hw1 hg hg ?_ ?_ ?_ ?_ ?_ ?_ hw1 hw2 hw3 ?_
  · ring
  · ring
  · linear_combination c3*he2 - c2*he3
  · linear_combination c3*hy2 - c2*hy3
  · linear_combination c3*hf2 - c2*hf3
  · linear_combination c3*hz2 - c2*hz3
  · ring

theorem p483_G (n11 n12 n13 n21 n22 n23 n31 n32 n33 c1 c2 c3 d1 d2 d3 e1 e2 e3 f1 f2 f3 x1 x2 x3 y1 y2 y3 z1 z2 z3 : ℝ)
    (hw1 : ¬((d2*x3 - d3*x2) = 0 ∧ (d3*x1 - d1*x3) = 0 ∧ (d1*x2 - d2*x1) = 0)) (hw2 : ¬((e2*y3 - e3*y2) = 0 ∧ (e3*y1 - e1*y3) = 0 ∧ (e1*y2 - e2*y1) = 0))
    (hw3 : ¬((f2*z3 - f3*z2) = 0 ∧ (f3*z1 - f1*z3) = 0 ∧ (f1*z2 - f2*z1) = 0))
    (hd1 : (n11*d1 + n12*d2 + n13*d3) = c1) (hx1 : (n11*x1 + n12*x2 + n13*x3) = c1) (hf1 : (n11*f1 + n12*f2 + n13*f3) = c1) (hz1 : (n11*z1 + n12*z2 + n13*z3) = c1)
    (hd2 : (n21*d1 + n22*d2 + n23*d3) = c2) (hx2 : (n21*x1 + n22*x2 + n23*x3) = c2) (he2 : (n21*e1 + n22*e2 + n23*e3) = c2) (hy2 : (n21*y1 + n22*y2 + n23*y3) = c2)
    (he3 : (n31*e1 + n32*e2 + n33*e3) = c3) (hy3 : (n31*y1 + n32*y2 + n33*y3) = c3) (hf3 : (n31*f1 + n32*f2 + n33*f3) = c3) (hz3 : (n31*z1 + n32*z2 + n33*z3) = c3)
    (hf : ¬((c2*n11 - c1*n21) = 0 ∧ (c2*n12 - c1*n22) = 0 ∧ (c2*n13 - c1*n23) = 0))
    (hg : ¬((c3*n21 - c2*n31) = 0 ∧ (c3*n22 - c2*n32) = 0 ∧ (c3*n23 - c2*n33) = 0))
    (hh : ¬((c1*n31 - c3*n11) = 0 ∧ (c1*n32 - c3*n12) = 0 ∧ (c1*n33 - c3*n13) = 0)) :
    ∃ p1 p2 p3 : ℝ, ¬(p1 = 0 ∧ p2 = 0 ∧ p3 = 0) ∧
    (∃ α β : ℝ, p1 = α*d1 + β*x1 ∧ p2 = α*d2 + β*x2 ∧ p3 = α*d3 + β*x3) ∧
    (∃ α β : ℝ, p1 = α*e1 + β*y1 ∧ p2 = α*e2 + β*y2 ∧ p3 = α*e3 + β*y3) ∧
    (∃ α β : ℝ, p1 = α*f1 + β*z1 ∧ p2 = α*f2 + β*z2 ∧ p3 = α*f3 + β*z3) := by
  refine p483_fin (c2*n11 - c1*n21) (c2*n12 - c1*n22) (c2*n13 - c1*n23) (c3*n21 - c2*n31) (c3*n22 - c2*n32) (c3*n23 - c2*n33) (c1*n31 - c3*n11) (c1*n32 - c3*n12) (c1*n33 - c3*n13)
        d1 d2 d3 e1 e2 e3 f1 f2 f3 x1 x2 x3 y1 y2 y3 z1 z2 z3 hf hg hh ?_ ?_ ?_ ?_ ?_ ?_ hw1 hw2 hw3 ?_
  · linear_combination c2*hd1 - c1*hd2
  · linear_combination c2*hx1 - c1*hx2
  · linear_combination c3*he2 - c2*he3
  · linear_combination c3*hy2 - c2*hy3
  · linear_combination c1*hf3 - c3*hf1
  · linear_combination c1*hz3 - c3*hz1
  · ring

theorem p483_core (n11 n12 n13 n21 n22 n23 n31 n32 n33 c1 c2 c3 d1 d2 d3 e1 e2 e3 f1 f2 f3 x1 x2 x3 y1 y2 y3 z1 z2 z3 : ℝ)
    (hn1 : ¬(n11 = 0 ∧ n12 = 0 ∧ n13 = 0)) (hn2 : ¬(n21 = 0 ∧ n22 = 0 ∧ n23 = 0)) (hn3 : ¬(n31 = 0 ∧ n32 = 0 ∧ n33 = 0))
    (hw1 : ¬((d2*x3 - d3*x2) = 0 ∧ (d3*x1 - d1*x3) = 0 ∧ (d1*x2 - d2*x1) = 0)) (hw2 : ¬((e2*y3 - e3*y2) = 0 ∧ (e3*y1 - e1*y3) = 0 ∧ (e1*y2 - e2*y1) = 0))
    (hw3 : ¬((f2*z3 - f3*z2) = 0 ∧ (f3*z1 - f1*z3) = 0 ∧ (f1*z2 - f2*z1) = 0))
    (hd1 : (n11*d1 + n12*d2 + n13*d3) = c1) (hx1 : (n11*x1 + n12*x2 + n13*x3) = c1) (hf1 : (n11*f1 + n12*f2 + n13*f3) = c1) (hz1 : (n11*z1 + n12*z2 + n13*z3) = c1)
    (hd2 : (n21*d1 + n22*d2 + n23*d3) = c2) (hx2 : (n21*x1 + n22*x2 + n23*x3) = c2) (he2 : (n21*e1 + n22*e2 + n23*e3) = c2) (hy2 : (n21*y1 + n22*y2 + n23*y3) = c2)
    (he3 : (n31*e1 + n32*e2 + n33*e3) = c3) (hy3 : (n31*y1 + n32*y2 + n33*y3) = c3) (hf3 : (n31*f1 + n32*f2 + n33*f3) = c3) (hz3 : (n31*z1 + n32*z2 + n33*z3) = c3)
    (hdeg : ¬(((n12*n23 - n13*n22) = 0 ∧ (n13*n21 - n11*n23) = 0 ∧ (n11*n22 - n12*n21) = 0) ∧
      ((n22*n33 - n23*n32) = 0 ∧ (n23*n31 - n21*n33) = 0 ∧ (n21*n32 - n22*n31) = 0))) :
    ∃ p1 p2 p3 : ℝ, ¬(p1 = 0 ∧ p2 = 0 ∧ p3 = 0) ∧
    (∃ α β : ℝ, p1 = α*d1 + β*x1 ∧ p2 = α*d2 + β*x2 ∧ p3 = α*d3 + β*x3) ∧
    (∃ α β : ℝ, p1 = α*e1 + β*y1 ∧ p2 = α*e2 + β*y2 ∧ p3 = α*e3 + β*y3) ∧
    (∃ α β : ℝ, p1 = α*f1 + β*z1 ∧ p2 = α*f2 + β*z2 ∧ p3 = α*f3 + β*z3) := by
  by_cases h1 : ((c2*n11 - c1*n21) = 0 ∧ (c2*n12 - c1*n22) = 0 ∧ (c2*n13 - c1*n23) = 0)
  · by_cases h2 : ((c3*n21 - c2*n31) = 0 ∧ (c3*n22 - c2*n32) = 0 ∧ (c3*n23 - c2*n33) = 0)
    · by_cases h3 : ((c1*n31 - c3*n11) = 0 ∧ (c1*n32 - c3*n12) = 0 ∧ (c1*n33 - c3*n13) = 0)
      · exfalso
        exact hdeg ⟨p483_phi n11 n12 n13 n21 n22 n23 c1 c2 d1 d2 d3 x1 x2 x3 hw1 hd1 hx1 hd2 hx2 h1,
          p483_phi n21 n22 n23 n31 n32 n33 c2 c3 e1 e2 e3 y1 y2 y3 hw2 he2 hy2 he3 hy3 h2⟩
      · obtain ⟨p1, p2, p3, hp, r1, r2, r3⟩ := p483_A n21 n22 n23 n31 n32 n33 n11 n12 n13 c2 c3 c1 e1 e2 e3 f1 f2 f3 d1 d2 d3 y1 y2 y3 z1 z2 z3 x1 x2 x3 hn2 hw2 hw3 hw1 he2 hy2
            hd2 hx2 he3 hy3 hf3 hz3 hf1 hz1 hd1 hx1
          h2 h3
        exact ⟨p1, p2, p3, hp, r3, r1, r2⟩
    · exact p483_A n11 n12 n13 n21 n22 n23 n31 n32 n33 c1 c2 c3 d1 d2 d3 e1 e2 e3 f1 f2 f3 x1 x2 x3 y1 y2 y3 z1 z2 z3 hn1 hw1 hw2 hw3 hd1 hx1 hf1 hz1 hd2 hx2 he2 hy2 he3 hy3 hf3
          hz3
        h1 h2
  · by_cases h3 : ((c1*n31 - c3*n11) = 0 ∧ (c1*n32 - c3*n12) = 0 ∧ (c1*n33 - c3*n13) = 0)
    · obtain ⟨p1, p2, p3, hp, r1, r2, r3⟩ := p483_A n31 n32 n33 n11 n12 n13 n21 n22 n23 c3 c1 c2 f1 f2 f3 d1 d2 d3 e1 e2 e3 z1 z2 z3 x1 x2 x3 y1 y2 y3 hn3 hw3 hw1 hw2 hf3 hz3 he3
          hy3 hf1 hz1 hd1 hx1 hd2 hx2 he2 hy2
        h3 h1
      exact ⟨p1, p2, p3, hp, r2, r3, r1⟩
    · by_cases h2 : ((c3*n21 - c2*n31) = 0 ∧ (c3*n22 - c2*n32) = 0 ∧ (c3*n23 - c2*n33) = 0)
      · obtain ⟨p1, p2, p3, hp, r1, r2, r3⟩ := p483_A n21 n22 n23 n31 n32 n33 n11 n12 n13 c2 c3 c1 e1 e2 e3 f1 f2 f3 d1 d2 d3 y1 y2 y3 z1 z2 z3 x1 x2 x3 hn2 hw2 hw3 hw1 he2 hy2
            hd2 hx2 he3 hy3 hf3 hz3 hf1 hz1 hd1 hx1
          h2 h3
        exact ⟨p1, p2, p3, hp, r3, r1, r2⟩
      · exact p483_G n11 n12 n13 n21 n22 n23 n31 n32 n33 c1 c2 c3 d1 d2 d3 e1 e2 e3 f1 f2 f3 x1 x2 x3 y1 y2 y3 z1 z2 z3 hw1 hw2 hw3 hd1 hx1 hf1 hz1 hd2 hx2 he2 hy2 he3 hy3 hf3 hz3
            h1 h2 h3

theorem p483_deg (n11 n12 n13 n21 n22 n23 n31 n32 n33 d1 d2 e1 e2 f1 f2 : ℝ)
    (hn1 : ¬(n11 = 0 ∧ n12 = 0 ∧ n13 = 0)) (hn2 : ¬(n21 = 0 ∧ n22 = 0 ∧ n23 = 0)) (hn3 : ¬(n31 = 0 ∧ n32 = 0 ∧ n33 = 0))
    (H1a : n11*f1 + n12*(f2 - 1) = 0) (H1b : n12*(d1 - 1) + n13*d2 = 0)
    (H2a : n22*d1 + n23*(d2 - 1) = 0) (H2b : n21*e2 + n23*(e1 - 1) = 0)
    (H3a : n31*(e2 - 1) + n33*e1 = 0) (H3b : n31*(f1 - 1) + n32*f2 = 0)
    (hS : d1 + d2 ≠ 1)
    (hm : ((n12*n23 - n13*n22) = 0 ∧ (n13*n21 - n11*n23) = 0 ∧ (n11*n22 - n12*n21) = 0)) (hm' : ((n22*n33 - n23*n32) = 0 ∧ (n23*n31 - n21*n33) = 0 ∧ (n21*n32 - n22*n31) = 0)) :
          False := by
  obtain ⟨k, k1, k2, k3⟩ := p483_par n11 n12 n13 n21 n22 n23 hn1 hm.1 hm.2.1 hm.2.2
  subst k1 k2 k3
  obtain ⟨l, l1, l2, l3⟩ := p483_par _ _ _ n31 n32 n33 hn2 hm'.1 hm'.2.1 hm'.2.2
  subst l1 l2 l3
  have hk : k ≠ 0 := by
    rintro rfl
    exact hn2 ⟨by ring, by ring, by ring⟩
  have hl : l ≠ 0 := by
    rintro rfl
    exact hn3 ⟨by ring, by ring, by ring⟩
  have hlk : l * k ≠ 0 := mul_ne_zero hl hk
  have G2b : n11*e2 + n13*(e1 - 1) = 0 := by
    have h : k * (n11*e2 + n13*(e1 - 1)) = 0 := by linear_combination H2b
    exact (mul_eq_zero.mp h).resolve_left hk
  have G3a : n11*(e2 - 1) + n13*e1 = 0 := by
    have h : (l * k) * (n11*(e2 - 1) + n13*e1) = 0 := by linear_combination H3a
    exact (mul_eq_zero.mp h).resolve_left hlk
  have G3b : n11*(f1 - 1) + n12*f2 = 0 := by
    have h : (l * k) * (n11*(f1 - 1) + n12*f2) = 0 := by linear_combination H3b
    exact (mul_eq_zero.mp h).resolve_left hlk
  have t12 : n12 = n11 := by linear_combination G3b - H1a
  have t13 : n13 = n11 := by linear_combination G3a - G2b
  have t0 : n11 * (d1 + d2 - 1) = 0 := by rw [t12, t13] at H1b; linear_combination H1b
  have t1 : n11 = 0 := (mul_eq_zero.mp t0).resolve_right (fun h => hS (by linarith))
  exact hn1 ⟨t1, t12.trans t1, t13.trans t1⟩

theorem p483_c1 : ∀ (n : ℕ) (A B C D E F X Y Z : EuclideanSpace ℝ (Fin (n + 1))),
    ‖A‖ = 1 → ‖B‖ = 1 → ‖C‖ = 1 → LinearIndependent ℝ ![A, B, C] →
    ‖D‖ = 1 → ‖E‖ = 1 → ‖F‖ = 1 →
    D ∈ Submodule.span ℝ {B, C} → E ∈ Submodule.span ℝ {C, A} → F ∈ Submodule.span ℝ {A, B} →
    A ≠ E → E ≠ F → F ≠ A → B ≠ F → F ≠ D → D ≠ B → C ≠ D → D ≠ E → E ≠ C →
    ‖X‖ = 1 → ‖Y‖ = 1 → ‖Z‖ = 1 →
    X ∈ affineSpan ℝ {B, F, D} → X ∈ affineSpan ℝ {C, D, E} → X ≠ D → X ≠ -D →
    Y ∈ affineSpan ℝ {C, D, E} → Y ∈ affineSpan ℝ {A, E, F} → Y ≠ E → Y ≠ -E →
    Z ∈ affineSpan ℝ {A, E, F} → Z ∈ affineSpan ℝ {B, F, D} → Z ≠ F → Z ≠ -F →
    ∃ P : EuclideanSpace ℝ (Fin (n + 1)), ‖P‖ = 1 ∧ P ∈ Submodule.span ℝ {D, X} ∧
      P ∈ Submodule.span ℝ {E, Y} ∧ P ∈ Submodule.span ℝ {F, Z} := by
  intro n A B C D E F X Y Z hA hB hC hli hD hE hF hDm hEm hFm hAE hEF hFA hBF hFD hDB hCD hDE hEC hX hY hZ
    hX1 hX2 hXD hXD' hY2 hY3 hYE hYE' hZ3 hZ1 hZF hZF'
  obtain ⟨d1, d2, eD⟩ := Submodule.mem_span_pair.mp hDm
  obtain ⟨e1, e2, eE⟩ := Submodule.mem_span_pair.mp hEm
  obtain ⟨f1, f2, eF⟩ := Submodule.mem_span_pair.mp hFm
  have cA : A = (1 : ℝ) • A + (0 : ℝ) • B + (0 : ℝ) • C := by module
  have cB : B = (0 : ℝ) • A + (1 : ℝ) • B + (0 : ℝ) • C := by module
  have cC : C = (0 : ℝ) • A + (0 : ℝ) • B + (1 : ℝ) • C := by module
  have cD : D = (0 : ℝ) • A + d1 • B + d2 • C := by rw [← eD]; module
  have cE : E = e2 • A + (0 : ℝ) • B + e1 • C := by rw [← eE]; module
  have cF : F = f1 • A + f2 • B + (0 : ℝ) • C := by rw [← eF]; module
  obtain ⟨x1, x2, x3, cX, pX1⟩ := p483_plane 0 1 0 f1 f2 0 0 d1 d2 cB cF cD hX1
  obtain ⟨x1', x2', x3', cX', pX2⟩ := p483_plane 0 0 1 0 d1 d2 e2 0 e1 cC cD cE hX2
  obtain ⟨u1, u2, u3⟩ := p483_uniq hli _ _ _ _ _ _ (cX.symm.trans cX')
  subst u1 u2 u3
  obtain ⟨y1, y2, y3, cY, pY2⟩ := p483_plane 0 0 1 0 d1 d2 e2 0 e1 cC cD cE hY2
  obtain ⟨y1', y2', y3', cY', pY3⟩ := p483_plane 1 0 0 e2 0 e1 f1 f2 0 cA cE cF hY3
  obtain ⟨u1, u2, u3⟩ := p483_uniq hli _ _ _ _ _ _ (cY.symm.trans cY')
  subst u1 u2 u3
  obtain ⟨z1, z2, z3, cZ, pZ3⟩ := p483_plane 1 0 0 e2 0 e1 f1 f2 0 cA cE cF hZ3
  obtain ⟨z1', z2', z3', cZ', pZ1⟩ := p483_plane 0 1 0 f1 f2 0 0 d1 d2 cB cF cD hZ1
  obtain ⟨u1, u2, u3⟩ := p483_uniq hli _ _ _ _ _ _ (cZ.symm.trans cZ')
  subst u1 u2 u3
  have F1 : f1 = 0 → f2 = -1 := p483_two hB hF f1 f2 eF hBF.symm
  have F2 : f2 = 0 → f1 = -1 := p483_two' hA hF f1 f2 eF hFA
  have D1 : d1 = 0 → d2 = -1 := p483_two hC hD d1 d2 eD hCD.symm
  have D2 : d2 = 0 → d1 = -1 := p483_two' hB hD d1 d2 eD hDB
  have E1 : e1 = 0 → e2 = -1 := p483_two hA hE e1 e2 eE hAE.symm
  have E2 : e2 = 0 → e1 = -1 := p483_two' hC hE e1 e2 eE hEC
  have FD : ¬(f1 = 0 ∧ d2 = 0) := by
    rintro ⟨a, b⟩
    apply hFD
    rw [← eF, ← eD, a, b, F1 a, D2 b]
    module
  have DE : ¬(d1 = 0 ∧ e2 = 0) := by
    rintro ⟨a, b⟩
    apply hDE
    rw [← eD, ← eE, a, b, D1 a, E2 b]
    module
  have EF : ¬(e1 = 0 ∧ f2 = 0) := by
    rintro ⟨a, b⟩
    apply hEF
    rw [← eE, ← eF, a, b, E1 a, F2 b]
    module
  have hn1 : ¬((f2 - 1) * d2 = 0 ∧ -(f1 * d2) = 0 ∧ f1 * (d1 - 1) = 0) := by
    rintro ⟨a, b, c⟩
    rcases mul_eq_zero.mp (neg_eq_zero.mp b) with h | h
    · have h' := F1 h
      rw [h'] at a
      exact FD ⟨h, by linarith⟩
    · have h' := D2 h
      rw [h'] at c
      exact FD ⟨by linarith, h⟩
  have hn2 : ¬(d1 * (e1 - 1) = 0 ∧ (d2 - 1) * e2 = 0 ∧ -(d1 * e2) = 0) := by
    rintro ⟨a, b, c⟩
    rcases mul_eq_zero.mp (neg_eq_zero.mp c) with h | h
    · have h' := D1 h
      rw [h'] at b
      exact DE ⟨h, by linarith⟩
    · have h' := E2 h
      rw [h'] at a
      exact DE ⟨by linarith, h⟩
  have hn3 : ¬(-(e1 * f2) = 0 ∧ e1 * (f1 - 1) = 0 ∧ (e2 - 1) * f2 = 0) := by
    rintro ⟨a, b, c⟩
    rcases mul_eq_zero.mp (neg_eq_zero.mp a) with h | h
    · have h' := E1 h
      rw [h'] at c
      exact EF ⟨h, by linarith⟩
    · have h' := F2 h
      rw [h'] at b
      exact EF ⟨by linarith, h⟩
  have hS : d1 + d2 ≠ 1 := p483_sum hB hC hD d1 d2 eD.symm hDB hCD
  have hw1 := p483_omega hD hX hXD hXD' 0 d1 d2 x1 x2 x3 cD cX
  have hw2 := p483_omega hE hY hYE hYE' e2 0 e1 y1 y2 y3 cE cY
  have hw3 := p483_omega hF hZ hZF hZF' f1 f2 0 z1 z2 z3 cF cZ
  obtain ⟨p1, p2, p3, hp, ⟨α1, β1, a1, a2, a3⟩, ⟨α2, β2, b1, b2, b3⟩, ⟨α3, β3, g1, g2, g3⟩⟩ :=
    p483_core ((f2 - 1) * d2) (-(f1 * d2)) (f1 * (d1 - 1)) (d1 * (e1 - 1)) ((d2 - 1) * e2) (-(d1 * e2))
      (-(e1 * f2)) (e1 * (f1 - 1)) ((e2 - 1) * f2) (-(f1 * d2)) (-(d1 * e2)) (-(e1 * f2))
      0 d1 d2 e2 0 e1 f1 f2 0 x1 x2 x3 y1 y2 y3 z1 z2 z3 hn1 hn2 hn3 hw1 hw2 hw3
      (by ring) (by linear_combination pX1) (by ring) (by linear_combination pZ1)
      (by ring) (by linear_combination pX2) (by ring) (by linear_combination pY2)
      (by ring) (by linear_combination pY3) (by ring) (by linear_combination pZ3)
      (fun h => p483_deg ((f2 - 1) * d2) (-(f1 * d2)) (f1 * (d1 - 1)) (d1 * (e1 - 1)) ((d2 - 1) * e2)
        (-(d1 * e2)) (-(e1 * f2)) (e1 * (f1 - 1)) ((e2 - 1) * f2) d1 d2 e1 e2 f1 f2 hn1 hn2 hn3
        (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) hS h.1 h.2)
  have hP0 : p1 • A + p2 • B + p3 • C ≠ 0 := fun h => hp (p483_li hli p1 p2 p3 h)
  have m1 : p1 • A + p2 • B + p3 • C ∈ Submodule.span ℝ {D, X} := by
    refine Submodule.mem_span_pair.mpr ⟨α1, β1, ?_⟩
    rw [cD, cX, a1, a2, a3]
    module
  have m2 : p1 • A + p2 • B + p3 • C ∈ Submodule.span ℝ {E, Y} := by
    refine Submodule.mem_span_pair.mpr ⟨α2, β2, ?_⟩
    rw [cE, cY, b1, b2, b3]
    module
  have m3 : p1 • A + p2 • B + p3 • C ∈ Submodule.span ℝ {F, Z} := by
    refine Submodule.mem_span_pair.mpr ⟨α3, β3, ?_⟩
    rw [cF, cZ, g1, g2, g3]
    module
  exact ⟨(‖p1 • A + p2 • B + p3 • C‖⁻¹ : ℝ) • (p1 • A + p2 • B + p3 • C), p483_unit hP0,
    Submodule.smul_mem _ _ m1, Submodule.smul_mem _ _ m2, Submodule.smul_mem _ _ m3⟩

theorem p483_norm3 (v : EuclideanSpace ℝ (Fin 3)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

theorem p483_norm1 (v : EuclideanSpace ℝ (Fin 3)) (h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) : ‖v‖ = 1 := by
  have h1 := p483_norm3 v
  rw [h] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).mp h1

theorem p483_ext3 (u v : EuclideanSpace ℝ (Fin 3)) (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  refine PiLp.ext ?_
  intro i
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2

theorem p483_c2 : ¬ (∀ (A B C D E F : EuclideanSpace ℝ (Fin 3)),
      ‖A‖ = 1 → ‖B‖ = 1 → ‖C‖ = 1 → LinearIndependent ℝ ![A, B, C] →
      ‖D‖ = 1 → ‖E‖ = 1 → ‖F‖ = 1 →
      D ∈ Submodule.span ℝ {B, C} → E ∈ Submodule.span ℝ {C, A} → F ∈ Submodule.span ℝ {A, B} →
      A ≠ E → E ≠ F → F ≠ A → B ≠ F → F ≠ D → D ≠ B → C ≠ D → D ≠ E → E ≠ C →
      ∃ X : EuclideanSpace ℝ (Fin 3), ‖X‖ = 1 ∧ X ∈ affineSpan ℝ {B, F, D} ∧
        X ∈ affineSpan ℝ {C, D, E} ∧ X ≠ D) := by
  intro h
  have key : ∀ A B C D E F : EuclideanSpace ℝ (Fin 3),
      A = WithLp.toLp 2 ![1, 0, 0] → B = WithLp.toLp 2 ![0, 1, 0] → C = WithLp.toLp 2 ![0, 0, 1] →
      D = WithLp.toLp 2 ![0, 3 / 5, 4 / 5] → E = WithLp.toLp 2 ![-4 / 5, 0, 3 / 5] →
      F = WithLp.toLp 2 ![24 / 25, 7 / 25, 0] → False := by
    intro A B C D E F hA hB hC hD hE hF
    have A0 : A 0 = 1 := by rw [hA]; rfl
    have A1 : A 1 = 0 := by rw [hA]; rfl
    have A2 : A 2 = 0 := by rw [hA]; rfl
    have B0 : B 0 = 0 := by rw [hB]; rfl
    have B1 : B 1 = 1 := by rw [hB]; rfl
    have B2 : B 2 = 0 := by rw [hB]; rfl
    have C0 : C 0 = 0 := by rw [hC]; rfl
    have C1 : C 1 = 0 := by rw [hC]; rfl
    have C2 : C 2 = 1 := by rw [hC]; rfl
    have D0 : D 0 = 0 := by rw [hD]; rfl
    have D1 : D 1 = 3 / 5 := by rw [hD]; rfl
    have D2 : D 2 = 4 / 5 := by rw [hD]; rfl
    have E0 : E 0 = -4 / 5 := by rw [hE]; rfl
    have E1 : E 1 = 0 := by rw [hE]; rfl
    have E2 : E 2 = 3 / 5 := by rw [hE]; rfl
    have F0 : F 0 = 24 / 25 := by rw [hF]; rfl
    have F1 : F 1 = 7 / 25 := by rw [hF]; rfl
    have F2 : F 2 = 0 := by rw [hF]; rfl
    have ne0 : ∀ U W : EuclideanSpace ℝ (Fin 3), U 0 ≠ W 0 → U ≠ W := fun U W hne e => hne (by rw [e])
    have ne1 : ∀ U W : EuclideanSpace ℝ (Fin 3), U 1 ≠ W 1 → U ≠ W := fun U W hne e => hne (by rw [e])
    obtain ⟨X, hX, hX1, hX2, hXD⟩ := h A B C D E F
      (p483_norm1 A (by rw [A0, A1, A2]; norm_num only))
      (p483_norm1 B (by rw [B0, B1, B2]; norm_num only))
      (p483_norm1 C (by rw [C0, C1, C2]; norm_num only))
      (by
        refine Fintype.linearIndependent_iff.mpr ?_
        intro g hg
        rw [Fin.sum_univ_three] at hg
        have c0 : g 0 * A 0 + g 1 * B 0 + g 2 * C 0 = 0 :=
          congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hg
        have c1 : g 0 * A 1 + g 1 * B 1 + g 2 * C 1 = 0 :=
          congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hg
        have c2 : g 0 * A 2 + g 1 * B 2 + g 2 * C 2 = 0 :=
          congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hg
        rw [A0, B0, C0] at c0
        rw [A1, B1, C1] at c1
        rw [A2, B2, C2] at c2
        intro i
        match i with
        | 0 => linarith
        | 1 => linarith
        | 2 => linarith)
      (p483_norm1 D (by rw [D0, D1, D2]; norm_num only))
      (p483_norm1 E (by rw [E0, E1, E2]; norm_num only))
      (p483_norm1 F (by rw [F0, F1, F2]; norm_num only))
      (Submodule.mem_span_pair.mpr ⟨3 / 5, 4 / 5, p483_ext3 _ _
        (show (3 / 5 : ℝ) * B 0 + (4 / 5 : ℝ) * C 0 = D 0 by rw [B0, C0, D0]; norm_num only)
        (show (3 / 5 : ℝ) * B 1 + (4 / 5 : ℝ) * C 1 = D 1 by rw [B1, C1, D1]; norm_num only)
        (show (3 / 5 : ℝ) * B 2 + (4 / 5 : ℝ) * C 2 = D 2 by rw [B2, C2, D2]; norm_num only)⟩)
      (Submodule.mem_span_pair.mpr ⟨3 / 5, -4 / 5, p483_ext3 _ _
        (show (3 / 5 : ℝ) * C 0 + (-4 / 5 : ℝ) * A 0 = E 0 by rw [C0, A0, E0]; norm_num only)
        (show (3 / 5 : ℝ) * C 1 + (-4 / 5 : ℝ) * A 1 = E 1 by rw [C1, A1, E1]; norm_num only)
        (show (3 / 5 : ℝ) * C 2 + (-4 / 5 : ℝ) * A 2 = E 2 by rw [C2, A2, E2]; norm_num only)⟩)
      (Submodule.mem_span_pair.mpr ⟨24 / 25, 7 / 25, p483_ext3 _ _
        (show (24 / 25 : ℝ) * A 0 + (7 / 25 : ℝ) * B 0 = F 0 by rw [A0, B0, F0]; norm_num only)
        (show (24 / 25 : ℝ) * A 1 + (7 / 25 : ℝ) * B 1 = F 1 by rw [A1, B1, F1]; norm_num only)
        (show (24 / 25 : ℝ) * A 2 + (7 / 25 : ℝ) * B 2 = F 2 by rw [A2, B2, F2]; norm_num only)⟩)
      (ne0 A E (by rw [A0, E0]; norm_num only))
      (ne0 E F (by rw [E0, F0]; norm_num only))
      (ne0 F A (by rw [F0, A0]; norm_num only))
      (ne0 B F (by rw [B0, F0]; norm_num only))
      (ne0 F D (by rw [F0, D0]; norm_num only))
      (ne1 D B (by rw [D1, B1]; norm_num only))
      (ne1 C D (by rw [C1, D1]; norm_num only))
      (ne0 D E (by rw [D0, E0]; norm_num only))
      (ne0 E C (by rw [E0, C0]; norm_num only))
    obtain ⟨s, t, e1⟩ := p483_aff hX1
    obtain ⟨s', t', e2⟩ := p483_aff hX2
    have a0 : X 0 = B 0 + s * (F 0 - B 0) + t * (D 0 - B 0) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e1
    have a1 : X 1 = B 1 + s * (F 1 - B 1) + t * (D 1 - B 1) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e1
    have a2 : X 2 = B 2 + s * (F 2 - B 2) + t * (D 2 - B 2) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e1
    have b0 : X 0 = C 0 + s' * (D 0 - C 0) + t' * (E 0 - C 0) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e2
    have b1 : X 1 = C 1 + s' * (D 1 - C 1) + t' * (E 1 - C 1) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e2
    have b2 : X 2 = C 2 + s' * (D 2 - C 2) + t' * (E 2 - C 2) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e2
    rw [B0, F0, D0] at a0
    rw [B1, F1, D1] at a1
    rw [B2, F2, D2] at a2
    rw [C0, D0, E0] at b0
    rw [C1, D1, E1] at b1
    rw [C2, D2, E2] at b2
    have L1 : 3 * X 0 + 4 * X 1 + 2 * X 2 = 4 := by linear_combination 3 * a0 + 4 * a1 + 2 * a2
    have L2 : -3 * X 0 + 2 * X 1 + 6 * X 2 = 6 := by linear_combination (-3 : ℝ) * b0 + 2 * b1 + 6 * b2
    have N : X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 = 1 := by rw [← p483_norm3, hX, one_pow]
    obtain ⟨z0, z1, z2⟩ := p483_sq (X 0) (X 1 - 3 / 5) (X 2 - 4 / 5)
      (by linear_combination N - (1 / 5 : ℝ) * L1 - (1 / 5 : ℝ) * L2)
    exact hXD (p483_ext3 X D (by rw [z0, D0]) (by rw [D1]; linarith) (by rw [D2]; linarith))
  exact key _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl

end Mo304307Corrected

open OMA.S_mo_304307 Mo304307Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_304307.main := by
  exact ⟨p483_c1, p483_c2⟩
