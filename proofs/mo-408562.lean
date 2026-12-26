import OMAStatements.S_mo_408562

import Mathlib

/-!
# Good drawing in which edges of distinct components of G − S do not cross (end-vertex reading), |S| ≤ 2

Straight-line drawing with all vertices on the cubic y = x³. Let m be the number of components of G − S and
L = 2m + 1. A vertex of the k-th component gets an abscissa in (k, k + 1] (k + 1/(n + 1) for the n-th vertex);
the at most two vertices of S get the abscissas 0 and −L (`p389_coords`).

General position (`p389_gp`): three points of the cubic with abscissas a, b, c are collinear iff
(b − a)(c − a)(c − b)(a + b + c) = 0, and a + b + c ≠ 0 for distinct abscissas from (0, L/2) ∪ {0} ∪ {−L}.

Good drawing (`p389_draw`, `p389_good`): for injective positions with no three collinear, the segments form a
`Drawing`; two segments with parallel directions and a common interior point would give three collinear
vertices (`p389_par`); otherwise they have at most one common point, and none if they share a vertex
(`p389_uniq`); at a crossing the affine homeomorphism `p389_psi` that sends the crossing point to the origin and
the two directions to the axes, restricted to the preimage of a small open box, is the chart required by
`ProperCrossing` (`p389_chart`).

Separation (`p389_side`, `p389_sep_real`): the line through the points with abscissas r, r' meets the cubic again
only at abscissa −r − r'; its equation evaluated at (y, y³) is (y − r)(y − r')(y + r + r'). An edge with an end
vertex in a component has its other end in the same component or in S (`p389_end`). For two such edges of
different components the two ends of one edge lie on one side of the line of the other (nine sign cases), so the
open segments are disjoint.
-/

namespace Mo408562Corrected
open OMA.S_mo_408562

def p389_seg (P Q : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ z.1 = P.1 + t * (Q.1 - P.1) ∧ z.2 = P.2 + t * (Q.2 - P.2)}

theorem p389_seg_symm (P Q : ℝ × ℝ) : p389_seg P Q = p389_seg Q P := by
  ext z
  constructor
  · rintro ⟨t, h0, h1, hx, hy⟩
    exact ⟨1 - t, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩
  · rintro ⟨t, h0, h1, hx, hy⟩
    exact ⟨1 - t, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩

theorem p389_uniq (P Q R T : ℝ × ℝ)
    (hD : (Q.1 - P.1) * (T.2 - R.2) - (Q.2 - P.2) * (T.1 - R.1) ≠ 0) (t s t' s' : ℝ)
    (e1 : P.1 + t * (Q.1 - P.1) = R.1 + s * (T.1 - R.1))
    (e2 : P.2 + t * (Q.2 - P.2) = R.2 + s * (T.2 - R.2))
    (f1 : P.1 + t' * (Q.1 - P.1) = R.1 + s' * (T.1 - R.1))
    (f2 : P.2 + t' * (Q.2 - P.2) = R.2 + s' * (T.2 - R.2)) : t = t' ∧ s = s' := by
  have h1 : (t - t') * ((Q.1 - P.1) * (T.2 - R.2) - (Q.2 - P.2) * (T.1 - R.1)) = 0 := by
    linear_combination (T.2 - R.2) * (e1 - f1) - (T.1 - R.1) * (e2 - f2)
  have h2 : (s - s') * ((Q.1 - P.1) * (T.2 - R.2) - (Q.2 - P.2) * (T.1 - R.1)) = 0 := by
    linear_combination (Q.2 - P.2) * (e1 - f1) - (Q.1 - P.1) * (e2 - f2)
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hD),
    sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hD)⟩

theorem p389_par (P Q R T : ℝ × ℝ)
    (hD : (Q.1 - P.1) * (T.2 - R.2) - (Q.2 - P.2) * (T.1 - R.1) = 0) (z : ℝ × ℝ)
    (h1 : z ∈ p389_seg P Q) (h2 : z ∈ p389_seg R T) :
    (Q.1 - P.1) * (R.2 - P.2) - (Q.2 - P.2) * (R.1 - P.1) = 0 ∧
      (Q.1 - P.1) * (T.2 - P.2) - (Q.2 - P.2) * (T.1 - P.1) = 0 := by
  obtain ⟨t, -, -, hx, hy⟩ := h1
  obtain ⟨s, -, -, hx', hy'⟩ := h2
  have e1 : P.1 + t * (Q.1 - P.1) = R.1 + s * (T.1 - R.1) := hx.symm.trans hx'
  have e2 : P.2 + t * (Q.2 - P.2) = R.2 + s * (T.2 - R.2) := hy.symm.trans hy'
  constructor
  · linear_combination (-(Q.1 - P.1)) * e2 + (Q.2 - P.2) * e1 - s * hD
  · linear_combination (-(Q.1 - P.1)) * e2 + (Q.2 - P.2) * e1 + (1 - s) * hD

noncomputable def p389_psi (z : ℝ × ℝ) (u1 u2 w1 w2 : ℝ) (hD : u1 * w2 - u2 * w1 ≠ 0) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun y := (((y.1 - z.1) * w2 - (y.2 - z.2) * w1) / (u1 * w2 - u2 * w1),
    (u1 * (y.2 - z.2) - u2 * (y.1 - z.1)) / (u1 * w2 - u2 * w1))
  invFun q := (z.1 + q.1 * u1 + q.2 * w1, z.2 + q.1 * u2 + q.2 * w2)
  left_inv y := by
    refine Prod.ext ?_ ?_
    · show z.1 + ((y.1 - z.1) * w2 - (y.2 - z.2) * w1) / (u1 * w2 - u2 * w1) * u1 +
        (u1 * (y.2 - z.2) - u2 * (y.1 - z.1)) / (u1 * w2 - u2 * w1) * w1 = y.1
      have h : ((y.1 - z.1) * w2 - (y.2 - z.2) * w1) / (u1 * w2 - u2 * w1) * u1 +
          (u1 * (y.2 - z.2) - u2 * (y.1 - z.1)) / (u1 * w2 - u2 * w1) * w1 = y.1 - z.1 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]
        ring
      linarith
    · show z.2 + ((y.1 - z.1) * w2 - (y.2 - z.2) * w1) / (u1 * w2 - u2 * w1) * u2 +
        (u1 * (y.2 - z.2) - u2 * (y.1 - z.1)) / (u1 * w2 - u2 * w1) * w2 = y.2
      have h : ((y.1 - z.1) * w2 - (y.2 - z.2) * w1) / (u1 * w2 - u2 * w1) * u2 +
          (u1 * (y.2 - z.2) - u2 * (y.1 - z.1)) / (u1 * w2 - u2 * w1) * w2 = y.2 - z.2 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]
        ring
      linarith
  right_inv q := by
    refine Prod.ext ?_ ?_
    · show ((z.1 + q.1 * u1 + q.2 * w1 - z.1) * w2 - (z.2 + q.1 * u2 + q.2 * w2 - z.2) * w1) /
        (u1 * w2 - u2 * w1) = q.1
      rw [div_eq_iff hD]
      ring
    · show (u1 * (z.2 + q.1 * u2 + q.2 * w2 - z.2) - u2 * (z.1 + q.1 * u1 + q.2 * w1 - z.1)) /
        (u1 * w2 - u2 * w1) = q.2
      rw [div_eq_iff hD]
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem p389_psi_line1 (z : ℝ × ℝ) (u1 u2 w1 w2 : ℝ) (hD : u1 * w2 - u2 * w1 ≠ 0) (y : ℝ × ℝ)
    (α : ℝ) (h1 : y.1 = z.1 + α * u1) (h2 : y.2 = z.2 + α * u2) :
    p389_psi z u1 u2 w1 w2 hD y = (α, 0) := by
  refine Prod.ext ?_ ?_
  · show ((y.1 - z.1) * w2 - (y.2 - z.2) * w1) / (u1 * w2 - u2 * w1) = α
    rw [div_eq_iff hD, h1, h2]
    ring
  · show (u1 * (y.2 - z.2) - u2 * (y.1 - z.1)) / (u1 * w2 - u2 * w1) = 0
    rw [div_eq_iff hD, h1, h2]
    ring

theorem p389_psi_line2 (z : ℝ × ℝ) (u1 u2 w1 w2 : ℝ) (hD : u1 * w2 - u2 * w1 ≠ 0) (y : ℝ × ℝ)
    (β : ℝ) (h1 : y.1 = z.1 + β * w1) (h2 : y.2 = z.2 + β * w2) :
    p389_psi z u1 u2 w1 w2 hD y = (0, β) := by
  refine Prod.ext ?_ ?_
  · show ((y.1 - z.1) * w2 - (y.2 - z.2) * w1) / (u1 * w2 - u2 * w1) = 0
    rw [div_eq_iff hD, h1, h2]
    ring
  · show (u1 * (y.2 - z.2) - u2 * (y.1 - z.1)) / (u1 * w2 - u2 * w1) = β
    rw [div_eq_iff hD, h1, h2]
    ring

theorem p389_psi_symm (z : ℝ × ℝ) (u1 u2 w1 w2 : ℝ) (hD : u1 * w2 - u2 * w1 ≠ 0) (q : ℝ × ℝ) :
    (p389_psi z u1 u2 w1 w2 hD).symm q = (z.1 + q.1 * u1 + q.2 * w1, z.2 + q.1 * u2 + q.2 * w2) :=
  rfl

theorem p389_box_open (a b c d : ℝ) :
    IsOpen {q : ℝ × ℝ | (a < q.1 ∧ q.1 < b) ∧ (c < q.2 ∧ q.2 < d)} :=
  (isOpen_Ioo (a := a) (b := b)).prod (isOpen_Ioo (a := c) (b := d))

theorem p389_chart (P Q R T : ℝ × ℝ)
    (hD : (Q.1 - P.1) * (T.2 - R.2) - (Q.2 - P.2) * (T.1 - R.1) ≠ 0) (z : ℝ × ℝ)
    (h1 : z ∈ p389_seg P Q) (h2 : z ∈ p389_seg R T) :
    OMA.S_mo_408562.ProperCrossing (p389_seg P Q) (p389_seg R T) z := by
  obtain ⟨t0, ht0, ht1, hx, hy⟩ := h1
  obtain ⟨s0, hs0, hs1, hx', hy'⟩ := h2
  have hop := p389_box_open (-t0) (1 - t0) (-s0) (1 - s0)
  have hzz : p389_psi z (Q.1 - P.1) (Q.2 - P.2) (T.1 - R.1) (T.2 - R.2) hD z = (0, 0) :=
    p389_psi_line1 z _ _ _ _ hD z 0 (by ring) (by ring)
  refine ⟨Homeomorph.toOpenPartialHomeomorphOfImageEq
    (p389_psi z (Q.1 - P.1) (Q.2 - P.2) (T.1 - R.1) (T.2 - R.2) hD)
    (p389_psi z (Q.1 - P.1) (Q.2 - P.2) (T.1 - R.1) (T.2 - R.2) hD ⁻¹'
      {q : ℝ × ℝ | (-t0 < q.1 ∧ q.1 < 1 - t0) ∧ (-s0 < q.2 ∧ q.2 < 1 - s0)})
    (hop.preimage (p389_psi z (Q.1 - P.1) (Q.2 - P.2) (T.1 - R.1) (T.2 - R.2) hD).continuous)
    {q : ℝ × ℝ | (-t0 < q.1 ∧ q.1 < 1 - t0) ∧ (-s0 < q.2 ∧ q.2 < 1 - s0)}
    (Homeomorph.image_preimage _ _), ?_, ?_, ?_, ?_⟩
  · show p389_psi z (Q.1 - P.1) (Q.2 - P.2) (T.1 - R.1) (T.2 - R.2) hD z ∈
      {q : ℝ × ℝ | (-t0 < q.1 ∧ q.1 < 1 - t0) ∧ (-s0 < q.2 ∧ q.2 < 1 - s0)}
    rw [hzz]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · exact hzz
  · show p389_psi z (Q.1 - P.1) (Q.2 - P.2) (T.1 - R.1) (T.2 - R.2) hD ''
        (p389_seg P Q ∩ (p389_psi z (Q.1 - P.1) (Q.2 - P.2) (T.1 - R.1) (T.2 - R.2) hD ⁻¹'
          {q : ℝ × ℝ | (-t0 < q.1 ∧ q.1 < 1 - t0) ∧ (-s0 < q.2 ∧ q.2 < 1 - s0)})) =
      {q : ℝ × ℝ | q ∈ {q : ℝ × ℝ | (-t0 < q.1 ∧ q.1 < 1 - t0) ∧ (-s0 < q.2 ∧ q.2 < 1 - s0)} ∧
        q.2 = 0}
    ext q
    constructor
    · rintro ⟨y, ⟨⟨t, -, -, hyx, hyy⟩, hys⟩, rfl⟩
      have hΨ : p389_psi z (Q.1 - P.1) (Q.2 - P.2) (T.1 - R.1) (T.2 - R.2) hD y = (t - t0, 0) :=
        p389_psi_line1 z _ _ _ _ hD y (t - t0) (by rw [hyx, hx]; ring) (by rw [hyy, hy]; ring)
      exact ⟨hys, by rw [hΨ]⟩
    · rintro ⟨hq, hq2⟩
      refine ⟨(p389_psi z (Q.1 - P.1) (Q.2 - P.2) (T.1 - R.1) (T.2 - R.2) hD).symm q,
        ⟨⟨t0 + q.1, by linarith [hq.1.1], by linarith [hq.1.2], ?_, ?_⟩, ?_⟩,
        Homeomorph.apply_symm_apply _ q⟩
      · rw [p389_psi_symm, hq2]
        show z.1 + q.1 * (Q.1 - P.1) + 0 * (T.1 - R.1) = P.1 + (t0 + q.1) * (Q.1 - P.1)
        rw [hx]
        ring
      · rw [p389_psi_symm, hq2]
        show z.2 + q.1 * (Q.2 - P.2) + 0 * (T.2 - R.2) = P.2 + (t0 + q.1) * (Q.2 - P.2)
        rw [hy]
        ring
      · show p389_psi z (Q.1 - P.1) (Q.2 - P.2) (T.1 - R.1) (T.2 - R.2) hD
          ((p389_psi z (Q.1 - P.1) (Q.2 - P.2) (T.1 - R.1) (T.2 - R.2) hD).symm q) ∈
          {q : ℝ × ℝ | (-t0 < q.1 ∧ q.1 < 1 - t0) ∧ (-s0 < q.2 ∧ q.2 < 1 - s0)}
        rw [Homeomorph.apply_symm_apply]
        exact hq
  · show p389_psi z (Q.1 - P.1) (Q.2 - P.2) (T.1 - R.1) (T.2 - R.2) hD ''
        (p389_seg R T ∩ (p389_psi z (Q.1 - P.1) (Q.2 - P.2) (T.1 - R.1) (T.2 - R.2) hD ⁻¹'
          {q : ℝ × ℝ | (-t0 < q.1 ∧ q.1 < 1 - t0) ∧ (-s0 < q.2 ∧ q.2 < 1 - s0)})) =
      {q : ℝ × ℝ | q ∈ {q : ℝ × ℝ | (-t0 < q.1 ∧ q.1 < 1 - t0) ∧ (-s0 < q.2 ∧ q.2 < 1 - s0)} ∧
        q.1 = 0}
    ext q
    constructor
    · rintro ⟨y, ⟨⟨s, -, -, hyx, hyy⟩, hys⟩, rfl⟩
      have hΨ : p389_psi z (Q.1 - P.1) (Q.2 - P.2) (T.1 - R.1) (T.2 - R.2) hD y = (0, s - s0) :=
        p389_psi_line2 z _ _ _ _ hD y (s - s0) (by rw [hyx, hx']; ring) (by rw [hyy, hy']; ring)
      exact ⟨hys, by rw [hΨ]⟩
    · rintro ⟨hq, hq1⟩
      refine ⟨(p389_psi z (Q.1 - P.1) (Q.2 - P.2) (T.1 - R.1) (T.2 - R.2) hD).symm q,
        ⟨⟨s0 + q.2, by linarith [hq.2.1], by linarith [hq.2.2], ?_, ?_⟩, ?_⟩,
        Homeomorph.apply_symm_apply _ q⟩
      · rw [p389_psi_symm, hq1]
        show z.1 + 0 * (Q.1 - P.1) + q.2 * (T.1 - R.1) = R.1 + (s0 + q.2) * (T.1 - R.1)
        rw [hx']
        ring
      · rw [p389_psi_symm, hq1]
        show z.2 + 0 * (Q.2 - P.2) + q.2 * (T.2 - R.2) = R.2 + (s0 + q.2) * (T.2 - R.2)
        rw [hy']
        ring
      · show p389_psi z (Q.1 - P.1) (Q.2 - P.2) (T.1 - R.1) (T.2 - R.2) hD
          ((p389_psi z (Q.1 - P.1) (Q.2 - P.2) (T.1 - R.1) (T.2 - R.2) hD).symm q) ∈
          {q : ℝ × ℝ | (-t0 < q.1 ∧ q.1 < 1 - t0) ∧ (-s0 < q.2 ∧ q.2 < 1 - s0)}
        rw [Homeomorph.apply_symm_apply]
        exact hq

noncomputable def p389_arc (P Q : ℝ × ℝ) (t : unitInterval) : ℝ × ℝ :=
  (P.1 + (t : ℝ) * (Q.1 - P.1), P.2 + (t : ℝ) * (Q.2 - P.2))

theorem p389_arc_cont (P Q : ℝ × ℝ) : Continuous (p389_arc P Q) := by
  unfold p389_arc
  fun_prop

theorem p389_arc_inj (P Q : ℝ × ℝ) (h : P ≠ Q) : Function.Injective (p389_arc P Q) := by
  intro t t' htt
  have h1 : P.1 + (t : ℝ) * (Q.1 - P.1) = P.1 + (t' : ℝ) * (Q.1 - P.1) := congrArg Prod.fst htt
  have h2 : P.2 + (t : ℝ) * (Q.2 - P.2) = P.2 + (t' : ℝ) * (Q.2 - P.2) := congrArg Prod.snd htt
  apply Subtype.ext
  by_contra hne
  apply h
  have hne' : (t : ℝ) - t' ≠ 0 := sub_ne_zero.mpr hne
  refine Prod.ext ?_ ?_
  · have h3 : ((t : ℝ) - t') * (Q.1 - P.1) = 0 := by linarith
    have h4 := (mul_eq_zero.mp h3).resolve_left hne'
    linarith
  · have h3 : ((t : ℝ) - t') * (Q.2 - P.2) = 0 := by linarith
    have h4 := (mul_eq_zero.mp h3).resolve_left hne'
    linarith

theorem p389_arc_zero (P Q : ℝ × ℝ) : p389_arc P Q 0 = P := by
  refine Prod.ext ?_ ?_
  · show P.1 + ((0 : unitInterval) : ℝ) * (Q.1 - P.1) = P.1
    rw [Set.Icc.coe_zero]
    ring
  · show P.2 + ((0 : unitInterval) : ℝ) * (Q.2 - P.2) = P.2
    rw [Set.Icc.coe_zero]
    ring

theorem p389_arc_one (P Q : ℝ × ℝ) : p389_arc P Q 1 = Q := by
  refine Prod.ext ?_ ?_
  · show P.1 + ((1 : unitInterval) : ℝ) * (Q.1 - P.1) = Q.1
    rw [Set.Icc.coe_one]
    ring
  · show P.2 + ((1 : unitInterval) : ℝ) * (Q.2 - P.2) = Q.2
    rw [Set.Icc.coe_one]
    ring

theorem p389_arc_image (P Q : ℝ × ℝ) : p389_arc P Q '' Set.Ioo 0 1 = p389_seg P Q := by
  ext z
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨(t : ℝ), h0, h1, rfl, rfl⟩
  · rintro ⟨t, h0, h1, hx, hy⟩
    exact ⟨⟨t, ⟨h0.le, h1.le⟩⟩, ⟨h0, h1⟩, Prod.ext hx.symm hy.symm⟩

theorem p389_good {V : Type*} (G : SimpleGraph V) (d : OMA.S_mo_408562.Drawing G)
    (pos : V → ℝ × ℝ)
    (hgp : ∀ a b c : V, a ≠ b → a ≠ c → b ≠ c →
      ((pos b).1 - (pos a).1) * ((pos c).2 - (pos a).2) -
        ((pos b).2 - (pos a).2) * ((pos c).1 - (pos a).1) ≠ 0)
    (src tgt : G.edgeSet → V) (hst : ∀ e : G.edgeSet, e.val = s(src e, tgt e))
    (hne : ∀ e : G.edgeSet, src e ≠ tgt e)
    (hint : ∀ e : G.edgeSet,
      OMA.S_mo_408562.edgeInterior d e = p389_seg (pos (src e)) (pos (tgt e))) :
    OMA.S_mo_408562.IsGood d := by
  unfold OMA.S_mo_408562.IsGood
  intro e f hef
  simp only [hint]
  by_cases hD : ((pos (tgt e)).1 - (pos (src e)).1) * ((pos (tgt f)).2 - (pos (src f)).2) -
      ((pos (tgt e)).2 - (pos (src e)).2) * ((pos (tgt f)).1 - (pos (src f)).1) = 0
  · have hemp : ∀ z, z ∈ p389_seg (pos (src e)) (pos (tgt e)) →
        z ∈ p389_seg (pos (src f)) (pos (tgt f)) → False := by
      intro z h1 h2
      obtain ⟨hR, hT⟩ := p389_par _ _ _ _ hD z h1 h2
      by_cases hc : src f = src e ∨ src f = tgt e
      · by_cases hd : tgt f = src e ∨ tgt f = tgt e
        · apply hef
          apply Subtype.ext
          rw [hst e, hst f]
          rcases hc with hc | hc <;> rcases hd with hd | hd
          · exact absurd (hc.trans hd.symm) (hne f)
          · rw [hc, hd]
          · rw [hc, hd]
            exact Sym2.eq_swap
          · exact absurd (hc.trans hd.symm) (hne f)
        · exact hgp (src e) (tgt e) (tgt f) (hne e) (Ne.symm (not_or.mp hd).1)
            (Ne.symm (not_or.mp hd).2) hT
      · exact hgp (src e) (tgt e) (src f) (hne e) (Ne.symm (not_or.mp hc).1)
          (Ne.symm (not_or.mp hc).2) hR
    exact ⟨fun x hx => (hemp x hx.1 hx.2).elim, fun p hp => (hemp p hp.1 hp.2).elim,
      fun _ => Set.disjoint_left.mpr (fun z h1 h2 => hemp z h1 h2)⟩
  · refine ⟨?_, fun p hp => p389_chart _ _ _ _ hD p hp.1 hp.2, ?_⟩
    · rintro x ⟨⟨t, -, -, hx1, hx2⟩, ⟨s, -, -, hx1', hx2'⟩⟩ y
        ⟨⟨t', -, -, hy1, hy2⟩, ⟨s', -, -, hy1', hy2'⟩⟩
      obtain ⟨htt, -⟩ := p389_uniq _ _ _ _ hD t s t' s' (hx1.symm.trans hx1')
        (hx2.symm.trans hx2') (hy1.symm.trans hy1') (hy2.symm.trans hy2')
      exact Prod.ext (by rw [hx1, hy1, htt]) (by rw [hx2, hy2, htt])
    · rintro ⟨v, hve, hvf⟩
      rw [hst e, Sym2.mem_iff] at hve
      rw [hst f, Sym2.mem_iff] at hvf
      refine Set.disjoint_left.mpr ?_
      rintro z ⟨t, ht0, ht1, hz1, hz2⟩ ⟨s, hs0, hs1, hz1', hz2'⟩
      have key : ∀ τ σ : ℝ,
          (pos (src e)).1 + τ * ((pos (tgt e)).1 - (pos (src e)).1) =
            (pos (src f)).1 + σ * ((pos (tgt f)).1 - (pos (src f)).1) →
          (pos (src e)).2 + τ * ((pos (tgt e)).2 - (pos (src e)).2) =
            (pos (src f)).2 + σ * ((pos (tgt f)).2 - (pos (src f)).2) → t = τ :=
        fun τ σ g1 g2 => (p389_uniq _ _ _ _ hD t s τ σ (hz1.symm.trans hz1')
          (hz2.symm.trans hz2') g1 g2).1
      rcases hve with hve | hve <;> rcases hvf with hvf | hvf
      · have hp : pos (src e) = pos (src f) := by rw [← hve, ← hvf]
        have h0 := key 0 0 (by rw [hp]; ring) (by rw [hp]; ring)
        linarith
      · have hp : pos (src e) = pos (tgt f) := by rw [← hve, ← hvf]
        have h0 := key 0 1 (by rw [hp]; ring) (by rw [hp]; ring)
        linarith
      · have hp : pos (tgt e) = pos (src f) := by rw [← hve, ← hvf]
        have h0 := key 1 0 (by rw [← hp]; ring) (by rw [← hp]; ring)
        linarith
      · have hp : pos (tgt e) = pos (tgt f) := by rw [← hve, ← hvf]
        have h0 := key 1 1 (by rw [← hp]; ring) (by rw [← hp]; ring)
        linarith

theorem p389_draw {V : Type*} (G : SimpleGraph V) (pos : V → ℝ × ℝ)
    (hinj : Function.Injective pos)
    (hgp : ∀ a b c : V, a ≠ b → a ≠ c → b ≠ c →
      ((pos b).1 - (pos a).1) * ((pos c).2 - (pos a).2) -
        ((pos b).2 - (pos a).2) * ((pos c).1 - (pos a).1) ≠ 0) :
    ∃ d : OMA.S_mo_408562.Drawing G, OMA.S_mo_408562.IsGood d ∧
      ∀ (e : G.edgeSet) (a b : V), e.val = s(a, b) →
        OMA.S_mo_408562.edgeInterior d e = p389_seg (pos a) (pos b) := by
  have hex : ∀ e : G.edgeSet, ∃ a b : V, e.val = s(a, b) ∧ a ≠ b := by
    rintro ⟨e, he⟩
    revert he
    refine Sym2.ind (fun a b he => ?_) e
    exact ⟨a, b, rfl, G.ne_of_adj (show G.Adj a b from he)⟩
  choose src tgt hst hne using hex
  have hcont : ∀ e : G.edgeSet, Continuous (p389_arc (pos (src e)) (pos (tgt e))) :=
    fun e => p389_arc_cont _ _
  have hainj : ∀ e : G.edgeSet, Function.Injective (p389_arc (pos (src e)) (pos (tgt e))) :=
    fun e => p389_arc_inj _ _ (fun h => hne e (hinj h))
  have hend : ∀ e : G.edgeSet, pos '' {v | v ∈ e.val} =
      {p389_arc (pos (src e)) (pos (tgt e)) 0, p389_arc (pos (src e)) (pos (tgt e)) 1} := by
    intro e
    have hset : {v | v ∈ e.val} = {src e, tgt e} := by
      ext v
      rw [hst e]
      exact Sym2.mem_iff
    rw [p389_arc_zero, p389_arc_one, hset, Set.image_pair]
  have havoid : ∀ (e : G.edgeSet) (v : V),
      pos v ∈ Set.range (p389_arc (pos (src e)) (pos (tgt e))) → v ∈ e.val := by
    intro e v hv
    rw [hst e, Sym2.mem_iff]
    by_contra hcon0
    have hcon := not_or.mp hcon0
    obtain ⟨t, ht⟩ := hv
    have hx : (pos v).1 = (pos (src e)).1 + (t : ℝ) * ((pos (tgt e)).1 - (pos (src e)).1) :=
      (congrArg Prod.fst ht).symm
    have hy : (pos v).2 = (pos (src e)).2 + (t : ℝ) * ((pos (tgt e)).2 - (pos (src e)).2) :=
      (congrArg Prod.snd ht).symm
    exact hgp (src e) (tgt e) v (hne e) (Ne.symm hcon.1) (Ne.symm hcon.2) (by rw [hx, hy]; ring)
  have hint0 : ∀ e : G.edgeSet, OMA.S_mo_408562.edgeInterior
      (⟨pos, hinj, fun e => p389_arc (pos (src e)) (pos (tgt e)), hcont, hainj, hend, havoid⟩ :
        OMA.S_mo_408562.Drawing G) e = p389_seg (pos (src e)) (pos (tgt e)) :=
    fun e => p389_arc_image _ _
  refine ⟨⟨pos, hinj, fun e => p389_arc (pos (src e)) (pos (tgt e)), hcont, hainj, hend, havoid⟩,
    p389_good G _ pos hgp src tgt hst hne hint0, ?_⟩
  intro e a b hab
  rw [hint0 e]
  have h := hst e
  rw [hab] at h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    exact p389_seg_symm _ _

theorem p389_pos_nnp {a b c : ℝ} (ha : a < 0) (hb : b < 0) (hc : 0 < c) : 0 < a * b * c :=
  mul_pos (mul_pos_of_neg_of_neg ha hb) hc

theorem p389_pos_npn {a b c : ℝ} (ha : a < 0) (hb : 0 < b) (hc : c < 0) : 0 < a * b * c :=
  mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ha hb) hc

theorem p389_neg_npp {a b c : ℝ} (ha : a < 0) (hb : 0 < b) (hc : 0 < c) : a * b * c < 0 :=
  mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha hb) hc

theorem p389_neg_ppn {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : c < 0) : a * b * c < 0 :=
  mul_neg_of_pos_of_neg (mul_pos ha hb) hc

theorem p389_neg_nnn {a b c : ℝ} (ha : a < 0) (hb : b < 0) (hc : c < 0) : a * b * c < 0 :=
  mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg ha hb) hc

theorem p389_side (p p' r r' : ℝ)
    (h : (0 < (p - r) * (p - r') * (p + r + r') ∧ 0 ≤ (p' - r) * (p' - r') * (p' + r + r')) ∨
      ((p - r) * (p - r') * (p + r + r') < 0 ∧ (p' - r) * (p' - r') * (p' + r + r') ≤ 0))
    (z : ℝ × ℝ) (h1 : z ∈ p389_seg (p, p ^ 3) (p', p' ^ 3))
    (h2 : z ∈ p389_seg (r, r ^ 3) (r', r' ^ 3)) : False := by
  obtain ⟨t, ht0, ht1, hx, hy⟩ := h1
  obtain ⟨s, -, -, hx', hy'⟩ := h2
  have e1 : p + t * (p' - p) = r + s * (r' - r) := hx.symm.trans hx'
  have e2 : p ^ 3 + t * (p' ^ 3 - p ^ 3) = r ^ 3 + s * (r' ^ 3 - r ^ 3) := hy.symm.trans hy'
  have key : (1 - t) * ((p - r) * (p - r') * (p + r + r')) +
      t * ((p' - r) * (p' - r') * (p' + r + r')) = 0 := by
    linear_combination e2 - (r ^ 2 + r * r' + r' ^ 2) * e1
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have h3 := mul_pos (sub_pos.mpr ht1) ha
    have h4 := mul_nonneg ht0.le hb
    linarith
  · have h3 := mul_neg_of_pos_of_neg (sub_pos.mpr ht1) ha
    have h4 := mul_nonpos_of_nonneg_of_nonpos ht0.le hb
    linarith

theorem p389_sep_real (p p' r r' H L : ℝ) (hp0 : 0 < p) (hpH : p ≤ H) (hr : H < r)
    (hrL : 2 * r < L)
    (hp' : (0 < p' ∧ p' ≤ H) ∨ p' = 0 ∨ p' = -L)
    (hr' : (H < r' ∧ 2 * r' < L) ∨ r' = 0 ∨ r' = -L)
    (z : ℝ × ℝ) (h1 : z ∈ p389_seg (p, p ^ 3) (p', p' ^ 3))
    (h2 : z ∈ p389_seg (r, r ^ 3) (r', r' ^ 3)) : False := by
  rcases hp' with ⟨hp1, hp2⟩ | rfl | rfl <;> rcases hr' with ⟨hr1, hr2⟩ | rfl | rfl
  · exact p389_side p p' r r' (Or.inl ⟨p389_pos_nnp (by linarith) (by linarith) (by linarith),
      le_of_lt (p389_pos_nnp (by linarith) (by linarith) (by linarith))⟩) z h1 h2
  · exact p389_side p p' r 0 (Or.inr ⟨p389_neg_npp (by linarith) (by linarith) (by linarith),
      le_of_lt (p389_neg_npp (by linarith) (by linarith) (by linarith))⟩) z h1 h2
  · exact p389_side p p' r (-L) (Or.inl ⟨p389_pos_npn (by linarith) (by linarith) (by linarith),
      le_of_lt (p389_pos_npn (by linarith) (by linarith) (by linarith))⟩) z h1 h2
  · exact p389_side p 0 r r' (Or.inl ⟨p389_pos_nnp (by linarith) (by linarith) (by linarith),
      le_of_lt (p389_pos_nnp (by linarith) (by linarith) (by linarith))⟩) z h1 h2
  · exact p389_side p 0 r 0 (Or.inr ⟨p389_neg_npp (by linarith) (by linarith) (by linarith),
      le_of_eq (by ring)⟩) z h1 h2
  · exact p389_side p 0 r (-L) (Or.inl ⟨p389_pos_npn (by linarith) (by linarith) (by linarith),
      le_of_lt (p389_pos_npn (by linarith) (by linarith) (by linarith))⟩) z h1 h2
  · exact p389_side r r' p (-L) (Or.inr ⟨p389_neg_ppn (by linarith) (by linarith) (by linarith),
      le_of_lt (p389_neg_ppn (by linarith) (by linarith) (by linarith))⟩) z h2 h1
  · exact p389_side p (-L) r 0 (Or.inr ⟨p389_neg_npp (by linarith) (by linarith) (by linarith),
      le_of_lt (p389_neg_nnn (by linarith) (by linarith) (by linarith))⟩) z h1 h2
  · exact p389_side p (-L) r (-L) (Or.inl ⟨p389_pos_npn (by linarith) (by linarith) (by linarith),
      le_of_eq (by ring)⟩) z h1 h2

theorem p389_gp {V : Type*} (x : V → ℝ) (L : ℝ) (hinj : Function.Injective x)
    (hT : ∀ v, (0 < x v ∧ 2 * x v < L) ∨ x v = 0 ∨ x v = -L) (a b c : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (x b - x a) * (x c ^ 3 - x a ^ 3) - (x b ^ 3 - x a ^ 3) * (x c - x a) ≠ 0 := by
  intro h
  have h' : (x b - x a) * (x c - x a) * (x c - x b) * (x a + x b + x c) = 0 := by
    linear_combination h
  have hab' : x a ≠ x b := fun h => hab (hinj h)
  have hac' : x a ≠ x c := fun h => hac (hinj h)
  have hbc' : x b ≠ x c := fun h => hbc (hinj h)
  rcases mul_eq_zero.mp h' with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exact hab' (by linarith)
      · exact hac' (by linarith)
    · exact hbc' (by linarith)
  · rcases hT a with ⟨ha, ha2⟩ | ha | ha <;> rcases hT b with ⟨hb, hb2⟩ | hb | hb <;>
      rcases hT c with ⟨hc, hc2⟩ | hc | hc <;>
      first
        | linarith
        | exact hab' (by linarith)

theorem p389_pol {V : Type*} (S : Finset V) (hS : S.card ≤ 2) :
    ∃ pol : V → Prop, ∀ v ∈ S, ∀ w ∈ S, (pol v ↔ pol w) → v = w := by
  rcases S.eq_empty_or_nonempty with hemp | ⟨s1, hs1⟩
  · refine ⟨fun _ => True, fun v hv => ?_⟩
    rw [hemp] at hv
    exact absurd hv (Finset.notMem_empty v)
  · refine ⟨fun v => v = s1, fun v hv w hw h => ?_⟩
    by_contra hvw
    by_cases hv1 : v = s1
    · exact hvw (hv1.trans (h.mp hv1).symm)
    · have hw1 : w ≠ s1 := fun hw1 => hv1 (h.mpr hw1)
      have h3 : 2 < S.card :=
        Finset.two_lt_card.mpr ⟨s1, hs1, v, hv, w, hw, Ne.symm hv1, Ne.symm hw1, hvw⟩
      omega

theorem p389_coords {V : Type*} [Finite V] (G : SimpleGraph V) (S : Finset V) (hS : S.card ≤ 2) :
    ∃ (x : V → ℝ) (lo : (OMA.S_mo_408562.deleteVertices G S).ConnectedComponent → ℝ) (L : ℝ),
      Function.Injective x ∧
      (∀ (v : V) (hv : v ∉ S),
        lo ((OMA.S_mo_408562.deleteVertices G S).connectedComponentMk ⟨v, hv⟩) < x v ∧
          x v ≤ lo ((OMA.S_mo_408562.deleteVertices G S).connectedComponentMk ⟨v, hv⟩) + 1) ∧
      (∀ v ∈ S, x v = 0 ∨ x v = -L) ∧
      (∀ C, 0 ≤ lo C ∧ 2 * (lo C + 1) < L) ∧
      (∀ C D, C ≠ D → lo C + 1 ≤ lo D ∨ lo D + 1 ≤ lo C) := by
  classical
  obtain ⟨pol, hpol⟩ := p389_pol S hS
  obtain ⟨m, ⟨em⟩⟩ :=
    Finite.exists_equiv_fin (OMA.S_mo_408562.deleteVertices G S).ConnectedComponent
  obtain ⟨nn, hnn⟩ := Countable.exists_injective_nat V
  have hidx : ∀ C, ((em C : ℕ) : ℝ) + 1 ≤ (m : ℝ) := fun C => by
    exact_mod_cast (em C).isLt
  have hidx_inj : ∀ C D, (em C : ℕ) = (em D : ℕ) → C = D :=
    fun C D h => em.injective (Fin.ext h)
  have hδ0 : ∀ v : V, (0 : ℝ) < 1 / ((nn v : ℝ) + 1) := fun v => by positivity
  have hδ1 : ∀ v : V, (1 : ℝ) / ((nn v : ℝ) + 1) ≤ 1 := fun v => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg (nn v) : (0 : ℝ) ≤ (nn v : ℝ))]
  have hδinj : ∀ v w : V, (1 : ℝ) / ((nn v : ℝ) + 1) = 1 / ((nn w : ℝ) + 1) → v = w := by
    intro v w h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    have h3 : (nn v : ℝ) = (nn w : ℝ) := by linarith
    exact hnn (Nat.cast_injective h3)
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hex : ∃ x : V → ℝ,
      (∀ v, v ∈ S → x v = if pol v then 0 else -(2 * (m : ℝ) + 1)) ∧
      (∀ (v : V) (hv : v ∉ S), x v =
        ((em ((OMA.S_mo_408562.deleteVertices G S).connectedComponentMk ⟨v, hv⟩) : ℕ) : ℝ) +
          1 / ((nn v : ℝ) + 1)) :=
    ⟨fun v => if hv : v ∈ S then (if pol v then 0 else -(2 * (m : ℝ) + 1)) else
        ((em ((OMA.S_mo_408562.deleteVertices G S).connectedComponentMk ⟨v, hv⟩) : ℕ) : ℝ) +
          1 / ((nn v : ℝ) + 1),
      fun v hv => dif_pos hv, fun v hv => dif_neg hv⟩
  obtain ⟨x, hxS, hxN⟩ := hex
  have hxS' : ∀ v, v ∈ S → x v ≤ 0 ∧ (x v = 0 ∨ x v = -(2 * (m : ℝ) + 1)) := by
    intro v hv
    rw [hxS v hv]
    by_cases hp : pol v
    · rw [if_pos hp]
      exact ⟨le_refl 0, Or.inl rfl⟩
    · rw [if_neg hp]
      exact ⟨by linarith, Or.inr rfl⟩
  have hxN' : ∀ (v : V) (hv : v ∉ S),
      ((em ((OMA.S_mo_408562.deleteVertices G S).connectedComponentMk ⟨v, hv⟩) : ℕ) : ℝ) < x v ∧
      x v ≤ ((em ((OMA.S_mo_408562.deleteVertices G S).connectedComponentMk ⟨v, hv⟩) : ℕ) : ℝ) + 1 := by
    intro v hv
    rw [hxN v hv]
    exact ⟨by linarith [hδ0 v], by linarith [hδ1 v]⟩
  refine ⟨x, fun C => ((em C : ℕ) : ℝ), 2 * (m : ℝ) + 1, ?_, hxN', fun v hv => (hxS' v hv).2,
    fun C => ⟨Nat.cast_nonneg _, by linarith [hidx C]⟩, ?_⟩
  · intro v w hvw
    by_cases hv : v ∈ S
    · by_cases hw : w ∈ S
      · apply hpol v hv w hw
        rw [hxS v hv, hxS w hw] at hvw
        by_cases h1 : pol v
        · by_cases h2 : pol w
          · exact iff_of_true h1 h2
          · rw [if_pos h1, if_neg h2] at hvw
            exfalso
            linarith
        · by_cases h2 : pol w
          · rw [if_neg h1, if_pos h2] at hvw
            exfalso
            linarith
          · exact iff_of_false h1 h2
      · exfalso
        have h1 := (hxS' v hv).1
        have h2 := (hxN' w hw).1
        have h3 : (0 : ℝ) ≤
            ((em ((OMA.S_mo_408562.deleteVertices G S).connectedComponentMk ⟨w, hw⟩) : ℕ) : ℝ) :=
          Nat.cast_nonneg _
        linarith
    · by_cases hw : w ∈ S
      · exfalso
        have h1 := (hxS' w hw).1
        have h2 := (hxN' v hv).1
        have h3 : (0 : ℝ) ≤
            ((em ((OMA.S_mo_408562.deleteVertices G S).connectedComponentMk ⟨v, hv⟩) : ℕ) : ℝ) :=
          Nat.cast_nonneg _
        linarith
      · have hv1 := hxN' v hv
        have hw1 := hxN' w hw
        have hi : (em ((OMA.S_mo_408562.deleteVertices G S).connectedComponentMk ⟨v, hv⟩) : ℕ) =
            (em ((OMA.S_mo_408562.deleteVertices G S).connectedComponentMk ⟨w, hw⟩) : ℕ) := by
          rcases Nat.lt_trichotomy
            (em ((OMA.S_mo_408562.deleteVertices G S).connectedComponentMk ⟨v, hv⟩) : ℕ)
            (em ((OMA.S_mo_408562.deleteVertices G S).connectedComponentMk ⟨w, hw⟩) : ℕ)
            with h | h | h
          · exfalso
            have h' : ((em ((OMA.S_mo_408562.deleteVertices G S).connectedComponentMk ⟨v, hv⟩) : ℕ) : ℝ)
                + 1 ≤
                ((em ((OMA.S_mo_408562.deleteVertices G S).connectedComponentMk ⟨w, hw⟩) : ℕ) : ℝ) := by
              exact_mod_cast h
            linarith [hv1.2, hw1.1]
          · exact h
          · exfalso
            have h' : ((em ((OMA.S_mo_408562.deleteVertices G S).connectedComponentMk ⟨w, hw⟩) : ℕ) : ℝ)
                + 1 ≤
                ((em ((OMA.S_mo_408562.deleteVertices G S).connectedComponentMk ⟨v, hv⟩) : ℕ) : ℝ) := by
              exact_mod_cast h
            linarith [hv1.1, hw1.2]
        rw [hxN v hv, hxN w hw, hi] at hvw
        exact hδinj v w (by linarith)
  · intro C D hCD
    rcases Nat.lt_or_gt_of_ne (fun h => hCD (hidx_inj C D h)) with h | h
    · left
      show ((em C : ℕ) : ℝ) + 1 ≤ ((em D : ℕ) : ℝ)
      exact_mod_cast h
    · right
      show ((em D : ℕ) : ℝ) + 1 ≤ ((em C : ℕ) : ℝ)
      exact_mod_cast h

theorem p389_end {V : Type*} (G : SimpleGraph V) (S : Finset V) (x : V → ℝ)
    (lo : (OMA.S_mo_408562.deleteVertices G S).ConnectedComponent → ℝ) (L : ℝ)
    (hx1 : ∀ (v : V) (hv : v ∉ S),
      lo ((OMA.S_mo_408562.deleteVertices G S).connectedComponentMk ⟨v, hv⟩) < x v ∧
        x v ≤ lo ((OMA.S_mo_408562.deleteVertices G S).connectedComponentMk ⟨v, hv⟩) + 1)
    (hx2 : ∀ v ∈ S, x v = 0 ∨ x v = -L)
    (C : (OMA.S_mo_408562.deleteVertices G S).ConnectedComponent) (e : G.edgeSet)
    (a0 : {v : V // v ∉ S}) (ha0 : a0 ∈ C.supp) (a' : V) (hea : e.val = s(a0.val, a')) :
    (lo C < x a0.val ∧ x a0.val ≤ lo C + 1) ∧
      ((lo C < x a' ∧ x a' ≤ lo C + 1) ∨ x a' = 0 ∨ x a' = -L) := by
  have hC : (OMA.S_mo_408562.deleteVertices G S).connectedComponentMk a0 = C := ha0
  have hmem : e.val ∈ G.edgeSet := e.property
  rw [hea] at hmem
  have hadj : G.Adj a0.val a' := hmem
  constructor
  · have h1 := hx1 a0.val a0.property
    rw [← hC]
    exact h1
  · by_cases ha' : a' ∈ S
    · exact Or.inr (hx2 a' ha')
    · left
      have hadj' : (OMA.S_mo_408562.deleteVertices G S).Adj a0 ⟨a', ha'⟩ := hadj
      have hC' : (OMA.S_mo_408562.deleteVertices G S).connectedComponentMk ⟨a', ha'⟩ = C := by
        rw [← hC]
        exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj').symm
      have h1 := hx1 a' ha'
      rw [hC'] at h1
      exact h1

end Mo408562Corrected

open OMA.S_mo_408562 Mo408562Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_408562.main := by
  intro V _ G S hS _
  obtain ⟨x, lo, L, hinj, hx1, hx2, hlo, hsep⟩ := p389_coords G S hS
  have hT : ∀ v, (0 < x v ∧ 2 * x v < L) ∨ x v = 0 ∨ x v = -L := by
    intro v
    by_cases hv : v ∈ S
    · exact Or.inr (hx2 v hv)
    · left
      have h1 := hx1 v hv
      have h2 := hlo ((OMA.S_mo_408562.deleteVertices G S).connectedComponentMk ⟨v, hv⟩)
      exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have hposinj : Function.Injective (fun v : V => ((x v, x v ^ 3) : ℝ × ℝ)) :=
    fun v w h => hinj (congrArg Prod.fst h)
  obtain ⟨d, hgood, hint⟩ := p389_draw G (fun v : V => ((x v, x v ^ 3) : ℝ × ℝ)) hposinj
    (fun a b c hab hac hbc => p389_gp x L hinj hT a b c hab hac hbc)
  refine ⟨d, hgood, ?_⟩
  intro C D e f hCD he hf
  obtain ⟨a, hae, ⟨a0, ha0, rfl⟩⟩ := he
  obtain ⟨b, hbf, ⟨b0, hb0, rfl⟩⟩ := hf
  obtain ⟨a', hea⟩ := Sym2.mem_iff_exists.mp hae
  obtain ⟨b', hfb⟩ := Sym2.mem_iff_exists.mp hbf
  rw [hint e _ _ hea, hint f _ _ hfb]
  refine Set.disjoint_left.mpr ?_
  intro z hz1 hz2
  obtain ⟨⟨hp1, hp2⟩, hp'⟩ := p389_end G S x lo L hx1 hx2 C e a0 ha0 a' hea
  obtain ⟨⟨hr1, hr2⟩, hr'⟩ := p389_end G S x lo L hx1 hx2 D f b0 hb0 b' hfb
  have hloC := hlo C
  have hloD := hlo D
  rcases hsep C D hCD with h | h
  · refine p389_sep_real (x a0.val) (x a') (x b0.val) (x b') (lo C + 1) L (by linarith) hp2
      (by linarith) (by linarith) ?_ ?_ z hz1 hz2
    · rcases hp' with ⟨h1, h2⟩ | h1 | h1
      · exact Or.inl ⟨by linarith, h2⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    · rcases hr' with ⟨h1, h2⟩ | h1 | h1
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
  · refine p389_sep_real (x b0.val) (x b') (x a0.val) (x a') (lo D + 1) L (by linarith) hr2
      (by linarith) (by linarith) ?_ ?_ z hz2 hz1
    · rcases hr' with ⟨h1, h2⟩ | h1 | h1
      · exact Or.inl ⟨by linarith, h2⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    · rcases hp' with ⟨h1, h2⟩ | h1 | h1
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
