import OMAStatements.S_mo_507062

import Mathlib

/-!
# MathOverflow 507062 with the scaling t > 1: tY is stably X-decomposable (planar polygons)

Write Y = poly A b, b′_i = t·b_i·(1 + s_i), Y′ = poly A b′ and R = poly A (b′ − b).
1. If Y′ ⊆ Y + R, then Y′ is X-decomposable: for p = y + r write y = x + z with z in the difference of Y and X;
   then z + r lies in the difference of Y′ and X.
2. Y′ is compact and convex (it lies in a box, by the strict interior point of Y), so by Krein–Milman it is the
   closed convex hull of its extreme points, and Y + R is closed and convex. So it suffices to treat extreme points.
3. An extreme point v of Y′ has two tight constraints i, j with independent normals. Let y be the intersection of
   the corresponding lines of Y. For a third constraint k write A_k = α A_i + β A_j and let g be the slack of k at
   y. Constraint k at v says 0 ≤ g + e with |e| ≤ ε·K. If ε is small against the finitely many nonzero slacks,
   g ≥ 0, so y ∈ Y, and (t − 1)·g + t·e ≥ 0, which says that v − y satisfies constraint k of R. This is the only
   place where t > 1 is used.
The signs of the b_i play no role, and the irredundancy hypothesis is not used.
-/

namespace Mo507062Corrected
open OMA.S_mo_507062

-- Linearity of `dot`, closedness and convexity of `poly`

theorem pd_dot_add (u p q : P) : dot u (p + q) = dot u p + dot u q := by
  show u.1 * (p.1 + q.1) + u.2 * (p.2 + q.2) = (u.1 * p.1 + u.2 * p.2) + (u.1 * q.1 + u.2 * q.2)
  ring

theorem pd_dot_sub (u p q : P) : dot u (p - q) = dot u p - dot u q := by
  show u.1 * (p.1 - q.1) + u.2 * (p.2 - q.2) = (u.1 * p.1 + u.2 * p.2) - (u.1 * q.1 + u.2 * q.2)
  ring

theorem pd_dot_smul (u p : P) (c : ℝ) : dot u (c • p) = c * dot u p := by
  show u.1 * (c * p.1) + u.2 * (c * p.2) = c * (u.1 * p.1 + u.2 * p.2)
  ring

theorem pd_cont (u : P) : Continuous (fun p : P => dot u p) := by
  show Continuous (fun p : P => u.1 * p.1 + u.2 * p.2)
  exact (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)

theorem pd_closed {F : ℕ} (A : Fin F → P) (b : Fin F → ℝ) : IsClosed (poly A b) := by
  have h : poly A b = ⋂ i, {p : P | dot (A i) p ≤ b i} := by
    ext p
    rw [Set.mem_iInter]
    exact Iff.rfl
  rw [h]
  exact isClosed_iInter (fun i => isClosed_le (pd_cont (A i)) continuous_const)

theorem pd_convex {F : ℕ} (A : Fin F → P) (b : Fin F → ℝ) : Convex ℝ (poly A b) := by
  intro x hx y hy a c ha hc hac
  show ∀ i, dot (A i) (a • x + c • y) ≤ b i
  intro i
  have h1 : dot (A i) x ≤ b i := hx i
  have h2 : dot (A i) y ≤ b i := hy i
  have h3 : a * dot (A i) x ≤ a * b i := mul_le_mul_of_nonneg_left h1 ha
  have h4 : c * dot (A i) y ≤ c * b i := mul_le_mul_of_nonneg_left h2 hc
  have h5 : a * b i + c * b i = b i := by rw [← add_mul, hac, one_mul]
  rw [pd_dot_add, pd_dot_smul, pd_dot_smul]
  linarith

-- A positive lower bound of finitely many positive numbers

theorem pd_fin_min {ι : Type} [Finite ι] (g : ι → ℝ) (hg : ∀ k, 0 < g k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k, δ ≤ g k := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun k => (h.false k).elim⟩
  · have := h
    obtain ⟨k0, hk0⟩ := Finite.exists_min g
    exact ⟨g k0, hg k0, hk0⟩

theorem pd_eps (ι : Type) [Finite ι] (G K : ι → ℝ) (hK : ∀ τ, 0 ≤ K τ) (t : ℝ) (ht : 1 < t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ τ, G τ ≠ 0 → t * (ε * K τ) ≤ (t - 1) * |G τ| := by
  have ht0 : 0 < t := by linarith
  have hden : ∀ τ, 0 < t * K τ + 1 := by
    intro τ
    have := mul_nonneg ht0.le (hK τ)
    linarith
  have hpos : ∀ τ, 0 < (if G τ = 0 then (1:ℝ) else (t - 1) * |G τ| / (t * K τ + 1)) := by
    intro τ
    split_ifs with h
    · exact one_pos
    · exact div_pos (mul_pos (by linarith) (abs_pos.mpr h)) (hden τ)
  obtain ⟨ε, hε, hmin⟩ := pd_fin_min
    (fun τ => if G τ = 0 then (1:ℝ) else (t - 1) * |G τ| / (t * K τ + 1)) hpos
  refine ⟨ε, hε, fun τ hG => ?_⟩
  have h1 := hmin τ
  simp only [if_neg hG] at h1
  rw [le_div_iff₀ (hden τ)] at h1
  nlinarith [h1, hε]

-- The 2x2 system `dot u y = c`, `dot v y = d`

def pd_det (u v : P) : ℝ := u.1 * v.2 - u.2 * v.1

noncomputable def pd_sol (u v : P) (c d : ℝ) : P :=
  ((c * v.2 - d * u.2) / pd_det u v, (u.1 * d - v.1 * c) / pd_det u v)

noncomputable def pd_p (u v w : P) (c : ℝ) : ℝ := pd_det w v / pd_det u v * c

noncomputable def pd_q (u v w : P) (d : ℝ) : ℝ := pd_det u w / pd_det u v * d

theorem pd_sol_unique (u v p : P) (c d : ℝ) (h : pd_det u v ≠ 0) (h1 : dot u p = c)
    (h2 : dot v p = d) : p = pd_sol u v c d := by
  subst h1
  subst h2
  refine Prod.ext ?_ ?_
  · show p.1 = ((u.1 * p.1 + u.2 * p.2) * v.2 - (v.1 * p.1 + v.2 * p.2) * u.2) / pd_det u v
    rw [eq_div_iff h]
    simp only [pd_det]
    ring
  · show p.2 = (u.1 * (v.1 * p.1 + v.2 * p.2) - v.1 * (u.1 * p.1 + u.2 * p.2)) / pd_det u v
    rw [eq_div_iff h]
    simp only [pd_det]
    ring

theorem pd_dot_sol (u v w : P) (c d : ℝ) :
    dot w (pd_sol u v c d) = pd_p u v w c + pd_q u v w d := by
  show w.1 * ((c * v.2 - d * u.2) / pd_det u v) + w.2 * ((u.1 * d - v.1 * c) / pd_det u v)
    = pd_det w v / pd_det u v * c + pd_det u w / pd_det u v * d
  simp only [pd_det]
  ring

theorem pd_p_scale (u v w : P) (t c s : ℝ) :
    pd_p u v w (t * c * (1 + s)) = t * pd_p u v w c * (1 + s) := by
  unfold pd_p
  ring

theorem pd_q_scale (u v w : P) (t c s : ℝ) :
    pd_q u v w (t * c * (1 + s)) = t * pd_q u v w c * (1 + s) := by
  unfold pd_q
  ring

-- The real-number core of the vertex lemma

theorem pd_abs_bd (x s ε : ℝ) (hs : 0 < s ∧ s < ε) : -(ε * |x|) ≤ x * s ∧ x * s ≤ ε * |x| := by
  have h1 : |x * s| ≤ ε * |x| := by
    rw [abs_mul, abs_of_pos hs.1, mul_comm]
    exact mul_le_mul_of_nonneg_right hs.2.le (abs_nonneg x)
  exact abs_le.mp h1

theorem pd_core (t g e EK : ℝ) (ht : 1 < t) (hge : 0 ≤ g + e) (he1 : -EK ≤ e) (he2 : e ≤ EK)
    (hε : g ≠ 0 → t * EK ≤ (t - 1) * |g|) : 0 ≤ g ∧ 0 ≤ (t - 1) * g + t * e := by
  have ht0 : 0 < t := by linarith
  rcases lt_trichotomy g 0 with hg | hg | hg
  · exfalso
    have h1 := hε hg.ne
    rw [abs_of_neg hg] at h1
    have h2 : t * (-g) ≤ t * EK := mul_le_mul_of_nonneg_left (by linarith) ht0.le
    nlinarith [h1, h2, hg]
  · subst hg
    have h3 : 0 ≤ t * e := mul_nonneg ht0.le (by linarith)
    exact ⟨le_rfl, by linarith⟩
  · have h1 := hε hg.ne'
    rw [abs_of_pos hg] at h1
    have h2 : t * (-EK) ≤ t * e := mul_le_mul_of_nonneg_left he1 ht0.le
    exact ⟨hg.le, by nlinarith [h1, h2]⟩

theorem pd_arith (t ε bk p q sk si sj : ℝ) (ht : 1 < t) (hsk : 0 < sk ∧ sk < ε)
    (hsi : 0 < si ∧ si < ε) (hsj : 0 < sj ∧ sj < ε)
    (hε : bk - (p + q) ≠ 0 → t * (ε * (|bk| + |p| + |q|)) ≤ (t - 1) * |bk - (p + q)|)
    (hv : t * p * (1 + si) + t * q * (1 + sj) ≤ t * bk * (1 + sk)) :
    0 ≤ bk - (p + q) ∧
      t * p * (1 + si) + t * q * (1 + sj) - (p + q) ≤ t * bk * (1 + sk) - bk := by
  have ht0 : 0 < t := by linarith
  have a1 := pd_abs_bd bk sk ε hsk
  have a2 := pd_abs_bd p si ε hsi
  have a3 := pd_abs_bd q sj ε hsj
  have hge : 0 ≤ (bk - (p + q)) + (bk * sk - p * si - q * sj) := by
    have h : t * 0 ≤ t * ((bk - (p + q)) + (bk * sk - p * si - q * sj)) := by nlinarith [hv]
    exact le_of_mul_le_mul_left h ht0
  have hc := pd_core t (bk - (p + q)) (bk * sk - p * si - q * sj) (ε * (|bk| + |p| + |q|)) ht hge
    (by nlinarith [a1.1, a2.2, a3.2]) (by nlinarith [a1.2, a2.1, a3.1]) hε
  exact ⟨hc.1, by nlinarith [hc.2]⟩

-- The vertex lemma: a vertex of `Y'` is (vertex of `Y`) + (point of `R`)

noncomputable def pd_G {F : ℕ} (A : Fin F → P) (b : Fin F → ℝ) (τ : Fin F × Fin F × Fin F) : ℝ :=
  b τ.2.2 - (pd_p (A τ.1) (A τ.2.1) (A τ.2.2) (b τ.1) + pd_q (A τ.1) (A τ.2.1) (A τ.2.2) (b τ.2.1))

noncomputable def pd_K {F : ℕ} (A : Fin F → P) (b : Fin F → ℝ) (τ : Fin F × Fin F × Fin F) : ℝ :=
  |b τ.2.2| + |pd_p (A τ.1) (A τ.2.1) (A τ.2.2) (b τ.1)| +
    |pd_q (A τ.1) (A τ.2.1) (A τ.2.2) (b τ.2.1)|

theorem pd_K_nonneg {F : ℕ} (A : Fin F → P) (b : Fin F → ℝ) (τ : Fin F × Fin F × Fin F) :
    0 ≤ pd_K A b τ := by
  unfold pd_K
  positivity

theorem pd_vertex {F : ℕ} (A : Fin F → P) (b b' : Fin F → ℝ) (t ε : ℝ) (s : Fin F → ℝ)
    (ht : 1 < t) (hs : ∀ i, 0 < s i ∧ s i < ε) (hb' : ∀ i, b' i = t * b i * (1 + s i))
    (hε : ∀ τ : Fin F × Fin F × Fin F,
      pd_G A b τ ≠ 0 → t * (ε * pd_K A b τ) ≤ (t - 1) * |pd_G A b τ|)
    (v : P) (hv : v ∈ poly A b') (i j : Fin F) (hD : pd_det (A i) (A j) ≠ 0)
    (hi : dot (A i) v = b' i) (hj : dot (A j) v = b' j) :
    ∃ y ∈ poly A b, ∃ r ∈ poly A (fun k => b' k - b k), v = y + r := by
  have hveq : v = pd_sol (A i) (A j) (b' i) (b' j) :=
    pd_sol_unique (A i) (A j) v (b' i) (b' j) hD hi hj
  have key : ∀ k, 0 ≤ b k - dot (A k) (pd_sol (A i) (A j) (b i) (b j)) ∧
      dot (A k) v - dot (A k) (pd_sol (A i) (A j) (b i) (b j)) ≤ b' k - b k := by
    intro k
    have hvk : dot (A k) v ≤ b' k := hv k
    have e1 : dot (A k) v = t * pd_p (A i) (A j) (A k) (b i) * (1 + s i)
        + t * pd_q (A i) (A j) (A k) (b j) * (1 + s j) := by
      rw [hveq, pd_dot_sol, hb' i, hb' j, pd_p_scale, pd_q_scale]
    rw [e1, hb' k] at hvk
    have h := pd_arith t ε (b k) (pd_p (A i) (A j) (A k) (b i)) (pd_q (A i) (A j) (A k) (b j))
      (s k) (s i) (s j) ht (hs k) (hs i) (hs j) (hε (i, j, k)) hvk
    rw [e1, pd_dot_sol, hb' k]
    exact h
  refine ⟨pd_sol (A i) (A j) (b i) (b j), fun k => ?_,
    v - pd_sol (A i) (A j) (b i) (b j), fun k => ?_, ?_⟩
  · have h := (key k).1
    linarith
  · have h := (key k).2
    rw [pd_dot_sub]
    exact h
  · abel

-- An extreme point of a polygon has two tight constraints with independent normals

theorem pd_extreme {F : ℕ} (A : Fin F → P) (c : Fin F → ℝ) (v : P)
    (hv : v ∈ (poly A c).extremePoints ℝ) :
    ∃ i j, pd_det (A i) (A j) ≠ 0 ∧ dot (A i) v = c i ∧ dot (A j) v = c j := by
  by_contra hcon
  have hcon' : ∀ i j, dot (A i) v = c i → dot (A j) v = c j → pd_det (A i) (A j) = 0 := by
    intro i j hi hj
    by_contra hD
    exact hcon ⟨i, j, hD, hi, hj⟩
  obtain ⟨hvm, hext⟩ := mem_extremePoints.mp hv
  have hvm' : ∀ k, dot (A k) v ≤ c k := hvm
  obtain ⟨d, hd0, hd⟩ : ∃ d : P, d ≠ 0 ∧ ∀ i, dot (A i) v = c i → dot (A i) d = 0 := by
    by_cases h0 : ∃ i0, dot (A i0) v = c i0 ∧ A i0 ≠ 0
    · obtain ⟨i0, hi0, hA0⟩ := h0
      refine ⟨(-(A i0).2, (A i0).1), fun h => hA0 ?_, fun i hi => ?_⟩
      · rw [Prod.mk_eq_zero] at h
        exact Prod.ext h.2 (neg_eq_zero.mp h.1)
      · have h1 := hcon' i0 i hi0 hi
        have h2 : dot (A i) (-(A i0).2, (A i0).1) = pd_det (A i0) (A i) := by
          show (A i).1 * (-(A i0).2) + (A i).2 * (A i0).1 = (A i0).1 * (A i).2 - (A i0).2 * (A i).1
          ring
        rw [h2, h1]
    · refine ⟨(1, 0), fun h => ?_, fun i hi => ?_⟩
      · rw [Prod.mk_eq_zero] at h
        exact one_ne_zero h.1
      · have hA : A i = 0 := by
          by_contra hne
          exact h0 ⟨i, hi, hne⟩
        rw [hA]
        show (0 : P).1 * (1 : ℝ) + (0 : P).2 * (0 : ℝ) = 0
        simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero]
  obtain ⟨δ, hδ, hδmin⟩ := pd_fin_min
    (fun k : Fin F =>
      if dot (A k) v = c k then (1:ℝ) else (c k - dot (A k) v) / (|dot (A k) d| + 1))
    (fun k => by
      show 0 < (if dot (A k) v = c k then (1:ℝ)
        else (c k - dot (A k) v) / (|dot (A k) d| + 1))
      split_ifs with h
      · exact one_pos
      · exact div_pos (sub_pos.mpr (lt_of_le_of_ne (hvm' k) h)) (by positivity))
  have hstep : ∀ k, δ * |dot (A k) d| ≤ c k - dot (A k) v := by
    intro k
    by_cases h : dot (A k) v = c k
    · have e0 := hd k h
      rw [e0, abs_zero, mul_zero]
      have := hvm' k
      linarith
    · have h1 := hδmin k
      simp only [if_neg h] at h1
      have h3 : (0:ℝ) < |dot (A k) d| + 1 := by positivity
      rw [le_div_iff₀ h3] at h1
      nlinarith [h1, hδ]
  have hx1 : v + δ • d ∈ poly A c := by
    show ∀ k, dot (A k) (v + δ • d) ≤ c k
    intro k
    rw [pd_dot_add, pd_dot_smul]
    have h1 := hstep k
    have h2 : δ * dot (A k) d ≤ δ * |dot (A k) d| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hδ.le
    linarith
  have hx2 : v - δ • d ∈ poly A c := by
    show ∀ k, dot (A k) (v - δ • d) ≤ c k
    intro k
    rw [pd_dot_sub, pd_dot_smul]
    have h1 := hstep k
    have h2 : δ * (-|dot (A k) d|) ≤ δ * dot (A k) d :=
      mul_le_mul_of_nonneg_left (neg_abs_le (dot (A k) d)) hδ.le
    nlinarith [h1, h2]
  have hseg : v ∈ openSegment ℝ (v + δ • d) (v - δ • d) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      ring
  have h1 := (hext (v + δ • d) hx1 (v - δ • d) hx2 hseg).1
  have h2 : δ • d = 0 := by
    have h3 : v + δ • d = v + 0 := by
      rw [add_zero]
      exact h1
    exact add_left_cancel h3
  rcases smul_eq_zero.mp h2 with h | h
  · exact hδ.ne' h
  · exact hd0 h

-- Compactness of `poly A c` for arbitrary right-hand sides `c`

theorem pd_coord (l N R q1 p1 w1 X : ℝ) (hl : l * N = 1) (hN : 0 < N)
    (hw : w1 = q1 + l * (p1 - q1)) (hR : |w1| ≤ R) (hX : 0 ≤ X) :
    -((|q1| + X) + N * (R + |q1| + X)) ≤ p1 ∧ p1 ≤ (|q1| + X) + N * (R + |q1| + X) := by
  have e : p1 = q1 + N * (w1 - q1) := by
    linear_combination (-(p1 - q1)) * hl - N * hw
  have h1 := abs_le.mp hR
  have h2 := le_abs_self q1
  have h3 := neg_abs_le q1
  have h4 : N * (w1 - q1) ≤ N * (R + |q1|) := mul_le_mul_of_nonneg_left (by linarith) hN.le
  have h5 : N * (-(R + |q1|)) ≤ N * (w1 - q1) := mul_le_mul_of_nonneg_left (by linarith) hN.le
  have h6 : 0 ≤ N * X := mul_nonneg hN.le hX
  constructor
  · nlinarith [e, h4, h5, h6]
  · nlinarith [e, h4, h5, h6]

theorem pd_compact {F : ℕ} (A : Fin F → P) (b c : Fin F → ℝ)
    (hq : ∃ p, ∀ i, dot (A i) p < b i)
    (hR : ∃ R : ℝ, ∀ p ∈ poly A b, |p.1| ≤ R ∧ |p.2| ≤ R) : IsCompact (poly A c) := by
  obtain ⟨q, hq⟩ := hq
  obtain ⟨R, hR⟩ := hR
  have hm : ∀ i, 0 < b i - dot (A i) q := fun i => sub_pos.mpr (hq i)
  have hden : ∀ i, 0 < (b i - dot (A i) q) + |c i - b i| :=
    fun i => add_pos_of_pos_of_nonneg (hm i) (abs_nonneg _)
  obtain ⟨l, hl, hlmin⟩ := pd_fin_min
    (fun i : Fin F => (b i - dot (A i) q) / ((b i - dot (A i) q) + |c i - b i|))
    (fun i => div_pos (hm i) (hden i))
  have key : ∀ p ∈ poly A c, q + l • (p - q) ∈ poly A b := by
    intro p hp
    show ∀ i, dot (A i) (q + l • (p - q)) ≤ b i
    intro i
    have h2 : l ≤ (b i - dot (A i) q) / ((b i - dot (A i) q) + |c i - b i|) := hlmin i
    rw [le_div_iff₀ (hden i)] at h2
    have h3 : dot (A i) p ≤ c i := hp i
    have h4 : c i - b i ≤ |c i - b i| := le_abs_self _
    have h5 : l * (dot (A i) p - dot (A i) q) ≤ l * ((b i - dot (A i) q) + |c i - b i|) :=
      mul_le_mul_of_nonneg_left (by linarith) hl.le
    rw [pd_dot_add, pd_dot_smul, pd_dot_sub]
    linarith
  have hN : 0 < l⁻¹ := inv_pos.mpr hl
  have hlN : l * l⁻¹ = 1 := mul_inv_cancel₀ hl.ne'
  obtain ⟨C, hbox⟩ : ∃ C : ℝ, poly A c ⊆ Set.Icc (-C) C ×ˢ Set.Icc (-C) C := by
    refine ⟨(|q.1| + |q.2|) + l⁻¹ * (R + |q.1| + |q.2|), fun p hp => ?_⟩
    have hw := hR _ (key p hp)
    have c1 := pd_coord l l⁻¹ R q.1 p.1 (q + l • (p - q)).1 |q.2| hlN hN
      (by simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]) hw.1 (abs_nonneg _)
    have c2 := pd_coord l l⁻¹ R q.2 p.2 (q + l • (p - q)).2 |q.1| hlN hN
      (by simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]) hw.2 (abs_nonneg _)
    exact Set.mem_prod.mpr ⟨Set.mem_Icc.mpr ⟨c1.1, c1.2⟩,
      Set.mem_Icc.mpr ⟨by linarith [c2.1], by linarith [c2.2]⟩⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (pd_closed A c) hbox

-- Krein-Milman: from the extreme points of `Y'` to all of `Y'`

theorem pd_incl {F : ℕ} (A : Fin F → P) (b b' : Fin F → ℝ)
    (hq : ∃ p, ∀ i, dot (A i) p < b i)
    (hR : ∃ R : ℝ, ∀ p ∈ poly A b, |p.1| ≤ R ∧ |p.2| ≤ R)
    (hext : ∀ v ∈ (poly A b').extremePoints ℝ,
      ∃ y ∈ poly A b, ∃ r ∈ poly A (fun k => b' k - b k), v = y + r) :
    ∀ p ∈ poly A b', ∃ y ∈ poly A b, ∃ r ∈ poly A (fun k => b' k - b k), p = y + r := by
  have hYc : IsCompact (poly A b) := pd_compact A b b hq hR
  have hY'c : IsCompact (poly A b') := pd_compact A b b' hq hR
  have hcl := IsClosed.add_left_of_isCompact (pd_closed A (fun k => b' k - b k)) hYc
  have hcv := Convex.add (pd_convex A b) (pd_convex A (fun k => b' k - b k))
  have hsub : ∀ S : Set P,
      (∀ y ∈ poly A b, ∀ r ∈ poly A (fun k => b' k - b k), y + r ∈ S) →
      (poly A b').extremePoints ℝ ⊆ S := by
    intro S hS v hv
    obtain ⟨y, hy, r, hr, e⟩ := hext v hv
    rw [e]
    exact hS y hy r hr
  have h1 := closure_minimal
    (convexHull_min (hsub _ (fun y hy r hr => Set.add_mem_add hy hr)) hcv) hcl
  rw [closure_convexHull_extremePoints hY'c (pd_convex A b')] at h1
  intro p hp
  obtain ⟨y, hy, r, hr, e⟩ := Set.mem_add.mp (h1 hp)
  exact ⟨y, hy, r, hr, e.symm⟩

-- Set algebra: `Y' ⊆ Y + R` and `decom Y X` give `decom Y' X`

theorem pd_decom {F : ℕ} (A : Fin F → P) (b b' : Fin F → ℝ) (X : Set P)
    (hd : decom (poly A b) X)
    (hincl : ∀ p ∈ poly A b', ∃ y ∈ poly A b, ∃ r ∈ poly A (fun k => b' k - b k), p = y + r) :
    decom (poly A b') X := by
  have hd' : poly A b = {p | ∃ x ∈ X, ∃ s ∈ diff (poly A b) X, p = x + s} := hd
  show poly A b' = {p | ∃ x ∈ X, ∃ s ∈ diff (poly A b') X, p = x + s}
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨y, hy, r, hr, e⟩ := hincl p hp
    have hy' : y ∈ {p | ∃ x ∈ X, ∃ s ∈ diff (poly A b) X, p = x + s} :=
      (Set.ext_iff.mp hd' y).mp hy
    obtain ⟨x, hx, z, hz, e2⟩ := hy'
    have hz' : ∀ x' ∈ X, z + x' ∈ poly A b := hz
    have hr' : ∀ i, dot (A i) r ≤ b' i - b i := hr
    have hzr : z + r ∈ diff (poly A b') X := by
      show ∀ x' ∈ X, z + r + x' ∈ poly A b'
      intro x' hx'
      show ∀ i, dot (A i) (z + r + x') ≤ b' i
      intro i
      have h1 : dot (A i) (z + x') ≤ b i := hz' x' hx' i
      have h2 := hr' i
      rw [pd_dot_add] at h1
      rw [pd_dot_add, pd_dot_add]
      linarith
    refine ⟨x, hx, z + r, hzr, ?_⟩
    rw [e, e2, add_assoc]
  · intro p hp
    obtain ⟨x, hx, z, hz, e⟩ := hp
    have hz' : ∀ x' ∈ X, z + x' ∈ poly A b' := hz
    rw [e, add_comm]
    exact hz' x hx

end Mo507062Corrected

open OMA.S_mo_507062 Mo507062Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_507062.main := by
  intro F A b X hq _ hR hd t ht
  obtain ⟨ε, hε, hεc⟩ :=
    pd_eps (Fin F × Fin F × Fin F) (pd_G A b) (pd_K A b) (pd_K_nonneg A b) t ht
  refine ⟨ε, hε, fun s hs => ?_⟩
  refine pd_decom A b (fun i => t * b i * (1+s i)) X hd
    (pd_incl A b (fun i => t * b i * (1+s i)) hq hR (fun v hv => ?_))
  obtain ⟨i, j, hD, hi, hj⟩ := pd_extreme A (fun i => t * b i * (1+s i)) v hv
  exact pd_vertex A b (fun i => t * b i * (1+s i)) t ε s ht hs (fun _ => rfl) hεc v
    (extremePoints_subset hv) i j hD hi hj
