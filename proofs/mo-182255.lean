import OMAStatements.S_mo_182255

import Mathlib

/-!
# Area-1 half-translation spheres without a wide cylinder

The pattern `p390_Y k` has n = 8 * 2 ^ k triangles with a common apex: triangle a has u = c(a), v = c(a + 1),
where c runs with period 8 through (1,0), (1,1), (0,1), (-1,1), (-1,0), (-1,-1), (0,-1), (1,-1). Consecutive
triangles are glued along the spokes; the outer edge of triangle a is glued to the outer edge of triangle
n - 1 - a (by a half turn or a translation). It is the 2 ^ k-fold cyclic cover of the square [-1,1]² branched over
the centre, with the boundary circle folded in half: a sphere of area 4 * 2 ^ k (`p390_area`) with 2 * 2 ^ k + 2
cone points of angle π and one of angle 2π * 2 ^ k.

1. Diameter (`p390_apex`, `p390_line_le`, `p390_diam`): all apexes are one point of the surface and every point
   is joined to it by a line of length at most 2, so any two points are joined by a `Chain` of length at most 4.
2. Cylinders (`p390_cyl`, any pattern): if any two points are joined by a chain of length at most D, then
   `Cylinder P r w` gives w ≤ 2 * r * D: at a = b = 0 and heights w/4, 3w/4 every element of the range over the
   period shifts is at least w/2, and `rho` is at most r * D.
3. Homeomorphism (`p390_homeo`, `p390_surf_homeo`): `Surface` depends only on n and `mate`; the median
   subdivision from the apex (triangle a becomes triangles 2a and 2a + 1) gives explicit mutually inverse
   continuous maps between the quotients for 2N and N triangles; by induction `Surface (p390_Y k)` is
   homeomorphic to `Surface (p390_Y 0)`.
4. `disproof`: S = `p390_Y 0`. For K > 0 choose j with 4 / K < 2 ^ j, P = `p390_Y (2 j)`, r = 1 / (2 * 2 ^ j);
   then r ^ 2 * area P = 1 and every cylinder has w ≤ 8 r = 4 / 2 ^ j < K.
-/

namespace Mo182255Corrected
open OMA.S_mo_182255 OMA.S_mo_182255.FlatGluing

/-! ### Combinatorics: a fan of `N` triangles around one apex whose boundary circle is folded in half -/

/-- Cyclic successor on `Fin N`. -/
def p390_nxt {N : ℕ} (a : Fin N) : Fin N :=
  if h : a.val + 1 < N then ⟨a.val + 1, h⟩ else ⟨0, a.pos⟩

/-- Cyclic predecessor on `Fin N`. -/
def p390_prv {N : ℕ} (a : Fin N) : Fin N :=
  if _h : a.val = 0 then ⟨N - 1, Nat.sub_lt a.pos Nat.one_pos⟩
  else ⟨a.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩

theorem p390_nxt_val {N : ℕ} (a : Fin N) :
    (p390_nxt a).val = if a.val + 1 < N then a.val + 1 else 0 := by
  unfold p390_nxt
  split_ifs <;> rfl

theorem p390_prv_val {N : ℕ} (a : Fin N) :
    (p390_prv a).val = if a.val = 0 then N - 1 else a.val - 1 := by
  unfold p390_prv
  split_ifs <;> rfl

theorem p390_nxt_spec {N : ℕ} (a : Fin N) :
    (a.val + 1 < N ∧ (p390_nxt a).val = a.val + 1) ∨ (a.val + 1 = N ∧ (p390_nxt a).val = 0) := by
  have h := a.isLt
  rw [p390_nxt_val]
  by_cases h1 : a.val + 1 < N
  · rw [if_pos h1]
    exact Or.inl ⟨h1, rfl⟩
  · rw [if_neg h1]
    exact Or.inr ⟨by omega, rfl⟩

theorem p390_prv_spec {N : ℕ} (a : Fin N) :
    (a.val = 0 ∧ (p390_prv a).val + 1 = N) ∨ (0 < a.val ∧ (p390_prv a).val + 1 = a.val) := by
  have h := a.isLt
  rw [p390_prv_val]
  by_cases h1 : a.val = 0
  · rw [if_pos h1]
    exact Or.inl ⟨h1, by omega⟩
  · rw [if_neg h1]
    exact Or.inr ⟨by omega, by omega⟩

theorem p390_nxt_prv {N : ℕ} (a : Fin N) : p390_nxt (p390_prv a) = a := by
  apply Fin.ext
  have h := a.isLt
  have h1 := p390_prv_spec a
  have h2 := p390_nxt_spec (p390_prv a)
  omega

theorem p390_prv_nxt {N : ℕ} (a : Fin N) : p390_prv (p390_nxt a) = a := by
  apply Fin.ext
  have h := a.isLt
  have h1 := p390_nxt_spec a
  have h2 := p390_prv_spec (p390_nxt a)
  omega

/-- The gluing: spokes cyclically, outer edge `a` with outer edge `N - 1 - a`. -/
def p390_mate (N : ℕ) (e : OMA.S_mo_182255.FlatGluing.Edge N) : OMA.S_mo_182255.FlatGluing.Edge N :=
  if e.2 = 0 then (p390_prv e.1, 2) else if e.2 = 1 then (Fin.rev e.1, 1) else (p390_nxt e.1, 0)

theorem p390_mate_0 (N : ℕ) (a : Fin N) : p390_mate N (a, 0) = (p390_prv a, 2) := rfl

theorem p390_mate_1 (N : ℕ) (a : Fin N) : p390_mate N (a, 1) = (Fin.rev a, 1) := rfl

theorem p390_mate_2 (N : ℕ) (a : Fin N) : p390_mate N (a, 2) = (p390_nxt a, 0) := rfl

theorem p390_fin3 : ∀ e : Fin 3, e = 0 ∨ e = 1 ∨ e = 2 := by decide

theorem p390_mate_invol (N : ℕ) : Function.Involutive (p390_mate N) := by
  rintro ⟨a, e⟩
  rcases p390_fin3 e with rfl | rfl | rfl
  · rw [p390_mate_0, p390_mate_2, p390_nxt_prv]
  · rw [p390_mate_1, p390_mate_1, Fin.rev_rev]
  · rw [p390_mate_2, p390_mate_0, p390_prv_nxt]

/-- The seam relation of the combinatorial surface with `N` triangles. -/
def p390_sm (N : ℕ) (x y : Fin N × OMA.S_mo_182255.FlatGluing.Delta) : Prop :=
  ∃ e : OMA.S_mo_182255.FlatGluing.Edge N, ∃ t : OMA.S_mo_182255.FlatGluing.Interval,
    x = (e.1, OMA.S_mo_182255.FlatGluing.side e.2 t) ∧
      y = ((p390_mate N e).1, OMA.S_mo_182255.FlatGluing.side (p390_mate N e).2 (OMA.S_mo_182255.FlatGluing.rev t))

theorem p390_side0 (t : OMA.S_mo_182255.FlatGluing.Interval) : (OMA.S_mo_182255.FlatGluing.side 0 t).val = (t.val, 0) := rfl

theorem p390_side1 (t : OMA.S_mo_182255.FlatGluing.Interval) : (OMA.S_mo_182255.FlatGluing.side 1 t).val = (1 - t.val, t.val) := rfl

theorem p390_side2 (t : OMA.S_mo_182255.FlatGluing.Interval) : (OMA.S_mo_182255.FlatGluing.side 2 t).val = (0, 1 - t.val) := rfl

theorem p390_rev_val (t : OMA.S_mo_182255.FlatGluing.Interval) : (OMA.S_mo_182255.FlatGluing.rev t).val = 1 - t.val := rfl

theorem p390_pair {a b c d : ℝ} (h1 : a = c) (h2 : b = d) : ((a, b) : ℝ × ℝ) = (c, d) := by
  rw [h1, h2]

theorem p390_side0r (t : OMA.S_mo_182255.FlatGluing.Interval) : (OMA.S_mo_182255.FlatGluing.side 0 (OMA.S_mo_182255.FlatGluing.rev t)).val = (1 - t.val, 0) := by
  rw [p390_side0, p390_rev_val]

theorem p390_side1r (t : OMA.S_mo_182255.FlatGluing.Interval) : (OMA.S_mo_182255.FlatGluing.side 1 (OMA.S_mo_182255.FlatGluing.rev t)).val = (t.val, 1 - t.val) := by
  rw [p390_side1, p390_rev_val]
  exact p390_pair (by ring) rfl

theorem p390_side2r (t : OMA.S_mo_182255.FlatGluing.Interval) : (OMA.S_mo_182255.FlatGluing.side 2 (OMA.S_mo_182255.FlatGluing.rev t)).val = (0, t.val) := by
  rw [p390_side2, p390_rev_val]
  exact p390_pair rfl (by ring)

/-- Seam along a spoke, seen from the side-0 edge of face `a`. -/
theorem p390_seam0 (N : ℕ) (a : Fin N) (t : ℝ) (p q : OMA.S_mo_182255.FlatGluing.Delta) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hp : p.val = (t, 0)) (hq : q.val = (0, t)) :
    Quot.mk (p390_sm N) (a, p) = Quot.mk (p390_sm N) (p390_prv a, q) := by
  have e1 : p = OMA.S_mo_182255.FlatGluing.side 0 ⟨t, h0, h1⟩ := Subtype.ext (by rw [hp, p390_side0])
  have e2 : q = OMA.S_mo_182255.FlatGluing.side 2 (OMA.S_mo_182255.FlatGluing.rev ⟨t, h0, h1⟩) := Subtype.ext (by rw [hq, p390_side2r])
  rw [e1, e2]
  exact Quot.sound ⟨(a, 0), ⟨t, h0, h1⟩, rfl, by rw [p390_mate_0]⟩

/-- Seam along a spoke, seen from the side-2 edge of face `a`. -/
theorem p390_seam2 (N : ℕ) (a : Fin N) (t : ℝ) (p q : OMA.S_mo_182255.FlatGluing.Delta) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hp : p.val = (0, t)) (hq : q.val = (t, 0)) :
    Quot.mk (p390_sm N) (a, p) = Quot.mk (p390_sm N) (p390_nxt a, q) := by
  have e1 : p = OMA.S_mo_182255.FlatGluing.side 2 ⟨1 - t, sub_nonneg.mpr h1, sub_le_self _ h0⟩ :=
    Subtype.ext (by rw [hp, p390_side2]; exact p390_pair rfl (by ring))
  have e2 : q = OMA.S_mo_182255.FlatGluing.side 0 (OMA.S_mo_182255.FlatGluing.rev ⟨1 - t, sub_nonneg.mpr h1, sub_le_self _ h0⟩) :=
    Subtype.ext (by rw [hq, p390_side0r]; exact p390_pair (by ring) rfl)
  rw [e1, e2]
  exact Quot.sound ⟨(a, 2), ⟨1 - t, sub_nonneg.mpr h1, sub_le_self _ h0⟩, rfl, by rw [p390_mate_2]⟩

/-- Seam along an outer edge. -/
theorem p390_seam1 (N : ℕ) (a : Fin N) (t : ℝ) (p q : OMA.S_mo_182255.FlatGluing.Delta) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hp : p.val = (1 - t, t)) (hq : q.val = (t, 1 - t)) :
    Quot.mk (p390_sm N) (a, p) = Quot.mk (p390_sm N) (Fin.rev a, q) := by
  have e1 : p = OMA.S_mo_182255.FlatGluing.side 1 ⟨t, h0, h1⟩ := Subtype.ext (by rw [hp, p390_side1])
  have e2 : q = OMA.S_mo_182255.FlatGluing.side 1 (OMA.S_mo_182255.FlatGluing.rev ⟨t, h0, h1⟩) := Subtype.ext (by rw [hq, p390_side1r])
  rw [e1, e2]
  exact Quot.sound ⟨(a, 1), ⟨t, h0, h1⟩, rfl, by rw [p390_mate_1]⟩

/-! ### Geometry: the boundary of the square with its edge midpoints, and the pattern -/

/-- The `a`-th point of the boundary sequence (period 8). -/
noncomputable def p390_c (a : ℕ) : OMA.S_mo_182255.FlatGluing.Plane :=
  if a % 8 = 0 then (1, 0) else if a % 8 = 1 then (1, 1) else 
  if a % 8 = 2 then (0, 1) else if a % 8 = 3 then (-1, 1) else 
  if a % 8 = 4 then (-1, 0) else if a % 8 = 5 then (-1, -1) else 
  if a % 8 = 6 then (0, -1) else (1, -1)

theorem p390_c_0 (x : ℕ) (h : x % 8 = 0) : p390_c x = (1, 0) := by
  unfold p390_c
  rw [h]
  rfl

theorem p390_c_1 (x : ℕ) (h : x % 8 = 1) : p390_c x = (1, 1) := by
  unfold p390_c
  rw [h]
  rfl

theorem p390_c_2 (x : ℕ) (h : x % 8 = 2) : p390_c x = (0, 1) := by
  unfold p390_c
  rw [h]
  rfl

theorem p390_c_3 (x : ℕ) (h : x % 8 = 3) : p390_c x = (-1, 1) := by
  unfold p390_c
  rw [h]
  rfl

theorem p390_c_4 (x : ℕ) (h : x % 8 = 4) : p390_c x = (-1, 0) := by
  unfold p390_c
  rw [h]
  rfl

theorem p390_c_5 (x : ℕ) (h : x % 8 = 5) : p390_c x = (-1, -1) := by
  unfold p390_c
  rw [h]
  rfl

theorem p390_c_6 (x : ℕ) (h : x % 8 = 6) : p390_c x = (0, -1) := by
  unfold p390_c
  rw [h]
  rfl

theorem p390_c_7 (x : ℕ) (h : x % 8 = 7) : p390_c x = (1, -1) := by
  unfold p390_c
  rw [h]
  rfl

theorem p390_c_congr (x y : ℕ) (h : x % 8 = y % 8) : p390_c x = p390_c y := by
  unfold p390_c
  rw [h]

/-- The eight cases: face `a` and the face `b = N - 1 - a` glued to it along the outer edge. -/
theorem p390_cases (m a b : ℕ) (h : a + b + 1 = 8 * m) :
    (p390_c a = (1, 0) ∧ p390_c (a + 1) = (1, 1) ∧ p390_c b = (1, -1) ∧ p390_c (b + 1) = (1, 0)) ∨
    (p390_c a = (1, 1) ∧ p390_c (a + 1) = (0, 1) ∧ p390_c b = (0, -1) ∧ p390_c (b + 1) = (1, -1)) ∨
    (p390_c a = (0, 1) ∧ p390_c (a + 1) = (-1, 1) ∧ p390_c b = (-1, -1) ∧ p390_c (b + 1) = (0, -1)) ∨
    (p390_c a = (-1, 1) ∧ p390_c (a + 1) = (-1, 0) ∧ p390_c b = (-1, 0) ∧ p390_c (b + 1) = (-1, -1)) ∨
    (p390_c a = (-1, 0) ∧ p390_c (a + 1) = (-1, -1) ∧ p390_c b = (-1, 1) ∧ p390_c (b + 1) = (-1, 0)) ∨
    (p390_c a = (-1, -1) ∧ p390_c (a + 1) = (0, -1) ∧ p390_c b = (0, 1) ∧ p390_c (b + 1) = (-1, 1)) ∨
    (p390_c a = (0, -1) ∧ p390_c (a + 1) = (1, -1) ∧ p390_c b = (1, 1) ∧ p390_c (b + 1) = (0, 1)) ∨
    (p390_c a = (1, -1) ∧ p390_c (a + 1) = (1, 0) ∧ p390_c b = (1, 0) ∧ p390_c (b + 1) = (1, 1)) := by
  have h8 : a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨ a % 8 = 4 ∨ a % 8 = 5 ∨ a % 8 = 6 ∨
      a % 8 = 7 := by omega
  rcases h8 with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
  · exact Or.inl ⟨p390_c_0 a h0, p390_c_1 (a + 1) (by omega), p390_c_7 b (by omega), p390_c_0 (b + 1) (by omega)⟩
  · exact Or.inr (Or.inl ⟨p390_c_1 a h0, p390_c_2 (a + 1) (by omega), p390_c_6 b (by omega), p390_c_7 (b + 1) (by omega)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨p390_c_2 a h0, p390_c_3 (a + 1) (by omega), p390_c_5 b (by omega), p390_c_6 (b + 1) (by omega)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p390_c_3 a h0, p390_c_4 (a + 1) (by omega), p390_c_4 b (by omega), p390_c_5 (b + 1) (by omega)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p390_c_4 a h0, p390_c_5 (a + 1) (by omega), p390_c_3 b (by omega), p390_c_4 (b + 1) (by omega)⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p390_c_5 a h0, p390_c_6 (a + 1) (by omega), p390_c_2 b (by omega), p390_c_3 (b + 1) (by omega)⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p390_c_6 a h0, p390_c_7 (a + 1) (by omega), p390_c_1 b (by omega), p390_c_2 (b + 1) (by omega)⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨p390_c_7 a h0, p390_c_0 (a + 1) (by omega), p390_c_0 b (by omega), p390_c_1 (b + 1) (by omega)⟩)))))))

theorem p390_det1 (a : ℕ) :
    (p390_c a).1 * (p390_c (a + 1)).2 - (p390_c a).2 * (p390_c (a + 1)).1 = 1 := by
  rcases p390_cases (a + 1) a (7 * a + 7) (by ring) with h | h | h | h | h | h | h | h <;>
    obtain ⟨h1, h2, -, -⟩ := h <;> rw [h1, h2] <;> norm_num

theorem p390_c_bd (a : ℕ) : |(p390_c a).1| ≤ 1 ∧ |(p390_c a).2| ≤ 1 := by
  rcases p390_cases (a + 1) a (7 * a + 7) (by ring) with h | h | h | h | h | h | h | h <;>
    obtain ⟨h1, -, -, -⟩ := h <;> rw [h1] <;> norm_num

/-- Face `a`: the triangle with vertices the origin, `c a`, `c (a + 1)`. -/
noncomputable def p390_face (a : ℕ) : OMA.S_mo_182255.FlatGluing.Face :=
  ⟨p390_c a, p390_c (a + 1), by rw [p390_det1]; exact one_pos⟩

theorem p390_pos (a : ℕ) (p : OMA.S_mo_182255.FlatGluing.Delta) (x y : ℝ) (h : p.val = (x, y)) :
    (p390_face a).pos p = (x * (p390_c a).1 + y * (p390_c (a + 1)).1,
      x * (p390_c a).2 + y * (p390_c (a + 1)).2) := by
  show (p.val.1 * (p390_c a).1 + p.val.2 * (p390_c (a + 1)).1,
    p.val.1 * (p390_c a).2 + p.val.2 * (p390_c (a + 1)).2) = _
  rw [h]

theorem p390_affine (X1 X2 b1 b2 s Y1 Y2 : ℝ) (h1 : X1 = b1 + s * Y1) (h2 : X2 = b2 + s * Y2) :
    ((X1, X2) : OMA.S_mo_182255.FlatGluing.Plane) = (b1, b2) + s • ((Y1, Y2) : OMA.S_mo_182255.FlatGluing.Plane) := by
  subst h1 h2
  rfl

theorem p390_mate_ne (m : ℕ) (e : OMA.S_mo_182255.FlatGluing.Edge (8 * m)) : p390_mate (8 * m) e ≠ e := by
  obtain ⟨a, e⟩ := e
  intro h
  rcases p390_fin3 e with rfl | rfl | rfl
  · rw [p390_mate_0] at h
    exact absurd (Prod.mk.inj h).2 (by decide)
  · rw [p390_mate_1] at h
    have h1 := congrArg Fin.val (Prod.mk.inj h).1
    rw [Fin.val_rev] at h1
    have h2 := a.isLt
    omega
  · rw [p390_mate_2] at h
    exact absurd (Prod.mk.inj h).2 (by decide)

theorem p390_compat (m : ℕ) (e : OMA.S_mo_182255.FlatGluing.Edge (8 * m)) : ∃ b : OMA.S_mo_182255.FlatGluing.Plane, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ t : OMA.S_mo_182255.FlatGluing.Interval,
      (p390_face (p390_mate (8 * m) e).1.val).pos (OMA.S_mo_182255.FlatGluing.side (p390_mate (8 * m) e).2 (OMA.S_mo_182255.FlatGluing.rev t)) =
        b + s • (p390_face e.1.val).pos (OMA.S_mo_182255.FlatGluing.side e.2 t) := by
  obtain ⟨a, e⟩ := e
  have ha := a.isLt
  rcases p390_fin3 e with rfl | rfl | rfl
  · refine ⟨(0, 0), 1, Or.inl rfl, fun t => ?_⟩
    rw [p390_mate_0]
    show (p390_face (p390_prv a).val).pos (OMA.S_mo_182255.FlatGluing.side 2 (OMA.S_mo_182255.FlatGluing.rev t)) =
      (0, 0) + (1 : ℝ) • (p390_face a.val).pos (OMA.S_mo_182255.FlatGluing.side 0 t)
    have hc : p390_c ((p390_prv a).val + 1) = p390_c a.val :=
      p390_c_congr _ _ (by have h1 := p390_prv_spec a; omega)
    rw [p390_pos _ _ _ _ (p390_side2r t), p390_pos _ _ _ _ (p390_side0 t), hc]
    exact p390_affine _ _ _ _ _ _ _ (by ring) (by ring)
  · have hrev : a.val + (Fin.rev a).val + 1 = 8 * m := by rw [Fin.val_rev]; omega
    rw [p390_mate_1]
    show ∃ b : OMA.S_mo_182255.FlatGluing.Plane, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ t : OMA.S_mo_182255.FlatGluing.Interval,
      (p390_face (Fin.rev a).val).pos (OMA.S_mo_182255.FlatGluing.side 1 (OMA.S_mo_182255.FlatGluing.rev t)) =
        b + s • (p390_face a.val).pos (OMA.S_mo_182255.FlatGluing.side 1 t)
    rcases p390_cases m a.val (Fin.rev a).val hrev with h | h | h | h | h | h | h | h
    · obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨(2, 0), -1, Or.inr rfl, fun t => ?_⟩
      rw [p390_pos _ _ _ _ (p390_side1r t), p390_pos _ _ _ _ (p390_side1 t), h1, h2, h3, h4]
      exact p390_affine _ _ _ _ _ _ _ (by dsimp only; ring) (by dsimp only; ring)
    · obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨(0, -2), 1, Or.inl rfl, fun t => ?_⟩
      rw [p390_pos _ _ _ _ (p390_side1r t), p390_pos _ _ _ _ (p390_side1 t), h1, h2, h3, h4]
      exact p390_affine _ _ _ _ _ _ _ (by dsimp only; ring) (by dsimp only; ring)
    · obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨(0, -2), 1, Or.inl rfl, fun t => ?_⟩
      rw [p390_pos _ _ _ _ (p390_side1r t), p390_pos _ _ _ _ (p390_side1 t), h1, h2, h3, h4]
      exact p390_affine _ _ _ _ _ _ _ (by dsimp only; ring) (by dsimp only; ring)
    · obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨(-2, 0), -1, Or.inr rfl, fun t => ?_⟩
      rw [p390_pos _ _ _ _ (p390_side1r t), p390_pos _ _ _ _ (p390_side1 t), h1, h2, h3, h4]
      exact p390_affine _ _ _ _ _ _ _ (by dsimp only; ring) (by dsimp only; ring)
    · obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨(-2, 0), -1, Or.inr rfl, fun t => ?_⟩
      rw [p390_pos _ _ _ _ (p390_side1r t), p390_pos _ _ _ _ (p390_side1 t), h1, h2, h3, h4]
      exact p390_affine _ _ _ _ _ _ _ (by dsimp only; ring) (by dsimp only; ring)
    · obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨(0, 2), 1, Or.inl rfl, fun t => ?_⟩
      rw [p390_pos _ _ _ _ (p390_side1r t), p390_pos _ _ _ _ (p390_side1 t), h1, h2, h3, h4]
      exact p390_affine _ _ _ _ _ _ _ (by dsimp only; ring) (by dsimp only; ring)
    · obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨(0, 2), 1, Or.inl rfl, fun t => ?_⟩
      rw [p390_pos _ _ _ _ (p390_side1r t), p390_pos _ _ _ _ (p390_side1 t), h1, h2, h3, h4]
      exact p390_affine _ _ _ _ _ _ _ (by dsimp only; ring) (by dsimp only; ring)
    · obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨(2, 0), -1, Or.inr rfl, fun t => ?_⟩
      rw [p390_pos _ _ _ _ (p390_side1r t), p390_pos _ _ _ _ (p390_side1 t), h1, h2, h3, h4]
      exact p390_affine _ _ _ _ _ _ _ (by dsimp only; ring) (by dsimp only; ring)
  · refine ⟨(0, 0), 1, Or.inl rfl, fun t => ?_⟩
    rw [p390_mate_2]
    show (p390_face (p390_nxt a).val).pos (OMA.S_mo_182255.FlatGluing.side 0 (OMA.S_mo_182255.FlatGluing.rev t)) =
      (0, 0) + (1 : ℝ) • (p390_face a.val).pos (OMA.S_mo_182255.FlatGluing.side 2 t)
    have hc : p390_c (p390_nxt a).val = p390_c (a.val + 1) :=
      p390_c_congr _ _ (by have h1 := p390_nxt_spec a; omega)
    rw [p390_pos _ _ _ _ (p390_side0r t), p390_pos _ _ _ _ (p390_side2 t), hc]
    exact p390_affine _ _ _ _ _ _ _ (by ring) (by ring)

theorem p390_conn_up (N : ℕ) (hN : 0 < N) : ∀ (j : ℕ) (hj : j < N), Relation.ReflTransGen
    (fun a b : Fin N => ∃ e : Fin 3, (p390_mate N (a, e)).1 = b) ⟨0, hN⟩ ⟨j, hj⟩ := by
  intro j
  induction j with
  | zero => intro hj; exact Relation.ReflTransGen.refl
  | succ j ih =>
    intro hj
    refine Relation.ReflTransGen.tail (ih (by omega)) ⟨2, ?_⟩
    rw [p390_mate_2]
    apply Fin.ext
    have h1 := p390_nxt_spec (⟨j, by omega⟩ : Fin N)
    have h2 : ((⟨j, by omega⟩ : Fin N)).val = j := rfl
    show (p390_nxt (⟨j, by omega⟩ : Fin N)).val = j + 1
    omega

theorem p390_conn_down (N : ℕ) (hN : 0 < N) : ∀ (j : ℕ) (hj : j < N), Relation.ReflTransGen
    (fun a b : Fin N => ∃ e : Fin 3, (p390_mate N (a, e)).1 = b) ⟨j, hj⟩ ⟨0, hN⟩ := by
  intro j
  induction j with
  | zero => intro hj; exact Relation.ReflTransGen.refl
  | succ j ih =>
    intro hj
    refine Relation.ReflTransGen.head ⟨0, ?_⟩ (ih (by omega))
    rw [p390_mate_0]
    apply Fin.ext
    have h1 := p390_prv_spec (⟨j + 1, hj⟩ : Fin N)
    have h2 : ((⟨j + 1, hj⟩ : Fin N)).val = j + 1 := rfl
    show (p390_prv (⟨j + 1, hj⟩ : Fin N)).val = j
    omega

theorem p390_conn (N : ℕ) (i j : Fin N) : Relation.ReflTransGen
    (fun a b : Fin N => ∃ e : Fin 3, (p390_mate N (a, e)).1 = b) i j :=
  (p390_conn_down N i.pos i.val i.isLt).trans (p390_conn_up N i.pos j.val j.isLt)

/-- The pattern: `8 * 2 ^ k` triangles around one apex; the boundary is folded in half. -/
noncomputable def p390_Y (k : ℕ) : OMA.S_mo_182255.FlatGluing.Pattern where
  n := 8 * 2 ^ k
  positive := by positivity
  face := fun a => p390_face a.val
  mate := p390_mate (8 * 2 ^ k)
  twice := p390_mate_invol (8 * 2 ^ k)
  different := p390_mate_ne (2 ^ k)
  compatible := p390_compat (2 ^ k)
  connected := p390_conn (8 * 2 ^ k)

theorem p390_area (k : ℕ) : OMA.S_mo_182255.FlatGluing.area (p390_Y k) = 4 * 2 ^ k := by
  show (∑ i : Fin (8 * 2 ^ k), ((p390_c i.val).1 * (p390_c (i.val + 1)).2 -
    (p390_c i.val).2 * (p390_c (i.val + 1)).1) / 2) = 4 * 2 ^ k
  have h : ∀ i : Fin (8 * 2 ^ k), ((p390_c i.val).1 * (p390_c (i.val + 1)).2 -
      (p390_c i.val).2 * (p390_c (i.val + 1)).1) / 2 = (1 : ℝ) / 2 := fun i => by rw [p390_det1]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ### Diameter: every point is joined to the apex by one straight line of length at most 2 -/

/-- The apex of every triangle. -/
def p390_O : OMA.S_mo_182255.FlatGluing.Delta := ⟨(0, 0), le_rfl, le_rfl, by norm_num⟩

theorem p390_apex (N : ℕ) (hN : 0 < N) : ∀ (j : ℕ) (hj : j < N),
    Quot.mk (p390_sm N) ((⟨j, hj⟩ : Fin N), p390_O) = Quot.mk (p390_sm N) (⟨0, hN⟩, p390_O) := by
  intro j
  induction j with
  | zero => intro hj; rfl
  | succ j ih =>
    intro hj
    have e := p390_seam2 N (⟨j, by omega⟩ : Fin N) 0 p390_O p390_O le_rfl zero_le_one rfl rfl
    have e2 : p390_nxt (⟨j, by omega⟩ : Fin N) = ⟨j + 1, hj⟩ := by
      apply Fin.ext
      have h1 := p390_nxt_spec (⟨j, by omega⟩ : Fin N)
      have h2 : ((⟨j, by omega⟩ : Fin N)).val = j := rfl
      show (p390_nxt (⟨j, by omega⟩ : Fin N)).val = j + 1
      omega
    rw [e2] at e
    exact e.symm.trans (ih (by omega))

theorem p390_conv (x y u v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) (hu : |u| ≤ 1)
    (hv : |v| ≤ 1) : |x * u + y * v| ≤ 1 := by
  obtain ⟨hu1, hu2⟩ := abs_le.mp hu
  obtain ⟨hv1, hv2⟩ := abs_le.mp hv
  have a1 := mul_le_mul_of_nonneg_left hu1 hx
  have a2 := mul_le_mul_of_nonneg_left hu2 hx
  have a3 := mul_le_mul_of_nonneg_left hv1 hy
  have a4 := mul_le_mul_of_nonneg_left hv2 hy
  rw [abs_le]
  constructor <;> linarith

theorem p390_sq (X Y : ℝ) (hX : |X| ≤ 1) (hY : |Y| ≤ 1) :
    Real.sqrt ((X - 0) ^ 2 + (Y - 0) ^ 2) ≤ 2 := by
  have h1 : X ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one X).mpr hX
  have h2 : Y ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one Y).mpr hY
  have e : (X - 0) ^ 2 + (Y - 0) ^ 2 = X ^ 2 + Y ^ 2 := by ring
  have e4 : (2 : ℝ) ^ 2 = 4 := by norm_num
  rw [Real.sqrt_le_iff, e, e4]
  exact ⟨zero_le_two, by linarith⟩

theorem p390_sq' (X Y : ℝ) (hX : |X| ≤ 1) (hY : |Y| ≤ 1) :
    Real.sqrt ((0 - X) ^ 2 + (0 - Y) ^ 2) ≤ 2 := by
  have h1 : X ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one X).mpr hX
  have h2 : Y ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one Y).mpr hY
  have e : (0 - X) ^ 2 + (0 - Y) ^ 2 = X ^ 2 + Y ^ 2 := by ring
  have e4 : (2 : ℝ) ^ 2 = 4 := by norm_num
  rw [Real.sqrt_le_iff, e, e4]
  exact ⟨zero_le_two, by linarith⟩

theorem p390_posO (a : ℕ) : (p390_face a).pos p390_O = (0, 0) :=
  (p390_pos a p390_O 0 0 rfl).trans (p390_pair (by ring) (by ring))

theorem p390_line_le (a : ℕ) (p : OMA.S_mo_182255.FlatGluing.Delta) :
    OMA.S_mo_182255.FlatGluing.euclid ((p390_face a).pos p) ((p390_face a).pos p390_O) ≤ 2 := by
  obtain ⟨h1, h2, h3⟩ := p.property
  rw [p390_posO, p390_pos a p _ _ rfl]
  exact p390_sq _ _ (p390_conv _ _ _ _ h1 h2 h3 (p390_c_bd a).1 (p390_c_bd (a + 1)).1)
    (p390_conv _ _ _ _ h1 h2 h3 (p390_c_bd a).2 (p390_c_bd (a + 1)).2)

theorem p390_line_le' (a : ℕ) (p : OMA.S_mo_182255.FlatGluing.Delta) :
    OMA.S_mo_182255.FlatGluing.euclid ((p390_face a).pos p390_O) ((p390_face a).pos p) ≤ 2 := by
  obtain ⟨h1, h2, h3⟩ := p.property
  rw [p390_posO, p390_pos a p _ _ rfl]
  exact p390_sq' _ _ (p390_conv _ _ _ _ h1 h2 h3 (p390_c_bd a).1 (p390_c_bd (a + 1)).1)
    (p390_conv _ _ _ _ h1 h2 h3 (p390_c_bd a).2 (p390_c_bd (a + 1)).2)

/-- Any two points of the surface are joined by a chain of length at most 4 (through the apex). -/
theorem p390_diam (k : ℕ) (x y : OMA.S_mo_182255.FlatGluing.Surface (p390_Y k)) :
    ∃ a : ℝ, OMA.S_mo_182255.FlatGluing.Chain (p390_Y k) x y a ∧ a ≤ 4 := by
  obtain ⟨⟨i, p⟩, rfl⟩ := Quot.exists_rep x
  obtain ⟨⟨j, q⟩, rfl⟩ := Quot.exists_rep y
  have c1 := OMA.S_mo_182255.FlatGluing.Chain.line (P := p390_Y k) i p p390_O
  have c2 := OMA.S_mo_182255.FlatGluing.Chain.line (P := p390_Y k) j p390_O q
  have e : OMA.S_mo_182255.FlatGluing.point (p390_Y k) i p390_O = OMA.S_mo_182255.FlatGluing.point (p390_Y k) j p390_O :=
    (p390_apex (8 * 2 ^ k) i.pos i.val i.isLt).trans (p390_apex (8 * 2 ^ k) i.pos j.val j.isLt).symm
  rw [e] at c1
  refine ⟨_, OMA.S_mo_182255.FlatGluing.Chain.join c1 c2, ?_⟩
  have l1 := p390_line_le i.val p
  have l2 := p390_line_le' j.val q
  have l3 : OMA.S_mo_182255.FlatGluing.euclid ((p390_face i.val).pos p) ((p390_face i.val).pos p390_O) +
      OMA.S_mo_182255.FlatGluing.euclid ((p390_face j.val).pos p390_O) ((p390_face j.val).pos q) ≤ 4 := by linarith
  exact l3

/-! ### A surface of small diameter contains no wide cylinder -/

theorem p390_chain_nonneg {P : OMA.S_mo_182255.FlatGluing.Pattern} {x y : OMA.S_mo_182255.FlatGluing.Surface P} {a : ℝ}
    (h : OMA.S_mo_182255.FlatGluing.Chain P x y a) : 0 ≤ a := by
  induction h with
  | line i p q => exact Real.sqrt_nonneg _
  | join _ _ ih1 ih2 => exact add_nonneg ih1 ih2

theorem p390_rho_le (P : OMA.S_mo_182255.FlatGluing.Pattern) (D r : ℝ)
    (hD : ∀ x y : OMA.S_mo_182255.FlatGluing.Surface P, ∃ a : ℝ, OMA.S_mo_182255.FlatGluing.Chain P x y a ∧ a ≤ D) (hr : 0 < r)
    (x y : OMA.S_mo_182255.FlatGluing.Surface P) : OMA.S_mo_182255.FlatGluing.rho P r x y ≤ r * D := by
  obtain ⟨a, ha, haD⟩ := hD x y
  have h1 : sInf {a | OMA.S_mo_182255.FlatGluing.Chain P x y a} ≤ a :=
    csInf_le ⟨0, fun b hb => p390_chain_nonneg hb⟩ ha
  exact mul_le_mul_of_nonneg_left (h1.trans haD) hr.le

theorem p390_cyl (P : OMA.S_mo_182255.FlatGluing.Pattern) (D r w : ℝ)
    (hD : ∀ x y : OMA.S_mo_182255.FlatGluing.Surface P, ∃ a : ℝ, OMA.S_mo_182255.FlatGluing.Chain P x y a ∧ a ≤ D) (hr : 0 < r)
    (hc : OMA.S_mo_182255.FlatGluing.Cylinder P r w) : w ≤ 2 * r * D := by
  obtain ⟨hw, L, hL, f, hf⟩ := hc
  have hh : w / 4 ∈ Set.Ioo (0 : ℝ) w := ⟨by linarith, by linarith⟩
  have hk : 3 * w / 4 ∈ Set.Ioo (0 : ℝ) w := ⟨by linarith, by linarith⟩
  obtain ⟨⟨m, hm⟩, -⟩ := hf 0 0 ⟨w / 4, hh⟩ ⟨3 * w / 4, hk⟩
  have h1 := p390_rho_le P D r hD hr (f 0 ⟨w / 4, hh⟩) (f 0 ⟨3 * w / 4, hk⟩)
  have h2 : w / 2 ≤ OMA.S_mo_182255.FlatGluing.euclid (0, w / 4) (0 + (m : ℝ) * L, 3 * w / 4) := by
    have hw2 : 0 < w / 2 := by linarith
    show w / 2 ≤ Real.sqrt ((0 - (0 + (m : ℝ) * L)) ^ 2 + (w / 4 - 3 * w / 4) ^ 2)
    rw [Real.le_sqrt' hw2]
    have e : (w / 4 - 3 * w / 4) ^ 2 = (w / 2) ^ 2 := by ring
    have h5 := sq_nonneg (0 - (0 + (m : ℝ) * L))
    rw [e]
    linarith
  have h3 : OMA.S_mo_182255.FlatGluing.euclid (0, w / 4) (0 + (m : ℝ) * L, 3 * w / 4) ≤ r * D := by
    have h4 : OMA.S_mo_182255.FlatGluing.euclid (0, w / 4) (0 + (m : ℝ) * L, 3 * w / 4) =
        OMA.S_mo_182255.FlatGluing.rho P r (f 0 ⟨w / 4, hh⟩) (f 0 ⟨3 * w / 4, hk⟩) := hm
    rw [h4]
    exact h1
  linarith

/-! ### The doubling homeomorphism: the surface with `2 * N` triangles is the median subdivision
of the surface with `N` triangles -/

def p390_d0 {N : ℕ} (a : Fin N) : Fin (2 * N) := ⟨2 * a.val, by have h := a.isLt; omega⟩

def p390_d1 {N : ℕ} (a : Fin N) : Fin (2 * N) := ⟨2 * a.val + 1, by have h := a.isLt; omega⟩

def p390_hf {N : ℕ} (b : Fin (2 * N)) : Fin N := ⟨b.val / 2, by have h := b.isLt; omega⟩

theorem p390_d0_val {N : ℕ} (a : Fin N) : (p390_d0 a).val = 2 * a.val := rfl

theorem p390_d1_val {N : ℕ} (a : Fin N) : (p390_d1 a).val = 2 * a.val + 1 := rfl

theorem p390_hf_val {N : ℕ} (b : Fin (2 * N)) : (p390_hf b).val = b.val / 2 := rfl

theorem p390_hf_d0 {N : ℕ} (a : Fin N) : p390_hf (p390_d0 a) = a := by
  apply Fin.ext
  rw [p390_hf_val, p390_d0_val]
  omega

theorem p390_hf_d1 {N : ℕ} (a : Fin N) : p390_hf (p390_d1 a) = a := by
  apply Fin.ext
  rw [p390_hf_val, p390_d1_val]
  omega

theorem p390_d_cases {N : ℕ} (b : Fin (2 * N)) :
    (∃ a : Fin N, b = p390_d0 a) ∨ (∃ a : Fin N, b = p390_d1 a) := by
  rcases Nat.mod_two_eq_zero_or_one b.val with h | h
  · refine Or.inl ⟨p390_hf b, Fin.ext ?_⟩
    rw [p390_d0_val, p390_hf_val]
    omega
  · refine Or.inr ⟨p390_hf b, Fin.ext ?_⟩
    rw [p390_d1_val, p390_hf_val]
    omega

theorem p390_prv_d0 {N : ℕ} (a : Fin N) : p390_prv (p390_d0 a) = p390_d1 (p390_prv a) := by
  apply Fin.ext
  have h := a.isLt
  have h1 := p390_prv_spec a
  have h2 := p390_prv_spec (p390_d0 a)
  rw [p390_d0_val] at h2
  rw [p390_d1_val]
  omega

theorem p390_prv_d1 {N : ℕ} (a : Fin N) : p390_prv (p390_d1 a) = p390_d0 a := by
  apply Fin.ext
  have h := a.isLt
  have h2 := p390_prv_spec (p390_d1 a)
  rw [p390_d1_val] at h2
  rw [p390_d0_val]
  omega

theorem p390_nxt_d0 {N : ℕ} (a : Fin N) : p390_nxt (p390_d0 a) = p390_d1 a := by
  apply Fin.ext
  have h := a.isLt
  have h2 := p390_nxt_spec (p390_d0 a)
  rw [p390_d0_val] at h2
  rw [p390_d1_val]
  omega

theorem p390_nxt_d1 {N : ℕ} (a : Fin N) : p390_nxt (p390_d1 a) = p390_d0 (p390_nxt a) := by
  apply Fin.ext
  have h := a.isLt
  have h1 := p390_nxt_spec a
  have h2 := p390_nxt_spec (p390_d1 a)
  rw [p390_d1_val] at h2
  rw [p390_d0_val]
  omega

theorem p390_rev_d0 {N : ℕ} (a : Fin N) : Fin.rev (p390_d0 a) = p390_d1 (Fin.rev a) := by
  apply Fin.ext
  have h := a.isLt
  rw [Fin.val_rev, p390_d1_val, Fin.val_rev, p390_d0_val]
  omega

theorem p390_rev_d1 {N : ℕ} (a : Fin N) : Fin.rev (p390_d1 a) = p390_d0 (Fin.rev a) := by
  apply Fin.ext
  have h := a.isLt
  rw [Fin.val_rev, p390_d0_val, Fin.val_rev, p390_d1_val]
  omega

/-- First half triangle (apex, vertex 1, midpoint) inside the big triangle. -/
noncomputable def p390_q0 (p : OMA.S_mo_182255.FlatGluing.Delta) : OMA.S_mo_182255.FlatGluing.Delta :=
  ⟨(p.val.1 + p.val.2 / 2, p.val.2 / 2), by
    obtain ⟨h1, h2, h3⟩ := p.property
    exact ⟨by linarith, by linarith, by linarith⟩⟩

/-- Second half triangle (apex, midpoint, vertex 2) inside the big triangle. -/
noncomputable def p390_q1 (p : OMA.S_mo_182255.FlatGluing.Delta) : OMA.S_mo_182255.FlatGluing.Delta :=
  ⟨(p.val.1 / 2, p.val.1 / 2 + p.val.2), by
    obtain ⟨h1, h2, h3⟩ := p.property
    exact ⟨by linarith, by linarith, by linarith⟩⟩

theorem p390_absmin (x y : ℝ) : |x - y| + 2 * min x y = x + y := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
    ring

/-- Coordinates in the first half triangle (total version). -/
noncomputable def p390_pc0 (p : OMA.S_mo_182255.FlatGluing.Delta) : OMA.S_mo_182255.FlatGluing.Delta :=
  ⟨(|p.val.1 - p.val.2|, 2 * min p.val.1 p.val.2), by
    obtain ⟨h1, h2, h3⟩ := p.property
    refine ⟨abs_nonneg _, mul_nonneg zero_le_two (le_min h1 h2), ?_⟩
    have h4 := p390_absmin p.val.1 p.val.2
    exact h4.le.trans h3⟩

/-- Coordinates in the second half triangle (total version). -/
noncomputable def p390_pc1 (p : OMA.S_mo_182255.FlatGluing.Delta) : OMA.S_mo_182255.FlatGluing.Delta :=
  ⟨(2 * min p.val.1 p.val.2, |p.val.1 - p.val.2|), by
    obtain ⟨h1, h2, h3⟩ := p.property
    refine ⟨mul_nonneg zero_le_two (le_min h1 h2), abs_nonneg _, ?_⟩
    have h4 := p390_absmin p.val.1 p.val.2
    exact (add_comm _ _).le.trans (h4.le.trans h3)⟩

theorem p390_q0_val (p : OMA.S_mo_182255.FlatGluing.Delta) (x y : ℝ) (h : p.val = (x, y)) :
    (p390_q0 p).val = (x + y / 2, y / 2) := by
  show (p.val.1 + p.val.2 / 2, p.val.2 / 2) = (x + y / 2, y / 2)
  rw [h]

theorem p390_q1_val (p : OMA.S_mo_182255.FlatGluing.Delta) (x y : ℝ) (h : p.val = (x, y)) :
    (p390_q1 p).val = (x / 2, x / 2 + y) := by
  show (p.val.1 / 2, p.val.1 / 2 + p.val.2) = (x / 2, x / 2 + y)
  rw [h]

theorem p390_pc0_val (p : OMA.S_mo_182255.FlatGluing.Delta) (x y : ℝ) (h : p.val = (x, y)) (hxy : y ≤ x) :
    (p390_pc0 p).val = (x - y, 2 * y) := by
  show (|p.val.1 - p.val.2|, 2 * min p.val.1 p.val.2) = (x - y, 2 * y)
  rw [h]
  exact p390_pair (abs_of_nonneg (sub_nonneg.mpr hxy)) (by rw [min_eq_right hxy])

theorem p390_pc1_val (p : OMA.S_mo_182255.FlatGluing.Delta) (x y : ℝ) (h : p.val = (x, y)) (hxy : x ≤ y) :
    (p390_pc1 p).val = (2 * x, y - x) := by
  show (2 * min p.val.1 p.val.2, |p.val.1 - p.val.2|) = (2 * x, y - x)
  rw [h]
  exact p390_pair (by rw [min_eq_left hxy])
    (by rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub])

theorem p390_q0_cont : Continuous p390_q0 := by
  unfold p390_q0
  fun_prop

theorem p390_q1_cont : Continuous p390_q1 := by
  unfold p390_q1
  fun_prop

theorem p390_pc0_cont : Continuous p390_pc0 := by
  unfold p390_pc0
  fun_prop

theorem p390_pc1_cont : Continuous p390_pc1 := by
  unfold p390_pc1
  fun_prop

/-- The subdivision map on representatives: triangle `b` of the fine surface into triangle
`b / 2` of the coarse one. -/
noncomputable def p390_G0 (N : ℕ) (x : Fin (2 * N) × OMA.S_mo_182255.FlatGluing.Delta) : Fin N × OMA.S_mo_182255.FlatGluing.Delta :=
  (p390_hf x.1, if x.1.val % 2 = 0 then p390_q0 x.2 else p390_q1 x.2)

theorem p390_G0_d0 (N : ℕ) (a : Fin N) (p : OMA.S_mo_182255.FlatGluing.Delta) :
    p390_G0 N (p390_d0 a, p) = (a, p390_q0 p) := by
  show (p390_hf (p390_d0 a), if (p390_d0 a).val % 2 = 0 then p390_q0 p else p390_q1 p) = _
  rw [p390_hf_d0, if_pos (by rw [p390_d0_val]; omega)]

theorem p390_G0_d1 (N : ℕ) (a : Fin N) (p : OMA.S_mo_182255.FlatGluing.Delta) :
    p390_G0 N (p390_d1 a, p) = (a, p390_q1 p) := by
  show (p390_hf (p390_d1 a), if (p390_d1 a).val % 2 = 0 then p390_q0 p else p390_q1 p) = _
  rw [p390_hf_d1, if_neg (by rw [p390_d1_val]; omega)]

theorem p390_G0_cont (N : ℕ) : Continuous (p390_G0 N) := by
  rw [continuous_prod_of_discrete_left]
  intro b
  rcases p390_d_cases b with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have e : (fun p : OMA.S_mo_182255.FlatGluing.Delta => p390_G0 N (p390_d0 a, p)) = fun p => (a, p390_q0 p) :=
      funext fun p => p390_G0_d0 N a p
    exact e ▸ (Continuous.prodMk continuous_const p390_q0_cont)
  · have e : (fun p : OMA.S_mo_182255.FlatGluing.Delta => p390_G0 N (p390_d1 a, p)) = fun p => (a, p390_q1 p) :=
      funext fun p => p390_G0_d1 N a p
    exact e ▸ (Continuous.prodMk continuous_const p390_q1_cont)

theorem p390_G_resp (N : ℕ) (x y : Fin (2 * N) × OMA.S_mo_182255.FlatGluing.Delta) (h : p390_sm (2 * N) x y) :
    Quot.mk (p390_sm N) (p390_G0 N x) = Quot.mk (p390_sm N) (p390_G0 N y) := by
  obtain ⟨⟨b, e⟩, t, rfl, rfl⟩ := h
  have ht0 := t.property.1
  have ht1 := t.property.2
  rcases p390_fin3 e with rfl | rfl | rfl
  · rw [p390_mate_0]
    show Quot.mk (p390_sm N) (p390_G0 N (b, OMA.S_mo_182255.FlatGluing.side 0 t)) =
      Quot.mk (p390_sm N) (p390_G0 N (p390_prv b, OMA.S_mo_182255.FlatGluing.side 2 (OMA.S_mo_182255.FlatGluing.rev t)))
    rcases p390_d_cases b with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [p390_prv_d0, p390_G0_d0, p390_G0_d1]
      exact p390_seam0 N a t.val _ _ ht0 ht1
        ((p390_q0_val _ _ _ (p390_side0 t)).trans (p390_pair (by ring) (by ring)))
        ((p390_q1_val _ _ _ (p390_side2r t)).trans (p390_pair (by ring) (by ring)))
    · rw [p390_prv_d1, p390_G0_d1, p390_G0_d0]
      have e : p390_q1 (OMA.S_mo_182255.FlatGluing.side 0 t) = p390_q0 (OMA.S_mo_182255.FlatGluing.side 2 (OMA.S_mo_182255.FlatGluing.rev t)) :=
        Subtype.ext (((p390_q1_val _ _ _ (p390_side0 t)).trans
          (p390_pair (by ring) (by ring))).trans (p390_q0_val _ _ _ (p390_side2r t)).symm)
      rw [e]
  · rw [p390_mate_1]
    show Quot.mk (p390_sm N) (p390_G0 N (b, OMA.S_mo_182255.FlatGluing.side 1 t)) =
      Quot.mk (p390_sm N) (p390_G0 N (Fin.rev b, OMA.S_mo_182255.FlatGluing.side 1 (OMA.S_mo_182255.FlatGluing.rev t)))
    rcases p390_d_cases b with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [p390_rev_d0, p390_G0_d0, p390_G0_d1]
      exact p390_seam1 N a (t.val / 2) _ _ (by linarith) (by linarith)
        ((p390_q0_val _ _ _ (p390_side1 t)).trans (p390_pair (by ring) (by ring)))
        ((p390_q1_val _ _ _ (p390_side1r t)).trans (p390_pair (by ring) (by ring)))
    · rw [p390_rev_d1, p390_G0_d1, p390_G0_d0]
      exact p390_seam1 N a ((1 + t.val) / 2) _ _ (by linarith) (by linarith)
        ((p390_q1_val _ _ _ (p390_side1 t)).trans (p390_pair (by ring) (by ring)))
        ((p390_q0_val _ _ _ (p390_side1r t)).trans (p390_pair (by ring) (by ring)))
  · rw [p390_mate_2]
    show Quot.mk (p390_sm N) (p390_G0 N (b, OMA.S_mo_182255.FlatGluing.side 2 t)) =
      Quot.mk (p390_sm N) (p390_G0 N (p390_nxt b, OMA.S_mo_182255.FlatGluing.side 0 (OMA.S_mo_182255.FlatGluing.rev t)))
    rcases p390_d_cases b with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [p390_nxt_d0, p390_G0_d0, p390_G0_d1]
      have e : p390_q0 (OMA.S_mo_182255.FlatGluing.side 2 t) = p390_q1 (OMA.S_mo_182255.FlatGluing.side 0 (OMA.S_mo_182255.FlatGluing.rev t)) :=
        Subtype.ext (((p390_q0_val _ _ _ (p390_side2 t)).trans
          (p390_pair (by ring) (by ring))).trans (p390_q1_val _ _ _ (p390_side0r t)).symm)
      rw [e]
    · rw [p390_nxt_d1, p390_G0_d1, p390_G0_d0]
      exact p390_seam2 N a (1 - t.val) _ _ (by linarith) (by linarith)
        ((p390_q1_val _ _ _ (p390_side2 t)).trans (p390_pair (by ring) (by ring)))
        ((p390_q0_val _ _ _ (p390_side0r t)).trans (p390_pair (by ring) (by ring)))

/-- The subdivision map on the quotients. -/
noncomputable def p390_G (N : ℕ) : Quot (p390_sm (2 * N)) → Quot (p390_sm N) :=
  Quot.lift (fun x => Quot.mk (p390_sm N) (p390_G0 N x)) (p390_G_resp N)

/-- The inverse on representatives: the half triangle `y ≤ x` goes to triangle `2 a`, the half
triangle `x ≤ y` to triangle `2 a + 1`. -/
noncomputable def p390_H0 (N : ℕ) (x : Fin N × OMA.S_mo_182255.FlatGluing.Delta) : Quot (p390_sm (2 * N)) :=
  if x.2.val.2 ≤ x.2.val.1 then Quot.mk (p390_sm (2 * N)) (p390_d0 x.1, p390_pc0 x.2)
  else Quot.mk (p390_sm (2 * N)) (p390_d1 x.1, p390_pc1 x.2)

/-- On the median the two branches agree in the quotient. -/
theorem p390_H0_eq (N : ℕ) (a : Fin N) (p : OMA.S_mo_182255.FlatGluing.Delta) (x y : ℝ) (h : p.val = (x, y))
    (hxy : x = y) :
    Quot.mk (p390_sm (2 * N)) (p390_d0 a, p390_pc0 p) =
      Quot.mk (p390_sm (2 * N)) (p390_d1 a, p390_pc1 p) := by
  have h3 := p.property.2.2
  have h1 := p.property.1
  rw [h] at h3 h1
  have h3' : x + y ≤ 1 := h3
  have h1' : 0 ≤ x := h1
  have e := p390_seam2 (2 * N) (p390_d0 a) (2 * x) (p390_pc0 p) (p390_pc1 p) (by linarith)
    (by linarith)
    ((p390_pc0_val p x y h hxy.ge).trans (p390_pair (by rw [hxy]; ring) (by rw [hxy])))
    ((p390_pc1_val p x y h hxy.le).trans (p390_pair rfl (by rw [hxy]; ring)))
  rw [p390_nxt_d0] at e
  exact e

theorem p390_H0_le (N : ℕ) (a : Fin N) (p : OMA.S_mo_182255.FlatGluing.Delta) (x y : ℝ) (h : p.val = (x, y))
    (hxy : y ≤ x) :
    p390_H0 N (a, p) = Quot.mk (p390_sm (2 * N)) (p390_d0 a, p390_pc0 p) := by
  have h' : p.val.2 ≤ p.val.1 := by rw [h]; exact hxy
  exact if_pos h'

theorem p390_H0_ge (N : ℕ) (a : Fin N) (p : OMA.S_mo_182255.FlatGluing.Delta) (x y : ℝ) (h : p.val = (x, y))
    (hxy : x ≤ y) :
    p390_H0 N (a, p) = Quot.mk (p390_sm (2 * N)) (p390_d1 a, p390_pc1 p) := by
  by_cases h' : y ≤ x
  · rw [p390_H0_le N a p x y h h']
    exact p390_H0_eq N a p x y h (le_antisymm hxy h')
  · have h'' : ¬ p.val.2 ≤ p.val.1 := by rw [h]; exact h'
    exact if_neg h''

theorem p390_H0_cont (N : ℕ) : Continuous (p390_H0 N) := by
  rw [continuous_prod_of_discrete_left]
  intro a
  show Continuous fun p : OMA.S_mo_182255.FlatGluing.Delta =>
    if p.val.2 ≤ p.val.1 then Quot.mk (p390_sm (2 * N)) (p390_d0 a, p390_pc0 p)
    else Quot.mk (p390_sm (2 * N)) (p390_d1 a, p390_pc1 p)
  refine Continuous.if_le ?_ ?_ ?_ ?_ ?_
  · exact continuous_quot_mk.comp (Continuous.prodMk continuous_const p390_pc0_cont)
  · exact continuous_quot_mk.comp (Continuous.prodMk continuous_const p390_pc1_cont)
  · exact continuous_snd.comp continuous_subtype_val
  · exact continuous_fst.comp continuous_subtype_val
  · intro p hp
    exact p390_H0_eq N a p p.val.1 p.val.2 rfl hp.symm

theorem p390_H_resp (N : ℕ) (x y : Fin N × OMA.S_mo_182255.FlatGluing.Delta) (h : p390_sm N x y) :
    p390_H0 N x = p390_H0 N y := by
  obtain ⟨⟨a, e⟩, t, rfl, rfl⟩ := h
  have ht0 := t.property.1
  have ht1 := t.property.2
  rcases p390_fin3 e with rfl | rfl | rfl
  · rw [p390_mate_0]
    show p390_H0 N (a, OMA.S_mo_182255.FlatGluing.side 0 t) = p390_H0 N (p390_prv a, OMA.S_mo_182255.FlatGluing.side 2 (OMA.S_mo_182255.FlatGluing.rev t))
    rw [p390_H0_le N a _ _ _ (p390_side0 t) ht0,
      p390_H0_ge N (p390_prv a) _ _ _ (p390_side2r t) ht0, ← p390_prv_d0]
    exact p390_seam0 (2 * N) (p390_d0 a) t.val _ _ ht0 ht1
      ((p390_pc0_val _ _ _ (p390_side0 t) ht0).trans (p390_pair (by ring) (by ring)))
      ((p390_pc1_val _ _ _ (p390_side2r t) ht0).trans (p390_pair (by ring) (by ring)))
  · rw [p390_mate_1]
    show p390_H0 N (a, OMA.S_mo_182255.FlatGluing.side 1 t) = p390_H0 N (Fin.rev a, OMA.S_mo_182255.FlatGluing.side 1 (OMA.S_mo_182255.FlatGluing.rev t))
    rcases le_total t.val (1 / 2) with h | h
    · have hle : t.val ≤ 1 - t.val := by linarith
      rw [p390_H0_le N a _ _ _ (p390_side1 t) hle,
        p390_H0_ge N (Fin.rev a) _ _ _ (p390_side1r t) hle, ← p390_rev_d0]
      exact p390_seam1 (2 * N) (p390_d0 a) (2 * t.val) _ _ (by linarith) (by linarith)
        ((p390_pc0_val _ _ _ (p390_side1 t) hle).trans (p390_pair (by ring) (by ring)))
        ((p390_pc1_val _ _ _ (p390_side1r t) hle).trans (p390_pair (by ring) (by ring)))
    · have hle : 1 - t.val ≤ t.val := by linarith
      rw [p390_H0_ge N a _ _ _ (p390_side1 t) hle,
        p390_H0_le N (Fin.rev a) _ _ _ (p390_side1r t) hle, ← p390_rev_d1]
      exact p390_seam1 (2 * N) (p390_d1 a) (2 * t.val - 1) _ _ (by linarith) (by linarith)
        ((p390_pc1_val _ _ _ (p390_side1 t) hle).trans (p390_pair (by ring) (by ring)))
        ((p390_pc0_val _ _ _ (p390_side1r t) hle).trans (p390_pair (by ring) (by ring)))
  · rw [p390_mate_2]
    show p390_H0 N (a, OMA.S_mo_182255.FlatGluing.side 2 t) = p390_H0 N (p390_nxt a, OMA.S_mo_182255.FlatGluing.side 0 (OMA.S_mo_182255.FlatGluing.rev t))
    have hle : (0 : ℝ) ≤ 1 - t.val := by linarith
    rw [p390_H0_ge N a _ _ _ (p390_side2 t) hle,
      p390_H0_le N (p390_nxt a) _ _ _ (p390_side0r t) hle, ← p390_nxt_d1]
    exact p390_seam2 (2 * N) (p390_d1 a) (1 - t.val) _ _ (by linarith) (by linarith)
      ((p390_pc1_val _ _ _ (p390_side2 t) hle).trans (p390_pair (by ring) (by ring)))
      ((p390_pc0_val _ _ _ (p390_side0r t) hle).trans (p390_pair (by ring) (by ring)))

/-- The inverse map on the quotients. -/
noncomputable def p390_H (N : ℕ) : Quot (p390_sm N) → Quot (p390_sm (2 * N)) :=
  Quot.lift (p390_H0 N) (p390_H_resp N)

theorem p390_HG (N : ℕ) (x : Quot (p390_sm (2 * N))) : p390_H N (p390_G N x) = x := by
  obtain ⟨⟨b, p⟩, rfl⟩ := Quot.exists_rep x
  show p390_H0 N (p390_G0 N (b, p)) = Quot.mk (p390_sm (2 * N)) (b, p)
  obtain ⟨h1, h2, h3⟩ := p.property
  rcases p390_d_cases b with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have hv := p390_q0_val p p.val.1 p.val.2 rfl
    have hle : p.val.2 / 2 ≤ p.val.1 + p.val.2 / 2 := by linarith
    rw [p390_G0_d0, p390_H0_le N a _ _ _ hv hle]
    have e : p390_pc0 (p390_q0 p) = p :=
      Subtype.ext ((p390_pc0_val _ _ _ hv hle).trans (p390_pair (by ring) (by ring)))
    rw [e]
  · have hv := p390_q1_val p p.val.1 p.val.2 rfl
    have hle : p.val.1 / 2 ≤ p.val.1 / 2 + p.val.2 := by linarith
    rw [p390_G0_d1, p390_H0_ge N a _ _ _ hv hle]
    have e : p390_pc1 (p390_q1 p) = p :=
      Subtype.ext ((p390_pc1_val _ _ _ hv hle).trans (p390_pair (by ring) (by ring)))
    rw [e]

theorem p390_GH (N : ℕ) (x : Quot (p390_sm N)) : p390_G N (p390_H N x) = x := by
  obtain ⟨⟨a, p⟩, rfl⟩ := Quot.exists_rep x
  show p390_G N (p390_H0 N (a, p)) = Quot.mk (p390_sm N) (a, p)
  rcases le_total p.val.2 p.val.1 with hle | hle
  · rw [p390_H0_le N a p _ _ rfl hle]
    show Quot.mk (p390_sm N) (p390_G0 N (p390_d0 a, p390_pc0 p)) = Quot.mk (p390_sm N) (a, p)
    have e : p390_q0 (p390_pc0 p) = p :=
      Subtype.ext ((p390_q0_val _ _ _ (p390_pc0_val p _ _ rfl hle)).trans
        (p390_pair (by ring) (by ring)))
    rw [p390_G0_d0, e]
  · rw [p390_H0_ge N a p _ _ rfl hle]
    show Quot.mk (p390_sm N) (p390_G0 N (p390_d1 a, p390_pc1 p)) = Quot.mk (p390_sm N) (a, p)
    have e : p390_q1 (p390_pc1 p) = p :=
      Subtype.ext ((p390_q1_val _ _ _ (p390_pc1_val p _ _ rfl hle)).trans
        (p390_pair (by ring) (by ring)))
    rw [p390_G0_d1, e]

/-- Doubling the number of triangles does not change the homeomorphism type. -/
noncomputable def p390_homeo (N : ℕ) : Quot (p390_sm (2 * N)) ≃ₜ Quot (p390_sm N) where
  toFun := p390_G N
  invFun := p390_H N
  left_inv := p390_HG N
  right_inv := p390_GH N
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp (p390_G0_cont N))
  continuous_invFun := continuous_quot_lift _ (p390_H0_cont N)

/-! ### Assembly -/

theorem p390_surf_homeo (k : ℕ) :
    Nonempty (OMA.S_mo_182255.FlatGluing.Surface (p390_Y k) ≃ₜ OMA.S_mo_182255.FlatGluing.Surface (p390_Y 0)) := by
  induction k with
  | zero => exact ⟨Homeomorph.refl _⟩
  | succ k ih =>
    obtain ⟨f⟩ := ih
    have e : 8 * 2 ^ (k + 1) = 2 * (8 * 2 ^ k) := by ring
    have h : Nonempty (Quot (p390_sm (8 * 2 ^ (k + 1))) ≃ₜ Quot (p390_sm (8 * 2 ^ k))) := by
      rw [e]
      exact ⟨p390_homeo (8 * 2 ^ k)⟩
    obtain ⟨g⟩ := h
    exact ⟨Homeomorph.trans g f⟩

theorem p390_area_one (j : ℕ) :
    (1 / (2 * (2 : ℝ) ^ j)) ^ 2 * OMA.S_mo_182255.FlatGluing.area (p390_Y (2 * j)) = 1 := by
  have h2 : (2 * (2 : ℝ) ^ j) ≠ 0 := by positivity
  rw [p390_area, pow_mul', div_pow, one_pow, one_div,
    show (4 : ℝ) * ((2 : ℝ) ^ j) ^ 2 = (2 * (2 : ℝ) ^ j) ^ 2 by ring]
  exact inv_mul_cancel₀ (pow_ne_zero 2 h2)

end Mo182255Corrected

open OMA.S_mo_182255 Mo182255Corrected OMA.S_mo_182255.FlatGluing in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182255.main) := by
  intro H
  obtain ⟨K, hK, hP⟩ := H (p390_Y 0)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (4 / K) (one_lt_two : (1 : ℝ) < 2)
  have hpos : (0 : ℝ) < 2 ^ j := by positivity
  have hr : (0 : ℝ) < 1 / (2 * (2 : ℝ) ^ j) := by positivity
  obtain ⟨w, hKw, hc⟩ := hP (p390_Y (2 * j)) (p390_surf_homeo (2 * j)) (1 / (2 * (2 : ℝ) ^ j)) hr
    (p390_area_one j)
  have h := p390_cyl (p390_Y (2 * j)) 4 (1 / (2 * (2 : ℝ) ^ j)) w (p390_diam (2 * j)) hr hc
  have e1 : 4 / K * K = 4 := div_mul_cancel₀ 4 hK.ne'
  have e2 : 2 * (1 / (2 * (2 : ℝ) ^ j)) * 4 * 2 ^ j = 4 := by
    have h2 : (2 * (2 : ℝ) ^ j) ≠ 0 := mul_ne_zero two_ne_zero hpos.ne'
    have h3 : 2 * (1 / (2 * (2 : ℝ) ^ j)) * 4 * 2 ^ j =
        4 * ((2 * (2 : ℝ) ^ j) * (2 * (2 : ℝ) ^ j)⁻¹) := by ring
    rw [h3, mul_inv_cancel₀ h2, mul_one]
  have h5 : 4 < 2 ^ j * K := by
    have h6 := mul_lt_mul_of_pos_right hj hK
    rw [e1] at h6
    exact h6
  have h7 : w * 2 ^ j ≤ 4 := by
    have h8 := mul_le_mul_of_nonneg_right h hpos.le
    rw [e2] at h8
    exact h8
  have h9 : K * 2 ^ j ≤ w * 2 ^ j := mul_le_mul_of_nonneg_right hKw hpos.le
  linarith [mul_comm K ((2 : ℝ) ^ j)]
