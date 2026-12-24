import OMAStatements.S_mo_393640

import Mathlib

/-!
# MathOverflow 393640 with integer generators of determinant 2: at most three Delaunay families

In the coordinates y = (u·x, v·x) the lattice ℤ² becomes a sublattice of index 2 in ℤ²: 2ℤ × ℤ, ℤ × 2ℤ, or
D₂ = {y₁ ≡ y₂ mod 2}, and the form becomes a·y₁² + b·y₂². For the two product lattices the nearest points to a centre are
the coordinatewise nearest ones, whatever the weights. For D₂, with e = y(p) − centre, p is a nearest point iff
|e₁| ≤ 1, |e₂| ≤ 1 and a(2|e₁| − 1) + b(2|e₂| − 1) ≤ 0; for two weight pairs with the same sign of a − b every centre can be
moved so that the two conditions agree. So the family of Delaunay sets depends only on the sign of a − b, and among four
weight pairs two give the same family.
-/

namespace Mo393640Changed
open OMA.S_mo_393640

-- ===== shared auxiliary definitions (complete) =====
-- u, v : ℤ × ℤ are the two integer vectors (u.1 * v.2 - u.2 * v.1 = 2), x-coordinates = the lattice ℤ × ℤ of the
-- statement, y-coordinates = (u·x, v·x).

-- the y-coordinates of the lattice point p
def p243_Y (u v p : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 * p.1 + u.2 * p.2, v.1 * p.1 + v.2 * p.2)

-- the form a·y₁² + b·y₂² at (lattice point y) − (centre d), both in y-coordinates
def p243_N (a b : ℝ) (y : ℤ × ℤ) (d : ℝ × ℝ) : ℝ :=
  a * ((y.1 : ℝ) - d.1) ^ 2 + b * ((y.2 : ℝ) - d.2) ^ 2

-- the Delaunay set (in x-coordinates) of the centre d (in y-coordinates)
def p243_S (u v : ℤ × ℤ) (a b : ℝ) (d : ℝ × ℝ) : Set (ℤ × ℤ) :=
  {p | ∀ z : ℤ × ℤ, p243_N a b (p243_Y u v p) d ≤ p243_N a b (p243_Y u v z) d}

-- the description of the Delaunay set in the D₂ case; e = (y-coordinates of the lattice point) − (centre)
def p243_cond (a b : ℝ) (e : ℝ × ℝ) : Prop :=
  |e.1| ≤ 1 ∧ |e.2| ≤ 1 ∧ a * (2 * |e.1| - 1) + b * (2 * |e.2| - 1) ≤ 0

-- rectangular case (image lattice 2ℤ × ℤ or ℤ × 2ℤ): the image lattice is a product
def p243_rect (u v : ℤ × ℤ) : Prop :=
  ∀ p z : ℤ × ℤ, ∃ w : ℤ × ℤ, p243_Y u v w = ((p243_Y u v z).1, (p243_Y u v p).2)

-- D₂ case (image lattice {y | y₁ ≡ y₂ mod 2})
def p243_D (u v : ℤ × ℤ) : Prop :=
  (2 : ℤ) ∣ u.1 - v.1 ∧ (2 : ℤ) ∣ u.2 - v.2

-- the two weight pairs have the same sign of a − b
def p243_same (a b a' b' : ℝ) : Prop :=
  (a < b ∧ a' < b') ∨ (a = b ∧ a' = b') ∨ (b < a ∧ b' < a')

-- ===== MODULE M1 y-coordinates and the type of the image lattice
-- uses: nothing. interface: p243_transfer, p243_cases, p243_D_shift, p243_D_parity

theorem p243_transfer (u v : ℤ × ℤ) (hdet : u.1 * v.2 - u.2 * v.1 = 2) (a b : ℝ) :
    delaunay (fun x => a * ((u.1 : ℝ) * x.1 + (u.2 : ℝ) * x.2)^2 + b * ((v.1 : ℝ) * x.1 + (v.2 : ℝ) * x.2)^2) =
      Set.range (p243_S u v a b) := by
  have hdetR : (u.1 : ℝ) * (v.2 : ℝ) - (u.2 : ℝ) * (v.1 : ℝ) = 2 := by exact_mod_cast hdet
  have key : ∀ (c : ℝ × ℝ) (z : ℤ × ℤ),
      a * ((u.1 : ℝ) * ((z.1 : ℝ) - c.1) + (u.2 : ℝ) * ((z.2 : ℝ) - c.2)) ^ 2 +
        b * ((v.1 : ℝ) * ((z.1 : ℝ) - c.1) + (v.2 : ℝ) * ((z.2 : ℝ) - c.2)) ^ 2 =
      p243_N a b (p243_Y u v z) ((u.1 : ℝ) * c.1 + (u.2 : ℝ) * c.2, (v.1 : ℝ) * c.1 + (v.2 : ℝ) * c.2) := by
    intro c z
    simp only [p243_N, p243_Y]
    push_cast
    ring
  apply Set.Subset.antisymm
  · rintro S ⟨c, rfl⟩
    refine ⟨((u.1 : ℝ) * c.1 + (u.2 : ℝ) * c.2, (v.1 : ℝ) * c.1 + (v.2 : ℝ) * c.2), ?_⟩
    ext p
    simp only [p243_S, Set.mem_ofPred_eq, key]
  · rintro S ⟨d, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℝ × ℝ, ((u.1 : ℝ) * c.1 + (u.2 : ℝ) * c.2, (v.1 : ℝ) * c.1 + (v.2 : ℝ) * c.2) = d := by
      refine ⟨(((v.2 : ℝ) * d.1 - (u.2 : ℝ) * d.2) / 2, (-(v.1 : ℝ) * d.1 + (u.1 : ℝ) * d.2) / 2), ?_⟩
      apply Prod.ext
      · show (u.1 : ℝ) * (((v.2 : ℝ) * d.1 - (u.2 : ℝ) * d.2) / 2) +
          (u.2 : ℝ) * ((-(v.1 : ℝ) * d.1 + (u.1 : ℝ) * d.2) / 2) = d.1
        linear_combination (d.1 / 2) * hdetR
      · show (v.1 : ℝ) * (((v.2 : ℝ) * d.1 - (u.2 : ℝ) * d.2) / 2) +
          (v.2 : ℝ) * ((-(v.1 : ℝ) * d.1 + (u.1 : ℝ) * d.2) / 2) = d.2
        linear_combination (d.2 / 2) * hdetR
    refine ⟨c, ?_⟩
    ext p
    simp only [p243_S, Set.mem_ofPred_eq, key, hc]

theorem p243_M1_rect_u (u v : ℤ × ℤ) (hdet : u.1 * v.2 - u.2 * v.1 = 2) (h1 : (2 : ℤ) ∣ u.1) (h2 : (2 : ℤ) ∣ u.2) :
    p243_rect u v := by
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  have e1 : s * v.2 - t * v.1 = 1 := by
    rw [hs, ht] at hdet
    linarith
  intro p z
  refine ⟨(v.2 * (s * z.1 + t * z.2) - t * (v.1 * p.1 + v.2 * p.2),
    -v.1 * (s * z.1 + t * z.2) + s * (v.1 * p.1 + v.2 * p.2)), ?_⟩
  simp only [p243_Y]
  apply Prod.ext
  · show u.1 * (v.2 * (s * z.1 + t * z.2) - t * (v.1 * p.1 + v.2 * p.2)) +
      u.2 * (-v.1 * (s * z.1 + t * z.2) + s * (v.1 * p.1 + v.2 * p.2)) = u.1 * z.1 + u.2 * z.2
    rw [hs, ht]
    linear_combination (2 * (s * z.1 + t * z.2)) * e1
  · show v.1 * (v.2 * (s * z.1 + t * z.2) - t * (v.1 * p.1 + v.2 * p.2)) +
      v.2 * (-v.1 * (s * z.1 + t * z.2) + s * (v.1 * p.1 + v.2 * p.2)) = v.1 * p.1 + v.2 * p.2
    linear_combination (v.1 * p.1 + v.2 * p.2) * e1

theorem p243_M1_rect_v (u v : ℤ × ℤ) (hdet : u.1 * v.2 - u.2 * v.1 = 2) (h1 : (2 : ℤ) ∣ v.1) (h2 : (2 : ℤ) ∣ v.2) :
    p243_rect u v := by
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  have e1 : u.1 * t - u.2 * s = 1 := by
    rw [hs, ht] at hdet
    linarith
  intro p z
  refine ⟨(t * (u.1 * z.1 + u.2 * z.2) - u.2 * (s * p.1 + t * p.2),
    -s * (u.1 * z.1 + u.2 * z.2) + u.1 * (s * p.1 + t * p.2)), ?_⟩
  simp only [p243_Y]
  apply Prod.ext
  · show u.1 * (t * (u.1 * z.1 + u.2 * z.2) - u.2 * (s * p.1 + t * p.2)) +
      u.2 * (-s * (u.1 * z.1 + u.2 * z.2) + u.1 * (s * p.1 + t * p.2)) = u.1 * z.1 + u.2 * z.2
    linear_combination (u.1 * z.1 + u.2 * z.2) * e1
  · show v.1 * (t * (u.1 * z.1 + u.2 * z.2) - u.2 * (s * p.1 + t * p.2)) +
      v.2 * (-s * (u.1 * z.1 + u.2 * z.2) + u.1 * (s * p.1 + t * p.2)) = v.1 * p.1 + v.2 * p.2
    rw [hs, ht]
    linear_combination (2 * (s * p.1 + t * p.2)) * e1

theorem p243_cases (u v : ℤ × ℤ) (hdet : u.1 * v.2 - u.2 * v.1 = 2) : p243_rect u v ∨ p243_D u v := by
  have hpar : (u.1 * v.2 - u.2 * v.1) % 2 = 0 := by
    rw [hdet]
    decide
  rw [Int.sub_emod, Int.mul_emod u.1 v.2, Int.mul_emod u.2 v.1] at hpar
  rcases Int.emod_two_eq_zero_or_one u.1 with h1 | h1 <;> rcases Int.emod_two_eq_zero_or_one u.2 with h2 | h2 <;>
    rcases Int.emod_two_eq_zero_or_one v.1 with h3 | h3 <;> rcases Int.emod_two_eq_zero_or_one v.2 with h4 | h4
  all_goals first
    | exact Or.inl (p243_M1_rect_u u v hdet (Int.dvd_of_emod_eq_zero h1) (Int.dvd_of_emod_eq_zero h2))
    | exact Or.inl (p243_M1_rect_v u v hdet (Int.dvd_of_emod_eq_zero h3) (Int.dvd_of_emod_eq_zero h4))
    | exact Or.inr ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega)⟩
    | (exfalso
       rw [h1, h2, h3, h4] at hpar
       exact absurd hpar (by decide))

theorem p243_D_shift (u v : ℤ × ℤ) (hdet : u.1 * v.2 - u.2 * v.1 = 2) (hD : p243_D u v) (p : ℤ × ℤ) (k₁ k₂ : ℤ)
    (hk : (2 : ℤ) ∣ k₁ - k₂) :
    ∃ z : ℤ × ℤ, p243_Y u v z = ((p243_Y u v p).1 + k₁, (p243_Y u v p).2 + k₂) := by
  obtain ⟨s, hs⟩ := hD.1
  obtain ⟨t, ht⟩ := hD.2
  obtain ⟨m, hm⟩ := hk
  have e1 : u.2 * s - u.1 * t = 1 := by
    have h2 : 2 * (u.2 * s - u.1 * t) = 2 := by linear_combination hdet - u.2 * hs + u.1 * ht
    linarith
  have e2 : v.2 * s - v.1 * t = 1 := by
    have h2 : 2 * (v.2 * s - v.1 * t) = 2 := by linear_combination hdet - v.2 * hs + v.1 * ht
    linarith
  refine ⟨(p.1 + v.2 * m - t * k₂, p.2 - v.1 * m + s * k₂), ?_⟩
  simp only [p243_Y]
  apply Prod.ext
  · show u.1 * (p.1 + v.2 * m - t * k₂) + u.2 * (p.2 - v.1 * m + s * k₂) = u.1 * p.1 + u.2 * p.2 + k₁
    linear_combination m * hdet + k₂ * e1 - hm
  · show v.1 * (p.1 + v.2 * m - t * k₂) + v.2 * (p.2 - v.1 * m + s * k₂) = v.1 * p.1 + v.2 * p.2 + k₂
    linear_combination k₂ * e2

theorem p243_D_parity (u v : ℤ × ℤ) (hD : p243_D u v) (p z : ℤ × ℤ) :
    (2 : ℤ) ∣ ((p243_Y u v z).1 - (p243_Y u v p).1) - ((p243_Y u v z).2 - (p243_Y u v p).2) := by
  obtain ⟨s, hs⟩ := hD.1
  obtain ⟨t, ht⟩ := hD.2
  refine ⟨s * (z.1 - p.1) + t * (z.2 - p.2), ?_⟩
  simp only [p243_Y]
  linear_combination (z.1 - p.1) * hs + (z.2 - p.2) * ht

-- ===== MODULE M2 the Delaunay set in the D₂ case
-- uses: M1 (p243_D_shift, p243_D_parity). interface: p243_even_step, p243_odd_step, p243_argmin_D

theorem p243_even_step (e : ℝ) (k : ℤ) (he : |e| ≤ 1) (hk : (2 : ℤ) ∣ k) : e ^ 2 ≤ (e + (k : ℝ)) ^ 2 := by
  obtain ⟨m, rfl⟩ := hk
  obtain ⟨he1, he2⟩ := abs_le.mp he
  push_cast
  rcases lt_trichotomy m 0 with h | h | h
  · have hm : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ -(m : ℝ) by linarith) (show (0 : ℝ) ≤ -(e + (m : ℝ)) by linarith)]
  · have hm : (m : ℝ) = 0 := by exact_mod_cast h
    rw [hm]
    linarith
  · have hm : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (m : ℝ) by linarith) (show (0 : ℝ) ≤ e + (m : ℝ) by linarith)]

theorem p243_odd_step (e : ℝ) (k : ℤ) (he : |e| ≤ 1) (hk : ¬ (2 : ℤ) ∣ k) : (1 - |e|) ^ 2 ≤ (e + (k : ℝ)) ^ 2 := by
  obtain ⟨he1, he2⟩ := abs_le.mp he
  have h0 : 0 ≤ 1 - |e| := by linarith
  have h1 : 1 - |e| ≤ |e + (k : ℝ)| := by
    rcases le_or_gt 0 k with h | h
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      have := le_abs_self (e + (k : ℝ))
      have := neg_abs_le e
      linarith
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have := neg_le_abs (e + (k : ℝ))
      have := le_abs_self e
      linarith
  have h2 := pow_le_pow_left₀ h0 h1 2
  rwa [sq_abs] at h2

theorem p243_argmin_D (u v : ℤ × ℤ) (hdet : u.1 * v.2 - u.2 * v.1 = 2) (hD : p243_D u v) (a b : ℝ) (ha : 0 < a)
    (hb : 0 < b) (d : ℝ × ℝ) (p : ℤ × ℤ) :
    p ∈ p243_S u v a b d ↔
      p243_cond a b (((p243_Y u v p).1 : ℝ) - d.1, ((p243_Y u v p).2 : ℝ) - d.2) := by
  constructor
  · intro hp
    have nb : ∀ k₁ k₂ : ℤ, (2 : ℤ) ∣ k₁ - k₂ →
        a * (((p243_Y u v p).1 : ℝ) - d.1) ^ 2 + b * (((p243_Y u v p).2 : ℝ) - d.2) ^ 2 ≤
          a * (((p243_Y u v p).1 : ℝ) - d.1 + (k₁ : ℝ)) ^ 2 + b * (((p243_Y u v p).2 : ℝ) - d.2 + (k₂ : ℝ)) ^ 2 := by
      intro k₁ k₂ hk
      obtain ⟨z, hz⟩ := p243_D_shift u v hdet hD p k₁ k₂ hk
      have h := hp z
      simp only [p243_N, hz] at h
      push_cast at h
      linarith
    have h20 := nb 2 0 (by norm_num)
    have h20' := nb (-2) 0 (by norm_num)
    have h02 := nb 0 2 (by norm_num)
    have h02' := nb 0 (-2) (by norm_num)
    have h11 := nb 1 1 (by norm_num)
    have h1m := nb 1 (-1) (by norm_num)
    have hm1 := nb (-1) 1 (by norm_num)
    have hmm := nb (-1) (-1) (by norm_num)
    push_cast at h20 h20' h02 h02' h11 h1m hm1 hmm
    simp only [p243_cond]
    generalize ((p243_Y u v p).1 : ℝ) - d.1 = e₁ at *
    generalize ((p243_Y u v p).2 : ℝ) - d.2 = e₂ at *
    have b1 : -1 ≤ e₁ := le_of_mul_le_mul_left (show a * (-1) ≤ a * e₁ by linarith) ha
    have b2 : e₁ ≤ 1 := le_of_mul_le_mul_left (show a * e₁ ≤ a * 1 by linarith) ha
    have b3 : -1 ≤ e₂ := le_of_mul_le_mul_left (show b * (-1) ≤ b * e₂ by linarith) hb
    have b4 : e₂ ≤ 1 := le_of_mul_le_mul_left (show b * e₂ ≤ b * 1 by linarith) hb
    refine ⟨abs_le.mpr ⟨b1, b2⟩, abs_le.mpr ⟨b3, b4⟩, ?_⟩
    rcases le_total 0 e₁ with s1 | s1 <;> rcases le_total 0 e₂ with s2 | s2
    · rw [abs_of_nonneg s1, abs_of_nonneg s2]
      linarith
    · rw [abs_of_nonneg s1, abs_of_nonpos s2]
      linarith
    · rw [abs_of_nonpos s1, abs_of_nonneg s2]
      linarith
    · rw [abs_of_nonpos s1, abs_of_nonpos s2]
      linarith
  · intro h z
    simp only [p243_cond] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hpar := p243_D_parity u v hD p z
    simp only [p243_N]
    have hz1 : ((p243_Y u v z).1 : ℝ) - d.1 =
        (((p243_Y u v p).1 : ℝ) - d.1) + (((p243_Y u v z).1 - (p243_Y u v p).1 : ℤ) : ℝ) := by
      push_cast
      ring
    have hz2 : ((p243_Y u v z).2 : ℝ) - d.2 =
        (((p243_Y u v p).2 : ℝ) - d.2) + (((p243_Y u v z).2 - (p243_Y u v p).2 : ℤ) : ℝ) := by
      push_cast
      ring
    rw [hz1, hz2]
    generalize (p243_Y u v z).1 - (p243_Y u v p).1 = k₁ at *
    generalize (p243_Y u v z).2 - (p243_Y u v p).2 = k₂ at *
    generalize ((p243_Y u v p).1 : ℝ) - d.1 = e₁ at *
    generalize ((p243_Y u v p).2 : ℝ) - d.2 = e₂ at *
    by_cases hk : (2 : ℤ) ∣ k₁
    · have hk2 : (2 : ℤ) ∣ k₂ := by omega
      have t1 := mul_le_mul_of_nonneg_left (p243_even_step e₁ k₁ h1 hk) ha.le
      have t2 := mul_le_mul_of_nonneg_left (p243_even_step e₂ k₂ h2 hk2) hb.le
      linarith
    · have hk2 : ¬ (2 : ℤ) ∣ k₂ := by omega
      have t1 := mul_le_mul_of_nonneg_left (p243_odd_step e₁ k₁ h1 hk) ha.le
      have t2 := mul_le_mul_of_nonneg_left (p243_odd_step e₂ k₂ h2 hk2) hb.le
      have q1 : a * |e₁| ^ 2 = a * e₁ ^ 2 := by rw [sq_abs]
      have q2 : b * |e₂| ^ 2 = b * e₂ ^ 2 := by rw [sq_abs]
      linarith

-- ===== MODULE M3 the map of centres
-- uses: nothing. interface: p243_centre1, p243_centre

theorem p243_M3_sign (a a' X X' : ℝ) (ha : 0 < a) (ha' : 0 < a') (h : a' * X = a * X') : X ≤ 0 ↔ X' ≤ 0 := by
  constructor
  · intro hx
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_pos ha hc, mul_nonneg ha'.le (neg_nonneg.mpr hx)]
  · intro hx
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_pos ha' hc, mul_nonneg ha.le (neg_nonneg.mpr hx)]

theorem p243_M3_pick (a b a' b' : ℝ) (ha : 0 < a) (hab : a < b) (ha' : 0 < a') (hab' : a' < b') (h : ℝ) :
    ∃ h' : ℝ, -1 < h' ∧ h' < 1 ∧ ∀ g : ℝ, -1 ≤ g → g ≤ 1 →
      ((a * g + b * h ≤ 0 ↔ a' * g + b' * h' ≤ 0) ∧ (a * g - b * h ≤ 0 ↔ a' * g - b' * h' ≤ 0)) := by
  have hb : 0 < b := lt_trans ha hab
  have hb' : 0 < b' := lt_trans ha' hab'
  have bnd : ∀ (w g : ℝ), 0 < w → -1 ≤ g → g ≤ 1 → -w ≤ w * g ∧ w * g ≤ w := by
    intro w g hw h1 h2
    constructor <;> nlinarith
  rcases lt_or_ge a (b * h) with c1 | c1
  · -- b h > a: nothing is at distance ≤ from the lower coset; h' := (a' + b') / (2 b')
    have e : b' * ((a' + b') / (2 * b')) = (a' + b') / 2 := by
      field_simp
    refine ⟨(a' + b') / (2 * b'), ?_, ?_, ?_⟩
    · have : 0 < (a' + b') / (2 * b') := by positivity
      linarith
    · rw [div_lt_one (by positivity)]
      linarith
    · intro g g1 g2
      obtain ⟨m1, m2⟩ := bnd a g ha g1 g2
      obtain ⟨m3, m4⟩ := bnd a' g ha' g1 g2
      rw [e]
      constructor
      · constructor <;> intro hh <;> exfalso <;> linarith
      · constructor <;> intro _ <;> linarith
  · rcases lt_or_ge (b * h) (-a) with c2 | c2
    · have e : b' * (-((a' + b') / (2 * b'))) = -((a' + b') / 2) := by
        field_simp
      refine ⟨-((a' + b') / (2 * b')), ?_, ?_, ?_⟩
      · have : (a' + b') / (2 * b') < 1 := by
          rw [div_lt_one (by positivity)]
          linarith
        linarith
      · have : 0 < (a' + b') / (2 * b') := by positivity
        linarith
      · intro g g1 g2
        obtain ⟨m1, m2⟩ := bnd a g ha g1 g2
        obtain ⟨m3, m4⟩ := bnd a' g ha' g1 g2
        rw [e]
        constructor
        · constructor <;> intro _ <;> linarith
        · constructor <;> intro hh <;> exfalso <;> linarith
    · -- -a ≤ b h ≤ a: h' := a' (b h) / (a b'), so that a (b' h') = a' (b h)
      have e : a * (b' * (a' * (b * h) / (a * b'))) = a' * (b * h) := by
        field_simp
      have hab1 : 0 < a * b' := mul_pos ha hb'
      refine ⟨a' * (b * h) / (a * b'), ?_, ?_, ?_⟩
      · rw [lt_div_iff₀ hab1]
        nlinarith [mul_pos ha (sub_pos.mpr hab'), mul_nonneg ha'.le (show 0 ≤ b * h + a by linarith)]
      · rw [div_lt_iff₀ hab1]
        nlinarith [mul_pos ha (sub_pos.mpr hab'), mul_nonneg ha'.le (show 0 ≤ a - b * h by linarith)]
      · intro g _ _
        constructor
        · exact p243_M3_sign a a' _ _ ha ha' (by linear_combination -e)
        · exact p243_M3_sign a a' _ _ ha ha' (by linear_combination e)

theorem p243_centre1 (a b a' b' : ℝ) (ha : 0 < a) (hab : a < b) (ha' : 0 < a') (hab' : a' < b') (x : ℝ) :
    ∃ x' : ℝ, ∀ (n : ℤ) (g : ℝ), -1 ≤ g → g ≤ 1 →
      ((|(n : ℝ) - x| ≤ 1 ∧ a * g + b * (2 * |(n : ℝ) - x| - 1) ≤ 0) ↔
        (|(n : ℝ) - x'| ≤ 1 ∧ a' * g + b' * (2 * |(n : ℝ) - x'| - 1) ≤ 0)) := by
  have hb : 0 < b := lt_trans ha hab
  have hb' : 0 < b' := lt_trans ha' hab'
  obtain ⟨h', hl, hu, hg⟩ := p243_M3_pick a b a' b' ha hab ha' hab' (2 * (x - (⌊x⌋ : ℝ)) - 1)
  have hk1 : ((⌊x⌋ : ℤ) : ℝ) ≤ x := Int.floor_le x
  have hk2 : x < ((⌊x⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one x
  generalize (⌊x⌋ : ℤ) = k at *
  refine ⟨(k : ℝ) + (h' + 1) / 2, ?_⟩
  intro n g g1 g2
  have m1 : -a ≤ a * g := by nlinarith
  have m3 : -a' ≤ a' * g := by nlinarith
  have hn : n ≤ k - 1 ∨ n = k ∨ n = k + 1 ∨ k + 2 ≤ n := by omega
  rcases hn with hn | hn | hn | hn
  · have hn' : (n : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast hn
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    constructor
    · rintro ⟨_, q2⟩
      exfalso
      nlinarith [mul_nonneg hb.le (show 0 ≤ x - (n : ℝ) - 1 by linarith)]
    · rintro ⟨q1, _⟩
      exfalso
      linarith
  · subst hn
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    have e1 : 2 * -((n : ℝ) - x) - 1 = 2 * (x - (n : ℝ)) - 1 := by ring
    have e2 : 2 * -((n : ℝ) - ((n : ℝ) + (h' + 1) / 2)) - 1 = h' := by ring
    rw [e1, e2]
    constructor
    · rintro ⟨_, q2⟩
      exact ⟨by linarith, ((hg g g1 g2).1).mp q2⟩
    · rintro ⟨_, q2⟩
      exact ⟨by linarith, ((hg g g1 g2).1).mpr q2⟩
  · subst hn
    push_cast
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have e1 : a * g + b * (2 * ((k : ℝ) + 1 - x) - 1) = a * g - b * (2 * (x - (k : ℝ)) - 1) := by ring
    have e2 : a' * g + b' * (2 * ((k : ℝ) + 1 - ((k : ℝ) + (h' + 1) / 2)) - 1) = a' * g - b' * h' := by ring
    rw [e1, e2]
    constructor
    · rintro ⟨_, q2⟩
      exact ⟨by linarith, ((hg g g1 g2).2).mp q2⟩
    · rintro ⟨_, q2⟩
      exact ⟨by linarith, ((hg g g1 g2).2).mpr q2⟩
  · have hn' : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    constructor
    · rintro ⟨q1, _⟩
      exfalso
      linarith
    · rintro ⟨q1, _⟩
      exfalso
      linarith

theorem p243_centre (a b a' b' : ℝ) (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (hs : p243_same a b a' b') (d : ℝ × ℝ) :
    ∃ d' : ℝ × ℝ, ∀ y : ℤ × ℤ,
      (p243_cond a b ((y.1 : ℝ) - d.1, (y.2 : ℝ) - d.2) ↔ p243_cond a' b' ((y.1 : ℝ) - d'.1, (y.2 : ℝ) - d'.2)) := by
  rcases hs with ⟨hab, hab'⟩ | ⟨hab, hab'⟩ | ⟨hab, hab'⟩
  · obtain ⟨x', hx'⟩ := p243_centre1 a b a' b' ha hab ha' hab' d.2
    refine ⟨(d.1, x'), fun y => ?_⟩
    simp only [p243_cond]
    have hg := abs_nonneg ((y.1 : ℝ) - d.1)
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h := (hx' y.2 (2 * |(y.1 : ℝ) - d.1| - 1) (by linarith) (by linarith)).mp ⟨h2, h3⟩
      exact ⟨h1, h.1, h.2⟩
    · rintro ⟨h1, h2, h3⟩
      have h := (hx' y.2 (2 * |(y.1 : ℝ) - d.1| - 1) (by linarith) (by linarith)).mpr ⟨h2, h3⟩
      exact ⟨h1, h.1, h.2⟩
  · subst hab
    subst hab'
    refine ⟨d, fun y => ?_⟩
    simp only [p243_cond]
    have e : ∀ w : ℝ, 0 < w → (w * (2 * |(y.1 : ℝ) - d.1| - 1) + w * (2 * |(y.2 : ℝ) - d.2| - 1) ≤ 0 ↔
        (2 * |(y.1 : ℝ) - d.1| - 1) + (2 * |(y.2 : ℝ) - d.2| - 1) ≤ 0) := by
      intro w hw
      rw [← mul_add]
      constructor
      · intro h
        by_contra hc
        rw [not_le] at hc
        nlinarith [mul_pos hw hc]
      · intro h
        nlinarith [mul_nonneg hw.le (neg_nonneg.mpr h)]
    rw [e a ha, e a' ha']
  · obtain ⟨x', hx'⟩ := p243_centre1 b a b' a' hb hab hb' hab' d.1
    refine ⟨(x', d.2), fun y => ?_⟩
    simp only [p243_cond]
    have hg := abs_nonneg ((y.2 : ℝ) - d.2)
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h := (hx' y.1 (2 * |(y.2 : ℝ) - d.2| - 1) (by linarith) (by linarith)).mp ⟨h1, by linarith⟩
      exact ⟨h.1, h2, by linarith [h.2]⟩
    · rintro ⟨h1, h2, h3⟩
      have h := (hx' y.1 (2 * |(y.2 : ℝ) - d.2| - 1) (by linarith) (by linarith)).mpr ⟨h1, by linarith⟩
      exact ⟨h.1, h2, by linarith [h.2]⟩

-- ===== MODULE M4 equality of the families and the pigeonhole
-- uses: M1, M2 (p243_argmin_D), M3 (p243_centre). interface: p243_rect_S, p243_D_sub, p243_same_symm, p243_core,
--   p243_cls_same, disproof

theorem p243_rect_S (u v : ℤ × ℤ) (hr : p243_rect u v) (a b a' b' : ℝ) (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (hb' : 0 < b') (d : ℝ × ℝ) : p243_S u v a b d = p243_S u v a' b' d := by
  have key : ∀ (α β : ℝ), 0 < α → 0 < β → ∀ p : ℤ × ℤ, p ∈ p243_S u v α β d ↔
      ∀ z : ℤ × ℤ, (((p243_Y u v p).1 : ℝ) - d.1) ^ 2 ≤ (((p243_Y u v z).1 : ℝ) - d.1) ^ 2 ∧
        (((p243_Y u v p).2 : ℝ) - d.2) ^ 2 ≤ (((p243_Y u v z).2 : ℝ) - d.2) ^ 2 := by
    intro α β hα hβ p
    constructor
    · intro hp z
      obtain ⟨w, hw⟩ := hr p z
      obtain ⟨w', hw'⟩ := hr z p
      have h1 := hp w
      have h2 := hp w'
      simp only [p243_N, hw, hw'] at h1 h2
      constructor
      · exact le_of_mul_le_mul_left (by linarith) hα
      · exact le_of_mul_le_mul_left (by linarith) hβ
    · intro hp z
      have h := hp z
      have h1 := mul_le_mul_of_nonneg_left h.1 hα.le
      have h2 := mul_le_mul_of_nonneg_left h.2 hβ.le
      simp only [p243_N]
      linarith
  ext p
  rw [key a b ha hb p, key a' b' ha' hb' p]

theorem p243_D_sub (u v : ℤ × ℤ) (hdet : u.1 * v.2 - u.2 * v.1 = 2) (hD : p243_D u v) (a b a' b' : ℝ) (ha : 0 < a)
    (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b') (hs : p243_same a b a' b') (d : ℝ × ℝ) :
    ∃ d' : ℝ × ℝ, p243_S u v a b d = p243_S u v a' b' d' := by
  obtain ⟨d', hd'⟩ := p243_centre a b a' b' ha hb ha' hb' hs d
  refine ⟨d', ?_⟩
  ext p
  rw [p243_argmin_D u v hdet hD a b ha hb d p, p243_argmin_D u v hdet hD a' b' ha' hb' d' p]
  exact hd' (p243_Y u v p)

theorem p243_same_symm (a b a' b' : ℝ) (hs : p243_same a b a' b') : p243_same a' b' a b := by
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · exact Or.inr (Or.inr ⟨h2, h1⟩)

theorem p243_core (u v : ℤ × ℤ) (hdet : u.1 * v.2 - u.2 * v.1 = 2) (a b a' b' : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ha' : 0 < a') (hb' : 0 < b') (hs : p243_same a b a' b') :
    delaunay (fun x => a * ((u.1 : ℝ) * x.1 + (u.2 : ℝ) * x.2)^2 + b * ((v.1 : ℝ) * x.1 + (v.2 : ℝ) * x.2)^2) =
      delaunay (fun x => a' * ((u.1 : ℝ) * x.1 + (u.2 : ℝ) * x.2)^2 + b' * ((v.1 : ℝ) * x.1 + (v.2 : ℝ) * x.2)^2) := by
  rw [p243_transfer u v hdet a b, p243_transfer u v hdet a' b']
  rcases p243_cases u v hdet with hr | hD
  · have hfun : p243_S u v a b = p243_S u v a' b' :=
      funext (fun d => p243_rect_S u v hr a b a' b' ha hb ha' hb' d)
    rw [hfun]
  · apply Set.Subset.antisymm
    · rintro S ⟨d, rfl⟩
      obtain ⟨d', hd'⟩ := p243_D_sub u v hdet hD a b a' b' ha hb ha' hb' hs d
      exact ⟨d', hd'.symm⟩
    · rintro S ⟨d, rfl⟩
      obtain ⟨d', hd'⟩ := p243_D_sub u v hdet hD a' b' a b ha' hb' ha hb (p243_same_symm a b a' b' hs) d
      exact ⟨d', hd'.symm⟩

theorem p243_cls_same (a b a' b' : ℝ)
    (h : (if a < b then (0 : Fin 3) else if a = b then 1 else 2) = (if a' < b' then (0 : Fin 3) else if a' = b' then 1 else 2)) :
    p243_same a b a' b' := by
  rcases lt_trichotomy a b with h1 | h1 | h1 <;> rcases lt_trichotomy a' b' with h2 | h2 | h2
  · exact Or.inl ⟨h1, h2⟩
  · exfalso
    rw [if_pos h1, if_neg (not_lt.mpr h2.ge), if_pos h2] at h
    exact absurd h (by decide)
  · exfalso
    rw [if_pos h1, if_neg (not_lt.mpr h2.le), if_neg (ne_of_gt h2)] at h
    exact absurd h (by decide)
  · exfalso
    rw [if_neg (not_lt.mpr h1.ge), if_pos h1, if_pos h2] at h
    exact absurd h (by decide)
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exfalso
    rw [if_neg (not_lt.mpr h1.ge), if_pos h1, if_neg (not_lt.mpr h2.le), if_neg (ne_of_gt h2)] at h
    exact absurd h (by decide)
  · exfalso
    rw [if_neg (not_lt.mpr h1.le), if_neg (ne_of_gt h1), if_pos h2] at h
    exact absurd h (by decide)
  · exfalso
    rw [if_neg (not_lt.mpr h1.le), if_neg (ne_of_gt h1), if_neg (not_lt.mpr h2.ge), if_pos h2] at h
    exact absurd h (by decide)
  · exact Or.inr (Or.inr ⟨h1, h2⟩)

end Mo393640Changed

open OMA.S_mo_393640 Mo393640Changed in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393640.main) := by
  intro h
  obtain ⟨u, v, hdet, a, b, hpos, hinj⟩ := h 4
  obtain ⟨i, j, hij, hc⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin 4 => (if a i < b i then (0 : Fin 3) else if a i = b i then 1 else 2))
    (by rw [Fintype.card_fin, Fintype.card_fin]; decide)
  apply hij
  apply hinj
  exact p243_core u v hdet (a i) (b i) (a j) (b j) (hpos i).1 (hpos i).2 (hpos j).1 (hpos j).2
    (p243_cls_same (a i) (b i) (a j) (b j) hc)
