import OMAStatements.S_mo_123703

import Mathlib

/-!
# The Specht dimensions C(n-1,2) - 1 and C(n-1,2) for every n ≥ 9

Write H(l) for the hook product, so dim l = n! / H(l) (ℕ division). No branching rule and no divisibility of n!
by H is used; everything is derived from three facts about H on lists.
1. Row recursion: if all entries of t are ≤ a, then H(a :: t) = (∏_{j<a} (a - j + colLen t j)) · H(t).
2. Top corner: if all entries of t are ≤ m, then H((m+1) :: t) ≤ (m+1) · H(m :: t).
3. Bottom corner: for x ≥ 1 and t weakly decreasing with entries ≥ x,
   H(t ++ [x]) · D = x · H(t ++ [x-1]) · N with N/D = ∏ (d_i + 1)/d_i, d_i = t_i - x + |t| - i.
Special shapes: the hook products of (n), (1^n), (n-1,1), (2,1^(n-2)), (n-2,2), (2,2,1^(n-4)), (n-2,1,1),
(3,1^(n-3)) are computed exactly; their dimensions are 1, 1, n-1, n-1, C(n-1,2)-1 (twice), C(n-1,2) (twice).
Classification: for n ≥ 9 a partition with fewer than 3 cells outside the first row, or outside the first
column, is one of these 8 shapes.
Bound: every other partition l of n ≥ 9 satisfies H(l) · ((n-1)(n-2) + 2) ≤ 2 · n!, i.e. dim l ≥ C(n-1,2) + 1.
Base n = 9..13 by a verified enumeration of partitions; step n ≥ 14 from n-1 and n-2, removing a cell at the
top corner (ratio ≤ n-3), a single-cell last row, a cell of the last row under two equal longest rows, or two
cells of a rectangle, with two polynomial inequalities.
Assembly: the dimensions 1, n-1, C(n-1,2)-1, C(n-1,2) are pairwise different for n ≥ 9.
-/

namespace Mo123703Corrected
open OMA.S_mo_123703

/-! ### K0: row recursion for the hook product -/

theorem p380_prod_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).prod = ∏ j ∈ Finset.range n, f j := by
  induction n with
  | zero => rw [Finset.prod_range_zero]; rfl
  | succ n ih => rw [List.prod_range_succ, Finset.prod_range_succ, ih]

theorem p380_colLen_cons (a : ℕ) (t : List ℕ) (j : ℕ) :
    OMA.S_mo_123703.colLen (a :: t) j
      = OMA.S_mo_123703.colLen t j + (if j < a then 1 else 0) := by
  unfold OMA.S_mo_123703.colLen
  by_cases h : j < a
  · simp [h]
  · simp [h]

theorem p380_colLen_append (t u : List ℕ) (j : ℕ) :
    OMA.S_mo_123703.colLen (t ++ u) j
      = OMA.S_mo_123703.colLen t j + OMA.S_mo_123703.colLen u j := by
  unfold OMA.S_mo_123703.colLen
  rw [List.filter_append, List.length_append]

theorem p380_colLen_nil (j : ℕ) : OMA.S_mo_123703.colLen [] j = 0 := rfl

theorem p380_colLen_zero (t : List ℕ) (j : ℕ) (h : ∀ y ∈ t, y ≤ j) :
    OMA.S_mo_123703.colLen t j = 0 := by
  unfold OMA.S_mo_123703.colLen
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro y hy
  have := h y hy
  simp only [decide_eq_true_eq, not_lt]
  exact this

theorem p380_colLen_full (t : List ℕ) (j : ℕ) (h : ∀ y ∈ t, j < y) :
    OMA.S_mo_123703.colLen t j = t.length := by
  unfold OMA.S_mo_123703.colLen
  rw [List.filter_eq_self.mpr]
  intro y hy
  simp only [decide_eq_true_eq]
  exact h y hy

theorem p380_getD_le (a : ℕ) (t : List ℕ) (h : ∀ y ∈ t, y ≤ a) (i : ℕ) : t.getD i 0 ≤ a := by
  by_cases hi : i < t.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    omega

/-- Product of the hooks of a first row of length `a` put on top of `t`. -/
def p380_R (a : ℕ) (t : List ℕ) : ℕ :=
  ∏ j ∈ Finset.range a, (a - j + OMA.S_mo_123703.colLen t j)

theorem p380_row (a : ℕ) (t : List ℕ) (h : ∀ y ∈ t, y ≤ a) :
    OMA.S_mo_123703.hookProd (a :: t) = p380_R a t * OMA.S_mo_123703.hookProd t := by
  unfold OMA.S_mo_123703.hookProd p380_R
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
  congr 1
  · rw [← p380_prod_range]
    simp only [List.getD_cons_zero]
    congr 1
    refine List.map_congr_left (fun j hj => ?_)
    rw [List.mem_range] at hj
    rw [p380_colLen_cons, if_pos hj]
    omega
  · congr 1
    refine List.map_congr_left (fun i _ => ?_)
    simp only [Function.comp_apply, List.getD_cons_succ]
    congr 1
    refine List.map_congr_left (fun j hj => ?_)
    rw [List.mem_range] at hj
    have := p380_getD_le a t h i
    rw [p380_colLen_cons, if_pos (by omega)]
    omega

theorem p380_R_pos (a : ℕ) (t : List ℕ) : 0 < p380_R a t := by
  unfold p380_R
  refine Finset.prod_pos (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  omega

theorem p380_H_nil : OMA.S_mo_123703.hookProd [] = 1 := rfl

theorem p380_H_pos : ∀ t : List ℕ, t.Pairwise (· ≥ ·) → 0 < OMA.S_mo_123703.hookProd t := by
  intro t
  induction t with
  | nil => intro _; rw [p380_H_nil]; exact Nat.one_pos
  | cons a u ih =>
    intro h
    rw [List.pairwise_cons] at h
    rw [p380_row a u (fun y hy => h.1 y hy)]
    exact Nat.mul_pos (p380_R_pos a u) (ih h.2)

theorem p380_R_append_zero (a : ℕ) (u : List ℕ) : p380_R a (u ++ [0]) = p380_R a u := by
  unfold p380_R
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [p380_colLen_append,
    p380_colLen_zero [0] j (fun y hy => by rw [List.mem_singleton] at hy; omega)]
  rfl

theorem p380_H_append_zero : ∀ t : List ℕ, t.Pairwise (· ≥ ·) →
    OMA.S_mo_123703.hookProd (t ++ [0]) = OMA.S_mo_123703.hookProd t := by
  intro t
  induction t with
  | nil => intro _; rfl
  | cons a u ih =>
    intro h
    rw [List.pairwise_cons] at h
    have h1 : ∀ y ∈ u ++ [0], y ≤ a := by
      intro y hy
      rw [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | hy
      · exact h.1 y hy
      · omega
    rw [List.cons_append, p380_row a (u ++ [0]) h1, p380_row a u (fun y hy => h.1 y hy),
      p380_R_append_zero, ih h.2]

/-! ### K1: the telescoping bound and the top corner -/

theorem p380_tele (c : ℕ) : ∀ (N : ℕ) (f : ℕ → ℕ), (∀ j, j < N → N + c ≤ f j + j + 1) →
    c * ∏ j ∈ Finset.range N, (f j + 1) ≤ (N + c) * ∏ j ∈ Finset.range N, f j := by
  intro N
  induction N with
  | zero =>
    intro f _
    exact le_of_eq (by rw [Finset.prod_range_zero, Finset.prod_range_zero, Nat.zero_add])
  | succ N ih =>
    intro f hf
    rw [Finset.prod_range_succ', Finset.prod_range_succ']
    have hg : ∀ j, j < N → N + c ≤ f (j + 1) + j + 1 := by
      intro j hj
      have := hf (j + 1) (by omega)
      omega
    have h0 := hf 0 (by omega)
    have h1 := Nat.mul_le_mul_right (f 0 + 1) (ih (fun j => f (j + 1)) hg)
    have h2 : (N + c) * (f 0 + 1) ≤ (N + 1 + c) * f 0 := by nlinarith
    calc c * ((∏ j ∈ Finset.range N, (f (j + 1) + 1)) * (f 0 + 1))
        = c * (∏ j ∈ Finset.range N, (f (j + 1) + 1)) * (f 0 + 1) := by ring
      _ ≤ (N + c) * (∏ j ∈ Finset.range N, f (j + 1)) * (f 0 + 1) := h1
      _ = ((N + c) * (f 0 + 1)) * ∏ j ∈ Finset.range N, f (j + 1) := by ring
      _ ≤ ((N + 1 + c) * f 0) * ∏ j ∈ Finset.range N, f (j + 1) := Nat.mul_le_mul_right _ h2
      _ = (N + 1 + c) * ((∏ j ∈ Finset.range N, f (j + 1)) * f 0) := by ring

theorem p380_top (m : ℕ) (t : List ℕ) (h : ∀ y ∈ t, y ≤ m) :
    OMA.S_mo_123703.hookProd ((m + 1) :: t) ≤ (m + 1) * OMA.S_mo_123703.hookProd (m :: t) := by
  rw [p380_row (m + 1) t (fun y hy => Nat.le_succ_of_le (h y hy)), p380_row m t h, ← Nat.mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  unfold p380_R
  rw [Finset.prod_range_succ, p380_colLen_zero t m h]
  have e : ∏ j ∈ Finset.range m, (m + 1 - j + OMA.S_mo_123703.colLen t j)
      = ∏ j ∈ Finset.range m, ((m - j + OMA.S_mo_123703.colLen t j) + 1) := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    omega
  rw [e]
  have h1 := p380_tele 1 m (fun j => m - j + OMA.S_mo_123703.colLen t j) (fun j hj => by omega)
  rw [Nat.one_mul] at h1
  have e2 : m + 1 - m + 0 = 1 := by omega
  rw [e2, Nat.mul_one]
  exact h1

/-! ### K2: the bottom corner -/

theorem p380_prod_desc (x : ℕ) : ∏ j ∈ Finset.range x, (x - j) = x.factorial := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Finset.prod_range_succ', Nat.factorial_succ]
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    rw [ih, Nat.mul_comm]

theorem p380_R_split (b d : ℕ) (t : List ℕ) (h : ∀ y ∈ t, y ≤ b) :
    p380_R (b + d) t
      = (∏ j ∈ Finset.range b, (b + d - j + OMA.S_mo_123703.colLen t j)) * d.factorial := by
  unfold p380_R
  rw [Finset.prod_range_add]
  congr 1
  rw [← p380_prod_desc d]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [p380_colLen_zero t (b + i) (fun y hy => by have := h y hy; omega)]
  omega

theorem p380_H_single (x : ℕ) : OMA.S_mo_123703.hookProd [x] = x.factorial := by
  rw [p380_row x [] (fun y hy => absurd hy List.not_mem_nil), p380_H_nil, Nat.mul_one]
  have h := p380_R_split 0 x [] (fun y hy => absurd hy List.not_mem_nil)
  rw [Nat.zero_add, Finset.prod_range_zero, Nat.one_mul] at h
  exact h

theorem p380_colLen_single (x j : ℕ) :
    OMA.S_mo_123703.colLen [x] j = if j < x then 1 else 0 := by
  rw [p380_colLen_cons, p380_colLen_nil, Nat.zero_add]

/-- Numerator of the bottom-corner ratio. -/
def p380_dnum (x : ℕ) : List ℕ → ℕ
  | [] => 1
  | a :: u => (a - x + u.length + 2) * p380_dnum x u

/-- Denominator of the bottom-corner ratio. -/
def p380_dden (x : ℕ) : List ℕ → ℕ
  | [] => 1
  | a :: u => (a - x + u.length + 1) * p380_dden x u

theorem p380_R_bottom (a x : ℕ) (u : List ℕ) (hx : 1 ≤ x) (hxa : x ≤ a) (hu : ∀ y ∈ u, x ≤ y) :
    p380_R a (u ++ [x]) * (a - x + u.length + 1)
      = p380_R a (u ++ [x - 1]) * (a - x + u.length + 2) := by
  unfold p380_R
  have hm : x - 1 ∈ Finset.range a := Finset.mem_range.mpr (by omega)
  rw [← Finset.mul_prod_erase _ _ hm, ← Finset.mul_prod_erase _ _ hm]
  have e : ∏ j ∈ (Finset.range a).erase (x - 1), (a - j + OMA.S_mo_123703.colLen (u ++ [x]) j)
      = ∏ j ∈ (Finset.range a).erase (x - 1),
          (a - j + OMA.S_mo_123703.colLen (u ++ [x - 1]) j) := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [Finset.mem_erase] at hj
    rw [p380_colLen_append, p380_colLen_append, p380_colLen_single, p380_colLen_single]
    by_cases h1 : j < x
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]
  rw [e, p380_colLen_append, p380_colLen_append, p380_colLen_single, p380_colLen_single,
    p380_colLen_full u (x - 1) (fun y hy => by have := hu y hy; omega),
    if_pos (by omega), if_neg (by omega)]
  have e3 : a - (x - 1) + (u.length + 1) = a - x + u.length + 2 := by omega
  have e4 : a - (x - 1) + (u.length + 0) = a - x + u.length + 1 := by omega
  rw [e3, e4]
  ring

theorem p380_bottom (x : ℕ) (hx : 1 ≤ x) : ∀ t : List ℕ, t.Pairwise (· ≥ ·) →
    (∀ y ∈ t, x ≤ y) →
    OMA.S_mo_123703.hookProd (t ++ [x]) * p380_dden x t
      = x * OMA.S_mo_123703.hookProd (t ++ [x - 1]) * p380_dnum x t := by
  intro t
  induction t with
  | nil =>
    intro _ _
    simp only [List.nil_append, p380_dden, p380_dnum, Nat.mul_one]
    rw [p380_H_single, p380_H_single]
    obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.factorial_succ]
  | cons a u ih =>
    intro hp hy
    rw [List.pairwise_cons] at hp
    have hxa : x ≤ a := hy a List.mem_cons_self
    have hu : ∀ y ∈ u, x ≤ y := fun y h => hy y (List.mem_cons_of_mem a h)
    have h1 : ∀ y ∈ u ++ [x], y ≤ a := by
      intro y hy'
      rw [List.mem_append, List.mem_singleton] at hy'
      rcases hy' with hy' | hy'
      · exact hp.1 y hy'
      · omega
    have h2 : ∀ y ∈ u ++ [x - 1], y ≤ a := by
      intro y hy'
      rw [List.mem_append, List.mem_singleton] at hy'
      rcases hy' with hy' | hy'
      · exact hp.1 y hy'
      · omega
    rw [List.cons_append, List.cons_append, p380_row a _ h1, p380_row a _ h2]
    have hR := p380_R_bottom a x u hx hxa hu
    have hI := ih hp.2 hu
    show p380_R a (u ++ [x]) * OMA.S_mo_123703.hookProd (u ++ [x])
          * ((a - x + u.length + 1) * p380_dden x u)
        = x * (p380_R a (u ++ [x - 1]) * OMA.S_mo_123703.hookProd (u ++ [x - 1]))
          * ((a - x + u.length + 2) * p380_dnum x u)
    calc p380_R a (u ++ [x]) * OMA.S_mo_123703.hookProd (u ++ [x])
          * ((a - x + u.length + 1) * p380_dden x u)
        = (p380_R a (u ++ [x]) * (a - x + u.length + 1))
          * (OMA.S_mo_123703.hookProd (u ++ [x]) * p380_dden x u) := by ring
      _ = (p380_R a (u ++ [x - 1]) * (a - x + u.length + 2))
          * (x * OMA.S_mo_123703.hookProd (u ++ [x - 1]) * p380_dnum x u) := by rw [hR, hI]
      _ = x * (p380_R a (u ++ [x - 1]) * OMA.S_mo_123703.hookProd (u ++ [x - 1]))
          * ((a - x + u.length + 2) * p380_dnum x u) := by ring

theorem p380_dden_pos (x : ℕ) : ∀ t : List ℕ, 0 < p380_dden x t := by
  intro t
  induction t with
  | nil => exact Nat.one_pos
  | cons a u ih => exact Nat.mul_pos (by omega) ih

theorem p380_dbound (x c : ℕ) : ∀ t : List ℕ, (∀ y ∈ t, x + c ≤ y + 1) →
    c * p380_dnum x t ≤ (t.length + c) * p380_dden x t := by
  intro t
  induction t with
  | nil =>
    intro _
    show c * 1 ≤ (0 + c) * 1
    omega
  | cons a u ih =>
    intro hy
    have ha := hy a List.mem_cons_self
    have hI := ih (fun y h => hy y (List.mem_cons_of_mem a h))
    have hD : u.length + c ≤ a - x + u.length + 1 := by omega
    show c * ((a - x + u.length + 2) * p380_dnum x u)
        ≤ (u.length + 1 + c) * ((a - x + u.length + 1) * p380_dden x u)
    have e : a - x + u.length + 2 = (a - x + u.length + 1) + 1 := by omega
    rw [e]
    generalize a - x + u.length + 1 = D at hD
    have h2 : (D + 1) * (u.length + c) ≤ (u.length + 1 + c) * D := by nlinarith
    calc c * ((D + 1) * p380_dnum x u)
        = (D + 1) * (c * p380_dnum x u) := by ring
      _ ≤ (D + 1) * ((u.length + c) * p380_dden x u) := Nat.mul_le_mul_left _ hI
      _ = ((D + 1) * (u.length + c)) * p380_dden x u := by ring
      _ ≤ ((u.length + 1 + c) * D) * p380_dden x u := Nat.mul_le_mul_right _ h2
      _ = (u.length + 1 + c) * (D * p380_dden x u) := by ring

theorem p380_dbound2 (x a a' : ℕ) (u : List ℕ) (ha : x + 1 ≤ a) (ha' : x + 1 ≤ a')
    (hu : ∀ y ∈ u, x ≤ y) :
    (u.length + 2) * p380_dnum x (a :: a' :: u)
      ≤ (u.length + 4) * (u.length + 1) * p380_dden x (a :: a' :: u) := by
  have hI := p380_dbound x 1 u (fun y h => by have := hu y h; omega)
  rw [Nat.one_mul] at hI
  show (u.length + 2) * ((a - x + (u.length + 1) + 2) * ((a' - x + u.length + 2) * p380_dnum x u))
      ≤ (u.length + 4) * (u.length + 1)
        * ((a - x + (u.length + 1) + 1) * ((a' - x + u.length + 1) * p380_dden x u))
  have hp : 1 ≤ a - x := by omega
  have hq : 1 ≤ a' - x := by omega
  generalize a - x = p at hp
  generalize a' - x = q at hq
  generalize u.length = L at hI
  generalize p380_dnum x u = A at hI
  generalize p380_dden x u = B at hI
  have h1 : (p + (L + 1) + 2) * (L + 3) ≤ (L + 4) * (p + (L + 1) + 1) := by nlinarith
  have h2 : (q + L + 2) * (L + 2) ≤ (L + 3) * (q + L + 1) := by nlinarith
  have h3 : (L + 3) * ((L + 2) * ((p + (L + 1) + 2) * (q + L + 2)))
      ≤ (L + 3) * ((L + 4) * ((p + (L + 1) + 1) * (q + L + 1))) := by
    calc (L + 3) * ((L + 2) * ((p + (L + 1) + 2) * (q + L + 2)))
        = ((p + (L + 1) + 2) * (L + 3)) * ((q + L + 2) * (L + 2)) := by ring
      _ ≤ ((L + 4) * (p + (L + 1) + 1)) * ((L + 3) * (q + L + 1)) := Nat.mul_le_mul h1 h2
      _ = (L + 3) * ((L + 4) * ((p + (L + 1) + 1) * (q + L + 1))) := by ring
  have h4 := Nat.le_of_mul_le_mul_left h3 (by omega)
  calc (L + 2) * ((p + (L + 1) + 2) * ((q + L + 2) * A))
      = ((L + 2) * ((p + (L + 1) + 2) * (q + L + 2))) * A := by ring
    _ ≤ ((L + 4) * ((p + (L + 1) + 1) * (q + L + 1))) * A := Nat.mul_le_mul_right _ h4
    _ ≤ ((L + 4) * ((p + (L + 1) + 1) * (q + L + 1))) * ((L + 1) * B) := Nat.mul_le_mul_left _ hI
    _ = (L + 4) * (L + 1) * ((p + (L + 1) + 1) * ((q + L + 1) * B)) := by ring

/-! ### K3: hook products and dimensions of the eight special shapes -/

theorem p380_colLen_ones0 (m : ℕ) : OMA.S_mo_123703.colLen (List.replicate m 1) 0 = m := by
  rw [p380_colLen_full _ 0 (fun y hy => by rw [List.eq_of_mem_replicate hy]; exact Nat.one_pos),
    List.length_replicate]

theorem p380_colLen_ones1 (m j : ℕ) (hj : 1 ≤ j) :
    OMA.S_mo_123703.colLen (List.replicate m 1) j = 0 :=
  p380_colLen_zero _ j (fun y hy => by rw [List.eq_of_mem_replicate hy]; exact hj)

theorem p380_H_ones : ∀ m : ℕ, OMA.S_mo_123703.hookProd (List.replicate m 1) = m.factorial := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, p380_row 1 _ (fun y hy => by rw [List.eq_of_mem_replicate hy]), ih,
      Nat.factorial_succ]
    congr 1
    unfold p380_R
    rw [Finset.prod_range_one, p380_colLen_ones0]
    omega

theorem p380_H_two_ones (m : ℕ) :
    OMA.S_mo_123703.hookProd (2 :: List.replicate m 1) = (m + 2) * m.factorial := by
  rw [p380_row 2 _ (fun y hy => by rw [List.eq_of_mem_replicate hy]; omega), p380_H_ones]
  congr 1
  unfold p380_R
  rw [Finset.prod_range_succ, Finset.prod_range_one, p380_colLen_ones0,
    p380_colLen_ones1 m 1 (Nat.le_refl 1)]
  omega

theorem p380_H_three_ones (m : ℕ) :
    OMA.S_mo_123703.hookProd (3 :: List.replicate m 1) = 2 * (m + 3) * m.factorial := by
  rw [p380_row 3 _ (fun y hy => by rw [List.eq_of_mem_replicate hy]; omega), p380_H_ones]
  congr 1
  unfold p380_R
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one, p380_colLen_ones0,
    p380_colLen_ones1 m 1 (Nat.le_refl 1), p380_colLen_ones1 m 2 (by omega)]
  omega

theorem p380_H_two_two_ones (m : ℕ) :
    OMA.S_mo_123703.hookProd (2 :: 2 :: List.replicate m 1)
      = 2 * (m + 3) * (m + 2) * m.factorial := by
  have h : ∀ y ∈ 2 :: List.replicate m 1, y ≤ 2 := by
    intro y hy
    rw [List.mem_cons] at hy
    rcases hy with hy | hy
    · omega
    · rw [List.eq_of_mem_replicate hy]; omega
  rw [p380_row 2 _ h, p380_H_two_ones]
  have e : p380_R 2 (2 :: List.replicate m 1) = 2 * (m + 3) := by
    unfold p380_R
    rw [Finset.prod_range_succ, Finset.prod_range_one, p380_colLen_cons, p380_colLen_cons,
      p380_colLen_ones0, p380_colLen_ones1 m 1 (Nat.le_refl 1), if_pos (by omega),
      if_pos (by omega)]
    ring
  rw [e]
  ring

theorem p380_H_a_one (d : ℕ) :
    OMA.S_mo_123703.hookProd [1 + d, 1] = (d + 2) * d.factorial := by
  have h1 : ∀ y ∈ [1], y ≤ 1 := fun y hy => by rw [List.mem_singleton] at hy; omega
  rw [p380_row (1 + d) [1] (fun y hy => by have := h1 y hy; omega), p380_H_single,
    p380_R_split 1 d [1] h1,
    Finset.prod_range_one, p380_colLen_single, if_pos Nat.one_pos]
  simp only [Nat.factorial_one, Nat.mul_one]
  congr 1
  omega

theorem p380_H_a_two (d : ℕ) :
    OMA.S_mo_123703.hookProd [2 + d, 2] = 2 * (d + 3) * (d + 2) * d.factorial := by
  have h1 : ∀ y ∈ [2], y ≤ 2 := fun y hy => by rw [List.mem_singleton] at hy; omega
  rw [p380_row (2 + d) [2] (fun y hy => by have := h1 y hy; omega), p380_H_single,
    p380_R_split 2 d [2] h1,
    Finset.prod_range_succ, Finset.prod_range_one, p380_colLen_single, p380_colLen_single,
    if_pos (by omega), if_pos (by omega)]
  have e1 : 2 + d - 0 + 1 = d + 3 := by omega
  have e2 : 2 + d - 1 + 1 = d + 2 := by omega
  rw [e1, e2, Nat.factorial_two]
  ring

theorem p380_H_a_one_one (d : ℕ) :
    OMA.S_mo_123703.hookProd [1 + d, 1, 1] = 2 * (d + 3) * d.factorial := by
  have h1 : ∀ y ∈ [1, 1], y ≤ 1 := fun y hy => by
    rw [List.eq_of_mem_replicate (show y ∈ List.replicate 2 1 from hy)]
  rw [p380_row (1 + d) [1, 1] (fun y hy => by have := h1 y hy; omega),
    p380_R_split 1 d [1, 1] h1,
    Finset.prod_range_one, p380_colLen_cons, p380_colLen_single, if_pos Nat.one_pos]
  have e1 : OMA.S_mo_123703.hookProd [1, 1] = 2 := p380_H_ones 2
  have e2 : 1 + d - 0 + (1 + 1) = d + 3 := by omega
  rw [e1, e2]
  ring

theorem p380_dim_of (l : List ℕ) (v : ℕ) (hpos : 0 < OMA.S_mo_123703.hookProd l)
    (h : l.sum.factorial = v * OMA.S_mo_123703.hookProd l) : OMA.S_mo_123703.dim l = v := by
  unfold OMA.S_mo_123703.dim
  exact Nat.div_eq_of_eq_mul_left hpos h

theorem p380_fact2 (m : ℕ) : (m + 2).factorial = (m + 2) * (m + 1) * m.factorial := by
  rw [Nat.factorial_succ, Nat.factorial_succ]
  ring

theorem p380_fact3 (m : ℕ) : (m + 3).factorial = (m + 3) * (m + 2) * (m + 1) * m.factorial := by
  rw [Nat.factorial_succ, p380_fact2]
  ring

theorem p380_fact4 (m : ℕ) :
    (m + 4).factorial = (m + 4) * (m + 3) * (m + 2) * (m + 1) * m.factorial := by
  rw [Nat.factorial_succ, p380_fact3]
  ring

theorem p380_choose (m : ℕ) : (m + 3).choose 2 * 2 = (m + 3) * (m + 2) := by
  have := Nat.add_one_mul_choose_eq (m + 2) 1
  rw [Nat.choose_one_right] at this
  exact this.symm

/-- The eight special shapes of `n = m + 4`. -/
theorem p380_dim_row (m : ℕ) : OMA.S_mo_123703.dim [m + 4] = 1 := by
  refine p380_dim_of _ 1 (by rw [p380_H_single]; exact Nat.factorial_pos _) ?_
  rw [p380_H_single, Nat.one_mul, List.sum_singleton]

theorem p380_dim_col (m : ℕ) : OMA.S_mo_123703.dim (List.replicate (m + 4) 1) = 1 := by
  refine p380_dim_of _ 1 (by rw [p380_H_ones]; exact Nat.factorial_pos _) ?_
  rw [p380_H_ones, Nat.one_mul, List.sum_replicate, smul_eq_mul, Nat.mul_one]

theorem p380_dim_n1 (m : ℕ) : OMA.S_mo_123703.dim [m + 3, 1] = m + 3 := by
  have e : [m + 3, 1] = [1 + (m + 2), 1] := by rw [Nat.add_comm 1]
  have hH : OMA.S_mo_123703.hookProd [m + 3, 1] = (m + 4) * (m + 2).factorial := by
    rw [e, p380_H_a_one]
  refine p380_dim_of _ _ (by rw [hH]; exact Nat.mul_pos (by omega) (Nat.factorial_pos _)) ?_
  rw [hH]
  have s : [m + 3, 1].sum = (m + 2) + 2 := by
    rw [List.sum_cons, List.sum_singleton]
  rw [s, p380_fact2]
  ring

theorem p380_dim_21 (m : ℕ) :
    OMA.S_mo_123703.dim (2 :: List.replicate (m + 2) 1) = m + 3 := by
  have hH := p380_H_two_ones (m + 2)
  refine p380_dim_of _ _ (by rw [hH]; exact Nat.mul_pos (by omega) (Nat.factorial_pos _)) ?_
  rw [hH]
  have s : (2 :: List.replicate (m + 2) 1).sum = (m + 2) + 2 := by
    rw [List.sum_cons, List.sum_replicate, smul_eq_mul]; omega
  rw [s, p380_fact2]
  ring

theorem p380_val_aux (m c : ℕ) (hc : c * 2 = (m + 3) * (m + 2)) (H : ℕ)
    (hH : H = 2 * (m + 3) * (m + 2) * m.factorial) : (m + 4).factorial = (c - 1) * H := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by
    have : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h] at hc; nlinarith
      · exact h
    omega⟩
  have h2 : c' * 2 = (m + 4) * (m + 1) := by nlinarith
  rw [Nat.add_sub_cancel, hH, p380_fact4]
  calc (m + 4) * (m + 3) * (m + 2) * (m + 1) * m.factorial
      = ((m + 4) * (m + 1)) * ((m + 3) * (m + 2) * m.factorial) := by ring
    _ = (c' * 2) * ((m + 3) * (m + 2) * m.factorial) := by rw [h2]
    _ = c' * (2 * (m + 3) * (m + 2) * m.factorial) := by ring

theorem p380_dim_n2 (m : ℕ) : OMA.S_mo_123703.dim [m + 2, 2] = (m + 3).choose 2 - 1 := by
  have e : [m + 2, 2] = [2 + m, 2] := by rw [Nat.add_comm 2]
  have hH : OMA.S_mo_123703.hookProd [m + 2, 2] = 2 * (m + 3) * (m + 2) * m.factorial := by
    rw [e, p380_H_a_two]
  refine p380_dim_of _ _ (by rw [hH]; exact Nat.mul_pos (by positivity) (Nat.factorial_pos _)) ?_
  have s : [m + 2, 2].sum = m + 4 := by
    rw [List.sum_cons, List.sum_singleton]
  rw [s]
  exact p380_val_aux m _ (p380_choose m) _ hH

theorem p380_dim_221 (m : ℕ) :
    OMA.S_mo_123703.dim (2 :: 2 :: List.replicate m 1) = (m + 3).choose 2 - 1 := by
  have hH := p380_H_two_two_ones m
  refine p380_dim_of _ _ (by rw [hH]; exact Nat.mul_pos (by positivity) (Nat.factorial_pos _)) ?_
  have s : (2 :: 2 :: List.replicate m 1).sum = m + 4 := by
    rw [List.sum_cons, List.sum_cons, List.sum_replicate, smul_eq_mul]; omega
  rw [s]
  exact p380_val_aux m _ (p380_choose m) _ hH

theorem p380_val_aux2 (m c : ℕ) (hc : c * 2 = (m + 3) * (m + 2)) (H : ℕ)
    (hH : H = 2 * (m + 4) * (m + 1).factorial) : (m + 4).factorial = c * H := by
  rw [hH, p380_fact4, Nat.factorial_succ]
  calc (m + 4) * (m + 3) * (m + 2) * (m + 1) * m.factorial
      = ((m + 3) * (m + 2)) * ((m + 4) * ((m + 1) * m.factorial)) := by ring
    _ = (c * 2) * ((m + 4) * ((m + 1) * m.factorial)) := by rw [hc]
    _ = c * (2 * (m + 4) * ((m + 1) * m.factorial)) := by ring

theorem p380_dim_n11 (m : ℕ) : OMA.S_mo_123703.dim [m + 2, 1, 1] = (m + 3).choose 2 := by
  have e : [m + 2, 1, 1] = [1 + (m + 1), 1, 1] := by rw [Nat.add_comm 1]
  have hH : OMA.S_mo_123703.hookProd [m + 2, 1, 1] = 2 * (m + 4) * (m + 1).factorial := by
    rw [e, p380_H_a_one_one]
  refine p380_dim_of _ _ (by rw [hH]; exact Nat.mul_pos (by positivity) (Nat.factorial_pos _)) ?_
  have s : [m + 2, 1, 1].sum = m + 4 := by
    rw [List.sum_cons, List.sum_cons, List.sum_singleton]
  rw [s]
  exact p380_val_aux2 m _ (p380_choose m) _ hH

theorem p380_dim_31 (m : ℕ) :
    OMA.S_mo_123703.dim (3 :: List.replicate (m + 1) 1) = (m + 3).choose 2 := by
  have hH : OMA.S_mo_123703.hookProd (3 :: List.replicate (m + 1) 1)
      = 2 * (m + 4) * (m + 1).factorial := p380_H_three_ones (m + 1)
  refine p380_dim_of _ _ (by rw [hH]; exact Nat.mul_pos (by positivity) (Nat.factorial_pos _)) ?_
  have s : (3 :: List.replicate (m + 1) 1).sum = m + 4 := by
    rw [List.sum_cons, List.sum_replicate, smul_eq_mul]; omega
  rw [s]
  exact p380_val_aux2 m _ (p380_choose m) _ hH

/-! ### K4: the partitions with a long first row or a long first column -/

theorem p380_len_le_sum : ∀ u : List ℕ, (∀ y ∈ u, 1 ≤ y) → u.length ≤ u.sum := by
  intro u
  induction u with
  | nil => intro _; simp
  | cons a u ih =>
    intro h
    have h1 := ih (fun y hy => h y (List.mem_cons_of_mem a hy))
    have h2 := h a List.mem_cons_self
    rw [List.length_cons, List.sum_cons]
    omega

theorem p380_sum_le_len : ∀ u : List ℕ, (∀ y ∈ u, y ≤ 1) → u.sum ≤ u.length := by
  intro u
  induction u with
  | nil => intro _; simp
  | cons a u ih =>
    intro h
    have h1 := ih (fun y hy => h y (List.mem_cons_of_mem a hy))
    have h2 := h a List.mem_cons_self
    rw [List.length_cons, List.sum_cons]
    omega

theorem p380_ones : ∀ u : List ℕ, (∀ y ∈ u, 1 ≤ y) → u.sum ≤ u.length →
    u = List.replicate u.length 1 := by
  intro u
  induction u with
  | nil => intro _ _; rfl
  | cons a u ih =>
    intro h hs
    have h1 := p380_len_le_sum u (fun y hy => h y (List.mem_cons_of_mem a hy))
    have h2 := h a List.mem_cons_self
    rw [List.length_cons, List.sum_cons] at hs
    have ha : a = 1 := by omega
    have h3 := ih (fun y hy => h y (List.mem_cons_of_mem a hy)) (by omega)
    rw [List.length_cons, List.replicate_succ, ← h3, ha]

theorem p380_classify (n : ℕ) (hn : 9 ≤ n) (l : List ℕ) (hl : OMA.S_mo_123703.IsPart n l)
    (hns : ¬ (l.headD 0 + 3 ≤ n ∧ l.length + 3 ≤ n)) :
    l = [n] ∨ l = [n - 1, 1] ∨ l = [n - 2, 2] ∨ l = [n - 2, 1, 1] ∨ l = List.replicate n 1 ∨
      l = 2 :: List.replicate (n - 2) 1 ∨ l = 2 :: 2 :: List.replicate (n - 4) 1 ∨
      l = 3 :: List.replicate (n - 3) 1 := by
  obtain ⟨hpos, hsort, hsum⟩ := hl
  cases l with
  | nil => simp only [List.sum_nil] at hsum; omega
  | cons a t =>
    rw [List.pairwise_cons] at hsort
    rw [List.sum_cons] at hsum
    simp only [List.headD_cons, List.length_cons] at hns
    have ha1 : 1 ≤ a := hpos a List.mem_cons_self
    have hposT : ∀ y ∈ t, 1 ≤ y := fun y hy => hpos y (List.mem_cons_of_mem a hy)
    have hlen := p380_len_le_sum t hposT
    by_cases h1 : a + 3 ≤ n
    · have h2 : n < t.length + 1 + 3 := by
        by_contra hc
        exact hns ⟨h1, by omega⟩
      have ha3 : a ≤ 3 := by omega
      interval_cases a
      · -- a = 1
        have hle : t.sum ≤ t.length :=
          p380_sum_le_len t (fun y hy => hsort.1 y hy)
        have ht := p380_ones t hposT hle
        have hlen2 : n = t.length + 1 := by omega
        right; right; right; right; left
        rw [hlen2, List.replicate_succ, ← ht]
      · -- a = 2
        cases t with
        | nil => simp only [List.sum_nil] at hsum; omega
        | cons b u =>
          have hb1 : 1 ≤ b := hposT b List.mem_cons_self
          have hb2 : b ≤ 2 := hsort.1 b List.mem_cons_self
          have hposU : ∀ y ∈ u, 1 ≤ y := fun y hy => hposT y (List.mem_cons_of_mem b hy)
          have hlenU := p380_len_le_sum u hposU
          have hsU := hsort.2
          rw [List.pairwise_cons] at hsU
          rw [List.sum_cons] at hsum
          rw [List.length_cons] at h2
          interval_cases b
          · -- b = 1
            have hle : u.sum ≤ u.length := p380_sum_le_len u (fun y hy => hsU.1 y hy)
            have hu := p380_ones u hposU hle
            have hlen2 : n - 2 = u.length + 1 := by omega
            right; right; right; right; right; left
            rw [hlen2, List.replicate_succ, ← hu]
          · -- b = 2
            have hu := p380_ones u hposU (by omega)
            have hlen2 : n - 4 = u.length := by omega
            right; right; right; right; right; right; left
            rw [hlen2, ← hu]
      · -- a = 3
        have ht := p380_ones t hposT (by omega)
        have hlen2 : n - 3 = t.length := by omega
        right; right; right; right; right; right; right
        rw [hlen2, ← ht]
    · cases t with
      | nil =>
        left
        simp only [List.sum_nil] at hsum
        rw [← hsum, Nat.add_zero]
      | cons b u =>
        have hb1 : 1 ≤ b := hposT b List.mem_cons_self
        rw [List.sum_cons] at hsum
        cases u with
        | nil =>
          simp only [List.sum_nil] at hsum
          have hb : b = 1 ∨ b = 2 := by omega
          rcases hb with rfl | rfl
          · right; left
            have : a = n - 1 := by omega
            rw [this]
          · right; right; left
            have : a = n - 2 := by omega
            rw [this]
        | cons c v =>
          have hc1 : 1 ≤ c := hposT c (List.mem_cons_of_mem b List.mem_cons_self)
          rw [List.sum_cons] at hsum
          cases v with
          | nil =>
            simp only [List.sum_nil] at hsum
            have hb : b = 1 := by omega
            have hc : c = 1 := by omega
            have : a = n - 2 := by omega
            right; right; right; left
            rw [hb, hc, this]
          | cons d w =>
            have hd1 : 1 ≤ d :=
              hposT d (List.mem_cons_of_mem b (List.mem_cons_of_mem c List.mem_cons_self))
            rw [List.sum_cons] at hsum
            omega

/-! ### K5: the base cases n = 9, ..., 13 by enumeration -/

/-- `U n = 2 (C(n-1,2) + 1)`. -/
def p380_U (n : ℕ) : ℕ := (n - 1) * (n - 2) + 2

/-- The bound for the partitions of `n` with at least three cells outside the first row and at
least three cells outside the first column. -/
def p380_A (n : ℕ) : Prop :=
  ∀ l : List ℕ, OMA.S_mo_123703.IsPart n l → l.headD 0 + 3 ≤ n → l.length + 3 ≤ n →
    OMA.S_mo_123703.hookProd l * p380_U n ≤ 2 * n.factorial

/-- Partitions of `n` with parts at most `b` (the first argument is fuel). -/
def p380_parts : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | f + 1, n, b => if n = 0 then [[]] else
      (List.range b).flatMap (fun i => if i + 1 ≤ n then
        (p380_parts f (n - (i + 1)) (i + 1)).map (fun r => (i + 1) :: r) else [])

theorem p380_parts_complete : ∀ (l : List ℕ) (f n b : ℕ), OMA.S_mo_123703.IsPart n l →
    (∀ y ∈ l, y ≤ b) → n ≤ f → l ∈ p380_parts f n b := by
  intro l
  induction l with
  | nil =>
    intro f n b h _ _
    have hn : n = 0 := by
      have := h.2.2
      rw [List.sum_nil] at this
      exact this.symm
    subst hn
    cases f with
    | zero => rw [p380_parts, if_pos rfl]; exact List.mem_singleton.mpr rfl
    | succ f => rw [p380_parts, if_pos rfl]; exact List.mem_singleton.mpr rfl
  | cons a t ih =>
    intro f n b h hb hf
    obtain ⟨hpos, hsort, hsum⟩ := h
    rw [List.pairwise_cons] at hsort
    rw [List.sum_cons] at hsum
    have ha1 : 1 ≤ a := hpos a List.mem_cons_self
    obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hn0 : n ≠ 0 := by omega
    have hib := hb (i + 1) List.mem_cons_self
    rw [p380_parts, if_neg hn0, List.mem_flatMap]
    refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
    rw [if_pos (by omega), List.mem_map]
    exact ⟨t, ih f' (n - (i + 1)) (i + 1)
      ⟨fun y hy => hpos y (List.mem_cons_of_mem _ hy), hsort.2, by omega⟩
      (fun y hy => hsort.1 y hy) (by omega), rfl⟩

theorem p380_le_sum : ∀ (u : List ℕ) (y : ℕ), y ∈ u → y ≤ u.sum := by
  intro u
  induction u with
  | nil => intro y hy; exact absurd hy List.not_mem_nil
  | cons a u ih =>
    intro y hy
    rw [List.sum_cons]
    rw [List.mem_cons] at hy
    rcases hy with hy | hy
    · omega
    · have := ih y hy
      omega

theorem p380_base9 : ∀ l ∈ p380_parts 9 9 9, l.headD 0 + 3 ≤ 9 → l.length + 3 ≤ 9 →
    OMA.S_mo_123703.hookProd l * p380_U 9 ≤ 2 * Nat.factorial 9 := by
  decide +kernel

theorem p380_base10 : ∀ l ∈ p380_parts 10 10 10, l.headD 0 + 3 ≤ 10 → l.length + 3 ≤ 10 →
    OMA.S_mo_123703.hookProd l * p380_U 10 ≤ 2 * Nat.factorial 10 := by
  decide +kernel

theorem p380_base11 : ∀ l ∈ p380_parts 11 11 11, l.headD 0 + 3 ≤ 11 → l.length + 3 ≤ 11 →
    OMA.S_mo_123703.hookProd l * p380_U 11 ≤ 2 * Nat.factorial 11 := by
  decide +kernel

theorem p380_base12 : ∀ l ∈ p380_parts 12 12 12, l.headD 0 + 3 ≤ 12 → l.length + 3 ≤ 12 →
    OMA.S_mo_123703.hookProd l * p380_U 12 ≤ 2 * Nat.factorial 12 := by
  decide +kernel

theorem p380_base13 : ∀ l ∈ p380_parts 13 13 13, l.headD 0 + 3 ≤ 13 → l.length + 3 ≤ 13 →
    OMA.S_mo_123703.hookProd l * p380_U 13 ≤ 2 * Nat.factorial 13 := by
  decide +kernel

theorem p380_A_base (n : ℕ) (h9 : 9 ≤ n) (h13 : n ≤ 13) : p380_A n := by
  intro l hl h1 h2
  have hb : ∀ y ∈ l, y ≤ n := fun y hy => by
    have := p380_le_sum l y hy
    rw [hl.2.2] at this
    exact this
  have hm := p380_parts_complete l n n n hl hb (Nat.le_refl n)
  interval_cases n
  · exact p380_base9 l hm h1 h2
  · exact p380_base10 l hm h1 h2
  · exact p380_base11 l hm h1 h2
  · exact p380_base12 l hm h1 h2
  · exact p380_base13 l hm h1 h2

/-! ### K6: the induction step -/

theorem p380_U3 (q : ℕ) : p380_U (q + 3) = (q + 2) * (q + 1) + 2 := rfl

theorem p380_U4 (q : ℕ) : p380_U (q + 3 + 1) = (q + 3) * (q + 2) + 2 := rfl

theorem p380_comb1 (n1 H H' p : ℕ) (hn : 3 ≤ n1) (hp : p + 2 ≤ n1) (h1 : H ≤ p * H')
    (h2 : H' * p380_U n1 ≤ 2 * n1.factorial) :
    H * p380_U (n1 + 1) ≤ 2 * (n1 + 1).factorial := by
  obtain ⟨q, rfl⟩ : ∃ q, n1 = q + 3 := ⟨n1 - 3, by omega⟩
  rw [p380_U3] at h2
  rw [p380_U4, Nat.factorial_succ]
  have hP : (q + 1) * ((q + 3) * (q + 2) + 2) ≤ (q + 3 + 1) * ((q + 2) * (q + 1) + 2) := by
    nlinarith
  have hp' : p ≤ q + 1 := by omega
  calc H * ((q + 3) * (q + 2) + 2)
      ≤ (p * H') * ((q + 3) * (q + 2) + 2) := Nat.mul_le_mul_right _ h1
    _ ≤ ((q + 1) * H') * ((q + 3) * (q + 2) + 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp')
    _ = H' * ((q + 1) * ((q + 3) * (q + 2) + 2)) := by ring
    _ ≤ H' * ((q + 3 + 1) * ((q + 2) * (q + 1) + 2)) := Nat.mul_le_mul_left _ hP
    _ = (q + 3 + 1) * (H' * ((q + 2) * (q + 1) + 2)) := by ring
    _ ≤ (q + 3 + 1) * (2 * (q + 3).factorial) := Nat.mul_le_mul_left _ h2
    _ = 2 * ((q + 3 + 1) * (q + 3).factorial) := by ring

theorem p380_polyD (x L n : ℤ) (hx : 1 ≤ x) (hL : 0 ≤ L) (hn : x * (L + 3) + 2 ≤ n) :
    x * ((L + 4) * (L + 1)) * (n ^ 2 - 3 * n + 4)
      ≤ (L + 2) * (n * ((n - 1) ^ 2 - 3 * (n - 1) + 4)) := by
  have hxL : 0 ≤ (x - 1) * (L + 3) := mul_nonneg (by linarith) (by linarith)
  have hn5 : 5 ≤ n := by nlinarith
  have hU : 0 ≤ n ^ 2 - 3 * n + 4 := by nlinarith
  have ha : 0 ≤ (n ^ 2 - 3 * n + 4) * ((L + 2) * (n - 2 - x * (L + 3))) :=
    mul_nonneg hU (mul_nonneg (by linarith) (by linarith))
  have hb : 0 ≤ (x - 1) * (n ^ 2 - 3 * n + 4) := mul_nonneg (by linarith) hU
  have hLn : L + 2 ≤ n - 3 := by nlinarith
  have hc : 0 ≤ (n - 3 - (L + 2)) * (n - 4) := mul_nonneg (by linarith) (by linarith)
  nlinarith [ha, hb, hc]

theorem p380_combD (n1 H H' x L : ℕ) (hx : 1 ≤ x) (hn : x * (L + 3) + 2 ≤ n1 + 1)
    (h1 : (L + 2) * H ≤ x * ((L + 4) * (L + 1)) * H')
    (h2 : H' * p380_U n1 ≤ 2 * n1.factorial) :
    H * p380_U (n1 + 1) ≤ 2 * (n1 + 1).factorial := by
  have hn3 : 3 ≤ n1 := by nlinarith
  obtain ⟨q, rfl⟩ : ∃ q, n1 = q + 3 := ⟨n1 - 3, by omega⟩
  rw [p380_U3] at h2
  rw [p380_U4, Nat.factorial_succ]
  have hP : x * ((L + 4) * (L + 1)) * ((q + 3) * (q + 2) + 2)
      ≤ (L + 2) * ((q + 3 + 1) * ((q + 2) * (q + 1) + 2)) := by
    have h := p380_polyD (x : ℤ) (L : ℤ) ((q : ℤ) + 4) (by exact_mod_cast hx) (by positivity)
      (by have : ((x * (L + 3) + 2 : ℕ) : ℤ) ≤ ((q + 3 + 1 : ℕ) : ℤ) := by exact_mod_cast hn
          push_cast at this
          linarith)
    zify
    nlinarith [h]
  have h3 : (L + 2) * (H * ((q + 3) * (q + 2) + 2))
      ≤ (L + 2) * (2 * ((q + 3 + 1) * (q + 3).factorial)) := by
    calc (L + 2) * (H * ((q + 3) * (q + 2) + 2))
        = ((L + 2) * H) * ((q + 3) * (q + 2) + 2) := by ring
      _ ≤ (x * ((L + 4) * (L + 1)) * H') * ((q + 3) * (q + 2) + 2) :=
          Nat.mul_le_mul_right _ h1
      _ = (x * ((L + 4) * (L + 1)) * ((q + 3) * (q + 2) + 2)) * H' := by ring
      _ ≤ ((L + 2) * ((q + 3 + 1) * ((q + 2) * (q + 1) + 2))) * H' :=
          Nat.mul_le_mul_right _ hP
      _ = (L + 2) * ((q + 3 + 1) * (H' * ((q + 2) * (q + 1) + 2))) := by ring
      _ ≤ (L + 2) * ((q + 3 + 1) * (2 * (q + 3).factorial)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
      _ = (L + 2) * (2 * ((q + 3 + 1) * (q + 3).factorial)) := by ring
  exact Nat.le_of_mul_le_mul_left h3 (by omega)

theorem p380_polyR (a k n : ℤ) (ha : 1 ≤ a) (hk : 2 ≤ k) (hn : n = (a + 1) * k)
    (h14 : 14 ≤ n) :
    a * (k + 1) * (n ^ 2 - 3 * n + 4)
      ≤ 2 * (n - 1) * ((n - 2) ^ 2 - 3 * (n - 2) + 4) := by
  have hU : 0 ≤ n ^ 2 - 3 * n + 4 := by nlinarith
  have h0 : 0 ≤ (a + 1) * (k - 2) := mul_nonneg (by linarith) (by linarith)
  have h1 : 2 * (a * (k + 1)) ≤ 3 * n - 6 := by nlinarith
  have h3 : 0 ≤ n ^ 2 - 3 * n + 12 := by nlinarith
  have h4 : 0 ≤ (n - 14) * (n ^ 2 - 3 * n + 12) := mul_nonneg (by linarith) h3
  have h2 : (3 * n - 6) * (n ^ 2 - 3 * n + 4)
      ≤ 4 * (n - 1) * ((n - 2) ^ 2 - 3 * (n - 2) + 4) := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right h1 hU
  nlinarith

theorem p380_U12 (q : ℕ) : p380_U (q + 12) = (q + 11) * (q + 10) + 2 := rfl

theorem p380_U14 (q : ℕ) : p380_U (q + 12 + 1 + 1) = (q + 13) * (q + 12) + 2 := rfl

theorem p380_combR (n2 H H1 H2 a k : ℕ) (h12 : 12 ≤ n2) (ha : 1 ≤ a) (hk : 2 ≤ k)
    (hn : n2 + 1 + 1 = (a + 1) * k) (h1 : H ≤ (a + 1) * k * H1)
    (h2 : 2 * H1 ≤ a * (k + 1) * H2) (h3 : H2 * p380_U n2 ≤ 2 * n2.factorial) :
    H * p380_U (n2 + 1 + 1) ≤ 2 * (n2 + 1 + 1).factorial := by
  obtain ⟨q, rfl⟩ : ∃ q, n2 = q + 12 := ⟨n2 - 12, by omega⟩
  rw [p380_U12] at h3
  rw [p380_U14, Nat.factorial_succ, Nat.factorial_succ]
  have hP : a * (k + 1) * ((q + 13) * (q + 12) + 2)
      ≤ 2 * (q + 13) * ((q + 11) * (q + 10) + 2) := by
    have h := p380_polyR (a : ℤ) (k : ℤ) ((q : ℤ) + 14) (by exact_mod_cast ha)
      (by exact_mod_cast hk)
      (by have : ((q + 12 + 1 + 1 : ℕ) : ℤ) = (((a + 1) * k : ℕ) : ℤ) := by exact_mod_cast hn
          push_cast at this
          linarith)
      (by linarith [show (0 : ℤ) ≤ q from by positivity])
    zify
    nlinarith [h]
  have h4 : 2 * (H * ((q + 13) * (q + 12) + 2))
      ≤ 2 * (2 * ((q + 12 + 1 + 1) * ((q + 12 + 1) * (q + 12).factorial))) := by
    calc 2 * (H * ((q + 13) * (q + 12) + 2))
        ≤ 2 * (((a + 1) * k * H1) * ((q + 13) * (q + 12) + 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
      _ = ((q + 12 + 1 + 1) * ((q + 13) * (q + 12) + 2)) * (2 * H1) := by rw [hn]; ring
      _ ≤ ((q + 12 + 1 + 1) * ((q + 13) * (q + 12) + 2)) * (a * (k + 1) * H2) :=
          Nat.mul_le_mul_left _ h2
      _ = ((q + 12 + 1 + 1) * H2) * (a * (k + 1) * ((q + 13) * (q + 12) + 2)) := by ring
      _ ≤ ((q + 12 + 1 + 1) * H2) * (2 * (q + 13) * ((q + 11) * (q + 10) + 2)) :=
          Nat.mul_le_mul_left _ hP
      _ = (2 * ((q + 12 + 1 + 1) * (q + 12 + 1))) * (H2 * ((q + 11) * (q + 10) + 2)) := by ring
      _ ≤ (2 * ((q + 12 + 1 + 1) * (q + 12 + 1))) * (2 * (q + 12).factorial) :=
          Nat.mul_le_mul_left _ h3
      _ = 2 * (2 * ((q + 12 + 1 + 1) * ((q + 12 + 1) * (q + 12).factorial))) := by ring
  exact Nat.le_of_mul_le_mul_left h4 (by omega)

theorem p380_mul_le_sum (c : ℕ) : ∀ u : List ℕ, (∀ y ∈ u, c ≤ y) → c * u.length ≤ u.sum := by
  intro u
  induction u with
  | nil => intro _; simp
  | cons a u ih =>
    intro h
    have h1 := ih (fun y hy => h y (List.mem_cons_of_mem a hy))
    have h2 := h a List.mem_cons_self
    rw [List.length_cons, List.sum_cons, Nat.mul_succ]
    omega

theorem p380_sum_const (c : ℕ) : ∀ u : List ℕ, (∀ y ∈ u, y = c) → u.sum = c * u.length := by
  intro u
  induction u with
  | nil => intro _; simp
  | cons a u ih =>
    intro h
    have h1 := ih (fun y hy => h y (List.mem_cons_of_mem a hy))
    have h2 := h a List.mem_cons_self
    rw [List.length_cons, List.sum_cons, Nat.mul_succ, h1, h2]
    omega

theorem p380_part_dec (n x : ℕ) (t : List ℕ) (hx : 2 ≤ x)
    (h : OMA.S_mo_123703.IsPart (n + 1) (t ++ [x])) :
    OMA.S_mo_123703.IsPart n (t ++ [x - 1]) := by
  obtain ⟨hpos, hsort, hsum⟩ := h
  rw [List.pairwise_append] at hsort
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rw [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | hy
    · exact hpos y (List.mem_append_left _ hy)
    · omega
  · rw [List.pairwise_append]
    refine ⟨hsort.1, List.pairwise_singleton _ _, ?_⟩
    intro y hy z hz
    rw [List.mem_singleton] at hz
    have h1 : x ≤ y := hsort.2.2 y hy x (List.mem_singleton.mpr rfl)
    show z ≤ y
    omega
  · rw [List.sum_append, List.sum_singleton] at hsum ⊢
    omega

theorem p380_part_drop (n : ℕ) (t : List ℕ)
    (h : OMA.S_mo_123703.IsPart (n + 1) (t ++ [1])) : OMA.S_mo_123703.IsPart n t := by
  obtain ⟨hpos, hsort, hsum⟩ := h
  rw [List.pairwise_append] at hsort
  refine ⟨fun y hy => hpos y (List.mem_append_left _ hy), hsort.1, ?_⟩
  rw [List.sum_append, List.sum_singleton] at hsum
  omega

theorem p380_step (n2 : ℕ) (h12 : 12 ≤ n2) (hA2 : p380_A n2) (hA1 : p380_A (n2 + 1)) :
    p380_A (n2 + 1 + 1) := by
  intro l hl hm hs
  cases l with
  | nil =>
    have := hl.2.2
    rw [List.sum_nil] at this
    omega
  | cons a t =>
  have hpos := hl.1
  have hsort := hl.2.1
  have hsum := hl.2.2
  rw [List.pairwise_cons] at hsort
  rw [List.sum_cons] at hsum
  rw [List.headD_cons] at hm
  rw [List.length_cons] at hs
  have ha1 : 1 ≤ a := hpos a List.mem_cons_self
  have hposT : ∀ y ∈ t, 1 ≤ y := fun y hy => hpos y (List.mem_cons_of_mem a hy)
  have ht : t ≠ [] := by
    rintro rfl
    rw [List.sum_nil] at hsum
    omega
  by_cases hT : (∀ y ∈ t, y < a) ∧ t.length + 1 + 4 ≤ n2 + 1 + 1
  · -- top corner
    obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
    have hle : ∀ y ∈ t, y ≤ m := fun y hy => by
      have := hT.1 y hy
      omega
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil t ht
    have hb1 := hposT b hb
    have hbm := hle b hb
    have hbound := p380_top m t hle
    have hpart : OMA.S_mo_123703.IsPart (n2 + 1) (m :: t) := by
      refine ⟨?_, List.pairwise_cons.mpr ⟨fun y hy => hle y hy, hsort.2⟩, ?_⟩
      · intro y hy
        rw [List.mem_cons] at hy
        rcases hy with hy | hy
        · omega
        · exact hposT y hy
      · rw [List.sum_cons]
        omega
    have hA := hA1 (m :: t) hpart (by rw [List.headD_cons]; omega)
      (by rw [List.length_cons]; omega)
    exact p380_comb1 (n2 + 1) _ _ (m + 1) (by omega) (by omega) hbound hA
  · -- bottom corner
    rcases List.eq_nil_or_concat t with h | ⟨v, x, h⟩
    · exact absurd h ht
    rw [List.concat_eq_append] at h
    subst h
    have hl' : OMA.S_mo_123703.IsPart (n2 + 1 + 1) ((a :: v) ++ [x]) := hl
    have hxa : x ≤ a := hsort.1 x (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have hva : ∀ y ∈ v, y ≤ a := fun y hy => hsort.1 y (List.mem_append_left _ hy)
    have hsv := hsort.2
    rw [List.pairwise_append] at hsv
    have hvx : ∀ y ∈ v, x ≤ y := fun y hy => hsv.2.2 y hy x (List.mem_singleton.mpr rfl)
    have hx1 : 1 ≤ x := hposT x (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    rw [List.sum_append, List.sum_singleton] at hsum
    rw [List.length_append, List.length_singleton] at hs hT
    have hpt : (a :: v).Pairwise (· ≥ ·) := List.pairwise_cons.mpr ⟨hva, hsv.1⟩
    have htx : ∀ y ∈ a :: v, x ≤ y := by
      intro y hy
      rw [List.mem_cons] at hy
      rcases hy with hy | hy
      · omega
      · exact hvx y hy
    have hB := p380_bottom x hx1 (a :: v) hpt htx
    have hdpos := p380_dden_pos x (a :: v)
    have hvlen := p380_len_le_sum v (fun y hy => hposT y (List.mem_append_left _ hy))
    show OMA.S_mo_123703.hookProd ((a :: v) ++ [x]) * p380_U (n2 + 1 + 1)
      ≤ 2 * (n2 + 1 + 1).factorial
    by_cases hx : x = 1
    · -- the last row is a single cell
      subst hx
      rw [p380_H_append_zero (a :: v) hpt, Nat.one_mul] at hB
      have hd := p380_dbound 1 1 (a :: v) (fun y hy => by have := htx y hy; omega)
      rw [Nat.one_mul, List.length_cons] at hd
      have hH : OMA.S_mo_123703.hookProd ((a :: v) ++ [1])
          ≤ (v.length + 1 + 1) * OMA.S_mo_123703.hookProd (a :: v) := by
        refine Nat.le_of_mul_le_mul_right ?_ hdpos
        rw [hB]
        calc OMA.S_mo_123703.hookProd (a :: v) * p380_dnum 1 (a :: v)
            ≤ OMA.S_mo_123703.hookProd (a :: v) * ((v.length + 1 + 1) * p380_dden 1 (a :: v)) :=
              Nat.mul_le_mul_left _ hd
          _ = (v.length + 1 + 1) * OMA.S_mo_123703.hookProd (a :: v) * p380_dden 1 (a :: v) := by
              ring
      have ha4 : a + 4 ≤ n2 + 1 + 1 := by
        by_cases hall : ∀ y ∈ v ++ [1], y < a
        · have : ¬ (v.length + 1 + 1 + 4 ≤ n2 + 1 + 1) := fun h => hT ⟨hall, h⟩
          omega
        · push Not at hall
          obtain ⟨y, hy, hay⟩ := hall
          rw [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | hy
          · have := p380_le_sum v y hy
            omega
          · omega
      have hpart := p380_part_drop (n2 + 1) (a :: v) hl'
      have hA := hA1 (a :: v) hpart (by rw [List.headD_cons]; omega)
        (by rw [List.length_cons]; omega)
      exact p380_comb1 (n2 + 1) _ _ (v.length + 1 + 1) (by omega) (by omega) hH hA
    · have hx2 : 2 ≤ x := by omega
      have h2v := p380_mul_le_sum 2 v (fun y hy => by have := hvx y hy; omega)
      have hk4 : v.length + 1 + 1 + 4 ≤ n2 + 1 + 1 := by omega
      have hex : ∃ y ∈ v ++ [x], a ≤ y := by
        by_contra hne
        push Not at hne
        exact hT ⟨hne, hk4⟩
      obtain ⟨y, hy, hay⟩ := hex
      rw [List.mem_append, List.mem_singleton] at hy
      by_cases hxa' : x < a
      · -- two rows of length a above a shorter last row
        have hyv : y ∈ v := by
          rcases hy with hy | hy
          · exact hy
          · omega
        cases v with
        | nil => exact absurd hyv List.not_mem_nil
        | cons c w =>
          have hca : c = a := by
            have h1 := hva c List.mem_cons_self
            have h2 : y ≤ c := by
              rw [List.mem_cons] at hyv
              rcases hyv with hyv | hyv
              · omega
              · exact (List.pairwise_cons.mp hsv.1).1 y hyv
            omega
          subst hca
          have hwx : ∀ y ∈ w, x ≤ y := fun y hy => hvx y (List.mem_cons_of_mem _ hy)
          have hd := p380_dbound2 x c c w (by omega) (by omega) hwx
          have hH : (w.length + 2) * OMA.S_mo_123703.hookProd ((c :: c :: w) ++ [x])
              ≤ x * ((w.length + 4) * (w.length + 1))
                * OMA.S_mo_123703.hookProd ((c :: c :: w) ++ [x - 1]) := by
            refine Nat.le_of_mul_le_mul_right ?_ hdpos
            calc (w.length + 2) * OMA.S_mo_123703.hookProd ((c :: c :: w) ++ [x])
                  * p380_dden x (c :: c :: w)
                = (w.length + 2) * (OMA.S_mo_123703.hookProd ((c :: c :: w) ++ [x])
                  * p380_dden x (c :: c :: w)) := by ring
              _ = x * OMA.S_mo_123703.hookProd ((c :: c :: w) ++ [x - 1])
                  * ((w.length + 2) * p380_dnum x (c :: c :: w)) := by rw [hB]; ring
              _ ≤ x * OMA.S_mo_123703.hookProd ((c :: c :: w) ++ [x - 1])
                  * ((w.length + 4) * (w.length + 1) * p380_dden x (c :: c :: w)) :=
                  Nat.mul_le_mul_left _ hd
              _ = x * ((w.length + 4) * (w.length + 1))
                  * OMA.S_mo_123703.hookProd ((c :: c :: w) ++ [x - 1])
                  * p380_dden x (c :: c :: w) := by ring
          have hxw := p380_mul_le_sum x w hwx
          rw [List.sum_cons] at hsum
          rw [List.length_cons] at hk4
          have hpart := p380_part_dec (n2 + 1) x (c :: c :: w) hx2 hl'
          have hA := hA1 ((c :: c :: w) ++ [x - 1]) hpart
            (by rw [List.cons_append, List.headD_cons]; omega)
            (by rw [List.length_append, List.length_singleton, List.length_cons,
                  List.length_cons]; omega)
          have hn : x * (w.length + 3) + 2 ≤ n2 + 1 + 1 := by
            have : x * (w.length + 3) = x * w.length + 3 * x := by ring
            omega
          exact p380_combD (n2 + 1) _ _ x w.length hx1 hn hH hA
      · -- rectangle
        have hxa2 : x = a := by omega
        subst hxa2
        obtain ⟨a', rfl⟩ : ∃ a', x = a' + 1 := ⟨x - 1, by omega⟩
        have hveq : ∀ y ∈ v, y = a' + 1 := fun y hy => by
          have h1 := hva y hy
          have h2 := hvx y hy
          omega
        have hvsum := p380_sum_const (a' + 1) v hveq
        -- first corner
        have hd1 := p380_dbound (a' + 1) 1 ((a' + 1) :: v) (fun y hy => by have := htx y hy; omega)
        rw [Nat.one_mul, List.length_cons] at hd1
        rw [Nat.add_sub_cancel] at hB
        have hH1 : OMA.S_mo_123703.hookProd (((a' + 1) :: v) ++ [a' + 1])
            ≤ (a' + 1) * (v.length + 1 + 1)
              * OMA.S_mo_123703.hookProd (((a' + 1) :: v) ++ [a']) := by
          refine Nat.le_of_mul_le_mul_right ?_ hdpos
          rw [hB]
          calc (a' + 1) * OMA.S_mo_123703.hookProd (((a' + 1) :: v) ++ [a'])
                * p380_dnum (a' + 1) ((a' + 1) :: v)
              ≤ (a' + 1) * OMA.S_mo_123703.hookProd (((a' + 1) :: v) ++ [a'])
                * ((v.length + 1 + 1) * p380_dden (a' + 1) ((a' + 1) :: v)) :=
                Nat.mul_le_mul_left _ hd1
            _ = (a' + 1) * (v.length + 1 + 1)
                * OMA.S_mo_123703.hookProd (((a' + 1) :: v) ++ [a'])
                * p380_dden (a' + 1) ((a' + 1) :: v) := by ring
        -- second corner
        have ha'1 : 1 ≤ a' := by omega
        have htx2 : ∀ y ∈ (a' + 1) :: v, a' ≤ y := fun y hy => by have := htx y hy; omega
        have hB2 := p380_bottom a' ha'1 ((a' + 1) :: v) hpt htx2
        have hd2 := p380_dbound a' 2 ((a' + 1) :: v) (fun y hy => by have := htx y hy; omega)
        rw [List.length_cons] at hd2
        have hdpos2 := p380_dden_pos a' ((a' + 1) :: v)
        have hH2 : 2 * OMA.S_mo_123703.hookProd (((a' + 1) :: v) ++ [a'])
            ≤ a' * (v.length + 1 + 1 + 1)
              * OMA.S_mo_123703.hookProd (((a' + 1) :: v) ++ [a' - 1]) := by
          refine Nat.le_of_mul_le_mul_right ?_ hdpos2
          calc 2 * OMA.S_mo_123703.hookProd (((a' + 1) :: v) ++ [a']) * p380_dden a' ((a' + 1) :: v)
              = 2 * (OMA.S_mo_123703.hookProd (((a' + 1) :: v) ++ [a'])
                * p380_dden a' ((a' + 1) :: v)) := by ring
            _ = a' * OMA.S_mo_123703.hookProd (((a' + 1) :: v) ++ [a' - 1])
                * (2 * p380_dnum a' ((a' + 1) :: v)) := by rw [hB2]; ring
            _ ≤ a' * OMA.S_mo_123703.hookProd (((a' + 1) :: v) ++ [a' - 1])
                * ((v.length + 1 + 2) * p380_dden a' ((a' + 1) :: v)) :=
                Nat.mul_le_mul_left _ hd2
            _ = a' * (v.length + 1 + 1 + 1)
                * OMA.S_mo_123703.hookProd (((a' + 1) :: v) ++ [a' - 1])
                * p380_dden a' ((a' + 1) :: v) := by ring
        have hn : n2 + 1 + 1 = (a' + 1) * (v.length + 1 + 1) := by
          have : (a' + 1) * (v.length + 1 + 1) = (a' + 1) * v.length + (a' + 1) + (a' + 1) := by
            ring
          omega
        have hpart1 : OMA.S_mo_123703.IsPart (n2 + 1) (((a' + 1) :: v) ++ [a']) := by
          have := p380_part_dec (n2 + 1) (a' + 1) ((a' + 1) :: v) (by omega) hl'
          rw [Nat.add_sub_cancel] at this
          exact this
        have hA : OMA.S_mo_123703.hookProd (((a' + 1) :: v) ++ [a' - 1]) * p380_U n2
            ≤ 2 * n2.factorial := by
          by_cases ha2 : a' = 1
          · subst ha2
            have hpart2 := p380_part_drop n2 ((1 + 1) :: v) hpart1
            have := hA2 ((1 + 1) :: v) hpart2 (by rw [List.headD_cons]; omega)
              (by rw [List.length_cons]; omega)
            rw [Nat.sub_self, p380_H_append_zero ((1 + 1) :: v) hpt]
            exact this
          · have hpart2 := p380_part_dec n2 a' ((a' + 1) :: v) (by omega) hpart1
            exact hA2 _ hpart2 (by rw [List.cons_append, List.headD_cons]; omega)
              (by rw [List.length_append, List.length_singleton, List.length_cons]; omega)
        exact p380_combR n2 _ _ _ a' (v.length + 1 + 1) h12 ha'1 (by omega) hn hH1 hH2 hA

theorem p380_A_all : ∀ n : ℕ, 9 ≤ n → p380_A n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : n ≤ 13
    · exact p380_A_base n hn h
    · obtain ⟨n2, rfl⟩ : ∃ n2, n = n2 + 1 + 1 := ⟨n - 2, by omega⟩
      exact p380_step n2 (by omega) (ih n2 (by omega) (by omega))
        (ih (n2 + 1) (by omega) (by omega))

/-! ### K7: assembly -/

theorem p380_main (n : ℕ) (hn : 9 ≤ n) (l : List ℕ) (hl : OMA.S_mo_123703.IsPart n l) :
    (OMA.S_mo_123703.dim l = (n - 1).choose 2 - 1 ↔
        (l = [n - 2, 2] ∨ l = [2, 2] ++ List.replicate (n - 4) 1)) ∧
      (OMA.S_mo_123703.dim l = (n - 1).choose 2 ↔
        (l = [n - 2, 1, 1] ∨ l = [3] ++ List.replicate (n - 3) 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  show (OMA.S_mo_123703.dim l = (m + 3).choose 2 - 1 ↔
        (l = [m + 2, 2] ∨ l = 2 :: 2 :: List.replicate m 1)) ∧
      (OMA.S_mo_123703.dim l = (m + 3).choose 2 ↔
        (l = [m + 2, 1, 1] ∨ l = 3 :: List.replicate (m + 1) 1))
  have hc := p380_choose m
  have hm5 : 5 ≤ m := by omega
  have hc7 : 7 * (m + 3) ≤ (m + 3).choose 2 * 2 := by
    rw [hc]
    nlinarith
  have hback1 : (l = [m + 2, 2] ∨ l = 2 :: 2 :: List.replicate m 1) →
      OMA.S_mo_123703.dim l = (m + 3).choose 2 - 1 := by
    rintro (rfl | rfl)
    · exact p380_dim_n2 m
    · exact p380_dim_221 m
  have hback2 : (l = [m + 2, 1, 1] ∨ l = 3 :: List.replicate (m + 1) 1) →
      OMA.S_mo_123703.dim l = (m + 3).choose 2 := by
    rintro (rfl | rfl)
    · exact p380_dim_n11 m
    · exact p380_dim_31 m
  have key : (m + 3).choose 2 + 1 ≤ OMA.S_mo_123703.dim l ∨ OMA.S_mo_123703.dim l = 1 ∨
      OMA.S_mo_123703.dim l = m + 3 ∨ l = [m + 2, 2] ∨ l = 2 :: 2 :: List.replicate m 1 ∨
      l = [m + 2, 1, 1] ∨ l = 3 :: List.replicate (m + 1) 1 := by
    by_cases hns : l.headD 0 + 3 ≤ m + 4 ∧ l.length + 3 ≤ m + 4
    · left
      have hA := p380_A_all (m + 4) hn l hl hns.1 hns.2
      have hpos := p380_H_pos l hl.2.1
      have hU : p380_U (m + 4) = (m + 3) * (m + 2) + 2 := rfl
      unfold OMA.S_mo_123703.dim
      rw [hl.2.2, Nat.le_div_iff_mul_le hpos]
      rw [hU, ← hc] at hA
      nlinarith [hA]
    · have hcl : l = [m + 4] ∨ l = [m + 3, 1] ∨ l = [m + 2, 2] ∨ l = [m + 2, 1, 1] ∨
          l = List.replicate (m + 4) 1 ∨ l = 2 :: List.replicate (m + 2) 1 ∨
          l = 2 :: 2 :: List.replicate m 1 ∨ l = 3 :: List.replicate (m + 1) 1 :=
        p380_classify (m + 4) hn l hl hns
      rcases hcl with h | h | h | h | h | h | h | h
      · right; left; rw [h]; exact p380_dim_row m
      · right; right; left; rw [h]; exact p380_dim_n1 m
      · right; right; right; left; exact h
      · right; right; right; right; right; left; exact h
      · right; left; rw [h]; exact p380_dim_col m
      · right; right; left; rw [h]; exact p380_dim_21 m
      · right; right; right; right; left; exact h
      · right; right; right; right; right; right; exact h
  generalize (m + 3).choose 2 = c at hc hc7 hback1 hback2 key ⊢
  constructor
  · refine ⟨fun hd => ?_, hback1⟩
    rcases key with h | h | h | h | h | h | h
    · omega
    · omega
    · omega
    · exact Or.inl h
    · exact Or.inr h
    · have := hback2 (Or.inl h)
      omega
    · have := hback2 (Or.inr h)
      omega
  · refine ⟨fun hd => ?_, hback2⟩
    rcases key with h | h | h | h | h | h | h
    · omega
    · omega
    · omega
    · have := hback1 (Or.inl h)
      omega
    · have := hback1 (Or.inr h)
      omega
    · exact Or.inl h
    · exact Or.inr h

end Mo123703Corrected

open OMA.S_mo_123703 Mo123703Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_123703.main := by
  intro n hn l hl
  exact p380_main n hn l hl
