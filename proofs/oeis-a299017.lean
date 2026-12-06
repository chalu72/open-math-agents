import OMAStatements.S_oeis_a299017

import Mathlib

/-!
# OEIS A299017: triangular values of A264041, recurrence from n > 6

An odd-line counting bound and a two-row extension of packings determine the even-size maxima exactly.
-/

namespace A299017Corrected
open OMA.S_oeis_a299017 PowerSeries

/-- Column of the endpoint of a diagonal on its upper grid line. -/
def p15u (j : ℕ) (b : Bool) : ℕ := if b then j else j + 1

/-- Column of the endpoint of a diagonal on its lower grid line. -/
def p15l (j : ℕ) (b : Bool) : ℕ := if b then j + 1 else j

/-- Two diagonals (row, column, direction) lie in different cells and share no endpoint. -/
def p15ok (i j : ℕ) (b : Bool) (i' j' : ℕ) (b' : Bool) : Prop :=
  (i ≠ i' ∨ j ≠ j') ∧ (i = i' → p15u j b ≠ p15u j' b') ∧ (i = i' → p15l j b ≠ p15l j' b') ∧
    (i + 1 = i' → p15l j b ≠ p15u j' b') ∧ (i = i' + 1 → p15u j b ≠ p15l j' b')

instance p15okDec (i j : ℕ) (b : Bool) (i' j' : ℕ) (b' : Bool) : Decidable (p15ok i j b i' j' b') := by
  unfold p15ok; infer_instance

lemma p15_pair {n : ℕ} (d e : Diagonal n) :
    ((d.1, d.2.1) ≠ (e.1, e.2.1) ∧ Disjoint (endpoints d) (endpoints e)) ↔
      p15ok d.1.val d.2.1.val d.2.2 e.1.val e.2.1.val e.2.2 := by
  obtain ⟨i, j, b⟩ := d
  obtain ⟨i', j', b'⟩ := e
  cases b <;> cases b' <;>
    simp [endpoints, p15ok, p15u, p15l, Fin.ext_iff, Prod.ext_iff] <;> omega

lemma p15_pk {n : ℕ} (s : Finset (Diagonal n)) :
    packing s ↔ ∀ d ∈ s, ∀ e ∈ s, d ≠ e → p15ok d.1.val d.2.1.val d.2.2 e.1.val e.2.1.val e.2.2 := by
  unfold packing
  constructor
  · intro h d hd e he hne
    exact (p15_pair d e).1 (h d hd e he hne)
  · intro h d hd e he hne
    exact (p15_pair d e).2 (h d hd e he hne)

lemma p15_le {n B : ℕ} (h : ∀ s : Finset (Diagonal n), packing s → s.card ≤ B) : maxDiagonals n ≤ B := by
  classical
  unfold maxDiagonals
  apply Finset.sup_le
  intro s hs
  exact h s (Finset.mem_filter.mp hs).2

lemma p15_ge {n : ℕ} (s : Finset (Diagonal n)) (h : packing s) : s.card ≤ maxDiagonals n := by
  classical
  unfold maxDiagonals
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), h⟩)

lemma p15_ex (n : ℕ) : ∃ s : Finset (Diagonal n), packing s ∧ s.card = maxDiagonals n := by
  classical
  unfold maxDiagonals
  have hne : ((Finset.univ : Finset (Diagonal n)).powerset.filter packing).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by intro d hd; simp at hd⟩⟩
  obtain ⟨s, hs, he⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨s, (Finset.mem_filter.mp hs).2, he.symm⟩

/-- Upper bound: every diagonal owns a grid point on an odd grid line. -/
lemma p15_ub {n : ℕ} (s : Finset (Diagonal n)) (h : packing s) : s.card ≤ (n + 1) / 2 * (n + 1) := by
  rw [p15_pk] at h
  have key : s.card ≤ (Finset.range ((n + 1) / 2) ×ˢ Finset.range (n + 1)).card := by
    apply Finset.card_le_card_of_injOn
      (fun d : Diagonal n => (d.1.val / 2, if d.1.val % 2 = 0 then p15l d.2.1.val d.2.2 else p15u d.2.1.val d.2.2))
    · intro d _
      obtain ⟨i, j, b⟩ := d
      have hi := i.isLt
      have hj := j.isLt
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      refine ⟨by omega, ?_⟩
      cases b <;> simp only [p15l, p15u] <;> split_ifs <;> simp
    · intro d hd e he hde
      by_contra hne
      have hok := h d hd e he hne
      obtain ⟨i, j, b⟩ := d
      obtain ⟨i', j', b'⟩ := e
      simp only [Prod.mk.injEq] at hde
      obtain ⟨h1, h2⟩ := hde
      unfold p15ok at hok
      obtain ⟨_, k1, k2, k3, k4⟩ := hok
      simp only at h1 h2 k1 k2 k3 k4
      split_ifs at h2 with q1 q2 q2
      · exact k2 (by omega) h2
      · exact k3 (by omega) h2
      · exact k4 (by omega) h2
      · exact k1 (by omega) h2
  simpa using key

lemma p15_cells {n : ℕ} (s : Finset (Diagonal n)) (h : packing s) : s.card ≤ n * n := by
  have key : s.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := by
    apply Finset.card_le_card_of_injOn (fun d : Diagonal n => (d.1, d.2.1))
    · intro d _
      simp
    · intro d hd e he hde
      by_contra hne
      exact (h d hd e he hne).1 hde
  simpa using key

/-- 0/1 indicator of membership. -/
def p15x {n : ℕ} (s : Finset (Diagonal n)) (d : Diagonal n) : ℕ := if d ∈ s then 1 else 0

lemma p15_x2 {n : ℕ} (s : Finset (Diagonal n))
    (h : ∀ d ∈ s, ∀ e ∈ s, d ≠ e → p15ok d.1.val d.2.1.val d.2.2 e.1.val e.2.1.val e.2.2)
    (a b : Diagonal n) (hne : a ≠ b) (hc : ¬ p15ok a.1.val a.2.1.val a.2.2 b.1.val b.2.1.val b.2.2) :
    p15x s a + p15x s b ≤ 1 := by
  unfold p15x
  by_cases ha : a ∈ s
  · by_cases hb : b ∈ s
    · exact absurd (h a ha b hb hne) hc
    · rw [if_pos ha, if_neg hb]
  · rw [if_neg ha]
    split_ifs <;> omega

lemma p15_card {n : ℕ} (s : Finset (Diagonal n)) : s.card = ∑ d : Diagonal n, p15x s d := by
  unfold p15x
  rw [Finset.sum_boole]
  simp

lemma p15_card3 (s : Finset (Diagonal 3)) : s.card =
      p15x s ((0 : Fin 3), (0 : Fin 3), true) +
      p15x s ((0 : Fin 3), (0 : Fin 3), false) +
      p15x s ((0 : Fin 3), (1 : Fin 3), true) +
      p15x s ((0 : Fin 3), (1 : Fin 3), false) +
      p15x s ((0 : Fin 3), (2 : Fin 3), true) +
      p15x s ((0 : Fin 3), (2 : Fin 3), false) +
      p15x s ((1 : Fin 3), (0 : Fin 3), true) +
      p15x s ((1 : Fin 3), (0 : Fin 3), false) +
      p15x s ((1 : Fin 3), (1 : Fin 3), true) +
      p15x s ((1 : Fin 3), (1 : Fin 3), false) +
      p15x s ((1 : Fin 3), (2 : Fin 3), true) +
      p15x s ((1 : Fin 3), (2 : Fin 3), false) +
      p15x s ((2 : Fin 3), (0 : Fin 3), true) +
      p15x s ((2 : Fin 3), (0 : Fin 3), false) +
      p15x s ((2 : Fin 3), (1 : Fin 3), true) +
      p15x s ((2 : Fin 3), (1 : Fin 3), false) +
      p15x s ((2 : Fin 3), (2 : Fin 3), true) +
      p15x s ((2 : Fin 3), (2 : Fin 3), false) := by
  rw [p15_card]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  ring

/-- Linear-arithmetic core of the 3 x 3 bound: 18 indicators, clique inequalities at the grid points and cells. -/
lemma p15_three_arith (t00 f00 t01 f01 t02 f02 t10 f10 t11 f11 t12 f12 t20 f20 t21 f21 t22 f22 : ℕ)
    (c0 : f00 + t01 ≤ 1)
    (c1 : f01 + t02 ≤ 1)
    (c2 : f00 + t10 ≤ 1)
    (c3 : t00 + f01 + f10 + t11 ≤ 1)
    (c4 : t01 + f02 + f11 + t12 ≤ 1)
    (c5 : t02 + f12 ≤ 1)
    (c6 : f10 + t20 ≤ 1)
    (c7 : t10 + f11 + f20 + t21 ≤ 1)
    (c8 : t11 + f12 + f21 + t22 ≤ 1)
    (c9 : t12 + f22 ≤ 1)
    (c10 : t20 + f21 ≤ 1)
    (c11 : t21 + f22 ≤ 1)
    (c12 : t00 + f00 ≤ 1)
    (c13 : t01 + f01 ≤ 1)
    (c14 : t02 + f02 ≤ 1)
    (c15 : t10 + f10 ≤ 1)
    (c16 : t11 + f11 ≤ 1)
    (c17 : t12 + f12 ≤ 1)
    (c18 : t20 + f20 ≤ 1)
    (c19 : t21 + f21 ≤ 1)
    (c20 : t22 + f22 ≤ 1)
    (hs : 7 ≤ t00 + f00 + t01 + f01 + t02 + f02 + t10 + f10 + t11 + f11 + t12 + f12 + t20 + f20 + t21 + f21 + t22 + f22) : False := by
  by_cases hE : 4 ≤ t00 + f01 + t02 + f10 + t11 + f12 + t20 + f21 + t22
  · omega
  · by_cases hO : 4 ≤ f00 + t01 + f02 + t10 + f11 + t12 + f20 + t21 + f22
    · omega
    · omega

lemma p15_three (s : Finset (Diagonal 3)) (h : packing s) : s.card ≤ 6 := by
  rw [p15_pk] at h
  by_contra hcon
  have hc := p15_card3 s
  have c0 : p15x s ((0 : Fin 3), (0 : Fin 3), false) + p15x s ((0 : Fin 3), (1 : Fin 3), true) ≤ 1 := by
    have q0 := p15_x2 s h ((0 : Fin 3), (0 : Fin 3), false) ((0 : Fin 3), (1 : Fin 3), true) (by decide) (by decide)
    omega
  have c1 : p15x s ((0 : Fin 3), (1 : Fin 3), false) + p15x s ((0 : Fin 3), (2 : Fin 3), true) ≤ 1 := by
    have q0 := p15_x2 s h ((0 : Fin 3), (1 : Fin 3), false) ((0 : Fin 3), (2 : Fin 3), true) (by decide) (by decide)
    omega
  have c2 : p15x s ((0 : Fin 3), (0 : Fin 3), false) + p15x s ((1 : Fin 3), (0 : Fin 3), true) ≤ 1 := by
    have q0 := p15_x2 s h ((0 : Fin 3), (0 : Fin 3), false) ((1 : Fin 3), (0 : Fin 3), true) (by decide) (by decide)
    omega
  have c3 : p15x s ((0 : Fin 3), (0 : Fin 3), true) + p15x s ((0 : Fin 3), (1 : Fin 3), false) + p15x s ((1 : Fin 3), (0 : Fin 3), false) + p15x s ((1 : Fin 3), (1 : Fin 3), true) ≤ 1 := by
    have q0 := p15_x2 s h ((0 : Fin 3), (0 : Fin 3), true) ((0 : Fin 3), (1 : Fin 3), false) (by decide) (by decide)
    have q1 := p15_x2 s h ((0 : Fin 3), (0 : Fin 3), true) ((1 : Fin 3), (0 : Fin 3), false) (by decide) (by decide)
    have q2 := p15_x2 s h ((0 : Fin 3), (0 : Fin 3), true) ((1 : Fin 3), (1 : Fin 3), true) (by decide) (by decide)
    have q3 := p15_x2 s h ((0 : Fin 3), (1 : Fin 3), false) ((1 : Fin 3), (0 : Fin 3), false) (by decide) (by decide)
    have q4 := p15_x2 s h ((0 : Fin 3), (1 : Fin 3), false) ((1 : Fin 3), (1 : Fin 3), true) (by decide) (by decide)
    have q5 := p15_x2 s h ((1 : Fin 3), (0 : Fin 3), false) ((1 : Fin 3), (1 : Fin 3), true) (by decide) (by decide)
    omega
  have c4 : p15x s ((0 : Fin 3), (1 : Fin 3), true) + p15x s ((0 : Fin 3), (2 : Fin 3), false) + p15x s ((1 : Fin 3), (1 : Fin 3), false) + p15x s ((1 : Fin 3), (2 : Fin 3), true) ≤ 1 := by
    have q0 := p15_x2 s h ((0 : Fin 3), (1 : Fin 3), true) ((0 : Fin 3), (2 : Fin 3), false) (by decide) (by decide)
    have q1 := p15_x2 s h ((0 : Fin 3), (1 : Fin 3), true) ((1 : Fin 3), (1 : Fin 3), false) (by decide) (by decide)
    have q2 := p15_x2 s h ((0 : Fin 3), (1 : Fin 3), true) ((1 : Fin 3), (2 : Fin 3), true) (by decide) (by decide)
    have q3 := p15_x2 s h ((0 : Fin 3), (2 : Fin 3), false) ((1 : Fin 3), (1 : Fin 3), false) (by decide) (by decide)
    have q4 := p15_x2 s h ((0 : Fin 3), (2 : Fin 3), false) ((1 : Fin 3), (2 : Fin 3), true) (by decide) (by decide)
    have q5 := p15_x2 s h ((1 : Fin 3), (1 : Fin 3), false) ((1 : Fin 3), (2 : Fin 3), true) (by decide) (by decide)
    omega
  have c5 : p15x s ((0 : Fin 3), (2 : Fin 3), true) + p15x s ((1 : Fin 3), (2 : Fin 3), false) ≤ 1 := by
    have q0 := p15_x2 s h ((0 : Fin 3), (2 : Fin 3), true) ((1 : Fin 3), (2 : Fin 3), false) (by decide) (by decide)
    omega
  have c6 : p15x s ((1 : Fin 3), (0 : Fin 3), false) + p15x s ((2 : Fin 3), (0 : Fin 3), true) ≤ 1 := by
    have q0 := p15_x2 s h ((1 : Fin 3), (0 : Fin 3), false) ((2 : Fin 3), (0 : Fin 3), true) (by decide) (by decide)
    omega
  have c7 : p15x s ((1 : Fin 3), (0 : Fin 3), true) + p15x s ((1 : Fin 3), (1 : Fin 3), false) + p15x s ((2 : Fin 3), (0 : Fin 3), false) + p15x s ((2 : Fin 3), (1 : Fin 3), true) ≤ 1 := by
    have q0 := p15_x2 s h ((1 : Fin 3), (0 : Fin 3), true) ((1 : Fin 3), (1 : Fin 3), false) (by decide) (by decide)
    have q1 := p15_x2 s h ((1 : Fin 3), (0 : Fin 3), true) ((2 : Fin 3), (0 : Fin 3), false) (by decide) (by decide)
    have q2 := p15_x2 s h ((1 : Fin 3), (0 : Fin 3), true) ((2 : Fin 3), (1 : Fin 3), true) (by decide) (by decide)
    have q3 := p15_x2 s h ((1 : Fin 3), (1 : Fin 3), false) ((2 : Fin 3), (0 : Fin 3), false) (by decide) (by decide)
    have q4 := p15_x2 s h ((1 : Fin 3), (1 : Fin 3), false) ((2 : Fin 3), (1 : Fin 3), true) (by decide) (by decide)
    have q5 := p15_x2 s h ((2 : Fin 3), (0 : Fin 3), false) ((2 : Fin 3), (1 : Fin 3), true) (by decide) (by decide)
    omega
  have c8 : p15x s ((1 : Fin 3), (1 : Fin 3), true) + p15x s ((1 : Fin 3), (2 : Fin 3), false) + p15x s ((2 : Fin 3), (1 : Fin 3), false) + p15x s ((2 : Fin 3), (2 : Fin 3), true) ≤ 1 := by
    have q0 := p15_x2 s h ((1 : Fin 3), (1 : Fin 3), true) ((1 : Fin 3), (2 : Fin 3), false) (by decide) (by decide)
    have q1 := p15_x2 s h ((1 : Fin 3), (1 : Fin 3), true) ((2 : Fin 3), (1 : Fin 3), false) (by decide) (by decide)
    have q2 := p15_x2 s h ((1 : Fin 3), (1 : Fin 3), true) ((2 : Fin 3), (2 : Fin 3), true) (by decide) (by decide)
    have q3 := p15_x2 s h ((1 : Fin 3), (2 : Fin 3), false) ((2 : Fin 3), (1 : Fin 3), false) (by decide) (by decide)
    have q4 := p15_x2 s h ((1 : Fin 3), (2 : Fin 3), false) ((2 : Fin 3), (2 : Fin 3), true) (by decide) (by decide)
    have q5 := p15_x2 s h ((2 : Fin 3), (1 : Fin 3), false) ((2 : Fin 3), (2 : Fin 3), true) (by decide) (by decide)
    omega
  have c9 : p15x s ((1 : Fin 3), (2 : Fin 3), true) + p15x s ((2 : Fin 3), (2 : Fin 3), false) ≤ 1 := by
    have q0 := p15_x2 s h ((1 : Fin 3), (2 : Fin 3), true) ((2 : Fin 3), (2 : Fin 3), false) (by decide) (by decide)
    omega
  have c10 : p15x s ((2 : Fin 3), (0 : Fin 3), true) + p15x s ((2 : Fin 3), (1 : Fin 3), false) ≤ 1 := by
    have q0 := p15_x2 s h ((2 : Fin 3), (0 : Fin 3), true) ((2 : Fin 3), (1 : Fin 3), false) (by decide) (by decide)
    omega
  have c11 : p15x s ((2 : Fin 3), (1 : Fin 3), true) + p15x s ((2 : Fin 3), (2 : Fin 3), false) ≤ 1 := by
    have q0 := p15_x2 s h ((2 : Fin 3), (1 : Fin 3), true) ((2 : Fin 3), (2 : Fin 3), false) (by decide) (by decide)
    omega
  have c12 : p15x s ((0 : Fin 3), (0 : Fin 3), true) + p15x s ((0 : Fin 3), (0 : Fin 3), false) ≤ 1 := by
    have q0 := p15_x2 s h ((0 : Fin 3), (0 : Fin 3), true) ((0 : Fin 3), (0 : Fin 3), false) (by decide) (by decide)
    omega
  have c13 : p15x s ((0 : Fin 3), (1 : Fin 3), true) + p15x s ((0 : Fin 3), (1 : Fin 3), false) ≤ 1 := by
    have q0 := p15_x2 s h ((0 : Fin 3), (1 : Fin 3), true) ((0 : Fin 3), (1 : Fin 3), false) (by decide) (by decide)
    omega
  have c14 : p15x s ((0 : Fin 3), (2 : Fin 3), true) + p15x s ((0 : Fin 3), (2 : Fin 3), false) ≤ 1 := by
    have q0 := p15_x2 s h ((0 : Fin 3), (2 : Fin 3), true) ((0 : Fin 3), (2 : Fin 3), false) (by decide) (by decide)
    omega
  have c15 : p15x s ((1 : Fin 3), (0 : Fin 3), true) + p15x s ((1 : Fin 3), (0 : Fin 3), false) ≤ 1 := by
    have q0 := p15_x2 s h ((1 : Fin 3), (0 : Fin 3), true) ((1 : Fin 3), (0 : Fin 3), false) (by decide) (by decide)
    omega
  have c16 : p15x s ((1 : Fin 3), (1 : Fin 3), true) + p15x s ((1 : Fin 3), (1 : Fin 3), false) ≤ 1 := by
    have q0 := p15_x2 s h ((1 : Fin 3), (1 : Fin 3), true) ((1 : Fin 3), (1 : Fin 3), false) (by decide) (by decide)
    omega
  have c17 : p15x s ((1 : Fin 3), (2 : Fin 3), true) + p15x s ((1 : Fin 3), (2 : Fin 3), false) ≤ 1 := by
    have q0 := p15_x2 s h ((1 : Fin 3), (2 : Fin 3), true) ((1 : Fin 3), (2 : Fin 3), false) (by decide) (by decide)
    omega
  have c18 : p15x s ((2 : Fin 3), (0 : Fin 3), true) + p15x s ((2 : Fin 3), (0 : Fin 3), false) ≤ 1 := by
    have q0 := p15_x2 s h ((2 : Fin 3), (0 : Fin 3), true) ((2 : Fin 3), (0 : Fin 3), false) (by decide) (by decide)
    omega
  have c19 : p15x s ((2 : Fin 3), (1 : Fin 3), true) + p15x s ((2 : Fin 3), (1 : Fin 3), false) ≤ 1 := by
    have q0 := p15_x2 s h ((2 : Fin 3), (1 : Fin 3), true) ((2 : Fin 3), (1 : Fin 3), false) (by decide) (by decide)
    omega
  have c20 : p15x s ((2 : Fin 3), (2 : Fin 3), true) + p15x s ((2 : Fin 3), (2 : Fin 3), false) ≤ 1 := by
    have q0 := p15_x2 s h ((2 : Fin 3), (2 : Fin 3), true) ((2 : Fin 3), (2 : Fin 3), false) (by decide) (by decide)
    omega
  exact p15_three_arith (p15x s ((0 : Fin 3), (0 : Fin 3), true)) (p15x s ((0 : Fin 3), (0 : Fin 3), false)) (p15x s ((0 : Fin 3), (1 : Fin 3), true)) (p15x s ((0 : Fin 3), (1 : Fin 3), false)) (p15x s ((0 : Fin 3), (2 : Fin 3), true)) (p15x s ((0 : Fin 3), (2 : Fin 3), false)) (p15x s ((1 : Fin 3), (0 : Fin 3), true)) (p15x s ((1 : Fin 3), (0 : Fin 3), false)) (p15x s ((1 : Fin 3), (1 : Fin 3), true)) (p15x s ((1 : Fin 3), (1 : Fin 3), false)) (p15x s ((1 : Fin 3), (2 : Fin 3), true)) (p15x s ((1 : Fin 3), (2 : Fin 3), false)) (p15x s ((2 : Fin 3), (0 : Fin 3), true)) (p15x s ((2 : Fin 3), (0 : Fin 3), false)) (p15x s ((2 : Fin 3), (1 : Fin 3), true)) (p15x s ((2 : Fin 3), (1 : Fin 3), false)) (p15x s ((2 : Fin 3), (2 : Fin 3), true)) (p15x s ((2 : Fin 3), (2 : Fin 3), false))
    c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 (by omega)

def p15s5 : Finset (Diagonal 5) :=
  {((0 : Fin 5), (0 : Fin 5), false),
   ((0 : Fin 5), (1 : Fin 5), false),
   ((0 : Fin 5), (2 : Fin 5), false),
   ((0 : Fin 5), (4 : Fin 5), true),
   ((1 : Fin 5), (2 : Fin 5), false),
   ((1 : Fin 5), (4 : Fin 5), true),
   ((2 : Fin 5), (0 : Fin 5), true),
   ((2 : Fin 5), (1 : Fin 5), true),
   ((2 : Fin 5), (3 : Fin 5), true),
   ((2 : Fin 5), (4 : Fin 5), true),
   ((3 : Fin 5), (0 : Fin 5), true),
   ((3 : Fin 5), (2 : Fin 5), false),
   ((4 : Fin 5), (0 : Fin 5), true),
   ((4 : Fin 5), (2 : Fin 5), false),
   ((4 : Fin 5), (3 : Fin 5), false),
   ((4 : Fin 5), (4 : Fin 5), false)}

lemma p15_five : 16 ≤ maxDiagonals 5 := by
  have h : packing p15s5 := by
    rw [p15_pk]
    unfold p15s5
    decide
  have c : p15s5.card = 16 := by decide
  have := p15_ge _ h
  omega

/-- Shift a packing of the n x n grid by (2, 2) and add the top row and the left column of main diagonals. -/
def p15F (n : ℕ) : Diagonal n ⊕ (Fin (n + 2) ⊕ Fin (n + 1)) → Diagonal (n + 2)
  | Sum.inl d => (⟨d.1.val + 2, Nat.add_lt_add_right d.1.isLt 2⟩, ⟨d.2.1.val + 2, Nat.add_lt_add_right d.2.1.isLt 2⟩, d.2.2)
  | Sum.inr (Sum.inl j) => (0, j, true)
  | Sum.inr (Sum.inr i) => (i.succ, 0, true)

lemma p15ok_shift (i j : ℕ) (b : Bool) (i' j' : ℕ) (b' : Bool) (h : p15ok i j b i' j' b') :
    p15ok (i + 2) (j + 2) b (i' + 2) (j' + 2) b' := by
  unfold p15ok p15u p15l at h ⊢
  cases b <;> cases b' <;> simp only [if_true, if_false, Bool.false_eq_true] at h ⊢ <;> omega

lemma p15F_ok {n : ℕ} (s : Finset (Diagonal n))
    (h : ∀ d ∈ s, ∀ e ∈ s, d ≠ e → p15ok d.1.val d.2.1.val d.2.2 e.1.val e.2.1.val e.2.2)
    (x y : Diagonal n ⊕ (Fin (n + 2) ⊕ Fin (n + 1)))
    (hx : x ∈ s.disjSum (Finset.univ : Finset (Fin (n + 2) ⊕ Fin (n + 1))))
    (hy : y ∈ s.disjSum (Finset.univ : Finset (Fin (n + 2) ⊕ Fin (n + 1)))) (hne : x ≠ y) :
    p15ok (p15F n x).1.val (p15F n x).2.1.val (p15F n x).2.2 (p15F n y).1.val (p15F n y).2.1.val (p15F n y).2.2 := by
  rcases x with d | j | i <;> rcases y with e | j' | i'
  · have hd : d ∈ s := by simpa using hx
    have he : e ∈ s := by simpa using hy
    have hde : d ≠ e := fun q => hne (by rw [q])
    exact p15ok_shift _ _ _ _ _ _ (h d hd e he hde)
  · obtain ⟨i, j, b⟩ := d
    unfold p15ok p15u p15l
    cases b <;> simp [p15F]
  · obtain ⟨i, j, b⟩ := d
    unfold p15ok p15u p15l
    cases b <;> simp [p15F]
  · obtain ⟨i, j, b⟩ := e
    unfold p15ok p15u p15l
    cases b <;> simp [p15F]
  · have hj : j.val ≠ j'.val := fun q => hne (by rw [Fin.ext q])
    unfold p15ok p15u p15l
    simp [p15F]
    omega
  · unfold p15ok p15u p15l
    simp [p15F]
  · obtain ⟨i, j, b⟩ := e
    unfold p15ok p15u p15l
    cases b <;> simp [p15F]
  · unfold p15ok p15u p15l
    simp [p15F]
  · have hi : i.val ≠ i'.val := fun q => hne (by rw [Fin.ext q])
    unfold p15ok p15u p15l
    simp [p15F]
    omega

lemma p15_step (n : ℕ) : maxDiagonals n + (2 * n + 3) ≤ maxDiagonals (n + 2) := by
  classical
  obtain ⟨s, hs, hc⟩ := p15_ex n
  rw [p15_pk] at hs
  have hinj : Set.InjOn (p15F n) ↑(s.disjSum (Finset.univ : Finset (Fin (n + 2) ⊕ Fin (n + 1)))) := by
    intro x hx y hy hxy
    by_contra hne
    have hok := p15F_ok s hs x y hx hy hne
    rw [hxy] at hok
    exact hok.1.elim (fun q => q rfl) (fun q => q rfl)
  have hpk : packing ((s.disjSum (Finset.univ : Finset (Fin (n + 2) ⊕ Fin (n + 1)))).image (p15F n)) := by
    rw [p15_pk]
    intro d hd e he hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
    exact p15F_ok s hs x y hx hy (fun q => hne (by rw [q]))
  have hcard : ((s.disjSum (Finset.univ : Finset (Fin (n + 2) ⊕ Fin (n + 1)))).image (p15F n)).card =
      s.card + (2 * n + 3) := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_disjSum]
    simp
    omega
  have := p15_ge _ hpk
  omega

lemma p15_even (m : ℕ) : maxDiagonals (2 * m) = m * (2 * m + 1) := by
  apply le_antisymm
  · apply p15_le
    intro s hs
    have h := p15_ub s hs
    have e : (2 * m + 1) / 2 = m := by omega
    rw [e] at h
    exact h
  · induction m with
    | zero => simp
    | succ k ih =>
      have h := p15_step (2 * k)
      have e : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [e]
      linarith

lemma p15_odd_lb (k : ℕ) : (2 * k + 5) * (k + 3) + 1 ≤ maxDiagonals (2 * k + 5) := by
  induction k with
  | zero => simpa using p15_five
  | succ k ih =>
    have h := p15_step (2 * k + 5)
    have e : 2 * (k + 1) + 5 = 2 * k + 5 + 2 := by ring
    rw [e]
    linarith

lemma p15_odd_ub (k : ℕ) : maxDiagonals (2 * k + 5) ≤ (k + 3) * (2 * k + 6) := by
  apply p15_le
  intro s hs
  have h := p15_ub s hs
  have e : (2 * k + 5 + 1) / 2 = k + 3 := by omega
  rw [e] at h
  exact h

lemma p15_one : maxDiagonals 1 = 1 := by
  apply le_antisymm
  · apply p15_le
    intro s hs
    simpa using p15_cells s hs
  · have hp : packing ({((0 : Fin 1), (0 : Fin 1), true)} : Finset (Diagonal 1)) := by
      intro d hd e he hne
      rw [Finset.mem_singleton] at hd he
      exact absurd (hd.trans he.symm) hne
    have := p15_ge _ hp
    simpa using this

lemma p15_three_val : maxDiagonals 3 = 6 := by
  apply le_antisymm
  · exact p15_le p15_three
  · have h : maxDiagonals 1 + (2 * 1 + 3) ≤ maxDiagonals 3 := p15_step 1
    rw [p15_one] at h
    exact h

/-- The sequence: 0, 1, 3, 6 and then the triangular numbers T(2n-4). -/
def p15a (n : ℕ) : ℕ := if n < 4 then n * (n + 1) / 2 else (n - 2) * (2 * n - 3)

lemma p15a_big (k : ℕ) : p15a (k + 4) = (k + 2) * (2 * k + 5) := by
  unfold p15a
  rw [if_neg (by omega)]
  have e1 : k + 4 - 2 = k + 2 := by omega
  have e2 : 2 * (k + 4) - 3 = 2 * k + 5 := by omega
  rw [e1, e2]

lemma p15a_rec (k : ℕ) :
    (p15a (k + 7) : ℤ) = 3 * (p15a (k + 6) : ℤ) - 3 * (p15a (k + 5) : ℤ) + p15a (k + 4) := by
  have e0 : k + 7 = (k + 3) + 4 := by ring
  have e1 : k + 6 = (k + 2) + 4 := by ring
  have e2 : k + 5 = (k + 1) + 4 := by ring
  rw [e0, e1, e2, p15a_big, p15a_big, p15a_big, p15a_big]
  push_cast
  ring

lemma p15_tri (m : ℕ) : (2 * m) * (2 * m + 1) / 2 = m * (2 * m + 1) := by
  rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by omega)]

lemma p15_tri_mono {k N : ℕ} (h : k ≤ N) : k * (k + 1) / 2 ≤ N * (N + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.succ_le_succ h))

lemma p15_odd_not (j k : ℕ) : k * (k + 1) / 2 ≠ maxDiagonals (2 * j + 5) := by
  intro h
  have lb := p15_odd_lb j
  have ub := p15_odd_ub j
  rcases Nat.lt_or_ge k (2 * j + 6) with hk | hk
  · have h1 := p15_tri_mono (show k ≤ 2 * j + 5 by omega)
    have e : (2 * j + 5) * (2 * j + 5 + 1) / 2 = (2 * j + 5) * (j + 3) := by
      have e' : (2 * j + 5) * (2 * j + 5 + 1) = 2 * ((2 * j + 5) * (j + 3)) := by ring
      rw [e', Nat.mul_div_cancel_left _ (by omega)]
    rw [e] at h1
    omega
  · have h1 := p15_tri_mono hk
    have e : (2 * j + 6) * (2 * j + 6 + 1) / 2 = (j + 3) * (2 * j + 6) + (j + 3) := by
      have e' : (2 * j + 6) * (2 * j + 6 + 1) = 2 * ((j + 3) * (2 * j + 6) + (j + 3)) := by ring
      rw [e', Nat.mul_div_cancel_left _ (by omega)]
    rw [e] at h1
    omega

lemma p15_mem (v : ℕ) : v ∈ commonValues ↔
    (∃ n : ℕ, 0 < n ∧ maxDiagonals n = v) ∧ (∃ k : ℕ, k * (k + 1) / 2 = v) := Iff.rfl

lemma p15_mono : StrictMono p15a := by
  apply strictMono_nat_of_lt_succ
  intro n
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    have e : k + 4 + 1 = (k + 1) + 4 := by ring
    rw [e, p15a_big, p15a_big]
    linarith

lemma p15_image : p15a '' Set.Ioi 0 = commonValues := by
  ext v
  rw [p15_mem]
  constructor
  · rintro ⟨n, hn, rfl⟩
    have hn' : 0 < n := hn
    rcases Nat.lt_or_ge n 4 with h | h
    · interval_cases n
      · exact ⟨⟨1, by decide, p15_one.trans (by decide)⟩, ⟨1, by decide⟩⟩
      · exact ⟨⟨2, by decide, (p15_even 1).trans (by decide)⟩, ⟨2, by decide⟩⟩
      · exact ⟨⟨3, by decide, p15_three_val.trans (by decide)⟩, ⟨3, by decide⟩⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      rw [p15a_big]
      refine ⟨⟨2 * (k + 2), by omega, ?_⟩, ⟨2 * (k + 2), ?_⟩⟩
      · rw [p15_even]
        ring
      · rw [p15_tri]
        ring
  · rintro ⟨⟨n, hn, rfl⟩, ⟨k, hk⟩⟩
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.lt_or_ge m 2 with h | h
      · have hm : m = 1 := by omega
        subst hm
        exact ⟨2, Set.mem_Ioi.mpr (by decide), ((p15_even 1).trans (by decide)).symm⟩
      · obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
        refine ⟨j + 4, Set.mem_Ioi.mpr (by omega), ?_⟩
        rw [p15a_big, p15_even]
        ring
    · rcases Nat.lt_or_ge m 2 with h | h
      · interval_cases m
        · exact ⟨1, Set.mem_Ioi.mpr (by decide), (p15_one.trans (by decide)).symm⟩
        · exact ⟨3, Set.mem_Ioi.mpr (by decide), (p15_three_val.trans (by decide)).symm⟩
      · obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
        exfalso
        have e : 2 * (j + 2) + 1 = 2 * j + 5 := by ring
        rw [e] at hk
        exact p15_odd_not j k hk

end A299017Corrected

open OMA.S_oeis_a299017 A299017Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a299017.main := by
  refine ⟨p15a, by decide, p15_mono, p15_image, ?_, ?_, ?_⟩
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) ^ 3 : ℤ⟦X⟧) = 1 - C 3 * X ^ 1 + C 3 * X ^ 2 - X ^ 3 := by
      rw [← hC 3]
      ring
    have h2 : (X * (1 + 6 * X ^ 4 - 3 * X ^ 5) : ℤ⟦X⟧) = X ^ 1 + C 6 * X ^ 5 - C 3 * X ^ 6 := by
      rw [← hC 6, ← hC 3]
      ring
    rw [h1, h2, mul_sub, mul_add, mul_sub, mul_one,
      mul_left_comm (mk _) (C 3) (X ^ 1), mul_left_comm (mk _) (C 3) (X ^ 2)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_X_pow,
      coeff_mk]
    have v0 : p15a 0 = 0 := by decide
    have v1 : p15a 1 = 1 := by decide
    have v2 : p15a 2 = 3 := by decide
    have v3 : p15a 3 = 6 := by decide
    have v4 : p15a 4 = 10 := by decide
    have v5 : p15a 5 = 21 := by decide
    have v6 : p15a 6 = 36 := by decide
    rcases Nat.lt_or_ge n 7 with h | h
    · interval_cases n <;> simp [v0, v1, v2, v3, v4, v5, v6]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      have e1 : m + 7 - 1 = m + 6 := by omega
      have e2 : m + 7 - 2 = m + 5 := by omega
      have e3 : m + 7 - 3 = m + 4 := by omega
      simp only [e1, e2, e3]
      have hr := p15a_rec m
      simp
      linarith
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    rw [p15a_big]
    push_cast
    ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have e1 : m + 7 - 1 = m + 6 := by omega
    have e2 : m + 7 - 2 = m + 5 := by omega
    have e3 : m + 7 - 3 = m + 4 := by omega
    rw [e1, e2, e3]
    exact p15a_rec m

