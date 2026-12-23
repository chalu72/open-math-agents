import OMAStatements.S_mo_133561

import Mathlib

/-!
# MathOverflow 133561 for nonempty graphs

Take the 3×3 rook graph: 9 cells, two adjacent iff they share a row or a column. Its rows and its columns are two different
partitions into 3 parts of size 3 with the same weight matrix, hence the same Laplacian, so a Laplacian-only method returns the
same answer for both. For either partition any two parts induce the prism K₃□K₂; a sum-of-squares identity shows that the
minimum energy over sum-zero unit vectors is 2, attained exactly at ±(c,c,c,−c,−c,−c) with c² = 1/6, which lies in the span
of the two membership columns, so the local spectral error is 0. The bound 81·errors < 81 would force zero errors for both
partitions, but they disagree on a pair of cells in the same row and different columns.
-/

namespace Mo133561Corrected
open OMA.S_mo_133561

def rookAdj133561 (p q : Fin 3 × Fin 3) : Prop := p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2)

instance rookAdjDec133561 (p q : Fin 3 × Fin 3) : Decidable (rookAdj133561 p q) := by
  unfold rookAdj133561; infer_instance

def prismAdj133561 (p q : Bool × Fin 3) : Prop := p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2)

instance prismAdjDec133561 (p q : Bool × Fin 3) : Decidable (prismAdj133561 p q) := by
  unfold prismAdj133561; infer_instance

noncomputable def rookW133561 (p q : Fin 3 × Fin 3) : ℝ := if rookAdj133561 p q then 1 else 0

noncomputable def prismW133561 (p q : Bool × Fin 3) : ℝ := if prismAdj133561 p q then 1 else 0

theorem rook_rows133561 : ∀ i j : Fin 3, i ≠ j → ∀ u v : Bool × Fin 3,
    (rookAdj133561 (pairVertex (Equiv.refl (Fin 3 × Fin 3)) i j u)
      (pairVertex (Equiv.refl (Fin 3 × Fin 3)) i j v) ↔ prismAdj133561 u v) := by
  decide +kernel

theorem rook_cols133561 : ∀ i j : Fin 3, i ≠ j → ∀ u v : Bool × Fin 3,
    (rookAdj133561 (pairVertex (Equiv.prodComm (Fin 3) (Fin 3)) i j u)
      (pairVertex (Equiv.prodComm (Fin 3) (Fin 3)) i j v) ↔ prismAdj133561 u v) := by
  decide +kernel

theorem prism_energy133561 (x : Bool × Fin 3 → ℝ) : energy prismW133561 x =
    (x (false, 0) - x (false, 1))^2 + (x (false, 0) - x (false, 2))^2
    + (x (false, 1) - x (false, 2))^2 + (x (true, 0) - x (true, 1))^2
    + (x (true, 0) - x (true, 2))^2 + (x (true, 1) - x (true, 2))^2
    + (x (false, 0) - x (true, 0))^2 + (x (false, 1) - x (true, 1))^2
    + (x (false, 2) - x (true, 2))^2 := by
  simp only [energy, prismW133561, prismAdj133561, ne_eq, Fintype.sum_prod_type,
    Fintype.univ_bool, Fin.sum_univ_three, Fin.isValue, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Prod.mk.injEq, not_and, ite_mul,
    one_mul, zero_mul, not_true_eq_false, imp_false, Bool.not_eq_true, or_true, and_true,
    zero_ne_one, implies_true, or_false, true_and, Fin.reduceEq, Bool.not_eq_false, one_ne_zero,
    ↓reduceIte, zero_add, add_zero, Bool.false_eq_true]
  ring

theorem prism_feasible133561 (x : Bool × Fin 3 → ℝ) (h : feasible x) :
    x (false, 0) + x (false, 1) + x (false, 2) + x (true, 0) + x (true, 1) + x (true, 2) = 0 ∧
    x (false, 0)^2 + x (false, 1)^2 + x (false, 2)^2
      + x (true, 0)^2 + x (true, 1)^2 + x (true, 2)^2 = 1 := by
  obtain ⟨h1, h2⟩ := h
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three] at h1 h2
  constructor <;> linarith

theorem prism_sos133561 (a b c d e f : ℝ) (h : a + b + c + d + e + f = 0) :
    (a - b)^2 + (a - c)^2 + (b - c)^2 + (d - e)^2 + (d - f)^2 + (e - f)^2
      + (a - d)^2 + (b - e)^2 + (c - f)^2
    = 2 * (a^2 + b^2 + c^2 + d^2 + e^2 + f^2)
      + ((a + d)^2 + (b + e)^2 + (c + f)^2) / 2
      + (((a - d) - (b - e))^2 + ((a - d) - (c - f))^2 + ((b - e) - (c - f))^2) / 2 := by
  have hf : f = -(a + b + c + d + e) := by linarith
  subst hf
  ring

theorem prism_good133561 : ∃ z : Bool × Fin 3 → ℝ, feasible z ∧ energy prismW133561 z > 0 ∧
    (∀ x, feasible x → energy prismW133561 z ≤ energy prismW133561 x) ∧
    (∀ x, feasible x → energy prismW133561 x = energy prismW133561 z → x = z ∨ x = -z) ∧
    ∃ a b : ℝ, (∑ u, (z u - (if u.1 then b else a))^2) = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c^2 = 1 / 6 := ⟨Real.sqrt (1 / 6), Real.sq_sqrt (by norm_num)⟩
  have hz : energy prismW133561 (fun u => if u.1 then -c else c) = 2 := by
    rw [prism_energy133561]
    simp only [if_true, Bool.false_eq_true, if_false]
    nlinarith [hc]
  refine ⟨fun u => if u.1 then -c else c, ⟨?_, ?_⟩, ?_, ?_, ?_, c, -c, ?_⟩
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, if_true,
      Bool.false_eq_true, if_false]
    ring
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, if_true,
      Bool.false_eq_true, if_false]
    nlinarith [hc]
  · rw [hz]; norm_num
  · intro x hx
    obtain ⟨h0, h1⟩ := prism_feasible133561 x hx
    rw [hz, prism_energy133561, prism_sos133561 _ _ _ _ _ _ h0, h1]
    have : ∀ p q r s t u : ℝ, 2 ≤ 2 * 1 + (p^2 + q^2 + r^2) / 2 + (s^2 + t^2 + u^2) / 2 := by
      intro p q r s t u
      linarith [sq_nonneg p, sq_nonneg q, sq_nonneg r, sq_nonneg s, sq_nonneg t, sq_nonneg u]
    exact this _ _ _ _ _ _
  · intro x hx he
    obtain ⟨h0, h1⟩ := prism_feasible133561 x hx
    rw [hz, prism_energy133561, prism_sos133561 _ _ _ _ _ _ h0, h1] at he
    have key : ∀ p q r s t u : ℝ,
        2 * 1 + (p^2 + q^2 + r^2) / 2 + (s^2 + t^2 + u^2) / 2 = 2 →
        p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0 ∧ t = 0 := by
      intro p q r s t u h
      have hp := sq_nonneg p
      have hq := sq_nonneg q
      have hr := sq_nonneg r
      have hs := sq_nonneg s
      have ht := sq_nonneg t
      have hu := sq_nonneg u
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine pow_eq_zero_iff (two_ne_zero) |>.mp ?_ <;> linarith
    obtain ⟨k1, k2, k3, k4, k5⟩ := key _ _ _ _ _ _ he
    have e1 : x (false, 1) = x (false, 0) := by linarith
    have e2 : x (false, 2) = x (false, 0) := by linarith
    have e3 : x (true, 0) = -x (false, 0) := by linarith
    have e4 : x (true, 1) = -x (false, 0) := by linarith
    have e5 : x (true, 2) = -x (false, 0) := by linarith
    rw [e1, e2, e3, e4, e5] at h1
    have hsq : x (false, 0)^2 = c^2 := by rw [hc]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · left
      funext u
      obtain ⟨b, i⟩ := u
      cases b <;> fin_cases i <;> simp [e1, e2, e3, e4, e5, h]
    · right
      funext u
      obtain ⟨b, i⟩ := u
      cases b <;> fin_cases i <;> simp [e1, e2, e3, e4, e5, h]
  · refine Finset.sum_eq_zero fun u _ => ?_
    simp

theorem rook_pairwise133561 (ε : ℝ) (hε : 0 ≤ ε) (e : Fin 3 × Fin 3 ≃ Fin 3 × Fin 3)
    (he : ∀ i j : Fin 3, i ≠ j → ∀ u v : Bool × Fin 3,
      (rookAdj133561 (pairVertex e i j u) (pairVertex e i j v) ↔ prismAdj133561 u v)) :
    pairwiseGood ε rookW133561 e := by
  intro i j hij
  have hA : (fun u v => rookW133561 (pairVertex e i j u) (pairVertex e i j v))
      = prismW133561 := by
    funext u v
    unfold rookW133561 prismW133561
    exact if_congr (he i j hij u v) rfl rfl
  show ∃ z : Bool × Fin 3 → ℝ, _
  rw [hA]
  obtain ⟨z, h1, h2, h3, h4, a, b, h5⟩ := prism_good133561
  exact ⟨z, h1, h2, h3, h4, a, b, h5.trans_le hε⟩

theorem rook_symm133561 (u v : Fin 3 × Fin 3) :
    0 ≤ rookW133561 u v ∧ rookW133561 u v = rookW133561 v u := by
  constructor
  · unfold rookW133561; split_ifs <;> norm_num
  · unfold rookW133561
    refine if_congr ?_ rfl rfl
    unfold rookAdj133561
    exact and_congr ne_comm (or_congr eq_comm eq_comm)

theorem errors_agree133561 (e : Fin 3 × Fin 3 ≃ Fin 3 × Fin 3)
    (R : Fin 3 × Fin 3 → Fin 3 × Fin 3 → Bool)
    (h : 81 * errors e R < (Fintype.card (Fin 3 × Fin 3))^2) (p q : Fin 3 × Fin 3) :
    R p q = decide ((e.symm p).1 = (e.symm q).1) := by
  have hc : Fintype.card (Fin 3 × Fin 3) = 9 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
  rw [hc] at h
  have h0 : errors e R = 0 := by omega
  unfold errors at h0
  have h1 := Finset.sum_eq_zero_iff.mp h0 (p, q) (Finset.mem_univ _)
  by_contra hne
  rw [if_neg hne] at h1
  exact one_ne_zero h1

end Mo133561Corrected

open OMA.S_mo_133561 Mo133561Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_133561.main := by
  intro ε hε H
  obtain ⟨recover, hr⟩ := H (Fin 3 × Fin 3) 3 3
  have h1 := errors_agree133561 _ _ (hr rookW133561 (Equiv.refl _) rook_symm133561
    (rook_pairwise133561 ε hε _ rook_rows133561)) (0, 0) (0, 1)
  have h2 := errors_agree133561 _ _ (hr rookW133561 (Equiv.prodComm _ _) rook_symm133561
    (rook_pairwise133561 ε hε _ rook_cols133561)) (0, 0) (0, 1)
  rw [h1] at h2
  revert h2
  decide
