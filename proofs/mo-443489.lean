import OMAStatements.S_mo_443489

import Mathlib

/-!
# Systems 2 x_i < x_j + x_k: Gordan's alternative and a combinatorial criterion for one orientation

The criterion and its proof are from a comment by ckpxgfnksd-max in issue 232372.
Necessity: on an obstruction set S take the index with the largest (for the orientation <: the centre must
be below the mean of two values that do not exceed it) or the smallest coordinate; its constraint inside S
fails. Sufficiency: if no obstruction set exists, every nonempty set R of indices has an element each of
whose constraints has another index outside R; remove it and give it one third of the smallest value given
so far. All constraints then hold for one orientation, and the negated vector serves for the other.
First part (Gordan's alternative): a vanishing nonnegative combination paired with a solution gives a
contradiction; conversely, if no such combination exists, 0 is not in the convex hull of the rows, which is
closed and convex, and a separating functional gives a solution.
-/

namespace Mo443489Corrected
open OMA.S_mo_443489

-- MODULE 1: Gordan's alternative for the rows (first conjunct), by separating 0 from the convex hull of the rows
theorem p459_holds_iff {n : ℕ} (c : TripleConstraint n) (x : Fin n → ℝ) :
    c.Holds x ↔ ∑ l : Fin n, c.row l * x l < 0 := by
  have key : ∑ l : Fin n, c.row l * x l = (if c.greater then -1 else 1) * (2 * x c.i - x c.j - x c.k) := by
    have h1 : ∀ l : Fin n, c.row l * x l = (if c.greater then -1 else 1) *
        ((if l = c.i then 2 * x l else 0) - (if l = c.j then x l else 0) - (if l = c.k then x l else 0)) := by
      intro l
      unfold TripleConstraint.row
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun l _ => h1 l), ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
  unfold TripleConstraint.Holds
  rw [key]
  by_cases hg : c.greater = true
  · rw [if_pos hg, if_pos hg]
    constructor <;> intro h <;> linarith
  · rw [if_neg hg, if_neg hg]
    constructor <;> intro h <;> linarith

theorem p459_mem_rows {n : ℕ} (constraints : Finset (TripleConstraint n)) (a : Fin n → ℝ) :
    a ∈ coefficientRows constraints ↔ ∃ c ∈ constraints, c.row = a := by
  unfold coefficientRows
  exact @Finset.mem_image _ _ (fun a b => Classical.propDecidable (a = b)) _ _ _

theorem p459_gordan {n : ℕ} (constraints : Finset (TripleConstraint n)) :
    (∃ x : Fin n → ℝ, ∀ c ∈ constraints, c.Holds x) ↔
      ¬ ∃ w : (Fin n → ℝ) → ℝ,
        (∀ a ∈ coefficientRows constraints, 0 ≤ w a) ∧
        (∃ a ∈ coefficientRows constraints, w a ≠ 0) ∧
        (∑ a ∈ coefficientRows constraints, w a • a) = 0 := by
  constructor
  · rintro ⟨x, hx⟩ ⟨w, hw0, ⟨a0, ha0, hne⟩, hsum⟩
    have hneg : ∀ a ∈ coefficientRows constraints, ∑ l : Fin n, a l * x l < 0 := by
      intro a ha
      obtain ⟨c, hc, rfl⟩ := (p459_mem_rows constraints a).1 ha
      exact (p459_holds_iff c x).1 (hx c hc)
    have h0 : ∑ a ∈ coefficientRows constraints, w a * ∑ l : Fin n, a l * x l = 0 := by
      have h1 := congrArg (fun v : Fin n → ℝ => ∑ l : Fin n, v l * x l) hsum
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        Finset.sum_mul] at h1
      rw [Finset.sum_comm] at h1
      rw [← h1]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun l _ => (mul_assoc _ _ _).symm)
    have hlt := Finset.sum_lt_sum (f := fun a : Fin n → ℝ => w a * ∑ l : Fin n, a l * x l) (g := fun _ => (0 : ℝ))
      (s := coefficientRows constraints)
      (fun a ha => mul_nonpos_of_nonneg_of_nonpos (hw0 a ha) (hneg a ha).le)
      ⟨a0, ha0, mul_neg_of_pos_of_neg (lt_of_le_of_ne (hw0 a0 ha0) (Ne.symm hne)) (hneg a0 ha0)⟩
    rw [Finset.sum_const_zero] at hlt
    linarith
  · intro hno
    have h0 : (0 : Fin n → ℝ) ∉ convexHull ℝ (↑(coefficientRows constraints) : Set (Fin n → ℝ)) := by
      intro hmem
      rw [Finset.mem_convexHull] at hmem
      obtain ⟨w, hw0, hw1, hc⟩ := hmem
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hc
      refine hno ⟨w, hw0, ?_, hc⟩
      by_contra hall
      have hz : ∀ a ∈ coefficientRows constraints, w a = 0 := fun a ha => by
        by_contra hne
        exact hall ⟨a, ha, hne⟩
      rw [Finset.sum_congr rfl hz, Finset.sum_const_zero] at hw1
      exact zero_ne_one hw1
    obtain ⟨f, u, hfu, hb⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      ((Finset.finite_toSet (coefficientRows constraints)).isClosed_convexHull ℝ) h0
    rw [map_zero] at hfu
    refine ⟨fun l => - f (fun j => if l = j then 1 else 0), fun c hc => ?_⟩
    rw [p459_holds_iff]
    have hrow : f c.row = ∑ l : Fin n, c.row l * f (fun j => if l = j then 1 else 0) := by
      have h1 := LinearMap.pi_apply_eq_sum_univ (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) c.row
      simpa only [smul_eq_mul, ContinuousLinearMap.coe_coe] using h1
    have h2 := hb c.row (subset_convexHull ℝ _ ((p459_mem_rows constraints c.row).2 ⟨c, hc, rfl⟩))
    simp only [mul_neg, Finset.sum_neg_distrib]
    linarith
-- MODULE 2: the combinatorial criterion for systems of one orientation (argument of ckpxgfnksd-max: peeling)
theorem p459_peel {n : ℕ} (constraints : Finset (TripleConstraint n))
    (H : ¬ ∃ S : Finset (Fin n), S.Nonempty ∧ ∀ i ∈ S, ∃ c ∈ constraints, c.i = i ∧ c.j ∈ S ∧ c.k ∈ S) (m : ℕ) :
    ∀ (R : Finset (Fin n)) (y : Fin n → ℝ) (b : ℝ), R.card = m → 0 < b → (∀ i, i ∉ R → b ≤ y i) →
      ∃ x : Fin n → ℝ, (∀ i, i ∉ R → x i = y i) ∧ (∀ i ∈ R, 0 < x i ∧ 3 * x i ≤ b) ∧
        ∀ c ∈ constraints, c.i ∈ R → 2 * x c.i < x c.j + x c.k := by
  induction m with
  | zero =>
    intro R y b hR hb hy
    rw [Finset.card_eq_zero] at hR
    subst hR
    exact ⟨y, fun i _ => rfl, fun i hi => absurd hi (Finset.notMem_empty i),
      fun c _ hc => absurd hc (Finset.notMem_empty _)⟩
  | succ m ih =>
    intro R y b hR hb hy
    have hne : R.Nonempty := Finset.card_pos.1 (by omega)
    have hex : ∃ i ∈ R, ∀ c ∈ constraints, c.i = i → ¬ (c.j ∈ R ∧ c.k ∈ R) := by
      by_contra hcon
      apply H
      refine ⟨R, hne, fun i hi => ?_⟩
      by_contra hc2
      exact hcon ⟨i, hi, fun c hc hci hjk => hc2 ⟨c, hc, hci, hjk.1, hjk.2⟩⟩
    obtain ⟨i, hi, hic⟩ := hex
    obtain ⟨x, hx1, hx2, hx3⟩ := ih (R.erase i) (Function.update y i (b / 3)) (b / 3)
      (by rw [Finset.card_erase_of_mem hi, hR]; rfl) (by linarith) (fun j hj => by
        by_cases hji : j = i
        · rw [hji, Function.update_self]
        · rw [Function.update_of_ne hji]
          have hjR : j ∉ R := fun h => hj (Finset.mem_erase.2 ⟨hji, h⟩)
          linarith [hy j hjR])
    have hxi : x i = b / 3 := by rw [hx1 i (Finset.notMem_erase i R), Function.update_self]
    have hxo : ∀ j, j ∉ R → x j = y j := fun j hj => by
      have hji : j ≠ i := fun h => hj (h ▸ hi)
      rw [hx1 j (fun h => hj (Finset.mem_of_mem_erase h)), Function.update_of_ne hji]
    have hpos : ∀ j, 0 < x j := fun j => by
      by_cases hjR : j ∈ R
      · by_cases hji : j = i
        · rw [hji, hxi]
          linarith
        · exact (hx2 j (Finset.mem_erase.2 ⟨hji, hjR⟩)).1
      · rw [hxo j hjR]
        linarith [hy j hjR]
    refine ⟨x, hxo, fun j hj => ?_, fun c hc hcR => ?_⟩
    · by_cases hji : j = i
      · rw [hji, hxi]
        constructor <;> linarith
      · have h5 := hx2 j (Finset.mem_erase.2 ⟨hji, hj⟩)
        exact ⟨h5.1, by linarith [h5.2]⟩
    · by_cases hci : c.i = i
      · rw [hci, hxi]
        by_cases hj : c.j ∈ R
        · have hk : c.k ∉ R := fun hk => hic c hc hci ⟨hj, hk⟩
          rw [hxo c.k hk]
          linarith [hpos c.j, hy c.k hk]
        · rw [hxo c.j hj]
          linarith [hy c.j hj, hpos c.k]
      · exact hx3 c hc (Finset.mem_erase.2 ⟨hci, hcR⟩)

theorem p459_crit {n : ℕ} (constraints : Finset (TripleConstraint n)) (g : Bool)
    (hg : ∀ c ∈ constraints, c.greater = g) :
    ((∃ x : Fin n → ℝ, ∀ c ∈ constraints, c.Holds x) ↔
      ¬ ∃ S : Finset (Fin n), S.Nonempty ∧
          ∀ i ∈ S, ∃ c ∈ constraints, c.i = i ∧ c.j ∈ S ∧ c.k ∈ S) := by
  constructor
  · rintro ⟨x, hx⟩ ⟨S, hS, hobs⟩
    cases g with
    | false =>
      obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image S x hS
      obtain ⟨c, hc, hci, hj, hk⟩ := hobs i hi
      have h := hx c hc
      unfold TripleConstraint.Holds at h
      rw [if_neg (by rw [hg c hc]; exact Bool.false_ne_true), hci] at h
      linarith [hmax c.j hj, hmax c.k hk]
    | true =>
      obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image S x hS
      obtain ⟨c, hc, hci, hj, hk⟩ := hobs i hi
      have h := hx c hc
      unfold TripleConstraint.Holds at h
      rw [if_pos (hg c hc), hci] at h
      linarith [hmin c.j hj, hmin c.k hk]
  · intro H
    obtain ⟨x, _, _, hx⟩ := p459_peel constraints H (Finset.univ : Finset (Fin n)).card Finset.univ (fun _ => 1) 1 rfl
      one_pos (fun i hi => absurd (Finset.mem_univ i) hi)
    cases g with
    | false =>
      refine ⟨x, fun c hc => ?_⟩
      unfold TripleConstraint.Holds
      rw [if_neg (by rw [hg c hc]; exact Bool.false_ne_true)]
      exact hx c hc (Finset.mem_univ _)
    | true =>
      refine ⟨fun l => - x l, fun c hc => ?_⟩
      unfold TripleConstraint.Holds
      rw [if_pos (hg c hc)]
      have h := hx c hc (Finset.mem_univ _)
      show - x c.j + - x c.k < 2 * - x c.i
      linarith

end Mo443489Corrected

open OMA.S_mo_443489 Mo443489Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_443489.main := by
  exact ⟨fun {n} constraints => p459_gordan constraints, fun {n} constraints g hg => p459_crit constraints g hg⟩
