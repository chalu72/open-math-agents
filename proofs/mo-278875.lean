import OMAStatements.S_mo_278875

import Mathlib

/-!
# MathOverflow 278875 with elements of order p

For an axis {x, y} let N = (e_x + e_y)(e_x − e_y)ᵀ and g = 1 + N. Then N² = 0, det g = 1, and f sends the axis to the class
of g in PSL_d. Off the diagonal, g is nonzero exactly at the two positions inside the axis. The class has order p because
g^p = 1 + pN = 1 and g is not scalar. Classes of two distinct axes differ, because equal classes differ by a scalar factor
and some off-diagonal entry is nonzero for one matrix and zero for the other. For disjoint axes NN' = N'N = 0, so the
matrices commute. For axes {c, a} and {c, b} the (a, b) entry of gg' is nonzero and that of g'g is zero, so gg' is not a
scalar multiple of g'g and the classes do not commute.
-/

namespace Mo278875Corrected
open OMA.S_mo_278875

/-- The rank one nilpotent matrix `(e_x + e_y)(e_x - e_y)ᵀ`. -/
def axN {n K : Type*} [DecidableEq n] [Field K] (x y : n) : Matrix n n K :=
  Matrix.vecMulVec (fun i => (if i = x then 1 else 0) + (if i = y then 1 else 0))
    (fun j => (if j = x then 1 else 0) - (if j = y then 1 else 0))

theorem axN_apply {n K : Type*} [DecidableEq n] [Field K] (x y i j : n) :
    (axN x y : Matrix n n K) i j = ((if i = x then 1 else 0) + (if i = y then 1 else 0)) *
      ((if j = x then 1 else 0) - (if j = y then 1 else 0)) := rfl

theorem axN_eq_zero {n K : Type*} [DecidableEq n] [Field K] {x y i j : n}
    (h : i ∉ ({x, y} : Finset n) ∨ j ∉ ({x, y} : Finset n)) :
    (axN x y : Matrix n n K) i j = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  rw [axN_apply]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

theorem axN_ne_zero {n K : Type*} [DecidableEq n] [Field K] {x y i j : n} (hxy : x ≠ y)
    (hi : i ∈ ({x, y} : Finset n)) (hj : j ∈ ({x, y} : Finset n)) :
    (axN x y : Matrix n n K) i j ≠ 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rw [axN_apply]
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [hxy, hxy.symm]

theorem axN_mul_self {n K : Type*} [DecidableEq n] [Fintype n] [Field K] {x y : n}
    (hxy : x ≠ y) : (axN x y : Matrix n n K) * axN x y = 0 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_add x y hxy]
  · simp only [axN_apply, Matrix.zero_apply, if_true, if_neg hxy, if_neg hxy.symm]
    ring
  · intro k _ hk
    rw [axN_eq_zero (Or.inr (by simpa using hk)), zero_mul]
  · simp
  · simp

theorem axN_mul_disjoint {n K : Type*} [DecidableEq n] [Fintype n] [Field K] {x y z w : n}
    (h : Disjoint ({x, y} : Finset n) {z, w}) : (axN x y : Matrix n n K) * axN z w = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k ∈ ({x, y} : Finset n)
  · rw [axN_eq_zero (i := k) (Or.inl (Finset.disjoint_left.mp h hk)), mul_zero]
  · rw [axN_eq_zero (Or.inr hk), zero_mul]

theorem axN_det {n K : Type*} [DecidableEq n] [Fintype n] [Field K] {x y : n}
    (hxy : x ≠ y) : (1 + axN x y : Matrix n n K).det = 1 := by
  rw [axN, Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow,
    dotProduct, Finset.sum_eq_add x y hxy]
  · simp only [if_true, if_neg hxy, if_neg hxy.symm]
    ring
  · intro k _ hk
    simp [hk.1, hk.2]
  · simp
  · simp

/-- The element `1 + (e_x + e_y)(e_x - e_y)ᵀ` of `SL`. -/
def axG {n : Type*} (K : Type*) [DecidableEq n] [Fintype n] [Field K] (x y : n) (hxy : x ≠ y) :
    Matrix.SpecialLinearGroup n K := ⟨1 + axN x y, axN_det hxy⟩

theorem axG_coe {n K : Type*} [DecidableEq n] [Fintype n] [Field K] {x y : n} (hxy : x ≠ y) :
    (axG K x y hxy : Matrix n n K) = 1 + axN x y := rfl

theorem axG_offdiag {n K : Type*} [DecidableEq n] [Fintype n] [Field K] {x y i j : n}
    (hxy : x ≠ y) (hij : i ≠ j) :
    (axG K x y hxy : Matrix n n K) i j = (axN x y : Matrix n n K) i j := by
  rw [axG_coe, Matrix.add_apply, Matrix.one_apply_ne hij, zero_add]

theorem axG_pow {n K : Type*} [DecidableEq n] [Fintype n] [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {x y : n} (hxy : x ≠ y) : axG K x y hxy ^ p = 1 := by
  have : Nonempty n := ⟨x⟩
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, axG_coe, Matrix.SpecialLinearGroup.coe_one,
    add_pow_char_of_commute (p := p) (Commute.one_left _), one_pow]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fact.out : p.Prime).two_le
  have h0 : (axN x y : Matrix n n K) ^ p = 0 := by
    rw [hk, pow_add, pow_two, axN_mul_self hxy, zero_mul]
  rw [h0, add_zero]

theorem psl_eq_scalar {n K : Type*} [DecidableEq n] [Fintype n] [Field K]
    {A B : Matrix.SpecialLinearGroup n K}
    (h : (QuotientGroup.mk A : Matrix.ProjectiveSpecialLinearGroup n K) = QuotientGroup.mk B) :
    ∃ r : K, ∀ i j, (B : Matrix n n K) i j = (A : Matrix n n K) i j * r := by
  obtain ⟨r, _, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp (QuotientGroup.eq.mp h)
  refine ⟨r, fun i j => ?_⟩
  have h1 : (B : Matrix n n K) = (A : Matrix n n K) * Matrix.scalar n r := by
    rw [hr, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
  rw [h1, Matrix.scalar_apply, Matrix.mul_diagonal]

theorem axG_not_commute {n K : Type*} [DecidableEq n] [Fintype n] [Field K] {x y z w a b c : n}
    (hxy : x ≠ y) (hzw : z ≠ w)
    (ha : a ∈ ({x, y} : Finset n)) (ha' : a ∉ ({z, w} : Finset n))
    (hb : b ∈ ({z, w} : Finset n)) (hb' : b ∉ ({x, y} : Finset n))
    (hc : c ∈ ({x, y} : Finset n)) (hc' : c ∈ ({z, w} : Finset n)) :
    ¬ Commute (QuotientGroup.mk (axG K x y hxy) : Matrix.ProjectiveSpecialLinearGroup n K)
      (QuotientGroup.mk (axG K z w hzw)) := by
  intro h
  have hab : a ≠ b := fun e => hb' (e ▸ ha)
  have hac : a ≠ c := fun e => ha' (e ▸ hc')
  have hcb : c ≠ b := fun e => hb' (e ▸ hc)
  have h2 : (QuotientGroup.mk (axG K z w hzw * axG K x y hxy) :
      Matrix.ProjectiveSpecialLinearGroup n K) =
      QuotientGroup.mk (axG K x y hxy * axG K z w hzw) := h.eq.symm
  obtain ⟨r, hr⟩ := psl_eq_scalar h2
  have e := hr a b
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply, Matrix.mul_apply] at e
  have e0 : ∑ k, (axG K z w hzw : Matrix n n K) a k * (axG K x y hxy : Matrix n n K) k b = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : a = k
    · subst hk
      rw [axG_offdiag hxy hab, axN_eq_zero (Or.inr hb'), mul_zero]
    · rw [axG_offdiag hzw hk, axN_eq_zero (Or.inl ha'), zero_mul]
  have e1 : ∑ k, (axG K x y hxy : Matrix n n K) a k * (axG K z w hzw : Matrix n n K) k b =
      (axG K x y hxy : Matrix n n K) a c * (axG K z w hzw : Matrix n n K) c b := by
    refine Finset.sum_eq_single c (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ c) h)
    by_cases hka : a = k
    · subst hka
      rw [axG_offdiag hzw hab, axN_eq_zero (Or.inl ha'), mul_zero]
    · have hk' : k ∉ ({x, y} : Finset n) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc ⊢
        rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> tauto
      rw [axG_offdiag hxy hka, axN_eq_zero (Or.inr hk'), zero_mul]
  rw [e0, e1, zero_mul, axG_offdiag hxy hac, axG_offdiag hzw hcb] at e
  exact mul_ne_zero (axN_ne_zero hxy ha hc) (axN_ne_zero hzw hc' hb) e

theorem axG_commute {n K : Type*} [DecidableEq n] [Fintype n] [Field K] {x y z w : n}
    (hxy : x ≠ y) (hzw : z ≠ w) (h : Disjoint ({x, y} : Finset n) {z, w}) :
    axG K x y hxy * axG K z w hzw = axG K z w hzw * axG K x y hxy := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, axG_coe, axG_coe,
    add_mul, mul_add, mul_add, add_mul, mul_add, mul_add,
    axN_mul_disjoint h, axN_mul_disjoint h.symm]
  simp only [one_mul, mul_one, add_zero]
  abel

theorem axG_mk_ne {n K : Type*} [DecidableEq n] [Fintype n] [Field K] {x y : n} (hxy : x ≠ y)
    {B : Matrix.SpecialLinearGroup n K} {i j : n} (hij : i ≠ j)
    (hi : i ∈ ({x, y} : Finset n)) (hj : j ∈ ({x, y} : Finset n))
    (hB : (B : Matrix n n K) i j = 0) :
    (QuotientGroup.mk (axG K x y hxy) : Matrix.ProjectiveSpecialLinearGroup n K) ≠
      QuotientGroup.mk B := by
  intro h
  obtain ⟨r, hr⟩ := psl_eq_scalar h.symm
  have e := hr i j
  rw [hB, zero_mul, axG_offdiag hxy hij] at e
  exact axN_ne_zero hxy hi hj e

theorem exists_mem_not_mem_of_card {n : Type*} [DecidableEq n] {s t : Finset n}
    (hs : s.card = 2) (ht : t.card = 2) (h : s ≠ t) : ∃ a ∈ s, a ∉ t := by
  by_contra hc
  push Not at hc
  exact h (Finset.eq_of_subset_of_card_le hc (by rw [hs, ht]))

end Mo278875Corrected

open OMA.S_mo_278875 Mo278875Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_278875.main := by
  intro p _ l d _ _ _
  have hex : ∀ a : Axes d, ∃ q : Fin d × Fin d, q.1 ≠ q.2 ∧ a.val = {q.1, q.2} := fun a => by
    obtain ⟨x, y, hxy, h⟩ := Finset.card_eq_two.mp a.2
    exact ⟨(x, y), hxy, h⟩
  choose q hq hval using hex
  refine ⟨fun a => QuotientGroup.mk (axG (GaloisField p l) (q a).1 (q a).2 (hq a)), ?_, ?_, ?_⟩
  · intro a b hab
    by_contra hne
    obtain ⟨i, hi, hi'⟩ := exists_mem_not_mem_of_card a.2 b.2 (fun h => hne (Subtype.ext h))
    obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (by rw [a.2]; norm_num) i
    rw [hval a] at hi hj
    rw [hval b] at hi'
    exact axG_mk_ne (hq a) hji.symm hi hj
      (by rw [axG_offdiag (hq b) hji.symm, axN_eq_zero (Or.inl hi')]) hab
  · intro a
    refine orderOf_eq_prime ?_ ?_
    · rw [← QuotientGroup.mk_pow, axG_pow p (hq a), QuotientGroup.mk_one]
    · rw [← QuotientGroup.mk_one]
      exact axG_mk_ne (hq a) (hq a) (by simp) (by simp)
        (by rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_ne (hq a)])
  · intro a b hne
    have hne' : a.val ≠ b.val := fun h => hne (Subtype.ext h)
    constructor
    · intro hcomm
      by_contra hdis
      obtain ⟨c, hc, hc'⟩ := Finset.not_disjoint_iff.mp hdis
      obtain ⟨i, hi, hi'⟩ := exists_mem_not_mem_of_card a.2 b.2 hne'
      obtain ⟨j, hj, hj'⟩ := exists_mem_not_mem_of_card b.2 a.2 hne'.symm
      rw [hval a] at hi hc hj'
      rw [hval b] at hi' hc' hj
      exact axG_not_commute (hq a) (hq b) hi hi' hj hj' hc hc' hcomm
    · intro hdis
      rw [hval a, hval b] at hdis
      exact congrArg QuotientGroup.mk (axG_commute (K := GaloisField p l) (hq a) (hq b) hdis)
