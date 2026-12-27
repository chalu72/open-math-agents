import OMAStatements.S_mo_100844

import Mathlib

/-!
# Every polynomial invariant is a polynomial in the Pfaffian

Two integer matrices of determinant 1 bring (1 + t d, b, c, d, e, f) to (1, 0, 0, 0, 0, Pf): an upper shear maps
it to (1, b, c + t f, d, e, f), and a lower block shear maps (1, b, c, d, e, f) to (1, 0, 0, 0, 0, f - b e + c d).
So an invariant p satisfies p(1 + t d, b, c, d, e, f) = g(Pf) with g(T) = p(1, 0, 0, 0, 0, T). Hence
q = p - g(Pf) vanishes at all integer points whose first coordinate is 1 + t d. For fixed b, ..., f with d ≠ 0
the polynomial q(S, b, c, d, e, f) in S has infinitely many roots, so it is zero; therefore X₃ * q vanishes
on all integer points, so X₃ * q = 0 and q = 0.
-/

namespace Mo100844Corrected
open OMA.S_mo_100844

theorem p427_ev (w : Fin 6 → Polynomial ℤ) (s : ℤ) (r : MvPolynomial (Fin 6) ℤ) :
    Polynomial.eval s (MvPolynomial.aeval w r) =
      MvPolynomial.eval (fun i => Polynomial.eval s (w i)) r := by
  have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom s)
    (algebraMap ℤ (Polynomial ℤ)) w r
  have e : (Polynomial.evalRingHom s).comp (algebraMap ℤ (Polynomial ℤ)) = RingHom.id ℤ :=
    RingHom.ext_int _ _
  rw [e] at h
  exact h

theorem p427_ev2 (v : Fin 6 → ℤ) (P : MvPolynomial (Fin 6) ℤ) (g : Polynomial ℤ) :
    MvPolynomial.eval v (Polynomial.aeval P g) = Polynomial.eval (MvPolynomial.eval v P) g := by
  have e : (MvPolynomial.eval v).comp (algebraMap ℤ (MvPolynomial (Fin 6) ℤ)) = RingHom.id ℤ :=
    RingHom.ext_int _ _
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, e, Polynomial.eval₂_id]

theorem p427_det_up (t : ℤ) :
    Matrix.det (!![1,0,t,0; 0,1,0,0; 0,0,1,0; 0,0,0,1] : Matrix (Fin 4) (Fin 4) ℤ) = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.prod_univ_four,
      Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Matrix.cons_val]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

theorem p427_det_low (b c d e : ℤ) :
    Matrix.det (!![1,0,0,0; 0,1,0,0; d,-b,1,0; e,-c,0,1] : Matrix (Fin 4) (Fin 4) ℤ) = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.prod_univ_four,
      Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Matrix.cons_val]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

theorem p427_key1 (p : MvPolynomial (Fin 6) ℤ)
    (hp : ∀ B : Matrix (Fin 4) (Fin 4) ℤ, B.det = 1 → ∀ a b c d e f : ℤ,
      MvPolynomial.eval (fun i : Fin 6 =>
          ![(B * skew a b c d e f * B.transpose) 0 1, (B * skew a b c d e f * B.transpose) 0 2,
            (B * skew a b c d e f * B.transpose) 0 3, (B * skew a b c d e f * B.transpose) 1 2,
            (B * skew a b c d e f * B.transpose) 1 3, (B * skew a b c d e f * B.transpose) 2 3] i) p =
        MvPolynomial.eval ![a, b, c, d, e, f] p) (t b c d e f : ℤ) :
    MvPolynomial.eval ![1 + t * d, b, c, d, e, f] p =
      MvPolynomial.eval ![1, b, c + t * f, d, e, f] p := by
  rw [← hp _ (p427_det_up t) (1 + t * d) b c d e f]
  refine congrArg (fun v : Fin 6 → ℤ => MvPolynomial.eval v p) ?_
  funext i
  fin_cases i
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, OMA.S_mo_100844.skew, neg_add_rev,
      Int.reduceNeg, Matrix.cons_mul,
      Matrix.vecMul_cons, Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul, Matrix.smul_cons,
      Int.zsmul_eq_mul, mul_neg, mul_zero, Matrix.smul_empty, Matrix.empty_vecMul, add_zero,
      zero_add,
      Matrix.add_cons, add_neg_cancel_right, Matrix.empty_add_empty, Matrix.empty_mul,
      Equiv.symm_apply_apply, Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.transpose_apply, Matrix.cons_val_one,
      Fin.sum_univ_four, mul_one, Matrix.cons_val, Fin.zero_eta]
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, OMA.S_mo_100844.skew, neg_add_rev,
      Int.reduceNeg, Matrix.cons_mul,
      Matrix.vecMul_cons, Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul, Matrix.smul_cons,
      Int.zsmul_eq_mul, mul_neg, mul_zero, Matrix.smul_empty, Matrix.empty_vecMul, add_zero,
      zero_add,
      Matrix.add_cons, add_neg_cancel_right, Matrix.empty_add_empty, Matrix.empty_mul,
      Equiv.symm_apply_apply, Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.transpose_apply, Matrix.cons_val_one,
      Fin.sum_univ_four, mul_one, Matrix.cons_val, Fin.mk_one]
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, OMA.S_mo_100844.skew, neg_add_rev,
      Int.reduceNeg, Matrix.cons_mul,
      Matrix.vecMul_cons, Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul, Matrix.smul_cons,
      Int.zsmul_eq_mul, mul_neg, mul_zero, Matrix.smul_empty, Matrix.empty_vecMul, add_zero,
      zero_add,
      Matrix.add_cons, add_neg_cancel_right, Matrix.empty_add_empty, Matrix.empty_mul,
      Equiv.symm_apply_apply, Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.transpose_apply, Matrix.cons_val_one,
      Fin.sum_univ_four, mul_one, Matrix.cons_val, Fin.reduceFinMk]
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, OMA.S_mo_100844.skew, neg_add_rev,
      Int.reduceNeg, Matrix.cons_mul,
      Matrix.vecMul_cons, Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul, Matrix.smul_cons,
      Int.zsmul_eq_mul, mul_neg, mul_zero, Matrix.smul_empty, Matrix.empty_vecMul, add_zero,
      zero_add,
      Matrix.add_cons, add_neg_cancel_right, Matrix.empty_add_empty, Matrix.empty_mul,
      Equiv.symm_apply_apply, Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.transpose_apply, Matrix.cons_val_one,
      Fin.sum_univ_four, mul_one, Matrix.cons_val, Fin.reduceFinMk]
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, OMA.S_mo_100844.skew, neg_add_rev,
      Int.reduceNeg, Matrix.cons_mul,
      Matrix.vecMul_cons, Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul, Matrix.smul_cons,
      Int.zsmul_eq_mul, mul_neg, mul_zero, Matrix.smul_empty, Matrix.empty_vecMul, add_zero,
      zero_add,
      Matrix.add_cons, add_neg_cancel_right, Matrix.empty_add_empty, Matrix.empty_mul,
      Equiv.symm_apply_apply, Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.transpose_apply, Matrix.cons_val_one,
      Fin.sum_univ_four, mul_one, Matrix.cons_val, Fin.reduceFinMk]
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, OMA.S_mo_100844.skew, neg_add_rev,
      Int.reduceNeg, Matrix.cons_mul,
      Matrix.vecMul_cons, Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul, Matrix.smul_cons,
      Int.zsmul_eq_mul, mul_neg, mul_zero, Matrix.smul_empty, Matrix.empty_vecMul, add_zero,
      zero_add,
      Matrix.add_cons, add_neg_cancel_right, Matrix.empty_add_empty, Matrix.empty_mul,
      Equiv.symm_apply_apply, Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.transpose_apply, Matrix.cons_val_one,
      Fin.sum_univ_four, mul_one, Matrix.cons_val, Fin.reduceFinMk]

theorem p427_key2 (p : MvPolynomial (Fin 6) ℤ)
    (hp : ∀ B : Matrix (Fin 4) (Fin 4) ℤ, B.det = 1 → ∀ a b c d e f : ℤ,
      MvPolynomial.eval (fun i : Fin 6 =>
          ![(B * skew a b c d e f * B.transpose) 0 1, (B * skew a b c d e f * B.transpose) 0 2,
            (B * skew a b c d e f * B.transpose) 0 3, (B * skew a b c d e f * B.transpose) 1 2,
            (B * skew a b c d e f * B.transpose) 1 3, (B * skew a b c d e f * B.transpose) 2 3] i) p =
        MvPolynomial.eval ![a, b, c, d, e, f] p) (b c d e f : ℤ) :
    MvPolynomial.eval ![1, b, c, d, e, f] p =
      MvPolynomial.eval ![1, 0, 0, 0, 0, f - b * e + c * d] p := by
  rw [← hp _ (p427_det_low b c d e) 1 b c d e f]
  refine congrArg (fun v : Fin 6 → ℤ => MvPolynomial.eval v p) ?_
  funext i
  fin_cases i
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, OMA.S_mo_100844.skew, Int.reduceNeg,
      Matrix.cons_mul, Matrix.vecMul_cons,
      Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul, Matrix.empty_vecMul, add_zero,
      zero_add,
      Matrix.smul_cons, Int.zsmul_eq_mul, mul_zero, mul_one, Matrix.smul_empty, neg_smul, mul_neg,
      Matrix.neg_cons, neg_neg, neg_zero, Matrix.neg_empty, Matrix.add_cons, add_neg_cancel,
      Matrix.empty_add_empty, Matrix.empty_mul, Equiv.symm_apply_apply, Fin.isValue,
      Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      Matrix.transpose_apply, Matrix.cons_val_one, Fin.sum_univ_four, Matrix.cons_val, zero_mul,
      one_mul,
      neg_add_cancel, neg_mul, Fin.zero_eta]
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, OMA.S_mo_100844.skew, Int.reduceNeg,
      Matrix.cons_mul, Matrix.vecMul_cons,
      Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul, Matrix.empty_vecMul, add_zero,
      zero_add,
      Matrix.smul_cons, Int.zsmul_eq_mul, mul_zero, mul_one, Matrix.smul_empty, neg_smul, mul_neg,
      Matrix.neg_cons, neg_neg, neg_zero, Matrix.neg_empty, Matrix.add_cons, add_neg_cancel,
      Matrix.empty_add_empty, Matrix.empty_mul, Equiv.symm_apply_apply, Fin.isValue,
      Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      Matrix.transpose_apply, Matrix.cons_val_one, Fin.sum_univ_four, Matrix.cons_val, zero_mul,
      one_mul,
      neg_add_cancel, neg_mul, Fin.mk_one]
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, OMA.S_mo_100844.skew, Int.reduceNeg,
      Matrix.cons_mul, Matrix.vecMul_cons,
      Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul, Matrix.empty_vecMul, add_zero,
      zero_add,
      Matrix.smul_cons, Int.zsmul_eq_mul, mul_zero, mul_one, Matrix.smul_empty, neg_smul, mul_neg,
      Matrix.neg_cons, neg_neg, neg_zero, Matrix.neg_empty, Matrix.add_cons, add_neg_cancel,
      Matrix.empty_add_empty, Matrix.empty_mul, Equiv.symm_apply_apply, Fin.isValue,
      Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      Matrix.transpose_apply, Matrix.cons_val_one, Fin.sum_univ_four, Matrix.cons_val, zero_mul,
      one_mul,
      neg_add_cancel, neg_mul, Fin.reduceFinMk]
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, OMA.S_mo_100844.skew, Int.reduceNeg,
      Matrix.cons_mul, Matrix.vecMul_cons,
      Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul, Matrix.empty_vecMul, add_zero,
      zero_add,
      Matrix.smul_cons, Int.zsmul_eq_mul, mul_zero, mul_one, Matrix.smul_empty, neg_smul, mul_neg,
      Matrix.neg_cons, neg_neg, neg_zero, Matrix.neg_empty, Matrix.add_cons, add_neg_cancel,
      Matrix.empty_add_empty, Matrix.empty_mul, Equiv.symm_apply_apply, Fin.isValue,
      Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      Matrix.transpose_apply, Matrix.cons_val_one, Fin.sum_univ_four, Matrix.cons_val, zero_mul,
      one_mul,
      neg_add_cancel, neg_mul, Fin.reduceFinMk]
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, OMA.S_mo_100844.skew, Int.reduceNeg,
      Matrix.cons_mul, Matrix.vecMul_cons,
      Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul, Matrix.empty_vecMul, add_zero,
      zero_add,
      Matrix.smul_cons, Int.zsmul_eq_mul, mul_zero, mul_one, Matrix.smul_empty, neg_smul, mul_neg,
      Matrix.neg_cons, neg_neg, neg_zero, Matrix.neg_empty, Matrix.add_cons, add_neg_cancel,
      Matrix.empty_add_empty, Matrix.empty_mul, Equiv.symm_apply_apply, Fin.isValue,
      Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      Matrix.transpose_apply, Matrix.cons_val_one, Fin.sum_univ_four, Matrix.cons_val, zero_mul,
      one_mul,
      neg_add_cancel, neg_mul, Fin.reduceFinMk]
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, OMA.S_mo_100844.skew, Int.reduceNeg,
      Matrix.cons_mul, Matrix.vecMul_cons,
      Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul, Matrix.empty_vecMul, add_zero,
      zero_add,
      Matrix.smul_cons, Int.zsmul_eq_mul, mul_zero, mul_one, Matrix.smul_empty, neg_smul, mul_neg,
      Matrix.neg_cons, neg_neg, neg_zero, Matrix.neg_empty, Matrix.add_cons, add_neg_cancel,
      Matrix.empty_add_empty, Matrix.empty_mul, Equiv.symm_apply_apply, Fin.isValue,
      Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      Matrix.transpose_apply, Matrix.cons_val_one, Fin.sum_univ_four, Matrix.cons_val, zero_mul,
      one_mul,
      neg_add_cancel, neg_mul, Fin.reduceFinMk]
    ring

theorem p427_key (p : MvPolynomial (Fin 6) ℤ)
    (hp : ∀ B : Matrix (Fin 4) (Fin 4) ℤ, B.det = 1 → ∀ a b c d e f : ℤ,
      MvPolynomial.eval (fun i : Fin 6 =>
          ![(B * skew a b c d e f * B.transpose) 0 1, (B * skew a b c d e f * B.transpose) 0 2,
            (B * skew a b c d e f * B.transpose) 0 3, (B * skew a b c d e f * B.transpose) 1 2,
            (B * skew a b c d e f * B.transpose) 1 3, (B * skew a b c d e f * B.transpose) 2 3] i) p =
        MvPolynomial.eval ![a, b, c, d, e, f] p) (t b c d e f : ℤ) :
    MvPolynomial.eval ![1 + t * d, b, c, d, e, f] p =
      MvPolynomial.eval ![1, 0, 0, 0, 0, (1 + t * d) * f - b * e + c * d] p := by
  rw [p427_key1 p hp, p427_key2 p hp]
  have e1 : f - b * e + (c + t * f) * d = (1 + t * d) * f - b * e + c * d := by ring
  rw [e1]

theorem p427_line (q : MvPolynomial (Fin 6) ℤ) (b c d e f : ℤ) (hd : d ≠ 0)
    (h : ∀ t : ℤ, MvPolynomial.eval ![1 + t * d, b, c, d, e, f] q = 0) (a : ℤ) :
    MvPolynomial.eval ![a, b, c, d, e, f] q = 0 := by
  have hh : ∀ s : ℤ, Polynomial.eval s (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ),
      Polynomial.C b, Polynomial.C c, Polynomial.C d, Polynomial.C e, Polynomial.C f] q) =
      MvPolynomial.eval ![s, b, c, d, e, f] q := by
    intro s
    rw [p427_ev]
    refine congrArg (fun v : Fin 6 → ℤ => MvPolynomial.eval v q) ?_
    funext i
    fin_cases i
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, eq_intCast, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero, Polynomial.eval_X]
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, eq_intCast, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one,
        Matrix.cons_val_zero, Polynomial.eval_intCast, Int.cast_eq]
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, eq_intCast, Fin.reduceFinMk, Matrix.cons_val,
        Polynomial.eval_intCast, Int.cast_eq]
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, eq_intCast, Fin.reduceFinMk, Matrix.cons_val,
        Polynomial.eval_intCast, Int.cast_eq]
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, eq_intCast, Fin.reduceFinMk, Matrix.cons_val,
        Polynomial.eval_intCast, Int.cast_eq]
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, eq_intCast, Fin.reduceFinMk, Matrix.cons_val,
        Polynomial.eval_intCast, Int.cast_eq]
  have hz : MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ),
      Polynomial.C b, Polynomial.C c, Polynomial.C d, Polynomial.C e, Polynomial.C f] q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun t : ℤ => 1 + t * d)
    · intro x y hxy
      have h1 : x * d = y * d := add_left_cancel hxy
      exact mul_right_cancel₀ hd h1
    · intro t
      show Polynomial.eval _ _ = 0
      rw [hh]
      exact h t
  rw [← hh, hz, Polynomial.eval_zero]

end Mo100844Corrected

open OMA.S_mo_100844 Mo100844Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_100844.main := by
  intro p hp
  refine ⟨MvPolynomial.aeval ![(1 : Polynomial ℤ), 0, 0, 0, 0, Polynomial.X] p, ?_⟩
  have hg : ∀ a b c d e f : ℤ, MvPolynomial.eval ![a, b, c, d, e, f]
      (Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 5 -
        MvPolynomial.X 1 * MvPolynomial.X 4 + MvPolynomial.X 2 * MvPolynomial.X 3 :
          MvPolynomial (Fin 6) ℤ)
        (MvPolynomial.aeval ![(1 : Polynomial ℤ), 0, 0, 0, 0, Polynomial.X] p)) =
      MvPolynomial.eval ![1, 0, 0, 0, 0, a * f - b * e + c * d] p := by
    intro a b c d e f
    rw [p427_ev2, p427_ev]
    refine congrArg (fun v : Fin 6 → ℤ => MvPolynomial.eval v p) ?_
    funext i
    fin_cases i
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_add, map_sub, map_mul,
        MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val, Matrix.cons_val_one,
        Fin.zero_eta, Polynomial.eval_one]
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_add, map_sub, map_mul,
        MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val, Matrix.cons_val_one,
        Fin.mk_one, Polynomial.eval_zero]
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_add, map_sub, map_mul,
        MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val, Matrix.cons_val_one,
        Fin.reduceFinMk, Polynomial.eval_zero]
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_add, map_sub, map_mul,
        MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val, Matrix.cons_val_one,
        Fin.reduceFinMk, Polynomial.eval_zero]
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_add, map_sub, map_mul,
        MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val, Matrix.cons_val_one,
        Fin.reduceFinMk, Polynomial.eval_zero]
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_add, map_sub, map_mul,
        MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val, Matrix.cons_val_one,
        Fin.reduceFinMk, Polynomial.eval_X]
  have hall : MvPolynomial.X 3 * (p - Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 5 -
        MvPolynomial.X 1 * MvPolynomial.X 4 + MvPolynomial.X 2 * MvPolynomial.X 3 :
          MvPolynomial (Fin 6) ℤ)
        (MvPolynomial.aeval ![(1 : Polynomial ℤ), 0, 0, 0, 0, Polynomial.X] p)) = 0 := by
    apply MvPolynomial.funext
    intro v
    have hv : v = ![v 0, v 1, v 2, v 3, v 4, v 5] := by
      funext i
      fin_cases i <;> rfl
    rw [map_mul, map_zero, MvPolynomial.eval_X]
    by_cases h3 : v 3 = 0
    · rw [h3, zero_mul]
    · have hz : MvPolynomial.eval ![v 0, v 1, v 2, v 3, v 4, v 5]
          (p - Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 5 -
            MvPolynomial.X 1 * MvPolynomial.X 4 + MvPolynomial.X 2 * MvPolynomial.X 3 :
              MvPolynomial (Fin 6) ℤ)
            (MvPolynomial.aeval ![(1 : Polynomial ℤ), 0, 0, 0, 0, Polynomial.X] p)) = 0 := by
        apply p427_line _ _ _ _ _ _ h3
        intro t
        rw [map_sub, hg, p427_key p hp, sub_self]
      rw [← hv] at hz
      rw [hz, mul_zero]
  have h0 := (mul_eq_zero.mp hall).resolve_left (MvPolynomial.X_ne_zero 3)
  exact sub_eq_zero.mp h0
