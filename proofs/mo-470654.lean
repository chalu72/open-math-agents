import OMAStatements.S_mo_470654

import Mathlib

/-!
# mo-470654: Schur complement for two-terminal graphs, and the characteristic polynomial of the theta graph

Second part: det(X - pathAdj k) = S_k; for a path the explicit vectors W(j,0) = S_{k-1-j}, W(j,1) = S_j solve
(X - pathAdj k)·W = S_k·Eᵀ, with E·W = [[S_{k-1}, e],[e, S_{k-1}]]. A fraction-free Schur complement step
gives charpoly·d² = ((X·d - T)² - U²)·d with d = s_a s_b s_c, and d ≠ 0 is cancelled.
First part: a Hermitian matrix has no non-real eigenvalue; then the block determinant and inverse formulas.
-/

namespace Mo470654Corrected
open OMA.S_mo_470654 Matrix

-- MODULE 0: generic block-matrix lemmas (fraction-free Schur complement)
theorem p526_blockdet {m n R : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (K : Matrix n n R) (W : Matrix n m R) (d : R)
    (h : K * W = d • C) :
    (Matrix.fromBlocks A B C K).det * d ^ Fintype.card m = (d • A - B * W).det * K.det := by
  have e : Matrix.fromBlocks A B C K * Matrix.fromBlocks (d • (1 : Matrix m m R)) 0 (-W) 1
      = Matrix.fromBlocks (d • A - B * W) B 0 K := by
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_zero, Matrix.mul_neg, h,
      zero_add, add_neg_cancel, ← sub_eq_add_neg]
  have e2 := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul,
    Matrix.det_one, Matrix.det_one, mul_one, mul_one] at e2
  exact e2

theorem p526_pairK {m n1 n2 R : Type} [Fintype n1] [Fintype n2] [Fintype m] [CommRing R]
    (K1 : Matrix n1 n1 R) (K2 : Matrix n2 n2 R) (E1 : Matrix m n1 R) (E2 : Matrix m n2 R)
    (W1 : Matrix n1 m R) (W2 : Matrix n2 m R) (d1 d2 : R)
    (h1 : K1 * W1 = d1 • Matrix.transpose E1) (h2 : K2 * W2 = d2 • Matrix.transpose E2) :
    Matrix.fromBlocks K1 0 0 K2 * Matrix.fromRows (d2 • W1) (d1 • W2)
      = (d1 * d2) • Matrix.transpose (Matrix.fromCols E1 E2) := by
  rw [Matrix.fromBlocks_mul_fromRows, Matrix.transpose_fromCols]
  simp only [Matrix.zero_mul, smul_zero, add_zero, zero_add, Matrix.mul_smul, h1, h2, smul_smul]
  ext (i | i) j
  · simp only [Matrix.smul_apply, Matrix.fromRows_apply_inl, mul_comm d2 d1]
  · simp only [Matrix.smul_apply, Matrix.fromRows_apply_inr]

def p526_Sol {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    (K : Matrix n n R) (E : Matrix (Fin 2) n R) (d a e : R) : Prop :=
  K.det = d ∧ ∃ W : Matrix n (Fin 2) R, K * W = d • Matrix.transpose E ∧
    ∀ p q : Fin 2, (E * W) p q = if p = q then a else e

theorem p526_Sol_det {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    {K : Matrix n n R} {E : Matrix (Fin 2) n R} {d a e : R} (h : p526_Sol K E d a e) : K.det = d := by
  obtain ⟨hd, _⟩ := h
  exact hd

theorem p526_pairSol {n1 n2 R : Type} [Fintype n1] [DecidableEq n1] [Fintype n2] [DecidableEq n2] [CommRing R]
    {K1 : Matrix n1 n1 R} {K2 : Matrix n2 n2 R} {E1 : Matrix (Fin 2) n1 R} {E2 : Matrix (Fin 2) n2 R}
    {d1 a1 e1 d2 a2 e2 : R} (h1 : p526_Sol K1 E1 d1 a1 e1) (h2 : p526_Sol K2 E2 d2 a2 e2) :
    p526_Sol (Matrix.fromBlocks K1 0 0 K2) (Matrix.fromCols E1 E2) (d1 * d2)
      (d2 * a1 + d1 * a2) (d2 * e1 + d1 * e2) := by
  obtain ⟨hd1, W1, hW1, hQ1⟩ := h1
  obtain ⟨hd2, W2, hW2, hQ2⟩ := h2
  unfold p526_Sol
  refine ⟨?_, Matrix.fromRows (d2 • W1) (d1 • W2), p526_pairK K1 K2 E1 E2 W1 W2 d1 d2 hW1 hW2, ?_⟩
  · rw [Matrix.det_fromBlocks_zero₁₂, hd1, hd2]
  · intro p q
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_smul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, hQ1 p q, hQ2 p q, smul_eq_mul, smul_eq_mul]
    split_ifs <;> rfl

theorem p526_final {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    {K : Matrix n n R} {E : Matrix (Fin 2) n R} {d a e : R} (h : p526_Sol K E d a e)
    (A : Matrix (Fin 2) (Fin 2) R) (x y : R) (h00 : d * A 0 0 - a = x) (h11 : d * A 1 1 - a = x)
    (h01 : d * A 0 1 - e = y) (h10 : d * A 1 0 - e = y) :
    (Matrix.fromBlocks A (-E) (-(Matrix.transpose E)) K).det * d ^ 2 = (x ^ 2 - y ^ 2) * d := by
  obtain ⟨hd, W, hW, hQ⟩ := h
  have hW' : K * (-W) = d • (-(Matrix.transpose E)) := by rw [Matrix.mul_neg, hW, smul_neg]
  have key := p526_blockdet A (-E) (-(Matrix.transpose E)) K (-W) d hW'
  have q00 : (E * W) 0 0 = a := (hQ 0 0).trans (if_pos rfl)
  have q11 : (E * W) 1 1 = a := (hQ 1 1).trans (if_pos rfl)
  have q01 : (E * W) 0 1 = e := (hQ 0 1).trans (if_neg (by decide))
  have q10 : (E * W) 1 0 = e := (hQ 1 0).trans (if_neg (by decide))
  rw [Fintype.card_fin, hd, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.det_fin_two] at key
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, q00, q11, q01, q10, h00, h11, h01, h10] at key
  rw [key]
  ring

-- MODULE 1: entries of the characteristic matrix of a path and its tridiagonal row sums
theorem p526_S_rec (n : ℤ) :
    Polynomial.Chebyshev.S ℤ (n + 1)
      = Polynomial.X * Polynomial.Chebyshev.S ℤ n - Polynomial.Chebyshev.S ℤ (n - 1) := by
  have h := Polynomial.Chebyshev.S_add_two ℤ (n - 1)
  rw [show n - 1 + 2 = n + 1 by ring, show n - 1 + 1 = n by ring] at h
  exact h

theorem p526_Sidx {a b : ℤ} (h : a = b) : Polynomial.Chebyshev.S ℤ a = Polynomial.Chebyshev.S ℤ b := by
  rw [h]

theorem p526_cm_apply (k : ℕ) (i j : Fin k) :
    Matrix.charmatrix (pathAdj k) i j
      = (if (i : ℕ) = (j : ℕ) then (Polynomial.X : Polynomial ℤ) else 0)
        - (if (i : ℕ) + 1 = (j : ℕ) then 1 else 0) - (if (j : ℕ) + 1 = (i : ℕ) then 1 else 0) := by
  rw [Matrix.charmatrix_apply, Matrix.diagonal_apply]
  simp only [pathAdj, Fin.ext_iff]
  split_ifs <;> first | omega | simp only [Polynomial.C_1, Polynomial.C_0, sub_zero, zero_sub]

theorem p526_cm_val (k : ℕ) (i j : Fin k) (a b : ℕ) (ha : (i : ℕ) = a) (hb : (j : ℕ) = b) :
    Matrix.charmatrix (pathAdj k) i j
      = (if a = b then (Polynomial.X : Polynomial ℤ) else 0)
        - (if a + 1 = b then 1 else 0) - (if b + 1 = a then 1 else 0) := by
  subst ha hb
  exact p526_cm_apply k i j

theorem p526_sum_pred (k i : ℕ) (hi : i < k) (g : ℕ → Polynomial ℤ) :
    ∑ j ∈ Finset.range k, (if j + 1 = i then g j else 0) = if 1 ≤ i then g (i - 1) else 0 := by
  by_cases h : 1 ≤ i
  · rw [if_pos h, Finset.sum_eq_single (i - 1)]
    · exact if_pos (by omega)
    · intro j _ hj
      exact if_neg (by omega)
    · intro hn
      exact absurd (Finset.mem_range.mpr (by omega)) hn
  · rw [if_neg h]
    exact Finset.sum_eq_zero (fun j _ => if_neg (by omega))

theorem p526_trisum (k : ℕ) (i : Fin k) (g : ℕ → Polynomial ℤ) :
    ∑ j : Fin k, Matrix.charmatrix (pathAdj k) i j * g (j : ℕ)
      = Polynomial.X * g (i : ℕ) - (if (i : ℕ) + 1 < k then g ((i : ℕ) + 1) else 0)
        - (if 1 ≤ (i : ℕ) then g ((i : ℕ) - 1) else 0) := by
  have hi := i.isLt
  have h0 : ∑ j : Fin k, Matrix.charmatrix (pathAdj k) i j * g (j : ℕ)
      = ∑ j ∈ Finset.range k, ((if (i : ℕ) = j then (Polynomial.X : Polynomial ℤ) else 0)
        - (if (i : ℕ) + 1 = j then 1 else 0) - (if j + 1 = (i : ℕ) then 1 else 0)) * g j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => ((if (i : ℕ) = j then (Polynomial.X : Polynomial ℤ) else 0)
        - (if (i : ℕ) + 1 = j then 1 else 0) - (if j + 1 = (i : ℕ) then 1 else 0)) * g j) k]
    exact Finset.sum_congr rfl (fun j _ => by rw [p526_cm_apply])
  rw [h0]
  simp only [sub_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq, p526_sum_pred k (i : ℕ) hi g, if_pos (Finset.mem_range.mpr hi)]
  simp only [Finset.mem_range]

-- MODULE 2: the tridiagonal determinant det (X - pathAdj k) = S_k
theorem p526_det_rec (k : ℕ) :
    (Matrix.charmatrix (pathAdj (k + 2))).det
      = Polynomial.X * (Matrix.charmatrix (pathAdj (k + 1))).det - (Matrix.charmatrix (pathAdj k)).det := by
  have hm0 : (Matrix.charmatrix (pathAdj (k + 2))).submatrix Fin.succ (Fin.succAbove 0)
      = Matrix.charmatrix (pathAdj (k + 1)) := by
    refine Matrix.ext (fun i j => ?_)
    rw [Matrix.submatrix_apply, p526_cm_val (k + 2) (Fin.succ i) (Fin.succAbove 0 j) ((i : ℕ) + 1) ((j : ℕ) + 1)
      (by rw [Fin.val_succ]) (by rw [Fin.succAbove_zero, Fin.val_succ]), p526_cm_apply (k + 1) i j]
    split_ifs <;> first | contradiction | omega | rfl
  have hN : ((Matrix.charmatrix (pathAdj (k + 2))).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).det
      = - (Matrix.charmatrix (pathAdj k)).det := by
    have hm : ((Matrix.charmatrix (pathAdj (k + 2))).submatrix Fin.succ
        (Fin.succAbove (Fin.succ 0))).submatrix (Fin.succAbove 0) Fin.succ = Matrix.charmatrix (pathAdj k) := by
      refine Matrix.ext (fun i j => ?_)
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply,
        p526_cm_val (k + 2) (Fin.succ (Fin.succAbove 0 i)) (Fin.succAbove (Fin.succ 0) (Fin.succ j))
          ((i : ℕ) + 1 + 1) ((j : ℕ) + 1 + 1) (by rw [Fin.succAbove_zero, Fin.val_succ, Fin.val_succ])
          (by rw [Fin.succ_succAbove_succ, Fin.succAbove_zero, Fin.val_succ, Fin.val_succ]),
        p526_cm_apply k i j]
      split_ifs <;> first | contradiction | omega | rfl
    have h00 : ((Matrix.charmatrix (pathAdj (k + 2))).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))) 0 0
        = -1 := by
      rw [Matrix.submatrix_apply, p526_cm_val (k + 2) (Fin.succ 0) (Fin.succAbove (Fin.succ 0) 0) (0 + 1) 0
        (by rw [Fin.val_succ, Fin.val_zero]) (by rw [Fin.succ_succAbove_zero, Fin.val_zero])]
      split_ifs <;> first | contradiction | omega | ring
    have hr : ∀ i : Fin k,
        ((Matrix.charmatrix (pathAdj (k + 2))).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))) (Fin.succ i) 0
          = 0 := by
      intro i
      rw [Matrix.submatrix_apply, p526_cm_val (k + 2) (Fin.succ (Fin.succ i)) (Fin.succAbove (Fin.succ 0) 0) ((i : ℕ) + 1 + 1) 0
        (by rw [Fin.val_succ, Fin.val_succ]) (by rw [Fin.succ_succAbove_zero, Fin.val_zero])]
      split_ifs <;> first | contradiction | omega | ring
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp only [hm, h00, hr, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero]
    ring
  have a00 : Matrix.charmatrix (pathAdj (k + 2)) 0 0 = Polynomial.X := by
    rw [p526_cm_val (k + 2) 0 0 0 0 (by rw [Fin.val_zero]) (by rw [Fin.val_zero])]
    split_ifs <;> first | contradiction | omega | ring
  have a01 : Matrix.charmatrix (pathAdj (k + 2)) 0 (Fin.succ 0) = -1 := by
    rw [p526_cm_val (k + 2) 0 (Fin.succ 0) 0 (0 + 1) (by rw [Fin.val_zero]) (by rw [Fin.val_succ, Fin.val_zero])]
    split_ifs <;> first | contradiction | omega | ring
  have ar : ∀ i : Fin k, Matrix.charmatrix (pathAdj (k + 2)) 0 (Fin.succ (Fin.succ i)) = 0 := by
    intro i
    rw [p526_cm_val (k + 2) 0 (Fin.succ (Fin.succ i)) 0 ((i : ℕ) + 1 + 1) (by rw [Fin.val_zero])
      (by rw [Fin.val_succ, Fin.val_succ])]
    split_ifs <;> first | contradiction | omega | ring
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [hm0, hN, a00, a01, ar, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero,
    Fin.val_succ, pow_zero, zero_add, pow_one]
  ring

theorem p526_det (k : ℕ) :
    (Matrix.charmatrix (pathAdj k)).det = Polynomial.Chebyshev.S ℤ (k : ℤ) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · rw [Matrix.det_isEmpty, Nat.cast_zero, Polynomial.Chebyshev.S_zero]
    · have e : Polynomial.Chebyshev.S ℤ ((0 + 1 : ℕ) : ℤ) = Polynomial.X := by
        rw [show ((0 + 1 : ℕ) : ℤ) = 1 by norm_num]
        exact Polynomial.Chebyshev.S_one ℤ
      rw [e, Matrix.det_fin_one, p526_cm_val (0 + 1) 0 0 0 0 (by rw [Fin.val_zero]) (by rw [Fin.val_zero])]
      split_ifs <;> first | contradiction | omega | ring
    · rw [p526_det_rec k, ih (k + 1) (by omega), ih k (by omega),
        show ((k + 1 + 1 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring,
        show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring,
        Polynomial.Chebyshev.S_add_two ℤ (k : ℤ)]

-- MODULE 3: explicit solution of the path system (X - pathAdj k) W = S_k (ends k)ᵀ and the products (ends k) W
theorem p526_KW0 (k : ℕ) (i : Fin k) :
    ∑ j : Fin k, Matrix.charmatrix (pathAdj k) i j * Polynomial.Chebyshev.S ℤ ((k : ℤ) - 1 - ((j : ℕ) : ℤ))
      = Polynomial.Chebyshev.S ℤ (k : ℤ) * Polynomial.C (if (i : ℕ) = 0 then (1 : ℤ) else 0) := by
  have hi := i.isLt
  have ht := p526_trisum k i (fun n => Polynomial.Chebyshev.S ℤ ((k : ℤ) - 1 - (n : ℤ)))
  beta_reduce at ht
  rw [ht]
  have hA : (if (i : ℕ) + 1 < k then Polynomial.Chebyshev.S ℤ ((k : ℤ) - 1 - (((i : ℕ) + 1 : ℕ) : ℤ)) else 0)
      = Polynomial.Chebyshev.S ℤ ((k : ℤ) - 1 - ((i : ℕ) : ℤ) - 1) := by
    split_ifs with h
    · exact p526_Sidx (by omega)
    · rw [show (k : ℤ) - 1 - ((i : ℕ) : ℤ) - 1 = -1 by omega, Polynomial.Chebyshev.S_neg_one]
  have hr := p526_S_rec ((k : ℤ) - 1 - ((i : ℕ) : ℤ))
  rw [hA]
  by_cases h0 : (i : ℕ) = 0
  · rw [if_neg (show ¬ 1 ≤ (i : ℕ) by omega), if_pos h0, Polynomial.C_1, mul_one, sub_zero, ← hr]
    exact p526_Sidx (by omega)
  · rw [if_pos (show 1 ≤ (i : ℕ) by omega), if_neg h0, Polynomial.C_0, mul_zero,
      p526_Sidx (show (k : ℤ) - 1 - (((i : ℕ) - 1 : ℕ) : ℤ) = (k : ℤ) - 1 - ((i : ℕ) : ℤ) + 1 by omega), hr]
    ring

theorem p526_KW1 (k : ℕ) (i : Fin k) :
    ∑ j : Fin k, Matrix.charmatrix (pathAdj k) i j * Polynomial.Chebyshev.S ℤ ((j : ℕ) : ℤ)
      = Polynomial.Chebyshev.S ℤ (k : ℤ) * Polynomial.C (if (i : ℕ) + 1 = k then (1 : ℤ) else 0) := by
  have hi := i.isLt
  have ht := p526_trisum k i (fun n => Polynomial.Chebyshev.S ℤ (n : ℤ))
  beta_reduce at ht
  rw [ht]
  have hB : (if 1 ≤ (i : ℕ) then Polynomial.Chebyshev.S ℤ ((((i : ℕ) - 1 : ℕ)) : ℤ) else 0)
      = Polynomial.Chebyshev.S ℤ (((i : ℕ) : ℤ) - 1) := by
    split_ifs with h
    · exact p526_Sidx (by omega)
    · rw [show ((i : ℕ) : ℤ) - 1 = -1 by omega, Polynomial.Chebyshev.S_neg_one]
  have hr := p526_S_rec ((i : ℕ) : ℤ)
  rw [hB]
  by_cases h1 : (i : ℕ) + 1 = k
  · rw [if_neg (show ¬ (i : ℕ) + 1 < k by omega), if_pos h1, Polynomial.C_1, mul_one, sub_zero, ← hr]
    exact p526_Sidx (by omega)
  · rw [if_pos (show (i : ℕ) + 1 < k by omega), if_neg h1, Polynomial.C_0, mul_zero,
      p526_Sidx (show ((((i : ℕ) + 1 : ℕ)) : ℤ) = ((i : ℕ) : ℤ) + 1 by omega), hr]
    ring

theorem p526_ends0 (k : ℕ) (j : Fin k) : ends k 0 j = if (j : ℕ) = 0 then 1 else 0 := by
  have h : ((0 : Fin 2) = 0 ∧ (j : ℕ) = 0 ∨ (0 : Fin 2) = 1 ∧ (j : ℕ) + 1 = k) ↔ (j : ℕ) = 0 := by
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact h
      · exact absurd h (by decide)
    · intro h
      exact Or.inl ⟨rfl, h⟩
  exact if_congr h rfl rfl

theorem p526_ends1 (k : ℕ) (j : Fin k) : ends k 1 j = if (j : ℕ) + 1 = k then 1 else 0 := by
  have h : ((1 : Fin 2) = 0 ∧ (j : ℕ) = 0 ∨ (1 : Fin 2) = 1 ∧ (j : ℕ) + 1 = k) ↔ (j : ℕ) + 1 = k := by
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact absurd h (by decide)
      · exact h
    · intro h
      exact Or.inr ⟨rfl, h⟩
  exact if_congr h rfl rfl

theorem p526_sumfirst (k : ℕ) (g : ℕ → Polynomial ℤ) :
    ∑ j : Fin k, Polynomial.C (ends k 0 j) * g (j : ℕ) = if k = 0 then 0 else g 0 := by
  have h : ∑ j : Fin k, Polynomial.C (ends k 0 j) * g (j : ℕ)
      = ∑ j ∈ Finset.range k, (if j = 0 then g j else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if j = 0 then g j else 0) k]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [p526_ends0]
    split_ifs <;> simp only [Polynomial.C_1, Polynomial.C_0, one_mul, zero_mul]
  rw [h]
  by_cases hk : k = 0
  · rw [if_pos hk, hk, Finset.range_zero, Finset.sum_empty]
  · rw [if_neg hk, Finset.sum_eq_single 0]
    · exact if_pos rfl
    · intro j _ hj
      exact if_neg hj
    · intro hn
      exact absurd (Finset.mem_range.mpr (by omega)) hn

theorem p526_sumlast (k : ℕ) (g : ℕ → Polynomial ℤ) :
    ∑ j : Fin k, Polynomial.C (ends k 1 j) * g (j : ℕ) = if k = 0 then 0 else g (k - 1) := by
  have h : ∑ j : Fin k, Polynomial.C (ends k 1 j) * g (j : ℕ)
      = ∑ j ∈ Finset.range k, (if j + 1 = k then g j else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if j + 1 = k then g j else 0) k]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [p526_ends1]
    split_ifs <;> simp only [Polynomial.C_1, Polynomial.C_0, one_mul, zero_mul]
  rw [h]
  by_cases hk : k = 0
  · rw [if_pos hk, hk, Finset.range_zero, Finset.sum_empty]
  · rw [if_neg hk, Finset.sum_eq_single (k - 1)]
    · exact if_pos (by omega)
    · intro j _ hj
      exact if_neg (by omega)
    · intro hn
      exact absurd (Finset.mem_range.mpr (by omega)) hn

theorem p526_pathSol (k : ℕ) :
    p526_Sol (Matrix.charmatrix (pathAdj k)) ((ends k).map Polynomial.C) (Polynomial.Chebyshev.S ℤ (k : ℤ))
      (Polynomial.Chebyshev.S ℤ ((k : ℤ) - 1)) (if k = 0 then 0 else 1) := by
  obtain ⟨W, w0, w1⟩ : ∃ W : Matrix (Fin k) (Fin 2) (Polynomial ℤ),
      (∀ j : Fin k, W j 0 = Polynomial.Chebyshev.S ℤ ((k : ℤ) - 1 - ((j : ℕ) : ℤ))) ∧
      (∀ j : Fin k, W j 1 = Polynomial.Chebyshev.S ℤ ((j : ℕ) : ℤ)) :=
    ⟨fun j p => if p = 0 then Polynomial.Chebyshev.S ℤ ((k : ℤ) - 1 - ((j : ℕ) : ℤ))
        else Polynomial.Chebyshev.S ℤ ((j : ℕ) : ℤ), fun j => if_pos rfl, fun j => if_neg (by decide)⟩
  unfold p526_Sol
  refine ⟨p526_det k, W, ?_, ?_⟩
  · refine Matrix.ext (fun i p => ?_)
    revert p
    rw [Fin.forall_fin_two]
    constructor
    · rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.map_apply, smul_eq_mul,
        p526_ends0]
      simp only [w0]
      exact p526_KW0 k i
    · rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.map_apply, smul_eq_mul,
        p526_ends1]
      simp only [w1]
      exact p526_KW1 k i
  · rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [Matrix.mul_apply, if_pos (rfl : (0 : Fin 2) = 0)]
      simp only [Matrix.map_apply, w0]
      rw [p526_sumfirst k (fun n => Polynomial.Chebyshev.S ℤ ((k : ℤ) - 1 - (n : ℤ)))]
      split_ifs with hk
      · rw [show (k : ℤ) - 1 = -1 by omega, Polynomial.Chebyshev.S_neg_one]
      · exact p526_Sidx (by omega)
    · rw [Matrix.mul_apply, if_neg (show ¬ (0 : Fin 2) = 1 by decide)]
      simp only [Matrix.map_apply, w1]
      rw [p526_sumfirst k (fun n => Polynomial.Chebyshev.S ℤ (n : ℤ))]
      split_ifs with hk
      · rfl
      · rw [Nat.cast_zero, Polynomial.Chebyshev.S_zero]
    · rw [Matrix.mul_apply, if_neg (show ¬ (1 : Fin 2) = 0 by decide)]
      simp only [Matrix.map_apply, w0]
      rw [p526_sumlast k (fun n => Polynomial.Chebyshev.S ℤ ((k : ℤ) - 1 - (n : ℤ)))]
      split_ifs with hk
      · rfl
      · rw [show (k : ℤ) - 1 - ((k - 1 : ℕ) : ℤ) = 0 by omega, Polynomial.Chebyshev.S_zero]
    · rw [Matrix.mul_apply, if_pos (rfl : (1 : Fin 2) = 1)]
      simp only [Matrix.map_apply, w1]
      rw [p526_sumlast k (fun n => Polynomial.Chebyshev.S ℤ (n : ℤ))]
      split_ifs with hk
      · rw [show (k : ℤ) - 1 = -1 by omega, Polynomial.Chebyshev.S_neg_one]
      · exact p526_Sidx (by omega)

-- MODULE 4: the characteristic polynomial of the theta graph
theorem p526_ind (a : ℕ) (ha : 1 ≤ a) :
    ∃ i : Polynomial ℤ, Polynomial.C (if a = 1 then (1 : ℤ) else 0) = i ∧
      (if a - 1 = 0 then (0 : Polynomial ℤ) else 1) = 1 - i ∧
      i * Polynomial.Chebyshev.S ℤ ((a : ℤ) - 1) = i := by
  by_cases h : a = 1
  · refine ⟨1, ?_, ?_, ?_⟩
    · rw [if_pos h, Polynomial.C_1]
    · rw [if_pos (show a - 1 = 0 by omega), sub_self]
    · rw [show (a : ℤ) - 1 = 0 by omega, Polynomial.Chebyshev.S_zero, one_mul]
  · refine ⟨0, ?_, ?_, ?_⟩
    · rw [if_neg h, Polynomial.C_0]
    · rw [if_neg (show ¬ a - 1 = 0 by omega), sub_zero]
    · rw [zero_mul]

theorem p526_theta (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (thetaAdj a b c).charpoly * (Polynomial.Chebyshev.S ℤ ((a : ℤ) - 1) * Polynomial.Chebyshev.S ℤ ((b : ℤ) - 1)
        * Polynomial.Chebyshev.S ℤ ((c : ℤ) - 1)) =
      (Polynomial.X * (Polynomial.Chebyshev.S ℤ ((a : ℤ) - 1) * Polynomial.Chebyshev.S ℤ ((b : ℤ) - 1)
          * Polynomial.Chebyshev.S ℤ ((c : ℤ) - 1))
        - (Polynomial.Chebyshev.S ℤ ((a : ℤ) - 2) * Polynomial.Chebyshev.S ℤ ((b : ℤ) - 1)
            * Polynomial.Chebyshev.S ℤ ((c : ℤ) - 1)
          + Polynomial.Chebyshev.S ℤ ((a : ℤ) - 1) * Polynomial.Chebyshev.S ℤ ((b : ℤ) - 2)
            * Polynomial.Chebyshev.S ℤ ((c : ℤ) - 1)
          + Polynomial.Chebyshev.S ℤ ((a : ℤ) - 1) * Polynomial.Chebyshev.S ℤ ((b : ℤ) - 1)
            * Polynomial.Chebyshev.S ℤ ((c : ℤ) - 2))) ^ 2
        - (Polynomial.Chebyshev.S ℤ ((b : ℤ) - 1) * Polynomial.Chebyshev.S ℤ ((c : ℤ) - 1)
          + Polynomial.Chebyshev.S ℤ ((a : ℤ) - 1) * Polynomial.Chebyshev.S ℤ ((c : ℤ) - 1)
          + Polynomial.Chebyshev.S ℤ ((a : ℤ) - 1) * Polynomial.Chebyshev.S ℤ ((b : ℤ) - 1)) ^ 2 := by
  have Pa := p526_pathSol (a - 1)
  have Pb := p526_pathSol (b - 1)
  have Pc := p526_pathSol (c - 1)
  rw [show ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 by omega, show (a : ℤ) - 1 - 1 = (a : ℤ) - 2 by ring] at Pa
  rw [show ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 by omega, show (b : ℤ) - 1 - 1 = (b : ℤ) - 2 by ring] at Pb
  rw [show ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 by omega, show (c : ℤ) - 1 - 1 = (c : ℤ) - 2 by ring] at Pc
  have hsa : Polynomial.Chebyshev.S ℤ ((a : ℤ) - 1) ≠ 0 := by
    rw [← p526_Sol_det Pa]
    exact (Matrix.charpoly_monic (pathAdj (a - 1))).ne_zero
  have hsb : Polynomial.Chebyshev.S ℤ ((b : ℤ) - 1) ≠ 0 := by
    rw [← p526_Sol_det Pb]
    exact (Matrix.charpoly_monic (pathAdj (b - 1))).ne_zero
  have hsc : Polynomial.Chebyshev.S ℤ ((c : ℤ) - 1) ≠ 0 := by
    rw [← p526_Sol_det Pc]
    exact (Matrix.charpoly_monic (pathAdj (c - 1))).ne_zero
  have P := p526_pairSol Pa (p526_pairSol Pb Pc)
  obtain ⟨ia, hia1, hia2, hia3⟩ := p526_ind a ha
  obtain ⟨ib, hib1, hib2, hib3⟩ := p526_ind b hb
  obtain ⟨ic, hic1, hic2, hic3⟩ := p526_ind c hc
  rw [hia2, hib2, hic2] at P
  obtain ⟨A0, hA0⟩ : ∃ A0 : Matrix (Fin 2) (Fin 2) ℤ, A0 = Matrix.of (fun p q : Fin 2 => if p = q then (0 : ℤ) else
      (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) + (if c = 1 then 1 else 0)) := ⟨_, rfl⟩
  have hcm : Matrix.charmatrix (thetaAdj a b c)
      = Matrix.fromBlocks (Matrix.charmatrix A0)
          (-(Matrix.fromCols ((ends (a - 1)).map Polynomial.C)
            (Matrix.fromCols ((ends (b - 1)).map Polynomial.C) ((ends (c - 1)).map Polynomial.C))))
          (-(Matrix.transpose (Matrix.fromCols ((ends (a - 1)).map Polynomial.C)
            (Matrix.fromCols ((ends (b - 1)).map Polynomial.C) ((ends (c - 1)).map Polynomial.C)))))
          (Matrix.fromBlocks (Matrix.charmatrix (pathAdj (a - 1))) 0 0
            (Matrix.fromBlocks (Matrix.charmatrix (pathAdj (b - 1))) 0 0 (Matrix.charmatrix (pathAdj (c - 1))))) := by
    have hth : thetaAdj a b c = Matrix.fromBlocks A0
        (Matrix.fromCols (ends (a - 1)) (Matrix.fromCols (ends (b - 1)) (ends (c - 1))))
        (Matrix.transpose (Matrix.fromCols (ends (a - 1)) (Matrix.fromCols (ends (b - 1)) (ends (c - 1)))))
        (Matrix.fromBlocks (pathAdj (a - 1)) 0 0 (Matrix.fromBlocks (pathAdj (b - 1)) 0 0 (pathAdj (c - 1)))) := by
      subst hA0
      rfl
    rw [hth]
    simp only [Matrix.charmatrix_fromBlocks, Matrix.fromCols_map, Matrix.transpose_map,
      Matrix.map_zero _ Polynomial.C_0, neg_zero]
  have hm : Polynomial.C ((if a = 1 then (1 : ℤ) else 0) + (if b = 1 then 1 else 0) + (if c = 1 then 1 else 0))
      = ia + ib + ic := by
    rw [Polynomial.C_add, Polynomial.C_add, hia1, hib1, hic1]
  have z00 : A0 0 0 = 0 := by
    rw [hA0]
    show (if (0 : Fin 2) = 0 then (0 : ℤ) else
      (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) + (if c = 1 then 1 else 0)) = 0
    exact if_pos rfl
  have z11 : A0 1 1 = 0 := by
    rw [hA0]
    show (if (1 : Fin 2) = 1 then (0 : ℤ) else
      (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) + (if c = 1 then 1 else 0)) = 0
    exact if_pos rfl
  have z01 : A0 0 1 = (if a = 1 then (1 : ℤ) else 0) + (if b = 1 then 1 else 0) + (if c = 1 then 1 else 0) := by
    rw [hA0]
    show (if (0 : Fin 2) = 1 then (0 : ℤ) else
      (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) + (if c = 1 then 1 else 0)) =
      (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) + (if c = 1 then 1 else 0)
    exact if_neg (by decide)
  have z10 : A0 1 0 = (if a = 1 then (1 : ℤ) else 0) + (if b = 1 then 1 else 0) + (if c = 1 then 1 else 0) := by
    rw [hA0]
    show (if (1 : Fin 2) = 0 then (0 : ℤ) else
      (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) + (if c = 1 then 1 else 0)) =
      (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) + (if c = 1 then 1 else 0)
    exact if_neg (by decide)
  have c00 : Matrix.charmatrix A0 0 0 = Polynomial.X := by
    rw [Matrix.charmatrix_apply_eq, z00, Polynomial.C_0, sub_zero]
  have c11 : Matrix.charmatrix A0 1 1 = Polynomial.X := by
    rw [Matrix.charmatrix_apply_eq, z11, Polynomial.C_0, sub_zero]
  have c01 : Matrix.charmatrix A0 0 1 = -(ia + ib + ic) := by
    rw [Matrix.charmatrix_apply_ne A0 0 1 (by decide), z01, hm]
  have c10 : Matrix.charmatrix A0 1 0 = -(ia + ib + ic) := by
    rw [Matrix.charmatrix_apply_ne A0 1 0 (by decide), z10, hm]
  have key := p526_final P (Matrix.charmatrix A0)
    (Polynomial.X * (Polynomial.Chebyshev.S ℤ ((a : ℤ) - 1) * Polynomial.Chebyshev.S ℤ ((b : ℤ) - 1)
          * Polynomial.Chebyshev.S ℤ ((c : ℤ) - 1))
        - (Polynomial.Chebyshev.S ℤ ((a : ℤ) - 2) * Polynomial.Chebyshev.S ℤ ((b : ℤ) - 1)
            * Polynomial.Chebyshev.S ℤ ((c : ℤ) - 1)
          + Polynomial.Chebyshev.S ℤ ((a : ℤ) - 1) * Polynomial.Chebyshev.S ℤ ((b : ℤ) - 2)
            * Polynomial.Chebyshev.S ℤ ((c : ℤ) - 1)
          + Polynomial.Chebyshev.S ℤ ((a : ℤ) - 1) * Polynomial.Chebyshev.S ℤ ((b : ℤ) - 1)
            * Polynomial.Chebyshev.S ℤ ((c : ℤ) - 2)))
    (-(Polynomial.Chebyshev.S ℤ ((b : ℤ) - 1) * Polynomial.Chebyshev.S ℤ ((c : ℤ) - 1)
          + Polynomial.Chebyshev.S ℤ ((a : ℤ) - 1) * Polynomial.Chebyshev.S ℤ ((c : ℤ) - 1)
          + Polynomial.Chebyshev.S ℤ ((a : ℤ) - 1) * Polynomial.Chebyshev.S ℤ ((b : ℤ) - 1)))
    (by rw [c00]; ring) (by rw [c11]; ring)
    (by rw [c01]
        linear_combination (-(Polynomial.Chebyshev.S ℤ ((b : ℤ) - 1) * Polynomial.Chebyshev.S ℤ ((c : ℤ) - 1))) * hia3
          - (Polynomial.Chebyshev.S ℤ ((a : ℤ) - 1) * Polynomial.Chebyshev.S ℤ ((c : ℤ) - 1)) * hib3
          - (Polynomial.Chebyshev.S ℤ ((a : ℤ) - 1) * Polynomial.Chebyshev.S ℤ ((b : ℤ) - 1)) * hic3)
    (by rw [c10]
        linear_combination (-(Polynomial.Chebyshev.S ℤ ((b : ℤ) - 1) * Polynomial.Chebyshev.S ℤ ((c : ℤ) - 1))) * hia3
          - (Polynomial.Chebyshev.S ℤ ((a : ℤ) - 1) * Polynomial.Chebyshev.S ℤ ((c : ℤ) - 1)) * hib3
          - (Polynomial.Chebyshev.S ℤ ((a : ℤ) - 1) * Polynomial.Chebyshev.S ℤ ((b : ℤ) - 1)) * hic3)
  rw [← hcm] at key
  have hD : Polynomial.Chebyshev.S ℤ ((a : ℤ) - 1) * (Polynomial.Chebyshev.S ℤ ((b : ℤ) - 1)
      * Polynomial.Chebyshev.S ℤ ((c : ℤ) - 1)) ≠ 0 := mul_ne_zero hsa (mul_ne_zero hsb hsc)
  apply mul_right_cancel₀ hD
  unfold Matrix.charpoly
  linear_combination key

-- MODULE 5: the present statement (first conjunct): Schur complement of a non-real pencil of a Hermitian matrix
theorem p526_herm (n : Type) [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (hM : M.IsHermitian) (z : ℂ)
    (hz : z.im ≠ 0) : IsUnit (Matrix.scalar n z - M).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hmv⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr h0
  have h1 : Matrix.mulVec M v = z • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hmv
    rw [← hmv]
    funext i
    rw [Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  have hn : star v ⬝ᵥ v = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    unfold dotProduct
    exact Finset.sum_congr rfl (fun i _ => Complex.normSq_eq_conj_mul_self.symm)
  have hn0 : star v ⬝ᵥ v ≠ 0 := by
    intro h
    rw [hn, Complex.ofReal_eq_zero,
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (v i))] at h
    exact hv (funext (fun i => Complex.normSq_eq_zero.mp (h i (Finset.mem_univ i))))
  have h2 : star v ⬝ᵥ Matrix.mulVec M v = z * (star v ⬝ᵥ v) := by
    rw [h1, dotProduct_smul, smul_eq_mul]
  have h3 : star (star v ⬝ᵥ Matrix.mulVec M v) = star v ⬝ᵥ Matrix.mulVec M v := by
    rw [← Matrix.star_dotProduct_star, star_star, Matrix.star_mulVec, hM.eq, ← Matrix.dotProduct_mulVec]
  have h4 : star (star v ⬝ᵥ v) = star v ⬝ᵥ v := by
    rw [hn]
    exact Complex.conj_ofReal _
  have h5 := congrArg star h2
  rw [h3, star_mul', h4] at h5
  have h7 : z = star z := mul_right_cancel₀ hn0 (h2.symm.trans h5)
  exact hz (Complex.conj_eq_iff_im.mp h7.symm)

theorem p526_first (I : Type) [Fintype I] [DecidableEq I] (D : Matrix I I ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ)
    (E : Matrix (Fin 2) I ℂ) (hD : D.IsHermitian) (hH : H.IsHermitian) (z : ℂ) (hz : z.im ≠ 0) :
    IsUnit (pencil z D) ∧ IsUnit (pencil z H - (-E) * (pencil z D)⁻¹ * (-E.conjTranspose)) ∧
      (Matrix.fromBlocks (pencil z H) (-E) (-E.conjTranspose) (pencil z D)).det
        = (pencil z D).det * (pencil z H - (-E) * (pencil z D)⁻¹ * (-E.conjTranspose)).det ∧
      (Matrix.fromBlocks (pencil z H) (-E) (-E.conjTranspose) (pencil z D))⁻¹
        = Matrix.fromBlocks (pencil z H - (-E) * (pencil z D)⁻¹ * (-E.conjTranspose))⁻¹
          (-((pencil z H - (-E) * (pencil z D)⁻¹ * (-E.conjTranspose))⁻¹ * (-E) * (pencil z D)⁻¹))
          (-((pencil z D)⁻¹ * (-E.conjTranspose) * (pencil z H - (-E) * (pencil z D)⁻¹ * (-E.conjTranspose))⁻¹))
          ((pencil z D)⁻¹ + (pencil z D)⁻¹ * (-E.conjTranspose)
            * (pencil z H - (-E) * (pencil z D)⁻¹ * (-E.conjTranspose))⁻¹ * (-E) * (pencil z D)⁻¹) := by
  have hK : IsUnit (pencil z D).det := p526_herm I D hD z hz
  have hP : IsUnit (Matrix.fromBlocks (pencil z H) (-E) (-E.conjTranspose) (pencil z D)).det := by
    have e : Matrix.fromBlocks (pencil z H) (-E) (-E.conjTranspose) (pencil z D)
        = Matrix.scalar (Fin 2 ⊕ I) z - Matrix.fromBlocks H E E.conjTranspose D := by
      ext (i | i) (j | j) <;>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.neg_apply, pencil, Matrix.scalar_apply,
          Matrix.diagonal_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, zero_sub]
    rw [e]
    exact p526_herm (Fin 2 ⊕ I) _ (Matrix.IsHermitian.fromBlocks hH rfl hD) z hz
  let iK : Invertible (pencil z D) := Matrix.invertibleOfIsUnitDet _ hK
  have hdet := Matrix.det_fromBlocks₂₂ (pencil z H) (-E) (-E.conjTranspose) (pencil z D)
  rw [Matrix.invOf_eq_nonsing_inv] at hdet
  have hS : IsUnit (pencil z H - (-E) * (pencil z D)⁻¹ * (-E.conjTranspose)).det := by
    have hP2 := hP
    rw [hdet] at hP2
    exact isUnit_of_mul_isUnit_right hP2
  let iS : Invertible (pencil z H - (-E) * ⅟(pencil z D) * (-E.conjTranspose)) :=
    Matrix.invertibleOfIsUnitDet _ (by rw [Matrix.invOf_eq_nonsing_inv]; exact hS)
  let iP : Invertible (Matrix.fromBlocks (pencil z H) (-E) (-E.conjTranspose) (pencil z D)) :=
    Matrix.invertibleOfIsUnitDet _ hP
  have hinv := Matrix.invOf_fromBlocks₂₂_eq (pencil z H) (-E) (-E.conjTranspose) (pencil z D)
  simp only [Matrix.invOf_eq_nonsing_inv] at hinv
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hK, (Matrix.isUnit_iff_isUnit_det _).mpr hS, hdet, hinv⟩

end Mo470654Corrected

open OMA.S_mo_470654 Mo470654Corrected Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_470654.main := by
  constructor
  · intro I _ _ D H E hD hH z hz A B C K P S
    exact p526_first I D H E hD hH z hz
  · intro a b c ha hb hc s t
    exact p526_theta a b c ha hb hc
