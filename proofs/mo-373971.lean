import OMAStatements.S_mo_373971

import Mathlib

/-!
# mo-373971: perturbation bounds for the pseudo-inverse of a full-row-rank matrix

With E = B - A, P_A = A⁺A, P_B = B⁺B: B⁺ - A⁺ = -((B⁺ E P_A + (1 - P_B) P_A) A⁺); the two terms are orthogonal for the
Frobenius inner product, ‖(1 - P_B) P_A‖_F = ‖P_B (1 - P_A)‖_F = ‖B⁺ E (1 - P_A)‖_F because tr P_A = tr P_B, and
Pythagoras gives ‖B⁺ - A⁺‖_F ≤ ‖A⁺‖₂ ‖B⁺ E‖_F ≤ ‖A⁺‖₂ ‖B⁺‖₂ ‖E‖_F. No bound in (m, n, δ) alone: A = (ε, 0), B = (2ε, 0).
-/

namespace Mo373971Corrected
open OMA.S_mo_373971
open scoped Matrix.Norms.L2Operator

open scoped Matrix.Norms.L2Operator in
theorem p537_mixL (p q r : ℕ) (X : Matrix (Fin p) (Fin q) ℝ) (Y : Matrix (Fin q) (Fin r) ℝ) :
    (∑ i, ∑ j, ((X * Y) i j) ^ 2) ≤ ‖X‖ ^ 2 * (∑ i, ∑ j, (Y i j) ^ 2) := by
  have e1 : (∑ i, ∑ j, ((X * Y) i j) ^ 2) = ∑ j, ∑ i, ((X * Y) i j) ^ 2 := Finset.sum_comm
  have e2 : (∑ i, ∑ j, (Y i j) ^ 2) = ∑ j, ∑ i, (Y i j) ^ 2 := Finset.sum_comm
  rw [e1, e2, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := Matrix.l2_opNorm_mulVec X (WithLp.toLp 2 (fun k => Y k j))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h2
  exact h2

open scoped Matrix.Norms.L2Operator in
theorem p537_mixR (p q r : ℕ) (X : Matrix (Fin p) (Fin q) ℝ) (Y : Matrix (Fin q) (Fin r) ℝ) :
    (∑ i, ∑ j, ((X * Y) i j) ^ 2) ≤ (∑ i, ∑ j, (X i j) ^ 2) * ‖Y‖ ^ 2 := by
  have h := p537_mixL r q p Y.transpose X.transpose
  rw [← Matrix.transpose_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial Y,
    Matrix.l2_opNorm_conjTranspose] at h
  have e1 : (∑ i, ∑ j, ((X * Y) i j) ^ 2) = ∑ j, ∑ i, ((X * Y) i j) ^ 2 := Finset.sum_comm
  have e2 : (∑ i, ∑ j, (X i j) ^ 2) = ∑ j, ∑ i, (X i j) ^ 2 := Finset.sum_comm
  rw [e1, e2, mul_comm _ (‖Y‖ ^ 2)]
  exact h

theorem p537_fsq (p q : ℕ) (X : Matrix (Fin p) (Fin q) ℝ) :
    (∑ i, ∑ j, (X i j) ^ 2) = Matrix.trace (X.transpose * X) := by
  have e1 : (∑ i, ∑ j, (X i j) ^ 2) = ∑ j, ∑ i, (X i j) ^ 2 := Finset.sum_comm
  rw [e1]
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_apply, sq]

theorem p537_proj (p q : ℕ) (X : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin q) (Fin q) ℝ)
    (hs : P.transpose = P) (hi : P * P = P) :
    Matrix.trace ((X * P).transpose * (X * P)) = Matrix.trace (X.transpose * X * P) := by
  rw [Matrix.transpose_mul, hs, Matrix.mul_assoc P X.transpose (X * P),
    Matrix.trace_mul_comm P (X.transpose * (X * P))]
  have e : X.transpose * (X * P) * P = X.transpose * X * P := by
    rw [Matrix.mul_assoc X.transpose (X * P) P, Matrix.mul_assoc X P P, hi, Matrix.mul_assoc X.transpose X P]
  rw [e]

theorem p537_orth (p q : ℕ) (U V : Matrix (Fin p) (Fin q) ℝ) (h : U.transpose * V = 0) :
    Matrix.trace ((U + V).transpose * (U + V)) =
      Matrix.trace (U.transpose * U) + Matrix.trace (V.transpose * V) := by
  have h' : V.transpose * U = 0 := by
    have h2 := congrArg Matrix.transpose h
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h2
    exact h2
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h, h', add_zero, zero_add,
    Matrix.trace_add]

theorem p537_idem (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (Ap : Matrix (Fin n) (Fin m) ℝ)
    (hA : A * Ap = 1) : (Ap * A) * (Ap * A) = Ap * A := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hA, Matrix.one_mul]

theorem p537_compl (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) (hs : P.transpose = P) (hi : P * P = P) :
    (1 - P).transpose = 1 - P ∧ (1 - P) * (1 - P) = 1 - P := by
  constructor
  · rw [Matrix.transpose_sub, Matrix.transpose_one, hs]
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub P 1 P, Matrix.mul_one, hi, sub_self, sub_zero]

theorem p537_decomp (m n : ℕ) (A B : Matrix (Fin m) (Fin n) ℝ) (Ap Bp : Matrix (Fin n) (Fin m) ℝ)
    (hA : A * Ap = 1) :
    Bp - Ap = -((Bp * (B - A) * (Ap * A) + (1 - Bp * B) * (Ap * A)) * Ap) := by
  have hk : (Ap * A) * Ap = Ap := by rw [Matrix.mul_assoc, hA, Matrix.mul_one]
  rw [Matrix.add_mul, Matrix.mul_assoc (Bp * (B - A)) (Ap * A) Ap, Matrix.mul_assoc (1 - Bp * B) (Ap * A) Ap, hk,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc Bp A Ap, hA, Matrix.mul_one]
  abel

theorem p537_cross (m n : ℕ) (A B : Matrix (Fin m) (Fin n) ℝ) (Ap Bp : Matrix (Fin n) (Fin m) ℝ)
    (hB : B * Bp = 1) (hBs : (Bp * B).transpose = Bp * B) :
    (Bp * (B - A) * (Ap * A)).transpose * ((1 - Bp * B) * (Ap * A)) = 0 := by
  have hQB : (1 - Bp * B) * Bp = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hB, Matrix.mul_one, sub_self]
  have hQs : (1 - Bp * B).transpose = 1 - Bp * B := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hBs]
  have hQU : (1 - Bp * B) * (Bp * (B - A) * (Ap * A)) = 0 := by
    rw [← Matrix.mul_assoc (1 - Bp * B) (Bp * (B - A)) (Ap * A), ← Matrix.mul_assoc (1 - Bp * B) Bp (B - A), hQB,
      Matrix.zero_mul, Matrix.zero_mul]
  have e : (Bp * (B - A) * (Ap * A)).transpose * ((1 - Bp * B) * (Ap * A)) =
      ((1 - Bp * B) * (Bp * (B - A) * (Ap * A))).transpose * (Ap * A) := by
    rw [Matrix.transpose_mul (1 - Bp * B), hQs,
      Matrix.mul_assoc (Bp * (B - A) * (Ap * A)).transpose (1 - Bp * B) (Ap * A)]
  rw [e, hQU, Matrix.transpose_zero, Matrix.zero_mul]

theorem p537_trP (m n : ℕ) (A B : Matrix (Fin m) (Fin n) ℝ) (Ap Bp : Matrix (Fin n) (Fin m) ℝ)
    (hA : A * Ap = 1) (hB : B * Bp = 1) : Matrix.trace (Ap * A) = Matrix.trace (Bp * B) := by
  rw [Matrix.trace_mul_comm Ap A, Matrix.trace_mul_comm Bp B, hA, hB]

theorem p537_NV (m n : ℕ) (A B : Matrix (Fin m) (Fin n) ℝ) (Ap Bp : Matrix (Fin n) (Fin m) ℝ)
    (hA : A * Ap = 1) (hB : B * Bp = 1)
    (hAs : (Ap * A).transpose = Ap * A) (hBs : (Bp * B).transpose = Bp * B) :
    Matrix.trace (((1 - Bp * B) * (Ap * A)).transpose * ((1 - Bp * B) * (Ap * A))) =
      Matrix.trace (Ap * A) - Matrix.trace (Bp * B * (Ap * A)) := by
  have hc := p537_compl n (Bp * B) hBs (p537_idem m n B Bp hB)
  rw [p537_proj n n (1 - Bp * B) (Ap * A) hAs (p537_idem m n A Ap hA), hc.1, hc.2, Matrix.sub_mul,
    Matrix.one_mul, Matrix.trace_sub]

theorem p537_NW (m n : ℕ) (A B : Matrix (Fin m) (Fin n) ℝ) (Ap Bp : Matrix (Fin n) (Fin m) ℝ)
    (hA : A * Ap = 1) (hB : B * Bp = 1)
    (hAs : (Ap * A).transpose = Ap * A) (hBs : (Bp * B).transpose = Bp * B) :
    Matrix.trace ((Bp * (B - A) * (1 - Ap * A)).transpose * (Bp * (B - A) * (1 - Ap * A))) =
      Matrix.trace (Bp * B) - Matrix.trace (Bp * B * (Ap * A)) := by
  have hc := p537_compl n (Ap * A) hAs (p537_idem m n A Ap hA)
  have hA0 : A * (1 - Ap * A) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hA, Matrix.one_mul, sub_self]
  have e : Bp * (B - A) * (1 - Ap * A) = Bp * B * (1 - Ap * A) := by
    rw [Matrix.mul_sub Bp B A, Matrix.sub_mul, Matrix.mul_assoc Bp A, hA0, Matrix.mul_zero, sub_zero]
  rw [e, p537_proj n n (Bp * B) (1 - Ap * A) hc.1 hc.2, hBs, p537_idem m n B Bp hB, Matrix.mul_sub,
    Matrix.mul_one, Matrix.trace_sub]

theorem p537_pyth (m n : ℕ) (X : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hs : P.transpose = P) (hi : P * P = P) :
    Matrix.trace ((X * P).transpose * (X * P)) + Matrix.trace ((X * (1 - P)).transpose * (X * (1 - P))) =
      Matrix.trace (X.transpose * X) := by
  have hc := p537_compl n P hs hi
  rw [p537_proj m n X P hs hi, p537_proj m n X (1 - P) hc.1 hc.2, ← Matrix.trace_add, ← Matrix.mul_add,
    add_sub_cancel, Matrix.mul_one]

theorem p537_core (m n : ℕ) (A B : Matrix (Fin m) (Fin n) ℝ) (Ap Bp : Matrix (Fin n) (Fin m) ℝ)
    (hA : A * Ap = 1) (hB : B * Bp = 1)
    (hAs : (Ap * A).transpose = Ap * A) (hBs : (Bp * B).transpose = Bp * B)
    (a2 b2 : ℝ) (ha : 0 ≤ a2)
    (h1 : ∀ X : Matrix (Fin n) (Fin n) ℝ,
      Matrix.trace ((X * Ap).transpose * (X * Ap)) ≤ a2 * Matrix.trace (X.transpose * X))
    (h2 : Matrix.trace ((Bp * (B - A)).transpose * (Bp * (B - A))) ≤
      b2 * Matrix.trace ((B - A).transpose * (B - A))) :
    Matrix.trace ((Bp - Ap).transpose * (Bp - Ap)) ≤
      a2 * b2 * Matrix.trace ((B - A).transpose * (B - A)) := by
  have hd := p537_decomp m n A B Ap Bp hA
  have h3 := h1 (Bp * (B - A) * (Ap * A) + (1 - Bp * B) * (Ap * A))
  rw [p537_orth n n _ _ (p537_cross m n A B Ap Bp hB hBs), p537_NV m n A B Ap Bp hA hB hAs hBs,
    p537_trP m n A B Ap Bp hA hB, ← p537_NW m n A B Ap Bp hA hB hAs hBs,
    p537_pyth n n (Bp * (B - A)) (Ap * A) hAs (p537_idem m n A Ap hA)] at h3
  rw [hd, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  exact le_trans h3 (le_of_le_of_eq (mul_le_mul_of_nonneg_left h2 ha) (mul_assoc a2 b2 _).symm)

theorem p537_pinv_right (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (h : (A * A.transpose).det ≠ 0) :
    A * pinv A = 1 := by
  unfold pinv
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (Ne.isUnit h)]

theorem p537_pinv_symm (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (pinv A * A).transpose = pinv A * A := by
  unfold pinv
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
    Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc A.transpose (A * A.transpose)⁻¹ A]

open scoped Matrix.Norms.L2Operator in
theorem p537_sq (m n : ℕ) (A B : Matrix (Fin m) (Fin n) ℝ)
    (hA : (A * A.transpose).det ≠ 0) (hB : (B * B.transpose).det ≠ 0) :
    (∑ i, ∑ j, ((pinv B - pinv A) i j) ^ 2) ≤
      (‖pinv A‖ ^ 2) * (‖pinv B‖ ^ 2) * (∑ i, ∑ j, ((B - A) i j) ^ 2) := by
  rw [p537_fsq n m (pinv B - pinv A), p537_fsq m n (B - A)]
  refine p537_core m n A B (pinv A) (pinv B) (p537_pinv_right m n A hA) (p537_pinv_right m n B hB)
    (p537_pinv_symm m n A) (p537_pinv_symm m n B) (‖pinv A‖ ^ 2) (‖pinv B‖ ^ 2) (sq_nonneg _) ?_ ?_
  · intro X
    rw [← p537_fsq n m (X * pinv A), ← p537_fsq n n X, mul_comm (‖pinv A‖ ^ 2)]
    exact p537_mixR n n m X (pinv A)
  · rw [← p537_fsq n n (pinv B * (B - A)), ← p537_fsq m n (B - A)]
    exact p537_mixL n m n (pinv B) (B - A)

open scoped Matrix.Norms.L2Operator in
theorem p537_bound (m n : ℕ) (A B : Matrix (Fin m) (Fin n) ℝ)
    (hA : (A * A.transpose).det ≠ 0) (hB : (B * B.transpose).det ≠ 0) :
    frob (pinv A - pinv B) ≤ ‖pinv A‖ * ‖pinv B‖ * frob (A - B) := by
  have h := p537_sq m n A B hA hB
  have e1 : (∑ i, ∑ j, ((pinv A - pinv B) i j) ^ 2) = ∑ i, ∑ j, ((pinv B - pinv A) i j) ^ 2 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [Matrix.sub_apply, Matrix.sub_apply]; ring
  have e2 : (∑ i, ∑ j, ((A - B) i j) ^ 2) = ∑ i, ∑ j, ((B - A) i j) ^ 2 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [Matrix.sub_apply, Matrix.sub_apply]; ring
  have hc : 0 ≤ ‖pinv A‖ * ‖pinv B‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [← mul_pow] at h
  unfold frob
  rw [e1, e2]
  refine le_trans (Real.sqrt_le_sqrt h) (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

theorem p537_amgm (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ Real.sqrt 2 * max (a ^ 2) (b ^ 2) := by
  have h1 : a * b ≤ max (a ^ 2) (b ^ 2) := by
    rcases le_total a b with h | h
    · exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right h hb]) (le_max_right _ _)
    · exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left h ha]) (le_max_left _ _)
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr one_le_two
  have h3 : 0 ≤ max (a ^ 2) (b ^ 2) := le_trans (sq_nonneg a) (le_max_left _ _)
  exact le_trans h1 (le_of_eq_of_le (one_mul _).symm (mul_le_mul_of_nonneg_right h2 h3))

open scoped Matrix.Norms.L2Operator in
theorem p537_bound3 (m n : ℕ) (A B : Matrix (Fin m) (Fin n) ℝ)
    (hA : (A * A.transpose).det ≠ 0) (hB : (B * B.transpose).det ≠ 0) :
    frob (pinv A - pinv B) ≤ Real.sqrt 2 * max (‖pinv A‖ ^ 2) (‖pinv B‖ ^ 2) * frob (A - B) :=
  le_trans (p537_bound m n A B hA hB) (mul_le_mul_of_nonneg_right
    (p537_amgm _ _ (norm_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _))

theorem p537_ex_gram (e : ℝ) :
    (Matrix.of fun (_ : Fin 1) => ![e, 0]) * (Matrix.of fun (_ : Fin 1) => ![e, 0]).transpose =
      Matrix.of fun (_ : Fin 1) (_ : Fin 1) => e * e := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  show e * e + 0 * 0 = e * e
  ring

theorem p537_ex_inv (e : ℝ) (he : e ≠ 0) :
    (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => e * e)⁻¹ = Matrix.of fun (_ : Fin 1) (_ : Fin 1) => (e * e)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply, if_pos (Subsingleton.elim i j)]
  show e * e * (e * e)⁻¹ = 1
  exact mul_inv_cancel₀ (mul_ne_zero he he)

theorem p537_ex_pinv (e : ℝ) (he : e ≠ 0) :
    pinv (Matrix.of fun (_ : Fin 1) => ![e, 0]) = Matrix.of fun (i : Fin 2) (_ : Fin 1) => ![e⁻¹, 0] i := by
  unfold pinv
  rw [p537_ex_gram, p537_ex_inv e he]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_one]
  fin_cases i
  · show e * (e * e)⁻¹ = e⁻¹
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ he, one_mul]
  · show 0 * (e * e)⁻¹ = (0 : ℝ)
    exact zero_mul _

theorem p537_ex_det (e : ℝ) (he : e ≠ 0) :
    ((Matrix.of fun (_ : Fin 1) => ![e, 0]) * (Matrix.of fun (_ : Fin 1) => ![e, 0]).transpose).det ≠ 0 := by
  rw [p537_ex_gram, Matrix.det_fin_one]
  exact mul_ne_zero he he

theorem p537_frob12 (x y : ℝ) :
    frob ((Matrix.of fun (_ : Fin 1) => ![x, 0]) - (Matrix.of fun (_ : Fin 1) => ![y, 0])) = |x - y| := by
  unfold frob
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  have e : (x - y) ^ 2 + (0 - 0 : ℝ) ^ 2 = (x - y) ^ 2 := by ring
  exact (congrArg Real.sqrt e).trans (Real.sqrt_sq_eq_abs _)

theorem p537_frob21 (x y : ℝ) :
    frob ((Matrix.of fun (i : Fin 2) (_ : Fin 1) => ![x, 0] i) -
      (Matrix.of fun (i : Fin 2) (_ : Fin 1) => ![y, 0] i)) = |x - y| := by
  unfold frob
  rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
  have e : (x - y) ^ 2 + (0 - 0 : ℝ) ^ 2 = (x - y) ^ 2 := by ring
  exact (congrArg Real.sqrt e).trans (Real.sqrt_sq_eq_abs _)

theorem p537_neg : ¬ ∀ (m n : ℕ), m < n → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ,
      ∀ A B : Matrix (Fin m) (Fin n) ℝ,
        (A * A.transpose).det ≠ 0 → (B * B.transpose).det ≠ 0 →
        frob (A - B) ≤ δ → frob (pinv A - pinv B) ≤ C := by
  intro h
  obtain ⟨C, hC⟩ := h 1 2 one_lt_two 1 one_pos
  have ht : 0 < |C| + 1 := by positivity
  have hcl : C ≤ |C| := le_abs_self C
  have he : (2 * (|C| + 1))⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have he2 : 2 * (2 * (|C| + 1))⁻¹ ≠ 0 := mul_ne_zero two_ne_zero he
  have hle : (2 * (|C| + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg C])
  have h0 : 0 < (2 * (|C| + 1))⁻¹ := by positivity
  have v1 : ((2 * (|C| + 1))⁻¹)⁻¹ = 2 * (|C| + 1) := inv_inv _
  have v2 : (2 * (2 * (|C| + 1))⁻¹)⁻¹ = |C| + 1 := by
    rw [mul_inv (2 : ℝ) ((2 * (|C| + 1))⁻¹), inv_inv, ← mul_assoc, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_mul]
  have hd : frob ((Matrix.of fun (_ : Fin 1) => ![(2 * (|C| + 1))⁻¹, 0]) -
      (Matrix.of fun (_ : Fin 1) => ![2 * (2 * (|C| + 1))⁻¹, 0])) ≤ 1 := by
    rw [p537_frob12, abs_le]
    constructor <;> linarith
  have h5 := hC _ _ (p537_ex_det _ he) (p537_ex_det _ he2) hd
  rw [p537_ex_pinv _ he, p537_ex_pinv _ he2, p537_frob21, v1, v2] at h5
  have h6 := le_abs_self (2 * (|C| + 1) - (|C| + 1))
  linarith

end Mo373971Corrected

open scoped Matrix.Norms.L2Operator in
open OMA.S_mo_373971 Mo373971Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_373971.main := by
  exact ⟨p537_neg, p537_bound, p537_bound3⟩
