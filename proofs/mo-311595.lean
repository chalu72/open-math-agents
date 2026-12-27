import OMAStatements.S_mo_311595

import Mathlib

/-!
# The minimum of trace (A X) is -1/2

Lower bound (uses that A is Hurwitz). Diagonalise X = U D Uᵀ with U orthogonal, D = diag d, and put
A' = Uᵀ A U. The constraints give 0 ≤ d_i ≤ 1/2 and N' = -(A' D + D A'ᵀ) positive semidefinite. The diagonal of
N' gives a'_ii d_i ≤ 0. If d_i = 0 then N'_ii = 0, so the i-th row of N' vanishes, so a'_ij = 0 whenever
d_j ≠ 0: A' is block triangular with respect to the set where d vanishes. The characteristic polynomial of that
diagonal block divides the one of A, so its roots have negative real part and its trace is ≤ 0. Then
trace (A X) - trace A / 2 = ∑ a'_ii (d_i - 1/2) ≥ -(1/2) (trace of the block) ≥ 0.

Attainment (uses only trace A = -1). K = {X ≥ 0, X ≤ I/2} is compact and convex, g X = (-(A X + X Aᵀ),
-1/2 - trace (A X)) is affine, T = (positive semidefinite matrices) × [0, ∞) is a closed convex cone. If g K did
not meet T, a separating functional would be (M, r) ↦ trace (M Y) + r η with Y positive semidefinite, η > 0,
negative on g K. But X₀ = (η/4) (Y + (η/2) I)⁻¹ lies in K and the functional vanishes at g X₀.
-/

namespace Mo311595Corrected
open OMA.S_mo_311595

theorem p426_charmatrix_block {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ)
    (p : m → Prop) [DecidablePred p] :
    Matrix.toSquareBlockProp (Matrix.charmatrix M) p =
      Matrix.charmatrix (Matrix.toSquareBlockProp M p) := by
  refine Matrix.ext (fun i j => ?_)
  show Matrix.charmatrix M (i : m) (j : m) = _
  by_cases h : i = j
  · subst h
    rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq]
    rfl
  · have h' : (i : m) ≠ (j : m) := fun e => h (Subtype.ext e)
    rw [Matrix.charmatrix_apply_ne _ _ _ h', Matrix.charmatrix_apply_ne _ _ _ h]
    rfl

theorem p426_re_sum (s : Multiset ℂ) (h : ∀ μ ∈ s, μ.re ≤ 0) : s.sum.re ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.sum_zero, Complex.zero_re]
  | cons a s ih =>
    rw [Multiset.sum_cons, Complex.add_re]
    have h1 := h a (Multiset.mem_cons_self a s)
    have h2 := ih (fun μ hμ => h μ (Multiset.mem_cons_of_mem hμ))
    linarith

theorem p426_block_trace {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℝ)
    (hH : ∀ μ : ℂ, (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re < 0)
    (p : m → Prop) [DecidablePred p] (h : ∀ i, p i → ∀ j, ¬p j → M i j = 0) :
    ∑ i, (if p i then M i i else 0) ≤ 0 := by
  have hdet : (M.map (algebraMap ℝ ℂ)).charpoly =
      (Matrix.toSquareBlockProp (M.map (algebraMap ℝ ℂ)) p).charpoly *
        (Matrix.toSquareBlockProp (M.map (algebraMap ℝ ℂ)) fun i => ¬p i).charpoly := by
    unfold Matrix.charpoly
    rw [← p426_charmatrix_block, ← p426_charmatrix_block]
    apply Matrix.twoBlockTriangular_det'
    intro i hi j hj
    have hne : i ≠ j := fun e => hj (e ▸ hi)
    rw [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.map_apply, h i hi j hj, map_zero, map_zero,
      neg_zero]
  have hroots : ∀ μ ∈ (Matrix.toSquareBlockProp (M.map (algebraMap ℝ ℂ)) p).charpoly.roots,
      μ.re ≤ 0 := by
    intro μ hμ
    have h1 := Polynomial.isRoot_of_mem_roots hμ
    have h2 : (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ := by
      rw [Polynomial.IsRoot.def, hdet, Polynomial.eval_mul, Polynomial.IsRoot.def.mp h1, zero_mul]
    exact le_of_lt (hH μ h2)
  have htr : (Matrix.toSquareBlockProp (M.map (algebraMap ℝ ℂ)) p).trace =
      ((∑ i, (if p i then M i i else 0) : ℝ) : ℂ) := by
    have e1 : (∑ i, (if p i then M i i else 0)) = ∑ i : {a // p a}, M i i := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype (p := p) (Finset.univ.filter p)
        (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        (fun i => M i i)
    rw [e1, Complex.ofReal_sum]
    rfl
  have hsum := p426_re_sum _ hroots
  rw [← Matrix.trace_eq_sum_roots_charpoly, htr, Complex.ofReal_re] at hsum
  exact hsum

theorem p426_spectral (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.IsHermitian) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      U.transpose * U = 1 ∧ U * U.transpose = 1 ∧ U.transpose * X * U = Matrix.diagonal d := by
  have h1 := Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have h2 : (hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      star (hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have h3 := hX.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at h3
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h1 h2 h3
  rw [RCLike.ofReal_real_eq_id, Function.id_comp] at h3
  exact ⟨_, _, h1, h2, h3⟩

theorem p426_lower (n : ℕ) (A X : Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ μ : ℂ, (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re < 0)
    (hX : X.PosSemidef) (hN : (-(A * X + X * A.transpose)).PosSemidef)
    (hI : ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - X).PosSemidef) :
    A.trace / 2 ≤ (A * X).trace := by
  obtain ⟨U, d, hUtU, hUUt, hD⟩ := p426_spectral n X hX.1
  have hc : ∀ W : Matrix (Fin n) (Fin n) ℝ, U.transpose * (U * W) = W := fun W => by
    rw [← Matrix.mul_assoc, hUtU, Matrix.one_mul]
  have hXeq : X = U * Matrix.diagonal d * U.transpose := by
    rw [← hD]
    simp only [Matrix.mul_assoc, hUUt, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hUUt, Matrix.one_mul]
  -- the eigenvalues lie in [0, 1/2]
  have hDpsd : (Matrix.diagonal d).PosSemidef := by
    have h := hX.conjTranspose_mul_mul_same U
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hD] at h
    exact h
  have hd0 : ∀ i, 0 ≤ d i := fun i => by
    have h := hDpsd.diag_nonneg (i := i)
    rw [Matrix.diagonal_apply_eq] at h
    exact h
  have hd1 : ∀ i, d i ≤ 1 / 2 := fun i => by
    have h := hI.conjTranspose_mul_mul_same U
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUtU, hD] at h
    have h' := h.diag_nonneg (i := i)
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
      smul_eq_mul, mul_one] at h'
    linarith
  -- the transformed Lyapunov constraint
  have hNpsd : (-((U.transpose * A * U) * Matrix.diagonal d +
      Matrix.diagonal d * (U.transpose * A * U).transpose)).PosSemidef := by
    have h := hN.conjTranspose_mul_mul_same U
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    have e : U.transpose * -(A * X + X * A.transpose) * U =
        -((U.transpose * A * U) * Matrix.diagonal d +
          Matrix.diagonal d * (U.transpose * A * U).transpose) := by
      rw [hXeq]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hc, hUtU,
        Matrix.mul_one]
    rw [e] at h
    exact h
  have hNentry : ∀ i j, (-((U.transpose * A * U) * Matrix.diagonal d +
      Matrix.diagonal d * (U.transpose * A * U).transpose)) i j =
      -((U.transpose * A * U) i j * d j + d i * (U.transpose * A * U) j i) := fun i j => by
    rw [Matrix.neg_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.transpose_apply]
  have hdiag : ∀ i, (U.transpose * A * U) i i * d i ≤ 0 := fun i => by
    have h := hNpsd.diag_nonneg (i := i)
    rw [hNentry] at h
    linarith
  have hblock : ∀ i, d i = 0 → ∀ j, ¬ d j = 0 → (U.transpose * A * U) i j = 0 := by
    intro i hi j hj
    have h0 : star (Pi.single i (1 : ℝ)) ⬝ᵥ
        Matrix.mulVec (-((U.transpose * A * U) * Matrix.diagonal d +
          Matrix.diagonal d * (U.transpose * A * U).transpose)) (Pi.single i 1) = 0 := by
      rw [star_trivial, Matrix.mulVec_single_one, _root_.single_one_dotProduct, Matrix.col_apply,
        hNentry, hi]
      ring
    have h1 := (hNpsd.dotProduct_mulVec_zero_iff _).mp h0
    have h2 := congrFun h1 j
    rw [Matrix.mulVec_single_one, Matrix.col_apply, hNentry, hi, Pi.zero_apply] at h2
    have h3 : d j * (U.transpose * A * U) i j = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 hj
    · exact h4
  -- Hurwitz for the conjugated matrix
  have hH' : ∀ μ : ℂ, ((U.transpose * A * U).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ →
      μ.re < 0 := by
    have e : ((U.transpose * A * U).map (algebraMap ℝ ℂ)).charpoly =
        (A.map (algebraMap ℝ ℂ)).charpoly := by
      rw [Matrix.map_mul, Matrix.charpoly_mul_comm, Matrix.map_mul, ← Matrix.mul_assoc,
        ← Matrix.map_mul, hUUt, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
    intro μ hμ
    rw [e] at hμ
    exact hH μ hμ
  have hb := p426_block_trace (U.transpose * A * U) hH' (fun i => d i = 0) hblock
  -- traces
  have htrA : A.trace = ∑ i, (U.transpose * A * U) i i := by
    have e : (U.transpose * A * U).trace = A.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUUt, Matrix.one_mul]
    rw [← e]
    rfl
  have htrAX : (A * X).trace = ∑ i, (U.transpose * A * U) i i * d i := by
    have e : (A * X).trace = ((U.transpose * A * U) * Matrix.diagonal d).trace := by
      rw [hXeq, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [e]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.diag_apply, Matrix.mul_diagonal]
  have hterm : ∀ i, -(1 / 2) * (if d i = 0 then (U.transpose * A * U) i i else 0) ≤
      (U.transpose * A * U) i i * d i - (U.transpose * A * U) i i / 2 := by
    intro i
    by_cases h0 : d i = 0
    · rw [if_pos h0, h0, mul_zero]
      linarith
    · rw [if_neg h0, mul_zero]
      have hpos : 0 < d i := lt_of_le_of_ne (hd0 i) (Ne.symm h0)
      have ha : (U.transpose * A * U) i i ≤ 0 := by
        by_contra hcon
        have := mul_pos (not_le.mp hcon) hpos
        linarith [hdiag i]
      nlinarith [mul_nonneg (neg_nonneg.mpr ha) (sub_nonneg.mpr (hd1 i))]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div] at hs
  rw [htrA, htrAX]
  linarith

theorem p426_isClosed_psd (n : ℕ) : IsClosed {M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef} := by
  have e : {M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef} =
      {M | M.conjTranspose = M} ∩
        ⋂ x : Fin n → ℝ, {M | 0 ≤ star x ⬝ᵥ (Matrix.mulVec M x)} := by
    ext M
    exact ⟨fun h => ⟨(Matrix.posSemidef_iff_dotProduct_mulVec.mp h).1,
        Set.mem_iInter.mpr (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2⟩,
      fun h => Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨h.1, Set.mem_iInter.mp h.2⟩⟩
  rw [e]
  refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_id) (isClosed_iInter (fun x => ?_))
  exact isClosed_le continuous_const (by fun_prop)

theorem p426_quad (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef) (i j : Fin n)
    (c : ℝ) : 0 ≤ M i i + c * M i j + c * M j i + c * c * M j j := by
  have h := hM.dotProduct_mulVec_nonneg (Pi.single i 1 + c • Pi.single j 1)
  simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one,
    add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul, _root_.single_one_dotProduct,
    Matrix.col_apply, smul_eq_mul] at h
  linarith

theorem p426_compact (n : ℕ) : IsCompact {X : Matrix (Fin n) (Fin n) ℝ |
    X.PosSemidef ∧ ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - X).PosSemidef} := by
  have hbox : IsCompact {X : Matrix (Fin n) (Fin n) ℝ | ∀ i j, X i j ∈ Set.Icc (-1 : ℝ) 1} := by
    have h := isCompact_univ_pi (fun _ : Fin n =>
      isCompact_univ_pi (fun _ : Fin n => isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
    have e : {X : Matrix (Fin n) (Fin n) ℝ | ∀ i j, X i j ∈ Set.Icc (-1 : ℝ) 1} =
        Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ (fun _ : Fin n => Set.Icc (-1 : ℝ) 1)) := by
      ext X
      exact ⟨fun h i _ j _ => h i j, fun h i j => h i (Set.mem_univ i) j (Set.mem_univ j)⟩
    rw [e]
    exact h
  refine IsCompact.of_isClosed_subset hbox ?_ ?_
  · exact IsClosed.inter (p426_isClosed_psd n) ((p426_isClosed_psd n).preimage
      (by fun_prop : Continuous fun X : Matrix (Fin n) (Fin n) ℝ =>
        (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - X))
  · rintro X ⟨hX, hI⟩ i j
    have hii : X i i ≤ 1 / 2 := by
      have h := hI.diag_nonneg (i := i)
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
      linarith
    have hjj : X j j ≤ 1 / 2 := by
      have h := hI.diag_nonneg (i := j)
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
      linarith
    have hs : X j i = X i j := by
      have h := hX.1.apply i j
      rw [star_trivial] at h
      exact h
    have q1 := p426_quad n X hX i j 1
    have q2 := p426_quad n X hX i j (-1)
    rw [hs] at q1 q2
    exact ⟨by linarith, by linarith⟩

theorem p426_psd_comb (n : ℕ) (M N : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef)
    (hN : N.PosSemidef) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a • M + b • N).PosSemidef :=
  (hM.smul ha).add (hN.smul hb)

theorem p426_repr (n : ℕ) (φ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    φ M = (M * (Matrix.of fun i j => φ (Matrix.single i j 1)).transpose).trace := by
  have e : ∀ i j, Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℝ) := fun i j => by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  unfold Matrix.trace
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_sum, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [e, map_smul, smul_eq_mul, Matrix.transpose_apply, Matrix.of_apply]

theorem p426_repr_symm (n : ℕ) (φ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ) :
    ∃ Ys : Matrix (Fin n) (Fin n) ℝ, Ys.transpose = Ys ∧
      ∀ M : Matrix (Fin n) (Fin n) ℝ, M.transpose = M → φ M = (M * Ys).trace := by
  refine ⟨(1 / 2 : ℝ) • ((Matrix.of fun i j => φ (Matrix.single i j 1)) +
    (Matrix.of fun i j => φ (Matrix.single i j 1)).transpose), ?_, ?_⟩
  · rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  · intro M hM
    have h1 := p426_repr n φ M
    have h2 : (M * (Matrix.of fun i j => φ (Matrix.single i j 1))).trace =
        (M * (Matrix.of fun i j => φ (Matrix.single i j 1)).transpose).trace := by
      rw [← Matrix.trace_transpose (M * (Matrix.of fun i j => φ (Matrix.single i j 1))),
        Matrix.transpose_mul, hM, Matrix.trace_mul_comm]
    rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add, h2, ← h1,
      smul_eq_mul]
    ring

noncomputable def p426_g (n : ℕ) (A X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ × ℝ :=
  (-(A * X + X * A.transpose), -1 / 2 - (A * X).trace)

def p426_K (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | X.PosSemidef ∧ ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - X).PosSemidef}

def p426_T (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ × ℝ) :=
  {q | q.1.PosSemidef ∧ 0 ≤ q.2}

theorem p426_g_cont (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : Continuous (p426_g n A) := by
  unfold p426_g
  fun_prop

theorem p426_S_convex (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Convex ℝ (p426_g n A '' p426_K n) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨X1, h1, rfl⟩ := hx
  obtain ⟨X2, h2, rfl⟩ := hy
  have hb' : b = 1 - a := by linarith
  refine ⟨a • X1 + b • X2, ⟨p426_psd_comb n X1 X2 h1.1 h2.1 a b ha hb, ?_⟩, ?_⟩
  · have e : (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - (a • X1 + b • X2) =
        a • ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - X1) +
          b • ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - X2) := by
      rw [hb']
      module
    rw [e]
    exact p426_psd_comb n _ _ h1.2 h2.2 a b ha hb
  · unfold p426_g
    refine Prod.ext ?_ ?_
    · show -(A * (a • X1 + b • X2) + (a • X1 + b • X2) * A.transpose) =
        a • -(A * X1 + X1 * A.transpose) + b • -(A * X2 + X2 * A.transpose)
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_neg,
        smul_add, neg_add_rev]
      abel
    · show -1 / 2 - (A * (a • X1 + b • X2)).trace =
        a • (-1 / 2 - (A * X1).trace) + b • (-1 / 2 - (A * X2).trace)
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul]
      simp only [smul_eq_mul]
      rw [hb']
      ring

theorem p426_T_convex (n : ℕ) : Convex ℝ (p426_T n) := by
  intro x hx y hy a b ha hb _
  exact ⟨p426_psd_comb n _ _ hx.1 hy.1 a b ha hb,
    add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩

theorem p426_T_closed (n : ℕ) : IsClosed (p426_T n) :=
  IsClosed.inter ((p426_isClosed_psd n).preimage continuous_fst)
    (isClosed_le continuous_const continuous_snd)

theorem p426_sep (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.trace = -1)
    (f : Matrix (Fin n) (Fin n) ℝ × ℝ →ₗ[ℝ] ℝ) (u v : ℝ)
    (h1 : ∀ a ∈ p426_g n A '' p426_K n, f a < u) (huv : u < v)
    (h2 : ∀ b ∈ p426_T n, v < f b) : False := by
  have hv : v < 0 := by
    have h := h2 0 ⟨Matrix.PosSemidef.zero, le_refl _⟩
    rw [map_zero] at h
    exact h
  have hT : ∀ b ∈ p426_T n, 0 ≤ f b := by
    intro b hb
    by_contra hneg
    have hfb : f b < 0 := not_le.mp hneg
    have hc : 0 < v / f b := div_pos_of_neg_of_neg hv hfb
    have hmem : (v / f b) • b ∈ p426_T n := ⟨hb.1.smul hc.le, mul_nonneg hc.le hb.2⟩
    have h := h2 _ hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfb.ne] at h
    exact lt_irrefl _ h
  obtain ⟨φ, hφ⟩ : ∃ φ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ, ∀ M, φ M = f (M, 0) :=
    ⟨f.comp (LinearMap.inl ℝ _ ℝ), fun M => rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = f (0, 1) := ⟨_, rfl⟩
  have hdec : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (r : ℝ), f (M, r) = φ M + r * η := by
    intro M r
    have e : (M, r) = (M, (0 : ℝ)) + r • ((0 : Matrix (Fin n) (Fin n) ℝ), (1 : ℝ)) := by
      refine Prod.ext ?_ ?_
      · show M = M + r • 0
        rw [smul_zero, add_zero]
      · show r = 0 + r • 1
        rw [smul_eq_mul, mul_one, zero_add]
    rw [e, map_add, map_smul, smul_eq_mul, hφ, hη]
  have hη0 : 0 ≤ η := by
    rw [hη]
    exact hT (0, 1) ⟨Matrix.PosSemidef.zero, zero_le_one⟩
  obtain ⟨Ys, hYs, hrep⟩ := p426_repr_symm n φ
  -- eta is positive (X = 0)
  have hηpos : 0 < η := by
    have hmem : p426_g n A 0 ∈ p426_g n A '' p426_K n :=
      ⟨0, ⟨Matrix.PosSemidef.zero, by
        rw [sub_zero]
        exact Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)⟩, rfl⟩
    have h := h1 _ hmem
    have e0 : p426_g n A 0 = (0, -1 / 2) := by
      unfold p426_g
      rw [Matrix.mul_zero, Matrix.zero_mul, add_zero, neg_zero, Matrix.trace_zero, sub_zero]
    rw [e0, hdec, map_zero] at h
    linarith
  -- Ys is positive semidefinite
  have hYsH : Ys.IsHermitian := by
    show Ys.conjTranspose = Ys
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hYs]
  have hYsP : Ys.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hYsH (fun x => ?_)
    have hM := Matrix.posSemidef_vecMulVec_self_star x
    rw [star_trivial] at hM
    have hMT : (Matrix.vecMulVec x x).transpose = Matrix.vecMulVec x x := by
      have h := hM.1
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
      exact h
    have h := hT (Matrix.vecMulVec x x, 0) ⟨hM, le_refl _⟩
    rw [hdec, zero_mul, add_zero, hrep _ hMT, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec] at h
    rw [star_trivial, Matrix.dotProduct_mulVec, dotProduct_comm]
    exact h
  obtain ⟨Q, hQdef⟩ : ∃ Q : Matrix (Fin n) (Fin n) ℝ,
      Q = Ys + (η / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := ⟨_, rfl⟩
  have hQ : Q.PosDef := by
    rw [hQdef]
    exact Matrix.PosDef.posSemidef_add hYsP (Matrix.PosDef.one.smul (half_pos hηpos))
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hQi1 : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hdet
  have hQi2 : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hdet
  have hQinv : Q⁻¹.PosDef := hQ.inv
  have hQinvT : Q⁻¹.transpose = Q⁻¹ := by
    have h := hQinv.1
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have e2 : Ys = Q - (η / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hQdef, add_sub_cancel_right]
  obtain ⟨X0, hX0def⟩ : ∃ X0 : Matrix (Fin n) (Fin n) ℝ, X0 = (η / 4) • Q⁻¹ := ⟨_, rfl⟩
  have hX0 : X0.PosSemidef := by
    rw [hX0def]
    exact hQinv.posSemidef.smul (by linarith : (0 : ℝ) ≤ η / 4)
  have hX0T : X0.transpose = X0 := by
    rw [hX0def, Matrix.transpose_smul, hQinvT]
  have hI0 : ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - X0).PosSemidef := by
    have hW : (Ys * Ys + (η / 2) • Ys).PosSemidef := by
      have h := Matrix.posSemidef_conjTranspose_mul_self Ys
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hYs] at h
      exact h.add (hYsP.smul (half_pos hηpos).le)
    have h := (hW.conjTranspose_mul_mul_same Q⁻¹).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hQinvT] at h
    have e : (1 / 2 : ℝ) • (Q⁻¹ * (Ys * Ys + (η / 2) • Ys) * Q⁻¹) =
        (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - X0 := by
      have e1 : Ys * Ys + (η / 2) • Ys = Ys * Q := by
        rw [hQdef, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
      have e3 : (1 / 2 : ℝ) * (η / 2) = η / 4 := by ring
      rw [e1, Matrix.mul_assoc, Matrix.mul_assoc, hQi1, Matrix.mul_one, e2, Matrix.mul_sub,
        hQi2, Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul, e3, hX0def]
    rw [e] at h
    exact h
  -- evaluate the functional at X0
  have hXQ : X0 * Q = (η / 4) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hX0def, Matrix.smul_mul, hQi2]
  have hQX : Q * X0 = (η / 4) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hX0def, Matrix.mul_smul, hQi1]
  have tA1 : (A * X0 * Q).trace = -(η / 4) := by
    rw [Matrix.mul_assoc, hXQ, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hA,
      smul_eq_mul]
    ring
  have tA2 : (X0 * A.transpose * Q).trace = -(η / 4) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQX, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, Matrix.trace_transpose, hA, smul_eq_mul]
    ring
  have t1 : (X0 * A.transpose).trace = (A * X0).trace := by
    calc (X0 * A.transpose).trace = (X0.transpose * A.transpose).trace := by rw [hX0T]
      _ = (X0 * A).trace := Matrix.trace_transpose_mul X0 A
      _ = (A * X0).trace := Matrix.trace_mul_comm X0 A
  have hNT : (-(A * X0 + X0 * A.transpose)).transpose = -(A * X0 + X0 * A.transpose) := by
    rw [Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hX0T, add_comm]
  have hNtr : (-(A * X0 + X0 * A.transpose) * Ys).trace = η / 2 + η * (A * X0).trace := by
    rw [e2]
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.neg_mul, Matrix.add_mul, Matrix.trace_neg, Matrix.trace_add, tA1,
      tA2, t1, smul_eq_mul]
    ring
  have h := h1 _ ⟨X0, ⟨hX0, hI0⟩, rfl⟩
  unfold p426_g at h
  rw [hdec, hrep _ hNT, hNtr] at h
  have e4 : η / 2 + η * (A * X0).trace + (-1 / 2 - (A * X0).trace) * η = 0 := by ring
  linarith

theorem p426_attain (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.trace = -1) :
    ∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef ∧ (-(A * X + X * A.transpose)).PosSemidef ∧
      ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - X).PosSemidef ∧
      (A * X).trace ≤ -1 / 2 := by
  by_contra hcon
  have : LocallyConvexSpace ℝ (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (LocallyConvexSpace ℝ (Fin n → Fin n → ℝ))
  have hdisj : Disjoint (p426_g n A '' p426_K n) (p426_T n) := by
    rw [Set.disjoint_left]
    intro q hq hT
    obtain ⟨X, hX, rfl⟩ := hq
    have h3 : 0 ≤ -1 / 2 - (A * X).trace := hT.2
    exact hcon ⟨X, hX.1, hT.1, hX.2, by linarith⟩
  obtain ⟨f, u, v, h1, huv, h2⟩ := _root_.geometric_hahn_banach_compact_closed
    (p426_S_convex n A) ((p426_compact n).image (p426_g_cont n A)) (p426_T_convex n)
    (p426_T_closed n) hdisj
  exact p426_sep n A hA (f : Matrix (Fin n) (Fin n) ℝ × ℝ →ₗ[ℝ] ℝ) u v h1 huv h2

end Mo311595Corrected

open OMA.S_mo_311595 Mo311595Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_311595.main := by
  intro n A _ hH hA
  constructor
  · obtain ⟨X, h1, h2, h3, h4⟩ := p426_attain n A hA
    have h5 := p426_lower n A X hH h1 h2 h3
    rw [hA] at h5
    exact ⟨X, h1, h2, h3, by linarith⟩
  · rintro t ⟨X, h1, h2, h3, rfl⟩
    have h5 := p426_lower n A X hH h1 h2 h3
    rw [hA] at h5
    linarith
