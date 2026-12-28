import OMAStatements.S_mo_224332

import Mathlib

/-!
# MO 224332: eigenvalue inequality for regular graphs, with the equality case

The trace of a polynomial in the adjacency matrix A is the sum of its values at the eigenvalues. The largest eigenvalue is k.
From tr A = 0 and tr A² = nk: Σ (λ_i − τ)(λ_i − k) = nk(1 + τ) ≤ 0, so τ ≤ −1 and the denominator is positive; and
nk + nθτ = (k − θ)(k − τ) + R with R = Σ_{i ≥ 1} (λ_i − θ)(λ_i − τ) ≤ 0, which is the bound, with equality iff every other
eigenvalue is θ or τ. For N = A² − aA + b: tr N² = Σ q(λ_i)², and N has constant row sums q(k). If equality holds, take
q = (x − θ)(x − τ): then tr N² = q(k)², which forces N to be constant, i.e. constant numbers of common neighbours. If G is
strongly regular with parameters ℓ, μ, take a = ℓ − μ, b = μ − k: N is constant, so q vanishes at all other eigenvalues,
in particular at θ and τ, and every eigenvalue between them is then θ or τ.
-/

namespace Mo224332Corrected
open OMA.S_mo_224332

-- MODULE 1: traces of powers / polynomials of a real symmetric matrix from the list of charpoly roots
theorem p504_trace_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (lam : Fin n → ℝ)
    (h : A.charpoly.roots = Multiset.map lam Finset.univ.val) (m : ℕ) :
    (A ^ m).trace = ∑ i, lam i ^ m := by
  have h1 : (A ^ m).trace = ∑ i, hA.eigenvalues i ^ m := by
    have h3 : A ^ m = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
        (Matrix.diagonal (fun i => hA.eigenvalues i ^ m)) := by
      have h4 : Matrix.diagonal (fun i => hA.eigenvalues i ^ m)
          = (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) : Matrix (Fin n) (Fin n) ℝ) ^ m := by
        rw [Matrix.diagonal_pow]
        rfl
      rw [h4, map_pow, ← hA.spectral_theorem]
    rw [h3, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
      Matrix.trace_diagonal]
  have h2 : Multiset.map lam Finset.univ.val = Multiset.map hA.eigenvalues Finset.univ.val := by
    rw [← h, hA.roots_charpoly_eq_eigenvalues]
    rfl
  rw [h1]
  have h5 := congrArg (fun s => (Multiset.map (fun x : ℝ => x ^ m) s).sum) h2
  simp only [Multiset.map_map] at h5
  exact h5.symm

theorem p504_trace_aeval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (lam : Fin n → ℝ)
    (h : A.charpoly.roots = Multiset.map lam Finset.univ.val) (P : Polynomial ℝ) :
    (Polynomial.aeval A P).trace = ∑ i, Polynomial.eval (lam i) P := by
  rw [Polynomial.aeval_eq_sum_range, Matrix.trace_sum]
  simp only [Matrix.trace_smul, p504_trace_pow A hA lam h, Polynomial.eval_eq_sum_range, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_comm

-- MODULE 2: k is the largest root, lam 0 = k
theorem p504_mulVec_one {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree k) :
    (G.adjMatrix ℝ).mulVec (fun _ => (1 : ℝ)) = fun _ => (k : ℝ) := by
  funext v
  have h := SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (α := ℝ) (a := 1) hreg (v := v)
  rw [mul_one] at h
  exact h

theorem p504_scalar_mulVec {n : ℕ} (r : ℝ) (v : Fin n → ℝ) :
    (Matrix.scalar (Fin n) r).mulVec v = r • v := by
  rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem p504_k_root {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree k)
    (h0 : 0 < n) : Polynomial.IsRoot (G.adjMatrix ℝ).charpoly (k : ℝ) := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun _ => (1 : ℝ), ?_, ?_⟩
  · intro h
    exact one_ne_zero (congrFun h ⟨0, h0⟩)
  · rw [Matrix.sub_mulVec, p504_mulVec_one G hreg, p504_scalar_mulVec]
    funext v
    rw [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_one, sub_self]

theorem p504_root_le {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree k)
    (r : ℝ) (hr : Polynomial.IsRoot (G.adjMatrix ℝ).charpoly r) : r ≤ (k : ℝ) := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hr
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hr
  have hv' : ∀ i, r * v i = ∑ j ∈ G.neighborFinset i, v j := by
    intro i
    have h := congrFun hv i
    rw [Matrix.sub_mulVec, p504_scalar_mulVec, Pi.sub_apply, Pi.smul_apply,
      SimpleGraph.adjMatrix_mulVec_apply, Pi.zero_apply, smul_eq_mul] at h
    linarith
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv0
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) ⟨j, Finset.mem_univ j⟩
  have hpos : 0 < v i ^ 2 := by
    have h1 : 0 < |v j| := abs_pos.mpr hj
    have h2 : 0 < |v i| := lt_of_lt_of_le h1 (hi j (Finset.mem_univ j))
    have h3 : v i ≠ 0 := abs_pos.mp h2
    positivity
  have hmain : r * v i ^ 2 ≤ (k : ℝ) * v i ^ 2 := by
    calc r * v i ^ 2 = (∑ j ∈ G.neighborFinset i, v j) * v i := by rw [← hv' i]; ring
      _ = ∑ j ∈ G.neighborFinset i, v j * v i := Finset.sum_mul _ _ _
      _ ≤ ∑ _j ∈ G.neighborFinset i, |v i| * |v i| := by
          apply Finset.sum_le_sum
          intro j _
          have h1 := hi j (Finset.mem_univ j)
          calc v j * v i ≤ |v j * v i| := le_abs_self _
            _ = |v j| * |v i| := abs_mul _ _
            _ ≤ |v i| * |v i| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = (k : ℝ) * v i ^ 2 := by
          rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hreg i, nsmul_eq_mul,
            abs_mul_abs_self]
          ring
  exact le_of_mul_le_mul_right hmain hpos

theorem p504_lam0 {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree k)
    (lam : Fin n → ℝ) (hanti : Antitone lam)
    (hroots : (G.adjMatrix ℝ).charpoly.roots = Multiset.map lam Finset.univ.val) (h0 : 0 < n) :
    lam ⟨0, h0⟩ = (k : ℝ) := by
  have hne : (G.adjMatrix ℝ).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hmem : ∀ r, r ∈ Multiset.map lam Finset.univ.val ↔ Polynomial.IsRoot (G.adjMatrix ℝ).charpoly r := by
    intro r
    rw [← hroots]
    exact Polynomial.mem_roots hne
  apply le_antisymm
  · apply p504_root_le G hreg
    apply (hmem _).mp
    exact Multiset.mem_map_of_mem lam (Finset.mem_univ_val _)
  · obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp ((hmem _).mpr (p504_k_root G hreg h0))
    rw [← hj]
    exact hanti (Fin.le_def.mpr (Nat.zero_le _))

-- MODULE 3: power sums and the parameters k, n
theorem p504_herm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : (G.adjMatrix ℝ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (SimpleGraph.isSymm_adjMatrix G)

theorem p504_sum1 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (lam : Fin n → ℝ)
    (hroots : (G.adjMatrix ℝ).charpoly.roots = Multiset.map lam Finset.univ.val) : ∑ i, lam i = 0 := by
  have h := p504_trace_pow (G.adjMatrix ℝ) (p504_herm G) lam hroots 1
  simp only [pow_one] at h
  rw [← h]
  exact SimpleGraph.trace_adjMatrix ℝ G

theorem p504_sum2 {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree k)
    (lam : Fin n → ℝ) (hroots : (G.adjMatrix ℝ).charpoly.roots = Multiset.map lam Finset.univ.val) :
    ∑ i, lam i ^ 2 = (n : ℝ) * k := by
  have h := p504_trace_pow (G.adjMatrix ℝ) (p504_herm G) lam hroots 2
  rw [← h, pow_two]
  simp only [Matrix.trace, Matrix.diag_apply, SimpleGraph.adjMatrix_mul_self_apply_self, hreg _,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem p504_kpos {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree k)
    (hconn : G.Connected) (h1 : 1 < n) : 0 < k := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr h1
  have h := hconn.preconnected.degree_pos_of_nontrivial (⟨0, by omega⟩ : Fin n)
  rw [hreg _] at h
  exact h

theorem p504_klt {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree k)
    (htop : G ≠ ⊤) (h1 : 1 < n) : k + 2 ≤ n := by
  by_contra hc
  apply htop
  rw [SimpleGraph.eq_top_iff_forall_ne_adj]
  intro a b hab
  have h2 := G.degree_lt_card_verts a
  rw [hreg a, Fintype.card_fin] at h2
  have h3 : G.neighborFinset a = Finset.univ.erase a := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      exact Finset.mem_erase.mpr ⟨hx.ne', Finset.mem_univ x⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
        SimpleGraph.card_neighborFinset_eq_degree, hreg a]
      omega
  have h4 : b ∈ G.neighborFinset a := by
    rw [h3]
    exact Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  exact (SimpleGraph.mem_neighborFinset G a b).mp h4

-- MODULE 4: real arithmetic on the ordered list of roots
theorem p504_sumq {n : ℕ} (k a b : ℝ) (lam : Fin n → ℝ) (hs1 : ∑ i, lam i = 0)
    (hs2 : ∑ i, lam i ^ 2 = (n : ℝ) * k) :
    ∑ i, (lam i - a) * (lam i - b) = (n : ℝ) * k + (n : ℝ) * (a * b) := by
  have h : ∀ i, (lam i - a) * (lam i - b) = lam i ^ 2 - (a + b) * lam i + a * b := by
    intro i
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hs1, hs2]
  ring

theorem p504_tau {n : ℕ} (k : ℝ) (lam : Fin n → ℝ) (hanti : Antitone lam) (h0 : 0 < n)
    (hl0 : lam ⟨0, h0⟩ = k) (hs1 : ∑ i, lam i = 0) (hs2 : ∑ i, lam i ^ 2 = (n : ℝ) * k) (hk : 0 < k) :
    lam ⟨n - 1, by omega⟩ ≤ -1 := by
  have hq := p504_sumq k (lam ⟨n - 1, by omega⟩) k lam hs1 hs2
  have hle : ∑ i, (lam i - lam ⟨n - 1, by omega⟩) * (lam i - k) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    have ha : lam ⟨n - 1, by omega⟩ ≤ lam i := hanti (Fin.le_def.mpr (by have := i.isLt; show i.val ≤ n - 1; omega))
    have hb : lam i ≤ k := by
      rw [← hl0]
      exact hanti (Fin.le_def.mpr (Nat.zero_le _))
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  rw [hq] at hle
  have hn : (0 : ℝ) < n := by exact_mod_cast h0
  have hnk : 0 < (n : ℝ) * k := mul_pos hn hk
  by_contra hc
  have hc' : 0 < 1 + lam ⟨n - 1, by omega⟩ := by linarith [not_le.mp hc]
  nlinarith [mul_pos hnk hc']

theorem p504_core {n : ℕ} (k : ℝ) (lam : Fin n → ℝ) (hanti : Antitone lam) (h1 : 1 < n)
    (hl0 : lam ⟨0, by omega⟩ = k) (hs1 : ∑ i, lam i = 0) (hs2 : ∑ i, lam i ^ 2 = (n : ℝ) * k) (hk : 0 < k)
    (hkn : k + 2 ≤ (n : ℝ)) :
    0 < lam ⟨n - 1, by omega⟩ - n * lam ⟨n - 1, by omega⟩ - k ∧
    k * (n + lam ⟨n - 1, by omega⟩ - k) / (lam ⟨n - 1, by omega⟩ - n * lam ⟨n - 1, by omega⟩ - k)
      ≤ lam ⟨1, h1⟩ ∧
    (k * (n + lam ⟨n - 1, by omega⟩ - k) / (lam ⟨n - 1, by omega⟩ - n * lam ⟨n - 1, by omega⟩ - k)
      = lam ⟨1, h1⟩ ↔
      ∀ i : Fin n, i ≠ ⟨0, by omega⟩ → (lam i - lam ⟨1, h1⟩) * (lam i - lam ⟨n - 1, by omega⟩) = 0) := by
  have hτ := p504_tau k lam hanti (by omega) hl0 hs1 hs2 hk
  have hq := p504_sumq k (lam ⟨1, h1⟩) (lam ⟨n - 1, by omega⟩) lam hs1 hs2
  have hterm : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
      (lam i - lam ⟨1, h1⟩) * (lam i - lam ⟨n - 1, by omega⟩) ≤ 0 := by
    intro i hi
    have hi0 : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have ha : lam ⟨n - 1, by omega⟩ ≤ lam i := hanti (Fin.le_def.mpr (by have := i.isLt; show i.val ≤ n - 1; omega))
    have hb : lam i ≤ lam ⟨1, h1⟩ := hanti (Fin.le_def.mpr (by show 1 ≤ i.val; omega))
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun i => (lam i - lam ⟨1, h1⟩) * (lam i - lam ⟨n - 1, by omega⟩)) (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
  have hR := Finset.sum_nonpos hterm
  have hRz := Finset.sum_eq_zero_iff_of_nonpos hterm
  rw [hq] at hsplit
  simp only [hl0] at hsplit
  generalize lam ⟨n - 1, by omega⟩ = τ at *
  generalize lam ⟨1, h1⟩ = θ at *
  generalize (∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), (lam i - θ) * (lam i - τ)) = R at *
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have hD : 0 < τ - n * τ - k := by nlinarith [mul_nonneg hn1 (show (0 : ℝ) ≤ -1 - τ by linarith)]
  have hkey : θ * (τ - n * τ - k) - k * (n + τ - k) = -R := by linear_combination hsplit
  refine ⟨hD, ?_, ?_⟩
  · rw [div_le_iff₀ hD]
    linarith
  · rw [div_eq_iff hD.ne']
    constructor
    · intro h i hi
      exact (hRz.mp (by linarith)) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    · intro h
      have hR0 : R = 0 := hRz.mpr (fun i hi => h i (Finset.mem_erase.mp hi).1)
      linarith

-- MODULE 5: the matrix N = A * A - a • A + b • 1
def p504_N {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A * A - a • A + b • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem p504_N_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (lam : Fin n → ℝ)
    (h : A.charpoly.roots = Multiset.map lam Finset.univ.val) (a b : ℝ) :
    (p504_N A a b * p504_N A a b).trace = ∑ i, (lam i ^ 2 - a * lam i + b) ^ 2 := by
  have hN : p504_N A a b = Polynomial.aeval A
      (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial ℝ) := by
    unfold p504_N
    rw [Algebra.smul_def, Algebra.smul_def, mul_one]
    simp only [map_add, map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, pow_two]
  rw [hN, ← map_mul, p504_trace_aeval A hA lam h]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  ring

theorem p504_N_symm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (a b : ℝ) (i j : Fin n) :
    p504_N A a b j i = p504_N A a b i j := by
  have hT : (p504_N A a b).transpose = p504_N A a b := by
    unfold p504_N
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_smul,
      Matrix.transpose_one, hA.eq]
  have h := congrFun (congrFun hT i) j
  rw [Matrix.transpose_apply] at h
  exact h

theorem p504_N_row {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k a b : ℝ)
    (h1 : A.mulVec (fun _ => (1 : ℝ)) = fun _ => k) (i : Fin n) :
    ∑ j, p504_N A a b i j = k ^ 2 - a * k + b := by
  have e : ∑ j, p504_N A a b i j = ((p504_N A a b).mulVec (fun _ => (1 : ℝ))) i := by
    simp only [Matrix.mulVec, dotProduct, mul_one]
  have h2 : (fun _ : Fin n => k) = k • (fun _ : Fin n => (1 : ℝ)) := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul, mul_one]
  rw [e]
  unfold p504_N
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, h1, h2, Matrix.mulVec_smul, h1]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  ring

theorem p504_sq_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v w : Fin n) :
    (G.adjMatrix ℝ * G.adjMatrix ℝ) v w = (Nat.card (G.commonNeighbors v w) : ℝ) := by
  have hset : G.commonNeighbors v w = ↑((G.neighborFinset v).filter (fun u => G.Adj u w)) := by
    ext u
    rw [SimpleGraph.mem_commonNeighbors, Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
      SimpleGraph.adj_comm G w u]
  rw [Nat.card_coe_set_eq, hset, Set.ncard_coe_finset, SimpleGraph.adjMatrix_mul_apply]
  simp only [SimpleGraph.adjMatrix_apply]
  rw [Finset.sum_boole]

theorem p504_N_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : ℝ) (v w : Fin n) :
    p504_N (G.adjMatrix ℝ) a b v w = (Nat.card (G.commonNeighbors v w) : ℝ)
      - a * (if G.Adj v w then 1 else 0) + b * (if v = w then 1 else 0) := by
  unfold p504_N
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, p504_sq_apply,
    SimpleGraph.adjMatrix_apply, Matrix.one_apply, smul_eq_mul, smul_eq_mul]

theorem p504_N_sumsq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (a b : ℝ) :
    (p504_N A a b * p504_N A a b).trace = ∑ i, ∑ j, p504_N A a b i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [p504_N_symm A hA a b i j, pow_two]

-- MODULE 6: equality case implies strongly regular
theorem p504_const_of_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hS : A.IsSymm)
    (lam : Fin n → ℝ) (h : A.charpoly.roots = Multiset.map lam Finset.univ.val) (k a b : ℝ) (h0 : 0 < n)
    (h1 : A.mulVec (fun _ => (1 : ℝ)) = fun _ => k) (hl0 : lam ⟨0, h0⟩ = k)
    (hz : ∀ i : Fin n, i ≠ ⟨0, h0⟩ → lam i ^ 2 - a * lam i + b = 0) (v w : Fin n) :
    (n : ℝ) * p504_N A a b v w = k ^ 2 - a * k + b := by
  have htr : (p504_N A a b * p504_N A a b).trace = (k ^ 2 - a * k + b) ^ 2 := by
    rw [p504_N_trace A hA lam h a b, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, h0⟩ : Fin n)),
      Finset.sum_eq_zero, hl0, add_zero]
    intro i hi
    rw [hz i (Finset.mem_erase.mp hi).1]
    exact zero_pow two_ne_zero
  rw [p504_N_sumsq A hS a b] at htr
  have hrow := p504_N_row A k a b h1
  have hexp : ∀ i j, ((n : ℝ) * p504_N A a b i j - (k ^ 2 - a * k + b)) ^ 2
      = (n : ℝ) ^ 2 * p504_N A a b i j ^ 2 - 2 * (n : ℝ) * (k ^ 2 - a * k + b) * p504_N A a b i j
        + (k ^ 2 - a * k + b) ^ 2 := by
    intro i j
    ring
  have hsum : ∑ i, ∑ j, ((n : ℝ) * p504_N A a b i j - (k ^ 2 - a * k + b)) ^ 2 = 0 := by
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow, htr,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))).mp hsum v (Finset.mem_univ v)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hi w (Finset.mem_univ w)
  have hfin := pow_eq_zero_iff (two_ne_zero) |>.mp hj
  linarith

theorem p504_srg_of_eq {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree k)
    (lam : Fin n → ℝ) (hroots : (G.adjMatrix ℝ).charpoly.roots = Multiset.map lam Finset.univ.val)
    (h0 : 0 < n) (hl0 : lam ⟨0, h0⟩ = (k : ℝ)) (θ τ : ℝ)
    (hE : ∀ i : Fin n, i ≠ ⟨0, h0⟩ → (lam i - θ) * (lam i - τ) = 0) :
    ∃ ℓ μ : ℕ, G.IsSRGWith n k ℓ μ := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc : ∀ v w, (n : ℝ) * p504_N (G.adjMatrix ℝ) (θ + τ) (θ * τ) v w
      = (k : ℝ) ^ 2 - (θ + τ) * k + θ * τ := by
    apply p504_const_of_trace (G.adjMatrix ℝ) (p504_herm G) (SimpleGraph.isSymm_adjMatrix G) lam hroots
      (k : ℝ) (θ + τ) (θ * τ) h0 (p504_mulVec_one G hreg) hl0
    intro i hi
    have h := hE i hi
    linear_combination h
  have hadj : ∀ v w v' w', G.Adj v w → G.Adj v' w' →
      Nat.card (G.commonNeighbors v w) = Nat.card (G.commonNeighbors v' w') := by
    intro v w v' w' h h'
    have e1 := hc v w
    have e2 := hc v' w'
    rw [p504_N_apply, if_pos h, if_neg h.ne] at e1
    rw [p504_N_apply, if_pos h', if_neg h'.ne] at e2
    have e3 : (n : ℝ) * ((Nat.card (G.commonNeighbors v w) : ℝ) - (Nat.card (G.commonNeighbors v' w') : ℝ)) = 0 := by
      linear_combination e1 - e2
    have e4 := (mul_eq_zero.mp e3).resolve_left hn
    exact Nat.cast_injective (R := ℝ) (sub_eq_zero.mp e4)
  have hnadj : ∀ v w v' w', v ≠ w → ¬G.Adj v w → v' ≠ w' → ¬G.Adj v' w' →
      Nat.card (G.commonNeighbors v w) = Nat.card (G.commonNeighbors v' w') := by
    intro v w v' w' hvw h hvw' h'
    have e1 := hc v w
    have e2 := hc v' w'
    rw [p504_N_apply, if_neg h, if_neg hvw] at e1
    rw [p504_N_apply, if_neg h', if_neg hvw'] at e2
    have e3 : (n : ℝ) * ((Nat.card (G.commonNeighbors v w) : ℝ) - (Nat.card (G.commonNeighbors v' w') : ℝ)) = 0 := by
      linear_combination e1 - e2
    have e4 := (mul_eq_zero.mp e3).resolve_left hn
    exact Nat.cast_injective (R := ℝ) (sub_eq_zero.mp e4)
  have hl : ∃ ℓ : ℕ, ∀ v w, G.Adj v w → Nat.card (G.commonNeighbors v w) = ℓ := by
    by_cases hex : ∃ v w, G.Adj v w
    · obtain ⟨v0, w0, h0'⟩ := hex
      exact ⟨Nat.card (G.commonNeighbors v0 w0), fun v w h => hadj v w v0 w0 h h0'⟩
    · exact ⟨0, fun v w h => absurd ⟨v, w, h⟩ hex⟩
  have hm : ∃ μ : ℕ, ∀ v w, v ≠ w → ¬G.Adj v w → Nat.card (G.commonNeighbors v w) = μ := by
    by_cases hex : ∃ v w, v ≠ w ∧ ¬G.Adj v w
    · obtain ⟨v0, w0, hne0, h0'⟩ := hex
      exact ⟨Nat.card (G.commonNeighbors v0 w0), fun v w hne h => hnadj v w v0 w0 hne h hne0 h0'⟩
    · exact ⟨0, fun v w hne h => absurd ⟨v, w, hne, h⟩ hex⟩
  obtain ⟨ℓ, hℓ⟩ := hl
  obtain ⟨μ, hμ⟩ := hm
  refine ⟨ℓ, μ, ⟨Fintype.card_fin n, hreg, fun v w h => ?_, fun v w hvw h => ?_⟩⟩
  · exact Fintype.card_eq_nat_card.trans (hℓ v w h)
  · exact Fintype.card_eq_nat_card.trans (hμ v w hvw h)

-- MODULE 7: strongly regular implies the quadratic relation for all roots but the first
theorem p504_eq_of_srg {n k ℓ μ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hsrg : G.IsSRGWith n k ℓ μ) (lam : Fin n → ℝ)
    (hroots : (G.adjMatrix ℝ).charpoly.roots = Multiset.map lam Finset.univ.val)
    (h0 : 0 < n) (hl0 : lam ⟨0, h0⟩ = (k : ℝ)) :
    ∀ i : Fin n, i ≠ ⟨0, h0⟩ → lam i ^ 2 - ((ℓ : ℝ) - μ) * lam i + ((μ : ℝ) - k) = 0 := by
  have hreg := hsrg.regular
  have hent : ∀ v w, p504_N (G.adjMatrix ℝ) ((ℓ : ℝ) - μ) ((μ : ℝ) - k) v w = (μ : ℝ) := by
    intro v w
    rw [p504_N_apply]
    by_cases hvw : v = w
    · subst hvw
      have hd : (Nat.card (G.commonNeighbors v v) : ℝ) = (k : ℝ) := by
        rw [← p504_sq_apply, SimpleGraph.adjMatrix_mul_self_apply_self, hreg v]
      rw [hd, if_neg G.irrefl, if_pos rfl]
      ring
    · by_cases h : G.Adj v w
      · have hd : Nat.card (G.commonNeighbors v w) = ℓ := Fintype.card_eq_nat_card.symm.trans (hsrg.of_adj v w h)
        rw [hd, if_pos h, if_neg hvw]
        ring
      · have hd : Nat.card (G.commonNeighbors v w) = μ :=
          Fintype.card_eq_nat_card.symm.trans (hsrg.of_not_adj hvw h)
        rw [hd, if_neg h, if_neg hvw]
        ring
  have hrow := p504_N_row (G.adjMatrix ℝ) (k : ℝ) ((ℓ : ℝ) - μ) ((μ : ℝ) - k) (p504_mulVec_one G hreg) ⟨0, h0⟩
  simp only [hent, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hrow
  have htr := p504_N_trace (G.adjMatrix ℝ) (p504_herm G) lam hroots ((ℓ : ℝ) - μ) ((μ : ℝ) - k)
  rw [p504_N_sumsq (G.adjMatrix ℝ) (SimpleGraph.isSymm_adjMatrix G)] at htr
  simp only [hent, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htr
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, h0⟩ : Fin n)), hl0, ← hrow] at htr
  have hz : ∑ i ∈ Finset.univ.erase (⟨0, h0⟩ : Fin n), (lam i ^ 2 - ((ℓ : ℝ) - μ) * lam i + ((μ : ℝ) - k)) ^ 2
      = 0 := by
    linear_combination -htr
  intro i hi
  have hi2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hz i
    (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  exact pow_eq_zero_iff (two_ne_zero) |>.mp hi2

-- MODULE 8: assembly
theorem p504_quad (x θ τ e f : ℝ) (h1 : τ ≤ x) (h2 : x ≤ θ) (hx : x ^ 2 - e * x + f = 0)
    (hθ : θ ^ 2 - e * θ + f = 0) (hτ : τ ^ 2 - e * τ + f = 0) : (x - θ) * (x - τ) = 0 := by
  have h3 : (τ - θ) * (τ + θ - e) = 0 := by linear_combination hτ - hθ
  rcases mul_eq_zero.mp h3 with h4 | h4
  · have h5 : x = θ := le_antisymm h2 (by linarith)
    rw [h5, sub_self, zero_mul]
  · have h5 : e = τ + θ := by linarith
    rw [h5] at hx hθ
    linear_combination hx - hθ

theorem p504_all (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree k) (hconn : G.Connected) (htop : G ≠ ⊤)
    (lam : Fin n → ℝ) (hanti : Antitone lam)
    (hroots : (G.adjMatrix ℝ).charpoly.roots = Multiset.map lam Finset.univ.val) (h1 : 1 < n) :
    (k : ℝ) * (n + lam ⟨n - 1, by omega⟩ - k) / (lam ⟨n - 1, by omega⟩ - n * lam ⟨n - 1, by omega⟩ - k)
      ≤ lam ⟨1, h1⟩ ∧
    ((k : ℝ) * (n + lam ⟨n - 1, by omega⟩ - k) / (lam ⟨n - 1, by omega⟩ - n * lam ⟨n - 1, by omega⟩ - k)
      = lam ⟨1, h1⟩ ↔ ∃ ℓ μ : ℕ, G.IsSRGWith n k ℓ μ) := by
  have h0 : 0 < n := by omega
  have hl0 : lam ⟨0, h0⟩ = (k : ℝ) := p504_lam0 G hreg lam hanti hroots h0
  have hs1 := p504_sum1 G lam hroots
  have hs2 := p504_sum2 G hreg lam hroots
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (p504_kpos G hreg hconn h1)
  have hkn : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast p504_klt G hreg htop h1
  obtain ⟨-, hle, hiff⟩ := p504_core (k : ℝ) lam hanti h1 hl0 hs1 hs2 hk hkn
  refine ⟨hle, hiff.trans ⟨fun hE => ?_, fun hS => ?_⟩⟩
  · exact p504_srg_of_eq G hreg lam hroots h0 hl0 _ _ hE
  · obtain ⟨ℓ, μ, hsrg⟩ := hS
    have hq := p504_eq_of_srg G hsrg lam hroots h0 hl0
    intro i hi
    have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have ha : lam ⟨n - 1, by omega⟩ ≤ lam i :=
      hanti (Fin.le_def.mpr (by have := i.isLt; show i.val ≤ n - 1; omega))
    have hb : lam i ≤ lam ⟨1, h1⟩ := hanti (Fin.le_def.mpr (by show 1 ≤ i.val; omega))
    have hθ := hq ⟨1, h1⟩ (fun h => by have := congrArg Fin.val h; exact absurd this one_ne_zero)
    have hτ := hq ⟨n - 1, by omega⟩ (fun h => by have := congrArg Fin.val h; exact absurd this (by show n - 1 ≠ 0; omega))
    exact p504_quad _ _ _ _ _ ha hb (hq i hi) hθ hτ

end Mo224332Corrected

open OMA.S_mo_224332 Mo224332Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_224332.main := by
  constructor
  · intro n k G _ hreg hconn htop lam hanti hroots h1
    exact (p504_all n k G hreg hconn htop lam hanti hroots h1).1
  · intro n k G _ hreg hconn htop lam hanti hroots h1
    exact (p504_all n k G hreg hconn htop lam hanti hroots h1).2
