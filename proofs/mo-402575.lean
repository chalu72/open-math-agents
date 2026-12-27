import OMAStatements.S_mo_402575

import Mathlib

/-!
# The least upper bound of the sum of the entries of the inverse Gaussian kernel matrix is n

Upper bound: K is the entrywise square of the Gaussian kernel matrix B with 4σ² in place of σ², and B is positive
semidefinite with unit diagonal (entrywise powers of a Gram matrix are positive semidefinite, hence so is the
entrywise exponential). For such B, (Σ z)² ≤ n * zᵀ (B ∘ B) z: write B = S * S with S symmetric and apply
Cauchy-Schwarz to the diagonal of A = S diag(z) S. With z = K⁻¹ 1 this gives invSum ≤ n.
Lower bound: K is positive semidefinite, so n² ≤ invSum * Σ K i j; for points far apart on a line the kernel
matrix is strictly diagonally dominant, hence invertible, and Σ K i j is close to n.
-/

namespace Mo402575Corrected
open OMA.S_mo_402575 Matrix

-- MODULE 1: the kernel exp(-c |x_i - x_j|^2) is positive semidefinite
theorem p433_qf {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    dotProduct (star u) (Matrix.mulVec M u) = ∑ i, ∑ j, u i * M i j * u j := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum, _root_.mul_assoc]

theorem p433_pow_psd {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    (Matrix.of fun i j : Fin n => (inner ℝ (x i) (x j)) ^ m).PosSemidef := by
  induction m with
  | zero =>
    have h := Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin n => (1 : ℝ))
    have e : (Matrix.of fun i j : Fin n => (inner ℝ (x i) (x j)) ^ 0)
        = Matrix.vecMulVec (fun _ : Fin n => (1 : ℝ)) (star fun _ : Fin n => (1 : ℝ)) := by
      ext i j
      simp only [Matrix.of_apply, pow_zero, Matrix.vecMulVec_apply, star_trivial,
        _root_.mul_one]
    rw [e]
    exact h
  | succ m ih =>
    have h := Matrix.PosSemidef.hadamard ih (Matrix.posSemidef_gram ℝ x)
    have e : (Matrix.of fun i j : Fin n => (inner ℝ (x i) (x j)) ^ (m + 1))
        = Matrix.hadamard (Matrix.of fun i j : Fin n => (inner ℝ (x i) (x j)) ^ m)
            (Matrix.gram ℝ x) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.hadamard_apply, Matrix.gram_apply, pow_succ]
    rw [e]
    exact h

theorem p433_partial_psd {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℝ) (ht : 0 ≤ t)
    (N : ℕ) :
    (Matrix.of fun i j : Fin n =>
      ∑ m ∈ Finset.range N, (t * inner ℝ (x i) (x j)) ^ m / (m.factorial : ℝ)).PosSemidef := by
  induction N with
  | zero =>
    have e : (Matrix.of fun i j : Fin n =>
        ∑ m ∈ Finset.range 0, (t * inner ℝ (x i) (x j)) ^ m / (m.factorial : ℝ)) = 0 := by
      ext i j
      simp only [Matrix.of_apply, Finset.range_zero, Finset.sum_empty, Matrix.zero_apply]
    rw [e]
    exact Matrix.PosSemidef.zero
  | succ N ih =>
    have hc : (0 : ℝ) ≤ t ^ N / (N.factorial : ℝ) := by positivity
    have h := Matrix.PosSemidef.add ih (Matrix.PosSemidef.smul (p433_pow_psd x N) hc)
    have e : (Matrix.of fun i j : Fin n =>
        ∑ m ∈ Finset.range (N + 1), (t * inner ℝ (x i) (x j)) ^ m / (m.factorial : ℝ))
        = (Matrix.of fun i j : Fin n =>
            ∑ m ∈ Finset.range N, (t * inner ℝ (x i) (x j)) ^ m / (m.factorial : ℝ))
          + (t ^ N / (N.factorial : ℝ)) • (Matrix.of fun i j : Fin n => (inner ℝ (x i) (x j)) ^ N) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Finset.sum_range_succ,
        smul_eq_mul, mul_pow]
      ring
    rw [e]
    exact h

theorem p433_exp_form {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℝ) (ht : 0 ≤ t)
    (u : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, u i * Real.exp (t * inner ℝ (x i) (x j)) * u j := by
  have hlim : Filter.Tendsto
      (fun N : ℕ => ∑ i, ∑ j, u i *
        (∑ m ∈ Finset.range N, (t * inner ℝ (x i) (x j)) ^ m / (m.factorial : ℝ)) * u j)
      Filter.atTop (nhds (∑ i, ∑ j, u i * Real.exp (t * inner ℝ (x i) (x j)) * u j)) := by
    refine tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => ?_))
    refine Filter.Tendsto.mul (Filter.Tendsto.mul tendsto_const_nhds ?_) tendsto_const_nhds
    have h := (NormedSpace.expSeries_div_hasSum_exp (t * inner ℝ (x i) (x j))).tendsto_sum_nat
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h
  refine ge_of_tendsto' hlim (fun N => ?_)
  have h := Matrix.PosSemidef.dotProduct_mulVec_nonneg (p433_partial_psd x t ht N) u
  rw [p433_qf] at h
  exact h

theorem p433_gauss_form {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (c : ℝ) (hc : 0 ≤ c)
    (u : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, u i * Real.exp (-(c * ‖x i - x j‖ ^ 2)) * u j := by
  have h := p433_exp_form x (2 * c) (by positivity)
    (fun i => u i * Real.exp (-(c * ‖x i‖ ^ 2)))
  have e : ∀ i j : Fin n, u i * Real.exp (-(c * ‖x i - x j‖ ^ 2)) * u j
      = (u i * Real.exp (-(c * ‖x i‖ ^ 2))) * Real.exp (2 * c * inner ℝ (x i) (x j))
        * (u j * Real.exp (-(c * ‖x j‖ ^ 2))) := by
    intro i j
    have e1 : -(c * ‖x i - x j‖ ^ 2)
        = -(c * ‖x i‖ ^ 2) + 2 * c * inner ℝ (x i) (x j) + -(c * ‖x j‖ ^ 2) := by
      rw [norm_sub_sq_real]
      ring
    rw [e1, Real.exp_add, Real.exp_add]
    ring
  simp only [e]
  exact h

theorem p433_gauss_psd {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (c : ℝ) (hc : 0 ≤ c) :
    (Matrix.of fun i j : Fin n => Real.exp (-(c * ‖x i - x j‖ ^ 2))).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun u => ?_)
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, norm_sub_rev (x j) (x i)]
  · rw [p433_qf]
    exact p433_gauss_form x c hc u

-- MODULE 2: Hadamard-square inequality for a PSD matrix with unit diagonal
theorem p433_sum4 {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ a, ∑ b, f i j a b = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  calc ∑ i, ∑ j, ∑ a, ∑ b, f i j a b
      = ∑ i, ∑ a, ∑ j, ∑ b, f i j a b := Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ a, ∑ i, ∑ j, ∑ b, f i j a b := Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ j, f i j a b :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun i _ => Finset.sum_comm))
    _ = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := Finset.sum_congr rfl (fun a _ => Finset.sum_comm)

theorem p433_hsq_aux {n : ℕ} (B Y : Matrix (Fin n) (Fin n) ℝ)
    (hY : ∀ i j, B i j = ∑ a, Y i a * Y j a) (h1 : ∀ i, B i i = 1) (z : Fin n → ℝ) :
    (∑ i, z i) ^ 2 ≤ (n : ℝ) * ∑ i, ∑ j, z i * (B i j) ^ 2 * z j := by
  have hA1 : ∑ a, (∑ i, z i * Y i a * Y i a) = ∑ i, z i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h := h1 i
    rw [hY i i] at h
    calc ∑ a, z i * Y i a * Y i a = z i * ∑ a, Y i a * Y i a := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun a _ => _root_.mul_assoc _ _ _)
      _ = z i := by rw [h, _root_.mul_one]
  have hA2 : ∑ i, ∑ j, z i * (B i j) ^ 2 * z j
      = ∑ a, ∑ b, (∑ i, z i * Y i a * Y i b) ^ 2 := by
    have hl : ∀ i j, z i * (B i j) ^ 2 * z j
        = ∑ a, ∑ b, (z i * Y i a * Y i b) * (z j * Y j a * Y j b) := by
      intro i j
      rw [hY i j, sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun b _ => by ring)
    have hr : ∀ a b, (∑ i, z i * Y i a * Y i b) ^ 2
        = ∑ i, ∑ j, (z i * Y i a * Y i b) * (z j * Y j a * Y j b) := by
      intro a b
      rw [sq, Finset.sum_mul_sum]
    simp only [hl, hr]
    exact p433_sum4 _
  have hd : ∀ a, (∑ i, z i * Y i a * Y i a) ^ 2 ≤ ∑ b, (∑ i, z i * Y i a * Y i b) ^ 2 :=
    fun a => Finset.single_le_sum (f := fun b => (∑ i, z i * Y i a * Y i b) ^ 2)
      (fun b _ => sq_nonneg _) (Finset.mem_univ a)
  have hc := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun a => ∑ i, z i * Y i a * Y i a)
  rw [hA1, Finset.card_univ, Fintype.card_fin] at hc
  rw [hA2]
  refine le_trans hc ?_
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => hd a)) (Nat.cast_nonneg n)

open scoped MatrixOrder in
theorem p433_hsq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosSemidef)
    (h1 : ∀ i, B i i = 1) (z : Fin n → ℝ) :
    (∑ i, z i) ^ 2 ≤ (n : ℝ) * ∑ i, ∑ j, z i * (B i j) ^ 2 * z j := by
  have hs : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hh : (CFC.sqrt B).IsHermitian := (CFC.sqrt_nonneg B).posSemidef.isHermitian
  refine p433_hsq_aux B (CFC.sqrt B) (fun i j => ?_) h1 z
  have e : B i j = (CFC.sqrt B * CFC.sqrt B) i j := by rw [hs]
  rw [e, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have h2 := Matrix.IsHermitian.apply hh a j
  rw [star_trivial] at h2
  rw [h2]

-- MODULE 3: the upper bound invSum <= n
theorem p433_w {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hu : IsUnit K.det) (i : Fin n) :
    ∑ j, K i j * (∑ k, K⁻¹ j k) = 1 := by
  have h := Matrix.mul_nonsing_inv K hu
  calc ∑ j, K i j * (∑ k, K⁻¹ j k) = ∑ k, ∑ j, K i j * K⁻¹ j k := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ k, (K * K⁻¹) i k := by simp only [Matrix.mul_apply]
    _ = ∑ k, (1 : Matrix (Fin n) (Fin n) ℝ) i k := by rw [h]
    _ = 1 := by simp only [Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem p433_gaussK_sq {d n : ℕ} (σ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    gaussK σ x i j = (Real.exp (-(1 / (4 * σ ^ 2) * ‖x i - x j‖ ^ 2))) ^ 2 := by
  rw [sq, ← Real.exp_add]
  show Real.exp (-‖x i - x j‖ ^ 2 / (2 * σ ^ 2)) = _
  congr 1
  ring

theorem p433_gaussK_eq {d n : ℕ} (σ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    gaussK σ x i j = Real.exp (-(1 / (2 * σ ^ 2) * ‖x i - x j‖ ^ 2)) := by
  show Real.exp (-‖x i - x j‖ ^ 2 / (2 * σ ^ 2)) = _
  congr 1
  ring

theorem p433_upper {d n : ℕ} (σ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hu : IsUnit (gaussK σ x).det) : invSum (gaussK σ x) ≤ (n : ℝ) := by
  have hB := p433_gauss_psd x (1 / (4 * σ ^ 2)) (by positivity)
  have h1 : ∀ i : Fin n, (Matrix.of fun i j : Fin n =>
      Real.exp (-(1 / (4 * σ ^ 2) * ‖x i - x j‖ ^ 2))) i i = 1 := by
    intro i
    rw [Matrix.of_apply, sub_self, norm_zero]
    norm_num
  have h := p433_hsq _ hB h1 (fun i => ∑ k, (gaussK σ x)⁻¹ i k)
  have e : ∑ i, ∑ j, (∑ k, (gaussK σ x)⁻¹ i k) * ((Matrix.of fun i j : Fin n =>
      Real.exp (-(1 / (4 * σ ^ 2) * ‖x i - x j‖ ^ 2))) i j) ^ 2 * (∑ k, (gaussK σ x)⁻¹ j k)
      = ∑ i, ∑ k, (gaussK σ x)⁻¹ i k := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    calc ∑ j, (∑ k, (gaussK σ x)⁻¹ i k) * ((Matrix.of fun i j : Fin n =>
          Real.exp (-(1 / (4 * σ ^ 2) * ‖x i - x j‖ ^ 2))) i j) ^ 2 * (∑ k, (gaussK σ x)⁻¹ j k)
        = (∑ k, (gaussK σ x)⁻¹ i k) * ∑ j, gaussK σ x i j * (∑ k, (gaussK σ x)⁻¹ j k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Matrix.of_apply, ← p433_gaussK_sq σ x i j, _root_.mul_assoc]
      _ = ∑ k, (gaussK σ x)⁻¹ i k := by rw [p433_w _ hu i, _root_.mul_one]
  rw [e] at h
  have hS : invSum (gaussK σ x) = ∑ i, ∑ k, (gaussK σ x)⁻¹ i k := rfl
  rw [← hS] at h
  by_contra hc
  have hc' : (n : ℝ) < invSum (gaussK σ x) := lt_of_not_ge hc
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

-- MODULE 4: the lower bound (widely spaced points on a line)
theorem p433_cs {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hsym : ∀ i j, K i j = K j i)
    (hpsd : ∀ u : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, u i * K i j * u j) (w : Fin n → ℝ)
    (hw : ∀ i, ∑ j, K i j * w j = 1) :
    (n : ℝ) ^ 2 ≤ (∑ i, w i) * ∑ i, ∑ j, K i j := by
  have hP : ∑ i, ∑ j, w i * (K i j * w j) = ∑ i, w i := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum, hw i, _root_.mul_one]
  have hQ : ∑ i, ∑ j, K i j * w j = (n : ℝ) := by
    simp only [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, _root_.mul_one]
  have hR : ∑ i, ∑ j, K j i * w i = (n : ℝ) := by
    rw [Finset.sum_comm]
    exact hQ
  have hq : ∀ t : ℝ, 0 ≤ (∑ i, w i) * (t * t) + (-(2 * (n : ℝ))) * t + ∑ i, ∑ j, K i j := by
    intro t
    have h := hpsd (fun i => t * w i - 1)
    have e1 : ∀ i j, (t * w i - 1) * K i j * (t * w j - 1)
        = t * t * (w i * (K i j * w j)) - t * (K j i * w i) - t * (K i j * w j) + K i j := by
      intro i j
      rw [hsym j i]
      ring
    have e2 : ∑ i, ∑ j, (t * t * (w i * (K i j * w j)) - t * (K j i * w i) - t * (K i j * w j)
          + K i j)
        = t * t * (∑ i, ∑ j, w i * (K i j * w j)) - t * (∑ i, ∑ j, K j i * w i)
          - t * (∑ i, ∑ j, K i j * w j) + ∑ i, ∑ j, K i j := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    simp only [e1] at h
    rw [e2, hP, hQ, hR] at h
    linarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  have e3 : (-(2 * (n : ℝ))) ^ 2 = 4 * (n : ℝ) ^ 2 := by ring
  rw [e3] at hd
  linarith

theorem p433_lower {d n : ℕ} (hd : 1 ≤ d) (σ : ℝ) (hσ : 0 < σ) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : Fin n → EuclideanSpace ℝ (Fin d), Function.Injective x ∧
      IsUnit (gaussK σ x).det ∧ (n : ℝ) - ε < invSum (gaussK σ x) := by
  obtain ⟨m, hm0, hm1, hmε⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ m ≤ ε :=
    ⟨min 1 ε, lt_min one_pos hε, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((n : ℝ) ^ 2 + 1) / m := ⟨_, rfl⟩
  have hTpos : 0 < T := by
    rw [hT]
    positivity
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Real.exp (-T) := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hq]
    exact Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hq]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hTpos)
  have hqT : q * T < 1 := by
    have h1 := Real.add_one_le_exp T
    have h2 : q * Real.exp T = 1 := by
      rw [hq, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [mul_le_mul_of_nonneg_left h1 hq0.le]
  have hTm : T * m = (n : ℝ) ^ 2 + 1 := by
    rw [hT]
    field_simp
  have hqm : ((n : ℝ) ^ 2 + 1) * q < m := by
    nlinarith [mul_lt_mul_of_pos_right hqT hm0]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnq : (n : ℝ) * q < 1 := by
    nlinarith [mul_nonneg (by nlinarith [sq_nonneg ((n : ℝ) - 1)] : (0 : ℝ) ≤ (n : ℝ) ^ 2 + 1 - n)
      hq0.le]
  have hn2q : (n : ℝ) ^ 2 * q < ε := by nlinarith
  obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 < L ∧ L ^ 2 / (2 * σ ^ 2) = T := by
    refine ⟨σ * Real.sqrt (2 * T), by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 :=
    ⟨EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), by simp only [PiLp.norm_single, norm_one]⟩
  obtain ⟨x, hx⟩ : ∃ x : Fin n → EuclideanSpace ℝ (Fin d),
      ∀ i, x i = (((i : ℕ) : ℝ) * L) • e := ⟨_, fun _ => rfl⟩
  have hnorm : ∀ i j : Fin n,
      ‖x i - x j‖ ^ 2 = (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2 * L ^ 2 := by
    intro i j
    rw [hx i, hx j, ← sub_smul, ← _root_.sub_mul, norm_smul, he, _root_.mul_one, Real.norm_eq_abs, sq_abs,
      mul_pow]
  have hKdef : ∀ i j : Fin n,
      gaussK σ x i j = Real.exp (-‖x i - x j‖ ^ 2 / (2 * σ ^ 2)) := fun i j => rfl
  have hoff : ∀ i j : Fin n, i ≠ j → gaussK σ x i j ≤ q := by
    intro i j hij
    rw [hKdef, hq, hnorm]
    apply Real.exp_le_exp.mpr
    have h1 : (1 : ℝ) ≤ (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2 := by
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have h' : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
        nlinarith
      · have h' : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
        nlinarith
    rw [← hL]
    have e1 : -((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2 * L ^ 2) / (2 * σ ^ 2)
        = -((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2 * (L ^ 2 / (2 * σ ^ 2))) := by ring
    rw [e1]
    have hpos : 0 ≤ L ^ 2 / (2 * σ ^ 2) := by positivity
    nlinarith
  have hdiag : ∀ i : Fin n, gaussK σ x i i = 1 := by
    intro i
    rw [hKdef, sub_self, norm_zero]
    norm_num
  have hpos : ∀ i j : Fin n, 0 < gaussK σ x i j := fun i j => by
    rw [hKdef]
    exact Real.exp_pos _
  have hsym : ∀ i j : Fin n, gaussK σ x i j = gaussK σ x j i := fun i j => by
    rw [hKdef, hKdef, norm_sub_rev]
  have hinj : Function.Injective x := by
    intro i j hij
    by_contra hne
    have h := hoff i j hne
    rw [hKdef, hij, sub_self, norm_zero] at h
    norm_num at h
    linarith
  have hu : IsUnit (gaussK σ x).det := by
    rw [isUnit_iff_ne_zero]
    apply det_ne_zero_of_sum_row_lt_diag
    intro k
    rw [hdiag k, norm_one]
    calc ∑ j ∈ Finset.univ.erase k, ‖gaussK σ x k j‖
        ≤ ∑ j ∈ Finset.univ.erase k, q := Finset.sum_le_sum (fun j hj => by
          rw [Real.norm_eq_abs, abs_of_pos (hpos k j)]
          exact hoff k j (Finset.ne_of_mem_erase hj).symm)
      _ = ((Finset.univ.erase k).card : ℝ) * q := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * q := by
          apply mul_le_mul_of_nonneg_right _ hq0.le
          have hcard : (Finset.univ.erase k).card ≤ n := by
            have h := Finset.card_le_univ (Finset.univ.erase k)
            rw [Fintype.card_fin] at h
            exact h
          exact_mod_cast hcard
      _ < 1 := hnq
  refine ⟨x, hinj, hu, ?_⟩
  have hS : invSum (gaussK σ x) = ∑ i, ∑ k, (gaussK σ x)⁻¹ i k := rfl
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    rw [hS]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero]
    linarith
  · have hform : ∀ u : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, u i * gaussK σ x i j * u j := by
      intro u
      have h := p433_gauss_form x (1 / (2 * σ ^ 2)) (by positivity) u
      simp only [← p433_gaussK_eq σ x] at h
      exact h
    have hcs := p433_cs (gaussK σ x) hsym hform (fun i => ∑ k, (gaussK σ x)⁻¹ i k)
      (p433_w _ hu)
    rw [← hS] at hcs
    have ha : ∑ i, ∑ j, gaussK σ x i j ≤ (n : ℝ) + (n : ℝ) ^ 2 * q := by
      calc ∑ i, ∑ j, gaussK σ x i j
          ≤ ∑ i : Fin n, ∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) + q) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by
              by_cases h : i = j
              · rw [if_pos h, ← h, hdiag]
                linarith
              · rw [if_neg h]
                linarith [hoff i j h]))
        _ = (n : ℝ) + (n : ℝ) ^ 2 * q := by
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, _root_.mul_one]
            ring
    have ha0 : 0 ≤ ∑ i, ∑ j, gaussK σ x i j :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => (hpos i j).le))
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hSpos : 0 < invSum (gaussK σ x) := by
      by_contra hc
      have hc' : invSum (gaussK σ x) ≤ 0 := le_of_not_gt hc
      nlinarith [mul_nonneg (neg_nonneg.mpr hc') ha0]
    have h1 : (n : ℝ) ^ 2 ≤ invSum (gaussK σ x) * ((n : ℝ) + (n : ℝ) ^ 2 * q) :=
      hcs.trans (mul_le_mul_of_nonneg_left ha hSpos.le)
    have h2 : (n : ℝ) ≤ invSum (gaussK σ x) * (1 + (n : ℝ) * q) := by
      have h : (n : ℝ) * n ≤ n * (invSum (gaussK σ x) * (1 + (n : ℝ) * q)) := by linarith
      exact le_of_mul_le_mul_left h (by linarith)
    have h3 : (n : ℝ) - (n : ℝ) ^ 2 * q ≤ invSum (gaussK σ x) := by
      have h : ((n : ℝ) - (n : ℝ) ^ 2 * q) * (1 + (n : ℝ) * q)
          ≤ invSum (gaussK σ x) * (1 + (n : ℝ) * q) := by
        nlinarith [mul_nonneg hn0 (sq_nonneg ((n : ℝ) * q))]
      exact le_of_mul_le_mul_right h (by positivity)
    linarith

end Mo402575Corrected

open OMA.S_mo_402575 Mo402575Corrected Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_402575.main := by
  refine ⟨?_, ?_⟩
  · intro r hr0 hr1 K J
    have h2 : r ^ 2 < 1 := by nlinarith
    have hne : 1 - r ^ 2 ≠ 0 := by linarith
    have hne' : 1 + r ≠ 0 := by linarith
    have hs : (∑ i, ∑ j, J i j)
        = 1 / (1 - r ^ 2) + -r / (1 - r ^ 2) + (-r / (1 - r ^ 2) + 1 / (1 - r ^ 2)) := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      rfl
    have hv : (∑ i, ∑ j, J i j) = 2 / (1 + r) := by
      rw [hs]
      have hf : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      have hne2 : 1 - r ≠ 0 := by linarith
      rw [hf]
      field_simp
      ring
    refine ⟨?_, hv, ?_⟩
    · have e1 : 1 * (1 / (1 - r ^ 2)) + r * (-r / (1 - r ^ 2)) = 1 := by
        field_simp
        ring
      have e2 : 1 * (-r / (1 - r ^ 2)) + r * (1 / (1 - r ^ 2)) = 0 := by ring
      have e3 : r * (1 / (1 - r ^ 2)) + 1 * (-r / (1 - r ^ 2)) = 0 := by ring
      have e4 : r * (-r / (1 - r ^ 2)) + 1 * (1 / (1 - r ^ 2)) = 1 := by
        field_simp
        ring
      show !![1, r; r, 1] * !![1 / (1 - r ^ 2), -r / (1 - r ^ 2); -r / (1 - r ^ 2), 1 / (1 - r ^ 2)]
        = (1 : Matrix (Fin 2) (Fin 2) ℝ)
      rw [Matrix.mul_fin_two, e1, e2, e3, e4, Matrix.one_fin_two]
    · rw [hv, div_le_iff₀ (by linarith)]
      linarith
  · intro d n hd σ hσ
    refine ⟨?_, ?_⟩
    · rintro s ⟨x, -, hu, rfl⟩
      exact p433_upper σ x hu
    · intro b hb
      by_contra hc
      have hc' : b < (n : ℝ) := lt_of_not_ge hc
      obtain ⟨x, hx, hu, hlt⟩ := p433_lower (n := n) hd σ hσ ((n : ℝ) - b) (by linarith)
      have h := hb ⟨x, hx, hu, rfl⟩
      linarith
