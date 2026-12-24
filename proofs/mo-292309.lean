import OMAStatements.S_mo_292309

import Mathlib

/-!
# MathOverflow 292309 for every k: Re tr (AB)^k ≤ ½ tr A^(2k) + ½ tr B^(2k) for Hermitian A, B

A word is a product of 2k factors, each A or B. By the Cauchy–Schwarz inequality for the trace form,
|tr(UV)|² ≤ tr(UUᴴ)·tr(VᴴV), and for words U, V of length k the products UUᴴ and VᴴV are again words of length 2k. Let M be
the largest |tr w| over all words. If a word starting with j equal letters attains M, splitting it in the middle gives a
word starting with min(2j, 2k) equal letters that attains M too. So M is attained by A^(2k) or B^(2k), that is
|tr w| ≤ max(tr A^(2k), tr B^(2k)) for every word. Applying this to sA and B/s and choosing s gives the bound
√(tr A^(2k)·tr B^(2k)), which is at most the arithmetic mean.
-/

namespace Mo292309Corrected
open OMA.S_mo_292309

/-- The product of a word in the two letters `A`, `B`. -/
def trWord {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (l : List Bool) : Matrix (Fin n) (Fin n) ℂ :=
  (l.map fun c => if c then A else B).prod

theorem trWord_append {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (l m : List Bool) :
    trWord A B (l ++ m) = trWord A B l * trWord A B m := by
  simp only [trWord, List.map_append, List.prod_append]

theorem trWord_replicate {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (j : ℕ) (c : Bool) :
    trWord A B (List.replicate j c) = (if c then A else B) ^ j := by
  simp only [trWord, List.map_replicate, List.prod_replicate]

theorem trWord_conjTranspose {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (l : List Bool) :
    (trWord A B l).conjTranspose = trWord A B l.reverse := by
  induction l with
  | nil => simp [trWord]
  | cons c l ih =>
    rw [List.reverse_cons, trWord_append, ← ih, ← List.singleton_append, trWord_append,
      Matrix.conjTranspose_mul]
    congr 1
    cases c
    · simpa [trWord] using hB.eq
    · simpa [trWord] using hA.eq

theorem trWord_alternating {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    ∃ l : List Bool, l.length = k + k ∧ trWord A B l = (A * B) ^ k := by
  induction k with
  | zero => exact ⟨[], rfl, by simp [trWord]⟩
  | succ k ih =>
    obtain ⟨l, hl, hw⟩ := ih
    refine ⟨l ++ [true, false], ?_, ?_⟩
    · rw [List.length_append, hl]
      simp only [List.length_cons, List.length_nil]
      omega
    · rw [trWord_append, hw, pow_succ]
      simp [trWord]

theorem norm_trace_mul_conjTranspose {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    ‖(U * U.conjTranspose).trace‖ = ∑ p : Fin n × Fin n, ‖U p.1 p.2‖ ^ 2 := by
  have h : (U * U.conjTranspose).trace = ((∑ p : Fin n × Fin n, ‖U p.1 p.2‖ ^ 2 : ℝ) : ℂ) := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h, Complex.norm_real, Real.norm_of_nonneg]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Cauchy-Schwarz for the trace form. -/
theorem norm_trace_mul_sq_le {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ) :
    ‖(U * V).trace‖ ^ 2 ≤ ‖(U * U.conjTranspose).trace‖ * ‖(V.conjTranspose * V).trace‖ := by
  have hV := norm_trace_mul_conjTranspose V.conjTranspose
  rw [Matrix.conjTranspose_conjTranspose] at hV
  rw [norm_trace_mul_conjTranspose U, hV]
  have h1 : ‖(U * V).trace‖ ≤
      ∑ p : Fin n × Fin n, ‖U p.1 p.2‖ * ‖V.conjTranspose p.1 p.2‖ := by
    have h2 : (U * V).trace = ∑ p : Fin n × Fin n, U p.1 p.2 * V p.2 p.1 := by
      rw [Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [h2]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
    rw [norm_mul, Matrix.conjTranspose_apply, norm_star]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- An extremal word `c^j z₁ z₂` with `|c^j z₁| = |z₂| = k` yields the extremal word
`c^(2j) z₁ z₁ʳ`. -/
theorem trWord_step {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {k : ℕ} {M : ℝ} (hM : 0 < M)
    (hmax : ∀ l : List Bool, l.length = k + k → ‖(trWord A B l).trace‖ ≤ M)
    (j : ℕ) (c : Bool) (z₁ z₂ : List Bool) (h₁ : j + z₁.length = k) (h₂ : z₂.length = k)
    (h : ‖(trWord A B ((List.replicate j c ++ z₁) ++ z₂)).trace‖ = M) :
    ‖(trWord A B (List.replicate (j + j) c ++ (z₁ ++ z₁.reverse))).trace‖ = M := by
  have hcs := norm_trace_mul_sq_le (trWord A B (List.replicate j c ++ z₁)) (trWord A B z₂)
  rw [← trWord_append, h, trWord_conjTranspose hA hB, trWord_conjTranspose hA hB,
    ← trWord_append, ← trWord_append] at hcs
  have hs : ‖(trWord A B (z₂.reverse ++ z₂)).trace‖ ≤ M :=
    hmax _ (by rw [List.length_append, List.length_reverse, h₂])
  have hrot : (trWord A B ((List.replicate j c ++ z₁) ++ (List.replicate j c ++ z₁).reverse)).trace
      = (trWord A B (List.replicate (j + j) c ++ (z₁ ++ z₁.reverse))).trace := by
    rw [List.reverse_append, List.reverse_replicate, ← List.append_assoc, trWord_append,
      Matrix.trace_mul_comm, ← trWord_append, List.replicate_add]
    simp only [List.append_assoc]
  rw [hrot] at hcs
  have ht : ‖(trWord A B (List.replicate (j + j) c ++ (z₁ ++ z₁.reverse))).trace‖ ≤ M :=
    hmax _ (by
      rw [List.length_append, List.length_append, List.length_reverse, List.length_replicate]
      omega)
  refine le_antisymm ht (le_of_mul_le_mul_right ?_ hM)
  calc M * M = M ^ 2 := (sq M).symm
    _ ≤ _ := hcs
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (norm_nonneg _)

theorem trWord_prefix {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {k : ℕ} {M : ℝ} (hM : 0 < M)
    (hmax : ∀ l : List Bool, l.length = k + k → ‖(trWord A B l).trace‖ ≤ M)
    (l₀ : List Bool) (hl₀ : l₀.length = k + k) (h₀ : ‖(trWord A B l₀).trace‖ = M)
    (j : ℕ) (hj : j + 1 ≤ k) :
    ∃ (c : Bool) (z : List Bool), j + 1 + z.length = k + k ∧
      ‖(trWord A B (List.replicate (j + 1) c ++ z)).trace‖ = M := by
  induction j with
  | zero =>
    cases l₀ with
    | nil => simp only [List.length_nil] at hl₀; omega
    | cons c z =>
      refine ⟨c, z, ?_, ?_⟩
      · rw [List.length_cons] at hl₀; omega
      · simpa using h₀
  | succ j ih =>
    obtain ⟨c, z, hz, h⟩ := ih (by omega)
    have h' := trWord_step hA hB hM hmax (j + 1) c (z.take (k - (j + 1))) (z.drop (k - (j + 1)))
      (by rw [List.length_take]; omega) (by rw [List.length_drop]; omega)
      (by rw [List.append_assoc, List.take_append_drop]; exact h)
    refine ⟨c, List.replicate j c ++
      (z.take (k - (j + 1)) ++ (z.take (k - (j + 1))).reverse), ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate, List.length_reverse, List.length_take]
      omega
    · rw [← List.append_assoc, ← List.replicate_add]
      rw [show j + 1 + 1 + j = j + 1 + (j + 1) by omega]
      exact h'

/-- Every word of length `2k` has trace at most `max |tr A^(2k)| |tr B^(2k)|`. -/
theorem norm_trace_trWord_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {k : ℕ} (hk : 1 ≤ k) (l : List Bool) (hl : l.length = k + k) :
    ‖(trWord A B l).trace‖ ≤ max ‖(A ^ (k + k)).trace‖ ‖(B ^ (k + k)).trace‖ := by
  obtain ⟨l₀, hl₀, hmax⟩ := Set.exists_max_image {l : List Bool | l.length = k + k}
    (fun l => ‖(trWord A B l).trace‖) (List.finite_length_eq Bool (k + k)) ⟨l, hl⟩
  refine (hmax l hl).trans ?_
  rcases (norm_nonneg (trWord A B l₀).trace).eq_or_lt with h0 | hM
  · exact (le_of_eq h0.symm).trans (le_max_of_le_left (norm_nonneg _))
  obtain ⟨c, z, hz, h⟩ := trWord_prefix hA hB hM hmax l₀ hl₀ rfl (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at hz h
  have h' := trWord_step hA hB hM hmax k c [] z (by simp) (by omega)
    (by rw [List.append_nil]; exact h)
  rw [List.reverse_nil, List.append_nil, List.append_nil, trWord_replicate] at h'
  refine (le_of_eq h'.symm).trans ?_
  cases c
  · exact le_max_right _ _
  · exact le_max_left _ _

theorem exists_balance {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ t : ℝ, 0 < t ∧ max (t * a) (t⁻¹ * b) ≤ (1 / 2) * a + (1 / 2) * b := by
  rcases ha.eq_or_lt with rfl | ha
  · exact ⟨2, by norm_num, max_le (by linarith) (by linarith)⟩
  rcases hb.eq_or_lt with rfl | hb
  · exact ⟨1 / 2, by norm_num, max_le (by linarith) (by linarith)⟩
  have hp := Real.sqrt_pos.2 ha
  have hq := Real.sqrt_pos.2 hb
  have hpa := Real.mul_self_sqrt ha.le
  have hqb := Real.mul_self_sqrt hb.le
  refine ⟨√b / √a, div_pos hq hp, ?_⟩
  have e1 : √b / √a * a = √a * √b := by
    nth_rewrite 2 [← hpa]
    field_simp
  have e2 : (√b / √a)⁻¹ * b = √a * √b := by
    nth_rewrite 2 [← hqb]
    field_simp
  rw [e1, e2, max_self]
  nlinarith [sq_nonneg (√a - √b)]

theorem norm_trace_even_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (k : ℕ) :
    ‖(A ^ (k + k)).trace‖ = (A ^ (k + k)).trace.re := by
  have h : (A ^ (k + k)).trace = ((∑ p : Fin n × Fin n, ‖(A ^ k) p.1 p.2‖ ^ 2 : ℝ) : ℂ) := by
    rw [Fintype.sum_prod_type, pow_add]
    nth_rewrite 2 [← (hA.pow k).eq]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem isHermitian_real_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (s : ℝ) : ((s : ℂ) • A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hA.eq, ← starRingEnd_apply, Complex.conj_ofReal]

theorem norm_trace_smul_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {s : ℝ} (hs : 0 < s) (m : ℕ) :
    ‖(((s : ℂ) • A) ^ m).trace‖ = s ^ m * ‖(A ^ m).trace‖ := by
  rw [smul_pow, Matrix.trace_smul, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hs.le]

theorem re_trace_mul_pow_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {k : ℕ} (hk : 1 ≤ k) :
    ((A * B) ^ k).trace.re ≤
      (1 / 2) * (A ^ (k + k)).trace.re + (1 / 2) * (B ^ (k + k)).trace.re := by
  rw [← norm_trace_even_pow hA, ← norm_trace_even_pow hB]
  obtain ⟨t, ht, hle⟩ := exists_balance (norm_nonneg (A ^ (k + k)).trace)
    (norm_nonneg (B ^ (k + k)).trace)
  obtain ⟨s, hs, hst⟩ : ∃ s : ℝ, 0 < s ∧ s ^ (k + k) = t :=
    ⟨t ^ (((k + k : ℕ) : ℝ)⁻¹), Real.rpow_pos_of_pos ht _,
      Real.rpow_inv_natCast_pow ht.le (by omega)⟩
  refine le_trans ?_ hle
  obtain ⟨l, hl, hw⟩ := trWord_alternating ((s : ℂ) • A) (((s⁻¹ : ℝ) : ℂ) • B) k
  have h := norm_trace_trWord_le (isHermitian_real_smul hA s) (isHermitian_real_smul hB s⁻¹) hk l hl
  have hprod : ((s : ℂ) • A) * (((s⁻¹ : ℝ) : ℂ) • B) = A * B := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hs.ne', Complex.ofReal_one, one_smul]
  rw [hw, hprod, norm_trace_smul_pow A hs, norm_trace_smul_pow B (inv_pos.2 hs), inv_pow,
    hst] at h
  exact (Complex.re_le_norm _).trans h

end Mo292309Corrected

open OMA.S_mo_292309 Mo292309Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_292309.main := by
  intro n k A B hA hB
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.mul_zero, pow_zero, pow_zero, pow_zero]
    linarith
  · rw [two_mul]
    exact re_trace_mul_pow_le hA hB hk
