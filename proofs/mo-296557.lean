import OMAStatements.S_mo_296557

import Mathlib

/-!
# Lower and upper bounds for the half-L¹ score

Both bounds are from a comment by ckpxgfnksd-max in issue 237569.
Orthogonality: for injective positive frequencies, ∫ wave² = π Σ (a² + b²).
Lower bound: wave² ≤ N Σ (a² + b²) pointwise (Cauchy-Schwarz), so 1 = ∫ wave² ≤ sqrt(N/π) ∫ |wave|.
Upper bound: frequencies 2i+1 with coefficients proportional to 2N-2i-1. With V the sum of
(2N-2i-1) cos((2i+1)x) and W = N + 2 Σ (N-1-k) cos((2k+2)x) one has V sin² x = cos x sin²(Nx) and
W sin² x = sin²(Nx), hence |V| ≤ W almost everywhere, and ∫ W = 2πN.
Truncation (first conjunct): by Weierstrass, |y| is uniformly close to a polynomial P on the range of wave;
∫ P(wave) depends on the frequencies only through the set of vanishing signed sums of bounded length, a
finite set of patterns, and one representative per pattern is chosen.
The two-frequency example is the upper bound at N = 2.
-/

namespace Mo296557Corrected
open OMA.S_mo_296557 MeasureTheory

-- MODULE 1: complex form, orthogonality, sup bound, lower bound (conjunct 3)
def p445_fr {N : ℕ} (n : Fin N → ℕ) (j : Fin N × Bool) : ℤ := if j.2 then (n j.1 : ℤ) else -(n j.1 : ℤ)

noncomputable def p445_co {N : ℕ} (a b : Fin N → ℝ) (j : Fin N × Bool) : ℂ :=
  if j.2 then ((a j.1 : ℂ) - (b j.1 : ℂ) * Complex.I) / 2 else ((a j.1 : ℂ) + (b j.1 : ℂ) * Complex.I) / 2

theorem p445_term (k : ℕ) (a b x : ℝ) :
    ((a * Real.cos (k * x) + b * Real.sin (k * x) : ℝ) : ℂ) =
      ((a : ℂ) - (b : ℂ) * Complex.I) / 2 * Complex.exp (Complex.I * (((k : ℤ) : ℂ)) * (x : ℂ)) +
      ((a : ℂ) + (b : ℂ) * Complex.I) / 2 * Complex.exp (Complex.I * (((-(k : ℤ) : ℤ)) : ℂ) * (x : ℂ)) := by
  have h1 : Complex.I * (((k : ℤ) : ℂ)) * (x : ℂ) = ((k : ℂ) * (x : ℂ)) * Complex.I := by push_cast; ring
  have h2 : Complex.I * (((-(k : ℤ) : ℤ)) : ℂ) * (x : ℂ) = -((k : ℂ) * (x : ℂ)) * Complex.I := by push_cast; ring
  rw [h1, h2]
  push_cast
  rw [Complex.cos, Complex.sin]
  ring

theorem p445_wave_eq {N : ℕ} (n : Fin N → ℕ) (a b : Fin N → ℝ) (x : ℝ) :
    ((wave n a b x : ℝ) : ℂ) =
      ∑ j : Fin N × Bool, p445_co a b j * Complex.exp (Complex.I * ((p445_fr n j : ℤ) : ℂ) * (x : ℂ)) := by
  rw [Fintype.sum_prod_type]
  unfold wave
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, p445_term]
  simp only [p445_co, p445_fr, ↓reduceIte, Bool.false_eq_true]

theorem p445_int_exp (m : ℤ) :
    (∫ x in (0:ℝ)..2*Real.pi, Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) =
      if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hm : m = 0
  · rw [if_pos hm, hm]
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const, sub_zero]
    rw [Complex.real_smul, mul_one]
  · rw [if_neg hm]
    have hc : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

theorem p445_sq_int {N : ℕ} (n : Fin N → ℕ) (a b : Fin N → ℝ) :
    (((∫ x in (0:ℝ)..2*Real.pi, (wave n a b x)^2 : ℝ)) : ℂ) =
      ∑ j : Fin N × Bool, ∑ j' : Fin N × Bool, p445_co a b j * p445_co a b j' *
        (if p445_fr n j + p445_fr n j' = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) := by
  rw [← intervalIntegral.integral_ofReal]
  have h : ∀ x : ℝ, (((wave n a b x)^2 : ℝ) : ℂ) = ∑ j : Fin N × Bool, ∑ j' : Fin N × Bool,
      p445_co a b j * p445_co a b j' *
        Complex.exp (Complex.I * ((p445_fr n j + p445_fr n j' : ℤ) : ℂ) * (x : ℂ)) := by
    intro x
    rw [Complex.ofReal_pow, p445_wave_eq, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp only [h]
  rw [intervalIntegral.integral_finsetSum (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [intervalIntegral.integral_const_mul, p445_int_exp]

theorem p445_fr_flip {N : ℕ} (n : Fin N → ℕ) (hn : valid n) (j j' : Fin N × Bool) :
    p445_fr n j + p445_fr n j' = 0 ↔ j' = (j.1, !j.2) := by
  obtain ⟨i, s⟩ := j
  obtain ⟨i', s'⟩ := j'
  have hp := hn.2 i
  have hp' := hn.2 i'
  have hinj : n i = n i' ↔ i = i' := hn.1.eq_iff
  rcases s with _ | _ <;> rcases s' with _ | _
  · simp only [p445_fr, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, Bool.not_false, and_false, iff_false]
    omega
  · simp only [p445_fr, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, Bool.not_false, and_true]
    rw [eq_comm (a := i'), ← hinj]
    omega
  · simp only [p445_fr, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, Bool.not_true, and_true]
    rw [eq_comm (a := i'), ← hinj]
    omega
  · simp only [p445_fr, ↓reduceIte, Prod.mk.injEq, Bool.not_true, Bool.true_eq_false, and_false, iff_false]
    omega

theorem p445_orth {N : ℕ} (n : Fin N → ℕ) (a b : Fin N → ℝ) (hn : valid n) :
    (∫ x in (0:ℝ)..2*Real.pi, (wave n a b x)^2) = Real.pi * ∑ i, (a i ^ 2 + b i ^ 2) := by
  apply Complex.ofReal_injective
  rw [p445_sq_int]
  have h : ∀ j : Fin N × Bool, (∑ j' : Fin N × Bool, p445_co a b j * p445_co a b j' *
      (if p445_fr n j + p445_fr n j' = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0)) =
      p445_co a b j * p445_co a b (j.1, !j.2) * ((2 * Real.pi : ℝ) : ℂ) := by
    intro j
    simp only [p445_fr_flip n hn j]
    rw [Finset.sum_eq_single (j.1, !j.2)]
    · rw [if_pos rfl]
    · intro c _ hc
      rw [if_neg hc, mul_zero]
    · intro hc
      exact absurd (Finset.mem_univ _) hc
  rw [Finset.sum_congr rfl (fun j _ => h j), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, p445_co, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (-(b i : ℂ)^2 * (Real.pi : ℂ)) * Complex.I_sq

theorem p445_sq_le {N : ℕ} (n : Fin N → ℕ) (a b : Fin N → ℝ) (x : ℝ) :
    (wave n a b x)^2 ≤ N * ∑ i, (a i ^ 2 + b i ^ 2) := by
  unfold wave
  have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
    (f := fun i => a i * Real.cos (n i * x) + b i * Real.sin (n i * x))
  rw [Finset.card_univ, Fintype.card_fin] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg N))
  have h2 : (a i ^ 2 + b i ^ 2) * (Real.sin (n i * x) ^ 2 + Real.cos (n i * x) ^ 2) = a i ^ 2 + b i ^ 2 := by
    rw [Real.sin_sq_add_cos_sq, mul_one]
  nlinarith [sq_nonneg (a i * Real.sin (n i * x) - b i * Real.cos (n i * x)), h2]

theorem p445_cont {N : ℕ} (n : Fin N → ℕ) (a b : Fin N → ℝ) : Continuous (wave n a b) := by
  have h : wave n a b = fun x => ∑ i, (a i * Real.cos (n i*x) + b i * Real.sin (n i*x)) := by
    funext x
    rfl
  rw [h]
  fun_prop

theorem p445_lower (N : ℕ) (n : Fin N → ℕ) (a b : Fin N → ℝ) (hn : valid n)
    (h1 : (∫ x in (0:ℝ)..2*Real.pi, (wave n a b x)^2) = 1) :
    Real.sqrt Real.pi / (2 * Real.sqrt N) ≤ score n a b := by
  have hpi := Real.pi_pos
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  have hS : ∑ i, (a i ^ 2 + b i ^ 2) = 1 / Real.pi := by
    rw [p445_orth n a b hn] at h1
    rw [eq_div_iff hpi.ne']
    linarith
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.sqrt N / Real.sqrt Real.pi := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by
    rw [hR]
    positivity
  have hw : ∀ x, |wave n a b x| ≤ R := by
    intro x
    refine abs_le_of_sq_le_sq ?_ hR0
    have h2 := p445_sq_le n a b x
    rw [hS] at h2
    rw [hR, div_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt hpi.le]
    calc (wave n a b x)^2 ≤ (N : ℝ) * (1 / Real.pi) := h2
      _ = (N : ℝ) / Real.pi := by ring
  have hcont := p445_cont n a b
  have hint : (1:ℝ) ≤ R * ∫ x in (0:ℝ)..2*Real.pi, |wave n a b x| := by
    rw [← h1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by positivity) ((hcont.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul hcont.abs).intervalIntegrable _ _) ?_
    intro x _
    calc (wave n a b x)^2 = |wave n a b x| * |wave n a b x| := by rw [abs_mul_abs_self, sq]
      _ ≤ R * |wave n a b x| := mul_le_mul_of_nonneg_right (hw x) (abs_nonneg _)
  have hI : score n a b = (∫ x in (0:ℝ)..2*Real.pi, |wave n a b x|)/2 := rfl
  have hN : 0 < Real.sqrt N := by
    by_contra hc
    have h0 : Real.sqrt N = 0 := le_antisymm (not_lt.mp hc) (Real.sqrt_nonneg _)
    rw [hR, h0, zero_div, zero_mul] at hint
    linarith
  rw [hI, div_le_div_iff₀ (by positivity) (by norm_num)]
  rw [hR, div_mul_eq_mul_div, le_div_iff₀ hsp, one_mul] at hint
  linarith

-- MODULE 2: integrals of powers depend only on the vanishing relations; frequency truncation (conjunct 1)
theorem p445_pow_int {N : ℕ} (n : Fin N → ℕ) (a b : Fin N → ℝ) (k : ℕ) :
    (((∫ x in (0:ℝ)..2*Real.pi, (wave n a b x)^k : ℝ)) : ℂ) =
      ∑ t : Fin k → Fin N × Bool, (∏ l, p445_co a b (t l)) *
        (if ∑ l, p445_fr n (t l) = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) := by
  rw [← intervalIntegral.integral_ofReal]
  have h : ∀ x : ℝ, (((wave n a b x)^k : ℝ) : ℂ) = ∑ t : Fin k → Fin N × Bool,
      (∏ l, p445_co a b (t l)) * Complex.exp (Complex.I * ((∑ l, p445_fr n (t l) : ℤ) : ℂ) * (x : ℂ)) := by
    intro x
    have hp := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset (Fin N × Bool)))
      (fun (_ : Fin k) (j : Fin N × Bool) =>
        p445_co a b j * Complex.exp (Complex.I * ((p445_fr n j : ℤ) : ℂ) * (x : ℂ)))
    rw [Fintype.piFinset_univ, Fin.prod_const] at hp
    rw [Complex.ofReal_pow, p445_wave_eq, hp]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 2
    rw [Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
  simp only [h]
  rw [intervalIntegral.integral_finsetSum (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [intervalIntegral.integral_const_mul, p445_int_exp]

theorem p445_pow_inv {N : ℕ} (n m : Fin N → ℕ) (a b : Fin N → ℝ) (k : ℕ)
    (h : ∀ t : Fin k → Fin N × Bool, (∑ l, p445_fr n (t l) = 0 ↔ ∑ l, p445_fr m (t l) = 0)) :
    (∫ x in (0:ℝ)..2*Real.pi, (wave n a b x)^k) = ∫ x in (0:ℝ)..2*Real.pi, (wave m a b x)^k := by
  apply Complex.ofReal_injective
  rw [p445_pow_int, p445_pow_int]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [if_congr (h t) rfl rfl]

theorem p445_poly_inv {N : ℕ} (n m : Fin N → ℕ) (a b : Fin N → ℝ) (P : Polynomial ℝ)
    (h : ∀ k, k < P.natDegree + 1 → ∀ t : Fin k → Fin N × Bool,
      (∑ l, p445_fr n (t l) = 0 ↔ ∑ l, p445_fr m (t l) = 0)) :
    (∫ x in (0:ℝ)..2*Real.pi, Polynomial.eval (wave n a b x) P) =
      ∫ x in (0:ℝ)..2*Real.pi, Polynomial.eval (wave m a b x) P := by
  simp only [Polynomial.eval_eq_sum_range]
  rw [intervalIntegral.integral_finsetSum (f := fun k x => P.coeff k * wave n a b x ^ k)
      (fun k _ => (continuous_const.mul ((p445_cont n a b).pow k)).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (f := fun k x => P.coeff k * wave m a b x ^ k)
      (fun k _ => (continuous_const.mul ((p445_cont m a b).pow k)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    p445_pow_inv n m a b k (h k (Finset.mem_range.mp hk))]

theorem p445_approx {N : ℕ} (n : Fin N → ℕ) (a b : Fin N → ℝ) (P : Polynomial ℝ) (R δ : ℝ)
    (hw : ∀ x, |wave n a b x| ≤ R) (hP : ∀ y ∈ Set.Icc (-R) R, |Polynomial.eval y P - (|y|)| < δ) :
    |(∫ x in (0:ℝ)..2*Real.pi, Polynomial.eval (wave n a b x) P) - (∫ x in (0:ℝ)..2*Real.pi, |wave n a b x|)|
      ≤ δ * (2 * Real.pi) := by
  have hc := p445_cont n a b
  have hPc : Continuous fun x => Polynomial.eval (wave n a b x) P := (Polynomial.continuous P).comp hc
  rw [← intervalIntegral.integral_sub (hPc.intervalIntegrable _ _) (hc.abs.intervalIntegrable _ _)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2*Real.pi) (C := δ)
    (f := fun x => Polynomial.eval (wave n a b x) P - |wave n a b x|)
    (fun x _ => by rw [Real.norm_eq_abs]; exact (hP _ (abs_le.mp (hw x))).le)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos (show (0:ℝ) < 2 * Real.pi by positivity)] at h
  exact h

theorem p445_sup {N : ℕ} (n : Fin N → ℕ) (a b : Fin N → ℝ) (hn : valid n)
    (h1 : (∫ x in (0:ℝ)..2*Real.pi, (wave n a b x)^2) = 1) (x : ℝ) : |wave n a b x| ≤ (N : ℝ) + 1 := by
  have hpi := Real.pi_pos
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hS : ∑ i, (a i ^ 2 + b i ^ 2) = 1 / Real.pi := by
    rw [p445_orth n a b hn] at h1
    rw [eq_div_iff hpi.ne']
    linarith
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have h2 := p445_sq_le n a b x
  rw [hS] at h2
  have h3 : 1 / Real.pi ≤ 1 := by
    rw [div_le_one hpi]
    linarith [Real.pi_gt_three]
  have h4 : (N : ℝ) * (1 / Real.pi) ≤ N := mul_le_of_le_one_right hN h3
  nlinarith

theorem p445_trunc (N : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ B : ℕ,
    ∀ (n : Fin N → ℕ) (a b : Fin N → ℝ), valid n →
      (∫ x in (0:ℝ)..2*Real.pi, (wave n a b x)^2)=1 →
      ∃ m : Fin N → ℕ, valid m ∧ (∀ i, m i ≤ B) ∧
        (∫ x in (0:ℝ)..2*Real.pi, (wave m a b x)^2)=1 ∧ |score n a b-score m a b| < ε := by
  classical
  have hpi := Real.pi_pos
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-((N:ℝ)+1)) ((N:ℝ)+1) (fun y => |y|)
    continuous_abs.continuousOn (ε / (4 * Real.pi)) (by positivity)
  let pat : (Fin N → ℕ) → Set (Σ k : Fin (P.natDegree + 1), (Fin k → Fin N × Bool)) :=
    fun n => {s | ∑ l, p445_fr n (s.2 l) = 0}
  let rep : Set (Σ k : Fin (P.natDegree + 1), (Fin k → Fin N × Bool)) → (Fin N → ℕ) :=
    fun c => if h : ∃ n, valid n ∧ pat n = c then Classical.choose h else fun _ => 0
  obtain ⟨B, hB⟩ := Finite.exists_le
    (fun q : Set (Σ k : Fin (P.natDegree + 1), (Fin k → Fin N × Bool)) × Fin N => rep q.1 q.2)
  refine ⟨B, fun n a b hn h1 => ?_⟩
  have hex : ∃ n', valid n' ∧ pat n' = pat n := ⟨n, hn, rfl⟩
  have hrep : rep (pat n) = Classical.choose hex := dif_pos hex
  obtain ⟨hm, hpm⟩ := Classical.choose_spec hex
  rw [← hrep] at hm hpm
  have hm1 : (∫ x in (0:ℝ)..2*Real.pi, (wave (rep (pat n)) a b x)^2) = 1 := by
    rw [p445_orth _ a b hm, ← p445_orth n a b hn]
    exact h1
  refine ⟨rep (pat n), hm, fun i => hB (pat n, i), hm1, ?_⟩
  have hpat : ∀ k, k < P.natDegree + 1 → ∀ t : Fin k → Fin N × Bool,
      (∑ l, p445_fr n (t l) = 0 ↔ ∑ l, p445_fr (rep (pat n)) (t l) = 0) := by
    intro k hk t
    have h : (⟨⟨k, hk⟩, t⟩ : Σ k : Fin (P.natDegree + 1), (Fin k → Fin N × Bool)) ∈ pat n ↔
        (⟨⟨k, hk⟩, t⟩ : Σ k : Fin (P.natDegree + 1), (Fin k → Fin N × Bool)) ∈ pat (rep (pat n)) := by
      rw [hpm]
    exact h
  have hinv := p445_poly_inv n (rep (pat n)) a b P hpat
  have h2 := p445_approx n a b P ((N:ℝ)+1) (ε / (4 * Real.pi)) (p445_sup n a b hn h1) hP
  have h3 := p445_approx (rep (pat n)) a b P ((N:ℝ)+1) (ε / (4 * Real.pi)) (p445_sup _ a b hm hm1) hP
  rw [← hinv] at h3
  have h4 : ε / (4 * Real.pi) * (2 * Real.pi) = ε / 2 := by
    field_simp
    ring
  rw [h4, abs_le] at h2 h3
  have hs : score n a b - score (rep (pat n)) a b = ((∫ x in (0:ℝ)..2*Real.pi, |wave n a b x|) -
      ∫ x in (0:ℝ)..2*Real.pi, |wave (rep (pat n)) a b x|) / 2 := by
    unfold score
    ring
  rw [hs, abs_lt]
  constructor <;> linarith

-- MODULE 3: the witness (difference of two Fejer kernels), upper bound (conjunct 4) and the two-frequency example
noncomputable def p445_V (N : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, (2 * (N:ℝ) - 2 * (i:ℝ) - 1) * Real.cos ((2 * (i:ℝ) + 1) * x)

noncomputable def p445_E (N : ℕ) (x : ℝ) : ℝ := ∑ i ∈ Finset.range N, Real.cos ((2 * (i:ℝ) + 1) * x)

noncomputable def p445_W (M : ℕ) (x : ℝ) : ℝ :=
  ((M:ℝ) + 1) + ∑ k ∈ Finset.range M, ((M:ℝ) - (k:ℝ)) * (2 * Real.cos ((2 * (k:ℝ) + 2) * x))

noncomputable def p445_C (M : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range M, 2 * Real.cos ((2 * (k:ℝ) + 2) * x)

theorem p445_T1 (A x : ℝ) : Real.cos (A + x) * Real.sin x = (Real.sin (A + 2 * x) - Real.sin A) / 2 := by
  rw [Real.cos_add, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
  linear_combination (-Real.sin A) * Real.sin_sq_add_cos_sq x

theorem p445_T2 (B x : ℝ) : Real.cos x * Real.sin B ^ 2 + Real.sin x * Real.sin (2 * B) +
    Real.cos (2 * B + x) * Real.sin x ^ 2 = Real.cos x * Real.sin (B + x) ^ 2 := by
  rw [Real.cos_add, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
  linear_combination (Real.cos x * Real.sin x ^ 2) * Real.sin_sq_add_cos_sq B -
    (Real.cos x * Real.sin B ^ 2 + 2 * Real.sin x * Real.sin B * Real.cos B) * Real.sin_sq_add_cos_sq x

theorem p445_T4 (B x : ℝ) : Real.sin (2 * B + x) * Real.sin x = Real.sin (B + x) ^ 2 - Real.sin B ^ 2 := by
  rw [Real.sin_add, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
  linear_combination (Real.sin x ^ 2) * Real.sin_sq_add_cos_sq B - (Real.sin B ^ 2) * Real.sin_sq_add_cos_sq x

theorem p445_E_sin (N : ℕ) (x : ℝ) : p445_E N x * Real.sin x = Real.sin (2 * ((N:ℝ) * x)) / 2 := by
  induction N with
  | zero =>
    unfold p445_E
    rw [Finset.sum_range_zero, Nat.cast_zero, zero_mul, zero_mul, mul_zero, Real.sin_zero, zero_div]
  | succ N ih =>
    have hs : p445_E (N + 1) x = p445_E N x + Real.cos ((2 * (N:ℝ) + 1) * x) := by
      unfold p445_E
      rw [Finset.sum_range_succ]
    have e1 : (2 * (N:ℝ) + 1) * x = 2 * ((N:ℝ) * x) + x := by ring
    have e2 : 2 * (((N + 1 : ℕ) : ℝ) * x) = 2 * ((N:ℝ) * x) + 2 * x := by push_cast; ring
    rw [hs, e1, e2]
    linear_combination ih + p445_T1 (2 * ((N:ℝ) * x)) x

theorem p445_V_succ (N : ℕ) (x : ℝ) :
    p445_V (N + 1) x = p445_V N x + 2 * p445_E N x + Real.cos ((2 * (N:ℝ) + 1) * x) := by
  unfold p445_V p445_E
  rw [Finset.sum_range_succ, Finset.mul_sum, ← Finset.sum_add_distrib]
  push_cast
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · ring

theorem p445_V_sin (N : ℕ) (x : ℝ) : p445_V N x * Real.sin x ^ 2 = Real.cos x * Real.sin ((N:ℝ) * x) ^ 2 := by
  induction N with
  | zero =>
    unfold p445_V
    rw [Finset.sum_range_zero, Nat.cast_zero, zero_mul, zero_mul, Real.sin_zero]
    ring
  | succ N ih =>
    have e1 : (2 * (N:ℝ) + 1) * x = 2 * ((N:ℝ) * x) + x := by ring
    have e2 : ((N + 1 : ℕ) : ℝ) * x = (N:ℝ) * x + x := by push_cast; ring
    rw [p445_V_succ, e1, e2]
    linear_combination ih + p445_T2 ((N:ℝ) * x) x + 2 * Real.sin x * p445_E_sin N x

theorem p445_C_sin (M : ℕ) (x : ℝ) : (1 + p445_C M x) * Real.sin x = Real.sin ((2 * (M:ℝ) + 1) * x) := by
  induction M with
  | zero =>
    unfold p445_C
    rw [Finset.sum_range_zero, Nat.cast_zero, mul_zero, zero_add, add_zero, one_mul, one_mul]
  | succ M ih =>
    have hs : p445_C (M + 1) x = p445_C M x + 2 * Real.cos ((2 * (M:ℝ) + 2) * x) := by
      unfold p445_C
      rw [Finset.sum_range_succ]
    have e1 : (2 * (M:ℝ) + 2) * x = (2 * (M:ℝ) + 1) * x + x := by ring
    have e2 : (2 * ((M + 1 : ℕ) : ℝ) + 1) * x = (2 * (M:ℝ) + 1) * x + 2 * x := by push_cast; ring
    rw [hs, e1, e2]
    linear_combination ih + 2 * p445_T1 ((2 * (M:ℝ) + 1) * x) x

theorem p445_W_succ (M : ℕ) (x : ℝ) : p445_W (M + 1) x = p445_W M x + 1 + p445_C (M + 1) x := by
  unfold p445_W p445_C
  have h : ∀ k ∈ Finset.range (M + 1),
      (((M + 1 : ℕ) : ℝ) - (k:ℝ)) * (2 * Real.cos ((2 * (k:ℝ) + 2) * x)) =
      ((M:ℝ) - (k:ℝ)) * (2 * Real.cos ((2 * (k:ℝ) + 2) * x)) + 2 * Real.cos ((2 * (k:ℝ) + 2) * x) := by
    intro k _
    push_cast
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib,
    Finset.sum_range_succ (fun k : ℕ => ((M:ℝ) - (k:ℝ)) * (2 * Real.cos ((2 * (k:ℝ) + 2) * x)))]
  push_cast
  ring

theorem p445_W_sin (M : ℕ) (x : ℝ) : p445_W M x * Real.sin x ^ 2 = Real.sin (((M:ℝ) + 1) * x) ^ 2 := by
  induction M with
  | zero =>
    unfold p445_W
    rw [Finset.sum_range_zero, Nat.cast_zero, zero_add, add_zero, one_mul, one_mul]
  | succ M ih =>
    have h4 := p445_C_sin (M + 1) x
    have e1 : (2 * ((M + 1 : ℕ) : ℝ) + 1) * x = 2 * (((M:ℝ) + 1) * x) + x := by push_cast; ring
    have e2 : (((M + 1 : ℕ) : ℝ) + 1) * x = ((M:ℝ) + 1) * x + x := by push_cast; ring
    rw [e1] at h4
    rw [p445_W_succ, e2]
    linear_combination ih + Real.sin x * h4 + p445_T4 (((M:ℝ) + 1) * x) x

theorem p445_V_le (M : ℕ) (x : ℝ) (hx : Real.sin x ≠ 0) : |p445_V (M + 1) x| ≤ p445_W M x := by
  have h1 := p445_V_sin (M + 1) x
  have h2 := p445_W_sin M x
  rw [Nat.cast_add, Nat.cast_one] at h1
  have hs : 0 < Real.sin x ^ 2 := by positivity
  have h0 : |p445_V (M + 1) x| * Real.sin x ^ 2 = |p445_V (M + 1) x * Real.sin x ^ 2| := by
    rw [abs_mul, abs_of_pos hs]
  have h3 : |p445_V (M + 1) x| * Real.sin x ^ 2 ≤ p445_W M x * Real.sin x ^ 2 := by
    rw [h0, h1, h2, abs_mul, abs_of_nonneg (sq_nonneg (Real.sin (((M:ℝ) + 1) * x)))]
    exact mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one x)
  exact le_of_mul_le_mul_right h3 hs

theorem p445_ae_sin : ∀ᵐ x : ℝ, Real.sin x ≠ 0 := by
  have hcount : Set.Countable {x : ℝ | Real.sin x = 0} := by
    have h : {x : ℝ | Real.sin x = 0} = Set.range (fun k : ℤ => (k:ℝ) * Real.pi) := by
      ext x
      exact Real.sin_eq_zero_iff.trans Set.mem_range.symm
    rw [h]
    exact Set.countable_range _
  exact MeasureTheory.measure_eq_zero_iff_ae_notMem.mp (hcount.measure_zero MeasureTheory.volume)

theorem p445_int_cos (k : ℕ) : ∫ x in (0:ℝ)..2*Real.pi, Real.cos ((2 * (k:ℝ) + 2) * x) = 0 := by
  have hc : (2 * (k:ℝ) + 2) ≠ 0 := by positivity
  have h : (2 * (k:ℝ) + 2) * (2 * Real.pi) = ((2 * (2 * k + 2) : ℕ) : ℝ) * Real.pi := by push_cast; ring
  rw [intervalIntegral.integral_comp_mul_left (fun y => Real.cos y) hc, integral_cos, mul_zero, Real.sin_zero, h,
    Real.sin_nat_mul_pi, sub_zero, smul_zero]

theorem p445_int_W (M : ℕ) : ∫ x in (0:ℝ)..2*Real.pi, p445_W M x = 2 * Real.pi * ((M:ℝ) + 1) := by
  unfold p445_W
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const,
    intervalIntegral.integral_finsetSum (fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _),
    Finset.sum_eq_zero, add_zero, smul_eq_mul, sub_zero]
  intro k _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, p445_int_cos, mul_zero, mul_zero]

theorem p445_sumsq (K : ℕ) (m : ℝ) : ∑ i ∈ Finset.range K, (2 * m - 2 * (i:ℝ) - 1) ^ 2 =
    K * (2 * m - 1) ^ 2 - 2 * (2 * m - 1) * K * (K - 1) + (2 / 3) * (K - 1) * K * (2 * K - 1) := by
  induction K with
  | zero =>
    rw [Finset.sum_range_zero]
    push_cast
    ring
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

def p445_wn (N : ℕ) : Fin N → ℕ := fun i => 2 * (i : ℕ) + 1

noncomputable def p445_wa (N : ℕ) (c : ℝ) : Fin N → ℝ := fun i => c * (2 * (N:ℝ) - 2 * ((i : ℕ) : ℝ) - 1)

theorem p445_wave_w (N : ℕ) (c x : ℝ) : wave (p445_wn N) (p445_wa N c) (fun _ => 0) x = c * p445_V N x := by
  unfold wave p445_V p445_wn p445_wa
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun i => c * ((2 * (N:ℝ) - 2 * (i:ℝ) - 1) * Real.cos ((2 * (i:ℝ) + 1) * x)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

theorem p445_wn_valid (N : ℕ) : valid (p445_wn N) := by
  refine ⟨fun i j h => Fin.ext ?_, fun i => ?_⟩
  · have h' : 2 * (i : ℕ) + 1 = 2 * (j : ℕ) + 1 := h
    omega
  · show 0 < 2 * (i : ℕ) + 1
    omega

theorem p445_upper (N : ℕ) (hN : 0 < N) : ∃ (n : Fin N → ℕ) (a b : Fin N → ℝ), valid n ∧
    (∀ i, a i ≠ 0 ∨ b i ≠ 0) ∧ (∫ x in (0:ℝ)..2*Real.pi, (wave n a b x)^2) = 1 ∧
    score n a b ≤ Real.sqrt (6 * Real.pi * N / (8 * (N:ℝ)^2 - 2)) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hpi := Real.pi_pos
  have hM : (0:ℝ) ≤ M := Nat.cast_nonneg M
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ((M:ℝ) + 1) * (4 * ((M:ℝ) + 1) ^ 2 - 1) / 3 := ⟨_, rfl⟩
  have hS0 : 0 < S := by
    rw [hS]
    refine div_pos (mul_pos (by positivity) ?_) (by norm_num)
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / Real.sqrt (Real.pi * S) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos hpi hS0))
  have hc2 : c ^ 2 * (Real.pi * S) = 1 := by
    rw [hc, div_pow, one_pow, Real.sq_sqrt (mul_pos hpi hS0).le]
    exact one_div_mul_cancel (mul_pos hpi hS0).ne'
  have hsum : ∑ i : Fin (M + 1), ((p445_wa (M + 1) c i) ^ 2 + (0:ℝ) ^ 2) = c ^ 2 * S := by
    have h := Fin.sum_univ_eq_sum_range (fun i : ℕ => (2 * (((M + 1 : ℕ)) : ℝ) - 2 * (i:ℝ) - 1) ^ 2) (M + 1)
    rw [p445_sumsq] at h
    have h' : ∀ i : Fin (M + 1), (p445_wa (M + 1) c i) ^ 2 + (0:ℝ) ^ 2 =
        c ^ 2 * (2 * (((M + 1 : ℕ)) : ℝ) - 2 * ((i : ℕ) : ℝ) - 1) ^ 2 := by
      intro i
      unfold p445_wa
      ring
    rw [Finset.sum_congr rfl (fun i _ => h' i), ← Finset.mul_sum, h, hS]
    push_cast
    ring
  have hval := p445_wn_valid (M + 1)
  have h1 : (∫ x in (0:ℝ)..2*Real.pi, (wave (p445_wn (M + 1)) (p445_wa (M + 1) c) (fun _ => 0) x)^2) = 1 := by
    have ho := p445_orth (p445_wn (M + 1)) (p445_wa (M + 1) c) (fun _ => 0) hval
    have hsum' : ∑ i : Fin (M + 1), ((p445_wa (M + 1) c i) ^ 2 + ((fun _ => (0:ℝ)) i) ^ 2) = c ^ 2 * S := hsum
    rw [ho, hsum']
    linear_combination hc2
  refine ⟨p445_wn (M + 1), p445_wa (M + 1) c, fun _ => 0, hval, fun i => Or.inl ?_, h1, ?_⟩
  · have hi : ((i : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.mp i.2
    have hpos : 0 < 2 * (((M + 1 : ℕ)) : ℝ) - 2 * ((i : ℕ) : ℝ) - 1 := by
      push_cast
      linarith
    exact (mul_pos hc0 hpos).ne'
  · have hVc : Continuous (p445_V (M + 1)) := by
      delta p445_V
      fun_prop
    have hWc : Continuous (p445_W M) := by
      delta p445_W
      fun_prop
    have hle : (∫ x in (0:ℝ)..2*Real.pi, |c * p445_V (M + 1) x|) ≤ ∫ x in (0:ℝ)..2*Real.pi, c * p445_W M x := by
      refine intervalIntegral.integral_mono_ae (by positivity) ((continuous_const.mul hVc).abs.intervalIntegrable _ _)
        ((continuous_const.mul hWc).intervalIntegrable _ _) ?_
      filter_upwards [p445_ae_sin] with x hx
      rw [abs_mul, abs_of_pos hc0]
      exact mul_le_mul_of_nonneg_left (p445_V_le M x hx) hc0.le
    rw [intervalIntegral.integral_const_mul, p445_int_W] at hle
    have hsc : score (p445_wn (M + 1)) (p445_wa (M + 1) c) (fun _ => 0) ≤ c * Real.pi * ((M:ℝ) + 1) := by
      have h0 : score (p445_wn (M + 1)) (p445_wa (M + 1) c) (fun _ => 0) =
          (∫ x in (0:ℝ)..2*Real.pi, |wave (p445_wn (M + 1)) (p445_wa (M + 1) c) (fun _ => 0) x|) / 2 := rfl
      rw [h0]
      simp only [p445_wave_w]
      linarith
    refine hsc.trans ?_
    have hD : (0:ℝ) < 8 * ((M:ℝ) + 1) ^ 2 - 2 := by nlinarith
    rw [Real.le_sqrt' (by positivity)]
    push_cast
    refine le_of_eq ?_
    rw [eq_div_iff hD.ne']
    rw [hS] at hc2
    linear_combination (6 * Real.pi * ((M:ℝ) + 1)) * hc2

theorem p445_two : ∃ (n : Fin 2 → ℕ) (a b : Fin 2 → ℝ), valid n ∧ (∀ i, a i ≠ 0 ∨ b i ≠ 0) ∧
    (∫ x in (0:ℝ)..2*Real.pi, (wave n a b x)^2)=1 ∧ score n a b < 2/Real.sqrt Real.pi := by
  obtain ⟨n, a, b, hn, hab, h1, hs⟩ := p445_upper 2 (by norm_num)
  refine ⟨n, a, b, hn, hab, h1, lt_of_le_of_lt hs ?_⟩
  have hpi := Real.pi_pos
  have h315 := Real.pi_lt_d2
  rw [Real.sqrt_lt' (by positivity), div_pow, Real.sq_sqrt hpi.le]
  norm_num
  rw [div_lt_div_iff₀ (by norm_num) hpi]
  nlinarith [mul_pos hpi (sub_pos.mpr h315)]

end Mo296557Corrected

open OMA.S_mo_296557 Mo296557Corrected MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_296557.main := by
  exact ⟨p445_trunc, p445_two, p445_lower, p445_upper⟩
