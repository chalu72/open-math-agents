import OMAStatements.S_mo_347877

import Mathlib

/-!
# The l_1 norm of a matrix of K with cut norm 1 is of order sqrt n

Upper bound. (1) Every cut over disjoint S, T is at most the cut norm. (2) For signs ε, δ and a split ρ of the
index set, the form ∑ ε_i [ρ_i] δ_j [¬ρ_j] M_ij is a signed sum of four disjoint cuts, hence at most 4 in
absolute value. (3) A pair i ≠ j is split by a quarter of all ρ and the diagonal is zero, so every signed form
∑ ε_i δ_j M_ij is at most 16; hence ∑_i |∑_j δ_j M_ij| ≤ 16 for every δ. (4) Khintchine with constant 1/√3:
for X = ∑_j δ_j a_j, averaging over δ gives E X² = ‖a‖² and E X⁴ ≤ 3 ‖a‖⁴, and 3 s² x² - x⁴ ≤ 2 s³ |x| with
s² = 3 ‖a‖² gives ‖a‖ ≤ √3 E|X|. (5) Cauchy-Schwarz per row. The zero-sum condition of K is not used.

Lower bound. H(x, y) = ∏_i (-1 if x_i and y_i, else 1) on Bool-vectors of length 2k is a Hadamard matrix of
size m = 4^k. The block matrix with H in the upper right and -Hᵀ in the lower left corner has zero diagonal,
zero sum, l_1 norm 2 m² and cut norm c with 0 < c ≤ 2 · 2^k · 4^k (Cauchy-Schwarz and orthogonality of the
rows); dividing by c gives cut norm 1 and l_1 norm at least 2^k.
-/

namespace Mo347877Corrected
open OMA.S_mo_347877

noncomputable def p424_sg (b : Bool) : ℝ := if b then 1 else -1

theorem p424_sg_mul_self (b : Bool) : p424_sg b * p424_sg b = 1 := by
  cases b <;> norm_num [p424_sg]

theorem p424_sg_not (b : Bool) : p424_sg (!b) = -p424_sg b := by
  cases b <;> norm_num [p424_sg]

def p424_flip {n : ℕ} (i : Fin n) (d : Fin n → Bool) : Fin n → Bool :=
  Function.update d i (!d i)

theorem p424_flip_same {n : ℕ} (i : Fin n) (d : Fin n → Bool) : p424_flip i d i = !d i := by
  unfold p424_flip
  rw [Function.update_self]

theorem p424_flip_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) (d : Fin n → Bool) :
    p424_flip i d j = d j := by
  unfold p424_flip
  rw [Function.update_of_ne h]

theorem p424_flip_invol {n : ℕ} (i : Fin n) : Function.Involutive (p424_flip i) := by
  intro d
  funext j
  by_cases h : j = i
  · subst h
    rw [p424_flip_same, p424_flip_same, Bool.not_not]
  · rw [p424_flip_ne h, p424_flip_ne h]

/-- (T1) a flip-invariant function times one sign sums to zero over all sign vectors. -/
theorem p424_T1 {n : ℕ} (i : Fin n) (G : (Fin n → Bool) → ℝ)
    (hG : ∀ d, G (p424_flip i d) = G d) :
    ∑ d : Fin n → Bool, p424_sg (d i) * G d = 0 := by
  have h := Equiv.sum_comp (Function.Involutive.toPerm (p424_flip i) (p424_flip_invol i))
    (fun d => p424_sg (d i) * G d)
  have h2 : ∑ d : Fin n → Bool, p424_sg (d i) * G d
      = ∑ d : Fin n → Bool, -(p424_sg (d i) * G d) := by
    rw [← h]
    apply Finset.sum_congr rfl
    intro d _
    show p424_sg (p424_flip i d i) * G (p424_flip i d) = _
    rw [p424_flip_same, p424_sg_not, hG]
    ring
  rw [Finset.sum_neg_distrib] at h2
  linarith

theorem p424_card (n : ℕ) : ∑ _d : Fin n → Bool, (1 : ℝ) = 2 ^ n := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  norm_num

theorem p424_T2step {n : ℕ} (i : Fin n) (c : ℝ) (X : (Fin n → Bool) → ℝ)
    (hX : ∀ d, X (p424_flip i d) = X d) (Q : ℝ)
    (h2 : ∑ d : Fin n → Bool, X d ^ 2 = 2 ^ n * Q)
    (h4 : ∑ d : Fin n → Bool, X d ^ 4 ≤ 3 * 2 ^ n * Q ^ 2) :
    (∑ d : Fin n → Bool, (p424_sg (d i) * c + X d) ^ 2 = 2 ^ n * (c ^ 2 + Q)) ∧
    (∑ d : Fin n → Bool, (p424_sg (d i) * c + X d) ^ 4 ≤ 3 * 2 ^ n * (c ^ 2 + Q) ^ 2) := by
  have h1 : ∑ d : Fin n → Bool, p424_sg (d i) * X d = 0 := p424_T1 i X hX
  have h3 : ∑ d : Fin n → Bool, p424_sg (d i) * X d ^ 3 = 0 :=
    p424_T1 i (fun d => X d ^ 3) (fun d => by show X (p424_flip i d) ^ 3 = X d ^ 3; rw [hX])
  have hc := p424_card n
  have e2 : ∀ d : Fin n → Bool, (p424_sg (d i) * c + X d) ^ 2
      = c ^ 2 * 1 + 2 * c * (p424_sg (d i) * X d) + X d ^ 2 := by
    intro d
    linear_combination c ^ 2 * p424_sg_mul_self (d i)
  have e4 : ∀ d : Fin n → Bool, (p424_sg (d i) * c + X d) ^ 4
      = c ^ 4 * 1 + 4 * c ^ 3 * (p424_sg (d i) * X d) + 6 * c ^ 2 * X d ^ 2
        + 4 * c * (p424_sg (d i) * X d ^ 3) + X d ^ 4 := by
    intro d
    linear_combination (c ^ 4 * (p424_sg (d i) ^ 2 + 1) + 4 * p424_sg (d i) * c ^ 3 * X d
      + 6 * c ^ 2 * X d ^ 2) * p424_sg_mul_self (d i)
  constructor
  · rw [Finset.sum_congr rfl (fun d _ => e2 d), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hc, h1, h2]
    ring
  · rw [Finset.sum_congr rfl (fun d _ => e4 d), Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, hc, h1, h3, h2]
    have hp : (0 : ℝ) ≤ 2 ^ n * c ^ 4 := by positivity
    have key : 3 * 2 ^ n * (c ^ 2 + Q) ^ 2
        = c ^ 4 * 2 ^ n + 4 * c ^ 3 * 0 + 6 * c ^ 2 * (2 ^ n * Q) + 4 * c * 0 + 3 * 2 ^ n * Q ^ 2
          + 2 * (2 ^ n * c ^ 4) := by ring
    linarith

/-- (T2) second and fourth moments of a signed sum. -/
theorem p424_T2 {n : ℕ} (a : Fin n → ℝ) (s : Finset (Fin n)) :
    (∑ d : Fin n → Bool, (∑ j ∈ s, p424_sg (d j) * a j) ^ 2 = 2 ^ n * ∑ j ∈ s, a j ^ 2) ∧
    (∑ d : Fin n → Bool, (∑ j ∈ s, p424_sg (d j) * a j) ^ 4
      ≤ 3 * 2 ^ n * (∑ j ∈ s, a j ^ 2) ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · simp only [Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, mul_zero]
    · simp only [Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, mul_zero, le_refl]
  | insert i s hi ih =>
    have hinv : ∀ d : Fin n → Bool,
        ∑ j ∈ s, p424_sg (p424_flip i d j) * a j = ∑ j ∈ s, p424_sg (d j) * a j := by
      intro d
      apply Finset.sum_congr rfl
      intro j hj
      rw [p424_flip_ne (fun h => hi (by rw [← h]; exact hj))]
    have hst := p424_T2step i (a i) (fun d => ∑ j ∈ s, p424_sg (d j) * a j) hinv
      (∑ j ∈ s, a j ^ 2) ih.1 ih.2
    constructor
    · simpa only [Finset.sum_insert hi] using hst.1
    · simpa only [Finset.sum_insert hi] using hst.2

theorem p424_poly (s x : ℝ) (hs : 0 ≤ s) : 3 * s ^ 2 * x ^ 2 - x ^ 4 ≤ 2 * s ^ 3 * |x| := by
  have h := mul_nonneg (mul_nonneg (abs_nonneg x) (sq_nonneg (|x| - s)))
    (add_nonneg (abs_nonneg x) (mul_nonneg zero_le_two hs))
  have e2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have e4 : x ^ 4 = |x| ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  rw [e2, e4]
  have e : |x| * (|x| - s) ^ 2 * (|x| + 2 * s)
      = 2 * s ^ 3 * |x| - (3 * s ^ 2 * |x| ^ 2 - |x| ^ 4) := by ring
  linarith

/-- (T3) Khintchine with constant `1 / sqrt 3`, in a form free of square roots. -/
theorem p424_T3 {n : ℕ} (a : Fin n → ℝ) (s : ℝ) (hs : 0 ≤ s) (hs2 : s ^ 2 = 3 * ∑ j, a j ^ 2) :
    2 ^ n * ∑ j, a j ^ 2 ≤ s * ∑ d : Fin n → Bool, |∑ j, p424_sg (d j) * a j| := by
  obtain ⟨h2, h4⟩ := p424_T2 a Finset.univ
  have hQ : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (a j))
  have hA : 0 ≤ ∑ d : Fin n → Bool, |∑ j, p424_sg (d j) * a j| :=
    Finset.sum_nonneg (fun d _ => abs_nonneg _)
  have hsum : ∑ d : Fin n → Bool,
      (3 * s ^ 2 * (∑ j, p424_sg (d j) * a j) ^ 2 - (∑ j, p424_sg (d j) * a j) ^ 4)
      ≤ ∑ d : Fin n → Bool, 2 * s ^ 3 * |∑ j, p424_sg (d j) * a j| :=
    Finset.sum_le_sum (fun d _ => p424_poly s _ hs)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2] at hsum
  have hs3 : s ^ 3 = 3 * (∑ j, a j ^ 2) * s := by
    rw [show s ^ 3 = s ^ 2 * s by ring, hs2]
  rw [hs3, hs2] at hsum
  rcases hQ.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact mul_nonneg hs hA
  · have h6 : 6 * (∑ j, a j ^ 2) * (2 ^ n * ∑ j, a j ^ 2)
        ≤ 6 * (∑ j, a j ^ 2) * (s * ∑ d : Fin n → Bool, |∑ j, p424_sg (d j) * a j|) := by
      nlinarith [h4, hsum]
    exact le_of_mul_le_mul_left h6 (by positivity)

theorem p424_bool4 (b c : Bool) :
    4 * (((if b then (1 : ℝ) else 0)) * (if c then (0 : ℝ) else 1))
      = 1 + p424_sg b * 1 - p424_sg c * 1 - p424_sg b * p424_sg c := by
  cases b <;> cases c <;> norm_num [p424_sg]

/-- (T4) a pair `i ≠ j` is split by exactly a quarter of all sign vectors. -/
theorem p424_T4 {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    4 * ∑ r : Fin n → Bool, ((if r i then (1 : ℝ) else 0)) * (if r j then (0 : ℝ) else 1)
      = 2 ^ n := by
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun r _ => p424_bool4 (r i) (r j)),
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, p424_card,
    p424_T1 i (fun _ => 1) (fun _ => rfl), p424_T1 j (fun _ => 1) (fun _ => rfl),
    p424_T1 i (fun r => p424_sg (r j)) (fun r => by
      show p424_sg (p424_flip i r j) = p424_sg (r j)
      rw [p424_flip_ne hij.symm])]
  ring

/-- (U1) every disjoint pair is bounded by the cut norm. -/
theorem p424_U1 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (S T : Finset (Fin n))
    (h : Disjoint S T) :
    |∑ i ∈ S, ∑ j ∈ T, M i j| ≤ OMA.S_mo_347877.cutNorm M := by
  unfold OMA.S_mo_347877.cutNorm
  apply le_csSup
  · refine ⟨∑ i, ∑ j, |M i j|, ?_⟩
    rintro r ⟨S', T', -, rfl⟩
    calc |∑ i ∈ S', ∑ j ∈ T', M i j| ≤ ∑ i ∈ S', |∑ j ∈ T', M i j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ S', ∑ j ∈ T', |M i j| :=
          Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i ∈ S', ∑ j, |M i j| :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _))
      _ ≤ ∑ i, ∑ j, |M i j| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  · exact ⟨S, T, h, rfl⟩

/-- (U2) the same for two Boolean predicates that never hold together. -/
theorem p424_U2 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n → Bool)
    (hpq : ∀ i, p i = true → ¬ q i = true) :
    |∑ i, ∑ j, (if p i then (1 : ℝ) else 0) * (if q j then (1 : ℝ) else 0) * M i j|
      ≤ OMA.S_mo_347877.cutNorm M := by
  have e : ∑ i, ∑ j, (if p i then (1 : ℝ) else 0) * (if q j then (1 : ℝ) else 0) * M i j
      = ∑ i ∈ Finset.univ.filter (fun i => p i = true),
          ∑ j ∈ Finset.univ.filter (fun j => q j = true), M i j := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_filter]
    by_cases hp : p i = true
    · simp only [if_pos hp, one_mul]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hq : q j = true
      · simp only [if_pos hq, one_mul]
      · simp only [if_neg hq, zero_mul]
    · simp only [if_neg hp, zero_mul, Finset.sum_const_zero]
  rw [e]
  exact p424_U1 M _ _ (Finset.disjoint_filter.mpr (fun i _ => hpq i))

theorem p424_boolA (e r : Bool) :
    p424_sg e * (if r then (1 : ℝ) else 0)
      = (if (r && e) then (1 : ℝ) else 0) - (if (r && !e) then (1 : ℝ) else 0) := by
  cases e <;> cases r <;> norm_num [p424_sg]

theorem p424_boolB (e r : Bool) :
    p424_sg e * (if r then (0 : ℝ) else 1)
      = (if (!r && e) then (1 : ℝ) else 0) - (if (!r && !e) then (1 : ℝ) else 0) := by
  cases e <;> cases r <;> norm_num [p424_sg]

/-- (U3) signed form over a split `rho`: at most four disjoint cuts. -/
theorem p424_U3 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (ε δ ρ : Fin n → Bool) :
    |∑ i, ∑ j, (p424_sg (ε i) * (if ρ i then (1 : ℝ) else 0))
        * (p424_sg (δ j) * (if ρ j then (0 : ℝ) else 1)) * M i j|
      ≤ 4 * OMA.S_mo_347877.cutNorm M := by
  have hd : ∀ (a b c : Bool), (a && b) = true → ¬ (!a && c) = true := by decide
  have h1 := abs_le.mp (p424_U2 M (fun i => ρ i && ε i) (fun j => !ρ j && δ j)
    (fun i => hd (ρ i) (ε i) (δ i)))
  have h2 := abs_le.mp (p424_U2 M (fun i => ρ i && ε i) (fun j => !ρ j && !δ j)
    (fun i => hd (ρ i) (ε i) (!δ i)))
  have h3 := abs_le.mp (p424_U2 M (fun i => ρ i && !ε i) (fun j => !ρ j && δ j)
    (fun i => hd (ρ i) (!ε i) (δ i)))
  have h4 := abs_le.mp (p424_U2 M (fun i => ρ i && !ε i) (fun j => !ρ j && !δ j)
    (fun i => hd (ρ i) (!ε i) (!δ i)))
  have e : ∑ i, ∑ j, (p424_sg (ε i) * (if ρ i then (1 : ℝ) else 0))
        * (p424_sg (δ j) * (if ρ j then (0 : ℝ) else 1)) * M i j
      = ∑ i, ∑ j, (if (ρ i && ε i) then (1 : ℝ) else 0)
            * (if (!ρ j && δ j) then (1 : ℝ) else 0) * M i j
        - ∑ i, ∑ j, (if (ρ i && ε i) then (1 : ℝ) else 0)
            * (if (!ρ j && !δ j) then (1 : ℝ) else 0) * M i j
        - ∑ i, ∑ j, (if (ρ i && !ε i) then (1 : ℝ) else 0)
            * (if (!ρ j && δ j) then (1 : ℝ) else 0) * M i j
        + ∑ i, ∑ j, (if (ρ i && !ε i) then (1 : ℝ) else 0)
            * (if (!ρ j && !δ j) then (1 : ℝ) else 0) * M i j := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [p424_boolA, p424_boolB]
    ring
  rw [e, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem p424_comm3 {n : ℕ} (G : (Fin n → Bool) → Fin n → Fin n → ℝ) :
    ∑ ρ : Fin n → Bool, ∑ i, ∑ j, G ρ i j = ∑ i, ∑ j, ∑ ρ : Fin n → Bool, G ρ i j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)

/-- (U4) every signed bilinear form is at most 16 cut norms (zero diagonal). -/
theorem p424_U4 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hdiag : ∀ i, M i i = 0)
    (ε δ : Fin n → Bool) :
    |∑ i, ∑ j, p424_sg (ε i) * p424_sg (δ j) * M i j| ≤ 16 * OMA.S_mo_347877.cutNorm M := by
  have hterm : ∀ i j : Fin n, 2 ^ n * (p424_sg (ε i) * p424_sg (δ j) * M i j)
      = 4 * ∑ ρ : Fin n → Bool, (p424_sg (ε i) * (if ρ i then (1 : ℝ) else 0))
        * (p424_sg (δ j) * (if ρ j then (0 : ℝ) else 1)) * M i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [hdiag i]
      simp only [mul_zero, Finset.sum_const_zero]
    · rw [← p424_T4 hij, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ρ _
      ring
  have hkey : 2 ^ n * ∑ i, ∑ j, p424_sg (ε i) * p424_sg (δ j) * M i j
      = 4 * ∑ ρ : Fin n → Bool, ∑ i, ∑ j, (p424_sg (ε i) * (if ρ i then (1 : ℝ) else 0))
        * (p424_sg (δ j) * (if ρ j then (0 : ℝ) else 1)) * M i j := by
    rw [p424_comm3, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact hterm i j
  have hb : |∑ ρ : Fin n → Bool, ∑ i, ∑ j, (p424_sg (ε i) * (if ρ i then (1 : ℝ) else 0))
        * (p424_sg (δ j) * (if ρ j then (0 : ℝ) else 1)) * M i j|
      ≤ 2 ^ n * (4 * OMA.S_mo_347877.cutNorm M) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun ρ _ => p424_U3 M ε δ ρ)).trans (le_of_eq ?_)
    rw [← p424_card n, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => (one_mul _).symm)
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : 2 ^ n * |∑ i, ∑ j, p424_sg (ε i) * p424_sg (δ j) * M i j|
      ≤ 2 ^ n * (16 * OMA.S_mo_347877.cutNorm M) := by
    rw [← abs_of_pos hpos, ← abs_mul, hkey, abs_mul, abs_of_pos hpos,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  exact le_of_mul_le_mul_left h1 hpos

theorem p424_abs_sg (r : ℝ) : ∃ b : Bool, |r| = p424_sg b * r := by
  by_cases h : 0 ≤ r
  · exact ⟨true, by rw [abs_of_nonneg h]; norm_num [p424_sg]⟩
  · exact ⟨false, by rw [abs_of_neg (not_le.mp h)]; norm_num [p424_sg]⟩

/-- (U5) the infinity-to-one norm is at most 16 cut norms. -/
theorem p424_U5 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hdiag : ∀ i, M i i = 0)
    (δ : Fin n → Bool) :
    ∑ i, |∑ j, p424_sg (δ j) * M i j| ≤ 16 * OMA.S_mo_347877.cutNorm M := by
  choose ε hε using fun i : Fin n => p424_abs_sg (∑ j, p424_sg (δ j) * M i j)
  have e : ∑ i, |∑ j, p424_sg (δ j) * M i j|
      = ∑ i, ∑ j, p424_sg (ε i) * p424_sg (δ j) * M i j := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hε i, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e]
  exact (le_abs_self _).trans (p424_U4 M hdiag ε δ)

theorem p424_row {n : ℕ} (a : Fin n → ℝ) :
    ∑ j, |a j| ≤ Real.sqrt n * Real.sqrt (∑ j, a j ^ 2) := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) (fun j => |a j|)
  simp only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at cs
  rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt cs)

theorem p424_khin {n : ℕ} (a : Fin n → ℝ) :
    2 ^ n * Real.sqrt (∑ j, a j ^ 2)
      ≤ Real.sqrt 3 * ∑ d : Fin n → Bool, |∑ j, p424_sg (d j) * a j| := by
  have hQ : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (a j))
  have hA : 0 ≤ ∑ d : Fin n → Bool, |∑ j, p424_sg (d j) * a j| :=
    Finset.sum_nonneg (fun d _ => abs_nonneg _)
  have h3 := p424_T3 a (Real.sqrt (3 * ∑ j, a j ^ 2)) (Real.sqrt_nonneg _)
    (Real.sq_sqrt (mul_nonneg (by norm_num) hQ))
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)] at h3
  rcases (Real.sqrt_nonneg (∑ j, a j ^ 2)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact mul_nonneg (Real.sqrt_nonneg 3) hA
  · have h4 : 2 ^ n * Real.sqrt (∑ j, a j ^ 2) * Real.sqrt (∑ j, a j ^ 2)
        ≤ Real.sqrt 3 * (∑ d : Fin n → Bool, |∑ j, p424_sg (d j) * a j|)
          * Real.sqrt (∑ j, a j ^ 2) := by
      rw [mul_assoc, Real.mul_self_sqrt hQ]
      linarith
    exact le_of_mul_le_mul_right h4 hpos

/-- The second conjunct: the matching upper bound. -/
theorem p424_upper (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (hK : OMA.S_mo_347877.InK M)
    (hc : OMA.S_mo_347877.cutNorm M = 1) :
    ∑ i, ∑ j, |M i j| ≤ 16 * Real.sqrt (3 * n) := by
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have e16 : ∑ _d : Fin n → Bool, (16 : ℝ) = 16 * 2 ^ n := by
    rw [← p424_card n, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => (mul_one _).symm)
  have h1 : 2 ^ n * ∑ i, Real.sqrt (∑ j, M i j ^ 2) ≤ 2 ^ n * (Real.sqrt 3 * 16) := by
    calc 2 ^ n * ∑ i, Real.sqrt (∑ j, M i j ^ 2)
        = ∑ i, 2 ^ n * Real.sqrt (∑ j, M i j ^ 2) := Finset.mul_sum _ _ _
      _ ≤ ∑ i, Real.sqrt 3 * ∑ d : Fin n → Bool, |∑ j, p424_sg (d j) * M i j| :=
          Finset.sum_le_sum (fun i _ => p424_khin (fun j => M i j))
      _ = Real.sqrt 3 * ∑ d : Fin n → Bool, ∑ i, |∑ j, p424_sg (d j) * M i j| := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ Real.sqrt 3 * ∑ _d : Fin n → Bool, (16 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg 3)
          apply Finset.sum_le_sum
          intro d _
          have h5 := p424_U5 M hK.1 d
          rw [hc] at h5
          linarith
      _ = 2 ^ n * (Real.sqrt 3 * 16) := by
          rw [e16]
          ring
  have h2 : ∑ i, Real.sqrt (∑ j, M i j ^ 2) ≤ Real.sqrt 3 * 16 := le_of_mul_le_mul_left h1 hpos
  calc ∑ i, ∑ j, |M i j| ≤ ∑ i, Real.sqrt n * Real.sqrt (∑ j, M i j ^ 2) :=
        Finset.sum_le_sum (fun i _ => p424_row (fun j => M i j))
    _ = Real.sqrt n * ∑ i, Real.sqrt (∑ j, M i j ^ 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.sqrt n * (Real.sqrt 3 * 16) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = 16 * Real.sqrt (3 * n) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
        ring

noncomputable def p424_h (a b : Bool) : ℝ := if (a && b) then -1 else 1

noncomputable def p424_H {d : ℕ} (x y : Fin d → Bool) : ℝ := ∏ i, p424_h (x i) (y i)

theorem p424_h_abs (a b : Bool) : |p424_h a b| = 1 := by
  cases a <;> cases b <;> norm_num [p424_h]

theorem p424_H_abs {d : ℕ} (x y : Fin d → Bool) : |p424_H x y| = 1 := by
  unfold p424_H
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one (fun i _ => p424_h_abs _ _)

theorem p424_h_orth (a c : Bool) :
    ∑ b : Bool, p424_h a b * p424_h c b = if a = c then 2 else 0 := by
  rw [Fintype.sum_bool]
  cases a <;> cases c <;> norm_num [p424_h]

/-- (H1) rows of the Hadamard matrix are orthogonal. -/
theorem p424_H_orth {d : ℕ} (x z : Fin d → Bool) :
    ∑ y : Fin d → Bool, p424_H x y * p424_H z y = if x = z then 2 ^ d else 0 := by
  classical
  have e : ∑ y : Fin d → Bool, p424_H x y * p424_H z y
      = ∏ i, ∑ b : Bool, p424_h (x i) b * p424_h (z i) b := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    apply Finset.sum_congr rfl
    intro y _
    unfold p424_H
    rw [Finset.prod_mul_distrib]
  rw [e]
  by_cases h : x = z
  · subst h
    rw [if_pos rfl,
      Finset.prod_congr rfl (fun i _ => (p424_h_orth (x i) (x i)).trans (if_pos rfl)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [p424_h_orth, if_neg hi])

theorem p424_const (d : ℕ) (c : ℝ) : ∑ _x : Fin d → Bool, c = 2 ^ d * c := by
  rw [← p424_card d, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => (one_mul c).symm)

/-- (H2) the bilinear form of the Hadamard matrix on weights bounded by one. -/
theorem p424_H2 {d : ℕ} (u v : (Fin d → Bool) → ℝ) (hu : ∀ x, u x ^ 2 ≤ 1)
    (hv : ∀ x, v x ^ 2 ≤ 1) :
    (∑ x, ∑ y, u x * v y * p424_H x y) ^ 2 ≤ (2 ^ d) ^ 3 := by
  classical
  have hc := p424_card d
  have e1 : ∑ x, ∑ y, u x * v y * p424_H x y = ∑ y, v y * ∑ x, u x * p424_H x y := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have e3 : ∀ y, (∑ x, u x * p424_H x y) ^ 2
      = ∑ x, ∑ z, u x * u z * (p424_H x y * p424_H z y) := by
    intro y
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro z _
    ring
  have e4 : ∀ x z, ∑ y, u x * u z * (p424_H x y * p424_H z y)
      = if x = z then u x * u z * 2 ^ d else 0 := by
    intro x z
    rw [← Finset.mul_sum, p424_H_orth]
    split_ifs
    · rfl
    · rw [mul_zero]
  have e2 : ∑ y, (∑ x, u x * p424_H x y) ^ 2 = 2 ^ d * ∑ x, u x ^ 2 := by
    rw [Finset.sum_congr rfl (fun y _ => e3 y), Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun z _ => e4 x z), Finset.sum_ite_eq,
      if_pos (Finset.mem_univ x)]
    ring
  have hv' : ∑ y, v y ^ 2 ≤ 2 ^ d := by
    rw [← hc]
    exact Finset.sum_le_sum (fun y _ => hv y)
  have hu' : ∑ x, u x ^ 2 ≤ 2 ^ d := by
    rw [← hc]
    exact Finset.sum_le_sum (fun x _ => hu x)
  have hU0 : 0 ≤ ∑ x, u x ^ 2 := Finset.sum_nonneg (fun x _ => sq_nonneg (u x))
  have cs : (∑ y, v y * ∑ x, u x * p424_H x y) ^ 2
      ≤ (∑ y, v y ^ 2) * ∑ y, (∑ x, u x * p424_H x y) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun y => ∑ x, u x * p424_H x y)
  rw [e1]
  rw [e2] at cs
  have hpos : (0 : ℝ) ≤ 2 ^ d := by positivity
  calc (∑ y, v y * ∑ x, u x * p424_H x y) ^ 2
      ≤ (∑ y, v y ^ 2) * (2 ^ d * ∑ x, u x ^ 2) := cs
    _ ≤ 2 ^ d * (2 ^ d * 2 ^ d) :=
        mul_le_mul hv' (mul_le_mul_of_nonneg_left hu' hpos) (mul_nonneg hpos hU0) hpos
    _ = (2 ^ d) ^ 3 := by ring

noncomputable def p424_B {d : ℕ} :
    ((Fin d → Bool) ⊕ (Fin d → Bool)) → ((Fin d → Bool) ⊕ (Fin d → Bool)) → ℝ
  | Sum.inl x, Sum.inr y => p424_H x y
  | Sum.inr y, Sum.inl x => -p424_H x y
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inr _, Sum.inr _ => 0

theorem p424_B_diag {d : ℕ} (a : (Fin d → Bool) ⊕ (Fin d → Bool)) : p424_B a a = 0 := by
  cases a <;> rfl

theorem p424_B_expand {d : ℕ}
    (f : ((Fin d → Bool) ⊕ (Fin d → Bool)) → ((Fin d → Bool) ⊕ (Fin d → Bool)) → ℝ) :
    ∑ a, ∑ b, f a b * p424_B a b
      = ∑ x, ∑ y, f (Sum.inl x) (Sum.inr y) * p424_H x y
        - ∑ x, ∑ y, f (Sum.inr y) (Sum.inl x) * p424_H x y := by
  simp only [Fintype.sum_sum_type, p424_B, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
    mul_neg, Finset.sum_neg_distrib]
  rw [sub_eq_add_neg]
  congr 2
  exact Finset.sum_comm

theorem p424_B_sum {d : ℕ} :
    ∑ a : (Fin d → Bool) ⊕ (Fin d → Bool), ∑ b, p424_B a b = 0 := by
  have h := p424_B_expand (d := d) (fun _ _ => 1)
  simp only [one_mul] at h
  rw [h, Finset.sum_comm, sub_self]

theorem p424_B_abs {d : ℕ} :
    ∑ a : (Fin d → Bool) ⊕ (Fin d → Bool), ∑ b, |p424_B a b| = 2 * (2 ^ d) ^ 2 := by
  simp only [Fintype.sum_sum_type, p424_B, abs_zero, abs_neg, p424_H_abs, Finset.sum_const_zero,
    zero_add, add_zero, p424_const]
  ring

theorem p424_pow4 (k : ℕ) : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by
  rw [← mul_pow]
  norm_num

theorem p424_pow22 (k : ℕ) : (2 : ℝ) ^ (2 * k) = 2 ^ k * 2 ^ k := by
  rw [two_mul, pow_add]

/-- Every weighted form of the block matrix is at most `2 * m * sqrt m`, `m = 4 ^ k`. -/
theorem p424_B_cut {k : ℕ}
    (u v : ((Fin (2 * k) → Bool) ⊕ (Fin (2 * k) → Bool)) → ℝ)
    (hu : ∀ a, u a ^ 2 ≤ 1) (hv : ∀ a, v a ^ 2 ≤ 1) :
    |∑ a, ∑ b, u a * v b * p424_B a b| ≤ 2 * (2 ^ k * 4 ^ k) := by
  have hm : ((2 : ℝ) ^ (2 * k)) ^ 3 = (2 ^ k * 4 ^ k) ^ 2 := by
    rw [p424_pow22, p424_pow4]
    ring
  have hnn : (0 : ℝ) ≤ 2 ^ k * 4 ^ k := by positivity
  have h1 := abs_le.mp (abs_le_of_sq_le_sq
    ((p424_H2 (fun x => u (Sum.inl x)) (fun y => v (Sum.inr y)) (fun x => hu _)
      (fun y => hv _)).trans (le_of_eq hm)) hnn)
  have h2 := abs_le.mp (abs_le_of_sq_le_sq
    ((p424_H2 (fun x => v (Sum.inl x)) (fun y => u (Sum.inr y)) (fun x => hv _)
      (fun y => hu _)).trans (le_of_eq hm)) hnn)
  have e := p424_B_expand (fun a b => u a * v b)
  have e' : ∑ x, ∑ y, u (Sum.inr y) * v (Sum.inl x) * p424_H x y
      = ∑ x, ∑ y, v (Sum.inl x) * u (Sum.inr y) * p424_H x y := by
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  beta_reduce at e
  rw [e, e', abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Scaling a matrix of K by its (positive) cut norm. -/
theorem p424_scale {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hK : OMA.S_mo_347877.InK A)
    (C L : ℝ) (hL0 : 0 ≤ L)
    (hC : ∀ S T : Finset (Fin n), Disjoint S T → |∑ i ∈ S, ∑ j ∈ T, A i j| ≤ C)
    (hpos : ∃ S T : Finset (Fin n), Disjoint S T ∧ 0 < |∑ i ∈ S, ∑ j ∈ T, A i j|)
    (hL : L * C ≤ ∑ i, ∑ j, |A i j|) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, OMA.S_mo_347877.InK M ∧ OMA.S_mo_347877.cutNorm M = 1 ∧
      L ≤ ∑ i, ∑ j, |M i j| := by
  obtain ⟨S1, T1, hd1, h1⟩ := hpos
  have hcpos : 0 < OMA.S_mo_347877.cutNorm A := lt_of_lt_of_le h1 (p424_U1 A S1 T1 hd1)
  have hne : {r | ∃ S T : Finset (Fin n), Disjoint S T ∧
      r = |∑ i ∈ S, ∑ j ∈ T, A i j|}.Nonempty := ⟨_, S1, T1, hd1, rfl⟩
  have hfin : {r | ∃ S T : Finset (Fin n), Disjoint S T ∧
      r = |∑ i ∈ S, ∑ j ∈ T, A i j|}.Finite :=
    (Set.finite_range (fun p : Finset (Fin n) × Finset (Fin n) =>
      |∑ i ∈ p.1, ∑ j ∈ p.2, A i j|)).subset (by
        rintro r ⟨S, T, -, rfl⟩
        exact ⟨(S, T), rfl⟩)
  have hmem : OMA.S_mo_347877.cutNorm A ∈ {r | ∃ S T : Finset (Fin n), Disjoint S T ∧
      r = |∑ i ∈ S, ∑ j ∈ T, A i j|} := hne.csSup_mem hfin
  obtain ⟨S0, T0, hd0, h0⟩ := hmem
  have hU : ∀ S T : Finset (Fin n), Disjoint S T →
      |∑ i ∈ S, ∑ j ∈ T, A i j| ≤ OMA.S_mo_347877.cutNorm A := fun S T h => p424_U1 A S T h
  have hcC : OMA.S_mo_347877.cutNorm A ≤ C := by
    rw [h0]
    exact hC S0 T0 hd0
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = OMA.S_mo_347877.cutNorm A := ⟨_, rfl⟩
  rw [← hc] at hcpos h0 hcC hU
  have hinv : 0 < c⁻¹ := inv_pos.mpr hcpos
  have hMs : ∀ S T : Finset (Fin n),
      |∑ i ∈ S, ∑ j ∈ T, c⁻¹ * A i j| = c⁻¹ * |∑ i ∈ S, ∑ j ∈ T, A i j| := by
    intro S T
    have e : ∑ i ∈ S, ∑ j ∈ T, c⁻¹ * A i j = c⁻¹ * ∑ i ∈ S, ∑ j ∈ T, A i j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
    rw [e, abs_mul, abs_of_pos hinv]
  refine ⟨fun i j => c⁻¹ * A i j, ⟨fun i => ?_, ?_⟩, ?_, ?_⟩
  · show c⁻¹ * A i i = 0
    rw [hK.1 i, mul_zero]
  · show ∑ i, ∑ j, c⁻¹ * A i j = 0
    have e : ∑ i, ∑ j, c⁻¹ * A i j = c⁻¹ * ∑ i, ∑ j, A i j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
    rw [e, hK.2, mul_zero]
  · apply le_antisymm
    · unfold OMA.S_mo_347877.cutNorm
      refine csSup_le ⟨_, S0, T0, hd0, rfl⟩ ?_
      rintro r ⟨S, T, hd, rfl⟩
      show |∑ i ∈ S, ∑ j ∈ T, c⁻¹ * A i j| ≤ 1
      rw [hMs]
      calc c⁻¹ * |∑ i ∈ S, ∑ j ∈ T, A i j| ≤ c⁻¹ * c :=
            mul_le_mul_of_nonneg_left (hU S T hd) hinv.le
        _ = 1 := inv_mul_cancel₀ hcpos.ne'
    · have h5 := p424_U1 (fun i j => c⁻¹ * A i j) S0 T0 hd0
      have e : |∑ i ∈ S0, ∑ j ∈ T0, c⁻¹ * A i j| = 1 := by
        rw [hMs, ← h0]
        exact inv_mul_cancel₀ hcpos.ne'
      exact le_of_eq_of_le e.symm h5
  · show L ≤ ∑ i, ∑ j, |c⁻¹ * A i j|
    have e : ∑ i, ∑ j, |c⁻¹ * A i j| = c⁻¹ * ∑ i, ∑ j, |A i j| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_mul, abs_of_pos hinv]
    have h6 : L * c ≤ ∑ i, ∑ j, |A i j| := (mul_le_mul_of_nonneg_left hcC hL0).trans hL
    rw [e]
    calc L = c⁻¹ * (L * c) := by
          rw [mul_comm L c, inv_mul_cancel_left₀ hcpos.ne']
      _ ≤ c⁻¹ * ∑ i, ∑ j, |A i j| := mul_le_mul_of_nonneg_left h6 hinv.le

theorem p424_ind_sum {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (g : α → ℝ) :
    ∑ i ∈ S, g i = ∑ i, (if i ∈ S then (1 : ℝ) else 0) * g i := by
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by rw [if_neg hi, zero_mul])]
  exact Finset.sum_congr rfl (fun i hi => by rw [if_pos hi, one_mul])

theorem p424_ind_sq (P : Prop) [Decidable P] : (if P then (1 : ℝ) else 0) ^ 2 ≤ 1 := by
  split_ifs <;> norm_num

/-- The first conjunct: the block matrix built from a Hadamard matrix, scaled by its cut norm. -/
theorem p424_lower (k : ℕ) : ∃ M : Matrix (Fin (2 * 4 ^ k)) (Fin (2 * 4 ^ k)) ℝ,
    OMA.S_mo_347877.InK M ∧ OMA.S_mo_347877.cutNorm M = 1 ∧
      (2 : ℝ) ^ k ≤ ∑ i, ∑ j, |M i j| := by
  classical
  have hcard : Fintype.card ((Fin (2 * k) → Bool) ⊕ (Fin (2 * k) → Bool)) = 2 * 4 ^ k := by
    rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_mul, two_mul]
    norm_num
  obtain ⟨e⟩ : Nonempty (((Fin (2 * k) → Bool) ⊕ (Fin (2 * k) → Bool)) ≃ Fin (2 * 4 ^ k)) :=
    ⟨Fintype.equivFinOfCardEq hcard⟩
  have hsum : ∀ f : ((Fin (2 * k) → Bool) ⊕ (Fin (2 * k) → Bool)) → ℝ,
      ∑ i, f (e.symm i) = ∑ a, f a := fun f => Equiv.sum_comp e.symm f
  have hsum2 : ∀ f : ((Fin (2 * k) → Bool) ⊕ (Fin (2 * k) → Bool)) →
      ((Fin (2 * k) → Bool) ⊕ (Fin (2 * k) → Bool)) → ℝ,
      ∑ i, ∑ j, f (e.symm i) (e.symm j) = ∑ a, ∑ b, f a b := by
    intro f
    rw [← hsum (fun a => ∑ b, f a b)]
    exact Finset.sum_congr rfl (fun i _ => hsum (fun b => f (e.symm i) b))
  apply p424_scale (fun i j => p424_B (e.symm i) (e.symm j)) ⟨?_, ?_⟩ (2 * (2 ^ k * 4 ^ k))
    (2 ^ k) (by positivity)
  · intro S T _
    have e1 : ∑ i ∈ S, ∑ j ∈ T, p424_B (e.symm i) (e.symm j)
        = ∑ i, ∑ j, (if e (e.symm i) ∈ S then (1 : ℝ) else 0)
            * (if e (e.symm j) ∈ T then (1 : ℝ) else 0) * p424_B (e.symm i) (e.symm j) := by
      rw [p424_ind_sum S]
      apply Finset.sum_congr rfl
      intro i _
      rw [p424_ind_sum T, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [e.apply_symm_apply, e.apply_symm_apply, mul_assoc]
    rw [e1, hsum2 (fun a b => (if e a ∈ S then (1 : ℝ) else 0)
      * (if e b ∈ T then (1 : ℝ) else 0) * p424_B a b)]
    exact p424_B_cut _ _ (fun a => p424_ind_sq _) (fun a => p424_ind_sq _)
  · refine ⟨{e (Sum.inl (fun _ => false))}, {e (Sum.inr (fun _ => false))}, ?_, ?_⟩
    · rw [Finset.disjoint_singleton]
      intro h
      exact Sum.inl_ne_inr (e.injective h)
    · rw [Finset.sum_singleton, Finset.sum_singleton, e.symm_apply_apply, e.symm_apply_apply]
      show 0 < |p424_H _ _|
      rw [p424_H_abs]
      exact one_pos
  · show 2 ^ k * (2 * (2 ^ k * 4 ^ k)) ≤ ∑ i, ∑ j, |p424_B (e.symm i) (e.symm j)|
    rw [hsum2 (fun a b => |p424_B a b|), p424_B_abs, p424_pow22, p424_pow4]
    apply le_of_eq
    ring
  · intro i
    exact p424_B_diag _
  · show ∑ i, ∑ j, p424_B (e.symm i) (e.symm j) = 0
    rw [hsum2 (fun a b => p424_B a b)]
    exact p424_B_sum

end Mo347877Corrected

open OMA.S_mo_347877 Mo347877Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_347877.main := by
  exact ⟨p424_lower, p424_upper⟩
