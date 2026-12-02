import OMAStatements.S_oeis_a051159

import Mathlib

/-!
# OEIS A051159: Beck's factorisation T = U V with the intended U and V

The rows of U are the coefficients of (1-x)(1+x)(1-x)..., which are (1-x^2)^m or (1-x)(1-x^2)^m.
-/

namespace A051159Corrected
open OMA.S_oeis_a051159


/-- The row polynomial of `U`. -/
noncomputable def p5P (n : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range n, (1 + Polynomial.C ((-1 : ℤ) ^ (j + 1)) * (Polynomial.X : Polynomial ℤ))

lemma p5_U (n k : ℕ) : U n k = (p5P n).coeff k := rfl

lemma p5P_succ (n : ℕ) : p5P (n + 1) = p5P n * (1 + Polynomial.C ((-1 : ℤ) ^ (n + 1)) * (Polynomial.X : Polynomial ℤ)) :=
  Finset.prod_range_succ _ _

lemma p5_P_even (m : ℕ) :
    p5P (2 * m) = (1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ m ∧ p5P (2 * m + 1) = (1 - (Polynomial.X : Polynomial ℤ)) * (1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ m := by
  induction m with
  | zero =>
    constructor
    · simp [p5P]
    · simp [p5P]; ring
  | succ m ih =>
    have h1 : p5P (2 * (m + 1)) = (1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ (m + 1) := by
      have e : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := by
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]; simp
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, p5P_succ, ih.2, e, Polynomial.C_1]
      ring
    refine ⟨h1, ?_⟩
    have e : (-1 : ℤ) ^ (2 * (m + 1) + 1) = -1 := by
      rw [pow_succ, pow_mul]; simp
    rw [p5P_succ, h1, e, Polynomial.C_neg, Polynomial.C_1]
    ring

lemma p5_coefR (m : ℕ) : ∀ l : ℕ,
    ((1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ m).coeff (2 * l) = (-1) ^ l * (m.choose l : ℤ) ∧ ((1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ m).coeff (2 * l + 1) = 0 := by
  induction m with
  | zero =>
    intro l
    rcases l with _ | l <;> simp [Polynomial.coeff_one]
  | succ m ih =>
    intro l
    have hR : (1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ (m + 1) = (1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ m - (1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ m * (Polynomial.X : Polynomial ℤ) ^ 2 := by ring
    have c0 : ∀ d : ℕ, ((1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ m - (1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ m * (Polynomial.X : Polynomial ℤ) ^ 2).coeff (d + 2) =
        ((1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ m).coeff (d + 2) - ((1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ m).coeff d := by
      intro d
      rw [Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow]
    rw [hR]
    constructor
    · rcases l with _ | l
      · rw [Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow', if_neg (by norm_num), (ih 0).1]
        simp
      · have e : 2 * (l + 1) = 2 * l + 2 := by ring
        rw [e, c0, ← e, (ih (l + 1)).1, (ih l).1, Nat.choose_succ_succ]
        push_cast
        ring
    · rcases l with _ | l
      · rw [Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow', if_neg (by norm_num), (ih 0).2]
        simp
      · have e : 2 * (l + 1) + 1 = 2 * l + 1 + 2 := by ring
        rw [e, c0, ← e, (ih (l + 1)).2, (ih l).2]
        simp

lemma p5_U_ee (m l : ℕ) : U (2 * m) (2 * l) = (-1) ^ l * (m.choose l : ℤ) := by
  rw [p5_U, (p5_P_even m).1]
  exact (p5_coefR m l).1

lemma p5_U_eo (m l : ℕ) : U (2 * m) (2 * l + 1) = 0 := by
  rw [p5_U, (p5_P_even m).1]
  exact (p5_coefR m l).2

lemma p5_U_oe (m l : ℕ) : U (2 * m + 1) (2 * l) = (-1) ^ l * (m.choose l : ℤ) := by
  rw [p5_U, (p5_P_even m).2, show (1 - (Polynomial.X : Polynomial ℤ)) * (1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ m = (1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ m - (1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ m * (Polynomial.X : Polynomial ℤ) by ring]
  rcases l with _ | l
  · have h := (p5_coefR m 0).1
    rw [show 2 * 0 = 0 by norm_num] at h ⊢
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul_X_zero, h]
    ring
  · have e : 2 * (l + 1) = 2 * l + 1 + 1 := by ring
    rw [e, Polynomial.coeff_sub, Polynomial.coeff_mul_X, ← e, (p5_coefR m (l + 1)).1,
      (p5_coefR m l).2, sub_zero]

lemma p5_U_oo (m l : ℕ) : U (2 * m + 1) (2 * l + 1) = -((-1) ^ l * (m.choose l : ℤ)) := by
  rw [p5_U, (p5_P_even m).2, show (1 - (Polynomial.X : Polynomial ℤ)) * (1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ m = (1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ m - (1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ m * (Polynomial.X : Polynomial ℤ) by ring]
  rw [Polynomial.coeff_sub, Polynomial.coeff_mul_X, (p5_coefR m l).2, (p5_coefR m l).1, zero_sub]

lemma p5_T_ee (m l : ℕ) : T (2 * m) (2 * l) = (m.choose l : ℤ) := by
  unfold T
  rw [show (2 * m) % 2 = 0 by omega, show (2 * l) % 2 = 0 by omega, show (2 * m) / 2 = m by omega,
    show (2 * l) / 2 = l by omega]
  simp

lemma p5_T_eo (m l : ℕ) : T (2 * m) (2 * l + 1) = 0 := by
  unfold T
  rw [show (2 * m) % 2 = 0 by omega, show (2 * l + 1) % 2 = 1 by omega]
  simp

lemma p5_T_oe (m l : ℕ) : T (2 * m + 1) (2 * l) = (m.choose l : ℤ) := by
  unfold T
  rw [show (2 * m + 1) % 2 = 1 by omega, show (2 * l) % 2 = 0 by omega,
    show (2 * m + 1) / 2 = m by omega, show (2 * l) / 2 = l by omega]
  simp

lemma p5_T_oo (m l : ℕ) : T (2 * m + 1) (2 * l + 1) = (m.choose l : ℤ) := by
  unfold T
  rw [show (2 * m + 1) % 2 = 1 by omega, show (2 * l + 1) % 2 = 1 by omega,
    show (2 * m + 1) / 2 = m by omega, show (2 * l + 1) / 2 = l by omega]
  simp

/-- The sign on the diagonal of `V`. -/
def p5s (k : ℕ) : ℤ := (-1 : ℤ) ^ ((k + 1) / 2)

lemma p5_ss (k : ℕ) : p5s k * p5s k = 1 := by
  unfold p5s
  rw [← pow_add, ← two_mul, pow_mul]
  simp

lemma p5_UT (n k : ℕ) : U n k = p5s k * T n k := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩ <;> rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
  · rw [p5_U_ee, p5_T_ee]; unfold p5s; rw [show (2 * l + 1) / 2 = l by omega]
  · rw [p5_U_eo, p5_T_eo, mul_zero]
  · rw [p5_U_oe, p5_T_oe]; unfold p5s; rw [show (2 * l + 1) / 2 = l by omega]
  · rw [p5_U_oo, p5_T_oo]; unfold p5s; rw [show (2 * l + 1 + 1) / 2 = l + 1 by omega]; ring

lemma p5_TU (n k : ℕ) : T n k = p5s k * U n k := by
  rw [p5_UT, ← mul_assoc, p5_ss, one_mul]

lemma p5_T_zero (n k : ℕ) (h : n < k) : T n k = 0 := by
  unfold T
  rcases Nat.lt_or_ge (n / 2) (k / 2) with h1 | h1
  · rw [Nat.choose_eq_zero_of_lt h1]; simp
  · have a1 : n % 2 = 0 := by omega
    have a2 : k % 2 = 1 := by omega
    rw [a1, a2]; simp

lemma p5_pair (f : ℕ → Polynomial ℤ) (M : ℕ) :
    ∑ j ∈ Finset.range (2 * M), f j = ∑ l ∈ Finset.range M, (f (2 * l) + f (2 * l + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ _ M]
    ring

lemma p5_binom (m : ℕ) :
    ∑ l ∈ Finset.range (m + 1), Polynomial.C ((-1 : ℤ) ^ l * (m.choose l : ℤ)) * (1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ l = ((Polynomial.X : Polynomial ℤ) ^ 2) ^ m := by
  have h := add_pow (-(1 - (Polynomial.X : Polynomial ℤ) ^ 2)) 1 m
  rw [show -(1 - (Polynomial.X : Polynomial ℤ) ^ 2) + 1 = (Polynomial.X : Polynomial ℤ) ^ 2 by ring] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro l _
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, one_pow, mul_one]
  rw [neg_pow (1 - (Polynomial.X : Polynomial ℤ) ^ 2) l]
  ring

lemma p5_Q_even (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 1), Polynomial.C (U (2 * m) j) * p5P j = (Polynomial.X : Polynomial ℤ) ^ (2 * m) := by
  have h1 := Finset.sum_range_succ (fun j => Polynomial.C (U (2 * m) j) * p5P j) (2 * m + 1)
  rw [p5_U_eo, map_zero, zero_mul, add_zero] at h1
  rw [← h1, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, p5_pair, pow_mul, ← p5_binom]
  apply Finset.sum_congr rfl
  intro l _
  rw [p5_U_ee, p5_U_eo, (p5_P_even l).1, map_zero, zero_mul, add_zero]

lemma p5_Q_odd (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 1 + 1), Polynomial.C (U (2 * m + 1) j) * p5P j = (Polynomial.X : Polynomial ℤ) ^ (2 * m + 1) := by
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, p5_pair]
  have hx : (Polynomial.X : Polynomial ℤ) ^ (2 * m + 1) = (Polynomial.X : Polynomial ℤ) * ((Polynomial.X : Polynomial ℤ) ^ 2) ^ m := by ring
  rw [hx, ← p5_binom, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [p5_U_oe, p5_U_oo, (p5_P_even l).1, (p5_P_even l).2, Polynomial.C_neg]
  ring

lemma p5_UU (n k : ℕ) : ∑ j ∈ Finset.range (n + 1), U n j * U j k = if n = k then 1 else 0 := by
  have hQ : ∑ j ∈ Finset.range (n + 1), Polynomial.C (U n j) * p5P j = (Polynomial.X : Polynomial ℤ) ^ n := by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact p5_Q_even m
    · exact p5_Q_odd m
  have h := congrArg (fun p : Polynomial ℤ => p.coeff k) hQ
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h
  have h2 : ∑ j ∈ Finset.range (n + 1), U n j * U j k = if k = n then 1 else 0 := h
  rw [h2]
  by_cases hnk : n = k
  · rw [if_pos hnk, if_pos hnk.symm]
  · rw [if_neg hnk, if_neg (Ne.symm hnk)]

lemma p5_VU (n k : ℕ) : triangularProduct V U n k = p5s n * U n k := by
  unfold triangularProduct V
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.lt_succ_self n))]
  rfl

lemma p5_UV (n k : ℕ) : triangularProduct U V n k = if k ≤ n then U n k * p5s k else 0 := by
  unfold triangularProduct V
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  by_cases h : k ≤ n
  · rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le h)), if_pos h]
    rfl
  · rw [if_neg (by rw [Finset.mem_range]; omega), if_neg h]

end A051159Corrected

open OMA.S_oeis_a051159 A051159Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a051159.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n k
    exact p5_UU n k
  · intro n k
    rw [p5_UV]
    by_cases h : k ≤ n
    · rw [if_pos h, p5_TU n k]; ring
    · rw [if_neg h]; exact p5_T_zero n k (by omega)
  · intro n k
    constructor
    · unfold identityEntry
      rw [← p5_UU n k]
      change ∑ j ∈ Finset.range (n + 1), T n j * triangularProduct V U j k = _
      apply Finset.sum_congr rfl
      intro j _
      rw [p5_VU, p5_UT n j]; ring
    · have e : ∑ j ∈ Finset.range (n + 1), triangularProduct V U n j * T j k =
          p5s n * p5s k * ∑ j ∈ Finset.range (n + 1), U n j * U j k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [p5_VU, p5_TU j k]; ring
      change ∑ j ∈ Finset.range (n + 1), triangularProduct V U n j * T j k = _
      rw [e, p5_UU]
      unfold identityEntry
      by_cases h : n = k
      · subst h; rw [if_pos rfl, mul_one, p5_ss]
      · rw [if_neg h, mul_zero]
  · intro n k
    have hs : |p5s k| = 1 := by
      unfold p5s
      rcases neg_one_pow_eq_or ℤ ((k + 1) / 2) with h | h <;> rw [h] <;> simp
    rw [p5_UT n k, abs_mul, hs, one_mul]

