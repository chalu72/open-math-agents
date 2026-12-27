import OMAStatements.S_oeis_a123725

import Mathlib

/-!
# The continued fraction of A123725: the convergents of index 2^n - 1 are the partial sums

`p411_terms`: the sequence defined by the formula has the 20 values of the original table.

Shifted continuants pp(i) = num(i - 1), qq(i) = den(i - 1) satisfy the determinant identity
pp(m + 1) qq(m) - qq(m + 1) pp(m) = (-1)^(m + 1). Folding lemma: if q(N + j) = -q(N - j) for 0 < j < N, then the
continuants at index 2N are pp(2N) = pp(N)^2-type expressions determined by those at N and by q(N); in particular
qq(2N) = -t qq(N)^2 where q(N) = t (-1)^(N+1). The partial quotients have this symmetry around N = 2^n: for
j = 2^v (2r + 1) the valuation b is v and e depends only on the parity of r, and the odd parts of 2^n + j and
2^n - j have halves with odd sum. With g_n = (n + 1)^s one has f(2^n)^s = g_(n+1) / g_n^2, and induction on n
gives qq(2^n) x^(2^n - 1) = g_n and pp(2^n) = S_n qq(2^n), S_n the partial sum.
-/

namespace OeisA123725Corrected
open OMA.S_oeis_a123725

theorem p411_ne (v r : ℕ) : 2 ^ v * (2 * r + 1) ≠ 0 :=
  Nat.mul_ne_zero (pow_ne_zero v (by omega)) (by omega)

theorem p411_b_val (v r : ℕ) : b (2 ^ v * (2 * r + 1)) = v := by
  unfold b
  rw [padicValNat.mul (pow_ne_zero v (by omega)) (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega), Nat.add_zero]

theorem p411_div (v r : ℕ) : 2 ^ v * (2 * r + 1) / 2 ^ (v + 1) = r := by
  rw [pow_succ, Nat.mul_div_mul_left _ _ (pow_pos (by omega) v)]
  omega

theorem p411_e_odd (r : ℕ) : e (2 ^ 0 * (2 * r + 1)) = if r % 2 = 1 then 1 else 0 := by
  have h : 2 ^ 0 * (2 * r + 1) % 2 = 1 := by
    rw [pow_zero, one_mul]
    omega
  unfold e
  rw [p411_b_val 0 r, p411_div 0 r, h]

theorem p411_e_even (v r : ℕ) :
    e (2 ^ (v + 1) * (2 * r + 1)) = if r % 2 = 0 then 1 else 0 := by
  have h : 2 ^ (v + 1) * (2 * r + 1) % 2 = 0 := by
    have h2 : 2 ∣ 2 ^ (v + 1) * (2 * r + 1) :=
      Dvd.dvd.mul_right (dvd_pow_self 2 (Nat.succ_ne_zero v)) _
    omega
  unfold e
  rw [p411_b_val (v + 1) r, p411_div (v + 1) r, h]

theorem p411_e_fold (v r1 r2 k : ℕ) (h : r1 + r2 = 2 * k + 1) :
    e (2 ^ v * (2 * r1 + 1)) + e (2 ^ v * (2 * r2 + 1)) = 1 := by
  cases v with
  | zero =>
      rw [p411_e_odd, p411_e_odd]
      split_ifs <;> omega
  | succ v =>
      rw [p411_e_even, p411_e_even]
      split_ifs <;> omega

theorem p411_a_val (v r : ℕ) :
    a (2 ^ v * (2 * r + 1)) = ((v : ℤ) + 2) * (-1) ^ e (2 ^ v * (2 * r + 1)) := by
  unfold a
  rw [if_neg (p411_ne v r), p411_b_val]

theorem p411_a_odd (r : ℕ) :
    a (2 ^ 0 * (2 * r + 1)) = (((0 : ℕ) : ℤ) + 2) * (-1) ^ (if r % 2 = 1 then 1 else 0) := by
  rw [p411_a_val, p411_e_odd]

theorem p411_a_even (v r : ℕ) :
    a (2 ^ (v + 1) * (2 * r + 1)) =
      (((v + 1 : ℕ) : ℤ) + 2) * (-1) ^ (if r % 2 = 0 then 1 else 0) := by
  rw [p411_a_val, p411_e_even]

/-- The new `a` reproduces the 20 terms listed in the original statement file. -/
theorem p411_terms :
    a 0 = 1 ∧ a 1 = 2 ∧ a 2 = (-3) ∧ a 3 = (-2) ∧ a 4 = (-4) ∧ a 5 = 2 ∧ a 6 = 3 ∧ a 7 = (-2) ∧
    a 8 = (-5) ∧ a 9 = 2 ∧ a 10 = (-3) ∧ a 11 = (-2) ∧ a 12 = 4 ∧ a 13 = 2 ∧ a 14 = 3 ∧
    a 15 = (-2) ∧ a 16 = (-6) ∧ a 17 = 2 ∧ a 18 = (-3) ∧ a 19 = (-2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact if_pos rfl
  · exact (p411_a_odd 0).trans (by decide)
  · exact (p411_a_even 0 0).trans (by decide)
  · exact (p411_a_odd 1).trans (by decide)
  · exact (p411_a_even 1 0).trans (by decide)
  · exact (p411_a_odd 2).trans (by decide)
  · exact (p411_a_even 0 1).trans (by decide)
  · exact (p411_a_odd 3).trans (by decide)
  · exact (p411_a_even 2 0).trans (by decide)
  · exact (p411_a_odd 4).trans (by decide)
  · exact (p411_a_even 0 2).trans (by decide)
  · exact (p411_a_odd 5).trans (by decide)
  · exact (p411_a_even 1 1).trans (by decide)
  · exact (p411_a_odd 6).trans (by decide)
  · exact (p411_a_even 0 3).trans (by decide)
  · exact (p411_a_odd 7).trans (by decide)
  · exact (p411_a_even 3 0).trans (by decide)
  · exact (p411_a_odd 8).trans (by decide)
  · exact (p411_a_even 0 4).trans (by decide)
  · exact (p411_a_odd 9).trans (by decide)

theorem p411_b_pow (n : ℕ) : b (2 ^ n) = n := by
  have h := p411_b_val n 0
  rw [show 2 ^ n * (2 * 0 + 1) = 2 ^ n from Nat.mul_one _] at h
  exact h

theorem p411_e_pow_zero : e (2 ^ 0) = 0 := by
  have h := p411_e_odd 0
  rw [show 2 ^ 0 * (2 * 0 + 1) = 2 ^ 0 from Nat.mul_one _] at h
  exact h

theorem p411_e_pow_succ (n : ℕ) : e (2 ^ (n + 1)) = 1 := by
  have h := p411_e_even n 0
  rw [show 2 ^ (n + 1) * (2 * 0 + 1) = 2 ^ (n + 1) from Nat.mul_one _] at h
  exact h

theorem p411_sgn (n : ℕ) : (-1 : ℝ) ^ e (2 ^ n) * (-1) ^ (2 ^ n) = -1 := by
  cases n with
  | zero =>
      rw [p411_e_pow_zero, pow_zero, pow_zero, pow_one, one_mul]
  | succ n =>
      have hev : Even (2 ^ (n + 1)) := ⟨2 ^ n, by rw [pow_succ]; omega⟩
      rw [p411_e_pow_succ, Even.neg_one_pow hev, pow_one, mul_one]

theorem p411_pq (s x : ℝ) (m : ℕ) (hm : m ≠ 0) :
    pq s x m = (-1) ^ e m * (((b m : ℝ) + 2) / ((b m : ℝ) + 1) ^ 2) ^ s / x := by
  have h1 : |(a m : ℝ)| = (b m : ℝ) + 2 := by
    unfold a
    rw [if_neg hm]
    push_cast
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    exact abs_of_nonneg (by positivity)
  have h2 : (d m : ℝ) = ((b m : ℝ) + 1) ^ 2 := by
    unfold d
    push_cast
    ring
  unfold pq
  rw [h1, h2]

theorem p411_f (s : ℝ) (n : ℕ) :
    (((n : ℝ) + 2) / ((n : ℝ) + 1) ^ 2) ^ s =
      (((n + 1 : ℕ) : ℝ) + 1) ^ s / (((n : ℝ) + 1) ^ s) ^ 2 := by
  have h0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have h1 : (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by
    push_cast
    ring
  rw [h1, Real.div_rpow (by positivity) (by positivity), Real.rpow_pow_comm h0]

/-- The partial quotients at `2 ^ n + j` and `2 ^ n - j` are opposite. -/
theorem p411_sym (s x : ℝ) (n i j : ℕ) (hi : 0 < i) (hj : 0 < j) (hij : i + j = 2 ^ n) :
    pq s x (2 ^ n + j) = - pq s x i := by
  obtain ⟨v, m, ⟨r, rfl⟩, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.pos_iff_ne_zero.mp hj)
  have h1 : 2 ^ v ≤ 2 ^ v * (2 * r + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : 2 ^ v < 2 ^ n := by omega
  have h3 : v < n := (Nat.pow_lt_pow_iff_right (by omega)).mp h2
  obtain ⟨p, rfl⟩ : ∃ p, n = v + p + 1 := ⟨n - v - 1, by omega⟩
  have h4 : 2 ^ (v + p + 1) = 2 ^ v * (2 * 2 ^ p) := by
    rw [pow_succ, pow_add]
    ring
  have h5 : 2 ^ v * (2 * r + 1) < 2 ^ v * (2 * 2 ^ p) := by omega
  have h6 : 2 * r + 1 < 2 * 2 ^ p := Nat.lt_of_mul_lt_mul_left h5
  obtain ⟨r2, hK⟩ : ∃ r2, 2 ^ p = r + r2 + 1 := ⟨2 ^ p - r - 1, by omega⟩
  have h7 : i = 2 ^ v * (2 * r2 + 1) := by
    have h8 : i + 2 ^ v * (2 * r + 1) = 2 ^ v * (2 * r2 + 1) + 2 ^ v * (2 * r + 1) := by
      rw [hij, h4, hK]
      ring
    exact Nat.add_right_cancel h8
  have h9 : 2 ^ (v + p + 1) + 2 ^ v * (2 * r + 1) = 2 ^ v * (2 * (2 * r + r2 + 1) + 1) := by
    rw [h4, hK]
    ring
  have h10 := p411_e_fold v (2 * r + r2 + 1) r2 (r + r2) (by omega)
  rw [h9, h7, p411_pq s x _ (p411_ne v _), p411_pq s x _ (p411_ne v _), p411_b_val, p411_b_val]
  generalize e (2 ^ v * (2 * (2 * r + r2 + 1) + 1)) = k1 at h10 ⊢
  generalize e (2 ^ v * (2 * r2 + 1)) = k2 at h10 ⊢
  have h11 : (k1 = 0 ∧ k2 = 1) ∨ (k1 = 1 ∧ k2 = 0) := by omega
  rcases h11 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · ring
  · ring

/-- Continuants with the index shifted by one: `p411_pp q (m + 1) = num q m`. -/
noncomputable def p411_pp (q : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | m + 2 => q (m + 1) * p411_pp q (m + 1) + p411_pp q m

/-- Continuants with the index shifted by one: `p411_qq q (m + 1) = den q m`. -/
noncomputable def p411_qq (q : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | m + 2 => q (m + 1) * p411_qq q (m + 1) + p411_qq q m

theorem p411_pp_step (q : ℕ → ℝ) (m : ℕ) :
    p411_pp q (m + 2) = q (m + 1) * p411_pp q (m + 1) + p411_pp q m := rfl

theorem p411_qq_step (q : ℕ → ℝ) (m : ℕ) :
    p411_qq q (m + 2) = q (m + 1) * p411_qq q (m + 1) + p411_qq q m := rfl

theorem p411_pp_zero (q : ℕ → ℝ) : p411_pp q 0 = 1 := rfl

theorem p411_pp_one (q : ℕ → ℝ) : p411_pp q 1 = 1 := rfl

theorem p411_qq_zero (q : ℕ → ℝ) : p411_qq q 0 = 0 := rfl

theorem p411_qq_one (q : ℕ → ℝ) : p411_qq q 1 = 1 := rfl

theorem p411_num (q : ℕ → ℝ) : ∀ m : ℕ, num q m = p411_pp q (m + 1)
  | 0 => rfl
  | 1 => by
      show q 1 + 1 = q (0 + 1) * p411_pp q (0 + 1) + p411_pp q 0
      rw [p411_pp_zero, p411_pp_one, mul_one]
  | m + 2 => by
      show q (m + 2) * num q (m + 1) + num q m =
        q (m + 2) * p411_pp q (m + 2) + p411_pp q (m + 1)
      rw [p411_num q (m + 1), p411_num q m]

theorem p411_den (q : ℕ → ℝ) : ∀ m : ℕ, den q m = p411_qq q (m + 1)
  | 0 => rfl
  | 1 => by
      show q 1 = q (0 + 1) * p411_qq q (0 + 1) + p411_qq q 0
      rw [p411_qq_zero, p411_qq_one, mul_one, add_zero]
  | m + 2 => by
      show q (m + 2) * den q (m + 1) + den q m =
        q (m + 2) * p411_qq q (m + 2) + p411_qq q (m + 1)
      rw [p411_den q (m + 1), p411_den q m]

theorem p411_det (q : ℕ → ℝ) : ∀ m : ℕ,
    p411_pp q (m + 1) * p411_qq q m - p411_qq q (m + 1) * p411_pp q m = (-1) ^ (m + 1)
  | 0 => by
      rw [p411_pp_one, p411_qq_zero, p411_qq_one, p411_pp_zero]
      ring
  | m + 1 => by
      have h := p411_det q m
      rw [p411_pp_step, p411_qq_step, pow_succ]
      linear_combination (-1 : ℝ) * h

/-- The folding identity at distance `j` after the middle index `M + 1`, read at index `i`. -/
def p411_C (q : ℕ → ℝ) (M : ℕ) (t : ℝ) (j i : ℕ) : Prop :=
  p411_pp q (M + 1 + j) = p411_pp q i + t * p411_pp q (M + 1) *
      (p411_pp q (M + 1) * p411_qq q i - p411_qq q (M + 1) * p411_pp q i) ∧
    p411_qq q (M + 1 + j) = p411_qq q i + t * p411_qq q (M + 1) *
      (p411_pp q (M + 1) * p411_qq q i - p411_qq q (M + 1) * p411_pp q i)

theorem p411_fold (q : ℕ → ℝ) (M : ℕ) (t : ℝ)
    (hsym : ∀ i j : ℕ, 0 < i → 0 < j → i + j = M + 1 → q (M + 1 + j) = - q i)
    (ht : q (M + 1) =
      t * (p411_pp q (M + 1) * p411_qq q M - p411_qq q (M + 1) * p411_pp q M)) :
    ∀ j : ℕ, (∀ i : ℕ, i + j = M + 1 → p411_C q M t j i) ∧
      (∀ i : ℕ, i + (j + 1) = M + 1 → p411_C q M t (j + 1) i) := by
  intro j
  induction j with
  | zero =>
      constructor
      · intro i hi
        have hi' : i = M + 1 := by omega
        subst hi'
        unfold p411_C
        constructor
        · rw [Nat.add_zero]
          ring
        · rw [Nat.add_zero]
          ring
      · intro i hi
        have hi' : i = M := by omega
        subst hi'
        have e1 : p411_pp q (i + 1 + (0 + 1)) = q (i + 1) * p411_pp q (i + 1) + p411_pp q i :=
          rfl
        have e2 : p411_qq q (i + 1 + (0 + 1)) = q (i + 1) * p411_qq q (i + 1) + p411_qq q i :=
          rfl
        unfold p411_C
        constructor
        · rw [e1]
          linear_combination (p411_pp q (i + 1)) * ht
        · rw [e2]
          linear_combination (p411_qq q (i + 1)) * ht
  | succ j ih =>
      refine ⟨ih.2, ?_⟩
      intro i hi
      have h1 := ih.2 (i + 1) (by omega)
      have h0 := ih.1 (i + 2) (by omega)
      have hq := hsym (i + 1) (j + 1) (by omega) (by omega) (by omega)
      unfold p411_C at h0 h1 ⊢
      have e1 : p411_pp q (M + 1 + (j + 1 + 1)) =
          q (M + 1 + (j + 1)) * p411_pp q (M + 1 + (j + 1)) + p411_pp q (M + 1 + j) := rfl
      have e2 : p411_qq q (M + 1 + (j + 1 + 1)) =
          q (M + 1 + (j + 1)) * p411_qq q (M + 1 + (j + 1)) + p411_qq q (M + 1 + j) := rfl
      rw [p411_pp_step q i, p411_qq_step q i] at h0
      constructor
      · rw [e1, hq, h1.1, h0.1]
        ring
      · rw [e2, hq, h1.2, h0.2]
        ring

/-- The algebra of one doubling step. -/
theorem p411_alg (x g g' S Q P QQ PP t xM xN : ℝ) (hx : x ≠ 0) (hg : g ≠ 0) (hg' : g' ≠ 0)
    (h1 : Q * xM = g) (h2 : P = S * Q) (ht : t = -(g' / g ^ 2) / x) (hxN : xN = xM * xM * x)
    (hPP : PP = 1 + t * P * (P * 0 - Q * 1)) (hQQ : QQ = 0 + t * Q * (P * 0 - Q * 1)) :
    QQ * xN = g' ∧ PP = (S + xN / g') * QQ := by
  have G1 : QQ * xN = g' := by
    rw [hQQ, ht, hxN]
    calc (0 + -(g' / g ^ 2) / x * Q * (P * 0 - Q * 1)) * (xM * xM * x)
        = g' / g ^ 2 * (Q * xM) ^ 2 * (x / x) := by ring
      _ = g' / g ^ 2 * g ^ 2 * 1 := by rw [h1, div_self hx]
      _ = g' := by rw [mul_one, div_mul_cancel₀ _ (pow_ne_zero 2 hg)]
  refine ⟨G1, ?_⟩
  have h3 : (S + xN / g') * QQ = S * QQ + QQ * xN / g' := by ring
  rw [h3, G1, div_self hg', hPP, hQQ, h2]
  ring

theorem p411_inv (s x : ℝ) (hx : x ≠ 0) (n : ℕ) :
    p411_qq (pq s x) (2 ^ n) * x ^ (2 ^ n - 1) = ((n : ℝ) + 1) ^ s ∧
    p411_pp (pq s x) (2 ^ n) =
      (∑ k ∈ Finset.range (n + 1), x ^ (2 ^ k - 1) / ((k : ℝ) + 1) ^ s) *
        p411_qq (pq s x) (2 ^ n) := by
  induction n with
  | zero =>
      have e0 : (2 : ℕ) ^ 0 = 1 := rfl
      rw [e0, p411_qq_one, p411_pp_one, Finset.sum_range_one]
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, pow_zero, Nat.sub_self, div_one,
        mul_one, and_self]
  | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      obtain ⟨M, hM⟩ : ∃ M, 2 ^ n = M + 1 :=
        ⟨2 ^ n - 1, by have := Nat.one_le_two_pow (n := n); omega⟩
      have e1 : 2 ^ (n + 1) = M + 1 + (M + 1) := by
        rw [pow_succ, hM]
        omega
      have e2 : 2 ^ (n + 1) - 1 = M + M + 1 := by omega
      have e3 : 2 ^ n - 1 = M := by omega
      rw [e3, hM] at ih1
      rw [hM] at ih2
      have hg : ((n : ℝ) + 1) ^ s ≠ 0 :=
        ne_of_gt (Real.rpow_pos_of_pos (by positivity) s)
      have hg' : (((n + 1 : ℕ) : ℝ) + 1) ^ s ≠ 0 :=
        ne_of_gt (Real.rpow_pos_of_pos (by positivity) s)
      have hy : pq s x (M + 1) = (-1) ^ e (2 ^ n) *
          ((((n + 1 : ℕ) : ℝ) + 1) ^ s / (((n : ℝ) + 1) ^ s) ^ 2) / x := by
        rw [← hM, p411_pq s x (2 ^ n) (pow_ne_zero n (by omega)), p411_b_pow, p411_f]
      rw [hM] at hy
      have hdet := p411_det (pq s x) M
      have hs := p411_sgn n
      rw [hM] at hs
      have hd2 : ((-1 : ℝ) ^ (M + 1)) * (-1) ^ (M + 1) = 1 := by
        rw [← mul_pow]
        norm_num
      have ht : pq s x (M + 1) = pq s x (M + 1) * (-1) ^ (M + 1) *
          (p411_pp (pq s x) (M + 1) * p411_qq (pq s x) M -
            p411_qq (pq s x) (M + 1) * p411_pp (pq s x) M) := by
        rw [hdet, mul_assoc, hd2, mul_one]
      have hsym : ∀ i j : ℕ, 0 < i → 0 < j → i + j = M + 1 →
          pq s x (M + 1 + j) = - pq s x i := by
        intro i j hi hj hij
        have h := p411_sym s x n i j hi hj (by rw [hM]; exact hij)
        rw [hM] at h
        exact h
      have F := (p411_fold (pq s x) M (pq s x (M + 1) * (-1) ^ (M + 1)) hsym ht (M + 1)).1 0
        (by omega)
      unfold p411_C at F
      rw [p411_pp_zero, p411_qq_zero] at F
      have ht' : pq s x (M + 1) * (-1) ^ (M + 1) =
          -((((n + 1 : ℕ) : ℝ) + 1) ^ s / (((n : ℝ) + 1) ^ s) ^ 2) / x := by
        rw [hy]
        linear_combination
          ((((n + 1 : ℕ) : ℝ) + 1) ^ s / (((n : ℝ) + 1) ^ s) ^ 2 / x) * hs
      have hxN : x ^ (M + M + 1) = x ^ M * x ^ M * x := by ring
      rw [Finset.sum_range_succ, e2, e1]
      exact p411_alg x (((n : ℝ) + 1) ^ s) ((((n + 1 : ℕ) : ℝ) + 1) ^ s) _ _ _ _ _ _ _ _
        hx hg hg' ih1 ih2 ht' hxN F.1 F.2

end OeisA123725Corrected

open OMA.S_oeis_a123725 OeisA123725Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a123725.main := by
  intro s x hx n
  obtain ⟨h1, h2⟩ := p411_inv s x hx n
  have hpos : 0 < ((n : ℝ) + 1) ^ s := Real.rpow_pos_of_pos (by positivity) s
  have hq : p411_qq (pq s x) (2 ^ n) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact (ne_of_lt hpos) h1
  rw [p411_num, p411_den, Nat.sub_add_cancel Nat.one_le_two_pow]
  refine ⟨hq, ?_⟩
  rw [h2]
  exact mul_div_cancel_right₀ _ hq
