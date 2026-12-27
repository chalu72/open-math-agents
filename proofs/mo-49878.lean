import OMAStatements.S_mo_49878

import Mathlib

/-!
# A closed formula for the first column of the inverse

Let L be the linear functional on rational polynomials with L(X^m) = B_m. Then L(p(X + 1)) = L(p) + p'(0) and
L(p(-X)) = L(p) + p'(0), so L(p(-1 - X)) = L(p) and L(g') = 0 whenever g(-1 - X) = g(X). With u = X (X + 1),
(-1)^k c(k) = L(d/dX [X u^k]), and the Pascal recursion gives
(2X + 1) * sum_{i+k=m} C(i,k) u^k = (X + 1)^(m+1) - (-X)^(m+1). Hence
sum_{i+k=m} C(i,k) (-1)^k c(k) = (m + 1) (B_m + [m = 1]); m = 2n + 1 is the row identity and m = 2M the third
added conjunct. The even formula follows from L(d/dX u^(k+1)) = 0.
-/

namespace Mo49878Corrected
open OMA.S_mo_49878

noncomputable def p431_L : Polynomial ℚ →ₗ[ℚ] ℚ :=
  Polynomial.lsum (fun i => bernoulli i • (LinearMap.id : ℚ →ₗ[ℚ] ℚ))

theorem p431_L_X_pow (m : ℕ) : p431_L (Polynomial.X ^ m) = bernoulli m := by
  rw [Polynomial.X_pow_eq_monomial, p431_L, Polynomial.lsum_apply, Polynomial.sum_monomial_index]
  · simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, mul_one]
  · simp only [map_zero]

theorem p431_L_C_mul (r : ℚ) (p : Polynomial ℚ) : p431_L (Polynomial.C r * p) = r * p431_L p := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

theorem p431_L_nat_mul (n : ℕ) (p : Polynomial ℚ) :
    p431_L ((n : Polynomial ℚ) * p) = (n : ℚ) * p431_L p := by
  rw [← Polynomial.C_eq_natCast, p431_L_C_mul]

theorem p431_refl (m : ℕ) :
    (-1 : ℚ) ^ m * bernoulli m = bernoulli m + if m = 1 then 1 else 0 := by
  rcases Nat.even_or_odd m with h | h
  · have h1 : m ≠ 1 := by
      rintro rfl
      exact absurd h (by decide)
    rw [h.neg_one_pow, one_mul, if_neg h1, add_zero]
  · by_cases h1 : m = 1
    · subst h1
      rw [bernoulli_one, if_pos rfl]
      norm_num
    · have h2 : 1 < m := by
        rcases h with ⟨k, rfl⟩
        omega
      rw [bernoulli_eq_zero_of_odd h h2, if_neg h1, mul_zero, add_zero]

theorem p431_shift (m : ℕ) :
    p431_L ((Polynomial.X + 1) ^ m) = bernoulli m + if m = 1 then 1 else 0 := by
  rw [add_pow, map_sum]
  have h : ∀ k ∈ Finset.range (m + 1),
      p431_L (Polynomial.X ^ k * 1 ^ (m - k) * ((m.choose k : ℕ) : Polynomial ℚ)) =
        (m.choose k : ℚ) * bernoulli k := by
    intro k _
    rw [one_pow, mul_one, mul_comm, p431_L_nat_mul, p431_L_X_pow]
  rw [Finset.sum_congr rfl h, Finset.sum_range_succ, sum_bernoulli, Nat.choose_self, Nat.cast_one,
    one_mul, add_comm]

theorem p431_sigma_pow (m : ℕ) :
    p431_L ((-(Polynomial.X + 1)) ^ m) = bernoulli m := by
  have h : (-(Polynomial.X + 1 : Polynomial ℚ)) ^ m =
      Polynomial.C ((-1 : ℚ) ^ m) * (Polynomial.X + 1) ^ m := by
    rw [neg_pow, Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1]
  rw [h, p431_L_C_mul, p431_shift, ← p431_refl, ← mul_assoc, ← mul_pow]
  norm_num

theorem p431_T (p : Polynomial ℚ) :
    p431_L (p.comp (-(Polynomial.X + 1))) = p431_L p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.add_comp, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, p431_L_C_mul, p431_L_C_mul, p431_sigma_pow,
      p431_L_X_pow]

theorem p431_sym (g : Polynomial ℚ) (hg : g.comp (-(Polynomial.X + 1)) = g) :
    p431_L (Polynomial.derivative g) = 0 := by
  have h := Polynomial.derivative_comp g (-(Polynomial.X + 1))
  have hd : Polynomial.derivative (-(Polynomial.X + 1) : Polynomial ℚ) = -1 := by
    rw [Polynomial.derivative_neg, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_one, add_zero]
  rw [hg, hd, neg_one_mul] at h
  have h2 := p431_T (Polynomial.derivative g)
  have h3 : p431_L (Polynomial.derivative g) = -p431_L (Polynomial.derivative g) := by
    conv_lhs => rw [h, map_neg, h2]
  linarith

theorem p431_u_pow (k : ℕ) :
    ((Polynomial.X * (Polynomial.X + 1) : Polynomial ℚ) ^ k).comp (-(Polynomial.X + 1)) =
      (Polynomial.X * (Polynomial.X + 1)) ^ k := by
  have h : (Polynomial.X * (Polynomial.X + 1) : Polynomial ℚ).comp (-(Polynomial.X + 1)) =
      Polynomial.X * (Polynomial.X + 1) := by
    rw [Polynomial.mul_comp, Polynomial.X_comp, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.one_comp]
    ring
  rw [Polynomial.pow_comp, h]

theorem p431_term (r : ℚ) (n : ℕ) :
    p431_L (Polynomial.derivative (Polynomial.C r * Polynomial.X ^ (n + 1))) =
      r * ((n : ℚ) + 1) * bernoulli n := by
  rw [Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel, p431_L_C_mul, p431_L_X_pow,
    Nat.cast_add, Nat.cast_one]

theorem p431_M (a k : ℕ) :
    p431_L (Polynomial.derivative (Polynomial.X ^ (a + 1) * (Polynomial.X + 1) ^ k)) =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) * ((a : ℚ) + j + 1) * bernoulli (a + j) := by
  have key : (Polynomial.X ^ (a + 1) * (Polynomial.X + 1) ^ k : Polynomial ℚ) =
      ∑ j ∈ Finset.range (k + 1),
        Polynomial.C (k.choose j : ℚ) * Polynomial.X ^ (a + j + 1) := by
    rw [add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [one_pow, mul_one, Polynomial.C_eq_natCast]
    ring
  rw [key, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [p431_term, Nat.cast_add]

theorem p431_c_eq (k : ℕ) :
    (-1 : ℚ) ^ k * c k =
      p431_L (Polynomial.derivative (Polynomial.X * (Polynomial.X * (Polynomial.X + 1)) ^ k)) := by
  have h : (Polynomial.X * (Polynomial.X * (Polynomial.X + 1)) ^ k : Polynomial ℚ) =
      Polynomial.X ^ (k + 1) * (Polynomial.X + 1) ^ k := by
    rw [mul_pow]
    ring
  rw [h, p431_M, c, ← mul_assoc, ← mul_pow]
  norm_num

theorem p431_qrec {R : Type} [CommRing R] (u : R) (m : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m + 2), ((p.1.choose p.2 : ℕ) : R) * u ^ p.2 =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m + 1), ((p.1.choose p.2 : ℕ) : R) * u ^ p.2 +
        u * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, ((p.1.choose p.2 : ℕ) : R) * u ^ p.2 := by
  have h1 := Finset.Nat.sum_antidiagonal_succ (n := m + 1)
    (f := fun p : ℕ × ℕ => ((p.1.choose p.2 : ℕ) : R) * u ^ p.2)
  have h2 := Finset.Nat.sum_antidiagonal_succ' (n := m)
    (f := fun p : ℕ × ℕ => (((p.1 + 1).choose p.2 : ℕ) : R) * u ^ p.2)
  have h3 := Finset.Nat.sum_antidiagonal_succ' (n := m)
    (f := fun p : ℕ × ℕ => ((p.1.choose p.2 : ℕ) : R) * u ^ p.2)
  beta_reduce at h1 h2 h3
  rw [h1, h2, h3]
  simp only [Nat.choose_zero_succ, Nat.choose_zero_right, Nat.cast_zero, Nat.cast_one, zero_mul,
    pow_zero, mul_one, zero_add, Nat.choose_succ_succ, Nat.cast_add, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  have h4 : ∀ p : ℕ × ℕ, u * (((p.1.choose p.2 : ℕ) : R) * u ^ p.2) =
      ((p.1.choose p.2 : ℕ) : R) * u ^ (p.2 + 1) := by
    intro p
    ring
  simp only [h4]
  ring

theorem p431_Q {R : Type} [CommRing R] (x : R) (m : ℕ) :
    (2 * x + 1) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        ((p.1.choose p.2 : ℕ) : R) * (x * (x + 1)) ^ p.2 =
      (x + 1) ^ (m + 1) - (-x) ^ (m + 1) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [Nat.choose_self, Nat.cast_one, pow_zero, mul_one, zero_add, pow_one]
    ring
  | one =>
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [Nat.choose_zero_succ, Nat.choose_zero_right, Nat.cast_zero, Nat.cast_one, zero_mul,
      pow_zero, mul_one, zero_add]
    ring
  | more n ih0 ih1 =>
    rw [p431_qrec]
    linear_combination ih1 + (x * (x + 1)) * ih0

theorem p431_G (m : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, (p.1.choose p.2 : ℚ) * ((-1 : ℚ) ^ p.2 * c p.2) =
      ((m : ℚ) + 1) * (bernoulli m + if m = 1 then 1 else 0) := by
  have hQ := p431_Q (Polynomial.X : Polynomial ℚ) m
  have ha : p431_L (Polynomial.derivative (Polynomial.X *
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, ((p.1.choose p.2 : ℕ) : Polynomial ℚ) *
        (Polynomial.X * (Polynomial.X + 1)) ^ p.2)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (p.1.choose p.2 : ℚ) * ((-1 : ℚ) ^ p.2 * c p.2) := by
    rw [Finset.mul_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [p431_c_eq, mul_left_comm, Polynomial.derivative_natCast_mul, p431_L_nat_mul]
  have hb : p431_L (Polynomial.derivative
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, ((p.1.choose p.2 : ℕ) : Polynomial ℚ) *
        (Polynomial.X * (Polynomial.X + 1)) ^ p.2)) = 0 := by
    rw [map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro p _
    rw [Polynomial.derivative_natCast_mul, p431_L_nat_mul, p431_sym _ (p431_u_pow p.2), mul_zero]
  have hc : ((Polynomial.X + 1 : Polynomial ℚ) ^ (m + 1) - (-Polynomial.X) ^ (m + 1)) =
      Polynomial.X * (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        ((p.1.choose p.2 : ℕ) : Polynomial ℚ) * (Polynomial.X * (Polynomial.X + 1)) ^ p.2) +
      Polynomial.X * (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        ((p.1.choose p.2 : ℕ) : Polynomial ℚ) * (Polynomial.X * (Polynomial.X + 1)) ^ p.2) +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        ((p.1.choose p.2 : ℕ) : Polynomial ℚ) * (Polynomial.X * (Polynomial.X + 1)) ^ p.2 := by
    rw [← hQ]
    ring
  have hd : Polynomial.derivative
      ((Polynomial.X + 1 : Polynomial ℚ) ^ (m + 1) - (-Polynomial.X) ^ (m + 1)) =
      Polynomial.C ((m : ℚ) + 1) * (Polynomial.X + 1) ^ m +
        Polynomial.C (((m : ℚ) + 1) * (-1) ^ m) * Polynomial.X ^ m := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_pow,
      Polynomial.derivative_neg, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_one, Nat.add_sub_cancel, neg_pow, Polynomial.C_mul, Polynomial.C_pow,
      Polynomial.C_neg, Polynomial.C_1, Nat.cast_add, Nat.cast_one]
    ring
  have he := congrArg (fun f => p431_L (Polynomial.derivative f)) hc
  simp only [map_add] at he
  rw [hd, map_add, p431_L_C_mul, p431_L_C_mul, p431_shift, p431_L_X_pow, ha, hb, mul_assoc,
    p431_refl] at he
  linarith

theorem p431_bridge (g : ℕ → ℚ) (n m : ℕ) (h1 : n ≤ m) (h2 : m ≤ 2 * n + 1) :
    ∑ k ∈ Finset.range (n + 1), ((m - k).choose k : ℚ) * g k =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, (p.1.choose p.2 : ℚ) * g p.2 := by
  have hs := Finset.Nat.sum_antidiagonal_swap (n := m)
    (f := fun p : ℕ × ℕ => (p.1.choose p.2 : ℚ) * g p.2)
  simp only [Prod.fst_swap, Prod.snd_swap] at hs
  rw [← hs, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (j.choose i : ℚ) * g i) m]
  apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
  intro k _ hk
  rw [Finset.mem_range] at hk
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

theorem p431_split (f : ℕ → ℚ) (N : ℕ) :
    ∑ i ∈ Finset.range (2 * N + 1), f i =
      ∑ j ∈ Finset.range (N + 1), f (2 * j) + ∑ j ∈ Finset.range N, f (2 * j + 1) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one, Finset.sum_range_one, Finset.sum_range_zero, add_zero]
  | succ N ih =>
    have h : 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 := by ring
    have h2 : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun j => f (2 * j)) (N + 1),
      Finset.sum_range_succ (fun j => f (2 * j + 1)) N, h2]
    ring

theorem p431_row (N : ℕ) (i : Fin (N + 1)) :
    (Bm (N + 1)).mulVec (fun i : Fin (N + 1) => c i) i = (Pi.single 0 1 : Fin (N + 1) → ℚ) i := by
  have h0 : (Bm (N + 1)).mulVec (fun i : Fin (N + 1) => c i) i =
      ∑ k ∈ Finset.range (N + 1),
        (if k ≤ i.val then (-1 : ℚ) ^ k * ((2 * i.val + 1 - k).choose k : ℚ) else 0) * c k := by
    rw [Finset.sum_range]
    rfl
  have h1 : ∑ k ∈ Finset.range (N + 1),
        (if k ≤ i.val then (-1 : ℚ) ^ k * ((2 * i.val + 1 - k).choose k : ℚ) else 0) * c k =
      ∑ k ∈ Finset.range (i.val + 1),
        ((2 * i.val + 1 - k).choose k : ℚ) * ((-1 : ℚ) ^ k * c k) := by
    symm
    rw [← Finset.sum_subset (Finset.range_subset_range.2 (by omega : i.val + 1 ≤ N + 1))]
    · apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [if_pos (by omega)]
      ring
    · intro k _ hk
      rw [Finset.mem_range] at hk
      rw [if_neg (by omega), zero_mul]
  rw [h0, h1, p431_bridge (fun k => (-1 : ℚ) ^ k * c k) i.val (2 * i.val + 1) (by omega) (by omega),
    p431_G, Pi.single_apply]
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    have h4 : 2 * 0 + 1 = 1 := rfl
    rw [if_pos hi0, hi, h4, if_pos rfl, bernoulli_one]
    norm_num
  · have hi2 : i ≠ 0 := fun h => hi (by rw [h]; rfl)
    have h3 : Odd (2 * i.val + 1) := ⟨i.val, rfl⟩
    rw [if_neg hi2, if_neg (by omega), bernoulli_eq_zero_of_odd h3 (by omega)]
    ring

theorem p431_even (n : ℕ) :
    c (2 * n + 2) = -∑ j ∈ Finset.range (n + 1),
      ((2 * n + 2).choose (2 * j + 1) : ℚ) * (2 * n + 2 * j + 5) * bernoulli (2 * n + 2 * j + 4) := by
  have h1 := p431_c_eq (2 * n + 2)
  have hev : Even (2 * n + 2) := ⟨n + 1, by ring⟩
  rw [hev.neg_one_pow, one_mul] at h1
  have h2 := p431_sym _ (p431_u_pow (2 * n + 2 + 1))
  have h3 : ((Polynomial.X * (Polynomial.X + 1) : Polynomial ℚ) ^ (2 * n + 2 + 1)) =
      Polynomial.X * (Polynomial.X * (Polynomial.X + 1)) ^ (2 * n + 2) +
        Polynomial.X ^ (2 * n + 2 + 1 + 1) * (Polynomial.X + 1) ^ (2 * n + 2) := by
    rw [mul_pow, mul_pow]
    ring
  rw [h3, map_add, map_add, ← h1, p431_M] at h2
  have h4 : 2 * n + 2 + 1 = 2 * (n + 1) + 1 := by ring
  rw [h4, p431_split] at h2
  have h5 : ∑ j ∈ Finset.range (n + 1 + 1), ((2 * n + 2).choose (2 * j) : ℚ) *
      (((2 * (n + 1) + 1 : ℕ) : ℚ) + ((2 * j : ℕ) : ℚ) + 1) * bernoulli (2 * (n + 1) + 1 + 2 * j) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have ho : Odd (2 * (n + 1) + 1 + 2 * j) := ⟨n + 1 + j, by ring⟩
    rw [bernoulli_eq_zero_of_odd ho (by omega), mul_zero]
  rw [h5, zero_add] at h2
  have h6 : ∑ j ∈ Finset.range (n + 1), ((2 * n + 2).choose (2 * j + 1) : ℚ) *
      (((2 * (n + 1) + 1 : ℕ) : ℚ) + ((2 * j + 1 : ℕ) : ℚ) + 1) *
        bernoulli (2 * (n + 1) + 1 + (2 * j + 1)) =
      ∑ j ∈ Finset.range (n + 1), ((2 * n + 2).choose (2 * j + 1) : ℚ) * (2 * n + 2 * j + 5) *
        bernoulli (2 * n + 2 * j + 4) := by
    apply Finset.sum_congr rfl
    intro j _
    have h7 : 2 * (n + 1) + 1 + (2 * j + 1) = 2 * n + 2 * j + 4 := by ring
    rw [h7]
    push_cast
    ring
  rw [h6] at h2
  linarith

theorem p431_gf (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1), (-1 : ℚ) ^ n * ((2 * m - n).choose n : ℚ) * c n =
      (2 * m + 1) * bernoulli (2 * m) := by
  have h : ∑ n ∈ Finset.range (m + 1), (-1 : ℚ) ^ n * ((2 * m - n).choose n : ℚ) * c n =
      ∑ n ∈ Finset.range (m + 1), ((2 * m - n).choose n : ℚ) * ((-1 : ℚ) ^ n * c n) := by
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [h, p431_bridge (fun k => (-1 : ℚ) ^ k * c k) m (2 * m) (by omega) (by omega), p431_G,
    if_neg (by omega)]
  push_cast
  ring

theorem p431_old1 :
    (Am 7).mulVec ![(1 : ℚ), 1, 2, 8, 56, 608, 9440] = Pi.single 0 1 := by
  decide +kernel

theorem p431_old2 :
    (Bm 8).mulVec ![(1 : ℚ), 1/2, 1/3, 1/3, 8/15, 4/3, 512/105, 368/15] = Pi.single 0 1 := by
  decide +kernel

theorem p431_old3 :
    (∀ i : Fin 8, (![(1 : ℚ), 1/2, 1/3, 1/3, 8/15, 4/3, 512/105, 368/15] i) * (((i : ℕ) + 1).factorial : ℚ)
      = ![(1 : ℚ), 1, 2, 8, 64, 960, 24576, 989184] i) := by
  decide +kernel

end Mo49878Corrected

open OMA.S_mo_49878 Mo49878Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_49878.main := by
  exact ⟨p431_old1, p431_old2, p431_old3, fun N => funext (p431_row N), p431_even, p431_gf⟩
