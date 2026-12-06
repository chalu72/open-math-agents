import OMAStatements.S_mo_275365

import Mathlib

/-!
# MathOverflow 275365: the Abel-type identity with the factor C(n-1, k)

Both sides reduce to the xy-coefficient of a Hurwitz-type generalisation of Abel's identity, proved by induction on the
number of variables (equal derivatives, and equal values at one point via a vanishing finite difference).
-/

namespace MO275365Corrected
open OMA.S_mo_275365

theorem p17_V1 (m d : ℕ) (x : ℚ) (h : d < m) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℚ) ^ j * (m.choose j : ℚ) * (x + j) ^ d = 0 := by
  have h0 := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℚ) h) x
  rw [fwdDiff_iter_eq_sum_shift] at h0
  simp only [Pi.zero_apply] at h0
  have h1 : ∑ j ∈ Finset.range (m + 1), (-1 : ℚ) ^ j * (m.choose j : ℚ) * (x + j) ^ d
      = (-1 : ℚ) ^ m * ∑ k ∈ Finset.range (m + 1),
          ((-1 : ℤ) ^ (m - k) * (m.choose k : ℤ)) • (x + k • (1 : ℚ)) ^ d := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj'
    simp only [Nat.add_sub_cancel_left, zsmul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [pow_add]
    have ht : ((-1 : ℚ) ^ e * (-1 : ℚ) ^ e) = 1 := by rw [← mul_pow]; simp
    linear_combination (-(-1 : ℚ) ^ j * ((j + e).choose j : ℚ) * (x + j) ^ d) * ht
  rw [h1, h0, mul_zero]

theorem p17_V2 (m d : ℕ) (x : ℚ) (h : d < m) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℚ) ^ j * (m.choose j : ℚ) * (x - j) ^ d = 0 := by
  have h0 := p17_V1 m d (-x) h
  have h1 : ∑ j ∈ Finset.range (m + 1), (-1 : ℚ) ^ j * (m.choose j : ℚ) * (x - j) ^ d
      = (-1 : ℚ) ^ d * ∑ j ∈ Finset.range (m + 1),
          (-1 : ℚ) ^ j * (m.choose j : ℚ) * (-x + j) ^ d := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have ht : (x - j) ^ d = (-1 : ℚ) ^ d * (-x + j) ^ d := by
      rw [← mul_pow]; congr 1; ring
    rw [ht]; ring
  rw [h1, h0, mul_zero]

theorem p17_swap3 (s t u : Finset ℕ) (F : ℕ → ℕ → ℕ → ℚ) :
    ∑ b ∈ s, ∑ b' ∈ t, ∑ i ∈ u, F b b' i = ∑ i ∈ u, ∑ b ∈ s, ∑ b' ∈ t, F b b' i := by
  calc ∑ b ∈ s, ∑ b' ∈ t, ∑ i ∈ u, F b b' i
      = ∑ b ∈ s, ∑ i ∈ u, ∑ b' ∈ t, F b b' i :=
        Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
    _ = ∑ i ∈ u, ∑ b ∈ s, ∑ b' ∈ t, F b b' i := Finset.sum_comm

theorem p17_Z (l l' d : ℕ) (x : ℚ) (h : d < l + l') :
    ∑ b ∈ Finset.range (l + 1), ∑ b' ∈ Finset.range (l' + 1),
      (-1 : ℚ) ^ b * (l.choose b : ℚ) * ((-1 : ℚ) ^ b' * (l'.choose b' : ℚ)) *
        ((x - b') + b) ^ d = 0 := by
  have h1 : ∀ b ∈ Finset.range (l + 1), ∀ b' ∈ Finset.range (l' + 1),
      (-1 : ℚ) ^ b * (l.choose b : ℚ) * ((-1 : ℚ) ^ b' * (l'.choose b' : ℚ)) *
        ((x - b') + b) ^ d
      = ∑ i ∈ Finset.range (d + 1), (d.choose i : ℚ) *
          (((-1 : ℚ) ^ b * (l.choose b : ℚ) * ((0 : ℚ) + b) ^ (d - i)) *
            ((-1 : ℚ) ^ b' * (l'.choose b' : ℚ) * (x - b') ^ i)) := by
    intro b _ b' _
    rw [add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [Finset.sum_congr rfl (fun b hb => Finset.sum_congr rfl (fun b' hb' => h1 b hb b' hb'))]
  rw [p17_swap3]
  apply Finset.sum_eq_zero
  intro i hi0
  have hi1 := Finset.mem_range.mp hi0
  have h2 : ∑ b ∈ Finset.range (l + 1), ∑ b' ∈ Finset.range (l' + 1), (d.choose i : ℚ) *
          (((-1 : ℚ) ^ b * (l.choose b : ℚ) * ((0 : ℚ) + b) ^ (d - i)) *
            ((-1 : ℚ) ^ b' * (l'.choose b' : ℚ) * (x - b') ^ i))
      = (d.choose i : ℚ) *
        ((∑ b ∈ Finset.range (l + 1), (-1 : ℚ) ^ b * (l.choose b : ℚ) * ((0 : ℚ) + b) ^ (d - i)) *
          (∑ b' ∈ Finset.range (l' + 1), (-1 : ℚ) ^ b' * (l'.choose b' : ℚ) * (x - b') ^ i)) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
  rw [h2]
  by_cases hi : i < l'
  · rw [p17_V2 l' i x hi, mul_zero, mul_zero]
  · rw [p17_V1 l (d - i) 0 (by omega), zero_mul, mul_zero]

def p17W (a a' : ℕ) : ℚ := if a + a' = 0 then 0 else ((a' : ℚ) - a) ^ (a + a' - 1)

noncomputable def p17P (l l' : ℕ) (c : ℚ) : Polynomial ℚ :=
  ∑ b ∈ Finset.range (l + 1), ∑ b' ∈ Finset.range (l' + 1),
    Polynomial.C ((l.choose b : ℚ) * (l'.choose b' : ℚ) * p17W (l - b) (l' - b')) *
      (Polynomial.X + Polynomial.C (c + (b' : ℚ) - (b : ℚ))) ^ (b + b')

theorem p17_term (l l' b b' : ℕ) (c : ℚ) (hb : b ≤ l) (hb' : b' ≤ l') (hn : 2 ≤ l + l') :
    p17W (l - b) (l' - b') * (-(c + (l' : ℚ) - (l : ℚ)) + (c + (b' : ℚ) - (b : ℚ))) ^ (b + b')
      = (-1 : ℚ) ^ b * (-1 : ℚ) ^ b' *
        ((((l' : ℚ) - (l : ℚ)) - b') + b) ^ (l + l' - 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le hb'
  simp only [Nat.add_sub_cancel_left]
  unfold p17W
  split_ifs with h0
  · have ha : a = 0 := by omega
    have ha' : a' = 0 := by omega
    subst ha; subst ha'
    have hz : ((((b' + 0 : ℕ) : ℚ) - ((b + 0 : ℕ) : ℚ)) - b') + b = 0 := by push_cast; ring
    rw [hz, zero_pow (by omega), zero_mul, mul_zero]
  · have e : b + a + (b' + a') - 1 = (a + a' - 1) + (b + b') := by omega
    have e1 : (-(c + ((b' + a' : ℕ) : ℚ) - ((b + a : ℕ) : ℚ)) + (c + (b' : ℚ) - (b : ℚ)))
        = (-1) * ((a' : ℚ) - a) := by push_cast; ring
    have e2 : ((((b' + a' : ℕ) : ℚ) - ((b + a : ℕ) : ℚ)) - b') + b = (a' : ℚ) - a := by
      push_cast; ring
    rw [e, e1, e2, mul_pow, pow_add, pow_add]
    ring

theorem p17_eval (l l' : ℕ) (c : ℚ) (hn : 2 ≤ l + l') :
    Polynomial.eval (-(c + (l' : ℚ) - (l : ℚ))) (p17P l l' c) = 0 := by
  rw [← p17_Z l l' (l + l' - 1) ((l' : ℚ) - (l : ℚ)) (by omega)]
  unfold p17P
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro b' hb'
  rw [mul_assoc, p17_term l l' b b' c (by have := Finset.mem_range.mp hb; omega)
    (by have := Finset.mem_range.mp hb'; omega) hn]
  ring

theorem p17_poly_eq (p q : Polynomial ℚ) (r : ℚ)
    (hd : Polynomial.derivative p = Polynomial.derivative q)
    (he : Polynomial.eval r p = Polynomial.eval r q) : p = q := by
  have h1 : Polynomial.derivative (p - q) = 0 := by
    rw [Polynomial.derivative_sub, hd, sub_self]
  have h2 := Polynomial.derivative_eq_zero.mp h1
  have h3 := Polynomial.eq_C_of_natDegree_eq_zero h2
  have h4 : Polynomial.eval r (p - q) = 0 := by rw [Polynomial.eval_sub, he, sub_self]
  rw [h3, Polynomial.eval_C] at h4
  rw [h4, Polynomial.C_0] at h3
  exact sub_eq_zero.mp h3

noncomputable def p17A (l l' : ℕ) (c : ℚ) : Polynomial ℚ :=
  ∑ b ∈ Finset.range (l + 1), ∑ b' ∈ Finset.range (l' + 1),
    Polynomial.C ((l.choose b : ℚ) * (l'.choose b' : ℚ) * p17W (l - b) (l' - b')) *
      (Polynomial.C (b : ℚ) *
        (Polynomial.X + Polynomial.C (c + (b' : ℚ) - (b : ℚ))) ^ (b + b' - 1))

noncomputable def p17B (l l' : ℕ) (c : ℚ) : Polynomial ℚ :=
  ∑ b ∈ Finset.range (l + 1), ∑ b' ∈ Finset.range (l' + 1),
    Polynomial.C ((l.choose b : ℚ) * (l'.choose b' : ℚ) * p17W (l - b) (l' - b')) *
      (Polynomial.C (b' : ℚ) *
        (Polynomial.X + Polynomial.C (c + (b' : ℚ) - (b : ℚ))) ^ (b + b' - 1))

theorem p17_deriv (l l' : ℕ) (c : ℚ) :
    Polynomial.derivative (p17P l l' c) = p17A l l' c + p17B l l' c := by
  unfold p17P p17A p17B
  simp only [Polynomial.derivative_sum, Polynomial.derivative_C_mul,
    Polynomial.derivative_X_add_C_pow]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b' _
  rw [Nat.cast_add, Polynomial.C_add]
  ring

theorem p17_Aterm (l l' b b' : ℕ) (c : ℚ) :
    Polynomial.C (((l + 1).choose (b + 1) : ℚ) * (l'.choose b' : ℚ) *
        p17W (l + 1 - (b + 1)) (l' - b')) *
      (Polynomial.C ((b + 1 : ℕ) : ℚ) *
        (Polynomial.X + Polynomial.C (c + (b' : ℚ) - ((b + 1 : ℕ) : ℚ))) ^ (b + 1 + b' - 1))
    = Polynomial.C ((l : ℚ) + 1) *
      (Polynomial.C ((l.choose b : ℚ) * (l'.choose b' : ℚ) * p17W (l - b) (l' - b')) *
        (Polynomial.X + Polynomial.C (c - 1 + (b' : ℚ) - (b : ℚ))) ^ (b + b')) := by
  have h1 : l + 1 - (b + 1) = l - b := by omega
  have h2 : b + 1 + b' - 1 = b + b' := by omega
  have h3 : (((l + 1).choose (b + 1) : ℕ) : ℚ) * ((b : ℚ) + 1)
      = ((l : ℚ) + 1) * (l.choose b : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq l b)
    push_cast at h
    linarith
  have h4 : c + (b' : ℚ) - ((b + 1 : ℕ) : ℚ) = c - 1 + (b' : ℚ) - (b : ℚ) := by
    push_cast; ring
  rw [h1, h2, h4, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
  have h5 : ((l + 1).choose (b + 1) : ℚ) * (l'.choose b' : ℚ) * p17W (l - b) (l' - b') *
        ((b + 1 : ℕ) : ℚ)
      = ((l : ℚ) + 1) * ((l.choose b : ℚ) * (l'.choose b' : ℚ) * p17W (l - b) (l' - b')) := by
    push_cast
    linear_combination ((l'.choose b' : ℚ) * p17W (l - b) (l' - b')) * h3
  rw [h5]

theorem p17_Bterm (l l' b b' : ℕ) (c : ℚ) :
    Polynomial.C ((l.choose b : ℚ) * ((l' + 1).choose (b' + 1) : ℚ) *
        p17W (l - b) (l' + 1 - (b' + 1))) *
      (Polynomial.C ((b' + 1 : ℕ) : ℚ) *
        (Polynomial.X + Polynomial.C (c + ((b' + 1 : ℕ) : ℚ) - (b : ℚ))) ^ (b + (b' + 1) - 1))
    = Polynomial.C ((l' : ℚ) + 1) *
      (Polynomial.C ((l.choose b : ℚ) * (l'.choose b' : ℚ) * p17W (l - b) (l' - b')) *
        (Polynomial.X + Polynomial.C (c + 1 + (b' : ℚ) - (b : ℚ))) ^ (b + b')) := by
  have h1 : l' + 1 - (b' + 1) = l' - b' := by omega
  have h2 : b + (b' + 1) - 1 = b + b' := by omega
  have h3 : (((l' + 1).choose (b' + 1) : ℕ) : ℚ) * ((b' : ℚ) + 1)
      = ((l' : ℚ) + 1) * (l'.choose b' : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq l' b')
    push_cast at h
    linarith
  have h4 : c + ((b' + 1 : ℕ) : ℚ) - (b : ℚ) = c + 1 + (b' : ℚ) - (b : ℚ) := by
    push_cast; ring
  rw [h1, h2, h4, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
  have h5 : (l.choose b : ℚ) * ((l' + 1).choose (b' + 1) : ℚ) * p17W (l - b) (l' - b') *
        ((b' + 1 : ℕ) : ℚ)
      = ((l' : ℚ) + 1) * ((l.choose b : ℚ) * (l'.choose b' : ℚ) * p17W (l - b) (l' - b')) := by
    push_cast
    linear_combination ((l.choose b : ℚ) * p17W (l - b) (l' - b')) * h3
  rw [h5]

theorem p17_key (x y z : Polynomial ℚ) (h1 : y = 0) (h2 : x = z) : x + y = z := by
  rw [h1, h2, add_zero]

theorem p17_Astep (l l' : ℕ) (c : ℚ) :
    p17A (l + 1) l' c = Polynomial.C ((l : ℚ) + 1) * p17P l l' (c - 1) := by
  unfold p17A p17P
  rw [Finset.sum_range_succ', Finset.mul_sum]
  apply p17_key
  · apply Finset.sum_eq_zero
    intro b' _
    simp
  · apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b' _
    exact p17_Aterm l l' b b' c

theorem p17_Bstep (l l' : ℕ) (c : ℚ) :
    p17B l (l' + 1) c = Polynomial.C ((l' : ℚ) + 1) * p17P l l' (c + 1) := by
  unfold p17B p17P
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_range_succ', Finset.mul_sum]
  apply p17_key
  · simp
  · apply Finset.sum_congr rfl
    intro b' _
    exact p17_Bterm l l' b b' c

theorem p17_hA (n : ℕ)
    (ih : ∀ l l' : ℕ, ∀ c : ℚ, l + l' = n → p17P l l' c = Polynomial.C (n : ℚ) *
      (Polynomial.X + Polynomial.C (c + (l' : ℚ) - (l : ℚ))) ^ (n - 1))
    (l l' : ℕ) (c : ℚ) (h : l + l' = n + 1) :
    p17A l l' c = Polynomial.C (l : ℚ) * (Polynomial.C (n : ℚ) *
      (Polynomial.X + Polynomial.C (c + (l' : ℚ) - (l : ℚ))) ^ (n - 1)) := by
  cases l with
  | zero => simp [p17A]
  | succ l0 =>
    rw [p17_Astep, ih l0 l' (c - 1) (by omega)]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show c - 1 + (l' : ℚ) - (l0 : ℚ) = c + (l' : ℚ) - ((l0 : ℚ) + 1) by ring]

theorem p17_hB (n : ℕ)
    (ih : ∀ l l' : ℕ, ∀ c : ℚ, l + l' = n → p17P l l' c = Polynomial.C (n : ℚ) *
      (Polynomial.X + Polynomial.C (c + (l' : ℚ) - (l : ℚ))) ^ (n - 1))
    (l l' : ℕ) (c : ℚ) (h : l + l' = n + 1) :
    p17B l l' c = Polynomial.C (l' : ℚ) * (Polynomial.C (n : ℚ) *
      (Polynomial.X + Polynomial.C (c + (l' : ℚ) - (l : ℚ))) ^ (n - 1)) := by
  cases l' with
  | zero => simp [p17B]
  | succ l0 =>
    rw [p17_Bstep, ih l l0 (c + 1) (by omega)]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show c + 1 + (l0 : ℚ) - (l : ℚ) = c + ((l0 : ℚ) + 1) - (l : ℚ) by ring]

theorem p17_I1 : ∀ n l l' : ℕ, ∀ c : ℚ, l + l' = n →
    p17P l l' c = Polynomial.C (n : ℚ) *
      (Polynomial.X + Polynomial.C (c + (l' : ℚ) - (l : ℚ))) ^ (n - 1) := by
  intro n
  induction n with
  | zero =>
    intro l l' c h
    have h1 : l = 0 := by omega
    have h2 : l' = 0 := by omega
    subst h1; subst h2
    simp [p17P, p17W]
  | succ n ih =>
    intro l l' c h
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have h1 : (l = 1 ∧ l' = 0) ∨ (l = 0 ∧ l' = 1) := by omega
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [p17P, p17W, Finset.sum_range_succ]
    · apply p17_poly_eq _ _ (-(c + (l' : ℚ) - (l : ℚ)))
      · rw [p17_deriv, p17_hA n ih l l' c h, p17_hB n ih l l' c h, Polynomial.derivative_C_mul,
          Polynomial.derivative_X_add_C_pow]
        simp only [Nat.add_sub_cancel]
        have h1 : Polynomial.C (l : ℚ) + Polynomial.C (l' : ℚ)
            = Polynomial.C (((n + 1 : ℕ)) : ℚ) := by
          rw [← Polynomial.C_add, ← h]
          push_cast
          rfl
        rw [← h1]
        ring
      · rw [p17_eval l l' c (by omega)]
        simp only [Nat.add_sub_cancel, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
        rw [neg_add_cancel, zero_pow (by omega), mul_zero]

def p17F (l l' b b' : ℕ) : ℚ :=
  (l.choose b : ℚ) * (l'.choose b' : ℚ) * p17W (l - b) (l' - b') *
    (((b + b' : ℕ) : ℚ) * p17W b b')

theorem p17_T (l l' : ℕ) :
    ∑ b ∈ Finset.range (l + 1), ∑ b' ∈ Finset.range (l' + 1), p17F l l' b b'
      = ((l + l' : ℕ) : ℚ) *
        (((l + l' - 1 : ℕ) : ℚ) * ((l' : ℚ) - l) ^ (l + l' - 1 - 1)) := by
  have h := congrArg (fun p => Polynomial.eval 0 (Polynomial.derivative p))
    (p17_I1 (l + l') l l' 0 rfl)
  simp only [p17P, Polynomial.derivative_sum, Polynomial.derivative_C_mul,
    Polynomial.derivative_X_add_C_pow, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    zero_add] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro b' _
  have hw : ((b + b' : ℕ) : ℚ) * p17W b b'
      = ((b + b' : ℕ) : ℚ) * ((b' : ℚ) - b) ^ (b + b' - 1) := by
    unfold p17W
    split_ifs with h0
    · rw [h0]; simp
    · rfl
  unfold p17F
  rw [hw]

theorem p17_refl (l l' : ℕ) (F : ℕ → ℕ → ℚ) :
    ∑ b ∈ Finset.range (l + 1), ∑ b' ∈ Finset.range (l' + 1), F (l - b) (l' - b')
      = ∑ b ∈ Finset.range (l + 1), ∑ b' ∈ Finset.range (l' + 1), F b b' := by
  calc ∑ b ∈ Finset.range (l + 1), ∑ b' ∈ Finset.range (l' + 1), F (l - b) (l' - b')
      = ∑ b ∈ Finset.range (l + 1), ∑ b' ∈ Finset.range (l' + 1), F (l - b) b' :=
        Finset.sum_congr rfl (fun b _ => by
          have h := Finset.sum_range_reflect (fun b' => F (l - b) b') (l' + 1)
          simpa using h)
    _ = ∑ b ∈ Finset.range (l + 1), ∑ b' ∈ Finset.range (l' + 1), F b b' := by
        have h := Finset.sum_range_reflect
          (fun b => ∑ b' ∈ Finset.range (l' + 1), F b b') (l + 1)
        simpa using h

theorem p17_S (l l' : ℕ) (hn : 1 ≤ l + l') :
    ∑ b ∈ Finset.range (l + 1), ∑ b' ∈ Finset.range (l' + 1),
      (l.choose b : ℚ) * (l'.choose b' : ℚ) * p17W (l - b) (l' - b') * p17W b b'
      = 2 * (((l + l' - 1 : ℕ) : ℚ) * ((l' : ℚ) - l) ^ (l + l' - 1 - 1)) := by
  have hR := p17_refl l l' (p17F l l')
  have hT := p17_T l l'
  have key : ((l + l' : ℕ) : ℚ) * ∑ b ∈ Finset.range (l + 1), ∑ b' ∈ Finset.range (l' + 1),
      (l.choose b : ℚ) * (l'.choose b' : ℚ) * p17W (l - b) (l' - b') * p17W b b'
      = ∑ b ∈ Finset.range (l + 1), ∑ b' ∈ Finset.range (l' + 1), p17F l l' b b'
        + ∑ b ∈ Finset.range (l + 1), ∑ b' ∈ Finset.range (l' + 1),
            p17F l l' (l - b) (l' - b') := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b' hb'
    have hb1 : b ≤ l := by have := Finset.mem_range.mp hb; omega
    have hb2 : b' ≤ l' := by have := Finset.mem_range.mp hb'; omega
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hb1
    obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le hb2
    unfold p17F
    simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel]
    rw [← Nat.choose_symm_add (a := b) (b := a), ← Nat.choose_symm_add (a := b') (b := a')]
    push_cast
    ring
  rw [hR, hT] at key
  have hne : ((l + l' : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_left_cancel₀ hne
  rw [key]
  ring

def p17G (k a : ℕ) : ℚ :=
  ((k : ℚ) + 1 - 2 * a) ^ k * ((k + 1).choose a : ℚ) / ((k : ℚ) + 1)

theorem p17_W00 : p17W 0 0 = 0 := by simp [p17W]

theorem p17_Gzero (k a : ℕ) (h : k + 1 < a) : p17G k a = 0 := by
  unfold p17G
  rw [Nat.choose_eq_zero_of_lt h]
  simp

theorem p17_gterm (a j b b' k m : ℕ) (hK : a + j = k + 1) (hM : b + b' = m + 1) :
    ((k + m).choose k : ℚ) * p17G k a * p17G m b * (((k + m : ℕ) : ℚ) + 2) *
        (((k + m : ℕ) : ℚ) + 1)
      = ((a + b + (j + b')).choose (a + b) : ℚ) *
        (((a + b).choose a : ℚ) * ((j + b').choose j : ℚ) * p17W b b' * p17W a j) := by
  have hKq : (j : ℚ) - a = (k : ℚ) + 1 - 2 * a := by
    have h := congrArg (Nat.cast : ℕ → ℚ) hK
    push_cast at h
    linarith
  have hMq : (b' : ℚ) - b = (m : ℚ) + 1 - 2 * b := by
    have h := congrArg (Nat.cast : ℕ → ℚ) hM
    push_cast at h
    linarith
  have f1 : ((Nat.factorial (a + j) : ℕ) : ℚ) = ((k : ℚ) + 1) * (Nat.factorial k : ℚ) := by
    rw [hK, Nat.factorial_succ]; push_cast; ring
  have f2 : ((Nat.factorial (b + b') : ℕ) : ℚ) = ((m : ℚ) + 1) * (Nat.factorial m : ℚ) := by
    rw [hM, Nat.factorial_succ]; push_cast; ring
  have f3 : ((Nat.factorial (a + b + (j + b')) : ℕ) : ℚ)
      = (((k + m : ℕ) : ℚ) + 2) * (((k + m : ℕ) : ℚ) + 1) * (Nat.factorial (k + m) : ℚ) := by
    rw [show a + b + (j + b') = (k + m) + 1 + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast; ring
  unfold p17G p17W
  rw [if_neg (by omega), if_neg (by omega), show a + j - 1 = k by omega,
    show b + b' - 1 = m by omega, ← hKq, ← hMq, ← hK, ← hM]
  rw [Nat.cast_add_choose ℚ (a := k) (b := m), Nat.cast_add_choose ℚ (a := a) (b := j),
    Nat.cast_add_choose ℚ (a := b) (b := b'), Nat.cast_add_choose ℚ (a := a + b) (b := j + b'),
    Nat.cast_add_choose ℚ (a := a) (b := b), Nat.cast_add_choose ℚ (a := j) (b := b'),
    f1, f2, f3]
  have n1 : ((Nat.factorial k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have n2 : ((Nat.factorial m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have n3 : ((Nat.factorial a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have n4 : ((Nat.factorial j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have n5 : ((Nat.factorial b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  have n6 : ((Nat.factorial b' : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b')
  have n7 : ((Nat.factorial (a + b) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have n8 : ((Nat.factorial (j + b') : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have n9 : ((Nat.factorial (k + m) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have n10 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have n11 : ((m : ℚ) + 1) ≠ 0 := by positivity
  field_simp

theorem p17_G0 (k : ℕ) : ((k : ℚ) + 1) ^ ((k : ℤ) - 1) = p17G k 0 := by
  unfold p17G
  have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
  rw [zpow_sub_one₀ hk, zpow_natCast]
  simp [div_eq_mul_inv]

theorem p17_Ga (k a : ℕ) (ha : 1 ≤ a) :
    ((k : ℚ) - 2 * a + 1) ^ k * (k.choose (a - 1) : ℚ) * (1 / (a : ℚ)) = p17G k a := by
  obtain ⟨a0, rfl⟩ := Nat.exists_eq_add_of_le' ha
  unfold p17G
  simp only [Nat.add_sub_cancel]
  have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq k a0)
  push_cast at h
  have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((a0 : ℚ) + 1) ≠ 0 := by positivity
  have h3 : (k.choose a0 : ℚ) / ((a0 : ℚ) + 1) = ((k + 1).choose (a0 + 1) : ℚ) / ((k : ℚ) + 1) := by
    rw [div_eq_div_iff h2 h1]; linarith
  push_cast
  rw [show (k : ℚ) - 2 * ((a0 : ℚ) + 1) + 1 = (k : ℚ) + 1 - 2 * ((a0 : ℚ) + 1) by ring,
    mul_assoc, mul_one_div, h3, mul_div_assoc]

theorem p17_split (ℓ0 : ℕ) (f : ℕ → ℚ) :
    ∑ a ∈ Finset.range (ℓ0 + 1 + 1), f a = f 0 + ∑ a ∈ Finset.Icc 1 ℓ0, f a + f (ℓ0 + 1) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ', ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  have e : ∑ k ∈ Finset.range ℓ0, f (1 + k) = ∑ k ∈ Finset.range ℓ0, f (k + 1) :=
    Finset.sum_congr rfl (fun a _ => by rw [add_comm])
  rw [e]
  ring

theorem p17_bracket (k m ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (((k : ℚ) + 1) ^ ((k : ℤ) - 1) * ((m : ℚ) - 2 * ℓ + 1) ^ m * (m.choose (ℓ - 1) : ℚ) +
      (ℓ : ℚ) * ∑ a ∈ Finset.Icc 1 (ℓ - 1),
        ((k : ℚ) - 2 * a + 1) ^ k * (k.choose (a - 1) : ℚ) * (1 / (a : ℚ)) *
          (((m : ℚ) - 2 * ((ℓ - a : ℕ) : ℚ) + 1) ^ m *
            (m.choose (ℓ - a - 1) : ℚ) * (1 / ((ℓ - a : ℕ) : ℚ))) +
      (((m : ℚ) + 1) ^ ((m : ℤ) - 1) * ((k : ℚ) - 2 * ℓ + 1) ^ k * (k.choose (ℓ - 1) : ℚ)))
    = (ℓ : ℚ) * ∑ a ∈ Finset.range (ℓ + 1), p17G k a * p17G m (ℓ - a) := by
  have hℓq : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have e1 : ((k : ℚ) + 1) ^ ((k : ℤ) - 1) * ((m : ℚ) - 2 * ℓ + 1) ^ m * (m.choose (ℓ - 1) : ℚ)
      = (ℓ : ℚ) * (p17G k 0 * p17G m ℓ) := by
    rw [p17_G0, ← p17_Ga m ℓ hℓ]; field_simp
  have e3 : ((m : ℚ) + 1) ^ ((m : ℤ) - 1) * ((k : ℚ) - 2 * ℓ + 1) ^ k * (k.choose (ℓ - 1) : ℚ)
      = (ℓ : ℚ) * (p17G k ℓ * p17G m 0) := by
    rw [p17_G0, ← p17_Ga k ℓ hℓ]; field_simp
  have e2 : ∑ a ∈ Finset.Icc 1 (ℓ - 1),
        ((k : ℚ) - 2 * a + 1) ^ k * (k.choose (a - 1) : ℚ) * (1 / (a : ℚ)) *
          (((m : ℚ) - 2 * ((ℓ - a : ℕ) : ℚ) + 1) ^ m *
            (m.choose (ℓ - a - 1) : ℚ) * (1 / ((ℓ - a : ℕ) : ℚ)))
      = ∑ a ∈ Finset.Icc 1 (ℓ - 1), p17G k a * p17G m (ℓ - a) := by
    apply Finset.sum_congr rfl
    intro a ha
    have ha' := Finset.mem_Icc.mp ha
    rw [p17_Ga k a ha'.1, p17_Ga m (ℓ - a) (by omega)]
  rw [e1, e2, e3]
  obtain ⟨ℓ0, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [p17_split ℓ0 (fun a => p17G k a * p17G m (ℓ0 + 1 - a))]
  simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.sub_self]
  ring

theorem p17_inner (N ℓ l' a : ℕ) (h : ℓ + l' = N + 2) (ha : a ≤ ℓ) :
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℚ) * (p17G k a * p17G (N - k) (ℓ - a)) *
        (((N : ℚ) + 2) * ((N : ℚ) + 1))
      = ∑ j ∈ Finset.range (l' + 1), ((ℓ + l').choose ℓ : ℚ) *
          ((ℓ.choose a : ℚ) * (l'.choose j : ℚ) * p17W (ℓ - a) (l' - j) * p17W a j) := by
  have hL : ∀ k ∈ Finset.range (N + 1),
      (N.choose k : ℚ) * (p17G k a * p17G (N - k) (ℓ - a)) * (((N : ℚ) + 2) * ((N : ℚ) + 1)) ≠ 0
        → (a ≤ k + 1 ∧ k + 1 ≤ a + l') := by
    intro k hk hne
    have hk' := Finset.mem_range.mp hk
    by_contra hc
    apply hne
    by_cases h1 : k + 1 < a
    · rw [p17_Gzero k a h1]; ring
    · rw [p17_Gzero (N - k) (ℓ - a) (by omega)]; ring
  have hR : ∀ j ∈ Finset.range (l' + 1),
      ((ℓ + l').choose ℓ : ℚ) *
          ((ℓ.choose a : ℚ) * (l'.choose j : ℚ) * p17W (ℓ - a) (l' - j) * p17W a j) ≠ 0
        → (1 ≤ a + j ∧ a + j ≤ N + 1) := by
    intro j hj hne
    have hj' := Finset.mem_range.mp hj
    by_contra hc
    apply hne
    by_cases h1 : a + j = 0
    · have h2 : a = 0 := by omega
      have h3 : j = 0 := by omega
      rw [h2, h3, p17_W00]; ring
    · have h2 : ℓ - a = 0 := by omega
      have h3 : l' - j = 0 := by omega
      rw [h2, h3, p17_W00]; ring
  rw [← Finset.sum_filter_of_ne hL, ← Finset.sum_filter_of_ne hR]
  apply Finset.sum_nbij' (fun k => k + 1 - a) (fun j => a + j - 1)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    show a + (k + 1 - a) - 1 = k
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    show a + j - 1 + 1 - a = j
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have ht := p17_gterm a (k + 1 - a) (ℓ - a) (l' - (k + 1 - a)) k (N - k) (by omega) (by omega)
    rw [show k + (N - k) = N by omega, show a + (ℓ - a) = ℓ by omega,
      show k + 1 - a + (l' - (k + 1 - a)) = l' by omega] at ht
    rw [← ht]
    ring

theorem p17_Q (N ℓ : ℕ) :
    (∑ k ∈ Finset.range (N + 1), (N.choose k : ℚ) *
        ∑ a ∈ Finset.range (ℓ + 1), p17G k a * p17G (N - k) (ℓ - a)) * ((N : ℚ) + 2)
      = 2 * ((N + 2).choose ℓ : ℚ) * ((N : ℚ) + 2 - 2 * ℓ) ^ N := by
  by_cases hℓ : N + 2 < ℓ
  · rw [Nat.choose_eq_zero_of_lt hℓ]
    have hz : ∑ k ∈ Finset.range (N + 1), (N.choose k : ℚ) *
        ∑ a ∈ Finset.range (ℓ + 1), p17G k a * p17G (N - k) (ℓ - a) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [Finset.sum_eq_zero, mul_zero]
      intro a ha
      have ha' := Finset.mem_range.mp ha
      by_cases h1 : k + 1 < a
      · rw [p17_Gzero k a h1, zero_mul]
      · rw [p17_Gzero (N - k) (ℓ - a) (by omega), mul_zero]
    rw [hz]; simp
  · obtain ⟨l', hl'⟩ := Nat.exists_eq_add_of_le (show ℓ ≤ N + 2 by omega)
    have h : ℓ + l' = N + 2 := hl'.symm
    have hS := p17_S ℓ l' (by omega)
    have h1 : (∑ k ∈ Finset.range (N + 1), (N.choose k : ℚ) *
        ∑ a ∈ Finset.range (ℓ + 1), p17G k a * p17G (N - k) (ℓ - a)) *
          (((N : ℚ) + 2) * ((N : ℚ) + 1))
        = ((ℓ + l').choose ℓ : ℚ) * ∑ b ∈ Finset.range (ℓ + 1), ∑ b' ∈ Finset.range (l' + 1),
            (ℓ.choose b : ℚ) * (l'.choose b' : ℚ) * p17W (ℓ - b) (l' - b') * p17W b b' := by
      have step1 : (∑ k ∈ Finset.range (N + 1), (N.choose k : ℚ) *
          ∑ a ∈ Finset.range (ℓ + 1), p17G k a * p17G (N - k) (ℓ - a)) *
            (((N : ℚ) + 2) * ((N : ℚ) + 1))
          = ∑ a ∈ Finset.range (ℓ + 1), ∑ k ∈ Finset.range (N + 1),
              (N.choose k : ℚ) * (p17G k a * p17G (N - k) (ℓ - a)) *
                (((N : ℚ) + 2) * ((N : ℚ) + 1)) := by
        rw [Finset.sum_mul, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [step1, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [p17_inner N ℓ l' a h (by have := Finset.mem_range.mp ha; omega), Finset.mul_sum]
    rw [hS, h, show N + 2 - 1 - 1 = N by omega, show N + 2 - 1 = N + 1 by omega] at h1
    have hq : (l' : ℚ) - ℓ = (N : ℚ) + 2 - 2 * ℓ := by
      have h2 := congrArg (Nat.cast : ℕ → ℚ) h
      push_cast at h2
      linarith
    rw [hq] at h1
    push_cast at h1
    have hne : ((N : ℚ) + 1) ≠ 0 := by positivity
    apply mul_right_cancel₀ hne
    linear_combination h1

theorem p17_final (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    ((n : ℚ) - 2 * ℓ + 1) ^ (n - 1) * (n.choose (ℓ - 1) : ℚ) =
      (1 / 2) * ∑ k ∈ Finset.range n, ((n - 1).choose k : ℚ) *
        ((ℓ : ℚ) * ∑ a ∈ Finset.range (ℓ + 1), p17G k a * p17G (n - 1 - k) (ℓ - a)) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨ℓ0, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  simp only [Nat.add_sub_cancel]
  have e1 := p17_Q N (ℓ0 + 1)
  have e2 := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq (N + 1) ℓ0)
  have e3 : ∑ k ∈ Finset.range (N + 1), (N.choose k : ℚ) *
        (((ℓ0 + 1 : ℕ) : ℚ) * ∑ a ∈ Finset.range (ℓ0 + 1 + 1),
          p17G k a * p17G (N - k) (ℓ0 + 1 - a))
      = ((ℓ0 + 1 : ℕ) : ℚ) * ∑ k ∈ Finset.range (N + 1), (N.choose k : ℚ) *
        ∑ a ∈ Finset.range (ℓ0 + 1 + 1), p17G k a * p17G (N - k) (ℓ0 + 1 - a) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [e3]
  push_cast at e1 e2 ⊢
  have hne : ((N : ℚ) + 2) ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  linear_combination ((N : ℚ) + 1 - 2 * ((ℓ0 : ℚ) + 1) + 1) ^ N * e2
    - (1 / 2) * ((ℓ0 : ℚ) + 1) * e1

end MO275365Corrected

open OMA.S_mo_275365 MO275365Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_275365.main := by
  intro n ℓ hn hℓ
  simp only [p17_bracket _ _ _ hℓ]
  exact p17_final n ℓ hn hℓ

