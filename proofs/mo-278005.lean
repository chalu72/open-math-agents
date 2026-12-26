import OMAStatements.S_mo_278005

import Mathlib

/-!
# The hook-content identity for every d ≥ 1

Put N = d - 1, Q(n) = ∏_{i=1}^{n} (1 + ih), P(n) = ∏_{i=1}^{n} (1 - ih) and F(a, n) = a(a - h)···(a - (n-1)h).
1. The l-th summand of `hookSum d h * d!` is (-1)^l C(N, l) / (P(N - l) Q(l)).
2. Q(N) = Q(l) · F(1 + Nh, N - l) and P(N) = P(N - l) · (-1)^l · F(Nh - 1, l). The hypothesis d|h| < 1 gives
   P(N) Q(N) ≠ 0.
3. So the claim is Σ_l C(N, l) F(Nh - 1, l) F(1 + Nh, N - l) = h^N (2N)!/N!. The left side is F(2Nh, N) by the
   Chu-Vandermonde identity for falling products with step h (proved by induction with Pascal's rule), and
   F(2Nh, N) = h^N · 2N(2N - 1)···(N + 1).
-/

namespace Mo278005Corrected
open OMA.S_mo_278005

/-! ### Falling products with step `h` and the products `Q` -/

/-- The falling product `a (a - h) (a - 2 h) ... (a - (n - 1) h)`. -/
def p372_F (a h : ℚ) (n : ℕ) : ℚ := ∏ j ∈ Finset.range n, (a - (j : ℚ) * h)

/-- The product `(1 + h) (1 + 2 h) ... (1 + n h)`. -/
def p372_Q (h : ℚ) (n : ℕ) : ℚ := ∏ i ∈ Finset.range n, (1 + ((i : ℚ) + 1) * h)

theorem p372_F_zero (a h : ℚ) : p372_F a h 0 = 1 := by
  unfold p372_F
  exact Finset.prod_range_zero _

theorem p372_F_succ (a h : ℚ) (n : ℕ) :
    p372_F a h (n + 1) = p372_F a h n * (a - (n : ℚ) * h) := by
  unfold p372_F
  exact Finset.prod_range_succ _ n

theorem p372_Q_zero (h : ℚ) : p372_Q h 0 = 1 := by
  unfold p372_Q
  exact Finset.prod_range_zero _

theorem p372_Q_succ (h : ℚ) (n : ℕ) :
    p372_Q h (n + 1) = p372_Q h n * (1 + ((n : ℚ) + 1) * h) := by
  unfold p372_Q
  exact Finset.prod_range_succ _ n

/-! ### L1: the Chu-Vandermonde identity for falling products with step `h` -/

theorem p372_cv_aux (a b h : ℚ) (N : ℕ) :
    ∑ l ∈ Finset.range (N + 1),
        (Nat.choose N (l + 1) : ℚ) * p372_F a h (l + 1) * p372_F b h (N - l)
      + p372_F b h (N + 1)
      = ∑ l ∈ Finset.range (N + 1),
        (Nat.choose N l : ℚ) * p372_F a h l * p372_F b h (N + 1 - l) := by
  have s1 := Finset.sum_range_succ'
    (fun m => (Nat.choose N m : ℚ) * p372_F a h m * p372_F b h (N + 1 - m)) (N + 1)
  have s2 := Finset.sum_range_succ
    (fun m => (Nat.choose N m : ℚ) * p372_F a h m * p372_F b h (N + 1 - m)) (N + 1)
  rw [s1] at s2
  simp only [Nat.add_sub_add_right, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero,
    Nat.choose_zero_right, Nat.cast_one, p372_F_zero, one_mul, Nat.sub_zero] at s2
  exact s2

theorem p372_cv (a b h : ℚ) : ∀ N : ℕ,
    ∑ l ∈ Finset.range (N + 1), (Nat.choose N l : ℚ) * p372_F a h l * p372_F b h (N - l) =
      p372_F (a + b) h N
  | 0 => by
    rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.cast_one, Nat.sub_zero, p372_F_zero, p372_F_zero, p372_F_zero, mul_one, mul_one]
  | N + 1 => by
    have ih := p372_cv a b h N
    have e2 : ∑ l ∈ Finset.range (N + 1),
          ((Nat.choose N l : ℚ) + (Nat.choose N (l + 1) : ℚ)) * p372_F a h (l + 1) *
            p372_F b h (N - l)
        = ∑ l ∈ Finset.range (N + 1),
            (Nat.choose N l : ℚ) * p372_F a h (l + 1) * p372_F b h (N - l)
          + ∑ l ∈ Finset.range (N + 1),
            (Nat.choose N (l + 1) : ℚ) * p372_F a h (l + 1) * p372_F b h (N - l) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.choose_succ_succ', Nat.cast_add, Nat.choose_zero_right,
      Nat.cast_one, p372_F_zero, one_mul, Nat.sub_zero]
    rw [e2, add_assoc, p372_cv_aux a b h N, p372_F_succ (a + b) h N, ← ih, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    have hl' : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [Nat.sub_add_comm hl', p372_F_succ a h l, p372_F_succ b h (N - l), Nat.cast_sub hl']
    ring

/-! ### L2, L3: splitting the products `Q h` and `Q (-h)` -/

theorem p372_Q_split (h : ℚ) : ∀ (l m : ℕ),
    p372_Q h (m + l) = p372_Q h m * p372_F (1 + ((m : ℚ) + (l : ℚ)) * h) h l
  | 0, m => by
    rw [Nat.add_zero, p372_F_zero, mul_one]
  | l + 1, m => by
    have ih := p372_Q_split h l (m + 1)
    have e : m + (l + 1) = m + 1 + l := by omega
    rw [e, ih, p372_Q_succ, p372_F_succ]
    push_cast
    rw [show (1 : ℚ) + ((m : ℚ) + 1 + (l : ℚ)) * h = 1 + ((m : ℚ) + ((l : ℚ) + 1)) * h by ring]
    ring

theorem p372_F_neg (c h : ℚ) : ∀ l : ℕ,
    p372_F (1 - c) (-h) l = (-1) ^ l * p372_F (c - 1) h l
  | 0 => by
    rw [p372_F_zero, p372_F_zero, pow_zero, mul_one]
  | l + 1 => by
    rw [p372_F_succ, p372_F_succ, p372_F_neg c h l, pow_succ]
    ring

theorem p372_P_split (h : ℚ) (l m : ℕ) :
    p372_Q (-h) (m + l) =
      p372_Q (-h) m * ((-1) ^ l * p372_F (((m : ℚ) + (l : ℚ)) * h - 1) h l) := by
  rw [p372_Q_split (-h) l m, ← p372_F_neg]
  rw [show (1 : ℚ) + ((m : ℚ) + (l : ℚ)) * -h = 1 - ((m : ℚ) + (l : ℚ)) * h by ring]

/-! ### L4, L5: the value of the falling product at `2 N h` -/

theorem p372_fact (m : ℕ) : ∀ n : ℕ,
    (Nat.factorial m : ℚ) * ∏ j ∈ Finset.range n, ((m : ℚ) + (n : ℚ) - (j : ℚ)) =
      (Nat.factorial (m + n) : ℚ)
  | 0 => by
    rw [Finset.prod_range_zero, mul_one, Nat.add_zero]
  | n + 1 => by
    have ih := p372_fact m n
    have e : ∏ k ∈ Finset.range n, ((m : ℚ) + ((n + 1 : ℕ) : ℚ) - ((k + 1 : ℕ) : ℚ)) =
        ∏ j ∈ Finset.range n, ((m : ℚ) + (n : ℚ) - (j : ℚ)) :=
      Finset.prod_congr rfl (fun j _ => by push_cast; ring)
    rw [Finset.prod_range_succ', e, ← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, ← ih]
    push_cast
    ring

theorem p372_F_two (h : ℚ) (N : ℕ) :
    (Nat.factorial N : ℚ) * p372_F (2 * (N : ℚ) * h) h N =
      (Nat.factorial (2 * N) : ℚ) * h ^ N := by
  have e : p372_F (2 * (N : ℚ) * h) h N =
      h ^ N * ∏ j ∈ Finset.range N, ((N : ℚ) + (N : ℚ) - (j : ℚ)) := by
    unfold p372_F
    have e1 : ∏ j ∈ Finset.range N, (2 * (N : ℚ) * h - (j : ℚ) * h) =
        ∏ j ∈ Finset.range N, (h * ((N : ℚ) + (N : ℚ) - (j : ℚ))) :=
      Finset.prod_congr rfl (fun j _ => by ring)
    rw [e1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [e, two_mul, ← p372_fact N N]
  ring

/-! ### L6: the products of the statement -/

theorem p372_prod_Icc (g : ℕ → ℚ) : ∀ n : ℕ,
    ∏ i ∈ Finset.Icc 1 n, g i = ∏ i ∈ Finset.range n, g (i + 1)
  | 0 => by
    rw [Finset.Icc_eq_empty (by norm_num), Finset.prod_empty, Finset.prod_range_zero]
  | n + 1 => by
    rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 n), Finset.prod_range_succ,
      p372_prod_Icc g n]

theorem p372_prod_Q (h : ℚ) (n : ℕ) :
    ∏ i ∈ Finset.Icc 1 n, 1 / (1 + (i : ℚ) * h) = (p372_Q h n)⁻¹ := by
  rw [p372_prod_Icc, p372_Q, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl (fun i _ => by rw [one_div, Nat.cast_add, Nat.cast_one])

theorem p372_prod_P (h : ℚ) (n : ℕ) :
    ∏ i ∈ Finset.range (n + 1), 1 / (1 - (i : ℚ) * h) = (p372_Q (-h) n)⁻¹ := by
  rw [Finset.prod_range_succ', p372_Q, ← Finset.prod_inv_distrib, Nat.cast_zero, zero_mul,
    sub_zero, div_one, mul_one]
  exact Finset.prod_congr rfl
    (fun i _ => by rw [one_div, Nat.cast_add, Nat.cast_one, mul_neg, sub_eq_add_neg])

theorem p372_prod_PQ (h : ℚ) (n : ℕ) :
    ∏ i ∈ Finset.Icc 1 n, 1 / ((1 + (i : ℚ) * h) * (1 - (i : ℚ) * h)) =
      (p372_Q h n * p372_Q (-h) n)⁻¹ := by
  rw [p372_prod_Icc, p372_Q, p372_Q, ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl
    (fun i _ => by rw [one_div, Nat.cast_add, Nat.cast_one, mul_neg, sub_eq_add_neg])

/-! ### L7: the coefficient is a binomial coefficient -/

theorem p372_coeff (N l : ℕ) (hl : l ≤ N) (s X Y : ℚ) :
    (1 / (Nat.factorial (N + 1) : ℚ)) * s *
        ((Nat.factorial (N + 1) : ℚ) /
          (((N + 1 : ℕ) : ℚ) * ((Nat.factorial (N - l) : ℚ) * (Nat.factorial l : ℚ)))) *
        X * Y * (Nat.factorial (N + 1) : ℚ)
      = s * (Nat.choose N l : ℚ) * X * Y := by
  have hc : (Nat.choose N l : ℚ) * (Nat.factorial l : ℚ) * (Nat.factorial (N - l) : ℚ) =
      (Nat.factorial N : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hl
  have h1 : (Nat.factorial (N + 1) : ℚ) = ((N + 1 : ℕ) : ℚ) * (Nat.factorial N : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have n1 : ((N + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  have n2 : (Nat.factorial l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have n3 : (Nat.factorial (N - l) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have n4 : (Nat.choose N l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hl).ne'
  have n5 : ((N + 1 : ℕ) : ℚ) *
      ((Nat.choose N l : ℚ) * (Nat.factorial l : ℚ) * (Nat.factorial (N - l) : ℚ)) ≠ 0 :=
    mul_ne_zero n1 (mul_ne_zero (mul_ne_zero n4 n2) n3)
  have e1 : ((N + 1 : ℕ) : ℚ) *
        ((Nat.choose N l : ℚ) * (Nat.factorial l : ℚ) * (Nat.factorial (N - l) : ℚ)) /
        (((N + 1 : ℕ) : ℚ) * ((Nat.factorial (N - l) : ℚ) * (Nat.factorial l : ℚ)))
      = (Nat.choose N l : ℚ) := by
    rw [mul_div_mul_left _ _ n1, mul_assoc, mul_comm (Nat.factorial l : ℚ),
      mul_div_assoc, div_self (mul_ne_zero n3 n2), mul_one]
  rw [h1, ← hc, e1, one_div]
  linear_combination (s * (Nat.choose N l : ℚ) * X * Y) * inv_mul_cancel₀ n5

/-! ### L8: the products do not vanish -/

theorem p372_Q_ne (h : ℚ) (N : ℕ) (hh : ((N : ℚ) + 1) * |h| < 1) : p372_Q h N ≠ 0 := by
  unfold p372_Q
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  have hi' : (i : ℚ) + 1 ≤ (N : ℚ) := by exact_mod_cast Finset.mem_range.mp hi
  have h0 : 0 ≤ |h| := abs_nonneg h
  have h1 : ((i : ℚ) + 1) * |h| < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) h0) hh
  have h2 : |((i : ℚ) + 1) * h| < 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact h1
  have h3 := abs_lt.mp h2
  linarith [h3.1]

/-! ### Assembly -/

theorem p372_term (N l : ℕ) (hl : l ≤ N) (h : ℚ) :
    (1 / (Nat.factorial (N + 1) : ℚ)) * (-1) ^ l *
        ((Nat.factorial (N + 1) : ℚ) /
          (((N + 1 : ℕ) : ℚ) *
            ((Nat.factorial (N + 1 - 1 - l) : ℚ) * (Nat.factorial l : ℚ)))) *
        (∏ i ∈ Finset.range (N + 1 - l), 1 / (1 - (i : ℚ) * h)) *
        (∏ i ∈ Finset.Icc 1 l, 1 / (1 + (i : ℚ) * h)) * (Nat.factorial (N + 1) : ℚ)
      = (-1) ^ l * (Nat.choose N l : ℚ) * (p372_Q (-h) (N - l))⁻¹ * (p372_Q h l)⁻¹ := by
  rw [Nat.add_sub_cancel, Nat.sub_add_comm hl, p372_prod_P, p372_prod_Q]
  exact p372_coeff N l hl _ _ _

theorem p372_alg (s C A B FA FB : ℚ) (hs : s * s = 1) (hFA : FA ≠ 0) (hFB : FB ≠ 0) :
    s * C * A⁻¹ * B⁻¹ = C * FA * FB * ((B * FB) * (A * (s * FA)))⁻¹ := by
  have hs' : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  have e1 : FA * FA⁻¹ = 1 := mul_inv_cancel₀ hFA
  have e2 : FB * FB⁻¹ = 1 := mul_inv_cancel₀ hFB
  rw [mul_inv, mul_inv, mul_inv, mul_inv, hs']
  linear_combination (-(s * C * A⁻¹ * B⁻¹ * FB * FB⁻¹)) * e1 - (s * C * A⁻¹ * B⁻¹) * e2

theorem p372_term2 (N l : ℕ) (hl : l ≤ N) (h : ℚ) (hQ : p372_Q h N ≠ 0)
    (hP : p372_Q (-h) N ≠ 0) :
    (-1) ^ l * (Nat.choose N l : ℚ) * (p372_Q (-h) (N - l))⁻¹ * (p372_Q h l)⁻¹ =
      (Nat.choose N l : ℚ) * p372_F ((N : ℚ) * h - 1) h l *
        p372_F (1 + (N : ℚ) * h) h (N - l) * (p372_Q h N * p372_Q (-h) N)⁻¹ := by
  have eP := p372_P_split h l (N - l)
  have eQ := p372_Q_split h (N - l) l
  have ec : ((N - l : ℕ) : ℚ) + (l : ℚ) = (N : ℚ) := by
    rw [Nat.cast_sub hl]
    ring
  have ec' : (l : ℚ) + ((N - l : ℕ) : ℚ) = (N : ℚ) := by
    rw [Nat.cast_sub hl]
    ring
  rw [Nat.sub_add_cancel hl, ec] at eP
  rw [Nat.add_sub_cancel' hl, ec'] at eQ
  rw [eP] at hP
  rw [eQ] at hQ
  have a2 : p372_F ((N : ℚ) * h - 1) h l ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hP)
  have b2 : p372_F (1 + (N : ℚ) * h) h (N - l) ≠ 0 := right_ne_zero_of_mul hQ
  have hs : ((-1 : ℚ) ^ l) * ((-1 : ℚ) ^ l) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [eP, eQ]
  exact p372_alg _ _ _ _ _ _ hs a2 b2

theorem p372_core (N : ℕ) (h : ℚ) (hh : ((N : ℚ) + 1) * |h| < 1) :
    OMA.S_mo_278005.hookSum (N + 1) h * (Nat.factorial (N + 1) : ℚ) =
      OMA.S_mo_278005.rhs (N + 1) h := by
  have hQ := p372_Q_ne h N hh
  have hP := p372_Q_ne (-h) N (by rwa [abs_neg])
  have n0 : (Nat.factorial N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have e5 := p372_F_two h N
  unfold OMA.S_mo_278005.hookSum OMA.S_mo_278005.rhs
  rw [Finset.sum_mul]
  have e : ∀ l ∈ Finset.range (N + 1), _ =
      (Nat.choose N l : ℚ) * p372_F ((N : ℚ) * h - 1) h l *
        p372_F (1 + (N : ℚ) * h) h (N - l) * (p372_Q h N * p372_Q (-h) N)⁻¹ := fun l hl =>
    (p372_term N l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) h).trans
      (p372_term2 N l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) h hQ hP)
  rw [Finset.sum_congr rfl e, ← Finset.sum_mul, p372_cv, Nat.add_sub_cancel,
    show 2 * (N + 1) - 2 = 2 * N by omega, p372_prod_PQ,
    show (N : ℚ) * h - 1 + (1 + (N : ℚ) * h) = 2 * (N : ℚ) * h by ring,
    div_mul_eq_mul_div, ← e5, mul_div_cancel_left₀ _ n0]

end Mo278005Corrected

open OMA.S_mo_278005 Mo278005Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_278005.main := by
  intro d hd h hh
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Nat.cast_succ] at hh
  exact p372_core N h hh
