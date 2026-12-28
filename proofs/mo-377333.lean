import OMAStatements.S_mo_377333

import Mathlib

/-!
# MO 377333: quadratic exponential sums for odd moduli

G(a;N) = Σ_(c<N) e_N(a c²). Completing the square: the sum is e_N(a0 − a2 h²) G(a2;N).
Sign of G(1;N), N = 2m+1 (Gauss): with Gaussian binomials, Σ_k (−1)^k [2m,k]_q = Π_(j<m) (1 − q^(2j+1)); at q = e_N(−2) this gives
G(1;N) = (2i)^m Π_(j<m) sin(2π(2j+1)/N), whose sign pattern gives eps_N times a positive number, and |G|² = N.
G(a; C p²) = p G(a; C) for an odd prime p not dividing a; G(a;p) = (a/p) G(1;p); G(a;MN) = G(aN;M) G(aM;N) for coprime M, N;
induction over the factorization gives G(a;N) = (a/N) G(1;N).
-/

namespace Mo377333Corrected
open OMA.S_mo_377333

-- MODULE 1: basics of the additive character, bridge to ZMod, completing the square, orthogonality
noncomputable def p497_G (N : ℕ) (a : ℤ) : ℂ := ∑ c ∈ Finset.range N, e N (a * (c : ℤ) ^ 2)

theorem p497_e_add (N : ℕ) (x y : ℤ) : e N (x + y) = e N x * e N y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem p497_e_zero (N : ℕ) : e N 0 = 1 := by
  unfold e
  rw [Int.cast_zero, mul_zero, zero_div, Complex.exp_zero]

theorem p497_e_std (N : ℕ) [NeZero N] (x : ℤ) : e N x = ZMod.stdAddChar (N := N) (x : ZMod N) := by
  unfold e
  rw [ZMod.stdAddChar_coe]

theorem p497_e_congr (N : ℕ) [NeZero N] (x y : ℤ) (h : (x : ZMod N) = (y : ZMod N)) : e N x = e N y := by
  rw [p497_e_std, p497_e_std, h]

theorem p497_e_period (N : ℕ) [NeZero N] (x k : ℤ) : e N (x + (N : ℤ) * k) = e N x := by
  apply p497_e_congr
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]

theorem p497_e_scale (M N : ℕ) [NeZero N] (x : ℤ) : e (M * N) ((N : ℤ) * x) = e M x := by
  unfold e
  congr 1
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((N : ℂ) * (x : ℂ)) = (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (N : ℂ) := by
    ring
  rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast, h1, mul_div_mul_right _ _ hN]

theorem p497_sum_range_zmod (N : ℕ) [NeZero N] (g : ZMod N → ℂ) :
    ∑ c ∈ Finset.range N, g ((c : ℕ) : ZMod N) = ∑ X : ZMod N, g X := by
  refine Finset.sum_nbij' (fun c => ((c : ℕ) : ZMod N)) (fun X => ZMod.val X) ?_ ?_ ?_ ?_ ?_
  · intro c _
    exact Finset.mem_univ _
  · intro X _
    exact Finset.mem_range.mpr (ZMod.val_lt X)
  · intro c hc
    exact ZMod.val_cast_of_lt (Finset.mem_range.mp hc)
  · intro X _
    exact ZMod.natCast_zmod_val X
  · intro c _
    rfl

theorem p497_G_zmod (N : ℕ) [NeZero N] (a : ℤ) :
    p497_G N a = ∑ X : ZMod N, ZMod.stdAddChar (N := N) ((a : ZMod N) * X ^ 2) := by
  rw [← p497_sum_range_zmod N (fun X => ZMod.stdAddChar (N := N) ((a : ZMod N) * X ^ 2))]
  unfold p497_G
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [p497_e_std, Int.cast_mul, Int.cast_pow, Int.cast_natCast]

theorem p497_shift (N : ℕ) [NeZero N] (a h : ℤ) :
    ∑ c ∈ Finset.range N, e N (a * ((c : ℤ) + h) ^ 2) = p497_G N a := by
  rw [p497_G_zmod, ← Fintype.sum_equiv (Equiv.addRight (h : ZMod N))
    (fun X => ZMod.stdAddChar (N := N) ((a : ZMod N) * (X + (h : ZMod N)) ^ 2))
    (fun X => ZMod.stdAddChar (N := N) ((a : ZMod N) * X ^ 2)) (fun X => rfl),
    ← p497_sum_range_zmod N (fun X => ZMod.stdAddChar (N := N) ((a : ZMod N) * (X + (h : ZMod N)) ^ 2))]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [p497_e_std, Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_natCast]

theorem p497_square (N : ℕ) [NeZero N] (a2 a1 a0 h : ℤ) (hd : (N : ℤ) ∣ a1 - 2 * a2 * h) :
    (∑ c ∈ Finset.range N, e N (a2 * c ^ 2 + a1 * c + a0)) = e N (a0 - a2 * h ^ 2) * p497_G N a2 := by
  rw [← p497_shift N a2 h, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [← p497_e_add]
  obtain ⟨k, hk⟩ := hd
  have h1 : a2 * (c : ℤ) ^ 2 + a1 * c + a0 = (a0 - a2 * h ^ 2 + a2 * ((c : ℤ) + h) ^ 2) + (N : ℤ) * (k * c) := by
    linear_combination (c : ℤ) * hk
  rw [h1, p497_e_period]

theorem p497_orth (N : ℕ) [NeZero N] (t : ZMod N) :
    ∑ X : ZMod N, ZMod.stdAddChar (N := N) (t * X) = if t = 0 then (N : ℂ) else 0 := by
  split_ifs with h
  · simp only [h, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)

theorem p497_orth_range (N : ℕ) [NeZero N] (y : ℤ) :
    ∑ t ∈ Finset.range N, e N (y * (t : ℤ)) = if (N : ℤ) ∣ y then (N : ℂ) else 0 := by
  have h1 := p497_orth N (y : ZMod N)
  rw [← p497_sum_range_zmod N (fun X => ZMod.stdAddChar (N := N) ((y : ZMod N) * X))] at h1
  have h2 : ∑ t ∈ Finset.range N, e N (y * (t : ℤ)) =
      ∑ c ∈ Finset.range N, ZMod.stdAddChar (N := N) ((y : ZMod N) * ((c : ℕ) : ZMod N)) := by
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [p497_e_std, Int.cast_mul, Int.cast_natCast]
  rw [h2, h1]
  by_cases hd : (N : ℤ) ∣ y
  · rw [if_pos hd, if_pos ((ZMod.intCast_zmod_eq_zero_iff_dvd y N).mpr hd)]
  · rw [if_neg hd, if_neg (fun h0 => hd ((ZMod.intCast_zmod_eq_zero_iff_dvd y N).mp h0))]

-- MODULE 2: Gauss's polynomial identity (Gaussian binomials by the q-Pascal rule, any commutative ring)
def p497_gb {R : Type*} [CommRing R] (q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => p497_gb q n k + q ^ (k + 1) * p497_gb q n (k + 1)

theorem p497_gb_succ {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    p497_gb q (n + 1) (k + 1) = p497_gb q n k + q ^ (k + 1) * p497_gb q n (k + 1) := rfl

theorem p497_gb_zero_right {R : Type*} [CommRing R] (q : R) (n : ℕ) : p497_gb q n 0 = 1 := by
  cases n <;> rfl

theorem p497_gb_eq_zero {R : Type*} [CommRing R] (q : R) (n : ℕ) : ∀ k, n < k → p497_gb q n k = 0 := by
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rw [p497_gb_succ, ih k (by omega), ih (k + 1) (by omega), mul_zero, add_zero]

theorem p497_gb_succ' {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    ∀ k d, n = k + d → p497_gb q (n + 1) (k + 1) = q ^ d * p497_gb q n k + p497_gb q n (k + 1) := by
  induction n with
  | zero =>
    intro k d h
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ d = 0 := by omega
    have h00 : p497_gb q 0 0 = 1 := rfl
    have h01 : p497_gb q 0 (0 + 1) = 0 := rfl
    rw [p497_gb_succ, h00, h01]
    ring
  | succ n ih =>
    intro k d h
    cases k with
    | zero =>
      obtain rfl : d = n + 1 := by omega
      have E1 := p497_gb_succ q n 0
      have E2 := ih 0 n (by omega)
      rw [p497_gb_zero_right] at E1 E2
      rw [p497_gb_succ q (n + 1) 0, p497_gb_zero_right]
      linear_combination q * E2 - E1
    | succ k =>
      cases d with
      | zero =>
        rw [p497_gb_succ q (n + 1) (k + 1), p497_gb_eq_zero q (n + 1) (k + 1 + 1) (by omega), pow_zero]
        ring
      | succ d =>
        have E1 := p497_gb_succ q n k
        have E2 := ih k (d + 1) (by omega)
        have E3 := p497_gb_succ q n (k + 1)
        have E4 := ih (k + 1) d (by omega)
        rw [p497_gb_succ q (n + 1) (k + 1)]
        linear_combination E2 + q ^ (k + 2) * E4 - q ^ (d + 1) * E1 - E3

theorem p497_gb_B {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    (1 - q ^ (k + 1)) * p497_gb q (n + 1) (k + 1) = (1 - q ^ (n + 1)) * p497_gb q n k := by
  by_cases h : k ≤ n
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have E1 := p497_gb_succ q (k + d) k
    have E2 := p497_gb_succ' q (k + d) k d rfl
    linear_combination E1 - q ^ (k + 1) * E2
  · rw [p497_gb_eq_zero q (n + 1) (k + 1) (by omega), p497_gb_eq_zero q n k (by omega), mul_zero, mul_zero]

def p497_f {R : Type*} [CommRing R] (q : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), (-1) ^ k * p497_gb q n k

theorem p497_f_aux {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    p497_f q (n + 1) = ∑ k ∈ Finset.range (n + 1), (-1) ^ k * ((1 - q ^ (k + 1)) * p497_gb q n (k + 1)) := by
  have h1 : p497_f q (n + 1) = 1 - (p497_f q n +
      ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (q ^ (k + 1) * p497_gb q n (k + 1))) := by
    unfold p497_f
    rw [Finset.sum_range_succ', p497_gb_zero_right, pow_zero, one_mul, ← Finset.sum_add_distrib,
      sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [p497_gb_succ]
    ring
  have h2 : p497_f q n = 1 - ∑ k ∈ Finset.range (n + 1), (-1) ^ k * p497_gb q n (k + 1) := by
    unfold p497_f
    rw [Finset.sum_range_succ', p497_gb_zero_right, pow_zero, one_mul, Finset.sum_range_succ,
      p497_gb_eq_zero q n (n + 1) (by omega), mul_zero, add_zero, sub_eq_add_neg, add_comm,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  have h4 : ∑ k ∈ Finset.range (n + 1), (-1) ^ k * ((1 - q ^ (k + 1)) * p497_gb q n (k + 1)) =
      ∑ k ∈ Finset.range (n + 1), (-1) ^ k * p497_gb q n (k + 1) -
      ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (q ^ (k + 1) * p497_gb q n (k + 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  linear_combination h1 - h2 - h4

theorem p497_f_rec {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    p497_f q (n + 2) = (1 - q ^ (n + 1)) * p497_f q n := by
  rw [p497_f_aux q (n + 1)]
  unfold p497_f
  rw [Finset.mul_sum, Finset.sum_range_succ, p497_gb_eq_zero q (n + 1) (n + 1 + 1) (by omega), mul_zero,
    mul_zero, add_zero]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [p497_gb_B]
  ring

theorem p497_f_even {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    p497_f q (2 * m) = ∏ j ∈ Finset.range m, (1 - q ^ (2 * j + 1)) := by
  induction m with
  | zero =>
    rw [Finset.prod_range_zero]
    show p497_f q 0 = 1
    unfold p497_f
    rw [Finset.sum_range_one, pow_zero, one_mul]
    rfl
  | succ m ih =>
    have h : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [h, p497_f_rec, ih, Finset.prod_range_succ]
    ring

-- MODULE 3: Gauss's identity at a root of unity
theorem p497_root {K : Type*} [Field K] (z w : K) (m : ℕ) (hwz : w * z ^ 2 = 1) (hN : w ^ (2 * m + 1) = 1)
    (hj : ∀ j, 0 < j → j < 2 * m + 1 → w ^ j ≠ 1) :
    ∑ k ∈ Finset.range (2 * m + 1), z ^ (k * (k + 1)) = ∏ j ∈ Finset.range m, (1 - w ^ (2 * j + 1)) := by
  have h0 : ∀ k, k < 2 * m → p497_gb w (2 * m + 1) (k + 1) = 0 := by
    intro k hk
    have hB := p497_gb_B w (2 * m) k
    rw [hN, sub_self, zero_mul] at hB
    rcases mul_eq_zero.mp hB with h | h
    · exact absurd (sub_eq_zero.mp h).symm (hj (k + 1) (by omega) (by omega))
    · exact h
  have h1 : ∀ k, k < 2 * m → p497_gb w (2 * m) (k + 1) = -z ^ (2 * (k + 1)) * p497_gb w (2 * m) k := by
    intro k hk
    have e1 := p497_gb_succ w (2 * m) k
    rw [h0 k hk] at e1
    have e2 : w ^ (k + 1) * z ^ (2 * (k + 1)) = 1 := by rw [pow_mul, ← mul_pow, hwz, one_pow]
    linear_combination (-z ^ (2 * (k + 1))) * e1 - (p497_gb w (2 * m) (k + 1)) * e2
  have h2 : ∀ k, k ≤ 2 * m → (-1) ^ k * p497_gb w (2 * m) k = z ^ (k * (k + 1)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [p497_gb_zero_right, pow_zero, one_mul, Nat.zero_mul, pow_zero]
    | succ k ih =>
      intro hk
      have e3 : z ^ ((k + 1) * (k + 1 + 1)) = z ^ (2 * (k + 1)) * z ^ (k * (k + 1)) := by
        rw [← pow_add]
        congr 1
        ring
      rw [h1 k (by omega), e3, ← ih (by omega)]
      ring
  rw [← p497_f_even]
  unfold p497_f
  refine Finset.sum_congr rfl (fun k hk => ?_)
  exact (h2 k (by have := Finset.mem_range.mp hk; omega)).symm

-- MODULE 4: the sign of the quadratic Gauss sum: G(1;N) = eps N * sqrt N for odd N
theorem p497_e_pow (N : ℕ) (x : ℤ) (k : ℕ) : e N x ^ k = e N ((k : ℤ) * x) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, p497_e_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← p497_e_add]
    congr 1
    push_cast
    ring

theorem p497_e_eq_one (N : ℕ) [NeZero N] (y : ℤ) (h : e N y = 1) : (N : ℤ) ∣ y := by
  rw [p497_e_std, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := N))] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd y N).mp (ZMod.injective_stdAddChar h)

theorem p497_e_sin (N : ℕ) (x : ℤ) :
    e N x - e N (-x) = 2 * Complex.I * ((Real.sin (2 * Real.pi * (x : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
  unfold e
  have h1 : (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (N : ℂ)) =
      ((2 * Real.pi * (x : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have h2 : (2 * (Real.pi : ℂ) * Complex.I * ((-x : ℤ) : ℂ) / (N : ℂ)) =
      (-((2 * Real.pi * (x : ℝ) / (N : ℝ) : ℝ) : ℂ)) * Complex.I := by
    push_cast
    ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
  ring

theorem p497_prod_e (N m : ℕ) :
    ∏ j ∈ Finset.range m, e N (-(((2 * j + 1 : ℕ) : ℤ))) = e N (-(m : ℤ) ^ 2) := by
  induction m with
  | zero =>
    have h : -((0 : ℕ) : ℤ) ^ 2 = 0 := by norm_num
    rw [Finset.prod_range_zero, h, p497_e_zero]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, ← p497_e_add]
    congr 1
    push_cast
    ring

theorem p497_G_sin (m : ℕ) : p497_G (2 * m + 1) 1 = (2 * Complex.I) ^ m *
    ((∏ j ∈ Finset.range m,
      Real.sin (2 * Real.pi * (((2 * j + 1 : ℕ) : ℤ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
  have hwz : e (2 * m + 1) (-2) * e (2 * m + 1) 1 ^ 2 = 1 := by
    have h : (-2 : ℤ) + ((2 : ℕ) : ℤ) * 1 = 0 := by norm_num
    rw [p497_e_pow, ← p497_e_add, h, p497_e_zero]
  have hN : e (2 * m + 1) (-2) ^ (2 * m + 1) = 1 := by
    rw [p497_e_pow, ← zero_add (((2 * m + 1 : ℕ) : ℤ) * (-2)), p497_e_period, p497_e_zero]
  have hj : ∀ j, 0 < j → j < 2 * m + 1 → e (2 * m + 1) (-2) ^ j ≠ 1 := by
    intro j h0 h1 h
    rw [p497_e_pow] at h
    have hd := p497_e_eq_one _ _ h
    have hd1 : ((2 * m + 1 : ℕ) : ℤ) ∣ ((j * 2 : ℕ) : ℤ) := by
      obtain ⟨c, hc⟩ := hd
      refine ⟨-c, ?_⟩
      push_cast
      push_cast at hc
      linear_combination -hc
    have hd2 : (2 * m + 1) ∣ j * 2 := Int.natCast_dvd_natCast.mp hd1
    have hc : Nat.Coprime (2 * m + 1) 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      omega
    have h3 := Nat.le_of_dvd h0 (hc.dvd_of_dvd_mul_right hd2)
    omega
  have key := p497_root (e (2 * m + 1) 1) (e (2 * m + 1) (-2)) m hwz hN hj
  have hL : ∑ k ∈ Finset.range (2 * m + 1), e (2 * m + 1) 1 ^ (k * (k + 1)) =
      e (2 * m + 1) (-((m : ℤ) + 1) ^ 2) * p497_G (2 * m + 1) 1 := by
    rw [← p497_shift (2 * m + 1) 1 ((m : ℤ) + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [p497_e_pow, ← p497_e_add]
    have h : -((m : ℤ) + 1) ^ 2 + 1 * ((k : ℤ) + ((m : ℤ) + 1)) ^ 2 =
        ((k * (k + 1) : ℕ) : ℤ) * 1 + ((2 * m + 1 : ℕ) : ℤ) * k := by
      push_cast
      ring
    rw [h, p497_e_period]
  have hterm : ∀ j : ℕ, 1 - e (2 * m + 1) (-2) ^ (2 * j + 1) = e (2 * m + 1) (-(((2 * j + 1 : ℕ) : ℤ))) *
      (2 * Complex.I * ((Real.sin (2 * Real.pi * (((2 * j + 1 : ℕ) : ℤ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) := by
    intro j
    rw [← p497_e_sin, p497_e_pow, mul_sub, ← p497_e_add, ← p497_e_add, neg_add_cancel, p497_e_zero]
    congr 2
    ring
  have hR : ∏ j ∈ Finset.range m, (1 - e (2 * m + 1) (-2) ^ (2 * j + 1)) = e (2 * m + 1) (-(m : ℤ) ^ 2) *
      ((2 * Complex.I) ^ m * ((∏ j ∈ Finset.range m,
        Real.sin (2 * Real.pi * (((2 * j + 1 : ℕ) : ℤ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) := by
    rw [Finset.prod_congr rfl (fun j _ => hterm j), Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range, p497_prod_e, ← Complex.ofReal_prod]
  rw [hL, hR] at key
  have h4 : p497_G (2 * m + 1) 1 =
      e (2 * m + 1) (((m : ℤ) + 1) ^ 2) * (e (2 * m + 1) (-((m : ℤ) + 1) ^ 2) * p497_G (2 * m + 1) 1) := by
    rw [← mul_assoc, ← p497_e_add, add_neg_cancel, p497_e_zero, one_mul]
  have h5 : ((m : ℤ) + 1) ^ 2 + -(m : ℤ) ^ 2 = 0 + ((2 * m + 1 : ℕ) : ℤ) * 1 := by
    push_cast
    ring
  rw [h4, key, ← mul_assoc, ← p497_e_add, h5, p497_e_period, p497_e_zero, one_mul]

theorem p497_sin_pos (N x : ℕ) (h1 : 0 < x) (h2 : 2 * x < N) :
    0 < Real.sin (2 * Real.pi * (((x : ℕ) : ℤ) : ℝ) / (N : ℝ)) := by
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hx : (0 : ℝ) < (((x : ℕ) : ℤ) : ℝ) := by exact_mod_cast h1
  have h2' : 2 * (((x : ℕ) : ℤ) : ℝ) < (N : ℝ) := by exact_mod_cast h2
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hx) hN
  · rw [div_lt_iff₀ hN]
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos (sub_pos.mpr h2')]

theorem p497_sin_neg (N x : ℕ) (h1 : N < 2 * x) (h2 : x < N) :
    Real.sin (2 * Real.pi * (((x : ℕ) : ℤ) : ℝ) / (N : ℝ)) < 0 := by
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1' : (N : ℝ) < 2 * (((x : ℕ) : ℤ) : ℝ) := by exact_mod_cast h1
  have h2' : (((x : ℕ) : ℤ) : ℝ) < (N : ℝ) := by exact_mod_cast h2
  have h3 : 2 * Real.pi * (((x : ℕ) : ℤ) : ℝ) / (N : ℝ) < 2 * Real.pi := by
    rw [div_lt_iff₀ hN]
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos (sub_pos.mpr h2')]
  have h4 : Real.pi < 2 * Real.pi * (((x : ℕ) : ℤ) : ℝ) / (N : ℝ) := by
    rw [lt_div_iff₀ hN]
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos (sub_pos.mpr h1')]
  rw [← Real.sin_sub_two_pi]
  apply Real.sin_neg_of_neg_of_neg_pi_lt
  · linarith
  · linarith

theorem p497_sinprod (a k : ℕ) (h : a = k ∨ a = k + 1) : ∃ r : ℝ, 0 < r ∧
    ∏ j ∈ Finset.range (a + k),
      Real.sin (2 * Real.pi * (((2 * j + 1 : ℕ) : ℤ) : ℝ) / ((2 * (a + k) + 1 : ℕ) : ℝ)) = (-1) ^ k * r := by
  refine ⟨(∏ j ∈ Finset.range a,
      Real.sin (2 * Real.pi * (((2 * j + 1 : ℕ) : ℤ) : ℝ) / ((2 * (a + k) + 1 : ℕ) : ℝ))) *
    ∏ j ∈ Finset.range k,
      -Real.sin (2 * Real.pi * (((2 * (a + j) + 1 : ℕ) : ℤ) : ℝ) / ((2 * (a + k) + 1 : ℕ) : ℝ)), ?_, ?_⟩
  · apply mul_pos
    · apply Finset.prod_pos
      intro j hj
      have hj' := Finset.mem_range.mp hj
      exact p497_sin_pos _ _ (by omega) (by omega)
    · apply Finset.prod_pos
      intro j hj
      have hj' := Finset.mem_range.mp hj
      exact neg_pos.mpr (p497_sin_neg _ _ (by omega) (by omega))
  · rw [Finset.prod_range_add, Finset.prod_neg, Finset.card_range, mul_left_comm, ← mul_assoc ((-1 : ℝ) ^ k),
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

theorem p497_sign_aux (m : ℕ) : ∃ R : ℝ, 0 < R ∧ p497_G (2 * m + 1) 1 = eps (2 * m + 1) * (R : ℂ) := by
  obtain ⟨a, k, rfl, h⟩ : ∃ a k, m = a + k ∧ (a = k ∨ a = k + 1) := ⟨m - m / 2, m / 2, by omega, by omega⟩
  obtain ⟨r, hr, hP⟩ := p497_sinprod a k h
  refine ⟨2 ^ (a + k) * r, by positivity, ?_⟩
  rw [p497_G_sin, hP]
  have h1 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  rcases h with rfl | rfl
  · have hI : (2 * Complex.I) ^ (a + a) = (2 : ℂ) ^ (a + a) * (-1) ^ a := by
      rw [mul_pow, pow_add Complex.I, ← mul_pow Complex.I Complex.I, Complex.I_mul_I]
    unfold eps
    rw [if_pos (by omega), hI]
    push_cast
    linear_combination ((2 : ℂ) ^ (a + a) * (r : ℂ)) * h1
  · have hI : (2 * Complex.I) ^ (k + 1 + k) = (2 : ℂ) ^ (k + 1 + k) * (Complex.I * (-1) ^ k) := by
      have h2 : k + 1 + k = (k + k) + 1 := by ring
      rw [mul_pow, h2, pow_succ Complex.I, pow_add Complex.I, ← mul_pow Complex.I Complex.I, Complex.I_mul_I]
      ring
    unfold eps
    rw [if_neg (by omega), hI]
    push_cast
    linear_combination ((2 : ℂ) ^ (k + 1 + k) * Complex.I * (r : ℂ)) * h1

theorem p497_G_norm (N m : ℕ) [NeZero N] (hN : N = 2 * m + 1) :
    p497_G N 1 * (starRingEnd ℂ) (p497_G N 1) = (N : ℂ) := by
  have hG : p497_G N 1 = ∑ X : ZMod N, (ZMod.stdAddChar (N := N)) (X ^ 2) := by
    rw [p497_G_zmod]
    refine Finset.sum_congr rfl (fun X _ => ?_)
    rw [Int.cast_one, one_mul]
  have hC : (starRingEnd ℂ) (p497_G N 1) = ∑ Y : ZMod N, (ZMod.stdAddChar (N := N)) (-(Y ^ 2)) := by
    rw [hG, map_sum]
    refine Finset.sum_congr rfl (fun X _ => ?_)
    rw [AddChar.map_neg_eq_conj]
  rw [hC, hG, Finset.sum_mul_sum, Finset.sum_comm]
  have h1 : ∀ Y : ZMod N, ∑ X : ZMod N, (ZMod.stdAddChar (N := N)) (X ^ 2) * (ZMod.stdAddChar (N := N)) (-(Y ^ 2)) =
      ∑ T : ZMod N, (ZMod.stdAddChar (N := N)) (T ^ 2) * (ZMod.stdAddChar (N := N)) (2 * T * Y) := by
    intro Y
    rw [← Fintype.sum_equiv (Equiv.addRight Y) (fun T => (ZMod.stdAddChar (N := N)) ((T + Y) ^ 2) * (ZMod.stdAddChar (N := N)) (-(Y ^ 2)))
      (fun X => (ZMod.stdAddChar (N := N)) (X ^ 2) * (ZMod.stdAddChar (N := N)) (-(Y ^ 2))) (fun T => rfl)]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [Finset.sum_congr rfl (fun Y _ => h1 Y), Finset.sum_comm]
  have h2 : ∀ T : ZMod N, T ≠ 0 → ∑ Y : ZMod N, (ZMod.stdAddChar (N := N)) (T ^ 2) * (ZMod.stdAddChar (N := N)) (2 * T * Y) = 0 := by
    intro T hT
    rw [← Finset.mul_sum, p497_orth]
    have h0 : ((2 * m + 1 : ℕ) : ZMod N) = 0 := by
      rw [← hN]
      exact ZMod.natCast_self N
    push_cast at h0
    have h3 : ¬ (2 * T = 0) := fun h => hT (by linear_combination T * h0 - (m : ZMod N) * h)
    rw [if_neg h3, mul_zero]
  have h3 : ∑ Y : ZMod N, (ZMod.stdAddChar (N := N)) ((0 : ZMod N) ^ 2) * (ZMod.stdAddChar (N := N)) (2 * (0 : ZMod N) * Y) = (N : ℂ) := by
    rw [← Finset.mul_sum, p497_orth, if_pos (mul_zero 2), zero_pow two_ne_zero, AddChar.map_zero_eq_one, one_mul]
  rw [Finset.sum_eq_single (0 : ZMod N) (fun T _ hT => h2 T hT) (fun h => absurd (Finset.mem_univ _) h), h3]

theorem p497_sign (m : ℕ) :
    p497_G (2 * m + 1) 1 = eps (2 * m + 1) * ((Real.sqrt ((2 * m + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
  obtain ⟨R, hR, hG⟩ := p497_sign_aux m
  have hn := p497_G_norm (2 * m + 1) m rfl
  have hee : eps (2 * m + 1) * (starRingEnd ℂ) (eps (2 * m + 1)) = 1 := by
    unfold eps
    split_ifs
    · rw [map_one, mul_one]
    · rw [Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg]
  have hRR : ((R * R : ℝ) : ℂ) = (((2 * m + 1 : ℕ) : ℝ) : ℂ) := by
    rw [hG, map_mul, Complex.conj_ofReal] at hn
    push_cast
    push_cast at hn
    linear_combination hn + (-(R : ℂ) * R) * hee
  have hRR' : R * R = ((2 * m + 1 : ℕ) : ℝ) := Complex.ofReal_injective hRR
  rw [hG, (Real.sqrt_eq_iff_mul_self_eq_of_pos hR).mpr hRR']

-- MODULE 5: prime powers: G(a; C p^2) = p G(a; C), hence the value of G(a; p^n) in terms of G(a; p)
theorem p497_e_scale' (Q M N : ℕ) [NeZero N] (h : Q = M * N) (x : ℤ) : e Q ((N : ℤ) * x) = e M x := by
  subst h
  exact p497_e_scale M N x

theorem p497_range_mul (n A B : ℕ) (h : n = A * B) (F : ℕ → ℂ) :
    ∑ x ∈ Finset.range n, F x = ∑ t ∈ Finset.range B, ∑ y ∈ Finset.range A, F (y + A * t) := by
  subst h
  induction B with
  | zero => rw [Nat.mul_zero, Finset.sum_range_zero, Finset.sum_range_zero]
  | succ B ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [add_comm]

theorem p497_G_one (a : ℤ) : p497_G 1 a = 1 := by
  unfold p497_G
  have h : a * ((0 : ℕ) : ℤ) ^ 2 = 0 := by
    push_cast
    ring
  rw [Finset.sum_range_one, h, p497_e_zero]

theorem p497_pp_gen (p C : ℕ) (hp : p.Prime) (hC : C ≠ 0) (a : ℤ) (h2a : ¬ (p : ℤ) ∣ 2 * a) :
    p497_G (C * (p * p)) a = (p : ℂ) * p497_G C a := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p * p) := ⟨Nat.mul_ne_zero hp.ne_zero hp.ne_zero⟩
  have : NeZero (p * C) := ⟨Nat.mul_ne_zero hp.ne_zero hC⟩
  have : NeZero (C * (p * p)) := ⟨Nat.mul_ne_zero hC (Nat.mul_ne_zero hp.ne_zero hp.ne_zero)⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  unfold p497_G
  rw [p497_range_mul (C * (p * p)) (p * C) p (by ring) (fun x => e (C * (p * p)) (a * (x : ℤ) ^ 2)),
    Finset.sum_comm]
  have hin : ∀ y : ℕ, ∑ t ∈ Finset.range p, e (C * (p * p)) (a * (((y + p * C * t : ℕ)) : ℤ) ^ 2) =
      e (C * (p * p)) (a * (y : ℤ) ^ 2) * (if (p : ℤ) ∣ (y : ℤ) then (p : ℂ) else 0) := by
    intro y
    have ho := p497_orth_range p (2 * a * (y : ℤ))
    have hcond : ((p : ℤ) ∣ 2 * a * (y : ℤ)) ↔ ((p : ℤ) ∣ (y : ℤ)) :=
      ⟨fun h => ((hpZ.dvd_mul).mp h).resolve_left h2a, fun h => Dvd.dvd.mul_left h _⟩
    have hs : ∑ t ∈ Finset.range p, e (C * (p * p)) (a * (((y + p * C * t : ℕ)) : ℤ) ^ 2) =
        e (C * (p * p)) (a * (y : ℤ) ^ 2) * ∑ t ∈ Finset.range p, e p (2 * a * (y : ℤ) * (t : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      have h1 : a * (((y + p * C * t : ℕ)) : ℤ) ^ 2 = (a * (y : ℤ) ^ 2 +
          ((p * C : ℕ) : ℤ) * (2 * a * (y : ℤ) * (t : ℤ))) + ((C * (p * p) : ℕ) : ℤ) * (a * C * (t : ℤ) ^ 2) := by
        push_cast
        ring
      rw [h1, p497_e_period, p497_e_add, p497_e_scale' (C * (p * p)) p (p * C) (by ring)]
    rw [hs, ho]
    by_cases hd : (p : ℤ) ∣ (y : ℤ)
    · rw [if_pos hd, if_pos (hcond.mpr hd)]
    · rw [if_neg hd, if_neg (fun h => hd (hcond.mp h))]
  rw [Finset.sum_congr rfl (fun y _ => hin y),
    p497_range_mul (p * C) p C rfl
      (fun y => e (C * (p * p)) (a * (y : ℤ) ^ 2) * (if (p : ℤ) ∣ (y : ℤ) then (p : ℂ) else 0)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_eq_single 0]
  · have h1 : a * (((0 + p * u : ℕ)) : ℤ) ^ 2 = ((p * p : ℕ) : ℤ) * (a * (u : ℤ) ^ 2) := by
      push_cast
      ring
    have h2 : (p : ℤ) ∣ (((0 + p * u : ℕ)) : ℤ) := ⟨(u : ℤ), by push_cast; ring⟩
    rw [if_pos h2, h1, p497_e_scale' (C * (p * p)) C (p * p) rfl, mul_comm]
  · intro r hr hr0
    have hr' := Finset.mem_range.mp hr
    have h3 : ¬ (p : ℤ) ∣ (((r + p * u : ℕ)) : ℤ) := by
      intro h
      have h4 : p ∣ r := (Nat.dvd_add_left (dvd_mul_right p u)).mp (Int.natCast_dvd_natCast.mp h)
      have h5 := Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) h4
      omega
    rw [if_neg h3, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr hp.pos) h

theorem p497_pp (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) (n : ℕ) :
    p497_G (p ^ n) a = if Even n then (p : ℂ) ^ (n / 2) else (p : ℂ) ^ (n / 2) * p497_G p a := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2a : ¬ (p : ℤ) ∣ 2 * a := by
    intro h
    rcases (hpZ.dvd_mul).mp h with h | h
    · have h1 : p ∣ 2 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h1)
    · exact ha h
  have key : ∀ j : ℕ, p497_G (p ^ (2 * j)) a = (p : ℂ) ^ j ∧
      p497_G (p ^ (2 * j + 1)) a = (p : ℂ) ^ j * p497_G p a := by
    intro j
    induction j with
    | zero =>
      constructor
      · rw [Nat.mul_zero, pow_zero, pow_zero, p497_G_one]
      · rw [Nat.mul_zero, Nat.zero_add, pow_one, pow_zero, one_mul]
    | succ j ih =>
      have h1 : p ^ (2 * (j + 1)) = p ^ (2 * j) * (p * p) := by ring
      have h2 : p ^ (2 * (j + 1) + 1) = p ^ (2 * j + 1) * (p * p) := by ring
      constructor
      · rw [h1, p497_pp_gen p _ hp (pow_ne_zero _ hp.ne_zero) a h2a, ih.1]
        ring
      · rw [h2, p497_pp_gen p _ hp (pow_ne_zero _ hp.ne_zero) a h2a, ih.2]
        ring
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · rw [if_pos (even_two_mul j), Nat.mul_div_cancel_left j (by norm_num : 0 < 2)]
    exact (key j).1
  · have h3 : ¬ Even (2 * j + 1) := by
      intro h
      obtain ⟨r, hr⟩ := h
      omega
    have h4 : (2 * j + 1) / 2 = j := by omega
    rw [if_neg h3, h4]
    exact (key j).2

-- MODULE 6: prime modulus: G(a; p) = (a/p) G(1; p)
theorem p497_prime_aux (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) (b : ZMod p) :
    ∑ X : ZMod p, (ZMod.stdAddChar (N := p)) (b * X ^ 2) =
      ∑ Y : ZMod p, (((quadraticChar (ZMod p) Y : ℤ) : ℂ) + 1) * (ZMod.stdAddChar (N := p)) (b * Y) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun X : ZMod p => X ^ 2) (fun X => (ZMod.stdAddChar (N := p)) (b * X ^ 2))]
  refine Finset.sum_congr rfl (fun Y _ => ?_)
  refine (Finset.sum_eq_card_nsmul (b := (ZMod.stdAddChar (N := p)) (b * Y))
    (fun X hX => by rw [(Finset.mem_filter.mp hX).2])).trans ?_
  rw [nsmul_eq_mul]
  congr 1
  have h2 := quadraticChar_card_sqrts (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp2) Y
  have h5 : ∀ (s t : Finset (ZMod p)), (∀ x, x ∈ s ↔ x ^ 2 = Y) → (∀ x, x ∈ t ↔ x ^ 2 = Y) →
      ((t.card : ℕ) : ℤ) = quadraticChar (ZMod p) Y + 1 →
      ((s.card : ℕ) : ℂ) = ((quadraticChar (ZMod p) Y : ℤ) : ℂ) + 1 := by
    intro s t hs ht h
    have hst : s = t := by
      ext x
      rw [hs, ht]
    subst hst
    have h4 := congrArg (Int.cast : ℤ → ℂ) h
    rw [Int.cast_natCast, Int.cast_add, Int.cast_one] at h4
    exact h4
  refine h5 _ _ (fun x => ?_) (fun x => ?_) h2
  · rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  · rw [Set.mem_toFinset]
    exact Iff.rfl

theorem p497_prime_main (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) (b : ZMod p) (hb : b ≠ 0) :
    ∑ X : ZMod p, (ZMod.stdAddChar (N := p)) (b * X ^ 2) = ((quadraticChar (ZMod p) b : ℤ) : ℂ) *
      ∑ Z : ZMod p, ((quadraticChar (ZMod p) Z : ℤ) : ℂ) * (ZMod.stdAddChar (N := p)) Z := by
  rw [p497_prime_aux p hp2 b]
  have h1 : ∀ Y : ZMod p, (((quadraticChar (ZMod p) Y : ℤ) : ℂ) + 1) * (ZMod.stdAddChar (N := p)) (b * Y) =
      ((quadraticChar (ZMod p) b : ℤ) : ℂ) * (((quadraticChar (ZMod p) (b * Y) : ℤ) : ℂ) * (ZMod.stdAddChar (N := p)) (b * Y))
        + (ZMod.stdAddChar (N := p)) (b * Y) := by
    intro Y
    have hsq : ((quadraticChar (ZMod p) b : ℤ) : ℂ) ^ 2 = 1 := by
      have h := quadraticChar_sq_one hb
      exact_mod_cast h
    rw [map_mul (quadraticChar (ZMod p)) b Y]
    push_cast
    linear_combination (-((quadraticChar (ZMod p) Y : ℤ) : ℂ) * (ZMod.stdAddChar (N := p)) (b * Y)) * hsq
  rw [Finset.sum_congr rfl (fun Y _ => h1 Y), Finset.sum_add_distrib, p497_orth, if_neg hb, add_zero,
    ← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft₀ b hb)
    (fun Y => ((quadraticChar (ZMod p) (b * Y) : ℤ) : ℂ) * (ZMod.stdAddChar (N := p)) (b * Y))
    (fun Z => ((quadraticChar (ZMod p) Z : ℤ) : ℂ) * (ZMod.stdAddChar (N := p)) Z) (fun Y => rfl)

theorem p497_prime (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    p497_G p a = ((jacobiSym a p : ℤ) : ℂ) * p497_G p 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hb : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
  have h1 : ((1 : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_one]
    exact one_ne_zero
  rw [p497_G_zmod, p497_G_zmod, p497_prime_main p hp2 (a : ZMod p) hb, p497_prime_main p hp2 ((1 : ℤ) : ZMod p) h1,
    Int.cast_one, map_one, Int.cast_one, one_mul, ← jacobiSym.legendreSym.to_jacobiSym]
  rfl

-- MODULE 7: coprime moduli: G(a; M N) = G(a N; M) G(a M; N)
theorem p497_crt_inj (M N : ℕ) (h : Nat.Coprime M N) (y z y' z' : ℕ) (hy : y < M) (hy' : y' < M)
    (hmod : (N * y + M * z) % (M * N) = (N * y' + M * z') % (M * N)) : y = y' := by
  have h1 : N * y + M * z ≡ N * y' + M * z' [MOD M] := Nat.ModEq.of_mul_right N hmod
  have h2 : M * z ≡ M * z' [MOD M] :=
    ((Nat.modEq_zero_iff_dvd).mpr (dvd_mul_right M z)).trans ((Nat.modEq_zero_iff_dvd).mpr (dvd_mul_right M z')).symm
  have h3 : N * y ≡ N * y' [MOD M] := Nat.ModEq.add_right_cancel h2 h1
  exact (Nat.ModEq.cancel_left_of_coprime h h3).eq_of_lt_of_lt hy hy'

theorem p497_crt (M N : ℕ) (hM : M ≠ 0) (hN : N ≠ 0) (h : Nat.Coprime M N) (a : ℤ) :
    p497_G (M * N) a = p497_G M (a * N) * p497_G N (a * M) := by
  have : NeZero M := ⟨hM⟩
  have : NeZero N := ⟨hN⟩
  have : NeZero (M * N) := ⟨Nat.mul_ne_zero hM hN⟩
  unfold p497_G
  rw [Finset.sum_mul_sum, ← Finset.sum_product' (Finset.range M) (Finset.range N)
    (fun y z => e M (a * N * (y : ℤ) ^ 2) * e N (a * M * (z : ℤ) ^ 2))]
  symm
  have hmaps : ∀ x ∈ Finset.range M ×ˢ Finset.range N,
      (N * x.1 + M * x.2) % (M * N) ∈ Finset.range (M * N) :=
    fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero (Nat.mul_ne_zero hM hN)))
  have hinj : Set.InjOn (fun x : ℕ × ℕ => (N * x.1 + M * x.2) % (M * N))
      (↑(Finset.range M ×ˢ Finset.range N) : Set (ℕ × ℕ)) := by
    intro x hx x' hx' hxx
    have hx1 := Finset.mem_product.mp (Finset.mem_coe.mp hx)
    have hx1' := Finset.mem_product.mp (Finset.mem_coe.mp hx')
    apply Prod.ext
    · exact p497_crt_inj M N h x.1 x.2 x'.1 x'.2 (Finset.mem_range.mp hx1.1) (Finset.mem_range.mp hx1'.1) hxx
    · refine p497_crt_inj N M h.symm x.2 x.1 x'.2 x'.1 (Finset.mem_range.mp hx1.2) (Finset.mem_range.mp hx1'.2) ?_
      rw [Nat.add_comm (M * x.2), Nat.add_comm (M * x'.2), Nat.mul_comm N M]
      exact hxx
  refine Finset.sum_nbij (fun x : ℕ × ℕ => (N * x.1 + M * x.2) % (M * N)) hmaps hinj ?_ ?_
  · apply Finset.surjOn_of_injOn_of_card_le _ hmaps hinj
    rw [Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range]
  · intro x _
    have hX : e (M * N) (a * ((((N * x.1 + M * x.2) % (M * N) : ℕ)) : ℤ) ^ 2) =
        e (M * N) (a * (((N * x.1 + M * x.2 : ℕ)) : ℤ) ^ 2) := by
      apply p497_e_congr
      rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.natCast_mod, Int.cast_mul, Int.cast_pow,
        Int.cast_natCast]
    have h1 : a * (((N * x.1 + M * x.2 : ℕ)) : ℤ) ^ 2 = ((N : ℤ) * (a * N * (x.1 : ℤ) ^ 2) +
        (M : ℤ) * (a * M * (x.2 : ℤ) ^ 2)) + ((M * N : ℕ) : ℤ) * (2 * a * x.1 * x.2) := by
      push_cast
      ring
    rw [hX, h1, p497_e_period, p497_e_add, p497_e_scale' (M * N) M N rfl,
      p497_e_scale' (M * N) N M (Nat.mul_comm M N)]

-- MODULE 8: G(a; N) = (a/N) G(1; N) for odd N and a coprime to N
theorem p497_jac (N : ℕ) : Odd N → ∀ a : ℤ, IsCoprime a (N : ℤ) →
    p497_G N a = ((jacobiSym a N : ℤ) : ℂ) * p497_G N 1 := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro hodd a hco
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hp2 : p ≠ 2 := by
      intro h2
      obtain ⟨r, hr⟩ := hodd
      obtain ⟨s, hs⟩ := dvd_pow_self p (Nat.pos_iff_ne_zero.mp hn)
      rw [h2] at hs hr
      omega
    have hpd : (p : ℤ) ∣ ((p ^ n : ℕ) : ℤ) := by
      rw [Nat.cast_pow]
      exact dvd_pow_self _ (Nat.pos_iff_ne_zero.mp hn)
    have ha : ¬ (p : ℤ) ∣ a := fun h => hpZ.not_isUnit (hco.isUnit_of_dvd' h hpd)
    have h1 : ¬ (p : ℤ) ∣ (1 : ℤ) := fun h => hpZ.not_isUnit (isUnit_of_dvd_one h)
    have hcp : IsCoprime a (p : ℤ) := by
      rw [Nat.cast_pow] at hco
      exact (IsCoprime.pow_right_iff hn).mp hco
    have hJ := jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp hcp)
    rw [p497_pp p hp hp2 a ha n, p497_pp p hp hp2 1 h1 n, jacobiSym.pow_right]
    by_cases he : Even n
    · have hJn : jacobiSym a p ^ n = 1 := by
        rcases hJ with h | h
        · rw [h, one_pow]
        · rw [h, Even.neg_one_pow he]
      rw [if_pos he, if_pos he, hJn, Int.cast_one, one_mul]
    · have hJn : jacobiSym a p ^ n = jacobiSym a p := by
        rcases hJ with h | h
        · rw [h, one_pow]
        · rw [h, Odd.neg_one_pow (Nat.not_even_iff_odd.mp he)]
      rw [if_neg he, if_neg he, hJn, p497_prime p hp hp2 a ha]
      ring
  | zero =>
    intro h
    obtain ⟨r, hr⟩ := h
    omega
  | one =>
    intro _ a _
    rw [p497_G_one, p497_G_one, jacobiSym.one_right, Int.cast_one, mul_one]
  | coprime A B hA hB hAB ihA ihB =>
    intro hodd a hco
    have hoA : Odd A := (Nat.odd_mul.mp hodd).1
    have hoB : Odd B := (Nat.odd_mul.mp hodd).2
    rw [Nat.cast_mul] at hco
    have hcA : IsCoprime a (A : ℤ) := hco.of_mul_right_left
    have hcB : IsCoprime a (B : ℤ) := hco.of_mul_right_right
    have hBA : IsCoprime (B : ℤ) (A : ℤ) := Nat.isCoprime_iff_coprime.mpr hAB.symm
    have hAB' : IsCoprime (A : ℤ) (B : ℤ) := Nat.isCoprime_iff_coprime.mpr hAB
    rw [p497_crt A B (by omega) (by omega) hAB a, p497_crt A B (by omega) (by omega) hAB 1, one_mul, one_mul,
      ihA hoA (a * B) (hcA.mul_left hBA), ihB hoB (a * A) (hcB.mul_left hAB'), ihA hoA B hBA, ihB hoB A hAB',
      jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_right' a (by omega) (by omega)]
    push_cast
    ring

-- MODULE 9: the two conjuncts
theorem p497_first (p n : ℕ) (a2 a1 a0 h : ℤ) (hp : p.Prime) (hp2 : p ≠ 2) (ha : ¬ ((p : ℤ) ∣ a2))
    (hd : (p : ℤ) ^ n ∣ a1 - 2 * a2 * h) :
    (∑ c ∈ Finset.range (p ^ n), e (p ^ n) (a2 * c ^ 2 + a1 * c + a0)) =
      if Even n then (p : ℂ) ^ (n / 2) * e (p ^ n) (a0 - a2 * h ^ 2)
      else (p : ℂ) ^ (n / 2) * e (p ^ n) (a0 - a2 * h ^ 2) * ∑ c ∈ Finset.range p, e p (a2 * c ^ 2) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hd' : ((p ^ n : ℕ) : ℤ) ∣ a1 - 2 * a2 * h := by
    rw [Nat.cast_pow]
    exact hd
  rw [p497_square (p ^ n) a2 a1 a0 h hd', p497_pp p hp hp2 a2 ha n]
  by_cases he : Even n
  · rw [if_pos he, if_pos he, mul_comm]
  · rw [if_neg he, if_neg he]
    unfold p497_G
    ring

theorem p497_second (N : ℕ) (a2 a1 a0 h : ℤ) (hodd : Odd N) (hco : IsCoprime a2 (N : ℤ))
    (hd : (N : ℤ) ∣ a1 - 2 * a2 * h) :
    (∑ c ∈ Finset.range N, e N (a2 * c ^ 2 + a1 * c + a0)) =
      eps N * ((jacobiSym a2 N : ℤ) : ℂ) * (Real.sqrt N : ℂ) * e N (a0 - a2 * h ^ 2) := by
  obtain ⟨m, rfl⟩ := hodd
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  rw [p497_square (2 * m + 1) a2 a1 a0 h hd, p497_jac (2 * m + 1) ⟨m, rfl⟩ a2 hco, p497_sign m]
  ring

end Mo377333Corrected

open OMA.S_mo_377333 Mo377333Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_377333.main := by
  constructor
  · intro p n a2 a1 a0 h hp hp2 ha _ hd
    exact p497_first p n a2 a1 a0 h hp hp2 ha hd
  · intro N a2 a1 a0 h hodd hco hd
    exact p497_second N a2 a1 a0 h hodd hco hd
