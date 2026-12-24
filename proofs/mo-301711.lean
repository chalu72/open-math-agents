import OMAStatements.S_mo_301711

import Mathlib

/-!
# MathOverflow 301711 with A > 0: bounded Abel means do not bound the partial sums

Take a(n) = (-1)^⌊√n⌋ and A = 1/4.
Partial sums: with k = ⌊√n⌋ and r = n - k², S(n) = a(0) + ... + a(n) = (-1)^k (r + 1 - k) (`p310S`, `p310_dS`),
and twice the second sums are W(n) = (-1)^k ((r+1)(r+2-2k) - 2k) with |W(n)| ≤ 8(n+1) (`p310W`, `p310_dW`,
`p310_W_bound`).
Hypothesis: for 0 < q < 1, two summations by parts (`p310_tele`) give Σ_{n≥1} a(n) q^n = (1-q)²G/2 - 1 with
G = Σ W(n) q^n and |G| ≤ 8/(1-q)², so the series is bounded by 5 for all y > 0 (`p310_F_bound`, `p310_hyp`);
in particular it is O(y^(-A)) as y → 0⁺ for every A > 0.
Conclusion: Σ_{1 ≤ n ≤ m⁴} a(n) = S(m⁴) - 1 with S(m⁴) = (-1)^(m²)(1 - m²), of absolute value ≥ m² - 2, while
x^(1/4) = m at x = m⁴ (`p310_partial`, `p310_S_fourth`, `p310_big`, `p310_concl`). So the partial sums are not
O(x^(1/4)).
-/

namespace Mo301711Corrected
open OMA.S_mo_301711

-- Counterexample: a n = (-1)^(Nat.sqrt n), A = 1/4.
-- p310S n = sum of a over 0..n, p310W n = twice the second sums; both are explicit.
noncomputable def p310A (n : ℕ) : ℝ := (-1 : ℝ) ^ (Nat.sqrt n)

noncomputable def p310S (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (Nat.sqrt n) * ((n : ℝ) - (Nat.sqrt n : ℝ) ^ 2 + 1 - (Nat.sqrt n : ℝ))

noncomputable def p310W (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (Nat.sqrt n) *
    (((n : ℝ) - (Nat.sqrt n : ℝ) ^ 2 + 1) * ((n : ℝ) - (Nat.sqrt n : ℝ) ^ 2 + 2 - 2 * (Nat.sqrt n : ℝ))
      - 2 * (Nat.sqrt n : ℝ))

theorem p310_sqrt_succ (n : ℕ) :
    Nat.sqrt (n + 1) = Nat.sqrt n ∨
      (Nat.sqrt (n + 1) = Nat.sqrt n + 1 ∧ n + 1 = (Nat.sqrt n + 1) * (Nat.sqrt n + 1)) := by
  have h1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  rcases Nat.lt_or_ge (n + 1) ((Nat.sqrt n + 1) * (Nat.sqrt n + 1)) with h | h
  · left
    exact (Nat.eq_sqrt.mpr ⟨Nat.le_succ_of_le h1, h⟩).symm
  · right
    have h3 : n + 1 = (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.le_antisymm h2 h
    refine ⟨?_, h3⟩
    have h4 := Nat.sqrt_eq (Nat.sqrt n + 1)
    rw [← h3] at h4
    exact h4

theorem p310_sqrt_zero : Nat.sqrt 0 = 0 := by
  exact Nat.sqrt_eq 0

theorem p310_S_zero : p310S 0 = 1 := by
  unfold p310S
  rw [p310_sqrt_zero]
  norm_num

theorem p310_W_zero : p310W 0 = 2 := by
  unfold p310W
  rw [p310_sqrt_zero]
  norm_num

theorem p310_dS (n : ℕ) : p310S (n + 1) - p310S n = p310A (n + 1) := by
  unfold p310S p310A
  rcases p310_sqrt_succ n with h | ⟨h, h3⟩
  · rw [h]
    push_cast
    ring
  · rw [h]
    have h5 : (n : ℝ) + 1 = ((Nat.sqrt n : ℝ) + 1) * ((Nat.sqrt n : ℝ) + 1) := by
      exact_mod_cast h3
    push_cast
    linear_combination (-2 * (-1 : ℝ) ^ (Nat.sqrt n)) * h5

theorem p310_dW (n : ℕ) : p310W (n + 1) - p310W n = 2 * p310S (n + 1) := by
  unfold p310W p310S
  rcases p310_sqrt_succ n with h | ⟨h, h3⟩
  · rw [h]
    push_cast
    ring
  · rw [h]
    have h5 : (n : ℝ) + 1 = ((Nat.sqrt n : ℝ) + 1) * ((Nat.sqrt n : ℝ) + 1) := by
      exact_mod_cast h3
    push_cast
    linear_combination
      (-2 * (-1 : ℝ) ^ (Nat.sqrt n) *
        ((n : ℝ) - (Nat.sqrt n : ℝ) ^ 2 - 2 * (Nat.sqrt n : ℝ) + 1)) * h5

theorem p310_bound_aux (k r : ℝ) (hk : 0 ≤ k) (hr0 : 0 ≤ r) (hr : r ≤ 2 * k) :
    |(r + 1) * (r + 2 - 2 * k) - 2 * k| ≤ 8 * (k ^ 2 + r + 1) := by
  have hr1 : (0 : ℝ) ≤ r + 1 := by linarith
  have hr2 : (0 : ℝ) ≤ 2 * k - r := by linarith
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg hr1 hr0, mul_nonneg hk hr2, sq_nonneg (2 * k - 1)]
  · nlinarith [mul_nonneg hr1 hr2, sq_nonneg k]

theorem p310_W_bound (n : ℕ) : |p310W n| ≤ 8 * ((n : ℝ) + 1) := by
  have h0 : (0 : ℝ) ≤ (Nat.sqrt n : ℝ) := Nat.cast_nonneg _
  have h1 : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by
    exact_mod_cast Nat.sqrt_le' n
  have h2 : (n : ℝ) ≤ (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) + (Nat.sqrt n : ℝ) + (Nat.sqrt n : ℝ) := by
    exact_mod_cast Nat.sqrt_le_add n
  have h3 : (0 : ℝ) ≤ (n : ℝ) - (Nat.sqrt n : ℝ) ^ 2 := by linarith
  have h4 : (n : ℝ) - (Nat.sqrt n : ℝ) ^ 2 ≤ 2 * (Nat.sqrt n : ℝ) := by nlinarith [h2]
  have h := p310_bound_aux (Nat.sqrt n : ℝ) ((n : ℝ) - (Nat.sqrt n : ℝ) ^ 2) h0 h3 h4
  unfold p310W
  rw [abs_mul, abs_neg_one_pow, one_mul]
  exact h.trans (le_of_eq (by ring))

-- Summation by parts in the form of a telescoping identity.
theorem p310_tele (u : ℕ → ℝ) (q G : ℝ) (h : HasSum (fun n : ℕ => u n * q ^ n) G) :
    HasSum (fun n : ℕ => (u (n + 1) - u n) * q ^ (n + 1)) ((1 - q) * G - u 0) := by
  have h2 := (hasSum_nat_add_iff' (f := fun n : ℕ => u n * q ^ n) 1).mpr h
  have h1 : HasSum (fun n : ℕ => u (n + 1) * q ^ (n + 1)) (G - u 0) := by
    have h0 : G - ∑ i ∈ Finset.range 1, u i * q ^ i = G - u 0 := by
      rw [Finset.sum_range_one, pow_zero, mul_one]
    rw [← h0]
    exact h2
  have h3 : HasSum (fun n : ℕ => u n * q ^ n * q) (G * q) := h.mul_right q
  have h5 : (fun n : ℕ => (u (n + 1) - u n) * q ^ (n + 1)) =
      (fun n : ℕ => u (n + 1) * q ^ (n + 1) - u n * q ^ n * q) := by
    funext n
    ring
  have h6 : (1 - q) * G - u 0 = G - u 0 - G * q := by ring
  rw [h5, h6]
  exact h1.sub h3

-- The series is bounded: F = (1 - q)^2 * G / 2 - 1 with G the generating function of p310W.
theorem p310_F_bound (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    |∑' n : ℕ, p310A (n + 1) * q ^ (n + 1)| ≤ 5 := by
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hq0]
    exact hq1
  have hne : (1 - q) ≠ 0 := by
    have hpos : 0 < 1 - q := by linarith
    exact hpos.ne'
  have hd : (1 - q) * (1 - q)⁻¹ = 1 := mul_inv_cancel₀ hne
  have hB1 : HasSum (fun n : ℕ => (n : ℝ) * q ^ n) (q / (1 - q) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hq
  have hB2 : HasSum (fun n : ℕ => q ^ n) (1 - q)⁻¹ := hasSum_geometric_of_lt_one hq0.le hq1
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, B = q / (1 - q) ^ 2 + (1 - q)⁻¹ := ⟨_, rfl⟩
  have hB : HasSum (fun n : ℕ => 8 * ((n : ℝ) * q ^ n + q ^ n)) (8 * B) := by
    rw [hBd]
    exact (hB1.add hB2).mul_left 8
  have hBv : (1 - q) ^ 2 * B = 1 := by
    rw [hBd, div_eq_mul_inv, ← inv_pow]
    generalize (1 - q)⁻¹ = d at hd ⊢
    linear_combination (q * ((1 - q) * d + 1) + (1 - q)) * hd
  have hWn : ∀ n : ℕ, ‖p310W n * q ^ n‖ ≤ 8 * ((n : ℝ) * q ^ n + q ^ n) := by
    intro n
    have hp : 0 ≤ q ^ n := pow_nonneg hq0.le n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_right (p310_W_bound n) hp).trans (le_of_eq (by ring))
  have hWs : Summable (fun n : ℕ => p310W n * q ^ n) := Summable.of_norm_bounded hB.summable hWn
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ∑' n : ℕ, p310W n * q ^ n := ⟨_, rfl⟩
  have hGw : |G| ≤ 8 * B := by
    have h0 := tsum_of_norm_bounded hB hWn
    rw [Real.norm_eq_abs, ← hG] at h0
    exact h0
  have hW : HasSum (fun n : ℕ => p310W n * q ^ n) G := by
    rw [hG]
    exact hWs.hasSum
  have h1 : HasSum (fun n : ℕ => (p310W (n + 1) - p310W n) * q ^ (n + 1))
      ((1 - q) * G - p310W 0) := p310_tele p310W q G hW
  have hS1 : HasSum (fun n : ℕ => p310S (n + 1) * q ^ (n + 1)) (((1 - q) * G - 2) / 2) := by
    have h2 : HasSum (fun n : ℕ => (p310W (n + 1) - p310W n) * q ^ (n + 1) / 2)
        (((1 - q) * G - p310W 0) / 2) := h1.div_const 2
    have h3 : (fun n : ℕ => (p310W (n + 1) - p310W n) * q ^ (n + 1) / 2) =
        (fun n : ℕ => p310S (n + 1) * q ^ (n + 1)) := by
      funext n
      rw [p310_dW]
      ring
    rw [h3, p310_W_zero] at h2
    exact h2
  have hS : HasSum (fun n : ℕ => p310S n * q ^ n) ((1 - q) * G / 2) := by
    have h4 : (1 - q) * G / 2 - ∑ i ∈ Finset.range 1, p310S i * q ^ i = ((1 - q) * G - 2) / 2 := by
      rw [Finset.sum_range_one, pow_zero, mul_one, p310_S_zero]
      ring
    have hX : HasSum (fun n : ℕ => p310S (n + 1) * q ^ (n + 1))
        ((1 - q) * G / 2 - ∑ i ∈ Finset.range 1, p310S i * q ^ i) := by
      rw [h4]
      exact hS1
    exact (hasSum_nat_add_iff' (f := fun n : ℕ => p310S n * q ^ n) 1).mp hX
  have h5 : HasSum (fun n : ℕ => (p310S (n + 1) - p310S n) * q ^ (n + 1))
      ((1 - q) * ((1 - q) * G / 2) - p310S 0) := p310_tele p310S q ((1 - q) * G / 2) hS
  have hA : HasSum (fun n : ℕ => p310A (n + 1) * q ^ (n + 1))
      ((1 - q) * ((1 - q) * G / 2) - 1) := by
    have h6 : (fun n : ℕ => (p310S (n + 1) - p310S n) * q ^ (n + 1)) =
        (fun n : ℕ => p310A (n + 1) * q ^ (n + 1)) := by
      funext n
      rw [p310_dS]
    rw [h6, p310_S_zero] at h5
    exact h5
  rw [hA.tsum_eq]
  have hsq : 0 ≤ (1 - q) ^ 2 := sq_nonneg _
  have hGw' := abs_le.mp hGw
  have u1 : (1 - q) ^ 2 * G ≤ 8 := by
    have h7 := mul_le_mul_of_nonneg_left hGw'.2 hsq
    calc (1 - q) ^ 2 * G ≤ (1 - q) ^ 2 * (8 * B) := h7
      _ = 8 * ((1 - q) ^ 2 * B) := by ring
      _ = 8 := by rw [hBv, mul_one]
  have u2 : -8 ≤ (1 - q) ^ 2 * G := by
    have h7 := mul_le_mul_of_nonneg_left hGw'.1 hsq
    calc (-8 : ℝ) = -(8 * ((1 - q) ^ 2 * B)) := by rw [hBv, mul_one]
      _ = (1 - q) ^ 2 * -(8 * B) := by ring
      _ ≤ (1 - q) ^ 2 * G := h7
  have e : (1 - q) * ((1 - q) * G / 2) - 1 = (1 - q) ^ 2 * G / 2 - 1 := by ring
  rw [e, abs_le]
  constructor <;> linarith

theorem p310_norm (n : ℕ) : ‖((p310A n : ℝ) : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  unfold p310A
  exact abs_neg_one_pow _

theorem p310_term (y : ℝ) (n : ℕ) :
    ((p310A (n + 1) : ℝ) : ℂ) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (y : ℂ))) =
      ((p310A (n + 1) * Real.exp (-y) ^ (n + 1) : ℝ) : ℂ) := by
  have h1 : Real.exp (-y) ^ (n + 1) = Real.exp (-(((n + 1 : ℕ) : ℝ) * y)) := by
    rw [← Real.exp_nat_mul, mul_neg]
  rw [h1, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_natCast]

-- The hypothesis of the statement holds for every A > 0 (the series is bounded near 0).
theorem p310_hyp (A : ℝ) (hA : 0 < A) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun y : ℝ => ∑' n : ℕ, ((p310A (n + 1) : ℝ) : ℂ) *
        Complex.exp (-(((n + 1 : ℕ) : ℂ) * (y : ℂ))))
      (fun y : ℝ => y ^ (-A)) := by
  refine Asymptotics.IsBigO.of_bound 5 ?_
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)] with y hy1 hy0
  have hy1' : y < 1 := hy1
  have hy0' : 0 < y := hy0
  have hq0 : 0 < Real.exp (-y) := Real.exp_pos _
  have hq1 : Real.exp (-y) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hF : (∑' n : ℕ, ((p310A (n + 1) : ℝ) : ℂ) *
      Complex.exp (-(((n + 1 : ℕ) : ℂ) * (y : ℂ)))) =
      ((∑' n : ℕ, p310A (n + 1) * Real.exp (-y) ^ (n + 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr (fun n => p310_term y n)
  show ‖∑' n : ℕ, ((p310A (n + 1) : ℝ) : ℂ) *
      Complex.exp (-(((n + 1 : ℕ) : ℂ) * (y : ℂ)))‖ ≤ 5 * ‖y ^ (-A)‖
  have h1 := p310_F_bound (Real.exp (-y)) hq0 hq1
  have h2 : (1 : ℝ) ≤ y ^ (-A) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy0' hy1'.le (by linarith)
  have h3 : (0 : ℝ) ≤ y ^ (-A) := by linarith
  rw [hF, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h3]
  linarith

-- Partial sums over 1..N.
theorem p310_partial (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((p310A n : ℝ) : ℂ) = ((p310S N - 1 : ℝ) : ℂ) := by
  induction N with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, p310_S_zero, sub_self,
      Complex.ofReal_zero]
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), ih, ← p310_dS N]
    push_cast
    ring

theorem p310_S_fourth (m : ℕ) :
    p310S (m * m * (m * m)) = (-1 : ℝ) ^ (m * m) * (1 - (m : ℝ) ^ 2) := by
  unfold p310S
  rw [Nat.sqrt_eq (m * m)]
  push_cast
  ring

theorem p310_big (m : ℕ) : (m : ℝ) ^ 2 - 2 ≤ |p310S (m * m * (m * m)) - 1| := by
  rw [p310_S_fourth]
  rcases neg_one_pow_eq_or ℝ (m * m) with h | h
  · rw [h]
    have h1 : (1 : ℝ) * (1 - (m : ℝ) ^ 2) - 1 = -((m : ℝ) ^ 2) := by ring
    rw [h1, abs_neg]
    linarith [le_abs_self ((m : ℝ) ^ 2)]
  · rw [h]
    have h1 : (-1 : ℝ) * (1 - (m : ℝ) ^ 2) - 1 = (m : ℝ) ^ 2 - 2 := by ring
    rw [h1]
    exact le_abs_self _

-- The conclusion fails at x = m^4: the partial sum has size about m^2, while x^(1/4) = m.
theorem p310_concl
    (hbig : Asymptotics.IsBigO Filter.atTop
      (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((p310A n : ℝ) : ℂ))
      (fun x : ℝ => x ^ (((4 : ℕ) : ℝ)⁻¹))) : False := by
  obtain ⟨C, hC⟩ := hbig.bound
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hC
  obtain ⟨m, hm⟩ := exists_nat_gt (max X (|C| + 2))
  have hmX : X < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
  have hmC : |C| + 2 < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have hm2 : (2 : ℝ) < (m : ℝ) := by linarith
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by linarith
  have hxe : ((m * m * (m * m) : ℕ) : ℝ) = (m : ℝ) ^ 4 := by
    push_cast
    ring
  have hxge : X ≤ ((m * m * (m * m) : ℕ) : ℝ) := by
    rw [hxe]
    have h4 : (m : ℝ) ≤ (m : ℝ) ^ 4 := le_self_pow₀ hm1 (by norm_num)
    linarith
  have h2 : ‖∑ n ∈ Finset.Icc 1 ⌊((m * m * (m * m) : ℕ) : ℝ)⌋₊, ((p310A n : ℝ) : ℂ)‖ ≤
      C * ‖((m * m * (m * m) : ℕ) : ℝ) ^ (((4 : ℕ) : ℝ)⁻¹)‖ := hX _ hxge
  rw [Nat.floor_natCast, p310_partial, Complex.norm_real, hxe,
    Real.pow_rpow_inv_natCast hm0 (by norm_num : (4 : ℕ) ≠ 0), Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hm0] at h2
  have h3 := p310_big m
  have h4 : C * (m : ℝ) ≤ |C| * (m : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self C) hm0
  have h5 : |C| * (m : ℝ) ≤ ((m : ℝ) - 2) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hm0
  nlinarith [h2, h3, h4, h5, hm2]

end Mo301711Corrected

open OMA.S_mo_301711 Mo301711Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301711.main) := by
  intro h
  have hpos : (0 : ℝ) < ((4 : ℕ) : ℝ)⁻¹ := by norm_num
  have hbig := h (fun n => ((p310A n : ℝ) : ℂ)) (((4 : ℕ) : ℝ)⁻¹) hpos
    (fun n _ => p310_norm n) (p310_hyp _ hpos)
  exact p310_concl hbig
