import OMAStatements.S_oeis_a369435

import Mathlib

/-!
# oeis-a369435: A(n, n) = (n + 1) A321189(n) and the four conjectured formulae of the comment section

With D = 1 + k − k·exp and F = exp·D⁻¹: F = exp + k·F·(exp − 1) gives (2); F·((k+1)e^{kt} − k e^{(k+1)t}) = e^{(k+1)t}
gives (3). F = Σ_j k^j exp (exp − 1)^j gives A(n, k) = Σ_j j! S2(n+1, j+1) k^j; in the falling-factorial basis this is
A(n, m) = Σ_k C(m, k) B(n, k), which is (4b), and forward differences give (4a). A(i, x) is i! times a monic
polynomial of degree i, so the determinant is a Vandermonde determinant times Π i!, which gives (1).
-/

namespace OeisA369435Corrected
open OMA.S_oeis_a369435

-- MODULE 0: the e.g.f. identity, conjuncts (2) and (3)
noncomputable def p562_D (k : ℕ) : PowerSeries ℚ :=
  1 + (k : PowerSeries ℚ) - (k : PowerSeries ℚ) * PowerSeries.exp ℚ

noncomputable def p562_F (k : ℕ) : PowerSeries ℚ := PowerSeries.exp ℚ * (p562_D k)⁻¹

theorem p562_A_eq (n k : ℕ) : A n k = (n.factorial : ℚ) * PowerSeries.coeff n (p562_F k) := rfl

theorem p562_natC (k : ℕ) : (k : PowerSeries ℚ) = PowerSeries.C (k : ℚ) :=
  (map_natCast (PowerSeries.C (R := ℚ)) k).symm

theorem p562_constD (k : ℕ) : PowerSeries.constantCoeff (p562_D k) = 1 := by
  unfold p562_D
  rw [map_sub, map_add, map_mul, map_one, map_natCast, PowerSeries.constantCoeff_exp]
  ring

theorem p562_FD (k : ℕ) : p562_F k * p562_D k = PowerSeries.exp ℚ := by
  unfold p562_F
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [p562_constD]; exact one_ne_zero), mul_one]

theorem p562_Frec (k : ℕ) : p562_F k =
    PowerSeries.exp ℚ + PowerSeries.C (k : ℚ) * (p562_F k * (PowerSeries.exp ℚ - 1)) := by
  have h := p562_FD k
  unfold p562_D at h
  rw [p562_natC] at h
  linear_combination h

theorem p562_cexp (n : ℕ) : PowerSeries.coeff n (PowerSeries.exp ℚ) = 1 / (n.factorial : ℚ) := by
  rw [PowerSeries.coeff_exp]
  rfl

theorem p562_cu (j : ℕ) : PowerSeries.coeff j (PowerSeries.exp ℚ - 1) =
    if j = 0 then 0 else 1 / (j.factorial : ℚ) := by
  rw [map_sub, p562_cexp, PowerSeries.coeff_one]
  split_ifs with h
  · rw [h, Nat.factorial_zero, Nat.cast_one]
    norm_num
  · rw [sub_zero]

theorem p562_crec (k n : ℕ) : PowerSeries.coeff n (p562_F k) = 1 / (n.factorial : ℚ) +
    (k : ℚ) * ∑ i ∈ Finset.range n,
      PowerSeries.coeff i (p562_F k) * (1 / ((n - i).factorial : ℚ)) := by
  have h := congrArg (PowerSeries.coeff n) (p562_Frec k)
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, p562_cexp,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ] at h
  try dsimp only at h
  rw [p562_cu (n - n), if_pos (Nat.sub_self n), mul_zero, add_zero] at h
  rw [h]
  refine congrArg (fun z => 1 / (n.factorial : ℚ) + (k : ℚ) * z) (Finset.sum_congr rfl ?_)
  intro i hi
  rw [p562_cu, if_neg (by have := Finset.mem_range.mp hi; omega)]

theorem p562_chf (n i : ℕ) (h : i ≤ n) :
    (n.factorial : ℚ) * (1 / ((n - i).factorial : ℚ)) = (n.choose i : ℚ) * (i.factorial : ℚ) := by
  have h2 : ((n - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have e : (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  rw [← e, mul_one_div, mul_div_assoc, div_self h2, mul_one]

theorem p562_c2 (k n : ℕ) :
    A n k = 1 + (k : ℚ) * ∑ i ∈ Finset.range n, (n.choose i : ℚ) * A i k := by
  have hf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [p562_A_eq]
  rw [p562_crec k n, mul_add, mul_one_div_cancel hf, mul_left_comm, Finset.mul_sum]
  refine congrArg (fun z => 1 + (k : ℚ) * z) (Finset.sum_congr rfl ?_)
  intro i hi
  rw [mul_left_comm, p562_chf n i (by have := Finset.mem_range.mp hi; omega)]
  ring

theorem p562_A0 (k : ℕ) : A 0 k = 1 := by
  rw [p562_c2, Finset.sum_range_zero, mul_zero, add_zero]

theorem p562_A1 (k : ℕ) : A 1 k = (k : ℚ) + 1 := by
  rw [p562_c2, Finset.sum_range_one, p562_A0, Nat.choose_zero_right, Nat.cast_one]
  ring

theorem p562_F3 (k : ℕ) : p562_F k *
    (PowerSeries.C ((k : ℚ) + 1) * PowerSeries.rescale (k : ℚ) (PowerSeries.exp ℚ) -
      PowerSeries.C (k : ℚ) * PowerSeries.rescale ((k : ℚ) + 1) (PowerSeries.exp ℚ)) =
    PowerSeries.rescale ((k : ℚ) + 1) (PowerSeries.exp ℚ) := by
  have h := p562_FD k
  unfold p562_D at h
  rw [p562_natC] at h
  have h1 := PowerSeries.exp_mul_exp_eq_exp_add (A := ℚ) (k : ℚ) 1
  rw [PowerSeries.rescale_one, RingHom.id_apply] at h1
  have hC : PowerSeries.C ((k : ℚ) + 1) = PowerSeries.C (k : ℚ) + 1 := by rw [map_add, map_one]
  rw [hC]
  linear_combination PowerSeries.rescale (k : ℚ) (PowerSeries.exp ℚ) * h +
    (p562_F k * PowerSeries.C (k : ℚ) + 1) * h1

theorem p562_w (k j : ℕ) : PowerSeries.coeff j
    (PowerSeries.C ((k : ℚ) + 1) * PowerSeries.rescale (k : ℚ) (PowerSeries.exp ℚ) -
      PowerSeries.C (k : ℚ) * PowerSeries.rescale ((k : ℚ) + 1) (PowerSeries.exp ℚ)) =
    (((k : ℚ) + 1) * (k : ℚ) ^ j - (k : ℚ) * ((k : ℚ) + 1) ^ j) * (1 / (j.factorial : ℚ)) := by
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_rescale, p562_cexp]
  ring

theorem p562_c3gen (k n : ℕ) : ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i (p562_F k) *
    ((((k : ℚ) + 1) * (k : ℚ) ^ (n - i) - (k : ℚ) * ((k : ℚ) + 1) ^ (n - i)) *
      (1 / ((n - i).factorial : ℚ))) = ((k : ℚ) + 1) ^ n * (1 / (n.factorial : ℚ)) := by
  have h := congrArg (PowerSeries.coeff n) (p562_F3 k)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_rescale, p562_cexp] at h
  rw [← h]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [p562_w]

theorem p562_c3 (k n : ℕ) (hn : 1 < n) :
    A n k = ((k : ℚ) + 1) ^ n + (k : ℚ) * ∑ i ∈ Finset.range (n - 1),
      (n.choose i : ℚ) * A i k *
        (((k : ℚ) + 1) ^ (n - i) - ((k : ℚ) + 1) * (k : ℚ) ^ (n - 1 - i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h := p562_c3gen k (m + 2)
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at h
  have e1 : m + 2 - (m + 1) = 1 := by omega
  have e2 : m + 2 - (m + 2) = 0 := by omega
  have e3 : m + 2 - 1 = m + 1 := by omega
  rw [e1, e2] at h
  simp only [Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, pow_zero, pow_one] at h
  rw [e3]
  simp only [p562_A_eq]
  have hf : ((m + 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ht : ((m + 2).factorial : ℚ) * (1 / ((m + 2).factorial : ℚ)) = 1 := mul_one_div_cancel hf
  have hs : (k : ℚ) * ∑ i ∈ Finset.range (m + 1),
      ((m + 2).choose i : ℚ) * ((i.factorial : ℚ) * PowerSeries.coeff i (p562_F k)) *
        (((k : ℚ) + 1) ^ (m + 2 - i) - ((k : ℚ) + 1) * (k : ℚ) ^ (m + 1 - i)) =
      -((m + 2).factorial : ℚ) * ∑ i ∈ Finset.range (m + 1), PowerSeries.coeff i (p562_F k) *
        ((((k : ℚ) + 1) * (k : ℚ) ^ (m + 2 - i) - (k : ℚ) * ((k : ℚ) + 1) ^ (m + 2 - i)) *
          (1 / ((m + 2 - i).factorial : ℚ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi' : i ≤ m := by have := Finset.mem_range.mp hi; omega
    have e4 : m + 2 - i = (m + 1 - i) + 1 := by omega
    have hc := p562_chf (m + 2) i (by omega)
    rw [e4] at hc ⊢
    linear_combination (PowerSeries.coeff i (p562_F k) *
      (((k : ℚ) + 1) * (k : ℚ) ^ (m + 1 - i + 1) - (k : ℚ) * ((k : ℚ) + 1) ^ (m + 1 - i + 1))) * hc
  rw [hs]
  linear_combination ((m + 2).factorial : ℚ) * h + (((k : ℚ) + 1) ^ (m + 2)) * ht

theorem p562_c3all (k n : ℕ) : (n < 2 → A n k = ((k : ℚ) + 1) ^ n) ∧ (1 < n →
    A n k = ((k : ℚ) + 1) ^ n + (k : ℚ) * ∑ i ∈ Finset.range (n - 1),
      (n.choose i : ℚ) * A i k *
        (((k : ℚ) + 1) ^ (n - i) - ((k : ℚ) + 1) * (k : ℚ) ^ (n - 1 - i))) := by
  refine ⟨fun h => ?_, p562_c3 k n⟩
  interval_cases n
  · rw [p562_A0, pow_zero]
  · rw [p562_A1, pow_one]

-- MODULE 1: the Stirling form A(n,k) = sum_j j! S2(n+1,j+1) k^j
noncomputable def p562_G (j : ℕ) : PowerSeries ℚ := PowerSeries.exp ℚ * (PowerSeries.exp ℚ - 1) ^ j

theorem p562_Xu : (PowerSeries.X : PowerSeries ℚ) ∣ PowerSeries.exp ℚ - 1 := by
  rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_exp, map_one, sub_self]

theorem p562_geo (k : ℕ) (N : ℕ) : p562_F k =
    ∑ j ∈ Finset.range N, PowerSeries.C (k : ℚ) ^ j * p562_G j +
      PowerSeries.C (k : ℚ) ^ N * ((PowerSeries.exp ℚ - 1) ^ N * p562_F k) := by
  induction N with
  | zero => rw [Finset.sum_range_zero, pow_zero, pow_zero, one_mul, one_mul, zero_add]
  | succ N ih =>
    rw [Finset.sum_range_succ,
      show p562_G N = PowerSeries.exp ℚ * (PowerSeries.exp ℚ - 1) ^ N from rfl]
    linear_combination ih +
      (PowerSeries.C (k : ℚ) ^ N * (PowerSeries.exp ℚ - 1) ^ N) * p562_Frec k

theorem p562_cF (k n : ℕ) : PowerSeries.coeff n (p562_F k) =
    ∑ j ∈ Finset.range (n + 1), (k : ℚ) ^ j * PowerSeries.coeff n (p562_G j) := by
  have hX : (PowerSeries.X : PowerSeries ℚ) ^ (n + 1) ∣
      PowerSeries.C (k : ℚ) ^ (n + 1) * ((PowerSeries.exp ℚ - 1) ^ (n + 1) * p562_F k) :=
    ((pow_dvd_pow_of_dvd p562_Xu (n + 1)).mul_right (p562_F k)).mul_left _
  have h0 := PowerSeries.X_pow_dvd_iff.mp hX n (Nat.lt_succ_self n)
  have h := congrArg (PowerSeries.coeff n) (p562_geo k (n + 1))
  rw [map_add, h0, add_zero, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [← map_pow, PowerSeries.coeff_C_mul]

theorem p562_der (j : ℕ) : PowerSeries.derivative ℚ (p562_G (j + 1)) =
    PowerSeries.C ((j : ℚ) + 1 + 1) * p562_G (j + 1) + PowerSeries.C ((j : ℚ) + 1) * p562_G j := by
  unfold p562_G
  rw [Derivation.leibniz, PowerSeries.derivative_pow, map_sub, PowerSeries.derivative_exp,
    PowerSeries.derivative_one, sub_zero, Nat.add_sub_cancel, smul_eq_mul, smul_eq_mul,
    Nat.cast_add, Nat.cast_one, p562_natC, map_add, map_add, map_one]
  ring

theorem p562_Grec (n j : ℕ) : PowerSeries.coeff (n + 1) (p562_G (j + 1)) * ((n : ℚ) + 1) =
    ((j : ℚ) + 1 + 1) * PowerSeries.coeff n (p562_G (j + 1)) +
      ((j : ℚ) + 1) * PowerSeries.coeff n (p562_G j) := by
  have h := congrArg (PowerSeries.coeff n) (p562_der j)
  rw [PowerSeries.coeff_derivative, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at h
  exact h

theorem p562_G0 (n : ℕ) : PowerSeries.coeff n (p562_G 0) = 1 / (n.factorial : ℚ) := by
  unfold p562_G
  rw [pow_zero, mul_one, p562_cexp]

theorem p562_Gz (j : ℕ) : PowerSeries.coeff 0 (p562_G (j + 1)) = 0 := by
  unfold p562_G
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, map_sub,
    PowerSeries.constantCoeff_exp, map_one, sub_self, zero_pow (Nat.succ_ne_zero j), mul_zero]

theorem p562_T : ∀ n j : ℕ, (n.factorial : ℚ) * PowerSeries.coeff n (p562_G j) =
    (j.factorial : ℚ) * (Nat.stirlingSecond (n + 1) (j + 1) : ℚ)
  | 0, 0 => by
    rw [p562_G0, Nat.stirlingSecond_self, Nat.factorial_zero, Nat.cast_one]
    norm_num
  | 0, j + 1 => by
    rw [p562_Gz, Nat.stirlingSecond_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, mul_zero]
  | n + 1, 0 => by
    rw [p562_G0, Nat.stirlingSecond_one_right, Nat.factorial_zero, Nat.cast_one, mul_one,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  | n + 1, j + 1 => by
    have h1 := p562_T n (j + 1)
    have h2 := p562_T n j
    have h3 := p562_Grec n j
    rw [Nat.factorial_succ j] at h1
    rw [Nat.stirlingSecond_succ_succ (n + 1) (j + 1), Nat.factorial_succ n, Nat.factorial_succ j]
    push_cast at h1 ⊢
    linear_combination (n.factorial : ℚ) * h3 + ((j : ℚ) + 2) * h1 + ((j : ℚ) + 1) * h2

theorem p562_S (n k : ℕ) : A n k = ∑ j ∈ Finset.range (n + 1),
    ((j.factorial : ℚ) * (Nat.stirlingSecond (n + 1) (j + 1) : ℚ)) * (k : ℚ) ^ j := by
  rw [p562_A_eq, p562_cF, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [mul_left_comm, p562_T]
  ring

-- MODULE 2: powers in the falling factorial basis, binomial transform, conjuncts (4a) and (4b)
theorem p562_hd (m j : ℕ) :
    m * m.descFactorial j = m.descFactorial (j + 1) + j * m.descFactorial j := by
  rw [Nat.descFactorial_succ]
  by_cases h : j ≤ m
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    ring
  · rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_eq_zero_of_lt (by omega)]
    simp only [mul_zero, add_zero]

theorem p562_powd (m : ℕ) : ∀ i : ℕ,
    m ^ i = ∑ j ∈ Finset.range (i + 1), Nat.stirlingSecond i j * m.descFactorial j := by
  intro i
  induction i with
  | zero =>
    rw [Finset.sum_range_one, Nat.stirlingSecond_zero, Nat.descFactorial_zero, pow_zero, mul_one]
  | succ i ih =>
    have a1 := Finset.sum_range_succ' (fun j => j * (Nat.stirlingSecond i j * m.descFactorial j)) (i + 1)
    have b1 := Finset.sum_range_succ (fun j => j * (Nat.stirlingSecond i j * m.descFactorial j)) (i + 1)
    rw [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self i)] at b1
    simp only [zero_mul, mul_zero, add_zero] at a1 b1
    rw [Finset.sum_range_succ', Nat.stirlingSecond_succ_zero, zero_mul, add_zero, pow_succ, ih,
      Finset.sum_mul]
    have e : ∀ j : ℕ, Nat.stirlingSecond i j * m.descFactorial j * m =
        Nat.stirlingSecond i j * m.descFactorial (j + 1) +
          j * (Nat.stirlingSecond i j * m.descFactorial j) := by
      intro j
      rw [mul_assoc, mul_comm (m.descFactorial j) m, p562_hd]
      ring
    have e2 : ∀ j : ℕ, Nat.stirlingSecond (i + 1) (j + 1) * m.descFactorial (j + 1) =
        (j + 1) * (Nat.stirlingSecond i (j + 1) * m.descFactorial (j + 1)) +
          Nat.stirlingSecond i j * m.descFactorial (j + 1) := by
      intro j
      rw [Nat.stirlingSecond_succ_succ]
      ring
    simp only [e, e2, Finset.sum_add_distrib]
    rw [← a1, b1]
    ring

theorem p562_powQ (m i : ℕ) : (m : ℚ) ^ i = ∑ k ∈ Finset.range (i + 1),
    (Nat.stirlingSecond i k : ℚ) * ((k.factorial : ℚ) * (m.choose k : ℚ)) := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (p562_powd m i)
  rw [Nat.cast_pow, Nat.cast_sum] at h
  rw [h]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.cast_mul]

theorem p562_N (n m : ℕ) : A n m = ∑ k ∈ Finset.range (n + 1), (m.choose k : ℚ) * B n k := by
  rw [p562_S]
  simp only [p562_powQ, B, Finset.mul_sum]
  rw [Finset.sum_comm' (s' := fun k => Finset.Icc k n) (t' := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl ?_
    intro k _
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  · intro i k
    simp only [Finset.mem_range, Finset.mem_Icc]
    omega

theorem p562_B0 (n k : ℕ) (h : n < k) : B n k = 0 := by
  unfold B
  rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, mul_zero]

theorem p562_N2 (n m : ℕ) : A n m = ∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) * B n k := by
  have h1 := Finset.sum_subset (f := fun k => (m.choose k : ℚ) * B n k)
    (Finset.range_mono (show n + 1 ≤ n + m + 1 by omega))
    (fun k _ hk => by
      rw [p562_B0 n k (by have := Finset.mem_range.not.mp hk; omega), mul_zero])
  have h2 := Finset.sum_subset (f := fun k => (m.choose k : ℚ) * B n k)
    (Finset.range_mono (show m + 1 ≤ n + m + 1 by omega))
    (fun k _ hk => by
      rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.not.mp hk; omega), Nat.cast_zero,
        zero_mul])
  rw [p562_N, h1, h2]

theorem p562_uniq (b g : ℕ → ℚ)
    (h : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) * b k =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) * g k) : ∀ m : ℕ, b m = g m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm := h m
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
      one_mul] at hm
    have e : ∑ k ∈ Finset.range m, (m.choose k : ℚ) * b k =
        ∑ k ∈ Finset.range m, (m.choose k : ℚ) * g k :=
      Finset.sum_congr rfl (fun k hk => by rw [ih k (Finset.mem_range.mp hk)])
    rw [e] at hm
    exact add_left_cancel hm

theorem p562_c4a (n k : ℕ) : B n k =
    ∑ i ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k - i) * (k.choose i : ℚ) * A n i := by
  have hu := p562_uniq (fun k => B n k)
    (fun k => ((fwdDiff (1 : ℕ))^[k] (fun x : ℕ => A n x)) 0) (fun m => by
      have h1 := shift_eq_sum_fwdDiff_iter (1 : ℕ) (fun x : ℕ => A n x) m 0
      simp only [zero_add, smul_eq_mul, mul_one, nsmul_eq_mul] at h1
      try dsimp only
      rw [← h1, ← p562_N2])
  have hu' : B n k = ((fwdDiff (1 : ℕ))^[k] (fun x : ℕ => A n x)) 0 := hu k
  have h2 := fwdDiff_iter_eq_sum_shift (1 : ℕ) (fun x : ℕ => A n x) k 0
  simp only [zero_add, smul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast] at h2
  rw [hu']
  exact h2

theorem p562_c4b (n : ℕ) : PowerSeries.mk (fun k => A n k / (k.factorial : ℚ)) =
    PowerSeries.exp ℚ * ∑ k ∈ Finset.range (n + 1),
      PowerSeries.C (B n k / (k.factorial : ℚ)) * PowerSeries.X ^ k := by
  ext m
  rw [PowerSeries.coeff_mk, Finset.mul_sum, map_sum, p562_N, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [← mul_assoc, mul_comm (PowerSeries.exp ℚ), mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_X_pow', p562_cexp]
  have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  split_ifs with h
  · have hmk : ((m - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have e : (m.choose k : ℚ) * (k.factorial : ℚ) * ((m - k).factorial : ℚ) = (m.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
    rw [div_eq_iff hm, ← e]
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_div, mul_zero]

-- MODULE 3: the determinant, conjunct (1)
noncomputable def p562_Pol (i : ℕ) : Polynomial ℚ := ∑ j ∈ Finset.range (i + 1),
  Polynomial.C (((j.factorial : ℚ) * (Nat.stirlingSecond (i + 1) (j + 1) : ℚ)) / (i.factorial : ℚ)) *
    Polynomial.X ^ j

theorem p562_Pol_deg_le (i : ℕ) : (p562_Pol i).natDegree ≤ i := by
  unfold p562_Pol
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro j hj
  exact (Polynomial.natDegree_C_mul_X_pow_le _ j).trans
    (by have := Finset.mem_range.mp hj; omega)

theorem p562_Pol_coeff (i : ℕ) : (p562_Pol i).coeff i = 1 := by
  unfold p562_Pol
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.lt_succ_self i)),
    Nat.stirlingSecond_self, Nat.cast_one, mul_one,
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))]

theorem p562_Pol_eval (i m : ℕ) :
    (i.factorial : ℚ) * Polynomial.eval (m : ℚ) (p562_Pol i) = A i m := by
  have hf : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  unfold p562_Pol
  rw [p562_S, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Polynomial.eval_C_mul, Polynomial.eval_pow, Polynomial.eval_X]
  field_simp

theorem p562_det (k n : ℕ) :
    (Matrix.of fun i j : Fin (n + 1) => A (i : ℕ) (k + (j : ℕ))).det =
      (∏ i ∈ Finset.Icc 1 n, (i.factorial : ℚ)) ^ 2 := by
  have hv := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun i : Fin (n + 1) => ((i : ℕ) : ℚ) + (k : ℚ)) (fun j : Fin (n + 1) => p562_Pol (j : ℕ))
    (fun i => le_antisymm (p562_Pol_deg_le _)
      (Polynomial.le_natDegree_of_ne_zero (by rw [p562_Pol_coeff]; exact one_ne_zero)))
    (fun i => Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ (p562_Pol_deg_le _)
      (p562_Pol_coeff _))
  rw [Matrix.det_vandermonde_add, Matrix.det_vandermonde_id_eq_superFactorial] at hv
  have hM : (Matrix.of fun i j : Fin (n + 1) => A (i : ℕ) (k + (j : ℕ))) =
      (Matrix.of fun i j : Fin (n + 1) => ((j : ℕ).factorial : ℚ) *
        (Matrix.of (fun i j : Fin (n + 1) =>
          Polynomial.eval (((i : ℕ) : ℚ) + (k : ℚ)) (p562_Pol (j : ℕ)))) i j).transpose := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply,
      ← p562_Pol_eval, Nat.cast_add, add_comm (k : ℚ)]
  have hp : ∏ i : Fin (n + 1), (((i : ℕ).factorial : ℕ) : ℚ) = (n.superFactorial : ℚ) := by
    rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => ((i.factorial : ℕ) : ℚ)) (n + 1),
      ← Nat.prod_range_succ_factorial, Nat.cast_prod]
  rw [hM, Matrix.det_transpose, Matrix.det_mul_row, ← hv, hp, ← Nat.prod_Icc_factorial,
    Nat.cast_prod]
  ring

-- MODULE 4: the present main (first conjunct), A(n,n) = (n+1) * A321189(n)
theorem p562_Qid (n : ℕ) : PowerSeries.exp ℚ * (p562_D n)⁻¹ =
    (PowerSeries.C (n : ℚ) + 1) * (1 + (PowerSeries.exp ℚ - 1) * (p562_D n)⁻¹) -
      PowerSeries.C (n : ℚ) := by
  have hinv : (p562_D n)⁻¹ * p562_D n = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [p562_constD]; exact one_ne_zero)
  have hD : p562_D n =
      1 + PowerSeries.C (n : ℚ) - PowerSeries.C (n : ℚ) * PowerSeries.exp ℚ := by
    unfold p562_D
    rw [p562_natC]
  linear_combination hinv - (p562_D n)⁻¹ * hD

theorem p562_Laur (n : ℕ) :
    (1 - 1 / ((n : LaurentSeries ℚ) -
      1 / ((PowerSeries.exp ℚ - 1 : PowerSeries ℚ) : LaurentSeries ℚ))) =
    HahnSeries.ofPowerSeries ℤ ℚ (1 + (PowerSeries.exp ℚ - 1) * (p562_D n)⁻¹) := by
  have hinv : p562_D n * (p562_D n)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [p562_constD]; exact one_ne_zero)
  have hD : p562_D n = 1 - (n : PowerSeries ℚ) * (PowerSeries.exp ℚ - 1) := by
    unfold p562_D
    ring
  have hy0 : HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.exp ℚ - 1) ≠ 0 := by
    intro h0
    have hc := congrArg (fun z : LaurentSeries ℚ => HahnSeries.coeff z ((1 : ℕ) : ℤ)) h0
    simp only [HahnSeries.coeff_zero] at hc
    rw [HahnSeries.ofPowerSeries_apply_coeff, p562_cu, if_neg one_ne_zero, Nat.factorial_one,
      Nat.cast_one] at hc
    norm_num at hc
  have hDφ : HahnSeries.ofPowerSeries ℤ ℚ (p562_D n) =
      1 - (n : LaurentSeries ℚ) * HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.exp ℚ - 1) := by
    rw [hD, map_sub, map_one, map_mul, map_natCast]
  have h1 : HahnSeries.ofPowerSeries ℤ ℚ (p562_D n) *
      HahnSeries.ofPowerSeries ℤ ℚ ((p562_D n)⁻¹) = 1 := by
    rw [← map_mul, hinv, map_one]
  rw [hDφ] at h1
  have hinvφ := (inv_eq_of_mul_eq_one_right h1).symm
  have hne := left_ne_zero_of_mul_eq_one h1
  rw [map_add, map_one, map_mul, hinvφ]
  generalize HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.exp ℚ - 1) = y at hy0 hne ⊢
  have hne' : (n : LaurentSeries ℚ) * y - 1 ≠ 0 := fun h => hne (by linear_combination -h)
  field_simp
  ring

theorem p562_a_eq (n : ℕ) : a n = (n.factorial : ℚ) *
    PowerSeries.coeff n (1 + (PowerSeries.exp ℚ - 1) * (p562_D n)⁻¹) := by
  unfold a
  rw [p562_Laur, HahnSeries.ofPowerSeries_apply_coeff]

theorem p562_main1 (n : ℕ) : A n n = ((n : ℚ) + 1) * a n := by
  have hC : PowerSeries.C (n : ℚ) + 1 = PowerSeries.C ((n : ℚ) + 1) := by rw [map_add, map_one]
  have hz : (if n = 0 then (n : ℚ) else 0) = 0 := by
    split_ifs with h
    · rw [h, Nat.cast_zero]
    · rfl
  rw [p562_a_eq, p562_A_eq]
  unfold p562_F
  rw [p562_Qid, hC, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C, hz]
  ring

end OeisA369435Corrected

open OMA.S_oeis_a369435 OeisA369435Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a369435.main := by
  exact ⟨p562_main1, p562_det, fun k => ⟨p562_A0 k, fun n _ => p562_c2 k n⟩, p562_c3all,
    fun n k _ => p562_c4a n k, p562_c4b⟩
