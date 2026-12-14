import OMAStatements.S_mo_281008

import Mathlib

/-!
# MathOverflow 281008: multiplicative Chernoff bound for sampling without replacement, 0 < ε ≤ 1, with c = 1/3

Markov's inequality for the product of y_i = (1+ε)^(x_i) over the sample. The average over n-subsets of the product is
at most (mean y)^n (a weak form of Maclaurin's inequality, proved by induction on the number of elements), and
(1+ε)^x ≤ 1 + εx on [0,1]; finally (1+ε)·log(1+ε) - ε ≥ ε²/3 for 0 ≤ ε ≤ 1.
-/

namespace MO281008Corrected
open OMA.S_mo_281008

/-- Bernoulli-type inequality: `a^n ((n+1) b - n a) ≤ b^(n+1)` for `a, b ≥ 0`. -/
theorem p92_bern (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    a ^ n * (((n : ℝ) + 1) * b - (n : ℝ) * a) ≤ b ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : b * (a ^ n * (((n : ℝ) + 1) * b - (n : ℝ) * a)) ≤ b * b ^ (n + 1) :=
      mul_le_mul_of_nonneg_left ih hb
    have h2 : 0 ≤ ((n : ℝ) + 1) * (a ^ n * (b - a) ^ 2) := by positivity
    have h3 : a ^ (n + 1) * ((((n + 1 : ℕ) : ℝ) + 1) * b - ((n + 1 : ℕ) : ℝ) * a)
        = b * (a ^ n * (((n : ℝ) + 1) * b - (n : ℝ) * a))
          - ((n : ℝ) + 1) * (a ^ n * (b - a) ^ 2) := by
      push_cast
      ring
    have h4 : b ^ (n + 1 + 1) = b * b ^ (n + 1) := by ring
    rw [h3, h4]
    linarith

/-- Recursion for elementary symmetric functions of a multiset. -/
theorem p92_esymm_cons (a : ℝ) (s : Multiset ℝ) (n : ℕ) :
    (a ::ₘ s).esymm (n + 1) = s.esymm (n + 1) + a * s.esymm n := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

/-- Weak Maclaurin inequality: `e_n(s) ≤ C(k,n) (sum s / k)^n` for a multiset `s` of `k`
nonnegative reals. -/
theorem p92_mac (s : Multiset ℝ) : (∀ a ∈ s, 0 ≤ a) → ∀ n : ℕ,
    s.esymm n ≤ ((Multiset.card s).choose n : ℝ) * (s.sum / (Multiset.card s : ℝ)) ^ n := by
  induction s using Multiset.induction_on with
  | empty =>
    intro _ n
    cases n with
    | zero => simp [Multiset.esymm]
    | succ n => simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons a s ih =>
    intro h n
    have ha : 0 ≤ a := h a (Multiset.mem_cons_self a s)
    have hs : ∀ b ∈ s, 0 ≤ b := fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have ih' := ih hs
    cases n with
    | zero => simp [Multiset.esymm]
    | succ n =>
      have hσ : 0 ≤ s.sum := Multiset.sum_nonneg hs
      have hkα : (Multiset.card s : ℝ) * (s.sum / (Multiset.card s : ℝ)) = s.sum := by
        rcases Nat.eq_zero_or_pos (Multiset.card s) with hk | hk
        · have hs0 : s = 0 := Multiset.card_eq_zero.mp hk
          simp [hs0]
        · have hk' : (Multiset.card s : ℝ) ≠ 0 := by positivity
          exact mul_div_cancel₀ _ hk'
      have h1 := ih' (n + 1)
      have h2 := mul_le_mul_of_nonneg_left (ih' n) ha
      rw [p92_esymm_cons, Multiset.card_cons, Multiset.sum_cons]
      generalize Multiset.card s = k at *
      generalize s.sum = σ at *
      generalize hα : σ / (k : ℝ) = α at *
      have hα0 : 0 ≤ α := by rw [← hα]; positivity
      have hβ0 : 0 ≤ (a + σ) / (((k + 1 : ℕ) : ℝ)) := by positivity
      generalize hβ : (a + σ) / (((k + 1 : ℕ) : ℝ)) = β at *
      have hB := p92_bern α β hα0 hβ0 n
      have c1 : ((k + 1).choose (n + 1) : ℝ) = k.choose n + k.choose (n + 1) := by
        exact_mod_cast Nat.choose_succ_succ k n
      have c2 : ((k : ℝ) + 1) * k.choose n = (k + 1).choose (n + 1) * ((n : ℝ) + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq k n
      have ha' : a = ((k : ℝ) + 1) * β - (k : ℝ) * α := by
        have hk1 : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        have hβ' : β * (((k + 1 : ℕ) : ℝ)) = a + σ := by
          rw [← hβ]
          exact div_mul_cancel₀ _ hk1
        push_cast at hβ'
        linarith
      have hB0 : (0 : ℝ) ≤ ((k + 1).choose (n + 1) : ℝ) := by positivity
      have key : (k.choose (n + 1) : ℝ) * α ^ (n + 1) + a * ((k.choose n : ℝ) * α ^ n)
          = ((k + 1).choose (n + 1) : ℝ) * (α ^ n * (((n : ℝ) + 1) * β - (n : ℝ) * α)) := by
        rw [ha']
        linear_combination (α ^ n * β - α ^ (n + 1)) * c2 - α ^ (n + 1) * c1
      calc s.esymm (n + 1) + a * s.esymm n
          ≤ (k.choose (n + 1) : ℝ) * α ^ (n + 1) + a * ((k.choose n : ℝ) * α ^ n) := add_le_add h1 h2
        _ = ((k + 1).choose (n + 1) : ℝ) * (α ^ n * (((n : ℝ) + 1) * β - (n : ℝ) * α)) := key
        _ ≤ ((k + 1).choose (n + 1) : ℝ) * β ^ (n + 1) := mul_le_mul_of_nonneg_left hB hB0

/-- The average of `∏_{i ∈ t} y i` over the `n`-subsets `t` of `Fin m` is at most the `n`-th
power of the mean of `y` (sampling without replacement is dominated by sampling with
replacement). -/
theorem p92_avg (m n : ℕ) (y : Fin m → ℝ) (hy : ∀ i, 0 ≤ y i) :
    ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard n, ∏ i ∈ t, y i
      ≤ (m.choose n : ℝ) * ((∑ i, y i) / (m : ℝ)) ^ n := by
  have h := p92_mac ((Finset.univ : Finset (Fin m)).val.map y)
    (by
      intro a ha
      rw [Multiset.mem_map] at ha
      obtain ⟨i, _, rfl⟩ := ha
      exact hy i) n
  rw [Finset.esymm_map_val, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Fintype.card_fin] at h
  exact h

theorem p92_main (m n : ℕ) (x : Fin m → ℝ) (hn : 0 < n) (hnm : n ≤ m)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    sampleTail m n x ε ≤ Real.exp (-(1 / 3) * ε ^ 2 * sampleMean m n x) := by
  have hm : 0 < m := lt_of_lt_of_le hn hnm
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hC : (0 : ℝ) < (m.choose n : ℝ) := by exact_mod_cast Nat.choose_pos hnm
  have hX : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ => (hx i).1)
  have hb : (0 : ℝ) < 1 + ε := by linarith
  have hb1 : (1 : ℝ) ≤ 1 + ε := by linarith
  unfold sampleTail
  generalize hμ : sampleMean m n x = μ
  have hμ' : μ = (n : ℝ) / (m : ℝ) * (∑ i, x i) := by rw [← hμ]; rfl
  have hμ0 : 0 ≤ μ := by rw [hμ']; positivity
  -- Step A: Markov
  have hA : ((((Finset.univ : Finset (Fin m)).powersetCard n).filter
      (fun S => (1 + ε) * μ ≤ S.sum x)).card : ℝ) * (1 + ε) ^ ((1 + ε) * μ)
      ≤ ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard n, ∏ i ∈ t, (1 + ε) ^ (x i) := by
    have e1 : ((((Finset.univ : Finset (Fin m)).powersetCard n).filter
        (fun S => (1 + ε) * μ ≤ S.sum x)).card : ℝ) * (1 + ε) ^ ((1 + ε) * μ)
        = ∑ t ∈ ((Finset.univ : Finset (Fin m)).powersetCard n).filter
            (fun S => (1 + ε) * μ ≤ S.sum x), (1 + ε) ^ ((1 + ε) * μ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [e1]
    refine le_trans (Finset.sum_le_sum (g := fun t => ∏ i ∈ t, (1 + ε) ^ (x i)) ?_) ?_
    · intro t ht
      have ht' := (Finset.mem_filter.mp ht).2
      rw [← Real.rpow_sum_of_pos hb]
      exact Real.rpow_le_rpow_of_exponent_le hb1 ht'
    · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
      intro t _ _
      exact Finset.prod_nonneg (fun i _ => Real.rpow_nonneg hb.le _)
  -- Step B: weak Maclaurin
  have hBm := p92_avg m n (fun i => (1 + ε) ^ (x i)) (fun i => Real.rpow_nonneg hb.le _)
  -- Step C: the mean of y
  have hC1 : (∑ i, (1 + ε) ^ (x i)) / (m : ℝ) ≤ 1 + ε * (∑ i, x i) / (m : ℝ) := by
    have hsum : ∑ i, (1 + ε) ^ (x i) ≤ ∑ i : Fin m, (1 + x i * ε) :=
      Finset.sum_le_sum (fun i _ =>
        _root_.rpow_one_add_le_one_add_mul_self (by linarith) (hx i).1 (hx i).2)
    have hsum2 : ∑ i : Fin m, (1 + x i * ε) = (m : ℝ) + ε * ∑ i, x i := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [div_le_iff₀ hmR]
    rw [hsum2] at hsum
    have h0 : ε * (∑ i, x i) / (m : ℝ) * (m : ℝ) = ε * ∑ i, x i :=
      div_mul_cancel₀ _ hmR.ne'
    have h1 : (1 + ε * (∑ i, x i) / (m : ℝ)) * (m : ℝ) = (m : ℝ) + ε * ∑ i, x i := by
      rw [add_mul, h0, one_mul]
    linarith
  have hC0 : 0 ≤ (∑ i, (1 + ε) ^ (x i)) / (m : ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg hb.le _)) hmR.le
  have hC2 : ((∑ i, (1 + ε) ^ (x i)) / (m : ℝ)) ^ n ≤ Real.exp (ε * μ) := by
    have h1 : (∑ i, (1 + ε) ^ (x i)) / (m : ℝ) ≤ Real.exp (ε * (∑ i, x i) / (m : ℝ)) := by
      have := Real.add_one_le_exp (ε * (∑ i, x i) / (m : ℝ))
      linarith
    have h2 : ε * μ = (n : ℝ) * (ε * (∑ i, x i) / (m : ℝ)) := by
      rw [hμ']
      ring
    rw [h2, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hC0 h1 n
  -- Step D: calculus
  have hlog : 2 * ε / (ε + 2) ≤ Real.log (1 + ε) := Real.le_log_one_add_of_nonneg hε.le
  have hw : (1 + ε) ^ ((1 + ε) * μ) = Real.exp (Real.log (1 + ε) * ((1 + ε) * μ)) :=
    Real.rpow_def_of_pos hb _
  have hexp : Real.exp (ε * μ) ≤ Real.exp (-(1 / 3) * ε ^ 2 * μ) * (1 + ε) ^ ((1 + ε) * μ) := by
    rw [hw, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h3 : ε ^ 2 / 3 ≤ (1 + ε) * (2 * ε / (ε + 2)) - ε := by
      have h2 : (0 : ℝ) < ε + 2 := by linarith
      have e : (1 + ε) * (2 * ε / (ε + 2)) - ε = ε ^ 2 / (ε + 2) := by
        rw [eq_div_iff h2.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ h2.ne']
        ring
      rw [e]
      exact div_le_div_of_nonneg_left (by positivity) h2 (by linarith)
    have h4 : (1 + ε) * (2 * ε / (ε + 2)) ≤ (1 + ε) * Real.log (1 + ε) :=
      mul_le_mul_of_nonneg_left hlog hb.le
    have h5 : (ε ^ 2 / 3 + ε) * μ ≤ ((1 + ε) * Real.log (1 + ε)) * μ :=
      mul_le_mul_of_nonneg_right (by linarith) hμ0
    nlinarith [h5]
  have hwpos : 0 < (1 + ε) ^ ((1 + ε) * μ) := Real.rpow_pos_of_pos hb _
  rw [div_le_iff₀ hC]
  have hfin : ((((Finset.univ : Finset (Fin m)).powersetCard n).filter
      (fun S => (1 + ε) * μ ≤ S.sum x)).card : ℝ) * (1 + ε) ^ ((1 + ε) * μ)
      ≤ (Real.exp (-(1 / 3) * ε ^ 2 * μ) * (m.choose n : ℝ)) * (1 + ε) ^ ((1 + ε) * μ) := by
    calc _ ≤ ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard n, ∏ i ∈ t, (1 + ε) ^ (x i) := hA
      _ ≤ (m.choose n : ℝ) * ((∑ i, (1 + ε) ^ (x i)) / (m : ℝ)) ^ n := hBm
      _ ≤ (m.choose n : ℝ) * Real.exp (ε * μ) := mul_le_mul_of_nonneg_left hC2 hC.le
      _ ≤ (m.choose n : ℝ) * (Real.exp (-(1 / 3) * ε ^ 2 * μ) * (1 + ε) ^ ((1 + ε) * μ)) :=
        mul_le_mul_of_nonneg_left hexp hC.le
      _ = _ := by ring
  exact le_of_mul_le_mul_right hfin hwpos

end MO281008Corrected

open OMA.S_mo_281008 MO281008Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_281008.main := by
  refine ⟨1 / 3, by norm_num, ?_⟩
  intro m n x hn hnm hx ε hε hε1
  exact p92_main m n x hn hnm hx ε hε hε1
