import OMAStatements.S_oeis_a361148

import Mathlib

/-!
# OEIS A361148: c(k)·log k → e^(-γ)

Mathlib has no Mertens theorems, so they are proved here with the constant. Write w_p = -log(1 - 1/p) and
S(x) = Σ_{p ≤ x} w_p. From log n! = Σ Λ(d)⌊n/d⌋, Stirling's formula and Chebyshev's bound ψ(n) = O(n) one gets
Σ_{p ≤ x} w_p log p = log x + O(1), and Abel summation gives S(x) = log log x + B + o(1). Then
Σ_p w_p p^(-δ) = ∫_0^∞ S(e^(u/δ)) e^(-u) du = -log δ + B - γ + o(1) (dominated convergence, Γ'(1) = -γ), while the same sum
is log ζ(1+δ) + o(1) = -log δ + o(1); hence B = γ. Termwise bounds on the Euler factors give
S(k/log k) - o(1) ≤ -log c(k) ≤ S(k log k) + o(1), and both ends are log log k + γ + o(1).
-/

namespace OeisA361148Corrected
open OMA.S_oeis_a361148

noncomputable def mw (n : ℕ) : ℝ := if n.Prime then -Real.log (1 - 1 / (n : ℝ)) else 0

noncomputable def mS (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, mw n

lemma neglog_lower {y : ℝ} (h1 : y ≤ 1 / 2) : y ≤ -Real.log (1 - y) := by
  have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 - y by linarith)
  linarith

lemma neglog_upper {y : ℝ} (h1 : y ≤ 1 / 2) :
    -Real.log (1 - y) ≤ y + 2 * y ^ 2 := by
  have hp : (0:ℝ) < 1 - y := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hp
  have h2 : (1 - y)⁻¹ ≤ 1 + y + 2 * y ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_nonneg (sq_nonneg y) (show (0:ℝ) ≤ 1 - 2 * y by linarith)]
  linarith

lemma prime_inv_le_half {p : ℕ} (hp : p.Prime) : 1 / (p : ℝ) ≤ 1 / 2 := by
  have : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact one_div_le_one_div_of_le (by norm_num) this

lemma mw_nonneg (n : ℕ) : 0 ≤ mw n := by
  unfold mw
  split_ifs with h
  · exact le_trans (by positivity) (neglog_lower (prime_inv_le_half h))
  · exact le_rfl

lemma lamsum (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ)
      = Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdiv : (n + 1).divisors = (Finset.Icc 1 (n + 1)).filter (fun d => d ∣ n + 1) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨h, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.succ_pos n), Nat.le_of_dvd (Nat.succ_pos n) h⟩, h⟩
      · rintro ⟨-, h⟩
        exact ⟨h, Nat.succ_ne_zero n⟩
    have hsum := ArithmeticFunction.vonMangoldt_sum (n := n + 1)
    rw [hdiv, Finset.sum_filter] at hsum
    have hf : Real.log ((n + 1).factorial : ℝ)
        = Real.log ((n + 1 : ℕ) : ℝ) + Real.log (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul]
      · exact_mod_cast Nat.succ_ne_zero n
      · exact_mod_cast Nat.factorial_ne_zero n
    rw [hf, ← hsum, ← ih]
    have h1 : ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ)
        = ∑ d ∈ Finset.Icc 1 (n + 1), ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ) := by
      rw [Finset.sum_Icc_succ_top (by omega), Nat.div_eq_of_lt (Nat.lt_succ_self n)]
      simp only [Nat.cast_zero, mul_zero, add_zero]
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Nat.succ_div]
    split_ifs with h
    · push_cast; ring
    · push_cast; ring

lemma lam_mertens (n : ℕ) (hn : 1 ≤ n) :
    |∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ) - Real.log n|
      ≤ Real.log 4 + 5 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hup : ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ)
      ≤ n * ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    have h := @Nat.cast_div_le ℝ _ _ _ n d
    calc _ ≤ ArithmeticFunction.vonMangoldt d * ((n:ℝ) / d) :=
          mul_le_mul_of_nonneg_left h ArithmeticFunction.vonMangoldt_nonneg
      _ = _ := by ring
  have hlo : n * ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ)
        + ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    have h : (n:ℝ) / d ≤ ((n / d : ℕ) : ℝ) + 1 := by
      rw [← Nat.floor_div_eq_div (K := ℝ)]
      exact (Nat.lt_floor_add_one _).le
    calc _ = ArithmeticFunction.vonMangoldt d * ((n:ℝ) / d) := by ring
      _ ≤ ArithmeticFunction.vonMangoldt d * (((n / d : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left h ArithmeticFunction.vonMangoldt_nonneg
      _ = _ := by ring
  rw [lamsum] at hup hlo
  have hpsi : ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d ≤ (Real.log 4 + 4) * n := by
    have h := Chebyshev.psi_le_const_mul_self (x := (n:ℝ)) hn0.le
    unfold Chebyshev.psi at h
    rw [Nat.floor_natCast] at h
    exact h
  have hf1 : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast n.factorial_pos)
      (by exact_mod_cast Nat.factorial_le_pow n)
  have hf2 := Stirling.le_log_factorial_stirling (n := n) (by omega)
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hlogpi : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by nlinarith [Real.two_le_pi])
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  set A := ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)
  rw [abs_le]
  constructor
  · have : (n:ℝ) * (Real.log n - 1) ≤ n * A := by nlinarith
    have := le_of_mul_le_mul_left this hn0
    linarith
  · have : (n:ℝ) * A ≤ n * (Real.log n + (Real.log 4 + 4)) := by nlinarith
    have := le_of_mul_le_mul_left this hn0
    linarith

lemma summable_diff :
    Summable (fun n : ℕ => |ArithmeticFunction.vonMangoldt n / (n:ℝ) - mw n * Real.log n|) := by
  have h1 := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (q := 1) (a := 0)
  have h2 : Summable (fun n : ℕ => 4 * (1 / (n:ℝ) ^ (3/2 : ℝ))) :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) (h1.add h2)
  by_cases hp : n.Prime
  · have hn0 : (0:ℝ) < n := by exact_mod_cast hp.pos
    have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hw1 := neglog_lower (prime_inv_le_half hp)
    have hw2 := neglog_upper (prime_inv_le_half hp)
    simp only [mw, if_pos hp, ArithmeticFunction.vonMangoldt_apply_prime hp, zero_div, zero_add]
    have hle : Real.log n ≤ 2 * (n:ℝ) ^ (1/2 : ℝ) := by
      have := Real.log_le_rpow_div hn0.le (show (0:ℝ) < 1/2 by norm_num)
      linarith
    have he : (n:ℝ) ^ (1/2 : ℝ) * (1 / (n:ℝ)) ^ 2 = 1 / (n:ℝ) ^ (3/2 : ℝ) := by
      have : (n:ℝ) ^ 2 = (n:ℝ) ^ (1/2 : ℝ) * (n:ℝ) ^ (3/2 : ℝ) := by
        rw [← Real.rpow_add hn0, ← Real.rpow_natCast]; norm_num
      have h3 : (n:ℝ) ^ (1/2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
      have h4 : (n:ℝ) ^ (3/2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
      rw [div_pow, one_pow, this]
      field_simp
    rw [← he, abs_sub_comm, abs_of_nonneg]
    · set L := Real.log n
      set W := -Real.log (1 - 1 / (n:ℝ))
      calc W * L - L / n = (W - 1/(n:ℝ)) * L := by ring
        _ ≤ (2 * (1/(n:ℝ))^2) * L := mul_le_mul_of_nonneg_right (by linarith) hlog
        _ ≤ (2 * (1/(n:ℝ))^2) * (2 * (n:ℝ) ^ (1/2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = _ := by ring
    · have := mul_le_mul_of_nonneg_right hw1 hlog
      have h5 : Real.log n / n = 1 / (n:ℝ) * Real.log n := by ring
      linarith
  · have hr : ArithmeticFunction.vonMangoldt.residueClass (0 : ZMod 1) n
        = ArithmeticFunction.vonMangoldt n := by
      have hm : n ∈ {m : ℕ | (m : ZMod 1) = 0} := Subsingleton.elim (n : ZMod 1) 0
      exact Set.indicator_of_mem hm (fun m : ℕ => ArithmeticFunction.vonMangoldt m)
    simp only [mw, if_neg hp, zero_mul, sub_zero, hr]
    rw [abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))]
    have : (0:ℝ) ≤ 4 * (1 / (n:ℝ) ^ (3/2 : ℝ)) := by positivity
    linarith

lemma mT_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    |∑ k ∈ Finset.Icc 0 n, mw k * Real.log k - Real.log n| ≤ C := by
  refine ⟨Real.log 4 + 5 + ∑' n : ℕ,
    |ArithmeticFunction.vonMangoldt n / (n:ℝ) - mw n * Real.log n|, ?_, fun n hn => ?_⟩
  · have h1 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ ∑' n : ℕ, |ArithmeticFunction.vonMangoldt n / (n:ℝ) - mw n * Real.log n| :=
      tsum_nonneg fun _ => abs_nonneg _
    linarith
  · have h1 := lam_mertens n hn
    have h0 : ∑ k ∈ Finset.Icc 0 n, mw k * Real.log k
        = ∑ k ∈ Finset.Icc 1 n, mw k * Real.log k := by
      symm
      apply Finset.sum_subset
      · exact Finset.Icc_subset_Icc (by omega) le_rfl
      · intro x hx hx'
        have : x = 0 := by
          simp only [Finset.mem_Icc] at hx hx'
          omega
        subst this
        simp
    have h2 : |∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt k / (k:ℝ)
        - mw k * Real.log k)| ≤ ∑' n : ℕ,
          |ArithmeticFunction.vonMangoldt n / (n:ℝ) - mw n * Real.log n| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (summable_diff.sum_le_tsum _ fun _ _ => abs_nonneg _)
    rw [Finset.sum_sub_distrib] at h2
    rw [h0]
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

noncomputable def mT (t : ℝ) : ℝ := ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, mw k * Real.log k

lemma measurable_mT : Measurable mT :=
  (measurable_from_nat (f := fun n : ℕ => ∑ k ∈ Finset.Icc 0 n, mw k * Real.log k)).comp
    Nat.measurable_floor

lemma measurable_mS : Measurable mS :=
  (measurable_from_nat (f := fun n : ℕ => ∑ k ∈ Finset.Icc 0 n, mw k)).comp
    Nat.measurable_floor

lemma mS_mono : Monotone mS := by
  intro x y h
  unfold mS
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor h)) (fun i _ _ => mw_nonneg i)

lemma mS_nonneg (x : ℝ) : 0 ≤ mS x := Finset.sum_nonneg fun i _ => mw_nonneg i

lemma mE_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → |mT t - Real.log t| ≤ C := by
  obtain ⟨C, hC, h⟩ := mT_bound
  refine ⟨C + Real.log 2, add_nonneg hC (Real.log_nonneg (by norm_num)), fun t ht => ?_⟩
  have hf : 1 ≤ ⌊t⌋₊ := (Nat.one_le_floor_iff _).mpr ht
  have h1 := h _ hf
  have hf0 : (1:ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hf
  have h2 : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t :=
    Real.log_le_log (by linarith) (Nat.floor_le (by linarith))
  have h3 : Real.log t ≤ Real.log 2 + Real.log (⌊t⌋₊ : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith [Nat.lt_floor_add_one t])
  unfold mT
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2]

lemma hasDerivAt_inv_log {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (fun t : ℝ => (Real.log t)⁻¹) (-(t⁻¹) / (Real.log t) ^ 2) t := by
  have hl : 0 < Real.log t := Real.log_pos (by linarith)
  exact (Real.hasDerivAt_log (by linarith)).fun_inv hl.ne'

lemma integrable_inv_log_sq :
    MeasureTheory.IntegrableOn (fun t : ℝ => t⁻¹ / (Real.log t) ^ 2) (Set.Ioi 2) := by
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
    (g := fun t : ℝ => -(Real.log t)⁻¹) (l := 0) ?_ ?_ ?_
  · intro t ht
    have := (hasDerivAt_inv_log (t := t) ht).fun_neg
    convert! this using 1
    ring
  · intro t ht
    have : (0:ℝ) < t := lt_trans (by norm_num) ht
    positivity
  · have := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).neg
    simpa using this

lemma mS_abel {x : ℝ} (hx : 2 ≤ x) :
    mS x = 1 + (mT x - Real.log x) / Real.log x + (Real.log (Real.log x) - Real.log (Real.log 2))
      + ∫ t in (2:ℝ)..x, (t⁻¹ / (Real.log t) ^ 2) * (mT t - Real.log t) := by
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hderiv : ∀ t ∈ Set.Icc 2 x, deriv (fun t : ℝ => (Real.log t)⁻¹) t
      = -(t⁻¹) / (Real.log t) ^ 2 := fun t ht => (hasDerivAt_inv_log ht.1).deriv
  have hlc : ContinuousOn Real.log (Set.Icc 2 x) := by
    refine Real.continuousOn_log.mono fun t ht => ?_
    have : (2:ℝ) ≤ t := ht.1
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith
  have hic : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc 2 x) := by
    refine continuousOn_inv₀.mono fun t ht => ?_
    have : (2:ℝ) ≤ t := ht.1
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith
  have hlne : ∀ t ∈ Set.Icc 2 x, Real.log t ≠ 0 := fun t ht =>
    (Real.log_pos (by linarith [ht.1])).ne'
  have hcont : ContinuousOn (fun t : ℝ => -(t⁻¹) / (Real.log t) ^ 2) (Set.Icc 2 x) :=
    hic.neg.div (hlc.pow 2) fun t ht => pow_ne_zero 2 (hlne t ht)
  have hint : MeasureTheory.IntegrableOn (deriv (fun t : ℝ => (Real.log t)⁻¹)) (Set.Icc 2 x) :=
    (hcont.integrableOn_Icc).congr_fun (fun t ht => (hderiv t ht).symm) measurableSet_Icc
  have h := sum_mul_eq_sub_integral_mul₁ (𝕜 := ℝ) (f := fun t : ℝ => (Real.log t)⁻¹)
    (fun k : ℕ => mw k * Real.log k) (by simp) (by simp) x
    (fun t ht => (hasDerivAt_inv_log ht.1).differentiableAt) hint
  have hL : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log (k:ℝ))⁻¹ * (mw k * Real.log k) = mS x := by
    unfold mS
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.Prime
    · have : Real.log (k:ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
      field_simp
    · simp only [mw, if_neg hk, zero_mul, mul_zero]
  rw [hL] at h
  have hE : MeasureTheory.IntegrableOn
      (fun t : ℝ => (t⁻¹ / (Real.log t) ^ 2) * (mT t - Real.log t)) (Set.Ioc 2 x) := by
    obtain ⟨C, hC, hb⟩ := mE_bound
    refine MeasureTheory.Integrable.mul_bdd (c := C)
      (integrable_inv_log_sq.mono_set Set.Ioc_subset_Ioi_self)
      (measurable_mT.sub Real.measurable_log).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    exact hb t (by linarith [ht.1])
  have hM : IntervalIntegrable (fun t : ℝ => t⁻¹ / Real.log t) MeasureTheory.volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    exact hic.div hlc hlne
  have hI1 : ∫ t in (2:ℝ)..x, t⁻¹ / Real.log t
      = Real.log (Real.log x) - Real.log (Real.log 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => Real.log (Real.log t)) (fun t ht => ?_) hM
    rw [Set.uIcc_of_le hx] at ht
    exact (Real.hasDerivAt_log (by linarith [ht.1])).log (hlne t ht)
  have hsplit : ∫ t in Set.Ioc 2 x, deriv (fun t : ℝ => (Real.log t)⁻¹) t
        * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, mw k * Real.log k
      = -((∫ t in (2:ℝ)..x, t⁻¹ / Real.log t)
        + ∫ t in (2:ℝ)..x, (t⁻¹ / (Real.log t) ^ 2) * (mT t - Real.log t)) := by
    rw [← intervalIntegral.integral_add hM ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr hE),
      ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hx]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht' : t ∈ Set.Icc 2 x := ⟨ht.1.le, ht.2⟩
    have hl := hlne t ht'
    have ht0 : t ≠ 0 := by linarith [ht.1]
    rw [hderiv t ht']
    change _ * mT t = _
    field_simp
    ring
  rw [hsplit, hI1] at h
  rw [h]
  change (Real.log x)⁻¹ * mT x - _ = _
  field_simp
  ring

lemma mS_asymp : ∃ B : ℝ, Filter.Tendsto (fun x : ℝ => mS x - Real.log (Real.log x))
    Filter.atTop (nhds B) := by
  obtain ⟨C, hC, hb⟩ := mE_bound
  have hE : MeasureTheory.IntegrableOn
      (fun t : ℝ => (t⁻¹ / (Real.log t) ^ 2) * (mT t - Real.log t)) (Set.Ioi 2) := by
    refine MeasureTheory.Integrable.mul_bdd (c := C) integrable_inv_log_sq
      (measurable_mT.sub Real.measurable_log).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    exact hb t (by linarith [Set.mem_Ioi.mp ht])
  have h1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 2 hE Filter.tendsto_id
  have h2 : Filter.Tendsto (fun x : ℝ => (mT x - Real.log x) / Real.log x)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun x => C / Real.log x) ?_
      (Real.tendsto_log_atTop.const_div_atTop C)
    filter_upwards [Filter.eventually_ge_atTop 2] with x hx
    have hlx : 0 < Real.log x := Real.log_pos (by linarith)
    rw [norm_div, Real.norm_of_nonneg hlx.le]
    exact div_le_div_of_nonneg_right (hb x (by linarith)) hlx.le
  refine ⟨_, (((h2.const_add 1).sub_const (Real.log (Real.log 2))).add h1).congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with x hx
  rw [mS_abel hx]
  simp only [id]
  ring

/-- domination -/
lemma mS_dom {B : ℝ} (hB : Filter.Tendsto (fun x : ℝ => mS x - Real.log (Real.log x))
    Filter.atTop (nhds B)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ v : ℝ, 0 < v →
      |mS (Real.exp v) - Real.log v| ≤ K * (1 + v ^ (-(1/2) : ℝ)) := by
  have h1 := (hB.comp Real.tendsto_exp_atTop).abs
  have h2 : ∀ᶠ v in Filter.atTop, |mS (Real.exp v) - Real.log v| < |B| + 1 := by
    filter_upwards [h1.eventually (gt_mem_nhds (lt_add_one |B|))] with v hv
    simpa only [Function.comp, Real.log_exp] using hv
  obtain ⟨V, hV⟩ := Filter.eventually_atTop.mp h2
  set W := max V 1
  have hW1 : 1 ≤ W := le_max_right _ _
  refine ⟨|B| + 1 + mS (Real.exp W) + W + 2, ?_, fun v hv => ?_⟩
  · have := mS_nonneg (Real.exp W)
    have := abs_nonneg B
    linarith
  have hr : 0 ≤ v ^ (-(1/2) : ℝ) := Real.rpow_nonneg hv.le _
  have hS := mS_nonneg (Real.exp W)
  have hB0 := abs_nonneg B
  have hSv := mS_nonneg (Real.exp v)
  rcases le_total W v with h | h
  · have := hV v ((le_max_left _ _).trans h)
    nlinarith [mul_nonneg (show 0 ≤ |B| + 1 + mS (Real.exp W) + W + 2 by linarith) hr]
  · have h3 : mS (Real.exp v) ≤ mS (Real.exp W) := mS_mono (Real.exp_le_exp.mpr h)
    have h4 : Real.log v ≤ W := (Real.log_le_sub_one_of_pos hv).trans (by linarith)
    have h5 : -Real.log v ≤ 2 * v ^ (-(1/2) : ℝ) := by
      have := Real.log_le_rpow_div (inv_pos.mpr hv).le (show (0:ℝ) < 1/2 by norm_num)
      rw [Real.log_inv, Real.inv_rpow hv.le, ← Real.rpow_neg hv.le] at this
      linarith
    have h6 : 0 ≤ (|B| + 1 + mS (Real.exp W) + W) * v ^ (-(1/2) : ℝ) :=
      mul_nonneg (by linarith) hr
    rw [abs_le]
    constructor <;> nlinarith

lemma mw_zero : mw 0 = 0 := by simp only [mw, if_neg Nat.not_prime_zero]

lemma integral_log_exp :
    ∫ u in Set.Ioi (0:ℝ), Real.log u * Real.exp (-u) = -Real.eulerMascheroniConstant := by
  have h1 := Complex.hasDerivAt_GammaIntegral (s := 1) (by simp)
  have h2 : HasDerivAt Complex.GammaIntegral (-(Real.eulerMascheroniConstant : ℂ)) 1 := by
    refine Complex.hasDerivAt_Gamma_one.congr_of_eventuallyEq ?_
    have : IsOpen {s : ℂ | 0 < s.re} := Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
    filter_upwards [this.mem_nhds (show (1:ℂ) ∈ {s : ℂ | 0 < s.re} by simp)] with a ha
    exact (Complex.Gamma_eq_integral ha).symm
  have h3 := h1.unique h2
  simp only [sub_self, Complex.cpow_zero, one_mul] at h3
  have h4 : ((∫ u in Set.Ioi (0:ℝ), Real.log u * Real.exp (-u) : ℝ) : ℂ)
      = ((-Real.eulerMascheroniConstant : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    push_cast
    push_cast at h3
    exact h3
  exact_mod_cast h4

noncomputable def mF (δ : ℝ) : ℝ := ∑' n : ℕ, mw n * (n:ℝ) ^ (-δ)

lemma mS_bigO {B : ℝ} (hB : Filter.Tendsto (fun x : ℝ => mS x - Real.log (Real.log x))
    Filter.atTop (nhds B)) {r : ℝ} (hr : 0 < r) :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, mw k) =O[Filter.atTop] fun n : ℕ => (n:ℝ) ^ r := by
  have h1 : (fun x : ℝ => mS x) =O[Filter.atTop] fun x : ℝ => x ^ r := by
    refine Asymptotics.IsBigO.trans (g := fun x : ℝ => Real.log x) ?_
      (isLittleO_log_rpow_atTop hr).isBigO
    refine Asymptotics.IsBigO.of_bound (|B| + 2) ?_
    filter_upwards [hB.eventually (gt_mem_nhds (lt_add_one B)),
      Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hl
    have h0 : 0 ≤ mS x := Finset.sum_nonneg fun i _ => mw_nonneg i
    have h2 : Real.log (Real.log x) ≤ Real.log x :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (by linarith)]
    nlinarith [le_abs_self B, abs_nonneg B]
  have h2 := h1.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h2.congr_left fun n => ?_
  simp only [Function.comp, mS, Nat.floor_natCast]
  symm
  apply Finset.sum_subset
  · exact Finset.Icc_subset_Icc (by omega) le_rfl
  · intro x hx hx'
    have : x = 0 := by
      simp only [Finset.mem_Icc] at hx hx'
      omega
    subst this
    exact mw_zero

lemma mF_integral1 {B : ℝ} (hB : Filter.Tendsto (fun x : ℝ => mS x - Real.log (Real.log x))
    Filter.atTop (nhds B)) {δ : ℝ} (hδ : 0 < δ) :
    mF δ = δ * ∫ t in Set.Ioi (1:ℝ), mS t * t ^ (-(δ + 1)) := by
  have h := LSeries_eq_mul_integral_of_nonneg mw (r := δ / 2) (by linarith) (s := (δ:ℂ))
    (by rw [Complex.ofReal_re]; linarith) (mS_bigO hB (by linarith)) mw_nonneg
  have hL : LSeries (fun n => (mw n : ℂ)) (δ:ℂ) = ((mF δ : ℝ) : ℂ) := by
    unfold LSeries mF
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [LSeries.term_def]
    split_ifs with hn
    · subst hn
      rw [mw_zero, zero_mul, Complex.ofReal_zero]
    · rw [Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg,
        Complex.cpow_neg, Complex.ofReal_natCast, div_eq_mul_inv]
  have hR : ∫ t in Set.Ioi (1:ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (mw k : ℂ)) * (t:ℂ) ^ (-((δ:ℂ) + 1))
      = ((∫ t in Set.Ioi (1:ℝ), mS t * t ^ (-(δ + 1)) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0:ℝ) ≤ t := by linarith [Set.mem_Ioi.mp ht]
    have h1 : mS t = ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, mw k := by
      unfold mS
      symm
      apply Finset.sum_subset
      · exact Finset.Icc_subset_Icc (by omega) le_rfl
      · intro x hx hx'
        have : x = 0 := by
          simp only [Finset.mem_Icc] at hx hx'
          omega
        subst this
        exact mw_zero
    rw [h1]
    change _ = ((_ * _ : ℝ) : ℂ)
    rw [Complex.ofReal_mul, Complex.ofReal_cpow ht0, Complex.ofReal_sum, Complex.ofReal_neg,
      Complex.ofReal_add, Complex.ofReal_one]
  rw [hL, hR] at h
  exact_mod_cast h

lemma mF_integral {B : ℝ} (hB : Filter.Tendsto (fun x : ℝ => mS x - Real.log (Real.log x))
    Filter.atTop (nhds B)) {δ : ℝ} (hδ : 0 < δ) :
    mF δ = ∫ u in Set.Ioi (0:ℝ), mS (Real.exp (u / δ)) * Real.exp (-u) := by
  rw [mF_integral1 hB hδ]
  have himg : (fun u : ℝ => Real.exp (u / δ)) '' Set.Ioi 0 = Set.Ioi 1 := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact Real.one_lt_exp_iff.mpr (div_pos hu hδ)
    · intro hy
      refine ⟨δ * Real.log y, mul_pos hδ (Real.log_pos hy), ?_⟩
      rw [mul_div_cancel_left₀ _ hδ.ne', Real.exp_log (by linarith)]
  have hd : ∀ u ∈ Set.Ioi (0:ℝ), HasDerivWithinAt (fun u : ℝ => Real.exp (u / δ))
      (Real.exp (u / δ) * (1 / δ)) (Set.Ioi 0) u := fun u _ =>
    (((hasDerivAt_id u).div_const δ).exp).hasDerivWithinAt
  have hinj : Set.InjOn (fun u : ℝ => Real.exp (u / δ)) (Set.Ioi 0) := by
    intro a _ b _ hab
    have := Real.exp_injective hab
    exact (div_left_inj' hδ.ne').mp this
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  simp only [smul_eq_mul]
  rw [abs_of_pos (mul_pos (Real.exp_pos _) (by positivity)), ← Real.exp_mul]
  have : Real.exp (-u) = Real.exp (u / δ) * Real.exp (u / δ * -(δ + 1)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [this]
  field_simp

lemma integrable_bound : MeasureTheory.IntegrableOn
    (fun u : ℝ => (1 + u ^ (-(1/2) : ℝ)) * Real.exp (-u)) (Set.Ioi 0) := by
  have h1 := Real.GammaIntegral_convergent (s := 1) one_pos
  have h2 := Real.GammaIntegral_convergent (s := 1/2) (by norm_num)
  refine (h1.add h2).congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply]
  rw [show (1:ℝ) - 1 = 0 by norm_num, show (1/2:ℝ) - 1 = -(1/2) by norm_num, Real.rpow_zero]
  ring

lemma integrable_log_exp : MeasureTheory.IntegrableOn
    (fun u : ℝ => Real.log u * Real.exp (-u)) (Set.Ioi 0) := by
  by_contra h
  have h1 := MeasureTheory.integral_undef h
  rw [integral_log_exp] at h1
  have := Real.one_half_lt_eulerMascheroniConstant
  linarith

lemma mF_limit {B : ℝ} (hB : Filter.Tendsto (fun x : ℝ => mS x - Real.log (Real.log x))
    Filter.atTop (nhds B)) :
    Filter.Tendsto (fun δ : ℝ => mF δ + Real.log δ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (B - Real.eulerMascheroniConstant)) := by
  obtain ⟨K, hK, hdom⟩ := mS_dom hB
  have hmeas : ∀ δ : ℝ, MeasureTheory.AEStronglyMeasurable
      (fun u : ℝ => (mS (Real.exp (u / δ)) - Real.log (u / δ)) * Real.exp (-u))
      (MeasureTheory.volume.restrict (Set.Ioi 0)) := fun δ => by
    have h1 : Measurable fun u : ℝ => mS (Real.exp (u / δ)) :=
      measurable_mS.comp (Real.measurable_exp.comp (measurable_id.div_const δ))
    have h2 : Measurable fun u : ℝ => Real.log (u / δ) :=
      Real.measurable_log.comp (measurable_id.div_const δ)
    exact ((h1.sub h2).mul (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
  have hbd : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ u ∈ Set.Ioi (0:ℝ),
      ‖(mS (Real.exp (u / δ)) - Real.log (u / δ)) * Real.exp (-u)‖
        ≤ K * ((1 + u ^ (-(1/2) : ℝ)) * Real.exp (-u)) := by
    intro δ h0 h1 u hu
    have hu0 : (0:ℝ) < u := hu
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos (-u)).le, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    refine (hdom (u / δ) (div_pos hu0 h0)).trans (mul_le_mul_of_nonneg_left ?_ hK)
    have h2 : u ≤ u / δ := by
      rw [le_div_iff₀ h0]
      nlinarith
    have h3 := Real.rpow_le_rpow_of_nonpos hu0 h2 (show (-(1/2) : ℝ) ≤ 0 by norm_num)
    linarith
  have hlim : Filter.Tendsto (fun δ : ℝ => ∫ u in Set.Ioi (0:ℝ),
      (mS (Real.exp (u / δ)) - Real.log (u / δ)) * Real.exp (-u)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ u in Set.Ioi (0:ℝ), B * Real.exp (-u))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u => K * ((1 + u ^ (-(1/2) : ℝ)) * Real.exp (-u)))
      (Filter.Eventually.of_forall hmeas) ?_ (integrable_bound.const_mul K) ?_
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with δ hδ
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      exact hbd δ hδ.1 hδ.2.le u hu
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : (0:ℝ) < u := hu
      have h1 : Filter.Tendsto (fun δ : ℝ => u / δ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
        simp only [div_eq_mul_inv]
        exact tendsto_inv_nhdsGT_zero.const_mul_atTop hu0
      have h2 := hB.comp (Real.tendsto_exp_atTop.comp h1)
      refine Filter.Tendsto.mul_const _ (h2.congr fun δ => ?_)
      simp only [Function.comp, Real.log_exp]
  have hexp : ∫ u in Set.Ioi (0:ℝ), Real.exp (-u) = 1 := by
    have := integral_exp_neg_Ioi (0:ℝ)
    simpa using this
  have hexpi : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
    have := Real.GammaIntegral_convergent (s := 1) one_pos
    simpa using this
  rw [MeasureTheory.integral_const_mul, hexp, mul_one] at hlim
  refine (hlim.add_const (-Real.eulerMascheroniConstant)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with δ hδ
  have hi : MeasureTheory.IntegrableOn (fun u : ℝ =>
      (mS (Real.exp (u / δ)) - Real.log (u / δ)) * Real.exp (-u)) (Set.Ioi 0) := by
    refine MeasureTheory.Integrable.mono' (integrable_bound.const_mul K) (hmeas δ) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    exact hbd δ hδ.1 hδ.2.le u hu
  rw [mF_integral hB hδ.1]
  have heq : ∫ u in Set.Ioi (0:ℝ), mS (Real.exp (u / δ)) * Real.exp (-u)
      = ∫ u in Set.Ioi (0:ℝ), (((mS (Real.exp (u / δ)) - Real.log (u / δ)) * Real.exp (-u)
        + Real.log u * Real.exp (-u)) - Real.log δ * Real.exp (-u)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : (0:ℝ) < u := hu
    rw [Real.log_div hu0.ne' hδ.1.ne']
    ring
  have hi2 : MeasureTheory.IntegrableOn (fun u : ℝ =>
      (mS (Real.exp (u / δ)) - Real.log (u / δ)) * Real.exp (-u)
        + Real.log u * Real.exp (-u)) (Set.Ioi 0) := hi.add integrable_log_exp
  rw [heq, MeasureTheory.integral_sub hi2 (hexpi.const_mul _),
    MeasureTheory.integral_add hi integrable_log_exp, integral_log_exp,
    MeasureTheory.integral_const_mul, hexp]
  ring

noncomputable def mG (δ : ℝ) : ℝ :=
  ∑' p : Nat.Primes, -Real.log (1 - 1 / (p:ℝ) * (p:ℝ) ^ (-δ))

lemma mG_limit : Filter.Tendsto (fun δ : ℝ => mG δ + Real.log δ) (nhdsWithin 0 (Set.Ioi 0))
    (nhds 0) := by
  have hz : Filter.Tendsto (fun δ : ℝ => (δ:ℂ) * riemannZeta (1 + δ)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 1) := by
    have h1 : Filter.Tendsto (fun δ : ℝ => (1:ℂ) + δ) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 1 {1}ᶜ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Continuous fun δ : ℝ => (1:ℂ) + δ := by fun_prop
        have h := this.tendsto 0
        simp only [Complex.ofReal_zero, add_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        have h0 : (0:ℝ) < δ := hδ
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
        exact h0.ne'
    refine (riemannZeta_residue_one.comp h1).congr fun δ => ?_
    simp only [Function.comp, add_sub_cancel_left]
  have hexp : ∀ δ : ℝ, 0 < δ → riemannZeta (1 + δ) = ((Real.exp (mG δ) : ℝ) : ℂ) := by
    intro δ hδ
    rw [← riemannZeta_eulerProduct_exp_log (by simpa using hδ), Complex.ofReal_exp]
    congr 1
    unfold mG
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun p => ?_
    have hp0 : (0:ℝ) < (p:ℝ) := by exact_mod_cast p.prop.pos
    have hp1 : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast p.prop.one_lt.le
    have ha : (p:ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
    have ha0 : 0 ≤ (p:ℝ) ^ (-δ) := Real.rpow_nonneg hp0.le _
    have hh := prime_inv_le_half p.prop
    have hy0 : 0 ≤ 1 / (p:ℝ) := by positivity
    have hle : 1 / (p:ℝ) * (p:ℝ) ^ (-δ) ≤ 1 / 2 := by nlinarith
    have hpe : ((p:ℕ):ℂ) ^ (-(1 + (δ:ℂ))) = ((1 / (p:ℝ) * (p:ℝ) ^ (-δ) : ℝ) : ℂ) := by
      have h1 : 1 / (p:ℝ) * (p:ℝ) ^ (-δ) = (p:ℝ) ^ (-(1 + δ)) := by
        rw [neg_add, Real.rpow_add hp0, Real.rpow_neg_one, one_div]
      rw [h1, Complex.ofReal_cpow hp0.le]
      push_cast
      rfl
    rw [hpe, Complex.ofReal_neg, Complex.ofReal_log (by linarith), Complex.ofReal_sub,
      Complex.ofReal_one]
  have hr : Filter.Tendsto (fun δ : ℝ => δ * Real.exp (mG δ)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 1) := by
    have h := (Complex.continuous_re.tendsto 1).comp hz
    rw [Complex.one_re] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    simp only [Function.comp]
    rw [hexp δ hδ, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hr
  rw [Real.log_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have h0 : (0:ℝ) < δ := hδ
  simp only [Function.comp]
  rw [Real.log_mul h0.ne' (Real.exp_pos _).ne', Real.log_exp, add_comm]

lemma mF_primes (δ : ℝ) :
    mF δ = ∑' p : Nat.Primes, -Real.log (1 - 1 / (p:ℝ)) * (p:ℝ) ^ (-δ) := by
  unfold mF
  have h := tsum_subtype {p : ℕ | p.Prime} (fun n : ℕ => -Real.log (1 - 1 / (n:ℝ)) * (n:ℝ) ^ (-δ))
  refine Eq.trans (tsum_congr fun n => ?_) h.symm
  by_cases hn : n.Prime
  · rw [Set.indicator_of_mem (show n ∈ {p : ℕ | p.Prime} from hn), mw, if_pos hn]
  · rw [Set.indicator_of_notMem (show n ∉ {p : ℕ | p.Prime} from hn), mw, if_neg hn, zero_mul]

lemma primes_facts (p : Nat.Primes) {δ : ℝ} (hδ : 0 < δ) :
    0 < (p:ℝ) ^ (-δ) ∧ (p:ℝ) ^ (-δ) ≤ 1 ∧ 0 ≤ 1 / (p:ℝ) ∧ 1 / (p:ℝ) ≤ 1 / 2 := by
  have hp0 : (0:ℝ) < (p:ℝ) := by exact_mod_cast p.prop.pos
  have hp1 : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast p.prop.one_lt.le
  exact ⟨Real.rpow_pos_of_pos hp0 _, Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith),
    by positivity, prime_inv_le_half p.prop⟩

lemma summable_za {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun p : Nat.Primes => 1 / (p:ℝ) * (p:ℝ) ^ (-δ)) := by
  refine (Nat.Primes.summable_rpow.mpr (show -(1 + δ) < -1 by linarith)).congr fun p => ?_
  have hp0 : (0:ℝ) < (p:ℝ) := by exact_mod_cast p.prop.pos
  rw [neg_add, Real.rpow_add hp0, Real.rpow_neg_one, one_div]

lemma mF_sub_mG : Filter.Tendsto (fun δ : ℝ => mF δ - mG δ) (nhdsWithin 0 (Set.Ioi 0))
    (nhds 0) := by
  have hb : Summable (fun p : Nat.Primes => 2 * (1 / (p:ℝ)) ^ 2) := by
    refine Summable.mul_left 2 ?_
    refine (Nat.Primes.summable_rpow.mpr (show (-2:ℝ) < -1 by norm_num)).congr fun p => ?_
    have hp0 : (0:ℝ) < (p:ℝ) := by exact_mod_cast p.prop.pos
    rw [Real.rpow_neg hp0.le, one_div, inv_pow]
    norm_num
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := nhdsWithin (0:ℝ) (Set.Ioi 0))
    (f := fun (δ : ℝ) (p : Nat.Primes) => -Real.log (1 - 1 / (p:ℝ)) * (p:ℝ) ^ (-δ)
      - -Real.log (1 - 1 / (p:ℝ) * (p:ℝ) ^ (-δ))) (g := fun _ => (0:ℝ)) hb ?_ ?_
  · rw [tsum_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have h0 : (0:ℝ) < δ := hδ
    rw [mF_primes, mG]
    have hs := summable_za h0
    refine Summable.tsum_sub ?_ ?_
    · refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) (hs.mul_left 2)
      · obtain ⟨a1, a2, a3, a4⟩ := primes_facts p h0
        exact mul_nonneg (a3.trans (neglog_lower a4)) a1.le
      · obtain ⟨a1, a2, a3, a4⟩ := primes_facts p h0
        have : -Real.log (1 - 1 / (p:ℝ)) ≤ 2 * (1 / (p:ℝ)) :=
          (neglog_upper a4).trans (by nlinarith)
        calc _ ≤ 2 * (1 / (p:ℝ)) * (p:ℝ) ^ (-δ) := mul_le_mul_of_nonneg_right this a1.le
          _ = _ := by ring
    · refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) (hs.mul_left 2)
      · obtain ⟨a1, a2, a3, a4⟩ := primes_facts p h0
        have hz : 1 / (p:ℝ) * (p:ℝ) ^ (-δ) ≤ 1 / 2 := by nlinarith
        exact (mul_nonneg a3 a1.le).trans (neglog_lower hz)
      · obtain ⟨a1, a2, a3, a4⟩ := primes_facts p h0
        have hz : 1 / (p:ℝ) * (p:ℝ) ^ (-δ) ≤ 1 / 2 := by nlinarith
        have hz0 := mul_nonneg a3 a1.le
        exact (neglog_upper hz).trans (by nlinarith)
  · intro p
    have hp0 : (0:ℝ) < (p:ℝ) := by exact_mod_cast p.prop.pos
    have hh := prime_inv_le_half p.prop
    have h1 : Filter.Tendsto (fun δ : ℝ => (p:ℝ) ^ (-δ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hc : Continuous fun δ : ℝ => (p:ℝ) ^ (-δ) :=
        Real.continuous_const_rpow hp0.ne' |>.comp continuous_neg
      have := hc.tendsto 0
      simp only [neg_zero, Real.rpow_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun δ : ℝ => 1 - 1 / (p:ℝ) * (p:ℝ) ^ (-δ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 1 / (p:ℝ) * 1)) :=
      (h1.const_mul _).const_sub 1
    have h3 := (h2.log (by linarith)).neg
    have h4 := (h1.const_mul (-Real.log (1 - 1 / (p:ℝ)))).sub h3
    simpa using h4
  · filter_upwards [self_mem_nhdsWithin] with δ hδ p
    obtain ⟨a1, a2, a3, a4⟩ := primes_facts p (show (0:ℝ) < δ from hδ)
    set y := 1 / (p:ℝ)
    set a := (p:ℝ) ^ (-δ)
    have hz : y * a ≤ 1 / 2 := by nlinarith
    have hz0 := mul_nonneg a3 a1.le
    have e1 := neglog_lower a4
    have e2 := neglog_upper a4
    have e3 := neglog_lower hz
    have e4 := neglog_upper hz
    have f1 := mul_le_mul_of_nonneg_right e1 a1.le
    have f2 := mul_le_mul_of_nonneg_right e2 a1.le
    have f3 : y ^ 2 * a ≤ y ^ 2 := mul_le_of_le_one_right (sq_nonneg y) a2
    have f4 : (y * a) ^ 2 ≤ y ^ 2 := by
      have : y * a ≤ y := mul_le_of_le_one_right a3 a2
      exact pow_le_pow_left₀ hz0 this 2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith

/-- Mertens third theorem in logarithmic form -/
lemma mS_mertens : Filter.Tendsto (fun x : ℝ => mS x - Real.log (Real.log x))
    Filter.atTop (nhds Real.eulerMascheroniConstant) := by
  obtain ⟨B, hB⟩ := mS_asymp
  have h1 := mF_limit hB
  have h2 := mF_sub_mG.add mG_limit
  have h3 : Filter.Tendsto (fun δ : ℝ => mF δ + Real.log δ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (0 + 0)) := h2.congr fun δ => by ring
  have h4 := tendsto_nhds_unique h1 h3
  have h5 : B = Real.eulerMascheroniConstant := by linarith
  rwa [h5] at hB

noncomputable def mL (k n : ℕ) : ℝ :=
  if n.Prime then -Real.log (1 - 1 / (n:ℝ) + (1 - 1 / (n:ℝ)) ^ k / (n:ℝ)) else 0

lemma mfac_eq (k n : ℕ) : 1 - 1 / (n:ℝ) + (1 - 1 / (n:ℝ)) ^ k / (n:ℝ)
    = 1 - 1 / (n:ℝ) * (1 - (1 - 1 / (n:ℝ)) ^ k) := by ring

lemma mq_facts {n : ℕ} (hn : n.Prime) (k : ℕ) :
    0 < 1 / (n:ℝ) ∧ 1 / (n:ℝ) ≤ 1 / 2 ∧ 0 ≤ (1 - 1 / (n:ℝ)) ^ k ∧ (1 - 1 / (n:ℝ)) ^ k ≤ 1 ∧
      1 - (1 - 1 / (n:ℝ)) ^ k ≤ k * (1 / (n:ℝ)) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn.pos
  have h1 : 0 < 1 / (n:ℝ) := by positivity
  have h2 := prime_inv_le_half hn
  have h3 := one_add_mul_le_pow (a := -(1 / (n:ℝ))) (by linarith) k
  rw [← sub_eq_add_neg 1] at h3
  exact ⟨h1, h2, pow_nonneg (by linarith) k, pow_le_one₀ (by linarith) (by linarith),
    by linarith⟩

lemma mL_nonneg (k n : ℕ) : 0 ≤ mL k n := by
  unfold mL
  split_ifs with hn
  · obtain ⟨h1, h2, h3, h4, h5⟩ := mq_facts hn k
    rw [mfac_eq]
    refine le_trans ?_ (neglog_lower ?_)
    · exact mul_nonneg h1.le (by linarith)
    · nlinarith
  · exact le_rfl

lemma mL_le_mw (k n : ℕ) : mL k n ≤ mw n := by
  unfold mL mw
  split_ifs with hn
  · obtain ⟨h1, h2, h3, h4, h5⟩ := mq_facts hn k
    refine neg_le_neg (Real.log_le_log (by linarith) ?_)
    rw [mfac_eq]
    nlinarith
  · exact le_rfl

lemma mL_le_sq (k n : ℕ) : mL k n ≤ 2 * k * ((n:ℝ) ^ 2)⁻¹ := by
  unfold mL
  split_ifs with hn
  · obtain ⟨h1, h2, h3, h4, h5⟩ := mq_facts hn k
    rw [mfac_eq]
    set y := 1 / (n:ℝ) with hy
    set z := 1 - (1 - y) ^ k
    have hz0 : 0 ≤ z := by linarith
    have hz1 : z ≤ 1 := by linarith
    have h6 : 0 ≤ y * z := mul_nonneg h1.le hz0
    have h7 : y * z ≤ 1 / 2 := by nlinarith
    have h8 := neglog_upper h7
    have h9 : y * z ≤ y * (k * y) := mul_le_mul_of_nonneg_left h5 h1.le
    have h10 : ((n:ℝ) ^ 2)⁻¹ = y * y := by
      rw [hy, one_div, sq, mul_inv]
    rw [h10]
    nlinarith
  · positivity

lemma mw_sub_mL {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : mw n - mL k n ≤ 2 / k := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  unfold mL mw
  split_ifs with hn
  · obtain ⟨h1, h2, h3, h4, h5⟩ := mq_facts hn k
    rw [mfac_eq]
    set y := 1 / (n:ℝ) with hy
    set q := (1 - y) ^ k with hq
    have hq1 : q * (k * y) ≤ 1 := by
      have e1 : q ≤ Real.exp (-(k * y)) := by
        have : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
        calc q ≤ (Real.exp (-y)) ^ k := pow_le_pow_left₀ (by linarith) this k
          _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
      have e2 : k * y ≤ Real.exp (k * y) := by linarith [Real.add_one_le_exp (k * y)]
      calc q * (k * y) ≤ Real.exp (-(k * y)) * Real.exp (k * y) :=
            mul_le_mul e1 e2 (by positivity) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hp : 0 < 1 - y := by linarith
    have hf : 0 < 1 - y * (1 - q) := by nlinarith
    have h6 : -Real.log (1 - y) - -Real.log (1 - y * (1 - q))
        = Real.log ((1 - y * (1 - q)) / (1 - y)) := by
      rw [Real.log_div hf.ne' hp.ne']; ring
    rw [h6]
    refine (Real.log_le_sub_one_of_pos (div_pos hf hp)).trans ?_
    have h7 : (1 - y * (1 - q)) / (1 - y) - 1 = q * y / (1 - y) := by
      field_simp
      ring
    rw [h7, div_le_div_iff₀ hp hk0]
    nlinarith
  · rw [sub_zero]; positivity

lemma summable_mL (k : ℕ) : Summable (mL k) :=
  Summable.of_nonneg_of_le (mL_nonneg k) (mL_le_sq k)
    ((Real.summable_nat_pow_inv.mpr (by norm_num)).mul_left _)

lemma mL_upper (k N : ℕ) (hN : 1 ≤ N) :
    ∑' n, mL k n ≤ ∑ n ∈ Finset.Icc 0 N, mw n + 2 * k / N := by
  refine Real.tsum_le_of_sum_range_le (mL_nonneg k) fun m => ?_
  have h1 : ∑ n ∈ Finset.range m, mL k n
      ≤ ∑ n ∈ Finset.Icc 0 N ∪ Finset.Ioc N (N + m), mL k n := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => mL_nonneg k i
    intro i hi
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc] at *
    omega
  have hd : Disjoint (Finset.Icc 0 N) (Finset.Ioc N (N + m)) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at *
    omega
  rw [Finset.sum_union hd] at h1
  have h2 : ∑ n ∈ Finset.Icc 0 N, mL k n ≤ ∑ n ∈ Finset.Icc 0 N, mw n :=
    Finset.sum_le_sum fun n _ => mL_le_mw k n
  have h3 : ∑ n ∈ Finset.Ioc N (N + m), mL k n ≤ 2 * k / N := by
    calc _ ≤ ∑ n ∈ Finset.Ioc N (N + m), 2 * (k:ℝ) * ((n:ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum fun n _ => mL_le_sq k n
      _ = 2 * k * ∑ n ∈ Finset.Ioc N (N + m), ((n:ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ 2 * k * (N:ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := N) (n := N + m) (by omega) (by omega)
          have h0 : (0:ℝ) ≤ ((N + m : ℕ) : ℝ)⁻¹ := by positivity
          linarith
      _ = _ := by rw [div_eq_mul_inv]
  linarith

lemma mL_lower {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    ∑ n ∈ Finset.Icc 0 N, mw n - (N + 1) * (2 / k) ≤ ∑' n, mL k n := by
  have h1 := (summable_mL k).sum_le_tsum (Finset.Icc 0 N) fun i _ => mL_nonneg k i
  have h2 : ∑ n ∈ Finset.Icc 0 N, (mw n - mL k n) ≤ ∑ _n ∈ Finset.Icc 0 N, (2:ℝ) / k :=
    Finset.sum_le_sum fun n _ => mw_sub_mL hk n
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h2
  push_cast at h2
  linarith

lemma mL_prime (k : ℕ) {n : ℕ} (hn : n.Prime) :
    mL k n = -Real.log (1 - 1 / (n:ℝ) + (1 - 1 / (n:ℝ)) ^ k / (n:ℝ)) := by
  rw [mL, if_pos hn]

lemma c_eq_exp (k : ℕ) : c k = Real.exp (-∑' n, mL k n) := by
  have hsub : ∑' n, mL k n
      = ∑' p : Nat.Primes, -Real.log (1 - 1 / (p:ℝ) + (1 - 1 / (p:ℝ)) ^ k / (p:ℝ)) := by
    have h := tsum_subtype {p : ℕ | p.Prime}
      (fun n : ℕ => -Real.log (1 - 1 / (n:ℝ) + (1 - 1 / (n:ℝ)) ^ k / (n:ℝ)))
    refine Eq.trans (tsum_congr fun n => ?_) h.symm
    by_cases hn : n.Prime
    · rw [Set.indicator_of_mem (show n ∈ {p : ℕ | p.Prime} from hn), mL, if_pos hn]
    · rw [Set.indicator_of_notMem (show n ∉ {p : ℕ | p.Prime} from hn), mL, if_neg hn]
  have hs : Summable (fun p : Nat.Primes =>
      Real.log (1 - 1 / (p:ℝ) + (1 - 1 / (p:ℝ)) ^ k / (p:ℝ))) := by
    have h := ((summable_mL k).subtype {p : ℕ | p.Prime}).neg
    refine h.congr fun p => ?_
    exact (congrArg Neg.neg (mL_prime k (show Nat.Prime p.1 from p.prop))).trans (neg_neg _)
  have hpos : ∀ p : Nat.Primes, 0 < 1 - 1 / (p:ℝ) + (1 - 1 / (p:ℝ)) ^ k / (p:ℝ) := by
    intro p
    obtain ⟨h1, h2, h3, h4, h5⟩ := mq_facts p.prop k
    rw [mfac_eq]
    nlinarith
  rw [hsub, tsum_neg, neg_neg]
  exact (Real.rexp_tsum_eq_tprod hpos hs).symm

lemma loglog_div : Filter.Tendsto (fun k : ℕ => Real.log (Real.log k) / Real.log k)
    Filter.atTop (nhds 0) :=
  (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop).comp
    tendsto_natCast_atTop_atTop

lemma mL_limit : Filter.Tendsto (fun k : ℕ => ∑' n, mL k n - Real.log (Real.log k))
    Filter.atTop (nhds Real.eulerMascheroniConstant) := by
  have hnat : Filter.Tendsto (fun k : ℕ => (k:ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hlog : Filter.Tendsto (fun k : ℕ => Real.log (k:ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hnat
  have hinv : Filter.Tendsto (fun k : ℕ => (Real.log (k:ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have hXt : Filter.Tendsto (fun k : ℕ => (k:ℝ) * Real.log k) Filter.atTop Filter.atTop :=
    hnat.atTop_mul_atTop₀ hlog
  have hYt : Filter.Tendsto (fun k : ℕ => (k:ℝ) / Real.log k) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun x : ℝ => x / Real.log x) Filter.atTop Filter.atTop := by
      have h2 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      have h3 : Filter.Tendsto (fun x : ℝ => Real.log x / id x) Filter.atTop
          (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨h2, ?_⟩
        filter_upwards [Filter.eventually_gt_atTop 1] with x hx
        exact div_pos (Real.log_pos hx) (lt_trans one_pos hx)
      refine h3.inv_tendsto_nhdsGT_zero.congr fun x => ?_
      simp only [Pi.inv_apply, id, inv_div]
    exact h1.comp hnat
  have hlX : Filter.Tendsto (fun k : ℕ => Real.log (Real.log ((k:ℝ) * Real.log k))
      - Real.log (Real.log k)) Filter.atTop (nhds 0) := by
    have h1 := (loglog_div.const_add 1).log (by norm_num)
    rw [add_zero, Real.log_one] at h1
    refine h1.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 1, hnat.eventually_gt_atTop 0] with k hk hk0
    have hll : 0 < Real.log (Real.log k) := Real.log_pos hk
    have hl0 : 0 < Real.log (k:ℝ) := by linarith
    rw [Real.log_mul hk0.ne' hl0.ne', ← Real.log_div (by linarith) hl0.ne']
    congr 1
    field_simp
  have hlY : Filter.Tendsto (fun k : ℕ => Real.log (Real.log ((k:ℝ) / Real.log k))
      - Real.log (Real.log k)) Filter.atTop (nhds 0) := by
    have h1 := (loglog_div.const_sub 1).log (by norm_num)
    rw [sub_zero, Real.log_one] at h1
    refine h1.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 1, hnat.eventually_gt_atTop 0] with k hk hk0
    have hl0 : 0 < Real.log (k:ℝ) := by linarith
    have hll : Real.log (Real.log k) < Real.log k := by
      linarith [Real.log_le_sub_one_of_pos hl0]
    rw [Real.log_div hk0.ne' hl0.ne', ← Real.log_div (by linarith) hl0.ne']
    congr 1
    field_simp
  have hup : Filter.Tendsto (fun k : ℕ => (mS ((k:ℝ) * Real.log k)
      - Real.log (Real.log ((k:ℝ) * Real.log k)))
      + (Real.log (Real.log ((k:ℝ) * Real.log k)) - Real.log (Real.log k))
      + 4 * (Real.log (k:ℝ))⁻¹) Filter.atTop (nhds Real.eulerMascheroniConstant) := by
    have := ((mS_mertens.comp hXt).add hlX).add (hinv.const_mul 4)
    simpa only [Function.comp_def, mul_zero, add_zero] using this
  have hlo : Filter.Tendsto (fun k : ℕ => (mS ((k:ℝ) / Real.log k)
      - Real.log (Real.log ((k:ℝ) / Real.log k)))
      + (Real.log (Real.log ((k:ℝ) / Real.log k)) - Real.log (Real.log k))
      - (2 * (Real.log (k:ℝ))⁻¹ + 2 * (k:ℝ)⁻¹)) Filter.atTop
      (nhds Real.eulerMascheroniConstant) := by
    have := ((mS_mertens.comp hYt).add hlY).sub
      ((hinv.const_mul 2).add ((tendsto_inv_atTop_zero.comp hnat).const_mul 2))
    simpa only [Function.comp_def, mul_zero, add_zero, sub_zero] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [hlog.eventually_gt_atTop 1, Filter.eventually_ge_atTop 1] with k hk hk1
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk1
    have hl0 : 0 < Real.log (k:ℝ) := by linarith
    have h1 := mL_lower hk1 ⌊(k:ℝ) / Real.log k⌋₊
    have h2 : (⌊(k:ℝ) / Real.log k⌋₊ : ℝ) ≤ (k:ℝ) / Real.log k := Nat.floor_le (by positivity)
    have h3 : ((⌊(k:ℝ) / Real.log k⌋₊ : ℝ) + 1) * (2 / k)
        ≤ 2 * (Real.log (k:ℝ))⁻¹ + 2 * (k:ℝ)⁻¹ := by
      calc _ ≤ ((k:ℝ) / Real.log k + 1) * (2 / k) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by field_simp
    unfold mS
    linarith
  · filter_upwards [hlog.eventually_gt_atTop 1, Filter.eventually_ge_atTop 1] with k hk hk1
    have hk0 : (1:ℝ) ≤ k := by exact_mod_cast hk1
    have hl0 : 0 < Real.log (k:ℝ) := by linarith
    have hX1 : 1 ≤ (k:ℝ) * Real.log k := by nlinarith
    have hN : 1 ≤ ⌊(k:ℝ) * Real.log k⌋₊ := (Nat.one_le_floor_iff _).mpr hX1
    have h1 := mL_upper k _ hN
    have hN' : (1:ℝ) ≤ (⌊(k:ℝ) * Real.log k⌋₊ : ℝ) := by exact_mod_cast hN
    have h2 := Nat.lt_floor_add_one ((k:ℝ) * Real.log k)
    have h3 : 2 * (k:ℝ) / (⌊(k:ℝ) * Real.log k⌋₊ : ℝ) ≤ 4 * (Real.log (k:ℝ))⁻¹ := by
      rw [div_le_iff₀ (by linarith), mul_assoc, inv_mul_eq_div, ← mul_div_assoc,
        le_div_iff₀ hl0]
      nlinarith
    unfold mS
    linarith

end OeisA361148Corrected

open OMA.S_oeis_a361148 OeisA361148Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a361148.main := by
  refine ((Real.continuous_exp.tendsto _).comp mL_limit.neg).congr' ?_
  filter_upwards [(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop 0] with k hk
  have hk' : 0 < Real.log (k:ℝ) := hk
  simp only [Function.comp]
  rw [c_eq_exp, neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hk', mul_comm]
