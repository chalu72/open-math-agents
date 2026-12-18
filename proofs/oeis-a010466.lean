import OMAStatements.S_oeis_a010466

import Mathlib

/-!
# OEIS A010466: Plouffe's series Sum A210067(k) / exp(k*Pi) equals sqrt 8 - 2

The series is (theta_4(q) / theta_3(q^2))^2 at q = exp(-pi); its value follows from the theta transformation
and two elementary theta identities.
-/

namespace A010466Corrected
open OMA.S_oeis_a010466

noncomputable def thZ (y : ℝ) : ℝ := ∑' m : ℤ, y ^ (m.natAbs ^ 2)

lemma thZ_summable_nat {y : ℝ} (hy : |y| < 1) : Summable (fun k : ℕ => ‖y ^ (k ^ 2)‖) := by
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    (summable_geometric_of_lt_one (abs_nonneg y) hy)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_of_le_one (abs_nonneg y) hy.le (by rw [sq]; exact Nat.le_mul_self k)

lemma thZ_summable {y : ℝ} (hy : |y| < 1) : Summable (fun m : ℤ => ‖y ^ (m.natAbs ^ 2)‖) := by
  apply Summable.of_nat_of_neg
  · simpa using thZ_summable_nat hy
  · simpa using thZ_summable_nat hy

lemma thZ_add_neg {y : ℝ} (hy : |y| < 1) : thZ y + thZ (-y) = 2 * thZ (y ^ 4) := by
  have h1 := (thZ_summable hy).of_norm
  have h2 := (thZ_summable (y := -y) (by rwa [abs_neg])).of_norm
  unfold thZ
  rw [← h1.tsum_add h2, ← tsum_mul_left]
  have inj : Function.Injective (fun m : ℤ => 2 * m) := fun a b h => by simp only at h; omega
  have supp : Function.support (fun n : ℤ => y ^ (n.natAbs ^ 2) + (-y) ^ (n.natAbs ^ 2))
      ⊆ Set.range (fun m : ℤ => 2 * m) := by
    intro n hn
    rcases Int.even_or_odd n with ⟨r, hr⟩ | ho
    · exact ⟨r, by simp only; omega⟩
    · exfalso
      apply hn
      have hk : Odd (n.natAbs ^ 2) := (Int.natAbs_odd.mpr ho).pow
      simp only
      rw [neg_pow, hk.neg_one_pow]
      ring
  rw [← Function.Injective.tsum_eq inj supp]
  refine tsum_congr (fun m => ?_)
  have e : (2 * m).natAbs ^ 2 = 4 * m.natAbs ^ 2 := by rw [Int.natAbs_mul]; ring
  rw [e, neg_pow, Even.neg_one_pow ⟨2 * m.natAbs ^ 2, by ring⟩, pow_mul]
  ring

lemma natAbs_sq_add (c d : ℤ) :
    (c + d).natAbs ^ 2 + (c - d).natAbs ^ 2 = 2 * (c.natAbs ^ 2 + d.natAbs ^ 2) := by
  have h : (((c + d).natAbs ^ 2 + (c - d).natAbs ^ 2 : ℕ) : ℤ)
      = ((2 * (c.natAbs ^ 2 + d.natAbs ^ 2) : ℕ) : ℤ) := by
    push_cast
    simp only [sq_abs]
    ring
  exact_mod_cast h

lemma thZ_mul_self {y : ℝ} (hy : |y| < 1) :
    thZ y * thZ y = ∑' p : ℤ × ℤ, y ^ (p.1.natAbs ^ 2) * y ^ (p.2.natAbs ^ 2) :=
  tsum_mul_tsum_of_summable_norm (thZ_summable hy) (thZ_summable hy)

lemma thZ_mul_summable {y : ℝ} (hy : |y| < 1) :
    Summable (fun p : ℤ × ℤ => y ^ (p.1.natAbs ^ 2) * y ^ (p.2.natAbs ^ 2)) :=
  summable_mul_of_summable_norm (f := fun m : ℤ => y ^ (m.natAbs ^ 2))
    (g := fun m : ℤ => y ^ (m.natAbs ^ 2)) (thZ_summable hy) (thZ_summable hy)

lemma thZ_sq_add {y : ℝ} (hy : |y| < 1) : thZ y ^ 2 + thZ (-y) ^ 2 = 2 * thZ (y ^ 2) ^ 2 := by
  have hy' : |-y| < 1 := by rwa [abs_neg]
  have hy2 : |y ^ 2| < 1 := by
    rw [abs_pow]; nlinarith [abs_nonneg y]
  rw [sq (thZ y), sq (thZ (-y)), sq (thZ (y ^ 2)), thZ_mul_self hy, thZ_mul_self hy',
    thZ_mul_self hy2, ← (thZ_mul_summable hy).tsum_add (thZ_mul_summable hy'), ← tsum_mul_left]
  have inj : Function.Injective (fun p : ℤ × ℤ => (p.1 + p.2, p.1 - p.2)) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have supp : Function.support (fun p : ℤ × ℤ => y ^ (p.1.natAbs ^ 2) * y ^ (p.2.natAbs ^ 2)
      + (-y) ^ (p.1.natAbs ^ 2) * (-y) ^ (p.2.natAbs ^ 2))
      ⊆ Set.range (fun p : ℤ × ℤ => (p.1 + p.2, p.1 - p.2)) := by
    rintro ⟨a, b⟩ hn
    rcases Int.even_or_odd (a + b) with ⟨r, hr⟩ | ho
    · exact ⟨(r, a - r), Prod.ext (by simp only; omega) (by simp only; omega)⟩
    · exfalso
      apply hn
      have hk : Odd (a.natAbs ^ 2 + b.natAbs ^ 2) := by
        rcases Int.even_or_odd a with ha | ha
        · have hb : Odd b := by
            rcases Int.even_or_odd b with hb | hb
            · exact absurd ho (Int.not_odd_iff_even.mpr (ha.add hb))
            · exact hb
          exact Even.add_odd (Even.pow_of_ne_zero (Int.natAbs_even.mpr ha) two_ne_zero)
            (Int.natAbs_odd.mpr hb).pow
        · have hb : Even b := by
            rcases Int.even_or_odd b with hb | hb
            · exact hb
            · exact absurd ho (Int.not_odd_iff_even.mpr (ha.add_odd hb))
          exact Odd.add_even (Int.natAbs_odd.mpr ha).pow
            (Even.pow_of_ne_zero (Int.natAbs_even.mpr hb) two_ne_zero)
      simp only
      rw [← pow_add, ← pow_add, neg_pow, hk.neg_one_pow]
      ring
  rw [← Function.Injective.tsum_eq inj supp]
  refine tsum_congr (fun p => ?_)
  simp only
  rw [← pow_add, ← pow_add, natAbs_sq_add, pow_mul, pow_mul, neg_sq, pow_add]
  ring

lemma thZ_exp (c : ℝ) : thZ (Real.exp c) = ∑' n : ℤ, Real.exp (c * (n : ℝ) ^ 2) := by
  unfold thZ
  refine tsum_congr (fun n => ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  simp only [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  ring

lemma thZ_poisson :
    thZ (Real.exp (-Real.pi * 2)) = thZ (Real.exp (-Real.pi / 2)) / Real.sqrt 2 := by
  rw [thZ_exp, thZ_exp, Real.tsum_exp_neg_mul_int_sq (a := 2) two_pos, Real.sqrt_eq_rpow]
  ring

lemma thZ_ge_one {y : ℝ} (hy0 : 0 ≤ y) (hy : |y| < 1) : 1 ≤ thZ y := by
  have h := (thZ_summable hy).of_norm.le_tsum 0 (fun j _ => pow_nonneg hy0 _)
  norm_num at h
  exact h

lemma key_value : thZ (-Real.exp (-Real.pi)) ^ 2
    = (Real.sqrt 8 - 2) * thZ (Real.exp (-Real.pi) ^ 2) ^ 2 := by
  set q0 := Real.exp (-Real.pi / 2) with hq0
  have hq0p : 0 < q0 := Real.exp_pos _
  have hq0l : q0 < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hq0a : |q0| < 1 := by rw [abs_of_pos hq0p]; exact hq0l
  have hq0a2 : |q0 ^ 2| < 1 := by
    rw [abs_pow, abs_of_pos hq0p]; nlinarith
  have e1 : Real.exp (-Real.pi) = q0 ^ 2 := by
    rw [hq0, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : Real.exp (-Real.pi * 2) = q0 ^ 4 := by
    rw [hq0, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have i1 := thZ_add_neg hq0a
  have i2 := thZ_sq_add hq0a
  have i3 := thZ_sq_add hq0a2
  have i4 := thZ_poisson
  rw [e2, ← hq0] at i4
  rw [← pow_mul] at i3
  rw [e1, ← pow_mul]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hA : thZ q0 = Real.sqrt 2 * thZ (q0 ^ 4) := by
    rw [i4]; field_simp
  have hB : thZ (-q0) = 2 * thZ (q0 ^ 4) - Real.sqrt 2 * thZ (q0 ^ 4) := by linarith
  rw [h8]
  norm_num at i3 ⊢
  linear_combination i3 + (1 / 2) * i2 - (1 / 2) * (thZ q0 + Real.sqrt 2 * thZ (q0 ^ 4)) * hA
    - (1 / 2) * (thZ (-q0) + 2 * thZ (q0 ^ 4) - Real.sqrt 2 * thZ (q0 ^ 4))
      * hB
    - thZ (q0 ^ 4) ^ 2 * hs


/-! ## Part A: from power series to real series at q = exp(-pi) -/

noncomputable def evalQ (P : PowerSeries ℝ) : ℝ :=
  ∑' n : ℕ, PowerSeries.coeff n P * Real.exp (-Real.pi) ^ n

def AbsQ (P : PowerSeries ℝ) : Prop :=
  Summable (fun n : ℕ => ‖PowerSeries.coeff n P * Real.exp (-Real.pi) ^ n‖)

lemma expq_pos : 0 < Real.exp (-Real.pi) := Real.exp_pos _

lemma three_expq_lt : 3 * Real.exp (-Real.pi) < 1 := by
  have h1 := Real.add_one_lt_exp Real.pi_pos.ne'
  have h2 := Real.two_le_pi
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  linarith

lemma expq_abs_lt : |Real.exp (-Real.pi)| < 1 := by
  rw [abs_of_pos expq_pos]; linarith [three_expq_lt, expq_pos]

lemma absQ_mul {P Q : PowerSeries ℝ} (hP : AbsQ P) (hQ : AbsQ Q) :
    AbsQ (P * Q) ∧ evalQ (P * Q) = evalQ P * evalQ Q := by
  have hc : ∀ n : ℕ, PowerSeries.coeff n (P * Q) * Real.exp (-Real.pi) ^ n
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (PowerSeries.coeff p.1 P * Real.exp (-Real.pi) ^ p.1)
            * (PowerSeries.coeff p.2 Q * Real.exp (-Real.pi) ^ p.2) := by
    intro n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [← hp, pow_add]
    ring
  refine ⟨?_, ?_⟩
  · exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hP hQ).congr
      (fun n => by rw [hc])
  · unfold evalQ
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP hQ]
    exact tsum_congr hc

lemma absQ_of_le (P : PowerSeries ℝ) (r C : ℝ) (hr0 : 0 ≤ r) (hr : r * Real.exp (-Real.pi) < 1)
    (h : ∀ n, |PowerSeries.coeff n P| ≤ C * r ^ n) : AbsQ P := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (mul_nonneg hr0 expq_pos.le) hr).mul_left C)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos expq_pos, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h n) (pow_nonneg expq_pos.le _)

lemma t_abs_le (n : ℕ) : |t n| ≤ 2 := by
  unfold t
  split_ifs <;> norm_num

lemma coeff_phiSq (n : ℕ) :
    PowerSeries.coeff n phiSq = if n % 2 = 0 then t (n / 2) else 0 := by
  rw [show phiSq = PowerSeries.mk fun n => if n % 2 = 0 then t (n / 2) else 0 from rfl,
    PowerSeries.coeff_mk]

lemma coeff_phiNeg (n : ℕ) : PowerSeries.coeff n phiNeg = (-1) ^ n * t n := by
  rw [show phiNeg = PowerSeries.mk fun n => (-1) ^ n * t n from rfl, PowerSeries.coeff_mk]

lemma coeff_phiSq_abs (n : ℕ) : |PowerSeries.coeff n phiSq| ≤ 2 := by
  rw [coeff_phiSq]
  split_ifs
  · exact t_abs_le _
  · norm_num

lemma coeff_phiSq_zero : PowerSeries.coeff 0 phiSq = 1 := by
  rw [coeff_phiSq]
  simp [t]

lemma phiSq_mul_inv : phiSq * phiSq⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_phiSq_zero]
  exact one_ne_zero

lemma geo_ad (n : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, 2 * (3 : ℝ) ^ p.2 = 3 ^ (n + 1) - 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.Nat.sum_antidiagonal_succ']
    have h : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, 2 * (3 : ℝ) ^ (p.2 + 1)
        = 3 * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, 2 * (3 : ℝ) ^ p.2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun p _ => by ring)
    rw [h, ih]
    ring

lemma coeff_inv_bound (n : ℕ) : |PowerSeries.coeff n phiSq⁻¹| ≤ 3 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · have e := congrArg (PowerSeries.coeff 0) phiSq_mul_inv
      rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        coeff_phiSq_zero, one_mul, PowerSeries.coeff_one, if_pos rfl] at e
      rw [e]
      norm_num
    · have e := congrArg (PowerSeries.coeff (n + 1)) phiSq_mul_inv
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_phiSq_zero, one_mul,
        PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)] at e
      have hd : PowerSeries.coeff (n + 1) phiSq⁻¹
          = -∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
              PowerSeries.coeff (p.1 + 1) phiSq * PowerSeries.coeff p.2 phiSq⁻¹ := by
        linarith
      rw [hd, abs_neg]
      calc |∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
              PowerSeries.coeff (p.1 + 1) phiSq * PowerSeries.coeff p.2 phiSq⁻¹|
          ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
              |PowerSeries.coeff (p.1 + 1) phiSq * PowerSeries.coeff p.2 phiSq⁻¹| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, 2 * (3 : ℝ) ^ p.2 := by
            refine Finset.sum_le_sum (fun p hp => ?_)
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
            rw [abs_mul]
            exact mul_le_mul (coeff_phiSq_abs _) (ih p.2 (by omega)) (abs_nonneg _)
              (by norm_num)
        _ = 3 ^ (n + 1) - 1 := geo_ad n
        _ ≤ 3 ^ (n + 1) := by linarith

lemma absQ_phiSq : AbsQ phiSq :=
  absQ_of_le phiSq 1 2 zero_le_one (by linarith [three_expq_lt, expq_pos])
    (fun n => by rw [one_pow, mul_one]; exact coeff_phiSq_abs n)

lemma absQ_phiNeg : AbsQ phiNeg :=
  absQ_of_le phiNeg 1 2 zero_le_one (by linarith [three_expq_lt, expq_pos])
    (fun n => by
      rw [one_pow, mul_one, coeff_phiNeg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact t_abs_le n)

lemma absQ_inv : AbsQ phiSq⁻¹ :=
  absQ_of_le phiSq⁻¹ 3 1 (by norm_num) three_expq_lt
    (fun n => by rw [one_mul]; exact coeff_inv_bound n)

lemma evalQ_one : evalQ 1 = 1 := by
  unfold evalQ
  rw [tsum_eq_single 0 (fun n hn => by rw [PowerSeries.coeff_one, if_neg hn, zero_mul])]
  simp

/-! ## The coefficient series of phi -/

lemma t_sq_succ (k : ℕ) : t (k ^ 2 + 2 * k + 1) = 2 := by
  unfold t
  rw [show k ^ 2 + 2 * k + 1 = (k + 1) ^ 2 by ring, Nat.sqrt_eq', if_neg (by positivity),
    if_pos (by ring)]

lemma t_succ_eq_zero (n : ℕ) (h : n ∉ Set.range (fun k : ℕ => k ^ 2 + 2 * k)) : t (n + 1) = 0 := by
  unfold t
  rw [if_neg (Nat.succ_ne_zero n)]
  split_ifs with hs
  · exfalso
    apply h
    have hr : Nat.sqrt (n + 1) ≠ 0 := by
      intro h0
      rw [h0] at hs
      omega
    obtain ⟨k, hk⟩ : ∃ k, Nat.sqrt (n + 1) = k + 1 := ⟨Nat.sqrt (n + 1) - 1, by omega⟩
    rw [hk] at hs
    exact ⟨k, by simp only; nlinarith⟩
  · rfl

lemma thZ_split {y : ℝ} (hy : |y| < 1) : thZ y = 1 + 2 * ∑' n : ℕ, y ^ ((n + 1) ^ 2) := by
  have hz := (thZ_summable hy).of_norm
  have hz1 : Summable (fun n : ℕ => y ^ (((n : ℤ)).natAbs ^ 2)) := by
    exact hz.comp_injective Nat.cast_injective
  have hz2 : Summable (fun n : ℕ => y ^ ((-((n : ℤ) + 1)).natAbs ^ 2)) := by
    exact hz.comp_injective (fun a b h => by omega)
  have f1 : (fun n : ℕ => y ^ (((n : ℤ)).natAbs ^ 2)) = fun n : ℕ => y ^ (n ^ 2) :=
    funext (fun n => by rw [show ((n : ℤ)).natAbs = n by omega])
  have f2 : (fun n : ℕ => y ^ ((-((n : ℤ) + 1)).natAbs ^ 2)) = fun n : ℕ => y ^ ((n + 1) ^ 2) :=
    funext (fun n => by rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega])
  unfold thZ
  rw [tsum_of_nat_of_neg_add_one (f := fun m : ℤ => y ^ (m.natAbs ^ 2)) hz1 hz2]
  rw [f1] at hz1
  have g1 : ∑' n : ℕ, y ^ (((n : ℤ)).natAbs ^ 2) = ∑' n : ℕ, y ^ (n ^ 2) := by rw [f1]
  have g2 : ∑' n : ℕ, y ^ ((-((n : ℤ) + 1)).natAbs ^ 2) = ∑' n : ℕ, y ^ ((n + 1) ^ 2) := by
    rw [f2]
  rw [g1, g2, hz1.tsum_eq_zero_add]
  rw [show (0 : ℕ) ^ 2 = 0 from rfl, pow_zero]
  ring

lemma tnat_split {y : ℝ} (hy : |y| < 1) :
    ∑' n : ℕ, t n * y ^ n = 1 + 2 * ∑' n : ℕ, y ^ ((n + 1) ^ 2) := by
  have hsn : Summable (fun n : ℕ => t n * y ^ n) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg y) hy).mul_left 2)
      (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (t_abs_le n) (pow_nonneg (abs_nonneg y) _)
  have inj : Function.Injective (fun k : ℕ => k ^ 2 + 2 * k) := by
    intro a b h
    simp only at h
    rcases lt_trichotomy a b with hab | hab | hab
    · nlinarith
    · exact hab
    · nlinarith
  have supp : Function.support (fun n : ℕ => t (n + 1) * y ^ (n + 1))
      ⊆ Set.range (fun k : ℕ => k ^ 2 + 2 * k) := by
    intro n hn
    by_contra h
    apply hn
    show t (n + 1) * y ^ (n + 1) = 0
    rw [t_succ_eq_zero n h, zero_mul]
  have e3 : ∑' n : ℕ, t (n + 1) * y ^ (n + 1) = 2 * ∑' n : ℕ, y ^ ((n + 1) ^ 2) := by
    rw [← Function.Injective.tsum_eq inj supp, ← tsum_mul_left]
    refine tsum_congr (fun k => ?_)
    rw [t_sq_succ, show k ^ 2 + 2 * k + 1 = (k + 1) ^ 2 by ring]
  rw [hsn.tsum_eq_zero_add, e3, show t 0 = 1 by unfold t; rw [if_pos rfl], pow_zero, one_mul]

lemma theta_nat {y : ℝ} (hy : |y| < 1) : ∑' n : ℕ, t n * y ^ n = thZ y := by
  rw [tnat_split hy, thZ_split hy]

lemma evalQ_phiNeg : evalQ phiNeg = thZ (-Real.exp (-Real.pi)) := by
  have hq : |-Real.exp (-Real.pi)| < 1 := by rw [abs_neg]; exact expq_abs_lt
  rw [← theta_nat hq]
  unfold evalQ
  refine tsum_congr (fun n => ?_)
  rw [coeff_phiNeg, neg_pow (Real.exp (-Real.pi))]
  ring

lemma evalQ_phiSq : evalQ phiSq = thZ (Real.exp (-Real.pi) ^ 2) := by
  have hq2 : |Real.exp (-Real.pi) ^ 2| < 1 := by
    rw [abs_pow, abs_of_pos expq_pos]
    nlinarith [three_expq_lt, expq_pos]
  rw [← theta_nat hq2]
  unfold evalQ
  have inj : Function.Injective (fun m : ℕ => 2 * m) := fun a b h => by simp only at h; omega
  have supp : Function.support
      (fun n : ℕ => PowerSeries.coeff n phiSq * Real.exp (-Real.pi) ^ n)
      ⊆ Set.range (fun m : ℕ => 2 * m) := by
    intro n hn
    by_contra h
    apply hn
    simp only
    rw [coeff_phiSq, if_neg (fun h2 => h ⟨n / 2, by simp only; omega⟩), zero_mul]
  rw [← Function.Injective.tsum_eq inj supp]
  refine tsum_congr (fun m => ?_)
  rw [coeff_phiSq, if_pos (by omega), show 2 * m / 2 = m by omega, pow_mul]

/-! ## Assembly -/

lemma evalQ_inv : evalQ phiSq⁻¹ = (thZ (Real.exp (-Real.pi) ^ 2))⁻¹ := by
  have h := (absQ_mul absQ_phiSq absQ_inv).2
  rw [phiSq_mul_inv, evalQ_one, evalQ_phiSq] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

end A010466Corrected

open OMA.S_oeis_a010466 A010466Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a010466.main := by
  obtain ⟨hR, hER⟩ := absQ_mul absQ_phiNeg absQ_inv
  obtain ⟨hRR, hERR⟩ := absQ_mul hR hR
  have e : (fun k : ℕ => A210067 k / Real.exp (k * Real.pi))
      = fun k : ℕ => PowerSeries.coeff k ((phiNeg * phiSq⁻¹) * (phiNeg * phiSq⁻¹))
          * Real.exp (-Real.pi) ^ k := by
    funext k
    rw [show A210067 k = PowerSeries.coeff k ((phiNeg * phiSq⁻¹) ^ 2) from rfl, sq,
      div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [e, hRR.of_norm.hasSum_iff]
  change evalQ ((phiNeg * phiSq⁻¹) * (phiNeg * phiSq⁻¹)) = _
  have hz : 1 ≤ thZ (Real.exp (-Real.pi) ^ 2) := by
    apply thZ_ge_one (pow_nonneg expq_pos.le 2)
    rw [abs_pow, abs_of_pos expq_pos]
    nlinarith [three_expq_lt, expq_pos]
  rw [hERR, hER, evalQ_phiNeg, evalQ_inv]
  have hk := key_value
  field_simp
  linarith
