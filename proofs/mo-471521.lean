import OMAStatements.S_mo_471521

import Mathlib

/-!
# p divides the z^(p-1) coefficient of 2F1(1/12,5/12;1;z)^24 - 2F1(1/12,7/12;1;z)^24 for every prime p ≥ 5

Write F = 2F1(1/12,5/12;1;z), G = 2F1(1/12,7/12;1;z), B_s = (1 - z)^(-s) and φ = z/(z - 1).
1. Pfaff's transformation, proved coefficientwise from the Vandermonde convolution: G = B_(1/12) · F(φ).
2. Raising to the 24th power (substitution is a ring homomorphism, B_s B_t = B_(s+t)): G^24 = B_2 · (F^24)(φ).
   With F^24 = Σ h_n z^n this gives [z^N] G^24 = Σ_{n ≤ N} (-1)^n C(N+1, n+1) h_n.
3. For N = p - 1 (even) the term n = N is h_N, so [z^(p-1)] (F^24 - G^24) = - Σ_{n < p-1} (-1)^n C(p, n+1) h_n.
4. p divides C(p, k) for 0 < k < p, and h_n for n < p has denominator prime to p (the coefficients of F below
   z^p have denominators dividing 144^k k!^2, and p ≥ 5). So the coefficient is p times a rational with
   denominator prime to p, and p divides its numerator in lowest terms.
No modular forms are used. The exponent 24 enters only through 24 · (1/12) = 2.
-/

namespace Mo471521Corrected
open OMA.S_mo_471521

/-! ### Module A: the coefficients `(s)_n / n!` of `(1 - z) ^ (-s)` -/

/-- `p373_rf s n = (s)_n / n!`, the coefficient of `z ^ n` in `(1 - z) ^ (-s)`. -/
def p373_rf (s : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => p373_rf s n * ((s + n) / (n + 1))

theorem p373_rf_zero (s : ℚ) : p373_rf s 0 = 1 := rfl

theorem p373_rf_succ (s : ℚ) (n : ℕ) :
    p373_rf s (n + 1) = p373_rf s n * ((s + n) / (n + 1)) := rfl

theorem p373_hyp (a b : ℚ) (n : ℕ) :
    OMA.S_mo_471521.hypCoeff a b n = p373_rf a n * p373_rf b n := by
  induction n with
  | zero => rw [OMA.S_mo_471521.hypCoeff, p373_rf_zero, p373_rf_zero, one_mul]
  | succ n ih =>
    have h : (n : ℚ) + 1 ≠ 0 := by positivity
    rw [OMA.S_mo_471521.hypCoeff, ih, p373_rf_succ, p373_rf_succ]
    field_simp

theorem p373_choose_succ (r : ℚ) (n : ℕ) :
    ((n : ℚ) + 1) * Ring.choose r (n + 1) = Ring.choose r n * (r - n) := by
  have h := Ring.choose_smul_choose r (Nat.le_succ n)
  rw [Nat.choose_succ_self_right, Nat.succ_sub (le_refl n), Nat.sub_self, Ring.choose_one_right,
    nsmul_eq_mul] at h
  push_cast at h
  exact h

theorem p373_choose (s : ℚ) (n : ℕ) : Ring.choose (-s) n = (-1) ^ n * p373_rf s n := by
  induction n with
  | zero => rw [Ring.choose_zero_right, p373_rf_zero, pow_zero, mul_one]
  | succ n ih =>
    have h := p373_choose_succ (-s) n
    rw [ih] at h
    have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
    apply mul_left_cancel₀ h1
    rw [h, p373_rf_succ, pow_succ]
    field_simp
    ring

/-- The series `(1 - z) ^ (-s)`. -/
def p373_B (s : ℚ) : PowerSeries ℚ := PowerSeries.mk (p373_rf s)

theorem p373_B_eq (s : ℚ) :
    p373_B s = PowerSeries.rescale (-1 : ℚ) (PowerSeries.binomialSeries ℚ (-s)) := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, p373_B, PowerSeries.coeff_mk,
    smul_eq_mul, mul_one, p373_choose, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_mul]

theorem p373_B_add (s t : ℚ) : p373_B (s + t) = p373_B s * p373_B t := by
  rw [p373_B_eq, p373_B_eq, p373_B_eq, neg_add, PowerSeries.binomialSeries_add, map_mul]

theorem p373_B_zero : p373_B 0 = 1 := by
  rw [p373_B_eq, neg_zero, PowerSeries.binomialSeries_zero, map_one]

theorem p373_B_pow (s : ℚ) (n : ℕ) : p373_B s ^ n = p373_B ((n : ℚ) * s) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, p373_B_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← p373_B_add]
    congr 1
    push_cast
    ring

theorem p373_rf_nat (k m : ℕ) : p373_rf ((k : ℚ) + 1) m = ((k + m).choose m : ℚ) := by
  induction m with
  | zero => rw [p373_rf_zero, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one]
  | succ m ih =>
    have h := Nat.add_one_mul_choose_eq (k + m) m
    have h' : ((k : ℚ) + m + 1) * ((k + m).choose m : ℚ) =
        ((k + m + 1).choose (m + 1) : ℚ) * (m + 1) := by exact_mod_cast h
    have h1 : (m : ℚ) + 1 ≠ 0 := by positivity
    rw [p373_rf_succ, ih, ← add_assoc]
    field_simp
    linear_combination h'

/-! ### Module B: the coefficient form of the Pfaff transformation -/

theorem p373_tri (a : ℚ) (n m : ℕ) :
    p373_rf a n * p373_rf (a + n) m = p373_rf a (n + m) * ((n + m).choose n : ℚ) := by
  induction m with
  | zero => rw [p373_rf_zero, mul_one, Nat.add_zero, Nat.choose_self, Nat.cast_one, mul_one]
  | succ m ih =>
    have h1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have h2 : ((n + m : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    have h : (n + m).choose n * (n + m + 1) = (n + m + 1).choose n * (m + 1) := by
      have h0 := Nat.choose_mul_succ_eq (n + m) n
      rwa [show n + m + 1 - n = m + 1 by omega] at h0
    have h' : ((n + m + 1).choose n : ℚ) = ((n + m).choose n : ℚ) * (((n + m : ℕ) : ℚ) + 1) / (m + 1) := by
      rw [eq_div_iff h1]
      exact_mod_cast h.symm
    rw [← add_assoc, p373_rf_succ, p373_rf_succ, h', ← mul_assoc, ih]
    push_cast
    push_cast at h2
    field_simp
    ring

theorem p373_vdm (b : ℚ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (-1 : ℚ) ^ n * (N.choose n : ℚ) * p373_rf b n =
      p373_rf (1 - b) N := by
  have h := Ring.add_choose_eq (r := -b) (s := (N : ℚ)) N (Commute.all _ _)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => Ring.choose (-b) i * Ring.choose (N : ℚ) j)] at h
  have h2 : Ring.choose (-b + (N : ℚ)) N = p373_rf (1 - b) N := by
    have h3 := Ring.choose_neg (b - (N : ℚ)) N
    rw [show -(b - (N : ℚ)) = -b + N by ring, show b - (N : ℚ) + N - 1 = -(1 - b) by ring,
      p373_choose, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast, ← mul_assoc,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at h3
    exact h3
  rw [← h2, h]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [p373_choose, Ring.choose_natCast, Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
  ring

theorem p373_pfaff_coeff (a b : ℚ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1),
        OMA.S_mo_471521.hypCoeff a b n * ((-1 : ℚ) ^ n * p373_rf (a + n) (N - n)) =
      OMA.S_mo_471521.hypCoeff a (1 - b) N := by
  rw [p373_hyp, ← p373_vdm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have h := p373_tri a n (N - n)
  rw [Nat.add_sub_cancel' hn'] at h
  rw [p373_hyp]
  linear_combination ((-1 : ℚ) ^ n * p373_rf b n) * h

/-! ### Module C: the substitution `z ↦ z / (z - 1)` and the transform `H ↦ (1 - z) ^ (-r) * H (z / (z - 1))` -/

/-- The series `z / (z - 1) = -(z * (1 - z)⁻¹)`. -/
noncomputable def p373_ph : PowerSeries ℚ := -(PowerSeries.X * p373_B 1)

theorem p373_hs : PowerSeries.HasSubst p373_ph := by
  apply PowerSeries.HasSubst.of_constantCoeff_zero'
  rw [p373_ph, map_neg, map_mul, PowerSeries.constantCoeff_X, zero_mul, neg_zero]

theorem p373_ph_pow (n : ℕ) :
    p373_ph ^ n = PowerSeries.X ^ n * (PowerSeries.C ((-1 : ℚ) ^ n) * p373_B (n : ℚ)) := by
  rw [p373_ph, neg_pow, mul_pow, p373_B_pow, mul_one, map_pow, map_neg, map_one]
  ring

theorem p373_coeff_B_ph (r : ℚ) (n N : ℕ) :
    PowerSeries.coeff N (p373_B r * p373_ph ^ n) =
      if n ≤ N then (-1 : ℚ) ^ n * p373_rf (r + n) (N - n) else 0 := by
  have h : p373_B r * p373_ph ^ n =
      PowerSeries.X ^ n * (PowerSeries.C ((-1 : ℚ) ^ n) * p373_B (r + n)) := by
    rw [p373_ph_pow, p373_B_add]
    ring
  rw [h, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C_mul, p373_B, PowerSeries.coeff_mk]

theorem p373_transform (r : ℚ) (H : PowerSeries ℚ) (N : ℕ) :
    PowerSeries.coeff N (p373_B r * H.subst p373_ph) =
      ∑ n ∈ Finset.range (N + 1),
        PowerSeries.coeff n H * ((-1 : ℚ) ^ n * p373_rf (r + n) (N - n)) := by
  have hsub : ∀ j ≤ N, PowerSeries.coeff j (H.subst p373_ph) =
      ∑ d ∈ Finset.range (N + 1), PowerSeries.coeff d H * PowerSeries.coeff j (p373_ph ^ d) := by
    intro j hj
    rw [PowerSeries.coeff_subst' p373_hs, finsum_eq_finsetSum_of_support_subset]
    · rfl
    · intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hlt
      apply hd
      rw [p373_ph_pow, PowerSeries.coeff_X_pow_mul', if_neg (by omega), smul_zero]
  have key : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal N,
      PowerSeries.coeff x.1 (p373_B r) * PowerSeries.coeff x.2 (H.subst p373_ph) =
        ∑ d ∈ Finset.range (N + 1), PowerSeries.coeff d H *
          (PowerSeries.coeff x.1 (p373_B r) * PowerSeries.coeff x.2 (p373_ph ^ d)) := by
    intro x hx
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hsub x.2 (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [PowerSeries.coeff_mul, Finset.sum_congr rfl key, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.mul_sum, ← PowerSeries.coeff_mul, p373_coeff_B_ph,
    if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))]

theorem p373_pfaff (a b : ℚ) :
    OMA.S_mo_471521.F a (1 - b) = p373_B a * (OMA.S_mo_471521.F a b).subst p373_ph := by
  ext N
  rw [p373_transform, OMA.S_mo_471521.F, OMA.S_mo_471521.F, PowerSeries.coeff_mk,
    ← p373_pfaff_coeff a b N]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [PowerSeries.coeff_mk]

theorem p373_pow24 :
    OMA.S_mo_471521.F (1 / 12) (7 / 12) ^ 24 =
      p373_B 2 * (OMA.S_mo_471521.F (1 / 12) (5 / 12) ^ 24).subst p373_ph := by
  have h := p373_pfaff (1 / 12) (5 / 12)
  rw [show (1 : ℚ) - 5 / 12 = 7 / 12 by norm_num] at h
  rw [h, mul_pow, p373_B_pow, ← PowerSeries.subst_pow p373_hs,
    show ((24 : ℕ) : ℚ) * (1 / 12) = 2 by norm_num]

theorem p373_coeff24 (N : ℕ) :
    PowerSeries.coeff N (OMA.S_mo_471521.F (1 / 12) (7 / 12) ^ 24) =
      ∑ n ∈ Finset.range (N + 1),
        PowerSeries.coeff n (OMA.S_mo_471521.F (1 / 12) (5 / 12) ^ 24) *
          ((-1 : ℚ) ^ n * ((N + 1).choose (N - n) : ℚ)) := by
  rw [p373_pow24, p373_transform]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [show (2 : ℚ) + n = ((n + 1 : ℕ) : ℚ) + 1 by push_cast; ring, p373_rf_nat,
    show n + 1 + (N - n) = N + 1 by omega]

/-! ### Module D: rationals with denominator prime to `p` -/

/-- The subring of the rationals whose denominator is prime to `p`. -/
def p373_S (p : ℕ) (hp : p.Prime) : Subring ℚ where
  carrier := {q | ¬ p ∣ q.den}
  mul_mem' := by
    intro x y hx hy
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp (dvd_trans h (Rat.mul_den_dvd x y)) with h1 | h1
    · exact hx h1
    · exact hy h1
  one_mem' := by
    rw [Set.mem_ofPred_eq, Rat.den_one]
    exact hp.not_dvd_one
  add_mem' := by
    intro x y hx hy
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp (dvd_trans h (Rat.add_den_dvd x y)) with h1 | h1
    · exact hx h1
    · exact hy h1
  zero_mem' := by
    rw [Set.mem_ofPred_eq, Rat.den_zero]
    exact hp.not_dvd_one
  neg_mem' := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx ⊢
    rwa [Rat.neg_den]

theorem p373_mem (p : ℕ) (hp : p.Prime) (q : ℚ) : q ∈ p373_S p hp ↔ ¬ p ∣ q.den := Iff.rfl

theorem p373_inv_mem (p : ℕ) (hp : p.Prime) (m : ℕ) (hm : 0 < m) (hpm : ¬ p ∣ m) :
    ((m : ℕ) : ℚ)⁻¹ ∈ p373_S p hp := by
  rw [p373_mem, Rat.inv_natCast_den_of_pos hm]
  exact hpm

theorem p373_not_dvd_12 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : ¬ p ∣ 12 := by
  intro h
  have h' : p ∣ 2 * 2 * 3 := h
  rcases (Nat.Prime.dvd_mul hp).mp h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
    · have := Nat.le_of_dvd (by norm_num) h2
      omega
    · have := Nat.le_of_dvd (by norm_num) h2
      omega
  · have := Nat.le_of_dvd (by norm_num) h1
    omega

theorem p373_hyp_mem (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (n : ℕ) (hn : n < p) :
    OMA.S_mo_471521.hypCoeff (1 / 12) (5 / 12) n ∈ p373_S p hp := by
  induction n with
  | zero =>
    rw [OMA.S_mo_471521.hypCoeff]
    exact one_mem _
  | succ n ih =>
    have h12 : ((12 : ℕ) : ℚ)⁻¹ ∈ p373_S p hp :=
      p373_inv_mem p hp 12 (by norm_num) (p373_not_dvd_12 p hp h5)
    have hn1 : ((n + 1 : ℕ) : ℚ)⁻¹ ∈ p373_S p hp :=
      p373_inv_mem p hp (n + 1) (Nat.succ_pos n) (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) hn)
    have e : OMA.S_mo_471521.hypCoeff (1 / 12) (5 / 12) (n + 1) =
        OMA.S_mo_471521.hypCoeff (1 / 12) (5 / 12) n *
          ((((12 : ℕ) : ℚ)⁻¹ + (n : ℕ)) * (((5 : ℕ) : ℚ) * ((12 : ℕ) : ℚ)⁻¹ + (n : ℕ)) *
            (((n + 1 : ℕ) : ℚ)⁻¹ * ((n + 1 : ℕ) : ℚ)⁻¹)) := by
      have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
      rw [OMA.S_mo_471521.hypCoeff]
      push_cast
      field_simp
    rw [e]
    exact mul_mem (ih (by omega)) (mul_mem (mul_mem (add_mem h12 (natCast_mem _ n))
      (add_mem (mul_mem (natCast_mem _ 5) h12) (natCast_mem _ n))) (mul_mem hn1 hn1))

theorem p373_mul_mem (p : ℕ) (hp : p.Prime) (H1 H2 : PowerSeries ℚ)
    (h1 : ∀ n < p, PowerSeries.coeff n H1 ∈ p373_S p hp)
    (h2 : ∀ n < p, PowerSeries.coeff n H2 ∈ p373_S p hp) :
    ∀ n < p, PowerSeries.coeff n (H1 * H2) ∈ p373_S p hp := by
  intro n hn
  rw [PowerSeries.coeff_mul]
  refine sum_mem fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  exact mul_mem (h1 _ (by omega)) (h2 _ (by omega))

theorem p373_pow_mem (p : ℕ) (hp : p.Prime) (H : PowerSeries ℚ)
    (h : ∀ n < p, PowerSeries.coeff n H ∈ p373_S p hp) (k : ℕ) :
    ∀ n < p, PowerSeries.coeff n (H ^ k) ∈ p373_S p hp := by
  induction k with
  | zero =>
    intro n _
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  | succ k ih =>
    rw [pow_succ]
    exact p373_mul_mem p hp _ _ ih h

theorem p373_num_dvd (p : ℕ) (hp : p.Prime) (q t : ℚ) (ht : t ∈ p373_S p hp)
    (hq : q = (p : ℚ) * t) : (p : ℤ) ∣ q.num := by
  have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have htd : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_ne_zero
  have e1 : (q.num : ℚ) = q * (q.den : ℚ) := (div_eq_iff hqd).mp (Rat.num_div_den q)
  have e2 : (t.num : ℚ) = t * (t.den : ℚ) := (div_eq_iff htd).mp (Rat.num_div_den t)
  have h1 : (q.num : ℚ) * (t.den : ℚ) = (p : ℚ) * (t.num : ℚ) * (q.den : ℚ) := by
    rw [e1, e2]
    linear_combination ((q.den : ℚ) * (t.den : ℚ)) * hq
  have h2 : q.num * (t.den : ℤ) = (p : ℤ) * t.num * (q.den : ℤ) := by exact_mod_cast h1
  have h3 : (p : ℤ) ∣ q.num * (t.den : ℤ) := ⟨t.num * (q.den : ℤ), by rw [h2]; ring⟩
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h3 with h4 | h4
  · exact h4
  · exact absurd (Int.natCast_dvd_natCast.mp h4) ht

/-! ### Assembly -/

theorem p373_main (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (p : ℤ) ∣ (PowerSeries.coeff (p - 1) (OMA.S_mo_471521.F (1 / 12) (5 / 12) ^ 24 -
      OMA.S_mo_471521.F (1 / 12) (7 / 12) ^ 24)).num := by
  obtain ⟨N, rfl⟩ : ∃ N, p = N + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hev : Even N := by
    have h := hp.even_sub_one (by omega)
    rwa [Nat.add_sub_cancel] at h
  have hmem : ∀ n < N + 1,
      PowerSeries.coeff n (OMA.S_mo_471521.F (1 / 12) (5 / 12) ^ 24) ∈ p373_S (N + 1) hp := by
    refine p373_pow_mem (N + 1) hp _ (fun n hn => ?_) 24
    rw [OMA.S_mo_471521.F, PowerSeries.coeff_mk]
    exact p373_hyp_mem (N + 1) hp h5 n hn
  refine p373_num_dvd (N + 1) hp _
    (-∑ n ∈ Finset.range N, PowerSeries.coeff n (OMA.S_mo_471521.F (1 / 12) (5 / 12) ^ 24) *
      ((-1 : ℚ) ^ n * (((N + 1).choose (N - n) / (N + 1) : ℕ) : ℚ))) ?_ ?_
  · refine neg_mem (sum_mem fun n hn => ?_)
    have hn' := Finset.mem_range.mp hn
    exact mul_mem (hmem n (by omega))
      (mul_mem (pow_mem (neg_mem (one_mem _)) n) (natCast_mem _ _))
  · have hsum : ∑ n ∈ Finset.range N,
        PowerSeries.coeff n (OMA.S_mo_471521.F (1 / 12) (5 / 12) ^ 24) *
          ((-1 : ℚ) ^ n * ((N + 1).choose (N - n) : ℚ)) =
        ∑ n ∈ Finset.range N, ((N + 1 : ℕ) : ℚ) *
          (PowerSeries.coeff n (OMA.S_mo_471521.F (1 / 12) (5 / 12) ^ 24) *
            ((-1 : ℚ) ^ n * (((N + 1).choose (N - n) / (N + 1) : ℕ) : ℚ))) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' := Finset.mem_range.mp hn
      obtain ⟨c, hc⟩ := hp.dvd_choose_self (k := N - n) (by omega) (by omega)
      rw [hc, Nat.mul_div_cancel_left c (Nat.succ_pos N)]
      push_cast
      ring
    rw [map_sub, p373_coeff24, Finset.sum_range_succ, hsum, Nat.sub_self, Nat.choose_zero_right,
      hev.neg_one_pow, mul_neg, Finset.mul_sum, Nat.cast_one]
    ring

end Mo471521Corrected

open OMA.S_mo_471521 Mo471521Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_471521.main := by
  intro p hp h5
  exact p373_main p hp h5
