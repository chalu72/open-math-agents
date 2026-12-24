import OMAStatements.S_mo_408440

import Mathlib

/-!
# MathOverflow 408440: the prime sum over orbit sizes converges for infinite orbits

Let a_j = φ^j(α); the a_j are distinct. If the orbit mod p has m elements, two of a_0, …, a_m agree mod p, so p divides
N_m = ∏_{i ≠ j ≤ m} (a_i − a_j) ≠ 0. With D = deg φ + 1 and a constant B, |a_j| ≤ B^(D^j), so
log |N_m| ≤ (m+1)² D^m log(2B). For n ≠ 0 and T ≥ 1: Σ_{p ∣ n} log p / p ≤ log T (1 + log T) + log n / T (primes ≤ T by the
harmonic sum, primes > T by Σ_{p ∣ n} log p ≤ log n). With T = D^m the primes with orbit size m contribute at most
K (m+1)², and since m^l ≥ m the whole sum is at most Σ_m K (m+1)² e^{−s m} < ∞. No Mertens theorem is used.
-/

namespace Mo408440Corrected
open OMA.S_mo_408440 OMA.S_mo_408440

/-- Harmonic sum bound. -/
theorem p197_harm (T : ℕ) (hT : 1 ≤ T) :
    ∑ k ∈ Finset.Icc 1 T, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (T : ℝ) := by
  induction T, hT using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one, Real.log_one,
      add_zero, le_refl]
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : Real.log ((n : ℝ) / ((n : ℝ) + 1)) ≤ (n : ℝ) / ((n : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h1
    have h2 : (n : ℝ) / ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 1) := by
      rw [eq_sub_iff_add_eq, ← add_div, div_self (by positivity)]
    push_cast
    linarith

theorem p197_small (T : ℕ) (hT : 1 ≤ T) :
    ∑ k ∈ Finset.Icc 1 T, Real.log (k : ℝ) / (k : ℝ) ≤
      Real.log (T : ℝ) * (1 + Real.log (T : ℝ)) := by
  have hT0 : (0 : ℝ) ≤ Real.log (T : ℝ) := Real.log_natCast_nonneg T
  calc ∑ k ∈ Finset.Icc 1 T, Real.log (k : ℝ) / (k : ℝ)
      ≤ ∑ k ∈ Finset.Icc 1 T, Real.log (T : ℝ) * (1 / (k : ℝ)) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hk2 : (k : ℝ) ≤ T := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        have hpos : (0 : ℝ) < k := by linarith
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_right (Real.log_le_log hpos hk2) (by positivity)
    _ = Real.log (T : ℝ) * ∑ k ∈ Finset.Icc 1 T, (1 : ℝ) / (k : ℝ) := by rw [Finset.mul_sum]
    _ ≤ Real.log (T : ℝ) * (1 + Real.log (T : ℝ)) :=
        mul_le_mul_of_nonneg_left (p197_harm T hT) hT0

theorem p197_logsum (n : ℕ) (hn : n ≠ 0) :
    ∑ p ∈ n.primeFactors, Real.log (p : ℝ) ≤ Real.log (n : ℝ) := by
  have h1 : ∏ p ∈ n.primeFactors, p ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
  have h2 : (0 : ℝ) < ∏ p ∈ n.primeFactors, (p : ℝ) :=
    Finset.prod_pos (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
  have h3 : Real.log (∏ p ∈ n.primeFactors, (p : ℝ)) = ∑ p ∈ n.primeFactors, Real.log (p : ℝ) :=
    Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [← h3]
  apply Real.log_le_log h2
  have h4 : ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h1
  rw [Nat.cast_prod] at h4
  exact h4

/-- Key number-theoretic bound: split the prime factors of `n` at `T`. -/
theorem p197_pf (n T : ℕ) (hn : n ≠ 0) (hT : 1 ≤ T) :
    ∑ p ∈ n.primeFactors, Real.log (p : ℝ) / (p : ℝ) ≤
      Real.log (T : ℝ) * (1 + Real.log (T : ℝ)) + Real.log (n : ℝ) / (T : ℝ) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  rw [← Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p => p ≤ T)]
  have hA : ∑ p ∈ n.primeFactors.filter (fun p => p ≤ T), Real.log (p : ℝ) / (p : ℝ) ≤
      Real.log (T : ℝ) * (1 + Real.log (T : ℝ)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Icc 1 T) ?_ ?_)
      (p197_small T hT)
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp.1).one_le, hp.2⟩
    · intro k _ _
      exact div_nonneg (Real.log_natCast_nonneg k) (Nat.cast_nonneg k)
  have hB : ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ T), Real.log (p : ℝ) / (p : ℝ) ≤
      Real.log (n : ℝ) / (T : ℝ) := by
    calc ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ T), Real.log (p : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ T), Real.log (p : ℝ) / (T : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          rw [Finset.mem_filter] at hp
          have h2 : (T : ℝ) ≤ p := by exact_mod_cast (not_le.mp hp.2).le
          exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) hTpos h2
      _ ≤ ∑ p ∈ n.primeFactors, Real.log (p : ℝ) / (T : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro p _ _
          exact div_nonneg (Real.log_natCast_nonneg p) hTpos.le
      _ = (∑ p ∈ n.primeFactors, Real.log (p : ℝ)) / (T : ℝ) := by rw [Finset.sum_div]
      _ ≤ Real.log (n : ℝ) / (T : ℝ) :=
          div_le_div_of_nonneg_right (p197_logsum n hn) hTpos.le
  linarith

theorem p197_evalBound (φ : Polynomial ℤ) (x E : ℤ) (hE : 1 ≤ E) (hx : |x| ≤ E) :
    |Polynomial.eval x φ| ≤
      (∑ k ∈ Finset.range (φ.natDegree + 1), |φ.coeff k|) * E ^ φ.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro k hk
  rw [abs_mul, abs_pow]
  have hk' : k ≤ φ.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : |x| ^ k ≤ E ^ k := pow_le_pow_left₀ (abs_nonneg x) hx k
  have h2 : E ^ k ≤ E ^ φ.natDegree := pow_le_pow_right₀ hE hk'
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)

/-- The integer orbit. -/
noncomputable def p197_a (φ : Polynomial ℤ) (α : ℤ) (n : ℕ) : ℤ :=
  ((fun x : ℤ => Polynomial.eval x φ)^[n]) α

/-- Base of the growth bound. -/
noncomputable def p197_B (φ : Polynomial ℤ) (α : ℤ) : ℤ :=
  2 + |α| + ∑ k ∈ Finset.range (φ.natDegree + 1), |φ.coeff k|

theorem p197_a_succ (φ : Polynomial ℤ) (α : ℤ) (n : ℕ) :
    p197_a φ α (n + 1) = Polynomial.eval (p197_a φ α n) φ := by
  unfold p197_a
  rw [Function.iterate_succ_apply']

theorem p197_a_add (φ : Polynomial ℤ) (α : ℤ) (k j : ℕ) :
    p197_a φ α (k + j) = ((fun x : ℤ => Polynomial.eval x φ)^[k]) (p197_a φ α j) := by
  unfold p197_a
  rw [Function.iterate_add_apply]

theorem p197_H_nonneg (φ : Polynomial ℤ) :
    0 ≤ ∑ k ∈ Finset.range (φ.natDegree + 1), |φ.coeff k| :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem p197_B_ge (φ : Polynomial ℤ) (α : ℤ) : 2 ≤ p197_B φ α := by
  unfold p197_B
  have h1 := abs_nonneg α
  have h2 := p197_H_nonneg φ
  linarith

theorem p197_growth (φ : Polynomial ℤ) (α : ℤ) (j : ℕ) :
    |p197_a φ α j| ≤ p197_B φ α ^ ((φ.natDegree + 1) ^ j) := by
  have hB := p197_B_ge φ α
  have hB1 : (1 : ℤ) ≤ p197_B φ α := by linarith
  induction j with
  | zero =>
    rw [pow_zero, pow_one]
    show |α| ≤ p197_B φ α
    unfold p197_B
    have h2 := p197_H_nonneg φ
    linarith
  | succ j ih =>
    rw [p197_a_succ]
    have hE : (1 : ℤ) ≤ p197_B φ α ^ ((φ.natDegree + 1) ^ j) := one_le_pow₀ hB1
    refine le_trans (p197_evalBound φ _ _ hE ih) ?_
    have hH : ∑ k ∈ Finset.range (φ.natDegree + 1), |φ.coeff k| ≤ p197_B φ α := by
      unfold p197_B
      have h1 := abs_nonneg α
      linarith
    calc (∑ k ∈ Finset.range (φ.natDegree + 1), |φ.coeff k|) *
          (p197_B φ α ^ ((φ.natDegree + 1) ^ j)) ^ φ.natDegree
        ≤ p197_B φ α * (p197_B φ α ^ ((φ.natDegree + 1) ^ j)) ^ φ.natDegree :=
          mul_le_mul_of_nonneg_right hH (pow_nonneg (le_trans zero_le_one hE) _)
      _ = p197_B φ α ^ (1 + (φ.natDegree + 1) ^ j * φ.natDegree) := by
          rw [← pow_mul, pow_add, pow_one]
      _ ≤ p197_B φ α ^ ((φ.natDegree + 1) ^ (j + 1)) := by
          apply pow_le_pow_right₀ hB1
          have h3 : 1 ≤ (φ.natDegree + 1) ^ j := Nat.one_le_pow _ _ (by omega)
          rw [pow_succ, mul_add, mul_one]
          omega

theorem p197_inj (φ : Polynomial ℤ) (α : ℤ)
    (hinf : (Set.range fun n : ℕ => ((fun x : ℤ => Polynomial.eval x φ)^[n]) α).Infinite) :
    ∀ i j : ℕ, i ≠ j → p197_a φ α i ≠ p197_a φ α j := by
  have key : ∀ i j : ℕ, i < j → p197_a φ α i ≠ p197_a φ α j := by
    intro i j hij heq
    apply hinf
    apply Set.Finite.subset (Finset.finite_toSet ((Finset.range j).image (p197_a φ α)))
    rintro _ ⟨n, rfl⟩
    show p197_a φ α n ∈ ((Finset.range j).image (p197_a φ α) : Set ℤ)
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < j
      · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn))
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + j := ⟨n - j, by omega⟩
        have h1 : p197_a φ α (k + j) = p197_a φ α (k + i) := by
          rw [p197_a_add, p197_a_add, heq]
        rw [h1]
        exact ih (k + i) (by omega)
  intro i j hij
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

theorem p197_modp (φ : Polynomial ℤ) (α : ℤ) (p : ℕ) (n : ℕ) :
    ((fun x : ZMod p => Polynomial.eval₂ (Int.castRingHom (ZMod p)) x φ)^[n]) (α : ZMod p) =
      ((p197_a φ α n : ℤ) : ZMod p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, p197_a_succ]
    exact Polynomial.eval₂_hom (Int.castRingHom (ZMod p)) (p197_a φ α n)

/-- Product of all differences of the first `m + 1` orbit points. -/
noncomputable def p197_N (φ : Polynomial ℤ) (α : ℤ) (m : ℕ) : ℤ :=
  ∏ i ∈ Finset.range (m + 1), ∏ j ∈ Finset.range (m + 1),
    if i = j then 1 else p197_a φ α i - p197_a φ α j

theorem p197_dvd (φ : Polynomial ℤ) (α : ℤ) (p : ℕ) (hp : p.Prime) :
    (p : ℤ) ∣ p197_N φ α (orbitSize φ α p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hfin : (Set.range fun n : ℕ => ((fun x : ZMod p =>
      Polynomial.eval₂ (Int.castRingHom (ZMod p)) x φ)^[n]) (α : ZMod p)).Finite :=
    Set.toFinite _
  have hm : (Set.range fun n : ℕ => ((fun x : ZMod p =>
      Polynomial.eval₂ (Int.castRingHom (ZMod p)) x φ)^[n]) (α : ZMod p)).ncard =
      orbitSize φ α p := rfl
  have hcard : hfin.toFinset.card < (Finset.range (orbitSize φ α p + 1)).card := by
    rw [← Set.ncard_eq_toFinset_card _ hfin, Finset.card_range, hm]
    exact Nat.lt_succ_self _
  obtain ⟨i, hi, j, hj, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun n : ℕ => ((p197_a φ α n : ℤ) : ZMod p)) (fun n _ => by
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨n, p197_modp φ α p n⟩)
  have hd : (p : ℤ) ∣ p197_a φ α i - p197_a φ α j :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp heq.symm
  unfold p197_N
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hi)
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hj)
  rw [if_neg hne]
  exact hd

theorem p197_N_ne (φ : Polynomial ℤ) (α : ℤ)
    (hinf : (Set.range fun n : ℕ => ((fun x : ℤ => Polynomial.eval x φ)^[n]) α).Infinite)
    (m : ℕ) : p197_N φ α m ≠ 0 := by
  unfold p197_N
  rw [Finset.prod_ne_zero_iff]
  intro i _
  rw [Finset.prod_ne_zero_iff]
  intro j _
  split_ifs with h
  · exact one_ne_zero
  · exact sub_ne_zero.mpr (p197_inj φ α hinf i j h)

theorem p197_N_le (φ : Polynomial ℤ) (α : ℤ) (m : ℕ) :
    |p197_N φ α m| ≤
      ((2 * p197_B φ α) ^ ((φ.natDegree + 1) ^ m)) ^ ((m + 1) * (m + 1)) := by
  have hB := p197_B_ge φ α
  have hB1 : (1 : ℤ) ≤ p197_B φ α := by linarith
  have hC1 : (1 : ℤ) ≤ (2 * p197_B φ α) ^ ((φ.natDegree + 1) ^ m) :=
    one_le_pow₀ (by linarith)
  have hfac : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (m + 1),
      |if i = j then 1 else p197_a φ α i - p197_a φ α j| ≤
        (2 * p197_B φ α) ^ ((φ.natDegree + 1) ^ m) := by
    intro i hi j hj
    split_ifs with h
    · rw [abs_one]
      exact hC1
    · have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have b1 : |p197_a φ α i| ≤ p197_B φ α ^ ((φ.natDegree + 1) ^ m) :=
        (p197_growth φ α i).trans
          (pow_le_pow_right₀ hB1 (Nat.pow_le_pow_right (by omega) hi'))
      have b2 : |p197_a φ α j| ≤ p197_B φ α ^ ((φ.natDegree + 1) ^ m) :=
        (p197_growth φ α j).trans
          (pow_le_pow_right₀ hB1 (Nat.pow_le_pow_right (by omega) hj'))
      have b3 : |p197_a φ α i - p197_a φ α j| ≤ |p197_a φ α i| + |p197_a φ α j| :=
        abs_sub _ _
      have b4 : 2 * p197_B φ α ^ ((φ.natDegree + 1) ^ m) ≤
          (2 * p197_B φ α) ^ ((φ.natDegree + 1) ^ m) := by
        rw [mul_pow]
        have h2 : (2 : ℤ) ≤ 2 ^ ((φ.natDegree + 1) ^ m) := by
          calc (2 : ℤ) = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ ((φ.natDegree + 1) ^ m) :=
              pow_le_pow_right₀ (by norm_num) (Nat.one_le_pow _ _ (by omega))
        exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (by linarith) _)
      linarith
  unfold p197_N
  rw [Finset.abs_prod]
  calc ∏ i ∈ Finset.range (m + 1), |∏ j ∈ Finset.range (m + 1),
        if i = j then 1 else p197_a φ α i - p197_a φ α j|
      ≤ ∏ _i ∈ Finset.range (m + 1), ((2 * p197_B φ α) ^ ((φ.natDegree + 1) ^ m)) ^ (m + 1) := by
        apply Finset.prod_le_prod (fun i _ => abs_nonneg _)
        intro i hi
        rw [Finset.abs_prod]
        calc ∏ j ∈ Finset.range (m + 1), |if i = j then 1 else p197_a φ α i - p197_a φ α j|
            ≤ ∏ _j ∈ Finset.range (m + 1), (2 * p197_B φ α) ^ ((φ.natDegree + 1) ^ m) :=
              Finset.prod_le_prod (fun j _ => abs_nonneg _) (hfac i hi)
          _ = ((2 * p197_B φ α) ^ ((φ.natDegree + 1) ^ m)) ^ (m + 1) := by
              rw [Finset.prod_const, Finset.card_range]
    _ = (((2 * p197_B φ α) ^ ((φ.natDegree + 1) ^ m)) ^ (m + 1)) ^ (m + 1) := by
        rw [Finset.prod_const, Finset.card_range]
    _ = ((2 * p197_B φ α) ^ ((φ.natDegree + 1) ^ m)) ^ ((m + 1) * (m + 1)) := by
        rw [← pow_mul]

theorem p197_logN (φ : Polynomial ℤ) (α : ℤ)
    (hinf : (Set.range fun n : ℕ => ((fun x : ℤ => Polynomial.eval x φ)^[n]) α).Infinite)
    (m : ℕ) :
    Real.log (((p197_N φ α m).natAbs : ℕ) : ℝ) ≤
      ((m : ℝ) + 1) * ((m : ℝ) + 1) *
        ((((φ.natDegree + 1) ^ m : ℕ) : ℝ) * Real.log (2 * (p197_B φ α : ℝ))) := by
  have h0 : (0 : ℝ) < (((p197_N φ α m).natAbs : ℕ) : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (p197_N_ne φ α hinf m)
  have h1 : (((p197_N φ α m).natAbs : ℕ) : ℝ) ≤
      ((2 * (p197_B φ α : ℝ)) ^ ((φ.natDegree + 1) ^ m)) ^ ((m + 1) * (m + 1)) := by
    have h := p197_N_le φ α m
    rw [Nat.cast_natAbs]
    exact_mod_cast h
  refine (Real.log_le_log h0 h1).trans (le_of_eq ?_)
  rw [Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- The sum over the prime factors of `N_m` is at most quadratic in `m`. -/
theorem p197_group (φ : Polynomial ℤ) (α : ℤ)
    (hinf : (Set.range fun n : ℕ => ((fun x : ℤ => Polynomial.eval x φ)^[n]) α).Infinite)
    (m : ℕ) :
    ∑ p ∈ (p197_N φ α m).natAbs.primeFactors, Real.log (p : ℝ) / (p : ℝ) ≤
      (Real.log ((φ.natDegree : ℝ) + 1) * (1 + Real.log ((φ.natDegree : ℝ) + 1)) +
        Real.log (2 * (p197_B φ α : ℝ))) * (((m : ℝ) + 1) * ((m : ℝ) + 1)) := by
  have hn : (p197_N φ α m).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (p197_N_ne φ α hinf m)
  have hT : 1 ≤ (φ.natDegree + 1) ^ m := Nat.one_le_pow _ _ (by omega)
  have h1 := p197_pf _ _ hn hT
  have h2 := p197_logN φ α hinf m
  have hTr : (0 : ℝ) < (((φ.natDegree + 1) ^ m : ℕ) : ℝ) := by exact_mod_cast hT
  have h3 : Real.log (((p197_N φ α m).natAbs : ℕ) : ℝ) / (((φ.natDegree + 1) ^ m : ℕ) : ℝ) ≤
      ((m : ℝ) + 1) * ((m : ℝ) + 1) * Real.log (2 * (p197_B φ α : ℝ)) := by
    rw [div_le_iff₀ hTr]
    calc Real.log (((p197_N φ α m).natAbs : ℕ) : ℝ)
        ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1) *
          ((((φ.natDegree + 1) ^ m : ℕ) : ℝ) * Real.log (2 * (p197_B φ α : ℝ))) := h2
      _ = ((m : ℝ) + 1) * ((m : ℝ) + 1) * Real.log (2 * (p197_B φ α : ℝ)) *
          (((φ.natDegree + 1) ^ m : ℕ) : ℝ) := by ring
  have h4 : Real.log ((((φ.natDegree + 1) ^ m : ℕ)) : ℝ) =
      (m : ℝ) * Real.log ((φ.natDegree : ℝ) + 1) := by
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.log_pow]
  rw [h4] at h1
  have hd : (0 : ℝ) ≤ (φ.natDegree : ℝ) := Nat.cast_nonneg _
  have hL : 0 ≤ Real.log ((φ.natDegree : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have h5 : (m : ℝ) * Real.log ((φ.natDegree : ℝ) + 1) *
      (1 + (m : ℝ) * Real.log ((φ.natDegree : ℝ) + 1)) ≤
      Real.log ((φ.natDegree : ℝ) + 1) * (1 + Real.log ((φ.natDegree : ℝ) + 1)) *
        (((m : ℝ) + 1) * ((m : ℝ) + 1)) := by
    nlinarith [mul_nonneg hL hm, mul_nonneg hL (mul_nonneg hm hm),
      mul_nonneg (mul_nonneg hL hL) hm, mul_nonneg hL hL]
  linarith

/-- The comparison series. -/
noncomputable def p197_g (K s : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-s * (m : ℝ)) * (K * (((m : ℝ) + 1) * ((m : ℝ) + 1)))

theorem p197_g_nonneg (K s : ℝ) (hK : 0 ≤ K) (m : ℕ) : 0 ≤ p197_g K s m := by
  unfold p197_g
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hK (mul_nonneg (by linarith) (by linarith)))

theorem p197_g_summable (K s : ℝ) (hs : 0 < s) : Summable (p197_g K s) := by
  have h1 := Real.summable_pow_mul_exp_neg_nat_mul 2 hs
  have h2 := (summable_nat_add_iff 1).mpr h1
  have h3 := h2.mul_left (K * Real.exp s)
  refine h3.congr (fun m => ?_)
  have e : Real.exp s * Real.exp (-s * ((m : ℝ) + 1)) = Real.exp (-s * (m : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold p197_g
  rw [← e]
  push_cast
  ring

theorem p197_main (φ : Polynomial ℤ) (α : ℤ) (s l : ℝ)
    (hinf : (Set.range fun n : ℕ => ((fun x : ℤ => Polynomial.eval x φ)^[n]) α).Infinite)
    (hs : 0 < s) (hl : 1 ≤ l) :
    Summable (fun p : Nat.Primes =>
      Real.log ((p : ℕ) : ℝ) /
        (((p : ℕ) : ℝ) * Real.exp (s * (orbitSize φ α (p : ℕ) : ℝ) ^ l))) := by
  have hB := p197_B_ge φ α
  have hBr : (2 : ℝ) ≤ (p197_B φ α : ℝ) := by exact_mod_cast hB
  have hd : (0 : ℝ) ≤ (φ.natDegree : ℝ) := Nat.cast_nonneg _
  have hL : 0 ≤ Real.log ((φ.natDegree : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hL2 : 0 ≤ Real.log (2 * (p197_B φ α : ℝ)) := Real.log_nonneg (by linarith)
  have hK : 0 ≤ Real.log ((φ.natDegree : ℝ) + 1) * (1 + Real.log ((φ.natDegree : ℝ) + 1)) +
      Real.log (2 * (p197_B φ α : ℝ)) :=
    add_nonneg (mul_nonneg hL (by linarith)) hL2
  have hgs := p197_g_summable (Real.log ((φ.natDegree : ℝ) + 1) *
    (1 + Real.log ((φ.natDegree : ℝ) + 1)) + Real.log (2 * (p197_B φ α : ℝ))) s hs
  have hpt : ∀ p : Nat.Primes,
      Real.log ((p : ℕ) : ℝ) /
        (((p : ℕ) : ℝ) * Real.exp (s * (orbitSize φ α (p : ℕ) : ℝ) ^ l)) ≤
      Real.exp (-s * (orbitSize φ α (p : ℕ) : ℝ)) *
        (Real.log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ)) := by
    intro p
    have hml : ((orbitSize φ α (p : ℕ) : ℕ) : ℝ) ≤ ((orbitSize φ α (p : ℕ) : ℕ) : ℝ) ^ l := by
      rcases Nat.eq_zero_or_pos (orbitSize φ α (p : ℕ)) with h | h
      · rw [h, Nat.cast_zero, Real.zero_rpow (by linarith)]
      · exact Real.self_le_rpow_of_one_le (by exact_mod_cast h) hl
    have h1 : Real.exp (-(s * (orbitSize φ α (p : ℕ) : ℝ) ^ l)) ≤
        Real.exp (-s * (orbitSize φ α (p : ℕ) : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have h2 := mul_le_mul_of_nonneg_left hml hs.le
      linarith
    have h0 : 0 ≤ Real.log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) :=
      div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
    calc Real.log ((p : ℕ) : ℝ) /
          (((p : ℕ) : ℝ) * Real.exp (s * (orbitSize φ α (p : ℕ) : ℝ) ^ l))
        = Real.exp (-(s * (orbitSize φ α (p : ℕ) : ℝ) ^ l)) *
          (Real.log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ)) := by
          rw [Real.exp_neg, div_mul_eq_div_div, div_eq_inv_mul]
      _ ≤ Real.exp (-s * (orbitSize φ α (p : ℕ) : ℝ)) *
          (Real.log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right h1 h0
  apply summable_of_sum_le (c := ∑' m, p197_g (Real.log ((φ.natDegree : ℝ) + 1) *
    (1 + Real.log ((φ.natDegree : ℝ) + 1)) + Real.log (2 * (p197_B φ α : ℝ))) s m)
  · intro p
    exact div_nonneg (Real.log_natCast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
  · intro S
    have hin : ∀ m : ℕ,
        ∑ p ∈ S.filter (fun p : Nat.Primes => orbitSize φ α (p : ℕ) = m),
          Real.exp (-s * (orbitSize φ α (p : ℕ) : ℝ)) *
            (Real.log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ)) ≤
        p197_g (Real.log ((φ.natDegree : ℝ) + 1) *
          (1 + Real.log ((φ.natDegree : ℝ) + 1)) + Real.log (2 * (p197_B φ α : ℝ))) s m := by
      intro m
      have e1 : ∑ p ∈ S.filter (fun p : Nat.Primes => orbitSize φ α (p : ℕ) = m),
          Real.exp (-s * (orbitSize φ α (p : ℕ) : ℝ)) *
            (Real.log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ)) =
          Real.exp (-s * (m : ℝ)) *
            ∑ p ∈ S.filter (fun p : Nat.Primes => orbitSize φ α (p : ℕ) = m),
              Real.log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
      have e2 : ∑ p ∈ S.filter (fun p : Nat.Primes => orbitSize φ α (p : ℕ) = m),
            Real.log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) =
          ∑ q ∈ (S.filter (fun p : Nat.Primes => orbitSize φ α (p : ℕ) = m)).image
              (fun p : Nat.Primes => (p : ℕ)),
            Real.log (q : ℝ) / (q : ℝ) :=
        (Finset.sum_image (f := fun q : ℕ => Real.log (q : ℝ) / (q : ℝ))
          (g := fun p : Nat.Primes => (p : ℕ)) (fun x _ y _ hxy => Subtype.ext hxy)).symm
      rw [e1, e2]
      unfold p197_g
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (p197_group φ α hinf m)
      · intro q hq
        rw [Finset.mem_image] at hq
        obtain ⟨p, hp, rfl⟩ := hq
        rw [Finset.mem_filter] at hp
        rw [Nat.mem_primeFactors]
        refine ⟨p.2, ?_, Int.natAbs_ne_zero.mpr (p197_N_ne φ α hinf m)⟩
        have hdv := p197_dvd φ α (p : ℕ) p.2
        rw [hp.2] at hdv
        exact Int.natCast_dvd.mp hdv
      · intro q _ _
        exact div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg q)
    calc ∑ p ∈ S, Real.log ((p : ℕ) : ℝ) /
          (((p : ℕ) : ℝ) * Real.exp (s * (orbitSize φ α (p : ℕ) : ℝ) ^ l))
        ≤ ∑ p ∈ S, Real.exp (-s * (orbitSize φ α (p : ℕ) : ℝ)) *
            (Real.log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ)) :=
          Finset.sum_le_sum (fun p _ => hpt p)
      _ = ∑ m ∈ S.image (fun p : Nat.Primes => orbitSize φ α (p : ℕ)),
            ∑ p ∈ S.filter (fun p : Nat.Primes => orbitSize φ α (p : ℕ) = m),
              Real.exp (-s * (orbitSize φ α (p : ℕ) : ℝ)) *
                (Real.log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ)) :=
          (Finset.sum_fiberwise_of_maps_to
            (fun p hp => Finset.mem_image_of_mem _ hp) _).symm
      _ ≤ ∑ m ∈ S.image (fun p : Nat.Primes => orbitSize φ α (p : ℕ)),
            p197_g (Real.log ((φ.natDegree : ℝ) + 1) *
              (1 + Real.log ((φ.natDegree : ℝ) + 1)) + Real.log (2 * (p197_B φ α : ℝ))) s m :=
          Finset.sum_le_sum (fun m _ => hin m)
      _ ≤ ∑' m, p197_g (Real.log ((φ.natDegree : ℝ) + 1) *
            (1 + Real.log ((φ.natDegree : ℝ) + 1)) + Real.log (2 * (p197_B φ α : ℝ))) s m :=
          hgs.sum_le_tsum _ (fun m _ => p197_g_nonneg _ s hK m)

end Mo408440Corrected

open OMA.S_mo_408440 Mo408440Corrected OMA.S_mo_408440 in
theorem OMA.solution : type_of% @OMA.S_mo_408440.main := by
  intro φ α s l hinf hs hl
  exact p197_main φ α s l hinf hs hl
