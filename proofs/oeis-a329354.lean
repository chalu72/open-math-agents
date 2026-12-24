import OMAStatements.S_oeis_a329354

import Mathlib

/-!
# OEIS A329354, second order: Σ_{k≤n} a(k) = (π²/12)·n²·(log log n + M) + o(n²)

Notation: S(n) = Σ_{k≤n} a(k), P(n) = Σ_{p≤n} 1/p over primes, D(N) = Σ_{j≤N} σ(j) = Σ_{m≤N} T(⌊N/m⌋) with
T(j) = j(j+1)/2.
1. Exact identity: a(k) = Σ_{d|k} Σ_{p|d} d, so S(n) = Σ_{p≤n} p·D(⌊n/p⌋).
2. |D(N) − (π²/12)·N²| ≤ N·(1 + log N), from |T(⌊y⌋) − y²/2| ≤ y/2, the harmonic bound and
   |Σ_{m≤N} 1/m² − π²/6| ≤ 1/N.
3. Hence |S(n) − (π²/12)·n²·P(n)| ≤ n·G(n) with G(n) = Σ_{p≤n} (3 + log(n/p)).
4. G(n)/n → 0: G(n) ≤ 3·π(n) + Σ_{k<n} π(k)/k, π(n)/n → 0 by Chebyshev's bound, and the Cesàro mean of a null
   sequence is null.
5. The hypothesis on M, stated along the primes, gives P(n) − log log n → M for all n, by a squeeze between
   consecutive primes.
6. S(n) − (π²/12)·n²·(log log n + M) = [S(n) − (π²/12)·n²·P(n)] + (π²/12)·n²·[P(n) − log log n − M] = o(n²).
-/

namespace OeisA329354Corrected
open OMA.S_oeis_a329354

-- ===== MODULE M3
noncomputable def qc (n : ℕ) : ℝ := ∑ p ∈ Finset.Ioc 0 n, if p.Prime then (1:ℝ) else 0

theorem qc_succ (n : ℕ) : qc (n+1) = qc n + (if (n+1).Prime then (1:ℝ) else 0) := by
  unfold qc
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le n)]

theorem qpc_succ (n : ℕ) :
    Nat.primeCounting (n+1) = Nat.primeCounting n + (if (n+1).Prime then 1 else 0) :=
  Nat.count_succ _ _

theorem qc_eq (n : ℕ) : qc n = (Nat.primeCounting n : ℝ) := by
  induction n with
  | zero => simp [qc]
  | succ n ih =>
    rw [qc_succ, qpc_succ, ih]
    push_cast
    split_ifs <;> simp

theorem qc_div_tendsto :
    Filter.Tendsto (fun n : ℕ => qc n / (n:ℝ)) Filter.atTop (nhds 0) := by
  have hC := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  have hC' : ∀ᶠ n : ℕ in Filter.atTop,
      (Nat.primeCounting n : ℝ) ≤ (Real.log 4 + 1) * (n:ℝ) / Real.log (n:ℝ) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hC
    filter_upwards [h] with n hn
    simpa only [Nat.floor_natCast] using hn
  have hlim : Filter.Tendsto (fun n : ℕ => (Real.log 4 + 1) / Real.log (n:ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with n
    rw [qc_eq]
    positivity
  · filter_upwards [hC', Filter.eventually_ge_atTop 1] with n hn h1
    rw [qc_eq]
    have hn0 : (0:ℝ) < n := by exact_mod_cast h1
    rw [div_le_iff₀ hn0]
    calc (Nat.primeCounting n : ℝ) ≤ (Real.log 4 + 1) * (n:ℝ) / Real.log (n:ℝ) := hn
      _ = (Real.log 4 + 1) / Real.log (n:ℝ) * (n:ℝ) := by ring

noncomputable def qG (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.Ioc 0 n, if p.Prime then (3 + Real.log ((n:ℝ) / (p:ℝ))) else 0

theorem qG_succ (n : ℕ) :
    qG (n+1) ≤ qG n + qc n / (n:ℝ) + (if (n+1).Prime then (3:ℝ) else 0) := by
  unfold qG
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le n)]
  have hterm : ∀ p ∈ Finset.Ioc 0 n,
      (if p.Prime then (3 + Real.log (((n+1:ℕ):ℝ) / (p:ℝ))) else 0)
        ≤ (if p.Prime then (3 + Real.log ((n:ℝ) / (p:ℝ))) else 0)
          + (if p.Prime then (1:ℝ) else 0) / (n:ℝ) := by
    intro p hp
    rw [Finset.mem_Ioc] at hp
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp.1
    have hn0 : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hp.1 hp.2)
    split_ifs
    · have e1 : Real.log (((n+1:ℕ):ℝ) / (p:ℝ))
          = Real.log ((n:ℝ)/(p:ℝ)) + Real.log (((n:ℝ)+1)/(n:ℝ)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1
        push_cast
        field_simp
      have h2 : Real.log (((n:ℝ)+1)/(n:ℝ)) ≤ ((n:ℝ)+1)/(n:ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h3 : ((n:ℝ)+1)/(n:ℝ) - 1 = 1 / (n:ℝ) := by field_simp; ring
      linarith
    · simp
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at hsum
  have hlast : (if (n+1).Prime then (3 + Real.log (((n+1:ℕ):ℝ) / ((n+1:ℕ):ℝ))) else 0)
      = (if (n+1).Prime then (3:ℝ) else 0) := by
    rw [div_self (by positivity), Real.log_one, add_zero]
  rw [hlast]
  unfold qc
  linarith

theorem qG_le (n : ℕ) : qG n ≤ 3 * qc n + ∑ k ∈ Finset.range n, qc k / (k:ℝ) := by
  induction n with
  | zero => simp [qG, qc]
  | succ n ih =>
    have h1 := qG_succ n
    rw [Finset.sum_range_succ, qc_succ]
    have h3 : (if (n+1).Prime then (3:ℝ) else 0) = 3 * (if (n+1).Prime then (1:ℝ) else 0) := by
      split_ifs <;> simp
    linarith

theorem qG_nonneg (n : ℕ) : 0 ≤ qG n := by
  unfold qG
  apply Finset.sum_nonneg
  intro p hp
  rw [Finset.mem_Ioc] at hp
  split_ifs
  · have hp0 : (0:ℝ) < p := by exact_mod_cast hp.1
    have hpn : (p:ℝ) ≤ n := by exact_mod_cast hp.2
    have : 0 ≤ Real.log ((n:ℝ)/(p:ℝ)) :=
      Real.log_nonneg (by rw [le_div_iff₀ hp0]; linarith)
    linarith
  · exact le_refl _

theorem qG_div_tendsto :
    Filter.Tendsto (fun n : ℕ => qG n / (n:ℝ)) Filter.atTop (nhds 0) := by
  have h1 := qc_div_tendsto
  have h2 := h1.cesaro
  have h3 : Filter.Tendsto (fun n : ℕ => 3 * (qc n / (n:ℝ))
      + (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, qc i / (i:ℝ)) Filter.atTop (nhds 0) := by
    have h := (h1.const_mul 3).add h2
    rw [mul_zero, add_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
  · filter_upwards with n
    exact div_nonneg (qG_nonneg n) (Nat.cast_nonneg n)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn0]
    have h := qG_le n
    have e : (3 * (qc n / (n:ℝ)) + (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, qc i / (i:ℝ)) * (n:ℝ)
        = 3 * qc n + ∑ i ∈ Finset.range n, qc i / (i:ℝ) := by
      field_simp
    linarith

-- ===== MODULE M4
noncomputable def qP (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.Ioc 0 n, if p.Prime then (1:ℝ) / (p:ℝ) else 0

theorem qP_eq (n : ℕ) : qP n
    = ∑ i ∈ Finset.range (Nat.primeCounting n), (1:ℝ) / (Nat.nth Nat.Prime i : ℝ) := by
  induction n with
  | zero => simp [qP]
  | succ n ih =>
    unfold qP at ih ⊢
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le n), ih, qpc_succ]
    by_cases hp : (n+1).Prime
    · rw [if_pos hp, if_pos hp, Finset.sum_range_succ]
      have e : Nat.nth Nat.Prime (Nat.primeCounting n) = n + 1 := Nat.nth_count hp
      rw [e]
    · rw [if_neg hp, if_neg hp, add_zero, add_zero]

theorem q_squeeze (n : ℕ) (hn : 2 ≤ n) :
    (∑ i ∈ Finset.range (Nat.primeCounting n - 1 + 1 + 1), (1:ℝ) / (Nat.nth Nat.Prime i : ℝ))
        - Real.log (Real.log (Nat.nth Nat.Prime (Nat.primeCounting n - 1 + 1) : ℝ))
        - 1 / (Nat.nth Nat.Prime (Nat.primeCounting n - 1 + 1) : ℝ)
      ≤ qP n - Real.log (Real.log (n:ℝ))
    ∧ qP n - Real.log (Real.log (n:ℝ))
      ≤ (∑ i ∈ Finset.range (Nat.primeCounting n - 1 + 1), (1:ℝ) / (Nat.nth Nat.Prime i : ℝ))
        - Real.log (Real.log (Nat.nth Nat.Prime (Nat.primeCounting n - 1) : ℝ)) := by
  have hK : 1 ≤ Nat.primeCounting n := by
    have h1 := Nat.monotone_primeCounting hn
    have h2 : Nat.primeCounting 2 = 1 := by decide
    omega
  obtain ⟨k, hk⟩ : ∃ k, Nat.primeCounting n = k + 1 := ⟨Nat.primeCounting n - 1, by omega⟩
  have hk' : Nat.count Nat.Prime (n+1) = k + 1 := hk
  rw [qP_eq, hk]
  simp only [Nat.add_sub_cancel]
  have h1 : Nat.nth Nat.Prime k < n + 1 := Nat.nth_lt_of_lt_count (by omega)
  have h2 : n + 1 ≤ Nat.nth Nat.Prime (k+1) := by
    have h := Nat.le_nth_count Nat.infinite_setOfPred_prime (n+1)
    rwa [hk'] at h
  have h3 : 2 ≤ Nat.nth Nat.Prime k := (Nat.prime_nth_prime k).two_le
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have c1 : ((Nat.nth Nat.Prime k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp h1
  have c2 : (n:ℝ) ≤ (Nat.nth Nat.Prime (k+1) : ℝ) := by
    exact_mod_cast (by omega : n ≤ Nat.nth Nat.Prime (k+1))
  have c3 : (2:ℝ) ≤ (Nat.nth Nat.Prime k : ℝ) := by exact_mod_cast h3
  have l1 : Real.log (Nat.nth Nat.Prime k : ℝ) ≤ Real.log (n:ℝ) :=
    Real.log_le_log (by linarith) c1
  have l2 : Real.log (n:ℝ) ≤ Real.log (Nat.nth Nat.Prime (k+1) : ℝ) :=
    Real.log_le_log (by linarith) c2
  have l0 : 0 < Real.log (Nat.nth Nat.Prime k : ℝ) := Real.log_pos (by linarith)
  have m1 := Real.log_le_log l0 l1
  have m2 := Real.log_le_log (lt_of_lt_of_le l0 l1) l2
  rw [Finset.sum_range_succ _ (k+1)]
  constructor <;> linarith

theorem qP_transfer (M : ℝ)
    (hM : Filter.Tendsto (fun k : ℕ => (∑ i ∈ Finset.range (k + 1), (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ))
        - Real.log (Real.log (Nat.nth Nat.Prime k : ℝ))) Filter.atTop (nhds M)) :
    Filter.Tendsto (fun n : ℕ => qP n - Real.log (Real.log (n:ℝ))) Filter.atTop (nhds M) := by
  have hk : Filter.Tendsto (fun n : ℕ => Nat.primeCounting n - 1) Filter.atTop Filter.atTop :=
    (Filter.tendsto_sub_atTop_nat 1).comp Nat.tendsto_primeCounting
  have hupper : Filter.Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range (Nat.primeCounting n - 1 + 1), (1:ℝ) / (Nat.nth Nat.Prime i : ℝ))
        - Real.log (Real.log (Nat.nth Nat.Prime (Nat.primeCounting n - 1) : ℝ)))
      Filter.atTop (nhds M) := hM.comp hk
  have hnth : Filter.Tendsto (fun k : ℕ => (Nat.nth Nat.Prime (k+1) : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (((Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop).comp
        (Filter.tendsto_add_atTop_nat 1))
  have hV : Filter.Tendsto (fun k : ℕ =>
      (∑ i ∈ Finset.range (k + 1 + 1), (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ))
        - Real.log (Real.log (Nat.nth Nat.Prime (k+1) : ℝ))
        - 1 / (Nat.nth Nat.Prime (k+1) : ℝ)) Filter.atTop (nhds M) := by
    have h1 : Filter.Tendsto (fun k : ℕ =>
        (∑ i ∈ Finset.range (k + 1 + 1), (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ))
        - Real.log (Real.log (Nat.nth Nat.Prime (k+1) : ℝ))) Filter.atTop (nhds M) :=
      hM.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun k : ℕ => (1:ℝ) / (Nat.nth Nat.Prime (k+1) : ℝ))
        Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hnth
    have h3 := h1.sub h2
    rw [sub_zero] at h3
    exact h3
  have hlower : Filter.Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range (Nat.primeCounting n - 1 + 1 + 1), (1:ℝ) / (Nat.nth Nat.Prime i : ℝ))
        - Real.log (Real.log (Nat.nth Nat.Prime (Nat.primeCounting n - 1 + 1) : ℝ))
        - 1 / (Nat.nth Nat.Prime (Nat.primeCounting n - 1 + 1) : ℝ))
      Filter.atTop (nhds M) := hV.comp hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    exact (q_squeeze n hn).1
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    exact (q_squeeze n hn).2

-- ===== MODULE M1
def qpp : ArithmeticFunction ℕ := ⟨fun p => if p.Prime then p else 0, by simp⟩

def qD (N : ℕ) : ℕ := ∑ m ∈ Finset.Ioc 0 N, ∑ e ∈ Finset.Ioc 0 (N / m), e

theorem qpp_mul_id (d : ℕ) :
    (qpp * ArithmeticFunction.id) d = d * d.primeFactors.card := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun x y => qpp x * ArithmeticFunction.id y)]
  have h : ∀ i ∈ d.divisors,
      qpp i * ArithmeticFunction.id (d / i) = if i.Prime then d else 0 := by
    intro i hi
    have hdvd := (Nat.mem_divisors.mp hi).1
    show (if i.Prime then i else 0) * (d / i) = _
    split_ifs
    · exact Nat.mul_div_cancel' hdvd
    · exact Nat.zero_mul _
  rw [Finset.sum_congr rfl h, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm,
    Nat.primeFactors_eq_to_filter_divisors_prime]

theorem q_a_eq (k : ℕ) :
    a k = (qpp * (ArithmeticFunction.zeta * ArithmeticFunction.id)) k := by
  rw [mul_comm ArithmeticFunction.zeta ArithmeticFunction.id, ← mul_assoc,
    ArithmeticFunction.mul_zeta_apply]
  unfold a
  exact Finset.sum_congr rfl (fun d _ => (qpp_mul_id d).symm)

theorem q_sum_zeta_id (N : ℕ) :
    ∑ j ∈ Finset.Ioc 0 N, (ArithmeticFunction.zeta * ArithmeticFunction.id) j = qD N := by
  rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  unfold qD
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [Finset.mem_Ioc] at hm
  rw [ArithmeticFunction.zeta_apply_ne (by omega), one_mul]
  rfl

theorem q_identity (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, a k
      = ∑ p ∈ Finset.Ioc 0 n, (if p.Prime then p else 0) * qD (n / p) := by
  have hI : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hI, Finset.sum_congr rfl (fun k _ => q_a_eq k),
    ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [q_sum_zeta_id]
  rfl

theorem q_identity_real (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (a k : ℝ))
      = ∑ p ∈ Finset.Ioc 0 n, if p.Prime then (p:ℝ) * (qD (n / p) : ℝ) else 0 := by
  rw [← Nat.cast_sum, q_identity, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  split_ifs
  · rw [Nat.cast_mul]
  · rw [Nat.zero_mul, Nat.cast_zero]

-- ===== MODULE M2
theorem q_gauss (j : ℕ) :
    ((∑ e ∈ Finset.Ioc 0 j, e : ℕ) : ℝ) = (j:ℝ) * ((j:ℝ) + 1) / 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le j), Nat.cast_add, ih]
    push_cast
    ring

theorem q_floor (N m : ℕ) (hm : 1 ≤ m) :
    ((N / m : ℕ) : ℝ) ≤ (N:ℝ) / (m:ℝ) ∧ (N:ℝ) / (m:ℝ) < ((N / m : ℕ) : ℝ) + 1 := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨Nat.cast_div_le, ?_⟩
  rw [div_lt_iff₀ hm0]
  have h3 := Nat.div_add_mod N m
  have h4 := Nat.mod_lt N hm
  have h5 : N < m * (N / m) + m := by omega
  have h6 : (N:ℝ) < (m:ℝ) * ((N / m : ℕ) : ℝ) + (m:ℝ) := by exact_mod_cast h5
  linarith

theorem q_T_bound (N m : ℕ) (hm : 1 ≤ m) :
    |((N / m : ℕ) : ℝ) * (((N / m : ℕ) : ℝ) + 1) / 2 - (N:ℝ)^2 / 2 * (1 / (m:ℝ)^2)|
      ≤ (N:ℝ) / 2 * (1 / (m:ℝ)) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have h1 : ((N / m : ℕ) : ℝ) ≤ (N:ℝ) / (m:ℝ) := (q_floor N m hm).1
  have h2 : (N:ℝ) / (m:ℝ) < ((N / m : ℕ) : ℝ) + 1 := (q_floor N m hm).2
  have h0 : (0:ℝ) ≤ ((N / m : ℕ) : ℝ) := Nat.cast_nonneg _
  have e1 : (N:ℝ)^2 / 2 * (1 / (m:ℝ)^2) = ((N:ℝ) / (m:ℝ))^2 / 2 := by field_simp
  have e2 : (N:ℝ) / 2 * (1 / (m:ℝ)) = ((N:ℝ) / (m:ℝ)) / 2 := by field_simp
  rw [e1, e2, abs_le]
  generalize (N:ℝ) / (m:ℝ) = y at h1 h2
  generalize ((N / m : ℕ) : ℝ) = j at h0 h1 h2
  have k1 : 0 ≤ (y - j) * (y + j) := mul_nonneg (by linarith) (by linarith)
  have k2 : 0 ≤ (j + 1 - y) * (j + y) := mul_nonneg (by linarith) (by linarith)
  constructor <;> linarith

theorem q_zeta_step (N K : ℕ) (hN : 1 ≤ N) (hK : N ≤ K) :
    ∑ m ∈ Finset.Ioc 0 K, (1:ℝ) / (m:ℝ)^2
      ≤ (∑ m ∈ Finset.Ioc 0 N, (1:ℝ) / (m:ℝ)^2) + 1 / (N:ℝ) - 1 / (K:ℝ) := by
  induction K, hK using Nat.le_induction with
  | base => linarith
  | succ K hK ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le K)]
    have hK0 : (0:ℝ) < K := by exact_mod_cast (lt_of_lt_of_le hN hK)
    have h : (1:ℝ) / ((K+1:ℕ):ℝ)^2 ≤ 1 / (K:ℝ) - 1 / ((K+1:ℕ):ℝ) := by
      push_cast
      rw [div_sub_div _ _ hK0.ne' (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

theorem q_zeta_tendsto :
    Filter.Tendsto (fun K : ℕ => ∑ m ∈ Finset.Ioc 0 K, (1:ℝ) / (m:ℝ)^2)
      Filter.atTop (nhds (Real.pi^2/6)) := by
  have h := (hasSum_zeta_two.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  refine h.congr (fun K => ?_)
  show ∑ i ∈ Finset.range (K+1), (1:ℝ) / (i:ℝ)^2 = _
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih, Finset.sum_Ioc_succ_top (Nat.zero_le K)]

theorem q_zeta_bound (N : ℕ) (hN : 1 ≤ N) :
    |∑ m ∈ Finset.Ioc 0 N, (1:ℝ) / (m:ℝ)^2 - Real.pi^2/6| ≤ 1 / (N:ℝ) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hle : ∑ m ∈ Finset.Ioc 0 N, (1:ℝ) / (m:ℝ)^2 ≤ Real.pi^2/6 :=
    sum_le_hasSum _ (fun i _ => by positivity) hasSum_zeta_two
  have hge : Real.pi^2/6 ≤ (∑ m ∈ Finset.Ioc 0 N, (1:ℝ) / (m:ℝ)^2) + 1 / (N:ℝ) := by
    refine le_of_tendsto q_zeta_tendsto ?_
    filter_upwards [Filter.eventually_ge_atTop N] with K hK
    have h1 := q_zeta_step N K hN hK
    have h2 : (0:ℝ) ≤ 1 / (K:ℝ) := by positivity
    linarith
  have h3 : (0:ℝ) ≤ 1 / (N:ℝ) := by positivity
  rw [abs_le]
  constructor <;> linarith

theorem q_harm (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Ioc 0 N, (1:ℝ) / (m:ℝ) ≤ 1 + Real.log (N:ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le N)]
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN
    have hN1 : (0:ℝ) < ((N+1:ℕ):ℝ) := by positivity
    have h1 : Real.log ((N:ℝ) / ((N+1:ℕ):ℝ)) ≤ (N:ℝ) / ((N+1:ℕ):ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hN0.ne' hN1.ne'] at h1
    have h2 : (N:ℝ) / ((N+1:ℕ):ℝ) - 1 = - (1 / ((N+1:ℕ):ℝ)) := by
      push_cast
      field_simp
      ring
    linarith

theorem qD_cast (N : ℕ) : (qD N : ℝ)
    = ∑ m ∈ Finset.Ioc 0 N, ((N / m : ℕ) : ℝ) * (((N / m : ℕ) : ℝ) + 1) / 2 := by
  unfold qD
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl (fun m _ => q_gauss (N / m))

theorem qD_bound (N : ℕ) (hN : 1 ≤ N) :
    |(qD N : ℝ) - Real.pi^2 / 12 * (N:ℝ)^2| ≤ (N:ℝ) * (1 + Real.log (N:ℝ)) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have h1 : |(qD N : ℝ) - (N:ℝ)^2 / 2 * ∑ m ∈ Finset.Ioc 0 N, (1:ℝ) / (m:ℝ)^2|
      ≤ (N:ℝ) / 2 * ∑ m ∈ Finset.Ioc 0 N, (1:ℝ) / (m:ℝ) := by
    rw [qD_cast, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun m hm => ?_))
    exact q_T_bound N m (Finset.mem_Ioc.mp hm).1
  have h2 := q_harm N hN
  have h3 := q_zeta_bound N hN
  have h4 : (N:ℝ) / 2 * ∑ m ∈ Finset.Ioc 0 N, (1:ℝ) / (m:ℝ)
      ≤ (N:ℝ) / 2 * (1 + Real.log (N:ℝ)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h5 : |(N:ℝ)^2 / 2 * (∑ m ∈ Finset.Ioc 0 N, (1:ℝ) / (m:ℝ)^2 - Real.pi^2/6)|
      ≤ (N:ℝ) / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (N:ℝ)^2 / 2)]
    calc (N:ℝ)^2 / 2 * |∑ m ∈ Finset.Ioc 0 N, (1:ℝ) / (m:ℝ)^2 - Real.pi^2/6|
        ≤ (N:ℝ)^2 / 2 * (1 / (N:ℝ)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (N:ℝ) / 2 := by field_simp
  have e : (qD N : ℝ) - Real.pi^2 / 12 * (N:ℝ)^2
      = ((qD N : ℝ) - (N:ℝ)^2 / 2 * ∑ m ∈ Finset.Ioc 0 N, (1:ℝ) / (m:ℝ)^2)
        + (N:ℝ)^2 / 2 * (∑ m ∈ Finset.Ioc 0 N, (1:ℝ) / (m:ℝ)^2 - Real.pi^2/6) := by ring
  rw [e]
  have h6 := abs_add_le ((qD N : ℝ) - (N:ℝ)^2 / 2 * ∑ m ∈ Finset.Ioc 0 N, (1:ℝ) / (m:ℝ)^2)
    ((N:ℝ)^2 / 2 * (∑ m ∈ Finset.Ioc 0 N, (1:ℝ) / (m:ℝ)^2 - Real.pi^2/6))
  have h7 : 0 ≤ (N:ℝ) * Real.log (N:ℝ) := mul_nonneg hN0.le hlog
  linarith

theorem q_pi_sq : Real.pi^2 ≤ 12 := by
  have h1 := Real.pi_lt_d2
  have h0 := Real.pi_pos
  have h2 : Real.pi * Real.pi ≤ 3.15 * 3.15 := mul_le_mul h1.le h1.le h0.le (by norm_num)
  have h3 : (3.15:ℝ) * 3.15 ≤ 12 := by norm_num
  rw [sq]
  linarith

theorem q_real_aux (y j d P ly lj : ℝ) (hjy : j ≤ y) (hyj : y < j + 1) (hj1 : 1 ≤ j)
    (hP0 : 0 ≤ P) (hP : P ≤ 12) (hl : lj ≤ ly) (hl0 : 0 ≤ lj)
    (hD : |d - P / 12 * j^2| ≤ j * (1 + lj)) :
    |d - P / 12 * y^2| ≤ y * (3 + ly) := by
  rw [abs_le] at hD ⊢
  have k1 : 0 ≤ (y - j) * (y + j) := mul_nonneg (by linarith) (by linarith)
  have k2 : 0 ≤ (1 - (y - j)) * (y + j) := mul_nonneg (by linarith) (by linarith)
  have hsq1 : 0 ≤ y^2 - j^2 := by linarith
  have hsq2 : y^2 - j^2 ≤ 2 * y := by linarith
  have hA : 0 ≤ P / 12 * (y^2 - j^2) := mul_nonneg (by linarith) hsq1
  have hB : P / 12 * (y^2 - j^2) ≤ 2 * y := by
    calc P / 12 * (y^2 - j^2) ≤ 1 * (y^2 - j^2) :=
          mul_le_mul_of_nonneg_right (by linarith) hsq1
      _ ≤ 2 * y := by linarith
  have hC : j * (1 + lj) ≤ y * (1 + ly) :=
    mul_le_mul hjy (by linarith) (by linarith) (by linarith)
  constructor <;> linarith

theorem q_term_bound (n p : ℕ) (hp : 1 ≤ p) (hpn : p ≤ n) :
    |(p:ℝ) * (qD (n / p) : ℝ) - Real.pi^2 / 12 * (n:ℝ)^2 * (1 / (p:ℝ))|
      ≤ (n:ℝ) * (3 + Real.log ((n:ℝ) / (p:ℝ))) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hN : 1 ≤ n / p := Nat.div_pos hpn hp
  have hNy := (q_floor n p hp).1
  have hyN := (q_floor n p hp).2
  have hN1 : (1:ℝ) ≤ ((n / p : ℕ) : ℝ) := by exact_mod_cast hN
  have hlogN : Real.log ((n / p : ℕ) : ℝ) ≤ Real.log ((n:ℝ) / (p:ℝ)) :=
    Real.log_le_log (by linarith) hNy
  have key := q_real_aux ((n:ℝ) / (p:ℝ)) ((n / p : ℕ) : ℝ) (qD (n / p) : ℝ) (Real.pi^2)
    (Real.log ((n:ℝ) / (p:ℝ))) (Real.log ((n / p : ℕ) : ℝ)) hNy hyN hN1 (sq_nonneg _) q_pi_sq
    hlogN (Real.log_nonneg hN1) (qD_bound (n / p) hN)
  have e : (p:ℝ) * (qD (n / p) : ℝ) - Real.pi^2 / 12 * (n:ℝ)^2 * (1 / (p:ℝ))
      = (p:ℝ) * ((qD (n / p) : ℝ) - Real.pi^2 / 12 * ((n:ℝ) / (p:ℝ))^2) := by
    field_simp
  have e2 : (n:ℝ) * (3 + Real.log ((n:ℝ) / (p:ℝ)))
      = (p:ℝ) * ((n:ℝ) / (p:ℝ) * (3 + Real.log ((n:ℝ) / (p:ℝ)))) := by
    field_simp
  rw [e, e2, abs_mul, abs_of_pos hp0]
  exact mul_le_mul_of_nonneg_left key hp0.le

theorem q_S_bound (n : ℕ) :
    |(∑ k ∈ Finset.Icc 1 n, (a k : ℝ)) - Real.pi^2 / 12 * (n:ℝ)^2 * qP n|
      ≤ (n:ℝ) * qG n := by
  rw [q_identity_real]
  unfold qP qG
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p hp => ?_))
  rw [Finset.mem_Ioc] at hp
  split_ifs
  · exact q_term_bound n p hp.1 hp.2
  · simp

-- ===== ASSEMBLY
theorem q_littleO (w f : ℕ → ℝ) (hw : Filter.Tendsto w Filter.atTop (nhds 0))
    (hf : ∀ᶠ n : ℕ in Filter.atTop, |f n| ≤ |w n| * (n:ℝ)^2) :
    Asymptotics.IsLittleO Filter.atTop f (fun n : ℕ => (n:ℝ)^2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, |w n| < c := by
    have h : ∀ᶠ n : ℕ in Filter.atTop, dist (w n) 0 < c :=
      hw.eventually (Metric.ball_mem_nhds 0 hc)
    filter_upwards [h] with n hn
    rwa [Real.dist_eq, sub_zero] at hn
  filter_upwards [h1, hf] with n h1 h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)^2)]
  calc |f n| ≤ |w n| * (n:ℝ)^2 := h2
    _ ≤ c * (n:ℝ)^2 := mul_le_mul_of_nonneg_right h1.le (by positivity)

theorem q_partA :
    Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (a k : ℝ)) - Real.pi^2 / 12 * (n:ℝ)^2 * qP n)
      (fun n : ℕ => (n:ℝ)^2) := by
  refine q_littleO (fun n : ℕ => qG n / (n:ℝ)) _ qG_div_tendsto ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h := q_S_bound n
  have e : |qG n / (n:ℝ)| * (n:ℝ)^2 = (n:ℝ) * qG n := by
    rw [abs_of_nonneg (div_nonneg (qG_nonneg n) hn0.le)]
    field_simp
  rw [e]
  exact h

theorem q_partB (M : ℝ)
    (hM : Filter.Tendsto (fun k : ℕ => (∑ i ∈ Finset.range (k + 1), (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ))
        - Real.log (Real.log (Nat.nth Nat.Prime k : ℝ))) Filter.atTop (nhds M)) :
    Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ => Real.pi^2 / 12 * (n:ℝ)^2 * (qP n - Real.log (Real.log (n:ℝ)) - M))
      (fun n : ℕ => (n:ℝ)^2) := by
  have ht : Filter.Tendsto
      (fun n : ℕ => Real.pi^2 / 12 * (qP n - Real.log (Real.log (n:ℝ)) - M))
      Filter.atTop (nhds 0) := by
    have h1 := ((qP_transfer M hM).sub_const M).const_mul (Real.pi^2 / 12)
    rw [sub_self, mul_zero] at h1
    exact h1
  refine q_littleO _ _ ht ?_
  filter_upwards with n
  have e : |Real.pi^2 / 12 * (n:ℝ)^2 * (qP n - Real.log (Real.log (n:ℝ)) - M)|
      = |Real.pi^2 / 12 * (qP n - Real.log (Real.log (n:ℝ)) - M)| * (n:ℝ)^2 := by
    rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)^2), ← abs_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)^2)]
    congr 1
    ring
  exact e.le

end OeisA329354Corrected

open OMA.S_oeis_a329354 OeisA329354Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a329354.main := by
  intro M hM
  refine (q_partA.add (q_partB M hM)).congr_left (fun n => ?_)
  ring
