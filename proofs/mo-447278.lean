import OMAStatements.S_mo_447278

import Mathlib

/-!
# MathOverflow 447278: the Bernoulli triangle formula for every n

Two facts. (L) (n+1) · lcm_j C(n,j) = lcm(1, …, n+1): the numbers a(n,k) = 1/((n+1) C(n,k)) satisfy
a(m+1,k) + a(m+1,k+1) = a(m,k) (Leibniz harmonic triangle), so D · a(n,k) is an integer whenever 1, …, n+1 divide D; and
(k+1) · C(n+1,k+1) = (n+1) · C(n,k) gives the other divisibility. So the claim reduces to
(E) B_n = Σ_k (−1)^k ⟨n,k⟩ / ((n+1) C(n,k)). For (E): Worpitzky's identity x^n = Σ_k ⟨n,k⟩ C(x+k, n) (proved from the
source recursion) is summed over x < m; the result and Faulhaber's formula (`sum_range_pow`) are two polynomials in m
that agree at all naturals, and the coefficients of m give (E).
-/

namespace Mo447278Corrected
open OMA.S_mo_447278 OMA.S_mo_447278

theorem p193_eul_zero : ∀ n k : ℕ, n < k → eulerian n k = 0
  | 0, 0, h => absurd h (lt_irrefl 0)
  | 0, _ + 1, _ => by simp only [eulerian]
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    have h1 := p193_eul_zero n (k + 1) (by omega)
    have h2 : n - k = 0 := by omega
    simp only [eulerian, h1, h2, mul_zero, zero_mul, add_zero]

noncomputable def p193_gb (N : ℕ) (y : ℚ) : ℚ :=
  (∏ j ∈ Finset.range N, (y - (j : ℚ))) / (N.factorial : ℚ)

theorem p193_gb_succ (N : ℕ) (y : ℚ) :
    p193_gb (N + 1) y = p193_gb N y * (y - N) / ((N : ℚ) + 1) := by
  unfold p193_gb
  rw [Finset.prod_range_succ, Nat.factorial_succ]
  have h1 : ((N.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  have h2 : ((N : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

theorem p193_gb_succ' (N : ℕ) (y : ℚ) :
    p193_gb (N + 1) (y + 1) = p193_gb N y * (y + 1) / ((N : ℚ) + 1) := by
  unfold p193_gb
  rw [Finset.prod_range_succ', Nat.factorial_succ]
  have h1 : ((N.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  have h2 : ((N : ℚ) + 1) ≠ 0 := by positivity
  have h3 : ∏ j ∈ Finset.range N, (y + 1 - ((j + 1 : ℕ) : ℚ)) = ∏ j ∈ Finset.range N, (y - (j : ℚ)) :=
    Finset.prod_congr rfl (fun j _ => by push_cast; ring)
  rw [h3]
  push_cast
  field_simp
  ring

theorem p193_gb_pascal (N : ℕ) (y : ℚ) :
    p193_gb (N + 1) (y + 1) - p193_gb (N + 1) y = p193_gb N y := by
  rw [p193_gb_succ', p193_gb_succ N y]
  have h2 : ((N : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  ring

theorem p193_gb_self (n k : ℕ) (h : k ≤ n) : p193_gb (n + 1) (k : ℚ) = 0 := by
  unfold p193_gb
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le h)) (sub_self _), zero_div]

theorem p193_worp_term (n k : ℕ) (x : ℚ) :
    x * p193_gb n (x + k) = ((k : ℚ) + 1) * p193_gb (n + 1) (x + k)
      + ((n : ℚ) - k) * p193_gb (n + 1) (x + k + 1) := by
  rw [p193_gb_succ' (n) (x + k), p193_gb_succ n (x + k)]
  have h2 : ((n : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  ring

theorem p193_worp (n : ℕ) : ∀ x : ℚ,
    x ^ n = ∑ k ∈ Finset.range (n + 1), (eulerian n k : ℚ) * p193_gb n (x + k) := by
  induction n with
  | zero =>
    intro x
    simp only [zero_add, Finset.sum_range_one, eulerian, p193_gb, Finset.range_zero, Finset.prod_empty,
      Nat.factorial_zero, Nat.cast_one, div_one, mul_one, pow_zero]
  | succ n ih =>
    intro x
    have hS1 : ∑ k ∈ Finset.range (n + 1), (eulerian n k : ℚ) * (((k : ℚ) + 1) * p193_gb (n + 1) (x + k))
        = ∑ k ∈ Finset.range (n + 1),
            (eulerian n (k + 1) : ℚ) * (((k : ℚ) + 2) * p193_gb (n + 1) (x + k + 1))
          + (eulerian n 0 : ℚ) * p193_gb (n + 1) x := by
      have h := Finset.sum_range_succ'
        (fun k : ℕ => (eulerian n k : ℚ) * (((k : ℚ) + 1) * p193_gb (n + 1) (x + k))) (n + 1)
      rw [Finset.sum_range_succ, p193_eul_zero n (n + 1) (Nat.lt_succ_self n)] at h
      simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul] at h
      rw [h]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      push_cast
      rw [show x + ((k : ℚ) + 1) = x + k + 1 by ring]
      ring
    rw [pow_succ, ih x, Finset.sum_mul, Finset.sum_range_succ' _ (n + 1)]
    have hterm : ∀ k ∈ Finset.range (n + 1), (eulerian n k : ℚ) * p193_gb n (x + k) * x
        = (eulerian n k : ℚ) * (((k : ℚ) + 1) * p193_gb (n + 1) (x + k))
          + (eulerian n k : ℚ) * (((n : ℚ) - k) * p193_gb (n + 1) (x + k + 1)) := by
      intro k _
      have := p193_worp_term n k x
      linear_combination (eulerian n k : ℚ) * this
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hS1]
    have hrec : ∀ k ∈ Finset.range (n + 1),
        (eulerian (n + 1) (k + 1) : ℚ) * p193_gb (n + 1) (x + ((k + 1 : ℕ) : ℚ))
        = (eulerian n (k + 1) : ℚ) * (((k : ℚ) + 2) * p193_gb (n + 1) (x + k + 1))
          + (eulerian n k : ℚ) * (((n : ℚ) - k) * p193_gb (n + 1) (x + k + 1)) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have he : eulerian (n + 1) (k + 1) = (k + 2) * eulerian n (k + 1) + (n - k) * eulerian n k := by
        simp only [eulerian]
      rw [he]
      push_cast [Nat.cast_sub hkn]
      rw [show x + ((k : ℚ) + 1) = x + k + 1 by ring]
      ring
    rw [Finset.sum_congr rfl hrec, Finset.sum_add_distrib]
    have h0 : eulerian (n + 1) 0 = eulerian n 0 := by simp only [eulerian, one_mul]
    rw [h0]
    simp only [Nat.cast_zero, add_zero]
    ring

theorem p193_sum_pow (n m : ℕ) :
    ∑ x ∈ Finset.range m, (x : ℚ) ^ n
      = ∑ k ∈ Finset.range (n + 1), (eulerian n k : ℚ) * p193_gb (n + 1) ((m : ℚ) + k) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_zero]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    rw [Nat.cast_zero, zero_add, p193_gb_self n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), mul_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, p193_worp n (m : ℚ), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have := p193_gb_pascal n ((m : ℚ) + k)
    push_cast
    rw [show (m : ℚ) + 1 + k = (m : ℚ) + k + 1 by ring]
    linear_combination (-(eulerian n k : ℚ)) * this

noncomputable def p193_P (n : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (n + 1),
    Polynomial.C (bernoulli i * ((n + 1).choose i : ℚ) / ((n : ℚ) + 1)) * Polynomial.X ^ (n + 1 - i)

noncomputable def p193_Q (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((eulerian n k : ℚ) / ((n + 1).factorial : ℚ))
      * ∏ j ∈ Finset.range (n + 1), (Polynomial.X + Polynomial.C ((k : ℚ) - (j : ℚ)))

theorem p193_evalP (n m : ℕ) :
    Polynomial.eval (m : ℚ) (p193_P n) = ∑ x ∈ Finset.range m, (x : ℚ) ^ n := by
  rw [sum_range_pow, p193_P, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

theorem p193_evalQ (n m : ℕ) :
    Polynomial.eval (m : ℚ) (p193_Q n) = ∑ x ∈ Finset.range m, (x : ℚ) ^ n := by
  rw [p193_sum_pow, p193_Q, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_X, p193_gb]
  have h3 : ∏ j ∈ Finset.range (n + 1), ((m : ℚ) + ((k : ℚ) - (j : ℚ)))
      = ∏ j ∈ Finset.range (n + 1), ((m : ℚ) + (k : ℚ) - (j : ℚ)) :=
    Finset.prod_congr rfl (fun j _ => by ring)
  rw [h3]
  ring

theorem p193_PQ (n : ℕ) : p193_P n = p193_Q n := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℚ)) Nat.cast_injective
  intro m
  show Polynomial.eval (m : ℚ) (p193_P n) = Polynomial.eval (m : ℚ) (p193_Q n)
  rw [p193_evalP, p193_evalQ]

theorem p193_coeffP (n : ℕ) : (p193_P n).coeff 1 = bernoulli n := by
  rw [p193_P, Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
  · rw [Polynomial.coeff_C_mul_X_pow, if_pos (by omega), Nat.choose_succ_self_right]
    have h2 : ((n : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
  · intro i hi hne
    have := Finset.mem_range.mp hi
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

theorem p193_coeffQ (n : ℕ) : (p193_Q n).coeff 1 = ∑ k ∈ Finset.range (n + 1),
    (eulerian n k : ℚ) / ((n + 1).factorial : ℚ)
      * ∏ j ∈ (Finset.range (n + 1)).erase k, ((k : ℚ) - (j : ℚ)) := by
  rw [p193_Q, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Polynomial.coeff_C_mul, ← Finset.mul_prod_erase _ _ hk, sub_self, Polynomial.C_0, add_zero,
    Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]

theorem p193_fact (k : ℕ) : ∏ j ∈ Finset.range k, ((k : ℚ) - (j : ℚ)) = (k.factorial : ℚ) := by
  induction k with
  | zero => simp only [Finset.range_zero, Finset.prod_empty, Nat.factorial_zero, Nat.cast_one]
  | succ k ih =>
    rw [Finset.prod_range_succ', Nat.factorial_succ]
    have h3 : ∏ j ∈ Finset.range k, (((k + 1 : ℕ) : ℚ) - ((j + 1 : ℕ) : ℚ))
        = ∏ j ∈ Finset.range k, ((k : ℚ) - (j : ℚ)) :=
      Finset.prod_congr rfl (fun j _ => by push_cast; ring)
    rw [h3, ih]
    push_cast
    ring

theorem p193_d (k d : ℕ) :
    (∏ j ∈ (Finset.range (k + d + 1)).erase k, ((k : ℚ) - (j : ℚ))) * ((k + d).choose k : ℚ)
      = (-1) ^ d * ((k + d).factorial : ℚ) := by
  induction d with
  | zero =>
    rw [add_zero, Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self, Nat.choose_self,
      p193_fact]
    simp only [Nat.cast_one, mul_one, pow_zero, one_mul]
  | succ d ih =>
    have hset : (Finset.range (k + (d + 1) + 1)).erase k
        = insert (k + d + 1) ((Finset.range (k + d + 1)).erase k) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]
      omega
    have hnot : k + d + 1 ∉ (Finset.range (k + d + 1)).erase k := by
      simp only [Finset.mem_erase, Finset.mem_range]
      omega
    rw [hset, Finset.prod_insert hnot]
    have hc : ((k + d).choose k : ℚ) * (((k + d : ℕ) : ℚ) + 1)
        = ((k + d + 1).choose k : ℚ) * ((d : ℚ) + 1) := by
      have h := Nat.choose_mul_succ_eq (k + d) k
      have h' : k + d + 1 - k = d + 1 := by omega
      rw [h'] at h
      exact_mod_cast h
    rw [show k + (d + 1) = k + d + 1 by ring, Nat.factorial_succ (k + d), pow_succ]
    push_cast at hc ⊢
    linear_combination (-((k : ℚ) + d + 1)) * ih
      + (∏ j ∈ (Finset.range (k + d + 1)).erase k, ((k : ℚ) - (j : ℚ))) * hc

noncomputable def p193_a (n k : ℕ) : ℚ := 1 / (((n : ℚ) + 1) * (n.choose k : ℚ))

theorem p193_E (n : ℕ) :
    bernoulli' n = ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (eulerian n k : ℚ) * p193_a n k := by
  rw [bernoulli'_eq_bernoulli, ← p193_coeffP, p193_PQ, p193_coeffQ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hd := p193_d k d
  have hc : ((k + d).choose k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right k d)).ne'
  have hf : ((k + d).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k + d)
  have h2 : (((k + d : ℕ) : ℚ) + 1) ≠ 0 := by positivity
  have hprod : ∏ j ∈ (Finset.range (k + d + 1)).erase k, ((k : ℚ) - (j : ℚ))
      = (-1) ^ d * ((k + d).factorial : ℚ) / ((k + d).choose k : ℚ) := by
    rw [eq_div_iff hc, hd]
  have hsq : ((-1 : ℚ) ^ d) * ((-1 : ℚ) ^ d) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hprod, p193_a, Nat.factorial_succ, pow_add]
  push_cast
  field_simp
  linear_combination (eulerian (k + d) k : ℚ) * hsq

theorem p193_leib (m k : ℕ) (h : k ≤ m) :
    p193_a (m + 1) k + p193_a (m + 1) (k + 1) = p193_a m k := by
  have h1 : (m.choose k : ℚ) * ((m : ℚ) + 1) = ((m + 1).choose k : ℚ) * ((m : ℚ) + 1 - k) := by
    have e := Nat.choose_mul_succ_eq m k
    have e' : (((m + 1).choose k * (m + 1 - k) : ℕ) : ℚ) = ((m + 1).choose k : ℚ) * ((m : ℚ) + 1 - k) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [← e', ← e]
    push_cast
    ring
  have h2 : ((m : ℚ) + 1) * (m.choose k : ℚ) = ((m + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m k
  have hc : (0 : ℚ) < (m.choose k : ℚ) := by exact_mod_cast Nat.choose_pos h
  have hu : (0 : ℚ) < ((m + 1).choose k : ℚ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hv : (0 : ℚ) < ((m + 1).choose (k + 1) : ℚ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hm : (0 : ℚ) < (m : ℚ) + 1 := by positivity
  unfold p193_a
  push_cast
  rw [div_add_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (((m : ℚ) + 1 + 1) * ((m + 1).choose (k + 1) : ℚ)) * h1
    + (((m : ℚ) + 1 + 1) * ((m + 1).choose k : ℚ)) * h2

theorem p193_int (d : ℕ) : ∀ k D : ℕ, (∀ i : ℕ, 1 ≤ i → i ≤ k + d + 1 → i ∣ D) →
    ∃ z : ℤ, (D : ℚ) * p193_a (k + d) k = (z : ℚ) := by
  induction d with
  | zero =>
    intro k D hD
    obtain ⟨c, hc⟩ := hD (k + 1) (by omega) (by omega)
    refine ⟨(c : ℤ), ?_⟩
    have h2 : ((k : ℚ) + 1) ≠ 0 := by positivity
    rw [p193_a, add_zero, Nat.choose_self, hc]
    push_cast
    field_simp
  | succ d ih =>
    intro k D hD
    obtain ⟨z1, h1⟩ := ih k D (fun i hi hi' => hD i hi (by omega))
    obtain ⟨z2, h2⟩ := ih (k + 1) D (fun i hi hi' => hD i hi (by omega))
    have hl := p193_leib (k + d) k (Nat.le_add_right k d)
    rw [show k + 1 + d = k + d + 1 by ring] at h2
    refine ⟨z1 - z2, ?_⟩
    rw [show k + (d + 1) = k + d + 1 by ring]
    push_cast
    linear_combination h1 - h2 + (D : ℚ) * hl

theorem p193_dvd (n k : ℕ) (hk : k ≤ n) (D : ℕ) (hD : ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 → i ∣ D) :
    (n + 1) * n.choose k ∣ D := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨z, hz⟩ := p193_int d k D hD
  have hc : ((k + d).choose k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right k d)).ne'
  have h2 : (((k + d : ℕ) : ℚ) + 1) ≠ 0 := by positivity
  have h3 : (D : ℚ) = (z : ℚ) * ((((k + d : ℕ) : ℚ) + 1) * ((k + d).choose k : ℚ)) := by
    rw [← hz, p193_a]
    field_simp
  have h4 : (D : ℤ) = z * (((k + d + 1) * (k + d).choose k : ℕ) : ℤ) := by
    exact_mod_cast h3
  exact Int.natCast_dvd_natCast.mp ⟨z, by rw [h4]; ring⟩

theorem p193_farhi (n : ℕ) :
    (n + 1) * ((Finset.range (n + 1)).lcm fun j => n.choose j)
      = (Finset.range (n + 1)).lcm fun k => k + 1 := by
  apply Nat.dvd_antisymm
  · have hn : n + 1 ∣ (Finset.range (n + 1)).lcm fun k => k + 1 :=
      Finset.dvd_lcm (f := fun k => k + 1) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    obtain ⟨D', hD'⟩ := hn
    rw [hD']
    apply Nat.mul_dvd_mul_left
    apply Finset.lcm_dvd
    intro j hj
    have hall : ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 → i ∣ (Finset.range (n + 1)).lcm fun k => k + 1 := by
      intro i hi hi'
      have h := Finset.dvd_lcm (f := fun k => k + 1) (Finset.mem_range.mpr (show i - 1 < n + 1 by omega))
      have e : i - 1 + 1 = i := by omega
      simp only [e] at h
      exact h
    have h := p193_dvd n j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) _ hall
    rw [hD'] at h
    exact (Nat.mul_dvd_mul_iff_left (Nat.succ_pos n)).mp h
  · apply Finset.lcm_dvd
    intro k hk
    have h1 : n.choose k ∣ (Finset.range (n + 1)).lcm fun j => n.choose j :=
      Finset.dvd_lcm (f := fun j => n.choose j) hk
    have h2 : (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := Nat.add_one_mul_choose_eq n k
    exact Dvd.dvd.trans (Dvd.intro_left _ h2.symm) (Nat.mul_dvd_mul_left (n + 1) h1)

end Mo447278Corrected

open OMA.S_mo_447278 Mo447278Corrected OMA.S_mo_447278 in
theorem OMA.solution : type_of% @OMA.S_mo_447278.main := by
  intro n
  rw [← p193_farhi n, p193_E n]
  have hL : (((Finset.range (n + 1)).lcm fun j => n.choose j : ℕ) : ℚ) ≠ 0 := by
    intro h0
    have h0' : ((Finset.range (n + 1)).lcm fun j => n.choose j) = 0 := by exact_mod_cast h0
    obtain ⟨j, hj, hj0⟩ := Finset.lcm_eq_zero_iff.mp h0'
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hj))
    exact absurd hj0 (Nat.choose_pos hjn).ne'
  have h2 : ((n : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hdvd : n.choose k ∣ (Finset.range (n + 1)).lcm fun j => n.choose j :=
    Finset.dvd_lcm (f := fun j => n.choose j) hk
  have hc : (n.choose k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).ne'
  have hT : (T n k : ℚ) = (((Finset.range (n + 1)).lcm fun j => n.choose j : ℕ) : ℚ)
      / (n.choose k : ℚ) * (eulerian n k : ℚ) := by
    rw [T, bracket, Nat.cast_mul, Nat.cast_div hdvd hc]
  rw [hT, p193_a]
  field_simp
