import OMAStatements.S_mo_416421

import Mathlib

/-!
# MO 416421: Z[(n-1)! p_n] = Z[n! h_n]

The coefficient of a monomial in h_n is 1 if its degree is n and 0 otherwise. Comparing coefficients gives Newton's
identity for h: (n+1) h_(n+1) = Σ_(i ≤ n) p_(i+1) h_(n−i) (the monomial x^d is counted Σ_a d_a = n+1 times). Multiplied by n!:
(n+1)! h_(n+1) = Σ_i C(n,i) · (i! p_(i+1)) · ((n−i)! h_(n−i)). Strong induction gives each n! h_n in the closure of the
(m−1)! p_m, and, since the i = n term is n! p_(n+1) itself, each n! p_(n+1) in the closure of the m! h_m. (The idea -
Newton's identity times a factorial, then induction - is from the comments of the source, as cited in issue 190597.)
-/

namespace Mo416421Corrected
open OMA.S_mo_416421

theorem p495_prod_X {σ : Type} [DecidableEq σ] (s : Multiset σ) :
    (s.map (fun a => (MvPolynomial.X a : MvPolynomial σ ℤ))).prod
      = MvPolynomial.monomial (Multiset.toFinsupp s) (1 : ℤ) := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, map_zero]
    rfl
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Multiset.singleton_add, map_add,
      Multiset.toFinsupp_singleton, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]

theorem p495_card {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ →₀ ℕ) :
    Multiset.card (Finsupp.toMultiset d) = ∑ a, d a := by
  rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

theorem p495_coeff_hsymm {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ →₀ ℕ) (n : ℕ) :
    MvPolynomial.coeff d (MvPolynomial.hsymm σ ℤ n) = if (∑ a, d a) = n then 1 else 0 := by
  have key : ∀ s : Sym σ n, MvPolynomial.coeff d ((s.1.map (MvPolynomial.X (R := ℤ))).prod)
      = if Multiset.toFinsupp (s : Multiset σ) = d then (1 : ℤ) else 0 := fun s =>
    (congrArg (MvPolynomial.coeff d) (p495_prod_X (s : Multiset σ))).trans (MvPolynomial.coeff_monomial _ _ _)
  rw [MvPolynomial.hsymm, MvPolynomial.coeff_sum, Finset.sum_congr rfl (fun s _ => key s)]
  split_ifs with h
  · refine (Finset.sum_eq_single (⟨Finsupp.toMultiset d, (p495_card d).trans h⟩ : Sym σ n) ?_ ?_).trans ?_
    · intro s _ hs
      rw [if_neg]
      intro h2
      apply hs
      apply Subtype.ext
      exact (Multiset.toFinsupp_toMultiset _).symm.trans (congrArg Finsupp.toMultiset h2)
    · intro h0
      exact (h0 (@Finset.mem_univ (Sym σ n) _ _)).elim
    · rw [if_pos]
      exact Finsupp.toMultiset_toFinsupp d
  · apply Finset.sum_eq_zero
    intro s _
    rw [if_neg]
    intro h2
    apply h
    rw [← p495_card, ← h2, Multiset.toFinsupp_toMultiset]
    exact s.2

theorem p495_count (m N : ℕ) :
    (∑ i ∈ Finset.range N, (if i + 1 ≤ m then (1 : ℤ) else 0)) = ((min m N : ℕ) : ℤ) := by
  induction N with
  | zero => rw [Finset.sum_range_zero, Nat.min_zero]; rfl
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs with h
    · omega
    · omega

theorem p495_sum_sub {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ →₀ ℕ) (a : σ) (k : ℕ) (h : k ≤ d a) :
    (∑ b, (d - Finsupp.single a k) b) + k = ∑ b, d b := by
  have h1 : d - Finsupp.single a k + Finsupp.single a k = d :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h)
  have h2 : (∑ b, (Finsupp.single a k) b) = k := by
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq]
    exact if_pos (Finset.mem_univ a)
  conv_rhs => rw [← h1]
  simp only [Finsupp.add_apply]
  rw [Finset.sum_add_distrib, h2]

theorem p495_term {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ →₀ ℕ) (n i : ℕ) (hi : i ≤ n) (a : σ) :
    MvPolynomial.coeff d ((MvPolynomial.X a : MvPolynomial σ ℤ) ^ (i + 1) * MvPolynomial.hsymm σ ℤ (n - i))
      = if (∑ b, d b) = n + 1 then (if i + 1 ≤ d a then (1 : ℤ) else 0) else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul', p495_coeff_hsymm, one_mul]
  by_cases h : i + 1 ≤ d a
  · have h3 := p495_sum_sub d a (i + 1) h
    rw [if_pos (Finsupp.single_le_iff.mpr h), if_pos h]
    by_cases h4 : (∑ b, d b) = n + 1
    · rw [if_pos h4, if_pos (by omega)]
    · rw [if_neg h4, if_neg (by omega)]
  · rw [if_neg (fun h5 => h (Finsupp.single_le_iff.mp h5)), if_neg h, ite_self]

theorem p495_newton {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) :
    ((n + 1 : ℕ) : MvPolynomial σ ℤ) * MvPolynomial.hsymm σ ℤ (n + 1)
      = ∑ i ∈ Finset.range (n + 1), MvPolynomial.psum σ ℤ (i + 1) * MvPolynomial.hsymm σ ℤ (n - i) := by
  apply MvPolynomial.ext
  intro d
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ), MvPolynomial.coeff_C_mul, p495_coeff_hsymm,
    MvPolynomial.coeff_sum]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      MvPolynomial.coeff d (MvPolynomial.psum σ ℤ (i + 1) * MvPolynomial.hsymm σ ℤ (n - i))
        = ∑ a, (if (∑ b, d b) = n + 1 then (if i + 1 ≤ d a then (1 : ℤ) else 0) else 0) := by
    intro i hi
    rw [MvPolynomial.psum, Finset.sum_mul, MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact p495_term d n i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) a
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  by_cases h4 : (∑ b, d b) = n + 1
  · simp only [if_pos h4, p495_count]
    rw [mul_one, ← Nat.cast_sum, ← h4]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    have h6 : d a ≤ ∑ b, d b := Finset.single_le_sum (fun b _ => Nat.zero_le (d b)) (Finset.mem_univ a)
    omega
  · simp only [if_neg h4, Finset.sum_const_zero, mul_zero]

theorem p495_scaled {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) :
    ((n + 1).factorial : MvPolynomial σ ℤ) * MvPolynomial.hsymm σ ℤ (n + 1)
      = ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℕ) : MvPolynomial σ ℤ) *
        ((i.factorial : MvPolynomial σ ℤ) * MvPolynomial.psum σ ℤ (i + 1)) *
        (((n - i).factorial : MvPolynomial σ ℤ) * MvPolynomial.hsymm σ ℤ (n - i)) := by
  have h1 : ((n + 1).factorial : MvPolynomial σ ℤ) * MvPolynomial.hsymm σ ℤ (n + 1)
      = (n.factorial : MvPolynomial σ ℤ) * (((n + 1 : ℕ) : MvPolynomial σ ℤ) * MvPolynomial.hsymm σ ℤ (n + 1)) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    ring
  rw [h1, p495_newton, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h2 : n.choose i * i.factorial * (n - i).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [← h2, Nat.cast_mul, Nat.cast_mul]
  ring

theorem p495_H_mem {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) :
    (n.factorial : MvPolynomial σ ℤ) * MvPolynomial.hsymm σ ℤ n ∈ Subring.closure
      (Set.range fun n : ℕ => (n.factorial : MvPolynomial σ ℤ) * MvPolynomial.psum σ ℤ (n + 1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [MvPolynomial.hsymm_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
      exact Subring.one_mem _
    | succ n =>
      rw [p495_scaled]
      apply Subring.sum_mem
      intro i hi
      have hi2 : i < n + 1 := Finset.mem_range.mp hi
      apply Subring.mul_mem
      · apply Subring.mul_mem
        · exact natCast_mem _ _
        · exact Subring.subset_closure ⟨i, rfl⟩
      · exact ih (n - i) (by omega)

theorem p495_q_mem {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) :
    (n.factorial : MvPolynomial σ ℤ) * MvPolynomial.psum σ ℤ (n + 1) ∈ Subring.closure
      (Set.range fun n : ℕ => ((n + 1).factorial : MvPolynomial σ ℤ) * MvPolynomial.hsymm σ ℤ (n + 1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := p495_scaled (σ := σ) n
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, Nat.factorial_zero, MvPolynomial.hsymm_zero] at h
    have h2 : (n.factorial : MvPolynomial σ ℤ) * MvPolynomial.psum σ ℤ (n + 1)
        = ((n + 1).factorial : MvPolynomial σ ℤ) * MvPolynomial.hsymm σ ℤ (n + 1)
          - ∑ i ∈ Finset.range n, ((n.choose i : ℕ) : MvPolynomial σ ℤ) *
            ((i.factorial : MvPolynomial σ ℤ) * MvPolynomial.psum σ ℤ (i + 1)) *
            (((n - i).factorial : MvPolynomial σ ℤ) * MvPolynomial.hsymm σ ℤ (n - i)) := by
      rw [h, Nat.cast_one]
      ring
    rw [h2]
    apply Subring.sub_mem
    · exact Subring.subset_closure ⟨n, rfl⟩
    · apply Subring.sum_mem
      intro i hi
      have hi2 : i < n := Finset.mem_range.mp hi
      apply Subring.mul_mem
      · apply Subring.mul_mem
        · exact natCast_mem _ _
        · exact ih i hi2
      · obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
        rw [hk]
        exact Subring.subset_closure ⟨k, rfl⟩

end Mo416421Corrected

open OMA.S_mo_416421 Mo416421Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_416421.main := by
  refine ⟨?_, ?_⟩
  · intro x y
    unfold h₁ h₂ h₃ p₁ p₂ p₃
    refine ⟨rfl, ?_, ?_⟩
    · ring
    · ring
  · intro σ _ _
    apply le_antisymm
    · apply (Subring.closure_le).mpr
      rintro _ ⟨n, rfl⟩
      exact p495_q_mem n
    · apply (Subring.closure_le).mpr
      rintro _ ⟨n, rfl⟩
      exact p495_H_mem (n + 1)
