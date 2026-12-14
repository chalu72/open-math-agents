import OMAStatements.S_oeis_a191997

import Mathlib

/-!
# OEIS A191997: the partial products 2 ∏_{j=2..n} (1 - 1/(p(j) - 1)²) converge to 2 ∏_{p>2} (1 - 1/(p - 1)²)

The primes are enumerated by Nat.nth; the k-th prime is at least k + 2, so the factors differ from 1 by at most
1/(k+1)², the infinite product converges and is the limit of its partial products.
-/

namespace A191997Corrected
open OMA.S_oeis_a191997

noncomputable def p76f (p : Nat.Primes) : ℝ :=
  if (p : ℕ) = 2 then 1 else 1 - (1 / (((p : ℕ) : ℝ) - 1)) ^ 2

theorem p76_tpc : twinPrimeConstant = 2 * ∏' p : Nat.Primes, p76f p := rfl

noncomputable def p76e : ℕ ≃ Nat.Primes :=
  Equiv.ofBijective
    (fun n => ⟨Nat.nth Nat.Prime n, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n⟩)
    ⟨fun _ _ h => Nat.nth_injective Nat.infinite_setOfPred_prime (congrArg Subtype.val h),
     fun p => ⟨Nat.count Nat.Prime p, Subtype.ext (Nat.nth_count p.2)⟩⟩

noncomputable def p76F (k : ℕ) : ℝ :=
  if Nat.nth Nat.Prime k = 2 then 1 else 1 - (1 / ((Nat.nth Nat.Prime k : ℝ) - 1)) ^ 2

theorem p76_comp : p76f ∘ p76e = p76F := rfl

theorem p76_bound (k : ℕ) : ‖p76F k - 1‖ ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
  have hk := Nat.add_two_le_nth_prime k
  have hk' : (k : ℝ) + 2 ≤ (Nat.nth Nat.Prime k : ℝ) := by exact_mod_cast hk
  unfold p76F
  split_ifs with h
  · rw [sub_self, norm_zero]; positivity
  · have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 : (k : ℝ) + 1 ≤ (Nat.nth Nat.Prime k : ℝ) - 1 := by linarith
    rw [Real.norm_eq_abs, show (1 : ℝ) - (1 / ((Nat.nth Nat.Prime k : ℝ) - 1)) ^ 2 - 1 =
      -(1 / ((Nat.nth Nat.Prime k : ℝ) - 1)) ^ 2 by ring, abs_neg, abs_of_nonneg (sq_nonneg _),
      div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h1.le h2 2)

theorem p76_summ : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  exact_mod_cast h

theorem p76_mult : Multipliable p76f := by
  rw [← p76e.multipliable_iff, p76_comp]
  have hs : Summable (fun k => p76F k - 1) := p76_summ.of_norm_bounded p76_bound
  have hm := Real.multipliable_one_add_of_summable hs
  refine hm.congr (fun k => ?_)
  ring

theorem p76_prod (n : ℕ) :
    ∏ j ∈ Finset.Icc 2 n, (1 - (1 / ((prime j : ℝ) - 1)) ^ 2) =
      ∏ k ∈ Finset.range n, p76F k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp [p76F, Nat.nth_prime_zero_eq_two]
    · rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]
      congr 1
      have hne : Nat.nth Nat.Prime n ≠ 2 := by
        have := Nat.add_two_le_nth_prime n
        omega
      rw [p76F, if_neg hne, prime, Nat.add_sub_cancel]

end A191997Corrected

open OMA.S_oeis_a191997 A191997Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a191997.main := by
  have h := ((p76e.hasProd_iff).mpr p76_mult.hasProd).tendsto_prod_nat
  rw [p76_comp] at h
  rw [p76_tpc]
  have h2 := h.const_mul 2
  refine h2.congr (fun n => ?_)
  rw [partialProduct, p76_prod]
