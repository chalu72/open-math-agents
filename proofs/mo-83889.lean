import OMAStatements.S_mo_83889

import Mathlib

/-!
# MathOverflow 83889: the generating function of the Laguerre polynomials, `∑ L_n(x) z^n = (1 - z)⁻¹ exp(-x z / (1 - z))`

Double series over (k, m) with n = k + m: the sum over m is the negative binomial series, the sum over k is the
exponential series; absolute summability allows regrouping along the antidiagonals.
-/

namespace MO83889Corrected
open OMA.S_mo_83889

noncomputable def lagG (a r : ℝ) (p : ℕ × ℕ) : ℝ :=
  ((p.2 + p.1).choose p.1 : ℝ) * r ^ p.2 * ((a * r) ^ p.1 / (p.1.factorial : ℝ))

theorem lagG_fiber (a r : ℝ) (hr : |r| < 1) (k : ℕ) :
    HasSum (fun m => lagG a r (k, m))
      ((a * r) ^ k / (k.factorial : ℝ) * (1 / (1 - r) ^ (k + 1))) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) k
    (by rwa [Real.norm_eq_abs])).mul_right ((a * r) ^ k / (k.factorial : ℝ))
  rw [mul_comm]
  exact h

theorem lagG_outer (a r : ℝ) (hr : |r| < 1) :
    HasSum (fun k => (a * r) ^ k / (k.factorial : ℝ) * (1 / (1 - r) ^ (k + 1)))
      ((1 - r)⁻¹ * Real.exp (a * r / (1 - r))) := by
  have hne : (1 - r) ≠ 0 := by
    have := (abs_lt.mp hr).2
    intro h
    linarith
  have h := (NormedSpace.expSeries_div_hasSum_exp (a * r / (1 - r))).mul_left (1 - r)⁻¹
  rw [← Real.exp_eq_exp_ℝ] at h
  have e : (fun k : ℕ => (a * r) ^ k / (k.factorial : ℝ) * (1 / (1 - r) ^ (k + 1))) =
      (fun k : ℕ => (1 - r)⁻¹ * ((a * r / (1 - r)) ^ k / (k.factorial : ℝ))) := by
    funext k
    rw [div_pow, pow_succ]
    field_simp
  rw [e]
  exact h

theorem lagG_hasSum (a r : ℝ) (hr : |r| < 1) :
    HasSum (lagG a r) ((1 - r)⁻¹ * Real.exp (a * r / (1 - r))) := by
  have hr' : |(|r|)| < 1 := by rwa [abs_abs]
  have habs : ∀ p, |lagG a r p| = lagG |a| |r| p := by
    intro p
    simp only [lagG, abs_mul, abs_div, abs_pow, Nat.abs_cast]
  have hsabs : Summable (fun p => |lagG a r p|) := by
    simp only [habs]
    refine (summable_prod_of_nonneg ?_).mpr ⟨fun k => (lagG_fiber _ _ hr' k).summable, ?_⟩
    · intro p
      simp only [Pi.zero_apply, lagG]
      positivity
    · simp only [fun k => (lagG_fiber |a| |r| hr' k).tsum_eq]
      exact (lagG_outer _ _ hr').summable
  have hs : Summable (lagG a r) := Summable.of_abs hsabs
  have h2 := hs.hasSum.prod_fiberwise (fun k => lagG_fiber a r hr k)
  rw [(lagG_outer a r hr).unique h2]
  exact hs.hasSum

theorem lagG_anti (x z : ℝ) (n : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, lagG (-x) z p = L n x * z ^ n := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, L, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have e1 : n - k + k = n := Nat.sub_add_cancel hk'
  simp only [lagG, e1]
  rw [← e1, pow_add, e1]
  rw [mul_pow, neg_pow]
  ring

end MO83889Corrected

open OMA.S_mo_83889 MO83889Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_83889.main := by
  intro x z hz
  have h := lagG_hasSum (-x) z hz
  have h1 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr h
  have h2 := h1.sigma (fun n => hasSum_fintype _)
  rw [neg_mul] at h2
  convert h2 using 1
  funext n
  rw [← lagG_anti x z n, ← Finset.sum_coe_sort]
  rfl
