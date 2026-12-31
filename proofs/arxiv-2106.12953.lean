import OMAStatements.S_arxiv_2106_12953

import Mathlib

/-!
# arxiv-2106.12953: the corrected U_1 is nonzero at every odd root of unity

Let n = 2h+1. For j < h the factor 1 + q^(4j+2) is a unit of the ring of algebraic integers; for j = h it equals 2.
So the sum is A + c·(q;q²)_h·U/2 with A, U algebraic integers and c a unit. Multiplying by the complementary product
gives ∏_{m=1}^{n−1}(1 − q^m) = n; if the sum vanished, n/2 would be an algebraic integer, impossible for odd n.
-/

namespace Arxiv210612953Corrected
open OMA.S_arxiv_2106_12953

noncomputable def p581_poch (a q : ℂ) (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, (1 - a * q ^ j)

theorem p581_half (h : ℕ) (a : ℂ) (ha : IsIntegral ℤ a) (e : 2 * (h : ℂ) + 1 = 2 * a) : False := by
  have h1 : a = algebraMap ℚ ℂ ((2 * (h : ℚ) + 1) / 2) := by
    rw [eq_ratCast]
    push_cast
    rw [e]
    ring
  rw [h1, isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective] at ha
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp ha
  rw [eq_intCast] at hy
  have h2 : (2 * y : ℚ) = 2 * (h : ℚ) + 1 := by
    rw [hy]
    ring
  have h3 : 2 * y = 2 * (h : ℤ) + 1 := by exact_mod_cast h2
  omega

theorem p581_inv (h : ℕ) (y : ℂ) (hy : y ^ (2 * h + 1) = 1) (hy1 : y ≠ 1) :
    (1 + y) * ∑ i ∈ Finset.range (h + 1), (y ^ 2) ^ i = 1 := by
  have h1 : (1 - y ^ 2) * ∑ i ∈ Finset.range (h + 1), (y ^ 2) ^ i = 1 - (y ^ 2) ^ (h + 1) :=
    mul_neg_geom_sum _ _
  have h2 : (y ^ 2) ^ (h + 1) = y := by
    rw [← pow_mul, show 2 * (h + 1) = (2 * h + 1) + 1 by ring, pow_succ, hy, one_mul]
  have h3 : (1 - y) ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  apply mul_left_cancel₀ h3
  rw [h2] at h1
  linear_combination h1

theorem p581_split (f : ℕ → ℂ) (h : ℕ) :
    ∏ k ∈ Finset.range (2 * h), f k =
      (∏ j ∈ Finset.range h, f (2 * j)) * ∏ j ∈ Finset.range h, f (2 * j + 1) := by
  induction h with
  | zero =>
    rw [Nat.mul_zero, Finset.prod_range_zero, Finset.prod_range_zero, Finset.prod_range_zero, one_mul]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    simp only [Finset.prod_range_succ, ih]
    ring

theorem p581_ne (h j : ℕ) (hj : j < h) (q : ℂ) (hq : IsPrimitiveRoot q (2 * h + 1)) :
    q ^ 2 * (q ^ 4) ^ j ≠ 1 := by
  intro e
  have e2 : q ^ (4 * j + 2) = 1 := by
    rw [← e]
    ring
  obtain ⟨m, hm⟩ := (hq.pow_eq_one_iff_dvd _).mp e2
  rcases Nat.lt_or_ge m 2 with h2 | h2
  · interval_cases m <;> omega
  · have h3 := Nat.mul_le_mul_left (2 * h + 1) h2
    rw [← hm] at h3
    omega

theorem p581_pow1 (h j : ℕ) (q : ℂ) (hq : IsPrimitiveRoot q (2 * h + 1)) :
    (q ^ 2 * (q ^ 4) ^ j) ^ (2 * h + 1) = 1 := by
  have e : (q ^ 2 * (q ^ 4) ^ j) ^ (2 * h + 1) = (q ^ (2 * h + 1)) ^ (4 * j + 2) := by ring
  rw [e, hq.pow_eq_one, one_pow]

noncomputable def p581_U (h : ℕ) (q : ℂ) (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, ∑ i ∈ Finset.range (h + 1), ((q ^ 2 * (q ^ 4) ^ j) ^ 2) ^ i

theorem p581_DU (h : ℕ) (q : ℂ) (hq : IsPrimitiveRoot q (2 * h + 1)) (k : ℕ) (hk : k ≤ h) :
    p581_poch (-(q ^ 2)) (q ^ 4) k * p581_U h q k = 1 := by
  unfold p581_poch p581_U
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j hj
  have hj' : j < h := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
  have e := p581_inv h (q ^ 2 * (q ^ 4) ^ j) (p581_pow1 h j q hq) (p581_ne h j hj' q hq)
  linear_combination e

theorem p581_core (h : ℕ) (q : ℂ) (hq : IsPrimitiveRoot q (2 * h + 1)) (c : ℕ → ℂ)
    (hc : ∀ k, IsIntegral ℤ (c k)) (c' : ℂ) (hc' : IsIntegral ℤ c') (hcc : c h * c' = 1) :
    ∑ k ∈ Finset.range (h + 1), c k * p581_poch q (q ^ 2) k / p581_poch (-(q ^ 2)) (q ^ 4) (k + 1) ≠ 0 := by
  have hqi : IsIntegral ℤ q := hq.isIntegral (Nat.succ_pos _)
  have hP : ∀ k, IsIntegral ℤ (p581_poch q (q ^ 2) k) := fun k =>
    IsIntegral.prod _ (fun j _ => isIntegral_one.sub (hqi.mul ((hqi.pow 2).pow j)))
  have hD : ∀ k, IsIntegral ℤ (p581_poch (-(q ^ 2)) (q ^ 4) k) := fun k =>
    IsIntegral.prod _ (fun j _ => isIntegral_one.sub ((hqi.pow 2).neg.mul ((hqi.pow 4).pow j)))
  have hUi : ∀ k, IsIntegral ℤ (p581_U h q k) := fun k =>
    IsIntegral.prod _ (fun j _ => IsIntegral.sum _
      (fun i _ => ((((hqi.pow 2).mul ((hqi.pow 4).pow j)).pow 2).pow i)))
  have hDU := p581_DU h q hq
  intro hS
  rw [Finset.sum_range_succ] at hS
  have hA : IsIntegral ℤ (∑ k ∈ Finset.range h, c k * p581_poch q (q ^ 2) k * p581_U h q (k + 1)) :=
    IsIntegral.sum _ (fun k _ => ((hc k).mul (hP k)).mul (hUi (k + 1)))
  have e1 : ∑ k ∈ Finset.range h, c k * p581_poch q (q ^ 2) k / p581_poch (-(q ^ 2)) (q ^ 4) (k + 1)
      = ∑ k ∈ Finset.range h, c k * p581_poch q (q ^ 2) k * p581_U h q (k + 1) := by
    apply Finset.sum_congr rfl
    intro k hk
    have e := hDU (k + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
    have hne : p581_poch (-(q ^ 2)) (q ^ 4) (k + 1) ≠ 0 := left_ne_zero_of_mul_eq_one e
    rw [div_eq_iff hne]
    linear_combination (-(c k * p581_poch q (q ^ 2) k)) * e
  have e2 : p581_poch (-(q ^ 2)) (q ^ 4) (h + 1) = p581_poch (-(q ^ 2)) (q ^ 4) h * 2 := by
    have e3 : q ^ 2 * (q ^ 4) ^ h = 1 := by
      have e0 : q ^ 2 * (q ^ 4) ^ h = (q ^ (2 * h + 1)) ^ 2 := by ring
      rw [e0, hq.pow_eq_one, one_pow]
    unfold p581_poch
    rw [Finset.prod_range_succ, neg_mul, e3]
    ring
  have hh := hDU h le_rfl
  have hD0 : p581_poch (-(q ^ 2)) (q ^ 4) h ≠ 0 := left_ne_zero_of_mul_eq_one hh
  have e4 : c h * p581_poch q (q ^ 2) h / p581_poch (-(q ^ 2)) (q ^ 4) (h + 1)
      = c h * p581_poch q (q ^ 2) h * p581_U h q h / 2 := by
    rw [e2, div_eq_div_iff (mul_ne_zero hD0 two_ne_zero) two_ne_zero]
    linear_combination (-2 * (c h * p581_poch q (q ^ 2) h)) * hh
  rw [e1, e4] at hS
  generalize (∑ k ∈ Finset.range h, c k * p581_poch q (q ^ 2) k * p581_U h q (k + 1)) = A at hA hS
  have eS : c h * p581_poch q (q ^ 2) h * p581_U h q h + 2 * A = 0 := by linear_combination 2 * hS
  have e6 := hq.prod_one_sub_pow_eq_order
  have e5 : (∏ j ∈ Finset.range h, (1 - q ^ (2 * j + 1))) *
      ∏ j ∈ Finset.range h, (1 - q ^ (2 * j + 1 + 1)) = ((2 * h : ℕ) : ℂ) + 1 :=
    (p581_split (fun k => 1 - q ^ (k + 1)) h).symm.trans e6
  have e7 : p581_poch q (q ^ 2) h = ∏ j ∈ Finset.range h, (1 - q ^ (2 * j + 1)) := by
    unfold p581_poch
    apply Finset.prod_congr rfl
    intro j _
    ring
  rw [← e7] at e5
  push_cast at e5
  have hQ : IsIntegral ℤ (∏ j ∈ Finset.range h, (1 - q ^ (2 * j + 1 + 1))) :=
    IsIntegral.prod _ (fun j _ => isIntegral_one.sub (hqi.pow _))
  generalize (∏ j ∈ Finset.range h, (1 - q ^ (2 * j + 1 + 1))) = Q at hQ e5
  refine p581_half h (-(c' * A * p581_poch (-(q ^ 2)) (q ^ 4) h * Q)) ?_ ?_
  · exact (((hc'.mul hA).mul (hD h)).mul hQ).neg
  · linear_combination (-1 : ℂ) * e5 + c' * p581_poch (-(q ^ 2)) (q ^ 4) h * Q * eS
      - p581_poch q (q ^ 2) h * Q * p581_poch (-(q ^ 2)) (q ^ 4) h * p581_U h q h * hcc
      - p581_poch q (q ^ 2) h * Q * hh

theorem p581_main : ∀ n : ℕ, Odd n → ∀ q : ℂ, IsPrimitiveRoot q n →
    ∀ z ∈ [∑ k ∈ Finset.range ((n + 1) / 2),
        (-q) ^ ((k + 1) ^ 2) * p581_poch q (q ^ 2) k / p581_poch (-(q ^ 2)) (q ^ 4) (k + 1),
      -∑ k ∈ Finset.range ((n + 1) / 2),
        q ^ (2*k + 1) * p581_poch q (q ^ 2) k / p581_poch (-(q ^ 2)) (q ^ 4) (k + 1)], z ≠ 0 := by
  intro n hn q hq z hz
  obtain ⟨h, rfl⟩ := hn
  have hqi : IsIntegral ℤ q := hq.isIntegral (Nat.succ_pos _)
  have hr : (2 * h + 1 + 1) / 2 = h + 1 := by omega
  simp only [hr, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl
  · have key : ∀ x : ℂ, x * x ^ (4 * h + 1) = (x ^ 2) ^ (2 * h + 1) := fun x => by ring
    have e : (-q) * (-q) ^ (4 * h + 1) = 1 := by
      rw [key, neg_sq, ← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow]
    refine p581_core h q hq (fun k => (-q) ^ ((k + 1) ^ 2)) (fun k => hqi.neg.pow _)
      (((-q) ^ (4 * h + 1)) ^ ((h + 1) ^ 2)) ((hqi.neg.pow _).pow _) ?_
    rw [← mul_pow, e, one_pow]
  · exact neg_ne_zero.mpr (p581_core h q hq (fun k => q ^ (2 * k + 1)) (fun k => hqi.pow _) 1
      isIntegral_one (by rw [mul_one]; exact hq.pow_eq_one))

end Arxiv210612953Corrected

open OMA.S_arxiv_2106_12953 Arxiv210612953Corrected in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_12953.main := by
  exact p581_main
