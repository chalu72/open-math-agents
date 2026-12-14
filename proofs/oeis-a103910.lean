import OMAStatements.S_oeis_a103910

import Mathlib

/-!
# OEIS A103910: the inverse Fibonomial triangle - row sums and the column relation with T(k+1, 1)

With F(m) the product of the first m Fibonacci numbers, the Fibonomial triangle is a diagonal conjugate of the
Toeplitz matrix with entries 1/F(i-j), so its inverse has entries F(i) e(i-j) / F(j), where e are the coefficients of
the reciprocal of the power series sum x^m / F(m).
-/

namespace A103910Corrected
open OMA.S_oeis_a103910

noncomputable def fibF (m : ℕ) : ℚ := ∏ t ∈ Finset.range m, (Nat.fib (t+1) : ℚ)

theorem fibF_pos (m : ℕ) : 0 < fibF m := by
  unfold fibF
  apply Finset.prod_pos
  intro t _
  exact_mod_cast Nat.fib_pos.2 (Nat.succ_pos t)

theorem fibF_ne (m : ℕ) : fibF m ≠ 0 := (fibF_pos m).ne'

theorem fibF_zero : fibF 0 = 1 := by simp [fibF]

theorem fibF_split (n k : ℕ) (h : k ≤ n) :
    fibF n = fibF (n - k) * ∏ t ∈ Finset.range k, (Nat.fib (n - t) : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih (by omega), Finset.prod_range_succ]
    have hF : fibF (n - (k+1) + 1) = fibF (n - (k+1)) * (Nat.fib (n - (k+1) + 1) : ℚ) := by
      unfold fibF
      rw [Finset.prod_range_succ]
    have e : n - (k+1) + 1 = n - k := by omega
    rw [e] at hF
    rw [hF]
    ring

theorem fibonomial_eq (n k : ℕ) (h : k ≤ n) :
    fibonomial n k = fibF n / (fibF k * fibF (n - k)) := by
  unfold fibonomial
  rw [if_pos h, fibF_split n k h]
  have h1 : (∏ i ∈ Finset.range k, (Nat.fib (i + 1) : ℚ)) = fibF k := rfl
  rw [h1]
  have := fibF_ne k
  have := fibF_ne (n - k)
  field_simp

noncomputable def fibE : PowerSeries ℚ := PowerSeries.mk (fun m => (fibF m)⁻¹)

noncomputable def fibe (m : ℕ) : ℚ := PowerSeries.coeff m fibE⁻¹

theorem fibe_conv (m : ℕ) :
    ∑ t ∈ Finset.range (m+1), fibe t * (fibF (m - t))⁻¹ = if m = 0 then 1 else 0 := by
  have h0 : PowerSeries.constantCoeff fibE ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, fibE, PowerSeries.coeff_mk, fibF_zero]
    norm_num
  have h := congrArg (PowerSeries.coeff m) (PowerSeries.inv_mul_cancel fibE h0)
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a fibE⁻¹ * PowerSeries.coeff b fibE),
    PowerSeries.coeff_one] at h
  simpa only [fibe, fibE, PowerSeries.coeff_mk] using h

noncomputable def fibU (i j : ℕ) : ℚ := if j ≤ i then fibF i * fibe (i - j) / fibF j else 0

noncomputable def fibUm (N : ℕ) : Matrix (Fin N) (Fin N) ℚ := fun i j => fibU i.val j.val

theorem fib_entry_sum (i j N : ℕ) (hi : i < N) :
    ∑ k ∈ Finset.range N, fibonomial i k * fibU k j = if i = j then 1 else 0 := by
  rw [← Finset.sum_subset (s₁ := Finset.Ico j (i+1))]
  · rw [Finset.sum_Ico_eq_sum_range]
    by_cases hji : j ≤ i
    · obtain ⟨m, rfl⟩ : ∃ m, i = j + m := ⟨i - j, by omega⟩
      rw [show j + m + 1 - j = m + 1 by omega]
      have hs : ∀ t ∈ Finset.range (m+1), fibonomial (j+m) (j+t) * fibU (j+t) j
          = fibF (j+m) / fibF j * (fibe t * (fibF (m-t))⁻¹) := by
        intro t ht
        rw [Finset.mem_range] at ht
        rw [fibonomial_eq _ _ (by omega), fibU, if_pos (by omega),
          show j + m - (j+t) = m - t by omega, show j + t - j = t by omega]
        have := fibF_ne (j+t)
        have := fibF_ne j
        have := fibF_ne (m-t)
        field_simp
      rw [Finset.sum_congr rfl hs, ← Finset.mul_sum, fibe_conv]
      by_cases hm : m = 0
      · subst hm
        simp [fibF_ne]
      · rw [if_neg hm, if_neg (by omega), mul_zero]
    · rw [show i + 1 - j = 0 by omega, Finset.sum_range_zero, if_neg (by omega)]
  · intro x hx
    simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
    omega
  · intro x _ hx
    simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hx
    rcases hx with hx | hx
    · rw [fibU, if_neg (by omega), mul_zero]
    · rw [fibonomial, if_neg (by omega), zero_mul]

theorem fib_inv (N : ℕ) : (fibMatrix N)⁻¹ = fibUm N := by
  apply Matrix.inv_eq_right_inv
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [fibMatrix, fibUm]
  rw [Fin.sum_univ_eq_sum_range (fun k => fibonomial (i:ℕ) k * fibU k (j:ℕ)) N,
    fib_entry_sum _ _ N i.isLt]
  simp only [Fin.val_inj]

theorem fibT_eq (n k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ n) : T n k = fibU (n-1) (k-1) := by
  unfold T
  rw [dif_pos ⟨h1, h2⟩, fib_inv]
  rfl

theorem fib_row (i : ℕ) (hi : 1 ≤ i) : ∑ j ∈ Finset.range (i+1), fibU i j = 0 := by
  have hs : ∀ j ∈ Finset.range (i+1),
      fibU i j = fibF i * (fibe (i - j) * (fibF (i - (i - j)))⁻¹) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [fibU, if_pos (by omega), show i - (i-j) = j by omega]
    ring
  rw [Finset.sum_congr rfl hs, ← Finset.mul_sum]
  have hr := Finset.sum_range_reflect (fun t => fibe t * (fibF (i - t))⁻¹) (i+1)
  simp only [Nat.add_sub_cancel] at hr
  rw [hr, fibe_conv, if_neg (by omega), mul_zero]

end A103910Corrected

open OMA.S_oeis_a103910 A103910Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a103910.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    rw [Finset.sum_congr rfl (fun k hk =>
      fibT_eq n k (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2)]
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    have hI : Finset.Icc 1 (i+1) = Finset.Ico 1 (i+2) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hI, Finset.sum_Ico_eq_sum_range, show i + 2 - 1 = i + 1 by omega]
    simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
    exact fib_row i (by omega)
  · intro n k hn hk
    rw [fibT_eq (n+k) n (by omega) (by omega), fibT_eq (k+1) 1 le_rfl (by omega),
      fibonomial_eq _ _ (by omega), fibU, fibU, if_pos (by omega), if_pos (by omega),
      show n + k - 1 - (n - 1) = k by omega, show k + 1 - 1 = k by omega,
      show n + k - 1 - k = n - 1 by omega, Nat.sub_self, Nat.sub_zero, fibF_zero]
    have := fibF_ne k
    have := fibF_ne (n - 1)
    field_simp
