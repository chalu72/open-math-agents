import OMAStatements.S_oeis_a030229

import Mathlib

/-!
# OEIS A030229: the first column of the inverse divisibility matrix is the Moebius function, so it is 1 on A030229

The matrix with entries mu(i/j) for j dividing i is a right inverse of the truncated divisibility matrix, by the
identity sum_{d | m} mu(d) = [m = 1].
-/

namespace A030229Corrected
open OMA.S_oeis_a030229

def mobW (N : ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  fun i j => if ((j : ℕ) + 1) ∣ ((i : ℕ) + 1) then
    ((ArithmeticFunction.moebius (((i : ℕ) + 1) / ((j : ℕ) + 1)) : ℤ) : ℚ) else 0

theorem mob_sum_divisors (m : ℕ) :
    ∑ e ∈ m.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℚ) = if m = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← Int.cast_sum, h]
  split_ifs <;> simp

theorem mob_sum_mult (b m : ℕ) (hb : 0 < b) :
    ∑ d ∈ (b*m).divisors, (if b ∣ d then ((ArithmeticFunction.moebius (d / b) : ℤ) : ℚ) else 0)
      = ∑ e ∈ m.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℚ) := by
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun d => d / b) (fun e => b * e)
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨h1, h2⟩, ⟨t, rfl⟩⟩ := hd
    rw [Nat.mul_div_cancel_left t hb]
    refine ⟨Nat.dvd_of_mul_dvd_mul_left hb h1, ?_⟩
    rintro rfl
    simp at h2
  · intro e he
    simp only [Finset.mem_filter, Nat.mem_divisors] at he ⊢
    refine ⟨⟨Nat.mul_dvd_mul_left b he.1, ?_⟩, Dvd.intro e rfl⟩
    have := he.2
    positivity
  · intro d hd
    simp only [Finset.mem_filter] at hd
    obtain ⟨t, rfl⟩ := hd.2
    rw [Nat.mul_div_cancel_left t hb]
  · intro e _
    exact Nat.mul_div_cancel_left e hb
  · intro d _
    rfl

theorem mob_entry (N : ℕ) (i j : Fin N) :
    (M N * mobW N) i j = (1 : Matrix (Fin N) (Fin N) ℚ) i j := by
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [M, mobW]
  have hi := i.isLt
  set n := (i:ℕ) + 1 with hn
  set b := (j:ℕ) + 1 with hb
  have hn0 : 0 < n := by omega
  have hb0 : 0 < b := by omega
  let H : ℕ → ℚ := fun d => if b ∣ d then ((ArithmeticFunction.moebius (d / b) : ℤ) : ℚ) else 0
  let G : ℕ → ℚ := fun d => if d ∣ n then H d else 0
  have s1 : ∑ x : Fin N, (if (x:ℕ) + 1 ∣ n then (1:ℚ) else 0) *
      (if b ∣ (x:ℕ) + 1 then ((ArithmeticFunction.moebius (((x:ℕ) + 1) / b) : ℤ) : ℚ) else 0)
      = ∑ k ∈ Finset.range N, G (k+1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => G (k+1)) N]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [G, H]
    split_ifs <;> simp
  have s2 : ∑ k ∈ Finset.range N, G (k+1) = ∑ d ∈ Finset.range (N+1), G d := by
    rw [Finset.sum_range_succ' G N]
    have : G 0 = 0 := by
      simp only [G]
      rw [if_neg]
      intro h
      rw [Nat.zero_dvd] at h
      omega
    rw [this, add_zero]
  have s3 : ∑ d ∈ Finset.range (N+1), G d = ∑ d ∈ n.divisors, H d := by
    simp only [G]
    rw [← Finset.sum_filter]
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h⟩
      exact ⟨h, by omega⟩
    · rintro ⟨h, _⟩
      exact ⟨by have := Nat.le_of_dvd hn0 h; omega, h⟩
  rw [s1, s2, s3]
  by_cases hbn : b ∣ n
  · obtain ⟨m, hm⟩ := hbn
    simp only [H]
    rw [hm, mob_sum_mult b m hb0, mob_sum_divisors]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos]
      have : n = b := by rw [hn, hb, hij]
      rw [this] at hm
      have := Nat.eq_of_mul_eq_mul_left hb0 (hm.symm.trans (Nat.mul_one b).symm)
      exact this
    · rw [if_neg hij, if_neg]
      intro hm1
      apply hij
      apply Fin.ext
      rw [hm1, Nat.mul_one] at hm
      omega
  · rw [if_neg]
    · apply Finset.sum_eq_zero
      intro d hd
      simp only [H]
      rw [if_neg]
      intro hbd
      exact hbn (hbd.trans (Nat.mem_divisors.1 hd).1)
    · intro hij
      apply hbn
      rw [hn, hb, hij]

end A030229Corrected

open OMA.S_oeis_a030229 A030229Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a030229.main := by
  intro N a ha hN
  have hinv : (M N)⁻¹ = mobW N := Matrix.inv_eq_right_inv (Matrix.ext (mob_entry N))
  rw [hinv]
  obtain ⟨h0, hsq, hev⟩ := ha
  simp only [mobW]
  have e : a - 1 + 1 = a := by omega
  rw [if_pos (by simp), e, Nat.div_one, ArithmeticFunction.moebius_apply_of_squarefree hsq]
  have hc : ArithmeticFunction.cardFactors a = a.primeFactors.card := by
    rw [← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree (by omega)).2 hsq,
      ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset, Nat.toFinset_factors]
  rw [hc, hev.neg_one_pow]
  simp
