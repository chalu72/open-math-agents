import OMAStatements.S_oeis_a286179

import Mathlib

/-!
# OEIS A286179: floor(a(n)/A286178(n)) = n - 1

The sum has n terms x(i)/x(i+1) with 1 <= x(i) < x(i+1) <= 2, so it lies in [n - 1, n).
-/

namespace A286179Corrected
open OMA.S_oeis_a286179

/-- w(m) = C(2m,m) / 4^m. -/
def p22w (m : ℕ) : ℚ := (Nat.centralBinom m : ℚ) / 4 ^ m

/-- u(m) = m w(m)^2. -/
def p22u (m : ℕ) : ℚ := (m : ℚ) * p22w m ^ 2

lemma p22_w_pos (m : ℕ) : 0 < p22w m := by
  unfold p22w
  have : (0 : ℚ) < (Nat.centralBinom m : ℚ) := by exact_mod_cast Nat.centralBinom_pos m
  positivity

lemma p22_w_succ (m : ℕ) : 2 * ((m : ℚ) + 1) * p22w (m + 1) = (2 * (m : ℚ) + 1) * p22w m := by
  have hq : ((m : ℚ) + 1) * (Nat.centralBinom (m + 1) : ℚ) = 2 * (2 * (m : ℚ) + 1) * (Nat.centralBinom m : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  unfold p22w
  rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  linear_combination (2 * ((4 : ℚ) ^ m)⁻¹ * (4 : ℚ)⁻¹) * hq

lemma p22_sum (m : ℕ) :
    ∑ k ∈ Finset.range m, ((2 * k).choose k : ℚ) / 4 ^ k = 2 * (m : ℚ) * p22w m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    change 2 * (k : ℚ) * p22w k + p22w k = 2 * ((k + 1 : ℕ) : ℚ) * p22w (k + 1)
    push_cast
    linarith [p22_w_succ k]

lemma p22_x_eq (n : ℕ) (hn : 1 ≤ n) : x n = 2 * (n : ℚ) * p22w (n ^ 2) := by
  have h0 : (n : ℚ) ≠ 0 := by
    have : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
    exact ne_of_gt this
  have h1 : (n : ℚ) * (1 / (n : ℚ)) = 1 := mul_one_div_cancel h0
  unfold x
  rw [p22_sum]
  push_cast
  linear_combination (2 * (n : ℚ) * p22w (n ^ 2)) * h1

lemma p22_x_pos (n : ℕ) (hn : 1 ≤ n) : 0 < x n := by
  rw [p22_x_eq n hn]
  have h0 : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have := p22_w_pos (n ^ 2)
  positivity

lemma p22_x_sq (n : ℕ) (hn : 1 ≤ n) : x n ^ 2 = 4 * p22u (n ^ 2) := by
  rw [p22_x_eq n hn]
  unfold p22u
  push_cast
  ring

lemma p22_u_lt (m : ℕ) : p22u m < p22u (m + 1) := by
  have h := p22_w_succ m
  have key : 4 * ((m : ℚ) + 1) * (p22u (m + 1) - p22u m) = p22w m ^ 2 := by
    unfold p22u
    push_cast
    linear_combination (2 * ((m : ℚ) + 1) * p22w (m + 1) + (2 * (m : ℚ) + 1) * p22w m) * h
  by_contra hc
  rw [not_lt] at hc
  have h1 : 4 * ((m : ℚ) + 1) * (p22u (m + 1) - p22u m) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have h2 : 0 < p22w m ^ 2 := by
    have := p22_w_pos m
    positivity
  linarith

lemma p22_u_mono : StrictMono p22u := strictMono_nat_of_lt_succ p22_u_lt

lemma p22_v_le (m : ℕ) : (2 * (m : ℚ) + 1) * p22w m ^ 2 ≤ 1 := by
  induction m with
  | zero => norm_num [p22w]
  | succ k ih =>
    have h := p22_w_succ k
    have key : 4 * ((k : ℚ) + 1) ^ 2 * ((2 * ((k : ℚ) + 1) + 1) * p22w (k + 1) ^ 2)
        = (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1) * ((2 * (k : ℚ) + 1) * p22w k ^ 2) := by
      linear_combination
        (2 * (k : ℚ) + 3) * (2 * ((k : ℚ) + 1) * p22w (k + 1) + (2 * (k : ℚ) + 1) * p22w k) * h
    have h1 : (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1) * ((2 * (k : ℚ) + 1) * p22w k ^ 2)
        ≤ (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1) * 1 :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    push_cast
    by_contra hc
    rw [not_le] at hc
    have h2 : 4 * ((k : ℚ) + 1) ^ 2 * 1
        < 4 * ((k : ℚ) + 1) ^ 2 * ((2 * ((k : ℚ) + 1) + 1) * p22w (k + 1) ^ 2) :=
      mul_lt_mul_of_pos_left hc (by positivity)
    nlinarith [h1, h2, key]

lemma p22_u_one : p22u 1 = 1 / 4 := by
  have : Nat.centralBinom 1 = 2 := by decide
  unfold p22u p22w
  rw [this]
  norm_num

lemma p22_x_ge_one (n : ℕ) (hn : 1 ≤ n) : 1 ≤ x n := by
  have hp := p22_x_pos n hn
  have hs := p22_x_sq n hn
  have hm : p22u 1 ≤ p22u (n ^ 2) := p22_u_mono.monotone (Nat.one_le_pow _ _ hn)
  rw [p22_u_one] at hm
  by_contra hc
  rw [not_le] at hc
  nlinarith

lemma p22_x_le_two (n : ℕ) (hn : 1 ≤ n) : x n ≤ 2 := by
  have hp := p22_x_pos n hn
  have hs := p22_x_sq n hn
  have hv := p22_v_le (n ^ 2)
  have hw : 0 < p22w (n ^ 2) ^ 2 := by
    have := p22_w_pos (n ^ 2)
    positivity
  have hu : p22u (n ^ 2) ≤ 1 := by
    unfold p22u
    have h0 : (0 : ℚ) ≤ ((n ^ 2 : ℕ) : ℚ) := Nat.cast_nonneg _
    nlinarith
  by_contra hc
  rw [not_le] at hc
  nlinarith

lemma p22_x_lt (n : ℕ) (hn : 1 ≤ n) : x n < x (n + 1) := by
  have hp := p22_x_pos n hn
  have hp1 := p22_x_pos (n + 1) (by omega)
  have hs := p22_x_sq n hn
  have hs1 := p22_x_sq (n + 1) (by omega)
  have hm : p22u (n ^ 2) < p22u ((n + 1) ^ 2) := p22_u_mono (Nat.pow_lt_pow_left (by omega) (by omega))
  by_contra hc
  rw [not_lt] at hc
  nlinarith [mul_nonneg (sub_nonneg.2 hc) (add_pos hp hp1).le]

lemma p22_x_one : x 1 = 1 := by
  have h := p22_x_eq 1 le_rfl
  have hu := p22_u_one
  unfold p22u at hu
  have hw := p22_w_pos 1
  rw [h]
  norm_num at hu ⊢
  nlinarith

lemma p22_frac (q r : ℚ) :
    ((q.num : ℚ) * (r.den : ℚ)) / ((r.num : ℚ) * (q.den : ℚ)) = q / r := by
  have hq := Rat.num_div_den q
  have hr := Rat.num_div_den r
  calc ((q.num : ℚ) * (r.den : ℚ)) / ((r.num : ℚ) * (q.den : ℚ))
      = ((q.num : ℚ) / (q.den : ℚ)) / ((r.num : ℚ) / (r.den : ℚ)) := by
        rw [div_div_div_eq, mul_comm ((q.den : ℚ))]
    _ = q / r := by rw [hq, hr]

lemma p22_S_eq (n : ℕ) : S n = ∑ i ∈ Finset.Icc 1 n, x i / x (i + 1) := by
  unfold S A285388 A285389
  exact Finset.sum_congr rfl (fun i _ => p22_frac (x i) (x (i + 1)))

lemma p22_S_lt (n : ℕ) (hn : 1 ≤ n) : S n < (n : ℚ) := by
  rw [p22_S_eq]
  have h : ∑ i ∈ Finset.Icc 1 n, x i / x (i + 1) < ∑ i ∈ Finset.Icc 1 n, (1 : ℚ) := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hn⟩⟩
    · intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
      exact (div_lt_one (p22_x_pos (i + 1) (by omega))).2 (p22_x_lt i hi1)
  simpa using h

lemma p22_S_ge (n : ℕ) : (n : ℚ) - S n ≤ x (n + 1) - 1 := by
  rw [p22_S_eq]
  induction n with
  | zero => simp [p22_x_one]
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hp := p22_x_pos (k + 1 + 1) (by omega)
    have h1 := p22_x_ge_one (k + 1 + 1) (by omega)
    have hlt := p22_x_lt (k + 1) (by omega)
    have hd : (x (k + 1 + 1) - x (k + 1)) / x (k + 1 + 1) ≤ x (k + 1 + 1) - x (k + 1) :=
      div_le_self (by linarith) h1
    have he : (x (k + 1 + 1) - x (k + 1)) / x (k + 1 + 1) = 1 - x (k + 1) / x (k + 1 + 1) := by
      rw [sub_div, div_self (ne_of_gt hp)]
    push_cast
    linarith

end A286179Corrected

open OMA.S_oeis_a286179 A286179Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a286179.main := by
  intro n hn
  have h1 := p22_S_lt n hn
  have h2 := p22_S_ge n
  have h3 := p22_x_le_two (n + 1) (by omega)
  unfold a A286178
  rw [Rat.num_div_den, Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

