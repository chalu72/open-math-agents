import OMAStatements.S_oeis_a001954

import Mathlib

/-!
# Kimberling's conjecture on the tails of ζ(3), for `a(n)` = nearest integer to `n / √2`

`s(a(n)) < 1/n² < s(a(n) - 1)` for every `n ≥ 1`, where `s(N) = ζ(3) - ∑_{k ≤ N} 1/k³`.

Two telescoping comparisons give, for every `N`,
`2 / ((2N + 1)² + 1) < s(N) < 2 / (2N + 1)²`:
`1/k³ < 2/(2k-1)² - 2/(2k+1)²` and `2/((2k-1)²+1) - 2/((2k+1)²+1) = 4k/(4k⁴+1) < 1/k³`.
For `A = a(n)` one has `2A - 1 < √2 n < 2A + 1`, hence `(2A+1)² > 2n²`, and
`(2A-1)² + 1 ≤ 2n²` because `(2A-1)²` is odd and `2n²` is even. So
`s(A) < 2/(2A+1)² < 1/n²` and `1/n² ≤ 2/((2A-1)²+1) < s(A-1)`.
-/

namespace A001954Corrected
open OMA.S_oeis_a001954 Real

/-- The terms of ζ(3). -/
noncomputable def f (k : ℕ) : ℝ := 1 / (k : ℝ) ^ 3

lemma f_nonneg (k : ℕ) : 0 ≤ f k := by unfold f; positivity

lemma summable_f : Summable f := Real.summable_one_div_nat_pow.mpr (by norm_num)

lemma zeta_three : (riemannZeta 3).re = ∑' k, f k := by
  have h := zeta_nat_eq_tsum_of_gt_one (k := 3) (by norm_num)
  have h2 : (∑' n : ℕ, 1 / (n : ℂ) ^ 3) = ((∑' k, f k : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    congr 1
    ext n
    simp [f]
  have h3 : riemannZeta 3 = ((∑' k, f k : ℝ) : ℂ) := by
    rw [← h2]
    exact_mod_cast h
  rw [h3, Complex.ofReal_re]

/-- The tail of ζ(3). -/
lemma s_eq (N : ℕ) : s N = ∑' i, f (i + (N + 1)) := by
  have hsum : ∀ N : ℕ, ∑ i ∈ Finset.range (N + 1), f i = ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 3 := by
    intro N
    induction N with
    | zero => simp [f]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
      rfl
  unfold s
  rw [zeta_three, ← summable_f.sum_add_tsum_nat_add (N + 1), hsum]
  ring

lemma up (k : ℝ) (hk : 1 ≤ k) : 1 / k ^ 3 < 2 / (2 * k - 1) ^ 2 - 2 / (2 * k + 1) ^ 2 := by
  have h0 : (0 : ℝ) < k := by linarith
  have h1 : (0 : ℝ) < 2 * k - 1 := by linarith
  have h2 : (0 : ℝ) < 2 * k + 1 := by linarith
  have h1' := h1.ne'
  have h2' := h2.ne'
  have h0' := h0.ne'
  rw [← sub_pos]
  have e : 2 / (2 * k - 1) ^ 2 - 2 / (2 * k + 1) ^ 2 - 1 / k ^ 3 =
      (8 * k ^ 2 - 1) / (k ^ 3 * ((2 * k - 1) ^ 2 * (2 * k + 1) ^ 2)) := by
    field_simp
    ring
  rw [e]
  exact div_pos (by nlinarith) (by positivity)

lemma lo (k : ℝ) (hk : 1 ≤ k) :
    2 / ((2 * k - 1) ^ 2 + 1) - 2 / ((2 * k + 1) ^ 2 + 1) < 1 / k ^ 3 := by
  have h0 : (0 : ℝ) < k := by linarith
  have h0' := h0.ne'
  have h1 : (0 : ℝ) < (2 * k - 1) ^ 2 + 1 := by positivity
  have h2 : (0 : ℝ) < (2 * k + 1) ^ 2 + 1 := by positivity
  have h1' := h1.ne'
  have h2' := h2.ne'
  rw [← sub_pos]
  have e : 1 / k ^ 3 - (2 / ((2 * k - 1) ^ 2 + 1) - 2 / ((2 * k + 1) ^ 2 + 1)) =
      4 / (k ^ 3 * (((2 * k - 1) ^ 2 + 1) * ((2 * k + 1) ^ 2 + 1))) := by
    field_simp
    ring
  rw [e]
  positivity

/-- A series dominated termwise by a telescoping series of nonnegative terms. -/
lemma tel_upper (g U : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (hU : ∀ i, 0 ≤ U i)
    (h : ∀ i, g i < U i - U (i + 1)) : ∑' i, g i < U 0 := by
  have hpart : ∀ m, ∑ i ∈ Finset.range m, g i ≤ g 0 + U 1 := by
    intro m
    rcases m with _ | m
    · simp only [Finset.range_zero, Finset.sum_empty]
      linarith [hg 0, hU 1]
    · rw [Finset.sum_range_succ']
      have h1 : ∑ i ∈ Finset.range m, g (i + 1) ≤
          ∑ i ∈ Finset.range m, (U (i + 1) - U (i + 1 + 1)) :=
        Finset.sum_le_sum (fun i _ => (h (i + 1)).le)
      rw [Finset.sum_range_sub' (fun i => U (i + 1))] at h1
      linarith [hU (m + 1)]
  have := Real.tsum_le_of_sum_range_le hg hpart
  linarith [h 0]

/-- A series dominating termwise a telescoping series that tends to 0. -/
lemma tel_lower (g L : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (hs : Summable g)
    (h : ∀ i, L i - L (i + 1) < g i) (hL : ∀ ε : ℝ, 0 < ε → ∃ m, L (m + 1) < ε) :
    L 0 < ∑' i, g i := by
  obtain ⟨m, hm⟩ := hL (g 0 - (L 0 - L 1)) (by linarith [h 0])
  have h1 : ∑ i ∈ Finset.range m, (L (i + 1) - L (i + 1 + 1)) ≤
      ∑ i ∈ Finset.range m, g (i + 1) :=
    Finset.sum_le_sum (fun i _ => (h (i + 1)).le)
  rw [Finset.sum_range_sub' (fun i => L (i + 1))] at h1
  have h2 : ∑ i ∈ Finset.range (m + 1), g i ≤ ∑' i, g i :=
    hs.sum_le_tsum _ (fun i _ => hg i)
  rw [Finset.sum_range_succ'] at h2
  linarith

/-- Upper bound for the tail of ζ(3). -/
lemma s_lt (N : ℕ) : s N < 2 / (2 * (N : ℝ) + 1) ^ 2 := by
  rw [s_eq]
  have key := tel_upper (fun i => f (i + (N + 1))) (fun i => 2 / (2 * ((N : ℝ) + i) + 1) ^ 2)
    (fun i => f_nonneg _) (fun i => by positivity) (by
      intro i
      have hk : (1 : ℝ) ≤ (N : ℝ) + i + 1 := by
        have : (0 : ℝ) ≤ (N : ℝ) + i := by positivity
        linarith
      have := up ((N : ℝ) + i + 1) hk
      have e1 : (((i + (N + 1) : ℕ)) : ℝ) = (N : ℝ) + i + 1 := by push_cast; ring
      have e2 : 2 * ((N : ℝ) + i) + 1 = 2 * ((N : ℝ) + i + 1) - 1 := by ring
      have e3 : 2 * ((N : ℝ) + ((i + 1 : ℕ) : ℝ)) + 1 = 2 * ((N : ℝ) + i + 1) + 1 := by
        push_cast; ring
      show 1 / (((i + (N + 1) : ℕ)) : ℝ) ^ 3 <
        2 / (2 * ((N : ℝ) + i) + 1) ^ 2 - 2 / (2 * ((N : ℝ) + ((i + 1 : ℕ) : ℝ)) + 1) ^ 2
      rw [e1, e2, e3]
      exact this)
  simpa using key

/-- Lower bound for the tail of ζ(3). -/
lemma lt_s (M : ℕ) : 2 / ((2 * (M : ℝ) + 1) ^ 2 + 1) < s M := by
  rw [s_eq]
  have key := tel_lower (fun i => f (i + (M + 1)))
    (fun i => 2 / ((2 * ((M : ℝ) + i) + 1) ^ 2 + 1))
    (fun i => f_nonneg _) ((summable_nat_add_iff (M + 1)).mpr summable_f) (by
      intro i
      have hk : (1 : ℝ) ≤ (M : ℝ) + i + 1 := by
        have : (0 : ℝ) ≤ (M : ℝ) + i := by positivity
        linarith
      have := lo ((M : ℝ) + i + 1) hk
      have e1 : (((i + (M + 1) : ℕ)) : ℝ) = (M : ℝ) + i + 1 := by push_cast; ring
      have e2 : 2 * ((M : ℝ) + i) + 1 = 2 * ((M : ℝ) + i + 1) - 1 := by ring
      have e3 : 2 * ((M : ℝ) + ((i + 1 : ℕ) : ℝ)) + 1 = 2 * ((M : ℝ) + i + 1) + 1 := by
        push_cast; ring
      show 2 / ((2 * ((M : ℝ) + i) + 1) ^ 2 + 1) -
        2 / ((2 * ((M : ℝ) + ((i + 1 : ℕ) : ℝ)) + 1) ^ 2 + 1) < 1 / (((i + (M + 1) : ℕ)) : ℝ) ^ 3
      rw [e1, e2, e3]
      exact this) (by
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
      refine ⟨m, ?_⟩
      have hm1 : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
      have hM : (0 : ℝ) ≤ (M : ℝ) := by positivity
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
      have hD : 4 * (m : ℝ) ≤ (2 * ((M : ℝ) + ((m + 1 : ℕ) : ℝ)) + 1) ^ 2 + 1 := by
        push_cast
        nlinarith
      show 2 / ((2 * ((M : ℝ) + ((m + 1 : ℕ) : ℝ)) + 1) ^ 2 + 1) < ε
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hD hε.le])
  simpa using key

/-- The integer part: `(2 a(n) - 1)^2 < 2 n^2 < (2 a(n) + 1)^2`. -/
lemma key (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ a n ∧ 2 * (n : ℝ) ^ 2 < (2 * (a n : ℝ) + 1) ^ 2 ∧
      (2 * (a n : ℝ) - 1) ^ 2 + 1 ≤ 2 * (n : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ht2 : 2 * ((n : ℝ) / √2) ^ 2 = (n : ℝ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have ht0 : (0 : ℝ) ≤ (n : ℝ) / √2 := by positivity
  have hthalf : (1 : ℝ) / 2 ≤ (n : ℝ) / √2 := by nlinarith
  have hx0 : (0 : ℝ) ≤ (n : ℝ) / √2 + 1 / 2 := by positivity
  have h1 : (a n : ℝ) ≤ (n : ℝ) / √2 + 1 / 2 := Nat.floor_le hx0
  have h2 : (n : ℝ) / √2 + 1 / 2 < (a n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hA : 1 ≤ a n := Nat.le_floor (by push_cast; linarith)
  have hA1 : (1 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast hA
  refine ⟨hA, by nlinarith, ?_⟩
  have h3 : (2 * (a n : ℝ) - 1) ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
  obtain ⟨B, hB⟩ : ∃ B, a n = B + 1 := ⟨a n - 1, by omega⟩
  rw [hB] at h3 ⊢
  have h4 : ((2 * B + 1) ^ 2 : ℕ) ≤ 2 * n ^ 2 := by
    have : (((2 * B + 1) ^ 2 : ℕ) : ℝ) ≤ ((2 * n ^ 2 : ℕ) : ℝ) := by
      push_cast
      have e : 2 * ((B : ℝ) + 1) - 1 = 2 * (B : ℝ) + 1 := by ring
      push_cast at h3
      rw [e] at h3
      exact h3
    exact_mod_cast this
  have hodd : Odd ((2 * B + 1) ^ 2) := Odd.pow ⟨B, rfl⟩
  have heven : Even (2 * n ^ 2) := even_two_mul _
  have h5 : (2 * B + 1) ^ 2 + 1 ≤ 2 * n ^ 2 := by
    obtain ⟨c, hc⟩ := hodd
    obtain ⟨e, he⟩ := heven
    generalize (2 * B + 1) ^ 2 = P at *
    generalize 2 * n ^ 2 = Q at *
    omega
  have h6 : (((2 * B + 1) ^ 2 + 1 : ℕ) : ℝ) ≤ ((2 * n ^ 2 : ℕ) : ℝ) := by exact_mod_cast h5
  push_cast at h6 ⊢
  have e : 2 * ((B : ℝ) + 1) - 1 = 2 * (B : ℝ) + 1 := by ring
  rw [e]
  exact h6

end A001954Corrected

open OMA.S_oeis_a001954 A001954Corrected Real in
theorem OMA.solution : type_of% @OMA.S_oeis_a001954.main := by
  intro n hn
  obtain ⟨hA, h1, h2⟩ := key n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  constructor
  · calc s (a n) < 2 / (2 * (a n : ℝ) + 1) ^ 2 := s_lt _
      _ < 1 / (n : ℝ) ^ 2 := by
        rw [div_lt_div_iff₀ (by positivity) hn0]
        linarith
  · have e : 2 * (((a n - 1 : ℕ)) : ℝ) + 1 = 2 * (a n : ℝ) - 1 := by
      rw [Nat.cast_sub hA]
      push_cast
      ring
    calc 1 / (n : ℝ) ^ 2 ≤ 2 / ((2 * (((a n - 1 : ℕ)) : ℝ) + 1) ^ 2 + 1) := by
          rw [e, div_le_div_iff₀ hn0 (by positivity)]
          linarith
      _ < s (a n - 1) := lt_s _

