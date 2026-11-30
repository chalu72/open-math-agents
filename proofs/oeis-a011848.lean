import OMAStatements.S_oeis_a011848
import Mathlib

/-!
# A011848: floor(C(n,2)/2) is the greatest admissible k, for every n ≥ 3

`edges k = 2k - 1 - isqrt(4k - 1)` is nondecreasing for `k ≥ 1` (`edges_mono`), so the greatest
`k` with `edges k < M` is the `K` with `edges K < M ≤ edges (K + 1)` (`greatest_of`), where
`M = triangular (n - 2)`. For `n = 4j, 4j+1, 4j+2, 4j+3` the number `K = floor(C(n,2)/2)` and the
integer square root `s` of both `4K - 1` and `4K + 3` are explicit polynomials in `j`
(`s = 4j-1, 4j, 4j+1, 4j+2`), and `2K = M + s` in the first two classes, `2K + 1 = M + s` in the
other two; hence `edges K = M - 1` or `M - 2` and `edges (K + 1) = M + 1` or `M` (`case_ok`).
The case `n = 3` is checked directly.
-/

namespace A011848Corrected

open OMA.S_oeis_a011848

/-- `edges` is nondecreasing on the positive integers. -/
lemma edges_mono (k : ℕ) (hk : 1 ≤ k) : edges k ≤ edges (k + 1) := by
  unfold edges
  have e : 4 * (k + 1) - 1 = (4 * k - 1) + 4 := by omega
  have hlt : (4 * (k + 1) - 1).sqrt < (4 * k - 1).sqrt + 2 := by
    rw [Nat.sqrt_lt', e]
    have h := Nat.lt_succ_sqrt' (4 * k - 1)
    have hs : 1 ≤ (4 * k - 1).sqrt := by
      rw [Nat.le_sqrt']
      omega
    have h' : 4 * k - 1 < ((4 * k - 1).sqrt + 1) ^ 2 := h
    nlinarith
  omega

/-- The value of `edges` once the integer square root is known. -/
lemma edges_eq (k s : ℕ) (h1 : s ^ 2 ≤ 4 * k - 1) (h2 : 4 * k - 1 < (s + 1) ^ 2) :
    edges k = 2 * k - 1 - s := by
  unfold edges
  rw [← Nat.eq_sqrt'.mpr ⟨h1, h2⟩]

lemma greatest_of (n K : ℕ) (hK1 : 1 ≤ K) (h1 : edges K < triangular (n - 2))
    (h2 : triangular (n - 2) ≤ edges (K + 1)) : IsGreatest (candidates n) K := by
  refine ⟨⟨hK1, h1⟩, ?_⟩
  rintro k ⟨_, hk⟩
  by_contra hlt
  have hle : K + 1 ≤ k := by omega
  have hmono : ∀ m, K + 1 ≤ m → edges (K + 1) ≤ edges m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact ih.trans (edges_mono m (by omega))
  have := hmono k hle
  omega

/-- The common shape of the four residue classes: `s` is the integer square root of both
`4K - 1` and `4K + 3`, and `2K = M + s` or `2K + 1 = M + s`. -/
lemma case_ok (n K M s : ℕ) (hK1 : 1 ≤ K) (ha : a n = K) (hM : triangular (n - 2) = M)
    (hM1 : 1 ≤ M) (s1 : s ^ 2 + 1 ≤ 4 * K) (s2 : 4 * K + 3 < (s + 1) ^ 2)
    (hrel : 2 * K = M + s ∨ 2 * K + 1 = M + s) : IsGreatest (candidates n) (a n) := by
  rw [ha]
  have t1 : s ^ 2 ≤ 4 * K - 1 := Nat.le_sub_one_of_lt (by omega)
  have t2 : 4 * K - 1 < (s + 1) ^ 2 := lt_of_le_of_lt (by omega) s2
  have t3 : s ^ 2 ≤ 4 * (K + 1) - 1 := le_trans t1 (by omega)
  have t4 : 4 * (K + 1) - 1 < (s + 1) ^ 2 := by
    have : 4 * (K + 1) - 1 = 4 * K + 3 := by omega
    rw [this]; exact s2
  have hs : s ≤ 2 * K := by
    by_contra hcon
    have : 2 * K + 1 ≤ s := by omega
    nlinarith
  apply greatest_of n K hK1
  · rw [edges_eq K s t1 t2, hM]; omega
  · rw [edges_eq (K + 1) s t3 t4, hM]; omega

lemma tri (m M : ℕ) (h : m * (m + 1) = M * 2) : triangular m = M := by
  unfold triangular
  exact Nat.div_eq_of_eq_mul_left (by norm_num) h

lemma a_val (n K : ℕ) (_hn : 1 ≤ n) (lo : K * 4 ≤ n * (n - 1)) (hi : n * (n - 1) < (K + 1) * 4) :
    a n = K := by
  unfold a
  rw [Nat.choose_two_right, Nat.div_div_eq_div_mul]
  exact Nat.div_eq_of_lt_le lo hi


end A011848Corrected

open OMA.S_oeis_a011848 A011848Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a011848.main := by
  intro n hn
  have hn3 : 3 ≤ n := hn
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 4 ∧ n = 4 * j + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases r
  · -- n = 4 (i + 1)
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e1 : 4 * (i + 1) + 0 - 1 = 4 * i + 3 := by omega
    have e2 : 4 * (i + 1) + 0 - 2 = 4 * i + 2 := by omega
    apply case_ok _ (4 * i ^ 2 + 7 * i + 3) (8 * i ^ 2 + 10 * i + 3) (4 * i + 3)
    · nlinarith
    · apply a_val _ _ (by omega) <;> rw [e1] <;> nlinarith
    · rw [e2]; apply tri; ring
    · nlinarith
    · nlinarith
    · nlinarith
    · left; ring
  · -- n = 4 (i + 1) + 1
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e1 : 4 * (i + 1) + 1 - 1 = 4 * i + 4 := by omega
    have e2 : 4 * (i + 1) + 1 - 2 = 4 * i + 3 := by omega
    apply case_ok _ (4 * i ^ 2 + 9 * i + 5) (8 * i ^ 2 + 14 * i + 6) (4 * i + 4)
    · nlinarith
    · apply a_val _ _ (by omega) <;> rw [e1] <;> nlinarith
    · rw [e2]; apply tri; ring
    · nlinarith
    · nlinarith
    · nlinarith
    · left; ring
  · -- n = 4 (i + 1) + 2
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e1 : 4 * (i + 1) + 2 - 1 = 4 * i + 5 := by omega
    have e2 : 4 * (i + 1) + 2 - 2 = 4 * i + 4 := by omega
    apply case_ok _ (4 * i ^ 2 + 11 * i + 7) (8 * i ^ 2 + 18 * i + 10) (4 * i + 5)
    · nlinarith
    · apply a_val _ _ (by omega) <;> rw [e1] <;> nlinarith
    · rw [e2]; apply tri; ring
    · nlinarith
    · nlinarith
    · nlinarith
    · right; ring
  · -- n = 4 j + 3
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · -- n = 3
      have h3 : a (4 * 0 + 3) = 1 := by decide
      rw [h3]
      have hT : triangular (4 * 0 + 3 - 2) = 1 := tri 1 1 (by norm_num)
      apply greatest_of
      · norm_num
      · rw [edges_eq 1 1 (by norm_num) (by norm_num), hT]
        norm_num
      · rw [edges_eq (1 + 1) 2 (by norm_num) (by norm_num), hT]
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have e1 : 4 * (i + 1) + 3 - 1 = 4 * i + 6 := by omega
      have e2 : 4 * (i + 1) + 3 - 2 = 4 * i + 5 := by omega
      apply case_ok _ (4 * i ^ 2 + 13 * i + 10) (8 * i ^ 2 + 22 * i + 15) (4 * i + 6)
      · nlinarith
      · apply a_val _ _ (by omega) <;> rw [e1] <;> nlinarith
      · rw [e2]; apply tri; ring
      · nlinarith
      · nlinarith
      · nlinarith
      · right; ring
