import OMAStatements.S_oeis_a357574

import Mathlib

/-!
# OEIS A357574: both difference conjectures (even n, and odd n with the index of A020515 shifted by one)

The proof formalises the closed formula given on paper in issue 151833: with b_0 = 0, b_1 = 2, b_j = 2^j - 2^(j/2) and
D_l = b_0 + ... + b_(l-1), one has 2·a(n) + D_(l+1) + ((l+1)·n mod 2) = (l+1)·n for b_l ≤ n ≤ b_(l+1).
Steps: (1) for an odd start s and C = s + n - 1, twice the pair count plus a diagonal term equals the sum of the tents
max 0 (n - |2^m - C|) over the targets 2^m; (2) for any finite set S of exponents and any centre C, the total distance
from C to the targets 2^m, m in S, is at least the cost of the first |S| targets from their median, which gives the upper
bound l·n - D_l for every number l of targets; (3) the explicit centres 2^(l/2) and 2^(l/2) - 1 attain it up to the parity
term; (4) the choice of l is optimal exactly for b_l ≤ n ≤ b_(l+1); (5) both clauses follow by subtracting the formula at n
and n + 1, the thresholds A129868 and A020515 being b_j ∓ 1 for odd and even j.
-/

namespace OeisA357574Completed
open OMA.S_oeis_a357574

-- ===== shared auxiliary definitions (complete) =====
-- Throughout: for an odd integer s and n : ℕ the centre is C = s + n - 1 (written out, never abbreviated).

-- the thresholds b_0 = 0, b_1 = 2, b_j = 2^j - 2^(j/2) (j ≥ 2; the formula also gives b_0 = 0)
def p246_b (j : ℕ) : ℕ := if j = 1 then 2 else 2 ^ j - 2 ^ (j / 2)

-- D_l = b_0 + ... + b_(l-1): the least total distance (plus 1 for the diagonal) of l targets from a centre
def p246_D (l : ℕ) : ℕ := ∑ j ∈ Finset.range l, p246_b j

-- c_l = (2^(l/2) - 1) (2^((l+1)/2) - 1): the total distance of 1, 2, 4, .., 2^(l-1) from their median 2^(l/2)
def p246_c (l : ℕ) : ℕ := (2 ^ (l / 2) - 1) * (2 ^ ((l + 1) / 2) - 1)

-- ===== MODULE M1 counting lattice points on an antidiagonal of the square [0,n) x [0,n)
-- uses: nothing. interface: p246_count_target, p246_count_diag

-- the number of i in [0, n) with lo ≤ i ≤ hi
theorem p249_M1_count_Icc (n : ℕ) (lo hi : ℤ) :
    (((Finset.range n).filter (fun i : ℕ => lo ≤ (i : ℤ) ∧ (i : ℤ) ≤ hi)).card : ℤ)
      = max 0 (min hi ((n : ℤ) - 1) - max lo 0 + 1) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty]
    omega
  | succ k ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hk
    · rw [Finset.card_insert_of_notMem
        (by simp only [Finset.mem_filter, Finset.mem_range]; omega)]
      omega
    · omega

theorem p246_count_target (s : ℤ) (n : ℕ) (h : ℤ) :
    (((Finset.range n ×ˢ Finset.range n).filter
      (fun p : ℕ × ℕ => s + (p.1 : ℤ) + (p.2 : ℤ) = h)).card : ℤ)
      = max 0 ((n : ℤ) - |h - (s + (n : ℤ) - 1)|) := by
  have hbij : ((Finset.range n ×ˢ Finset.range n).filter
      (fun p : ℕ × ℕ => s + (p.1 : ℤ) + (p.2 : ℤ) = h)).card
      = ((Finset.range n).filter
          (fun i : ℕ => h - s - (n : ℤ) + 1 ≤ (i : ℤ) ∧ (i : ℤ) ≤ h - s)).card := by
    apply Finset.card_bij' (fun (p : ℕ × ℕ) _ => p.1) (fun (i : ℕ) _ => (i, (h - s - (i : ℤ)).toNat))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hi ⊢
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      apply Prod.ext
      · rfl
      · show (h - s - (p.1 : ℤ)).toNat = p.2
        omega
    · intro i hi
      rfl
  rw [hbij, p249_M1_count_Icc]
  rcases abs_cases (h - (s + (n : ℤ) - 1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> omega

theorem p246_count_diag (s : ℤ) (n : ℕ) (hs : Odd s) :
    (((Finset.range n).filter (fun i : ℕ => s + 2 * (i : ℤ) = 1)).card : ℤ)
      = if |1 - (s + (n : ℤ) - 1)| < (n : ℤ) then 1 else 0 := by
  obtain ⟨r, hr⟩ := hs
  have hc : (Finset.range n).filter (fun i : ℕ => s + 2 * (i : ℤ) = 1)
      = (Finset.range n).filter (fun i : ℕ => -r ≤ (i : ℤ) ∧ (i : ℤ) ≤ -r) := by
    apply Finset.filter_congr
    intro i _
    constructor <;> intro hh <;> omega
  rw [hc, p249_M1_count_Icc]
  rcases abs_cases (1 - (s + (n : ℤ) - 1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> split_ifs <;> omega

-- ===== MODULE M2 twice pairCount as a sum of tents
-- uses: M1 (p246_count_target, p246_count_diag). interface: p246_two_pc, p246_tent_ub, p246_tent_lb

theorem p246M2_pow_iff (s : ℤ) (n M : ℕ) (hM : s + 2 * (n : ℤ) - 1 ≤ 2 ^ M) (i j : ℕ) (hi : i < n) (hj : j < n) :
    (∃ e : ℕ, (s + 2 * (i : ℤ)) + (s + 2 * (j : ℤ)) = 2 ^ e) ↔
      ∃ m : ℕ, m < M ∧ s + (i : ℤ) + (j : ℤ) = 2 ^ m := by
  constructor
  · rintro ⟨e, he⟩
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · subst h0
      rw [pow_zero] at he
      omega
    · obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
      rw [pow_succ] at he
      have hT : s + (i : ℤ) + (j : ℤ) = 2 ^ m := by linarith
      refine ⟨m, ?_, hT⟩
      have h1 : (2 : ℤ) ^ m < 2 ^ M := by
        have hi2 : (i : ℤ) + 1 ≤ n := by exact_mod_cast hi
        have hj2 : (j : ℤ) + 1 ≤ n := by exact_mod_cast hj
        linarith
      exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).mp h1
  · rintro ⟨m, _, hT⟩
    exact ⟨m + 1, by rw [pow_succ]; linarith⟩

theorem p246M2_ind_pos (M : ℕ) (T : ℤ) (hex : ∃ m : ℕ, m < M ∧ T = 2 ^ m) :
    ∑ m ∈ Finset.range M, (if T = 2 ^ m then (1 : ℤ) else 0) = 1 := by
  obtain ⟨m0, hm0, hT⟩ := hex
  rw [Finset.sum_eq_single_of_mem m0 (Finset.mem_range.mpr hm0), if_pos hT]
  intro q _ hq
  apply if_neg
  intro hT'
  apply hq
  have e : (2 : ℤ) ^ q = 2 ^ m0 := by rw [← hT', ← hT]
  exact pow_right_injective₀ (by norm_num : (0 : ℤ) < 2) (by norm_num) e

theorem p246M2_ind_neg (M : ℕ) (T : ℤ) (hex : ¬ ∃ m : ℕ, m < M ∧ T = 2 ^ m) :
    ∑ m ∈ Finset.range M, (if T = 2 ^ m then (1 : ℤ) else 0) = 0 :=
  Finset.sum_eq_zero (fun m hm => if_neg (fun h => hex ⟨m, Finset.mem_range.mp hm, h⟩))

theorem p246M2_point (s : ℤ) (n M : ℕ) (hs : Odd s) (hM : s + 2 * (n : ℤ) - 1 ≤ 2 ^ M) (i j : ℕ)
    (hi : i < n) (hj : j < n) (d1 d2 : ℤ)
    (h1 : d1 = 1 ↔ (i < j ∧ ∃ e : ℕ, (s + 2 * (i : ℤ)) + (s + 2 * (j : ℤ)) = 2 ^ e))
    (h1' : d1 = 0 ∨ d1 = 1)
    (h2 : d2 = 1 ↔ (j < i ∧ ∃ e : ℕ, (s + 2 * (j : ℤ)) + (s + 2 * (i : ℤ)) = 2 ^ e))
    (h2' : d2 = 0 ∨ d2 = 1) :
    d1 + d2 + (if i = j then (if s + 2 * (i : ℤ) = 1 then (1 : ℤ) else 0) else 0)
      = ∑ m ∈ Finset.range M, (if s + (i : ℤ) + (j : ℤ) = 2 ^ m then (1 : ℤ) else 0) := by
  obtain ⟨r, hr⟩ := hs
  have hF := p246M2_pow_iff s n M hM i j hi hj
  have hF' := p246M2_pow_iff s n M hM j i hj hi
  by_cases hex : ∃ m : ℕ, m < M ∧ s + (i : ℤ) + (j : ℤ) = 2 ^ m
  · rw [p246M2_ind_pos M _ hex]
    have hex' : ∃ m : ℕ, m < M ∧ s + (j : ℤ) + (i : ℤ) = 2 ^ m := by
      obtain ⟨m, hm, hT⟩ := hex
      exact ⟨m, hm, by linarith⟩
    rcases lt_trichotomy i j with hij | hij | hij
    · have e1 : d1 = 1 := h1.mpr ⟨hij, hF.mpr hex⟩
      have e2 : d2 = 0 := by
        rcases h2' with h | h
        · exact h
        · exact absurd (h2.mp h).1 (by omega)
      rw [e1, e2, if_neg (by omega)]
      norm_num
    · subst hij
      have e1 : d1 = 0 := by
        rcases h1' with h | h
        · exact h
        · exact absurd (h1.mp h).1 (by omega)
      have e2 : d2 = 0 := by
        rcases h2' with h | h
        · exact h
        · exact absurd (h2.mp h).1 (by omega)
      have e3 : s + 2 * (i : ℤ) = 1 := by
        obtain ⟨m, hm, hT⟩ := hex
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0
          rw [pow_zero] at hT
          linarith
        · obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
          rw [pow_succ] at hT
          obtain ⟨X, hX⟩ : ∃ X : ℤ, (2 : ℤ) ^ q = X := ⟨_, rfl⟩
          rw [hX] at hT
          omega
      rw [e1, e2, if_pos rfl, if_pos e3]
      norm_num
    · have e1 : d1 = 0 := by
        rcases h1' with h | h
        · exact h
        · exact absurd (h1.mp h).1 (by omega)
      have e2 : d2 = 1 := h2.mpr ⟨hij, hF'.mpr hex'⟩
      rw [e1, e2, if_neg (by omega)]
      norm_num
  · rw [p246M2_ind_neg M _ hex]
    have hex' : ¬ ∃ m : ℕ, m < M ∧ s + (j : ℤ) + (i : ℤ) = 2 ^ m := by
      rintro ⟨m, hm, hT⟩
      exact hex ⟨m, hm, by linarith⟩
    have e1 : d1 = 0 := by
      rcases h1' with h | h
      · exact h
      · exact absurd (hF.mp (h1.mp h).2) hex
    have e2 : d2 = 0 := by
      rcases h2' with h | h
      · exact h
      · exact absurd (hF'.mp (h2.mp h).2) hex'
    rw [e1, e2]
    by_cases hij : i = j
    · subst hij
      have e3 : ¬ s + 2 * (i : ℤ) = 1 := by
        intro h3
        apply hex
        refine ⟨0, ?_, by rw [pow_zero]; linarith⟩
        rcases Nat.eq_zero_or_pos M with h0 | h0
        · subst h0
          rw [pow_zero] at hM
          have hi2 : (i : ℤ) + 1 ≤ n := by exact_mod_cast hi
          omega
        · exact h0
      rw [if_pos rfl, if_neg e3]
      norm_num
    · rw [if_neg hij]
      norm_num

theorem p246_two_pc (s : ℤ) (n M : ℕ) (hs : Odd s) (hM : s + 2 * (n : ℤ) - 1 ≤ 2 ^ M) :
    2 * (pairCount s n : ℤ) + (if |1 - (s + (n : ℤ) - 1)| < (n : ℤ) then 1 else 0)
      = ∑ m ∈ Finset.range M, max 0 ((n : ℤ) - |2 ^ m - (s + (n : ℤ) - 1)|) := by
  classical
  have hA : (pairCount s n : ℤ) = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (if (i < j ∧ ∃ e : ℕ, (s + 2 * (i : ℤ)) + (s + 2 * (j : ℤ)) = 2 ^ e) then (1 : ℤ) else 0) := by
    unfold pairCount
    rw [Finset.card_filter, Finset.sum_product]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr
  have hA' : (pairCount s n : ℤ) = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (if (j < i ∧ ∃ e : ℕ, (s + 2 * (j : ℤ)) + (s + 2 * (i : ℤ)) = 2 ^ e) then (1 : ℤ) else 0) := by
    rw [hA, Finset.sum_comm]
  have hB : (if |1 - (s + (n : ℤ) - 1)| < (n : ℤ) then (1 : ℤ) else 0) = ∑ i ∈ Finset.range n,
      ∑ j ∈ Finset.range n, (if i = j then (if s + 2 * (i : ℤ) = 1 then (1 : ℤ) else 0) else 0) := by
    rw [← p246_count_diag s n hs, Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_ite_eq (Finset.range n) i, if_pos hi]
  have hC : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      ∑ m ∈ Finset.range M, (if s + (i : ℤ) + (j : ℤ) = 2 ^ m then (1 : ℤ) else 0)
      = ∑ m ∈ Finset.range M, max 0 ((n : ℤ) - |2 ^ m - (s + (n : ℤ) - 1)|) := by
    rw [← Finset.sum_product (Finset.range n) (Finset.range n)
      (fun p : ℕ × ℕ => ∑ m ∈ Finset.range M, (if s + (p.1 : ℤ) + (p.2 : ℤ) = 2 ^ m then (1 : ℤ) else 0)),
      Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    rw [← p246_count_target s n (2 ^ m), Finset.card_filter]
    push_cast
    rfl
  rw [← hC, hB, two_mul]
  nth_rewrite 1 [hA]
  rw [hA', ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  apply p246M2_point s n M hs hM i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  · constructor
    · intro h
      by_contra hc
      rw [if_neg hc] at h
      exact absurd h (by norm_num)
    · intro h
      rw [if_pos h]
  · by_cases hc : (i < j ∧ ∃ e : ℕ, (s + 2 * (i : ℤ)) + (s + 2 * (j : ℤ)) = 2 ^ e)
    · right
      rw [if_pos hc]
    · left
      rw [if_neg hc]
  · constructor
    · intro h
      by_contra hc
      rw [if_neg hc] at h
      exact absurd h (by norm_num)
    · intro h
      rw [if_pos h]
  · by_cases hc : (j < i ∧ ∃ e : ℕ, (s + 2 * (j : ℤ)) + (s + 2 * (i : ℤ)) = 2 ^ e)
    · right
      rw [if_pos hc]
    · left
      rw [if_neg hc]

theorem p246M2_bound (s : ℤ) (n k : ℕ) : s + 2 * (n : ℤ) - 1 ≤ 2 ^ ((s + 2 * (n : ℤ) - 1).toNat + k) := by
  have h1 : s + 2 * (n : ℤ) - 1 ≤ ((s + 2 * (n : ℤ) - 1).toNat : ℤ) := Int.self_le_toNat _
  have h2 : (s + 2 * (n : ℤ) - 1).toNat + k < 2 ^ ((s + 2 * (n : ℤ) - 1).toNat + k) := Nat.lt_two_pow_self
  have h3 : (((s + 2 * (n : ℤ) - 1).toNat + k : ℕ) : ℤ) < ((2 ^ ((s + 2 * (n : ℤ) - 1).toNat + k) : ℕ) : ℤ) := by
    exact_mod_cast h2
  push_cast at h3
  have h4 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  linarith

theorem p246_tent_ub (s : ℤ) (n : ℕ) (hs : Odd s) :
    ∃ S : Finset ℕ, 2 * (pairCount s n : ℤ) + ∑ m ∈ S, |2 ^ m - (s + (n : ℤ) - 1)|
      + (if 0 ∈ S then 1 else 0) = (S.card : ℤ) * (n : ℤ) := by
  have key := p246_two_pc s n ((s + 2 * (n : ℤ) - 1).toNat + 1) hs (p246M2_bound s n 1)
  refine ⟨(Finset.range ((s + 2 * (n : ℤ) - 1).toNat + 1)).filter
    (fun m => |(2 : ℤ) ^ m - (s + (n : ℤ) - 1)| < (n : ℤ)), ?_⟩
  have e1 : ∑ m ∈ Finset.range ((s + 2 * (n : ℤ) - 1).toNat + 1), max 0 ((n : ℤ) - |2 ^ m - (s + (n : ℤ) - 1)|)
      = ∑ m ∈ (Finset.range ((s + 2 * (n : ℤ) - 1).toNat + 1)).filter
          (fun m => |(2 : ℤ) ^ m - (s + (n : ℤ) - 1)| < (n : ℤ)), ((n : ℤ) - |2 ^ m - (s + (n : ℤ) - 1)|) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    by_cases h : |(2 : ℤ) ^ m - (s + (n : ℤ) - 1)| < (n : ℤ)
    · rw [if_pos h]
      exact max_eq_right (by linarith)
    · rw [if_neg h]
      exact max_eq_left (by linarith)
  have e2 : (0 ∈ (Finset.range ((s + 2 * (n : ℤ) - 1).toNat + 1)).filter
      (fun m => |(2 : ℤ) ^ m - (s + (n : ℤ) - 1)| < (n : ℤ))) ↔ |1 - (s + (n : ℤ) - 1)| < (n : ℤ) := by
    rw [Finset.mem_filter, pow_zero]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨Finset.mem_range.mpr (Nat.succ_pos _), h⟩
  rw [e1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at key
  by_cases h : |1 - (s + (n : ℤ) - 1)| < (n : ℤ)
  · rw [if_pos h] at key
    rw [if_pos (e2.mpr h)]
    linarith
  · rw [if_neg h] at key
    rw [if_neg (fun h' => h (e2.mp h'))]
    linarith

theorem p246_tent_lb (s : ℤ) (n : ℕ) (hs : Odd s) (S : Finset ℕ) :
    (S.card : ℤ) * (n : ℤ) ≤ 2 * (pairCount s n : ℤ) + ∑ m ∈ S, |2 ^ m - (s + (n : ℤ) - 1)|
      + (if 0 ∈ S then 1 else 0) := by
  have hM := p246M2_bound s n (S.sup id + 1)
  have key := p246_two_pc s n ((s + 2 * (n : ℤ) - 1).toNat + (S.sup id + 1)) hs hM
  have hsub : S ⊆ Finset.range ((s + 2 * (n : ℤ) - 1).toNat + (S.sup id + 1)) := by
    intro m hm
    have h1 : m ≤ S.sup id := Finset.le_sup (f := id) hm
    exact Finset.mem_range.mpr (by omega)
  have h0 : 0 ∈ Finset.range ((s + 2 * (n : ℤ) - 1).toNat + (S.sup id + 1)) :=
    Finset.mem_range.mpr (by omega)
  -- f m = the tent of the target 2^m, with the diagonal removed from the tent of the target 1
  have hf0 : ∀ m : ℕ, (0 : ℤ) ≤ max 0 ((n : ℤ) - |2 ^ m - (s + (n : ℤ) - 1)|)
      - (if m = 0 then (if |1 - (s + (n : ℤ) - 1)| < (n : ℤ) then 1 else 0) else 0) := by
    intro m
    by_cases hm : m = 0
    · subst hm
      rw [if_pos rfl, pow_zero]
      by_cases h : |1 - (s + (n : ℤ) - 1)| < (n : ℤ)
      · rw [if_pos h]
        have := le_max_right (0 : ℤ) ((n : ℤ) - |1 - (s + (n : ℤ) - 1)|)
        linarith
      · rw [if_neg h]
        have := le_max_left (0 : ℤ) ((n : ℤ) - |1 - (s + (n : ℤ) - 1)|)
        linarith
    · rw [if_neg hm]
      have := le_max_left (0 : ℤ) ((n : ℤ) - |2 ^ m - (s + (n : ℤ) - 1)|)
      linarith
  have hfg : ∀ m : ℕ, (n : ℤ) - |2 ^ m - (s + (n : ℤ) - 1)| - (if m = 0 then 1 else 0)
      ≤ max 0 ((n : ℤ) - |2 ^ m - (s + (n : ℤ) - 1)|)
      - (if m = 0 then (if |1 - (s + (n : ℤ) - 1)| < (n : ℤ) then 1 else 0) else 0) := by
    intro m
    by_cases hm : m = 0
    · subst hm
      rw [if_pos rfl, if_pos rfl, pow_zero]
      by_cases h : |1 - (s + (n : ℤ) - 1)| < (n : ℤ)
      · rw [if_pos h]
        have := le_max_right (0 : ℤ) ((n : ℤ) - |1 - (s + (n : ℤ) - 1)|)
        linarith
      · rw [if_neg h]
        have := le_max_left (0 : ℤ) ((n : ℤ) - |1 - (s + (n : ℤ) - 1)|)
        linarith
    · rw [if_neg hm, if_neg hm]
      have := le_max_right (0 : ℤ) ((n : ℤ) - |2 ^ m - (s + (n : ℤ) - 1)|)
      linarith
  have s1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hf0 m)
  have s2 := Finset.sum_le_sum (s := S) (fun m _ => hfg m)
  have eR : ∑ m ∈ Finset.range ((s + 2 * (n : ℤ) - 1).toNat + (S.sup id + 1)),
      (max 0 ((n : ℤ) - |2 ^ m - (s + (n : ℤ) - 1)|)
        - (if m = 0 then (if |1 - (s + (n : ℤ) - 1)| < (n : ℤ) then 1 else 0) else 0))
      = ∑ m ∈ Finset.range ((s + 2 * (n : ℤ) - 1).toNat + (S.sup id + 1)),
          max 0 ((n : ℤ) - |2 ^ m - (s + (n : ℤ) - 1)|)
        - (if |1 - (s + (n : ℤ) - 1)| < (n : ℤ) then 1 else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' _ 0, if_pos h0]
  have eS : ∑ m ∈ S, (max 0 ((n : ℤ) - |2 ^ m - (s + (n : ℤ) - 1)|)
        - (if m = 0 then (if |1 - (s + (n : ℤ) - 1)| < (n : ℤ) then 1 else 0) else 0))
      = ∑ m ∈ S, max 0 ((n : ℤ) - |2 ^ m - (s + (n : ℤ) - 1)|)
        - (if 0 ∈ S then (if |1 - (s + (n : ℤ) - 1)| < (n : ℤ) then 1 else 0) else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' S 0]
  have eG : ∑ m ∈ S, ((n : ℤ) - |2 ^ m - (s + (n : ℤ) - 1)| - (if m = 0 then 1 else 0))
      = (S.card : ℤ) * (n : ℤ) - ∑ m ∈ S, |2 ^ m - (s + (n : ℤ) - 1)| - (if 0 ∈ S then 1 else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_ite_eq' S 0]
  rw [eR, eS] at s1
  rw [eG, eS] at s2
  linarith

-- ===== MODULE M3 total distance of a set of powers of 2 from a centre
-- uses: nothing. interface: p246_cost_ge, p246_cost_mid, p246_cost_mid_odd

theorem p246M3_c_rec (l : ℕ) : p246_c (l + 2) + 1 = 2 ^ (l + 1) + 2 * p246_c l := by
  unfold p246_c
  have e1 : (l + 2) / 2 = l / 2 + 1 := by omega
  have e2 : (l + 2 + 1) / 2 = (l + 1) / 2 + 1 := by omega
  have e3 : 2 ^ (l + 1) = 2 * (2 ^ (l / 2) * 2 ^ ((l + 1) / 2)) := by
    rw [← pow_add, ← pow_succ']
    congr 1
    omega
  obtain ⟨A, hA⟩ : ∃ A, 2 ^ (l / 2) = A + 1 := ⟨2 ^ (l / 2) - 1, by have := Nat.one_le_two_pow (n := l / 2); omega⟩
  obtain ⟨B, hB⟩ : ∃ B, 2 ^ ((l + 1) / 2) = B + 1 :=
    ⟨2 ^ ((l + 1) / 2) - 1, by have := Nat.one_le_two_pow (n := (l + 1) / 2); omega⟩
  rw [e1, e2, e3, pow_succ, pow_succ, hA, hB]
  have e4 : (A + 1) * 2 - 1 = 2 * A + 1 := by omega
  have e5 : (B + 1) * 2 - 1 = 2 * B + 1 := by omega
  rw [e4, e5, Nat.add_sub_cancel, Nat.add_sub_cancel]
  ring

theorem p246_cost_ge (C : ℤ) (u : ℕ) (S : Finset ℕ) (hS : ∀ m ∈ S, u ≤ m) :
    ((2 ^ u * p246_c S.card : ℕ) : ℤ) ≤ ∑ m ∈ S, |2 ^ m - C| := by
  have key : ∀ k : ℕ, ∀ (T : Finset ℕ) (v : ℕ), T.card = k → (∀ m ∈ T, v ≤ m) →
      ((2 ^ v * p246_c k : ℕ) : ℤ) ≤ ∑ m ∈ T, |2 ^ m - C| := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro T v hk hT
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · have hc0 : p246_c k = 0 := by
          interval_cases k
          · decide
          · decide
        rw [hc0, Nat.mul_zero]
        exact Finset.sum_nonneg (fun m _ => abs_nonneg _)
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        have hne : T.Nonempty := Finset.card_pos.mp (by omega)
        have hlo : T.min' hne ∈ T := T.min'_mem hne
        have hhi : T.max' hne ∈ T := T.max'_mem hne
        have hlt : T.min' hne < T.max' hne := Finset.min'_lt_max'_of_card T (by omega)
        have hhi' : T.max' hne ∈ T.erase (T.min' hne) := Finset.mem_erase.mpr ⟨hlt.ne', hhi⟩
        have hc' : ((T.erase (T.min' hne)).erase (T.max' hne)).card = j := by
          rw [Finset.card_erase_of_mem hhi', Finset.card_erase_of_mem hlo, hk]
          omega
        have hT' : ∀ m ∈ (T.erase (T.min' hne)).erase (T.max' hne), T.min' hne + 1 ≤ m := by
          intro m hm
          have hm0 := Finset.mem_of_mem_erase hm
          have hm1 : m ∈ T := Finset.mem_of_mem_erase hm0
          have hm2 : m ≠ T.min' hne := Finset.ne_of_mem_erase hm0
          have hm3 := T.min'_le m hm1
          omega
        have ih' := ih j (by omega) ((T.erase (T.min' hne)).erase (T.max' hne)) (T.min' hne + 1) hc' hT'
        have hsum : ∑ m ∈ T, |2 ^ m - C| = |2 ^ (T.min' hne) - C| + (|2 ^ (T.max' hne) - C|
            + ∑ m ∈ (T.erase (T.min' hne)).erase (T.max' hne), |2 ^ m - C|) := by
          rw [Finset.add_sum_erase (T.erase (T.min' hne)) (fun m => |(2 : ℤ) ^ m - C|) hhi',
            Finset.add_sum_erase T (fun m => |(2 : ℤ) ^ m - C|) hlo]
        have hspread : T.min' hne + (j + 1) ≤ T.max' hne := by
          have hsub : T ⊆ Finset.Icc (T.min' hne) (T.max' hne) :=
            fun m hm => Finset.mem_Icc.mpr ⟨T.min'_le m hm, T.le_max' m hm⟩
          have hcard := Finset.card_le_card hsub
          rw [Nat.card_Icc, hk] at hcard
          omega
        have h1 : (2 : ℤ) ^ (T.max' hne) - 2 ^ (T.min' hne)
            ≤ |2 ^ (T.min' hne) - C| + |2 ^ (T.max' hne) - C| := by
          have a1 := neg_abs_le ((2 : ℤ) ^ (T.min' hne) - C)
          have a2 := le_abs_self ((2 : ℤ) ^ (T.max' hne) - C)
          linarith
        have h2 : (2 : ℤ) ^ (T.min' hne + (j + 1)) ≤ 2 ^ (T.max' hne) :=
          pow_le_pow_right₀ (by norm_num) hspread
        have h3 : (2 : ℤ) ^ v ≤ 2 ^ (T.min' hne) := pow_le_pow_right₀ (by norm_num) (hT _ hlo)
        have hrec : (p246_c (j + 2) : ℤ) + 1 = 2 ^ (j + 1) + 2 * (p246_c j : ℤ) := by
          exact_mod_cast p246M3_c_rec j
        have h4 : (2 : ℤ) ^ v * (p246_c (j + 2) : ℤ) ≤ 2 ^ (T.min' hne) * (p246_c (j + 2) : ℤ) :=
          mul_le_mul_of_nonneg_right h3 (Int.natCast_nonneg _)
        have e3 : (2 : ℤ) ^ (T.min' hne) * (p246_c (j + 2) : ℤ)
            = 2 ^ (T.min' hne + (j + 1)) - 2 ^ (T.min' hne) + 2 ^ (T.min' hne + 1) * (p246_c j : ℤ) := by
          have e4 : (p246_c (j + 2) : ℤ) = 2 ^ (j + 1) + 2 * (p246_c j : ℤ) - 1 := by linarith
          rw [e4, pow_add, pow_succ]
          ring
        push_cast at ih'
        push_cast
        rw [hsum]
        linarith
  exact key S.card S u rfl hS

-- M3 (run P249): helper lemmas p249_M3_*, then the interface lemmas p246_cost_mid, p246_cost_mid_odd

theorem p249_M3_low (h : ℕ) (X : ℤ) (hX : (2 : ℤ) ^ h ≤ X + 1) :
    ∑ m ∈ Finset.range h, |(2 : ℤ) ^ m - X| = (h : ℤ) * X - (2 ^ h - 1) := by
  induction h with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, pow_zero, sub_self]
  | succ k ih =>
    have h1 : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have h3 : |(2 : ℤ) ^ k - X| = X - 2 ^ k := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [Finset.sum_range_succ, ih (by linarith), h3, h2]
    push_cast
    ring

theorem p249_M3_high (h t : ℕ) (X : ℤ) (hX : X ≤ (2 : ℤ) ^ h) :
    ∑ m ∈ Finset.range t, |(2 : ℤ) ^ (h + m) - X| = (2 ^ t - 1) * 2 ^ h - (t : ℤ) * X := by
  induction t with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, pow_zero, sub_self]
  | succ k ih =>
    have h1 : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h0 : (0 : ℤ) < 2 ^ h := by positivity
    have h2 : (2 : ℤ) ^ (h + k) = 2 ^ h * 2 ^ k := pow_add 2 h k
    have h3 : |(2 : ℤ) ^ (h + k) - X| = 2 ^ (h + k) - X := by
      apply abs_of_nonneg
      rw [h2]
      nlinarith
    rw [Finset.sum_range_succ, ih, h3, h2, pow_succ]
    push_cast
    ring

theorem p249_M3_split (h g : ℕ) (X : ℤ) (h1 : (2 : ℤ) ^ h ≤ X + 1) (h2 : X ≤ (2 : ℤ) ^ h) :
    ∑ m ∈ Finset.range (h + g), |(2 : ℤ) ^ m - X|
      = (h : ℤ) * X - (2 ^ h - 1) + ((2 ^ g - 1) * 2 ^ h - (g : ℤ) * X) := by
  rw [Finset.sum_range_add, p249_M3_low h X h1, p249_M3_high h g X h2]

theorem p249_M3_c_even (h A : ℕ) (hA : 2 ^ h = A + 1) : p246_c (2 * h) = A * A := by
  unfold p246_c
  have e1 : 2 * h / 2 = h := by omega
  have e2 : (2 * h + 1) / 2 = h := by omega
  rw [e1, e2, hA, Nat.add_sub_cancel]

theorem p249_M3_c_odd (h A : ℕ) (hA : 2 ^ h = A + 1) : p246_c (2 * h + 1) = A * (2 * A + 1) := by
  unfold p246_c
  have e1 : (2 * h + 1) / 2 = h := by omega
  have e2 : (2 * h + 1 + 1) / 2 = h + 1 := by omega
  have e3 : (A + 1) * 2 - 1 = 2 * A + 1 := by omega
  rw [e1, e2, pow_succ, hA, e3, Nat.add_sub_cancel]

theorem p246_cost_mid (l : ℕ) :
    ∑ m ∈ Finset.range l, |(2 : ℤ) ^ m - 2 ^ (l / 2)| = (p246_c l : ℤ) := by
  rcases Nat.even_or_odd' l with ⟨h, rfl | rfl⟩
  · obtain ⟨A, hA⟩ : ∃ A : ℕ, 2 ^ h = A + 1 :=
      ⟨2 ^ h - 1, by have := Nat.one_le_two_pow (n := h); omega⟩
    have hAz : (2 : ℤ) ^ h = (A : ℤ) + 1 := by exact_mod_cast hA
    have e1 : 2 * h / 2 = h := by omega
    have e2 : Finset.range (2 * h) = Finset.range (h + h) := by
      congr 1
      omega
    rw [p249_M3_c_even h A hA, e1, e2, p249_M3_split h h _ (by linarith) le_rfl, hAz]
    push_cast
    ring
  · obtain ⟨A, hA⟩ : ∃ A : ℕ, 2 ^ h = A + 1 :=
      ⟨2 ^ h - 1, by have := Nat.one_le_two_pow (n := h); omega⟩
    have hAz : (2 : ℤ) ^ h = (A : ℤ) + 1 := by exact_mod_cast hA
    have e1 : (2 * h + 1) / 2 = h := by omega
    have e2 : Finset.range (2 * h + 1) = Finset.range (h + (h + 1)) := by
      congr 1
      omega
    rw [p249_M3_c_odd h A hA, e1, e2, p249_M3_split h (h + 1) _ (by linarith) le_rfl, pow_succ, hAz]
    push_cast
    ring

theorem p246_cost_mid_odd (l : ℕ) :
    ∑ m ∈ Finset.range l, |(2 : ℤ) ^ m - (2 ^ (l / 2) - 1)| = (p246_c l : ℤ) + ((l % 2 : ℕ) : ℤ) := by
  rcases Nat.even_or_odd' l with ⟨h, rfl | rfl⟩
  · obtain ⟨A, hA⟩ : ∃ A : ℕ, 2 ^ h = A + 1 :=
      ⟨2 ^ h - 1, by have := Nat.one_le_two_pow (n := h); omega⟩
    have hAz : (2 : ℤ) ^ h = (A : ℤ) + 1 := by exact_mod_cast hA
    have e1 : 2 * h / 2 = h := by omega
    have e2 : Finset.range (2 * h) = Finset.range (h + h) := by
      congr 1
      omega
    have e3 : 2 * h % 2 = 0 := by omega
    rw [p249_M3_c_even h A hA, e1, e3, e2,
      p249_M3_split h h _ (by linarith) (by linarith), hAz]
    push_cast
    ring
  · obtain ⟨A, hA⟩ : ∃ A : ℕ, 2 ^ h = A + 1 :=
      ⟨2 ^ h - 1, by have := Nat.one_le_two_pow (n := h); omega⟩
    have hAz : (2 : ℤ) ^ h = (A : ℤ) + 1 := by exact_mod_cast hA
    have e1 : (2 * h + 1) / 2 = h := by omega
    have e2 : Finset.range (2 * h + 1) = Finset.range (h + (h + 1)) := by
      congr 1
      omega
    have e3 : (2 * h + 1) % 2 = 1 := by omega
    rw [p249_M3_c_odd h A hA, e1, e3, e2,
      p249_M3_split h (h + 1) _ (by linarith) (by linarith), pow_succ, hAz]
    push_cast
    ring


-- ===== MODULE M4 arithmetic of b, D, c and of the thresholds A129868, A020515
-- uses: nothing. interface: p246_D_succ, p246_D_one, p246_D_eq, p246_D_le_c, p246_D_le_2c, p246_D_even, p246_opt,
--   p246_thr_even, p246_thr_odd

theorem p249_M4_b_even (h : ℕ) : p246_b (2 * h) = 2 ^ (2 * h) - 2 ^ h := by
  unfold p246_b
  rw [if_neg (by omega), show 2 * h / 2 = h by omega]

theorem p249_M4_b_odd (h : ℕ) (hh : 1 ≤ h) : p246_b (2 * h + 1) = 2 ^ (2 * h + 1) - 2 ^ h := by
  unfold p246_b
  rw [if_neg (by omega), show (2 * h + 1) / 2 = h by omega]

theorem p249_M4_c_even (h : ℕ) : p246_c (2 * h) = (2 ^ h - 1) * (2 ^ h - 1) := by
  unfold p246_c
  rw [show 2 * h / 2 = h by omega, show (2 * h + 1) / 2 = h by omega]

theorem p249_M4_c_odd (h : ℕ) : p246_c (2 * h + 1) = (2 ^ h - 1) * (2 ^ (h + 1) - 1) := by
  unfold p246_c
  rw [show (2 * h + 1) / 2 = h by omega, show (2 * h + 1 + 1) / 2 = h + 1 by omega]

-- c_(l+1) = c_l + b_l for l ≥ 2
theorem p249_M4_c_succ (l : ℕ) (hl : 2 ≤ l) : p246_c (l + 1) = p246_c l + p246_b l := by
  obtain ⟨h, hh⟩ : ∃ h, l = 2 * h ∨ l = 2 * h + 1 := ⟨l / 2, by omega⟩
  obtain ⟨Y, hY⟩ : ∃ Y, 2 ^ h = Y + 1 := ⟨2 ^ h - 1, by have := Nat.two_pow_pos h; omega⟩
  have hA : 2 ^ (h + 1) = 2 * (Y + 1) := by rw [pow_succ', hY]
  have hB : 2 ^ (2 * h) = (Y + 1) * (Y + 1) := by rw [two_mul, pow_add, hY]
  have hC : 2 ^ (2 * h + 1) = 2 * ((Y + 1) * (Y + 1)) := by rw [pow_succ', hB]
  have e1 : Y + 1 - 1 = Y := by omega
  have e2 : 2 * (Y + 1) - 1 = 2 * Y + 1 := by omega
  have e3 : (Y + 1) * (Y + 1) - (Y + 1) = Y * (Y + 1) := Nat.sub_eq_of_eq_add (by ring)
  have e4 : 2 * ((Y + 1) * (Y + 1)) - (Y + 1) = (2 * Y + 1) * (Y + 1) :=
    Nat.sub_eq_of_eq_add (by ring)
  rcases hh with rfl | rfl
  · rw [p249_M4_c_odd, p249_M4_c_even, p249_M4_b_even, hA, hB, hY, e1, e2, e3]
    ring
  · rw [show 2 * h + 1 + 1 = 2 * (h + 1) by ring, p249_M4_c_even, p249_M4_c_odd,
      p249_M4_b_odd h (by omega), hA, hC, hY, e1, e2, e4]
    ring

theorem p249_M4_c_pos (l : ℕ) (hl : 2 ≤ l) : 1 ≤ p246_c l := by
  unfold p246_c
  have h1 : 2 ^ 1 ≤ 2 ^ (l / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ 1 ≤ 2 ^ ((l + 1) / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_one] at h1 h2
  exact Nat.mul_pos (by omega) (by omega)

theorem p249_M4_D_zero : p246_D 0 = 0 := by
  unfold p246_D
  rw [Finset.range_zero, Finset.sum_empty]

-- every b_j is even
theorem p249_M4_b_mod (j : ℕ) : p246_b j % 2 = 0 := by
  rcases Nat.lt_or_ge j 2 with hj | hj
  · interval_cases j <;> decide
  · unfold p246_b
    rw [if_neg (by omega)]
    have e1 : 2 ^ j = 2 * 2 ^ (j - 1) := by
      rw [← pow_succ', show j - 1 + 1 = j by omega]
    have e2 : 2 ^ (j / 2) = 2 * 2 ^ (j / 2 - 1) := by
      rw [← pow_succ', show j / 2 - 1 + 1 = j / 2 by omega]
    omega

-- b is nondecreasing
theorem p249_M4_b_le_succ (j : ℕ) : p246_b j ≤ p246_b (j + 1) := by
  rcases Nat.lt_or_ge j 2 with hj | hj
  · interval_cases j <;> decide
  · unfold p246_b
    rw [if_neg (by omega), if_neg (by omega)]
    have h1 : 2 ^ ((j + 1) / 2) ≤ 2 ^ (j / 2 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (j / 2 + 1) = 2 * 2 ^ (j / 2) := pow_succ' 2 (j / 2)
    have h3 : 2 ^ (j + 1) = 2 * 2 ^ j := pow_succ' 2 j
    have h4 : 2 ^ (j / 2) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

theorem p249_M4_b_mono (i j : ℕ) (hij : i ≤ j) : p246_b i ≤ p246_b j :=
  monotone_nat_of_le_succ p249_M4_b_le_succ hij

theorem p246_D_succ (l : ℕ) : p246_D (l + 1) = p246_D l + p246_b l := by
  unfold p246_D
  exact Finset.sum_range_succ _ _

theorem p246_D_one : p246_D 1 = 0 := by
  unfold p246_D
  rw [Finset.sum_range_one]
  decide

theorem p246_D_eq (l : ℕ) (hl : 2 ≤ l) : p246_D l = p246_c l + 1 := by
  induction l, hl using Nat.le_induction with
  | base =>
    unfold p246_D
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    decide
  | succ l hl ih =>
    rw [p246_D_succ, p249_M4_c_succ l hl, ih]
    omega

theorem p246_D_le_c (l : ℕ) : p246_D l ≤ p246_c l + 1 := by
  rcases Nat.lt_or_ge l 2 with hl | hl
  · interval_cases l
    · rw [p249_M4_D_zero]; exact Nat.zero_le _
    · rw [p246_D_one]; exact Nat.zero_le _
  · rw [p246_D_eq l hl]

theorem p246_D_le_2c (l : ℕ) : p246_D l ≤ 2 * p246_c l := by
  rcases Nat.lt_or_ge l 2 with hl | hl
  · interval_cases l
    · rw [p249_M4_D_zero]; exact Nat.zero_le _
    · rw [p246_D_one]; exact Nat.zero_le _
  · rw [p246_D_eq l hl]
    have := p249_M4_c_pos l hl
    omega

theorem p246_D_even (l : ℕ) : p246_D l % 2 = 0 := by
  induction l with
  | zero => rw [p249_M4_D_zero]
  | succ l ih =>
    rw [p246_D_succ]
    have := p249_M4_b_mod l
    omega

-- adding targets above the band: each new threshold is at least n
theorem p249_M4_up (n l : ℕ) (h2 : n ≤ p246_b (l + 1)) (d : ℕ) :
    p246_D (l + 1) + d * n ≤ p246_D (l + 1 + d) := by
  induction d with
  | zero => rw [Nat.zero_mul]; exact le_refl _
  | succ d ih =>
    rw [show l + 1 + (d + 1) = (l + 1 + d) + 1 from rfl, p246_D_succ (l + 1 + d), add_one_mul]
    have := p249_M4_b_mono (l + 1) (l + 1 + d) (by omega)
    omega

-- removing targets below the band: each removed threshold is at most n
theorem p249_M4_down (n l : ℕ) (h1 : p246_b l ≤ n) (d : ℕ) :
    ∀ m : ℕ, m + d = l + 1 → p246_D (l + 1) ≤ p246_D m + d * n := by
  induction d with
  | zero =>
    intro m hm
    rw [Nat.zero_mul, show m = l + 1 by omega]
    exact le_refl _
  | succ d ih =>
    intro m hm
    have h3 := ih (m + 1) (by omega)
    rw [p246_D_succ m] at h3
    have h4 := p249_M4_b_mono m l (by omega)
    rw [add_one_mul]
    omega

theorem p246_opt (n l l0 : ℕ) (h1 : p246_b l ≤ n) (h2 : n ≤ p246_b (l + 1)) :
    l0 * n + p246_D (l + 1) ≤ (l + 1) * n + p246_D l0 := by
  rcases le_total l0 (l + 1) with h | h
  · obtain ⟨d, hd⟩ : ∃ d, l0 + d = l + 1 := ⟨l + 1 - l0, by omega⟩
    have h3 := p249_M4_down n l h1 d l0 hd
    have e : (l + 1) * n = l0 * n + d * n := by rw [← hd, Nat.add_mul]
    omega
  · obtain ⟨d, rfl⟩ : ∃ d, l0 = l + 1 + d := ⟨l0 - (l + 1), by omega⟩
    have h3 := p249_M4_up n l h2 d
    have e : (l + 1 + d) * n = (l + 1) * n + d * n := Nat.add_mul (l + 1) d n
    omega

theorem p246_thr_even (n k : ℕ) (hn1 : 1 ≤ n) (hn : Even n) (hk : 1 ≤ k) (h1 : A129868 (k - 1) < n)
    (h2 : n < A129868 k) : p246_b (2 * k - 1) ≤ n ∧ n + 1 ≤ p246_b (2 * k + 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
  rw [show q + 1 - 1 = q by omega] at h1
  rw [show 2 * (q + 1) - 1 = 2 * q + 1 by omega, p249_M4_b_odd (q + 1) (by omega)]
  unfold A129868 at h1 h2
  refine ⟨?_, by omega⟩
  by_cases hq : q = 0
  · subst hq
    rw [show p246_b (2 * 0 + 1) = 2 by decide]
    obtain ⟨r, hr⟩ := hn
    omega
  · rw [p249_M4_b_odd q (by omega)]
    omega

theorem p246_thr_odd (n k : ℕ) (hn : Odd n) (hk : 1 ≤ k) (h1 : A020515 (k - 1) ≤ n)
    (h2 : n < A020515 k) : p246_b (2 * k - 2) ≤ n ∧ n + 1 ≤ p246_b (2 * k) := by
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
  rw [show q + 1 - 1 = q by omega] at h1
  rw [show 2 * (q + 1) - 2 = 2 * q by omega, p249_M4_b_even, p249_M4_b_even]
  unfold A020515 at h1 h2
  have e4 : ∀ t : ℕ, (4 : ℕ) ^ t = 2 ^ (2 * t) := by
    intro t
    rw [pow_mul]
    norm_num
  rw [e4] at h1 h2
  have e1 : 2 ^ (2 * (q + 1)) = 2 * 2 ^ (2 * q + 1) := by
    rw [← pow_succ', show 2 * q + 1 + 1 = 2 * (q + 1) by ring]
  have e2 : 2 ^ (q + 1) = 2 * 2 ^ q := pow_succ' 2 q
  obtain ⟨r, hr⟩ := hn
  refine ⟨by omega, by omega⟩

-- ===== MODULE M5 upper bound, maximiser, the closed formula for a, the differences, main
-- uses: M2 (p246_tent_ub, p246_tent_lb), M3, M4. interface: p246_ub, p246_lb, p246_a_formula, p246_diff, main

theorem p246M5_lb_aux (n : ℕ) (C : ℤ) (hC : Odd (C - (n : ℤ) + 1)) (S : Finset ℕ) :
    (S.card : ℤ) * (n : ℤ) ≤ 2 * (pairCount (C - (n : ℤ) + 1) n : ℤ) + ∑ m ∈ S, |2 ^ m - C|
      + (if 0 ∈ S then 1 else 0) := by
  have h := p246_tent_lb (C - (n : ℤ) + 1) n hC S
  have e : C - (n : ℤ) + 1 + (n : ℤ) - 1 = C := by ring
  rw [e] at h
  exact h

theorem p246_ub (s : ℤ) (n : ℕ) (hs : Odd s) : ∃ l : ℕ, 2 * pairCount s n + p246_D l ≤ l * n := by
  obtain ⟨S, hS⟩ := p246_tent_ub s n hs
  refine ⟨S.card, ?_⟩
  by_cases h0 : 0 ∈ S
  · rw [if_pos h0] at hS
    have h1 := p246_cost_ge (s + (n : ℤ) - 1) 0 S (fun m _ => Nat.zero_le m)
    have h2 : (p246_D S.card : ℤ) ≤ (p246_c S.card : ℤ) + 1 := by exact_mod_cast p246_D_le_c S.card
    rw [pow_zero, one_mul] at h1
    have h3 : ((2 * pairCount s n + p246_D S.card : ℕ) : ℤ) ≤ ((S.card * n : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast h3
  · rw [if_neg h0] at hS
    have h1 := p246_cost_ge (s + (n : ℤ) - 1) 1 S (fun m hm => by
      rcases Nat.eq_zero_or_pos m with h | h
      · exact absurd (h ▸ hm) h0
      · exact h)
    have h2 : (p246_D S.card : ℤ) ≤ 2 * (p246_c S.card : ℤ) := by exact_mod_cast p246_D_le_2c S.card
    rw [pow_one] at h1
    have h3 : ((2 * pairCount s n + p246_D S.card : ℕ) : ℤ) ≤ ((S.card * n : ℕ) : ℤ) := by
      push_cast
      push_cast at h1
      linarith
    exact_mod_cast h3

theorem p246_lb (n l : ℕ) (hl : 1 ≤ l) :
    ∃ s : ℤ, Odd s ∧ l * n ≤ 2 * pairCount s n + p246_D l + (l * n) % 2 := by
  have hcard : (Finset.range l).card = l := Finset.card_range l
  have h0mem : 0 ∈ Finset.range l := Finset.mem_range.mpr (by omega)
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨r, hr⟩ := hn
    have hmod : (l * n) % 2 = 0 := by
      rw [Nat.mul_mod, show n % 2 = 0 by omega, Nat.mul_zero, Nat.zero_mod]
    rcases Nat.lt_or_ge l 2 with hl2 | hl2
    · have hl1 : l = 1 := by omega
      subst hl1
      have hodd : Odd ((2 : ℤ) - (n : ℤ) + 1) := ⟨1 - (r : ℤ), by rw [hr]; push_cast; ring⟩
      refine ⟨(2 : ℤ) - (n : ℤ) + 1, hodd, ?_⟩
      have h := p246M5_lb_aux n 2 hodd {1}
      rw [Finset.card_singleton, Finset.sum_singleton, if_neg (by decide)] at h
      have h' : (2 : ℤ) ^ 1 - 2 = 0 := by norm_num
      rw [h', abs_zero] at h
      rw [p246_D_one, hmod]
      have h3 : ((1 * n : ℕ) : ℤ) ≤ ((2 * pairCount ((2 : ℤ) - (n : ℤ) + 1) n + 0 + 0 : ℕ) : ℤ) := by
        push_cast
        push_cast at h
        linarith
      exact_mod_cast h3
    · obtain ⟨q, hq⟩ : ∃ q, l / 2 = q + 1 := ⟨l / 2 - 1, by omega⟩
      have hodd : Odd ((2 : ℤ) ^ (l / 2) - (n : ℤ) + 1) :=
        ⟨(2 : ℤ) ^ q - (r : ℤ), by rw [hq, hr, pow_succ]; push_cast; ring⟩
      refine ⟨(2 : ℤ) ^ (l / 2) - (n : ℤ) + 1, hodd, ?_⟩
      have h := p246M5_lb_aux n ((2 : ℤ) ^ (l / 2)) hodd (Finset.range l)
      rw [hcard, if_pos h0mem, p246_cost_mid l] at h
      rw [p246_D_eq l hl2, hmod]
      have h3 : ((l * n : ℕ) : ℤ)
          ≤ ((2 * pairCount ((2 : ℤ) ^ (l / 2) - (n : ℤ) + 1) n + (p246_c l + 1) + 0 : ℕ) : ℤ) := by
        push_cast
        linarith
      exact_mod_cast h3
  · obtain ⟨r, hr⟩ := hn
    have hmod : (l * n) % 2 = l % 2 := by
      rw [Nat.mul_mod, show n % 2 = 1 by omega, Nat.mul_one, Nat.mod_mod]
    rcases Nat.lt_or_ge l 2 with hl2 | hl2
    · have hl1 : l = 1 := by omega
      subst hl1
      have hodd : Odd ((1 : ℤ) - (n : ℤ) + 1) := ⟨-(r : ℤ), by rw [hr]; push_cast; ring⟩
      refine ⟨(1 : ℤ) - (n : ℤ) + 1, hodd, ?_⟩
      have h := p246M5_lb_aux n 1 hodd {1}
      rw [Finset.card_singleton, Finset.sum_singleton, if_neg (by decide)] at h
      have h' : |(2 : ℤ) ^ 1 - 1| = 1 := by norm_num
      rw [h'] at h
      rw [p246_D_one, hmod]
      have h3 : ((1 * n : ℕ) : ℤ) ≤ ((2 * pairCount ((1 : ℤ) - (n : ℤ) + 1) n + 0 + 1 % 2 : ℕ) : ℤ) := by
        push_cast
        push_cast at h
        linarith
      exact_mod_cast h3
    · obtain ⟨q, hq⟩ : ∃ q, l / 2 = q + 1 := ⟨l / 2 - 1, by omega⟩
      have hodd : Odd ((2 : ℤ) ^ (l / 2) - 1 - (n : ℤ) + 1) :=
        ⟨(2 : ℤ) ^ q - (r : ℤ) - 1, by rw [hq, hr, pow_succ]; push_cast; ring⟩
      refine ⟨(2 : ℤ) ^ (l / 2) - 1 - (n : ℤ) + 1, hodd, ?_⟩
      have h := p246M5_lb_aux n ((2 : ℤ) ^ (l / 2) - 1) hodd (Finset.range l)
      rw [hcard, if_pos h0mem, p246_cost_mid_odd l] at h
      rw [p246_D_eq l hl2, hmod]
      have h3 : ((l * n : ℕ) : ℤ)
          ≤ ((2 * pairCount ((2 : ℤ) ^ (l / 2) - 1 - (n : ℤ) + 1) n + (p246_c l + 1) + l % 2 : ℕ) : ℤ) := by
        push_cast
        push_cast at h
        linarith
      exact_mod_cast h3

theorem p246_a_formula (n l : ℕ) (h1 : p246_b l ≤ n) (h2 : n ≤ p246_b (l + 1)) :
    2 * a n + p246_D (l + 1) + ((l + 1) * n) % 2 = (l + 1) * n := by
  have hub : ∀ s : ℤ, Odd s →
      2 * pairCount s n + p246_D (l + 1) + ((l + 1) * n) % 2 ≤ (l + 1) * n := by
    intro s hs
    obtain ⟨l0, h0⟩ := p246_ub s n hs
    have h3 := p246_opt n l l0 h1 h2
    have h4 := p246_D_even (l + 1)
    omega
  obtain ⟨s0, hs0, hlb⟩ := p246_lb n (l + 1) (by omega)
  have hub0 := hub s0 hs0
  have ha : a n = pairCount s0 n := by
    unfold a
    apply le_antisymm
    · refine csSup_le (Set.nonempty_of_mem (show pairCount s0 n ∈ {c | ∃ s : ℤ, Odd s ∧ pairCount s n = c}
        from ⟨s0, hs0, rfl⟩)) ?_
      rintro c ⟨s, hs, rfl⟩
      have := hub s hs
      omega
    · apply le_csSup
      · refine ⟨pairCount s0 n, ?_⟩
        rintro c ⟨s, hs, rfl⟩
        have := hub s hs
        omega
      · exact ⟨s0, hs0, rfl⟩
  rw [ha]
  omega

theorem p246_diff (n l : ℕ) (h1 : p246_b l ≤ n) (h2 : n + 1 ≤ p246_b (l + 1)) :
    a (n + 1) - a n = if Even n then (l + 1) / 2 else (l + 2) / 2 := by
  have e1 := p246_a_formula n l h1 (by omega)
  have e2 := p246_a_formula (n + 1) l (by omega) h2
  have e3 : (l + 1) * (n + 1) = (l + 1) * n + (l + 1) := by ring
  rw [e3] at e2
  by_cases hn : Even n
  · rw [if_pos hn]
    have hn2 : n % 2 = 0 := Nat.even_iff.mp hn
    have e4 : ((l + 1) * n) % 2 = 0 := by rw [Nat.mul_mod, hn2, Nat.mul_zero, Nat.zero_mod]
    omega
  · rw [if_neg hn]
    have hn2 : n % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hn)
    have e4 : ((l + 1) * n) % 2 = (l + 1) % 2 := by rw [Nat.mul_mod, hn2, Nat.mul_one, Nat.mod_mod]
    omega

end OeisA357574Completed

open OMA.S_oeis_a357574 OeisA357574Completed in
theorem OMA.solution : type_of% @OMA.S_oeis_a357574.main := by
  constructor
  · intro n k hn1 hn hk h1 h2
    obtain ⟨hb1, hb2⟩ := p246_thr_even n k hn1 hn hk h1 h2
    rcases Nat.lt_or_ge n (p246_b (2 * k)) with hc | hc
    · have e : 2 * k - 1 + 1 = 2 * k := by omega
      have h := p246_diff n (2 * k - 1) hb1 (by rw [e]; omega)
      rw [h, if_pos hn]
      omega
    · have h := p246_diff n (2 * k) hc hb2
      rw [h, if_pos hn]
      omega
  · intro n k hn hk h1 h2
    obtain ⟨hb1, hb2⟩ := p246_thr_odd n k hn hk h1 h2
    have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hn
    rcases Nat.lt_or_ge n (p246_b (2 * k - 1)) with hc | hc
    · have e : 2 * k - 2 + 1 = 2 * k - 1 := by omega
      have h := p246_diff n (2 * k - 2) hb1 (by rw [e]; omega)
      rw [h, if_neg hne]
      omega
    · have e : 2 * k - 1 + 1 = 2 * k := by omega
      have h := p246_diff n (2 * k - 1) hc (by rw [e]; exact hb2)
      rw [h, if_neg hne]
      omega
