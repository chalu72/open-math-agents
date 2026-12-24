import OMAStatements.S_oeis_a365440

import Mathlib

/-!
# OEIS A365440: the rows [1, 2^(k+1) − 3 zeros, −1, 1] are exactly the numbers of column k + 1

Notation for n ≥ 1: T_j = j(j+1)/2, e_j = 1 + (n − T_j)/j for T_j ≤ n (0 otherwise), D_j = 1 if T_j ≤ n and j ∣ n − T_j
(0 otherwise), A_s = e_1 − e_2 + e_3 − … (s terms), W_s = D_1 − D_2 + D_3 − … (s terms).

1. Numbers (`p218_halfRuns_eq`, `p218_e_pred`, `p218_A_pred`): `halfRuns n` is the list e_j − e_(j+1); e_j(n) − e_j(n−1) = D_j(n),
   hence `difference n i = D_(i+1) − D_(i+2)` and A_s(n) − A_s(n−1) = W_s(n). The row equals the pattern iff D_1 = D_J = 1 and
   D_j = 0 otherwise, J = 2^(k+1) (`p218_pattern_iff`).
2. Area (`p218_col_iff`, `p218_mem_layer`): the column heights of `area n` are A_(2t+1) on A_(2t) ≤ x < A_(2t+2) and A_(2t+2) on
   A_(2t+3) ≤ x < A_(2t+1); `layer n` is the set of cells between the column heights of n − 1 and of n, and it is symmetric.
3. Generic lemmas: `connected` is chain reachability (`p218_connected_iff`); a union of linked columns is chain-connected and,
   if consecutive columns share exactly one row, has width one (`p218_cols_reach`, `p218_ribbon_widthOne`); `cornersAt` as a
   table of the four cells around a vertex, and the number of sides of such a ribbon (`p218_ribbon_sides`).
4. Strip lemma (`p218_strip_lo`, `p218_rib_*`): if W = 1 on [1, s0) and W_(s0) = 0 (s0 even), the layer cells with x < A_(s0) form
   a ribbon that is connected, of width one, closed under adjacency inside the layer, and has 2·s0 sides.
5. Pattern ⟹ column k + 1 (`p218_backward`): the pattern gives the strip hypothesis with s0 = J and W = 0 from J on, so the
   layer is the ribbon and its mirror image (`p218_layer_cover`), each with 2J = 2^(k+2) sides.
6. Column k + 1 ⟹ pattern (`p218_forward`): by `p218_W_cases` either W ≥ 1 everywhere (then the layer is connected,
   `p218_layer_linked`), or some W = 2 before the first zero (then the layer contains a 2 × 2 block, `p218_layer_block`,
   impossible in a part of width one, `p218_no_block`), or the strip hypothesis holds for some s0. In the last case the two
   parts are the ribbon and its mirror image, 2·s0 = 2^(k+2), and a later D_j = 1 would give a layer cell outside both
   (`p218_next_odd`, `p218_layer_extra`).
7. The third conjunct: n = 2p with p ≥ 5 prime has D_j = 1 exactly for j ∈ {1, 4} (`p218_D_two_prime`), so it is in column 2.
-/

namespace OeisA365440Corrected
open OMA.S_oeis_a365440

-- ============ auxiliary definitions (complete; shared by all modules) ============
-- T j = j-th triangular number; m n = number of half-runs = max j with T j <= n
def p218_T (j : ℕ) : ℕ := j * (j + 1) / 2
def p218_m (n : ℕ) : ℕ := (Nat.sqrt (8 * n + 1) - 1) / 2
-- e n j = j-th endpoint (1-based; 0 for j = 0 and for j > m n); halfRuns n = [e 1 - e 2, e 2 - e 3, ...]
def p218_e (n j : ℕ) : ℕ := if 1 ≤ j ∧ p218_T j ≤ n then 1 + (n - p218_T j) / j else 0
-- D n j = 1 iff n is a sum of j consecutive positive integers
def p218_D (n j : ℕ) : ℕ := if 1 ≤ j ∧ p218_T j ≤ n ∧ j ∣ n - p218_T j then 1 else 0
-- alternating partial sums: A n s = e 1 - e 2 + e 3 - ... (s terms), W n s = D 1 - D 2 + D 3 - ... (s terms)
def p218_A (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | s + 1 => if s % 2 = 0 then p218_A n s + (p218_e n (s + 1) : ℤ) else p218_A n s - (p218_e n (s + 1) : ℤ)
def p218_W (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | s + 1 => if s % 2 = 0 then p218_W n s + (p218_D n (s + 1) : ℤ) else p218_W n s - (p218_D n (s + 1) : ℤ)
-- column height of area n
def p218_col (n x : ℕ) : ℕ := (heights n (halfRuns n ++ (halfRuns n).reverse))[x]?.getD 0
-- chain reachability inside s (the start p is not required to lie in s)
def p218_Reach (s : Finset Cell) (p q : Cell) : Prop :=
  Relation.ReflTransGen (fun a b : Cell => b ∈ s ∧ adjacent a b = true) p q
-- transposition
def p218_tr (s : Finset Cell) : Finset Cell := s.image Prod.swap
-- the first strip of layer n (cells with x < A n s0) and its mirror image
def p218_rib (n s0 : ℕ) : Finset Cell := (layer n).filter fun p => (p.1 : ℤ) < p218_A n s0
def p218_ribT (n s0 : ℕ) : Finset Cell := (layer n).filter fun p => (p.2 : ℤ) < p218_A n s0
-- strip hypothesis: W = 1 on [1, s0), W s0 = 0, s0 even
def p218_Strip (n s0 : ℕ) : Prop :=
  1 ≤ n ∧ 2 ≤ s0 ∧ s0 % 2 = 0 ∧ (∀ s : ℕ, 1 ≤ s → s < s0 → p218_W n s = 1) ∧ p218_W n s0 = 0
-- boolean form of cornersAt: membership with integer coordinates, corner table of the four cells around a vertex
-- (a = lower left, b = lower right, c = upper left, d = upper right)
def p218_has (s : Finset Cell) (x y : ℤ) : Bool := decide (0 ≤ x ∧ 0 ≤ y ∧ (x.toNat, y.toNat) ∈ s)
def p218_g (a b c d : Bool) : ℕ :=
  if a.toNat + b.toNat + c.toNat + d.toNat = 1 ∨ a.toNat + b.toNat + c.toNat + d.toNat = 3 then 1
  else if a.toNat + b.toNat + c.toNat + d.toNat = 2 ∧ ((a = true ∧ d = true) ∨ (b = true ∧ c = true)) then 2
  else 0


-- ===== M1 =====


-- ============ MODULE M1 numbers: e, D, A, W, halfRuns as a list (uses: nothing) ============
theorem p218M1_T_two (j : ℕ) : 2 * p218_T j = j * (j + 1) := by
  unfold p218_T
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd
theorem p218M1_T_succ (j : ℕ) : p218_T (j + 1) = p218_T j + (j + 1) := by
  have h1 := p218M1_T_two j
  have h2 := p218M1_T_two (j + 1)
  have h3 : (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) := by ring
  omega
theorem p218M1_T_one : p218_T 1 = 1 := by
  have h := p218M1_T_two 1
  omega
theorem p218M1_T_le (j : ℕ) : j ≤ p218_T j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => rw [p218M1_T_succ]; omega
theorem p218M1_e_val (n j : ℕ) (hj : 1 ≤ j) (h : p218_T j ≤ n) :
    p218_e n j = 1 + (n - p218_T j) / j := by
  unfold p218_e
  exact if_pos (And.intro hj h)
theorem p218M1_A_step_even (n s : ℕ) (hs : s % 2 = 0) :
    p218_A n (s + 1) = p218_A n s + (p218_e n (s + 1) : ℤ) := by
  rw [p218_A, if_pos hs]
theorem p218M1_A_step_odd (n s : ℕ) (hs : s % 2 = 1) :
    p218_A n (s + 1) = p218_A n s - (p218_e n (s + 1) : ℤ) := by
  have h : ¬ s % 2 = 0 := by omega
  rw [p218_A, if_neg h]
theorem p218M1_W_step_even (n s : ℕ) (hs : s % 2 = 0) :
    p218_W n (s + 1) = p218_W n s + (p218_D n (s + 1) : ℤ) := by
  rw [p218_W, if_pos hs]
theorem p218M1_W_step_odd (n s : ℕ) (hs : s % 2 = 1) :
    p218_W n (s + 1) = p218_W n s - (p218_D n (s + 1) : ℤ) := by
  have h : ¬ s % 2 = 0 := by omega
  rw [p218_W, if_neg h]
theorem p218M1_A_zero (n : ℕ) : p218_A n 0 = 0 := by
  rw [p218_A]
theorem p218M1_W_zero (n : ℕ) : p218_W n 0 = 0 := by
  rw [p218_W]

theorem p218_m_spec (n j : ℕ) : j ≤ p218_m n ↔ p218_T j ≤ n := by
  have hT := p218M1_T_two j
  have h1 : 1 ≤ Nat.sqrt (8 * n + 1) := by
    rw [Nat.le_sqrt]; omega
  have h2 : 2 * j + 1 ≤ Nat.sqrt (8 * n + 1) ↔ (2 * j + 1) * (2 * j + 1) ≤ 8 * n + 1 := Nat.le_sqrt
  have h3 : (2 * j + 1) * (2 * j + 1) = 4 * (j * (j + 1)) + 1 := by ring
  rw [h3] at h2
  unfold p218_m
  constructor
  · intro h
    have h4 : 2 * j + 1 ≤ Nat.sqrt (8 * n + 1) := by omega
    have h5 := h2.mp h4
    omega
  · intro h
    have h4 : 2 * j + 1 ≤ Nat.sqrt (8 * n + 1) := h2.mpr (by omega)
    omega
theorem p218_e_zero (n j : ℕ) (h : j = 0 ∨ n < p218_T j) : p218_e n j = 0 := by
  have hc : ¬ (1 ≤ j ∧ p218_T j ≤ n) := by omega
  unfold p218_e
  exact if_neg hc
theorem p218_e_one (n : ℕ) : p218_e n 1 = n := by
  have hT := p218M1_T_one
  by_cases h : 1 ≤ n
  · rw [p218M1_e_val n 1 (le_refl 1) (by omega), hT, Nat.div_one]
    omega
  · rw [p218_e_zero n 1 (Or.inr (by omega))]
    omega
theorem p218_e_pos (n j : ℕ) (hj : 1 ≤ j) (h : p218_T j ≤ n) : 1 ≤ p218_e n j := by
  rw [p218M1_e_val n j hj h]
  exact Nat.le_add_right 1 _
theorem p218_e_lt (n j : ℕ) (hj : 1 ≤ j) (h : p218_T j ≤ n) : p218_e n (j + 1) < p218_e n j := by
  have hpos := p218_e_pos n j hj h
  have hs := p218M1_T_succ j
  by_cases h2 : p218_T (j + 1) ≤ n
  · rw [p218M1_e_val n (j + 1) (by omega) h2, p218M1_e_val n j hj h]
    have e1 : n - p218_T j = (n - p218_T (j + 1)) + (j + 1) := by omega
    have e2 : (n - p218_T j) / (j + 1) = (n - p218_T (j + 1)) / (j + 1) + 1 := by
      rw [e1]
      exact Nat.add_div_right _ (by omega)
    have e3 : (n - p218_T j) / (j + 1) ≤ (n - p218_T j) / j :=
      Nat.div_le_div_left (by omega) (by omega)
    omega
  · rw [p218_e_zero n (j + 1) (Or.inr (by omega))]
    omega
theorem p218_e_anti (n j : ℕ) (hj : 1 ≤ j) : p218_e n (j + 1) ≤ p218_e n j := by
  by_cases h : p218_T j ≤ n
  · exact le_of_lt (p218_e_lt n j hj h)
  · have hs := p218M1_T_succ j
    rw [p218_e_zero n (j + 1) (Or.inr (by omega))]
    exact Nat.zero_le _
theorem p218_D_cases (n j : ℕ) : p218_D n j = 0 ∨ p218_D n j = 1 := by
  by_cases hc : 1 ≤ j ∧ p218_T j ≤ n ∧ j ∣ n - p218_T j
  · right
    unfold p218_D
    exact if_pos hc
  · left
    unfold p218_D
    exact if_neg hc
theorem p218_D_T (n j : ℕ) (h : p218_D n j = 1) : 1 ≤ j ∧ p218_T j ≤ n := by
  by_cases hc : 1 ≤ j ∧ p218_T j ≤ n ∧ j ∣ n - p218_T j
  · exact And.intro hc.1 hc.2.1
  · unfold p218_D at h
    rw [if_neg hc] at h
    omega
theorem p218_D_one (n : ℕ) (hn : 1 ≤ n) : p218_D n 1 = 1 := by
  have hT := p218M1_T_one
  have hc : 1 ≤ 1 ∧ p218_T 1 ≤ n ∧ 1 ∣ n - p218_T 1 :=
    And.intro (le_refl 1) (And.intro (by omega) (one_dvd _))
  unfold p218_D
  exact if_pos hc
theorem p218_e_pred (n j : ℕ) (hn : 1 ≤ n) : p218_e n j = p218_e (n - 1) j + p218_D n j := by
  by_cases hj : 1 ≤ j
  · by_cases h1 : p218_T j ≤ n
    · by_cases h2 : p218_T j ≤ n - 1
      · have hN : n - p218_T j = (n - 1 - p218_T j) + 1 := by omega
        have hd : (n - 1 - p218_T j + 1) / j
            = (n - 1 - p218_T j) / j + if j ∣ n - 1 - p218_T j + 1 then 1 else 0 := Nat.succ_div
        rw [p218M1_e_val n j hj h1, p218M1_e_val (n - 1) j hj h2, hN, hd]
        by_cases h3 : j ∣ n - 1 - p218_T j + 1
        · have hc : 1 ≤ j ∧ p218_T j ≤ n ∧ j ∣ n - p218_T j := by
            rw [hN]
            exact And.intro hj (And.intro h1 h3)
          have hD : p218_D n j = 1 := by
            unfold p218_D
            exact if_pos hc
          rw [if_pos h3, hD]
          omega
        · have hc : ¬ (1 ≤ j ∧ p218_T j ≤ n ∧ j ∣ n - p218_T j) := by
            rw [hN]
            exact fun hh => h3 hh.2.2
          have hD : p218_D n j = 0 := by
            unfold p218_D
            exact if_neg hc
          rw [if_neg h3, hD]
          omega
      · have hN : n - p218_T j = 0 := by omega
        have hc : 1 ≤ j ∧ p218_T j ≤ n ∧ j ∣ n - p218_T j := by
          rw [hN]
          exact And.intro hj (And.intro h1 (dvd_zero j))
        have hD : p218_D n j = 1 := by
          unfold p218_D
          exact if_pos hc
        rw [p218M1_e_val n j hj h1, p218_e_zero (n - 1) j (Or.inr (by omega)), hD, hN, Nat.zero_div]
    · have hc : ¬ (1 ≤ j ∧ p218_T j ≤ n ∧ j ∣ n - p218_T j) := fun hh => h1 hh.2.1
      have hD : p218_D n j = 0 := by
        unfold p218_D
        exact if_neg hc
      rw [p218_e_zero n j (Or.inr (by omega)), p218_e_zero (n - 1) j (Or.inr (by omega)), hD]
  · have hc : ¬ (1 ≤ j ∧ p218_T j ≤ n ∧ j ∣ n - p218_T j) := fun hh => hj hh.1
    have hD : p218_D n j = 0 := by
      unfold p218_D
      exact if_neg hc
    rw [p218_e_zero n j (Or.inl (by omega)), p218_e_zero (n - 1) j (Or.inl (by omega)), hD]
theorem p218_A_succ_even (n t : ℕ) :
    p218_A n (2 * t + 1) = p218_A n (2 * t) + (p218_e n (2 * t + 1) : ℤ) := by
  exact p218M1_A_step_even n (2 * t) (by omega)
theorem p218_A_succ_odd (n t : ℕ) :
    p218_A n (2 * t + 2) = p218_A n (2 * t + 1) - (p218_e n (2 * t + 2) : ℤ) := by
  exact p218M1_A_step_odd n (2 * t + 1) (by omega)
theorem p218_W_succ_even (n t : ℕ) :
    p218_W n (2 * t + 1) = p218_W n (2 * t) + (p218_D n (2 * t + 1) : ℤ) := by
  exact p218M1_W_step_even n (2 * t) (by omega)
theorem p218_W_succ_odd (n t : ℕ) :
    p218_W n (2 * t + 2) = p218_W n (2 * t + 1) - (p218_D n (2 * t + 2) : ℤ) := by
  exact p218M1_W_step_odd n (2 * t + 1) (by omega)
theorem p218_A_one (n : ℕ) : p218_A n 1 = (n : ℤ) := by
  have h : p218_A n (0 + 1) = p218_A n 0 + (p218_e n (0 + 1) : ℤ) :=
    p218M1_A_step_even n 0 (by omega)
  rw [p218M1_A_zero, Nat.zero_add, p218_e_one, zero_add] at h
  exact h
theorem p218M1_A_even_step (n t : ℕ) : p218_A n (2 * t) ≤ p218_A n (2 * (t + 1)) := by
  have h1 := p218_A_succ_even n t
  have h2 := p218_A_succ_odd n t
  have h3 : p218_e n (2 * t + 2) ≤ p218_e n (2 * t + 1) := p218_e_anti n (2 * t + 1) (by omega)
  have h4 : 2 * (t + 1) = 2 * t + 2 := by ring
  rw [h4]
  omega
theorem p218M1_A_odd_step (n t : ℕ) : p218_A n (2 * (t + 1) + 1) ≤ p218_A n (2 * t + 1) := by
  have h1 := p218_A_succ_odd n t
  have h2 : p218_A n (2 * t + 2 + 1) = p218_A n (2 * t + 2) + (p218_e n (2 * t + 2 + 1) : ℤ) :=
    p218M1_A_step_even n (2 * t + 2) (by omega)
  have h3 : p218_e n (2 * t + 2 + 1) ≤ p218_e n (2 * t + 2) := p218_e_anti n (2 * t + 2) (by omega)
  have h4 : 2 * (t + 1) + 1 = 2 * t + 2 + 1 := by ring
  rw [h4]
  omega
theorem p218_A_even_mono (n s t : ℕ) (h : s ≤ t) : p218_A n (2 * s) ≤ p218_A n (2 * t) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact le_refl _
  | succ d ih => exact le_trans ih (p218M1_A_even_step n (s + d))
theorem p218_A_odd_anti (n s t : ℕ) (h : s ≤ t) : p218_A n (2 * t + 1) ≤ p218_A n (2 * s + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact le_refl _
  | succ d ih => exact le_trans (p218M1_A_odd_step n (s + d)) ih
theorem p218_A_even_le_odd (n s t : ℕ) : p218_A n (2 * s) ≤ p218_A n (2 * t + 1) := by
  have key : ∀ u : ℕ, p218_A n (2 * u) ≤ p218_A n (2 * u + 1) := by
    intro u
    have h1 := p218_A_succ_even n u
    omega
  by_cases h : s ≤ t
  · exact le_trans (p218_A_even_mono n s t h) (key t)
  · exact le_trans (key s) (p218_A_odd_anti n t s (by omega))
theorem p218_A_nonneg (n s : ℕ) : 0 ≤ p218_A n s := by
  have h0 : p218_A n (2 * 0) = 0 := p218M1_A_zero n
  obtain ⟨u, hu⟩ : ∃ u : ℕ, s = 2 * u ∨ s = 2 * u + 1 := ⟨s / 2, by omega⟩
  rcases hu with rfl | rfl
  · have h := p218_A_even_mono n 0 u (Nat.zero_le u)
    rw [h0] at h
    exact h
  · have h := p218_A_even_le_odd n 0 u
    rw [h0] at h
    exact h
theorem p218_A_le (n s : ℕ) : p218_A n s ≤ (n : ℤ) := by
  have h1 : p218_A n (2 * 0 + 1) = (n : ℤ) := p218_A_one n
  obtain ⟨u, hu⟩ : ∃ u : ℕ, s = 2 * u ∨ s = 2 * u + 1 := ⟨s / 2, by omega⟩
  rcases hu with rfl | rfl
  · have h := p218_A_even_le_odd n u 0
    rw [h1] at h
    exact h
  · have h := p218_A_odd_anti n 0 u (Nat.zero_le u)
    rw [h1] at h
    exact h
theorem p218_A_pred (n s : ℕ) (hn : 1 ≤ n) : p218_A n s = p218_A (n - 1) s + p218_W n s := by
  induction s with
  | zero => rw [p218M1_A_zero, p218M1_A_zero, p218M1_W_zero, add_zero]
  | succ s ih =>
    have he := p218_e_pred n (s + 1) hn
    by_cases hs : s % 2 = 0
    · have a1 := p218M1_A_step_even n s hs
      have a2 := p218M1_A_step_even (n - 1) s hs
      have a3 := p218M1_W_step_even n s hs
      omega
    · have hs' : s % 2 = 1 := by omega
      have a1 := p218M1_A_step_odd n s hs'
      have a2 := p218M1_A_step_odd (n - 1) s hs'
      have a3 := p218M1_W_step_odd n s hs'
      omega
theorem p218M1_zip_map (f g : ℕ → ℕ) (l : List ℕ) :
    List.zipWith Nat.sub (List.map f l) (List.map g l) = List.map (fun i => f i - g i) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.zipWith_cons_cons, ih]
    rfl
theorem p218M1_drop_map (f : ℕ → ℕ) (k : ℕ) (hz : f (k + 1) = 0) :
    List.drop 1 (List.map f (List.range (k + 1))) ++ [0]
      = List.map (fun i => f (i + 1)) (List.range (k + 1)) := by
  have h1 : List.drop 1 (List.map f (List.range (k + 1)))
      = List.map (fun i => f (i + 1)) (List.range k) := by
    rw [List.range_succ_eq_map, List.map_cons, List.drop_succ_cons, List.drop_zero, List.map_map]
    rfl
  have h2 : List.map (fun i => f (i + 1)) (List.range (k + 1))
      = List.map (fun i => f (i + 1)) (List.range k) ++ [f (k + 1)] := by
    rw [List.range_succ, List.map_append, List.map_singleton]
  rw [h1, h2, hz]
theorem p218M1_halfRuns_unfold (n : ℕ) :
    halfRuns n = List.zipWith Nat.sub
      (List.map (fun i => 1 + (n - (i+1)*(i+2)/2) / (i+1)) (List.range (p218_m n)))
      (List.drop 1 (List.map (fun i => 1 + (n - (i+1)*(i+2)/2) / (i+1)) (List.range (p218_m n))) ++ [0]) :=
  rfl
theorem p218M1_endpoints (n : ℕ) :
    List.map (fun i => 1 + (n - (i+1)*(i+2)/2) / (i+1)) (List.range (p218_m n))
      = List.map (fun i => p218_e n (i + 1)) (List.range (p218_m n)) := by
  apply List.map_congr_left
  intro i hi
  have hi' : i < p218_m n := List.mem_range.mp hi
  have hT : p218_T (i + 1) ≤ n := (p218_m_spec n (i + 1)).mp (by omega)
  rw [p218M1_e_val n (i + 1) (by omega) hT]
  rfl
theorem p218_halfRuns_eq (n : ℕ) :
    halfRuns n = (List.range (p218_m n)).map (fun i => p218_e n (i + 1) - p218_e n (i + 2)) := by
  rw [p218M1_halfRuns_unfold, p218M1_endpoints]
  by_cases hm : p218_m n = 0
  · rw [hm]
    rfl
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, p218_m n = k + 1 := ⟨p218_m n - 1, by omega⟩
    have hz : p218_e n (k + 1 + 1) = 0 := by
      apply p218_e_zero
      right
      have h := p218_m_spec n (k + 1 + 1)
      omega
    rw [hk, p218M1_drop_map (fun i => p218_e n (i + 1)) k hz, p218M1_zip_map]
theorem p218_halfRuns_getD (n i : ℕ) :
    (halfRuns n)[i]?.getD 0 = p218_e n (i + 1) - p218_e n (i + 2) := by
  rw [p218_halfRuns_eq]
  by_cases hi : i < p218_m n
  · rw [List.getElem?_map, List.getElem?_range hi]
    rfl
  · have hlen : (List.map (fun i => p218_e n (i + 1) - p218_e n (i + 2)) (List.range (p218_m n))).length ≤ i := by
      rw [List.length_map, List.length_range]
      omega
    have hz : p218_e n (i + 1) = 0 := by
      apply p218_e_zero
      right
      have h := p218_m_spec n (i + 1)
      omega
    rw [List.getElem?_eq_none hlen, hz, Nat.zero_sub]
    rfl
theorem p218M1_W_const (n a : ℕ) (d : ℕ) (h : ∀ j : ℕ, a < j → j ≤ a + d → p218_D n j = 0) :
    p218_W n (a + d) = p218_W n a := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have ih' := ih (fun j h1 h2 => h j h1 (by omega))
    have hD : p218_D n (a + d + 1) = 0 := h (a + d + 1) (by omega) (by omega)
    have hW : p218_W n (a + d + 1) = p218_W n (a + d) := by
      by_cases hs : (a + d) % 2 = 0
      · have a3 := p218M1_W_step_even n (a + d) hs
        omega
      · have a3 := p218M1_W_step_odd n (a + d) (by omega)
        omega
    exact hW.trans ih'
theorem p218_W_of_pattern (n J : ℕ) (hn : 1 ≤ n) (hJ : J % 2 = 0) (hJ2 : 2 ≤ J)
    (h : ∀ j : ℕ, (p218_D n j = 1 ↔ (j = 1 ∨ j = J))) :
    p218_Strip n J ∧ ∀ s : ℕ, J ≤ s → p218_W n s = 0 := by
  have hD0 : ∀ j : ℕ, j ≠ 1 → j ≠ J → p218_D n j = 0 := by
    intro j h1 h2
    rcases p218_D_cases n j with h3 | h3
    · exact h3
    · have h4 := (h j).mp h3
      omega
  have hD1 : p218_D n (0 + 1) = 1 := (h 1).mpr (Or.inl rfl)
  have hW1 : p218_W n (0 + 1) = 1 := by
    have a3 := p218M1_W_step_even n 0 (by omega)
    have a0 := p218M1_W_zero n
    omega
  have hmid : ∀ s : ℕ, 1 ≤ s → s < J → p218_W n s = 1 := by
    intro s h1 h2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
    have hc := p218M1_W_const n 1 d (fun j h3 h4 => hD0 j (by omega) (by omega))
    exact hc.trans hW1
  obtain ⟨u, rfl⟩ : ∃ u : ℕ, J = u + 1 := ⟨J - 1, by omega⟩
  have hDJ : p218_D n (u + 1) = 1 := (h (u + 1)).mpr (Or.inr rfl)
  have hWu : p218_W n u = 1 := hmid u (by omega) (by omega)
  have hWJ : p218_W n (u + 1) = 0 := by
    have a3 := p218M1_W_step_odd n u (by omega)
    omega
  refine And.intro (And.intro hn (And.intro hJ2 (And.intro hJ (And.intro hmid hWJ)))) ?_
  intro s hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  have hc := p218M1_W_const n (u + 1) d (fun j h3 h4 => hD0 j (by omega) (by omega))
  exact hc.trans hWJ
theorem p218_D_of_W (n s0 : ℕ) (H : p218_Strip n s0) :
    p218_D n s0 = 1 ∧ ∀ j : ℕ, 1 < j → j < s0 → p218_D n j = 0 := by
  obtain ⟨hn, h2, hev, hmid, hW0⟩ := H
  constructor
  · obtain ⟨u, rfl⟩ : ∃ u : ℕ, s0 = u + 1 := ⟨s0 - 1, by omega⟩
    have hWu : p218_W n u = 1 := hmid u (by omega) (by omega)
    have a3 := p218M1_W_step_odd n u (by omega)
    omega
  · intro j h1 hj
    obtain ⟨u, rfl⟩ : ∃ u : ℕ, j = u + 1 := ⟨j - 1, by omega⟩
    have hWu : p218_W n u = 1 := hmid u (by omega) (by omega)
    have hWj : p218_W n (u + 1) = 1 := hmid (u + 1) (by omega) hj
    by_cases hs : u % 2 = 0
    · have a3 := p218M1_W_step_even n u hs
      omega
    · have a3 := p218M1_W_step_odd n u (by omega)
      omega
theorem p218_W_after (n J s1 : ℕ) (hJ : p218_W n J = 0)
    (hmid : ∀ j : ℕ, J < j → j < s1 → p218_D n j = 0) :
    ∀ s : ℕ, J ≤ s → s < s1 → p218_W n s = 0 := by
  intro s h1 h2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
  have hc := p218M1_W_const n J d (fun j h3 h4 => hmid j h3 (by omega))
  exact hc.trans hJ


-- ===== M2 =====


-- ============ MODULE M2 area: heights, column heights, rectangle form (uses: M1) ============
-- ---- internal: partial sums of the entries with even / odd index of a list ----
def p218M2_E (l : List ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => p218M2_E l k + l[2 * k]?.getD 0
def p218M2_O (l : List ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => p218M2_O l k + l[2 * k + 1]?.getD 0
theorem p218M2_E_zero (l : List ℕ) : p218M2_E l 0 = 0 := rfl
theorem p218M2_E_succ (l : List ℕ) (k : ℕ) :
    p218M2_E l (k + 1) = p218M2_E l k + l[2 * k]?.getD 0 := rfl
theorem p218M2_O_zero (l : List ℕ) : p218M2_O l 0 = 0 := rfl
theorem p218M2_O_succ (l : List ℕ) (k : ℕ) :
    p218M2_O l (k + 1) = p218M2_O l k + l[2 * k + 1]?.getD 0 := rfl
theorem p218M2_E_cons (a b : ℕ) (tail : List ℕ) (k : ℕ) :
    p218M2_E (a :: b :: tail) (k + 1) = a + p218M2_E tail k := by
  induction k with
  | zero =>
    rw [p218M2_E_succ, p218M2_E_zero, p218M2_E_zero]
    show 0 + (a :: b :: tail)[0]?.getD 0 = a + 0
    rw [List.getElem?_cons_zero, Option.getD_some, Nat.zero_add, Nat.add_zero]
  | succ k ih =>
    rw [p218M2_E_succ (a :: b :: tail) (k + 1), ih, p218M2_E_succ tail k]
    have h : (a :: b :: tail)[2 * (k + 1)]? = tail[2 * k]? := by
      show (a :: b :: tail)[2 * k + 1 + 1]? = tail[2 * k]?
      rw [List.getElem?_cons_succ, List.getElem?_cons_succ]
    rw [h, Nat.add_assoc]
theorem p218M2_O_cons (a b : ℕ) (tail : List ℕ) (k : ℕ) :
    p218M2_O (a :: b :: tail) (k + 1) = b + p218M2_O tail k := by
  induction k with
  | zero =>
    rw [p218M2_O_succ, p218M2_O_zero, p218M2_O_zero]
    show 0 + (a :: b :: tail)[0 + 1]?.getD 0 = b + 0
    rw [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Nat.zero_add, Nat.add_zero]
  | succ k ih =>
    rw [p218M2_O_succ (a :: b :: tail) (k + 1), ih, p218M2_O_succ tail k]
    have h : (a :: b :: tail)[2 * (k + 1) + 1]? = tail[2 * k + 1]? := by
      show (a :: b :: tail)[2 * k + 1 + 1 + 1]? = tail[2 * k + 1]?
      rw [List.getElem?_cons_succ, List.getElem?_cons_succ]
    rw [h, Nat.add_assoc]
-- (H1) the entry of `heights h l` at a position x in the k-th block
theorem p218M2_heights_get : ∀ (k : ℕ) (l : List ℕ) (h x : ℕ), 2 * k + 2 ≤ l.length →
    p218M2_E l k ≤ x → x < p218M2_E l (k + 1) → (heights h l)[x]?.getD 0 = h - p218M2_O l k := by
  intro k
  induction k with
  | zero =>
    intro l h x hl h1 h2
    match l, hl, h1, h2 with
    | [], hl, _, _ =>
      have h0 : ([] : List ℕ).length = 0 := rfl
      omega
    | [c], hl, _, _ =>
      have h0 : [c].length = 1 := rfl
      omega
    | a :: b :: tail, _, _, h2 =>
      rw [p218M2_E_cons, p218M2_E_zero] at h2
      have hx : x < (List.replicate a h).length := by rw [List.length_replicate]; omega
      rw [p218M2_O_zero, heights, List.getElem?_append_left hx, List.getElem?_replicate,
        if_pos (by omega)]
      rfl
  | succ k ih =>
    intro l h x hl h1 h2
    match l, hl, h1, h2 with
    | [], hl, _, _ =>
      have h0 : ([] : List ℕ).length = 0 := rfl
      omega
    | [c], hl, _, _ =>
      have h0 : [c].length = 1 := rfl
      omega
    | a :: b :: tail, hl, h1, h2 =>
      rw [p218M2_E_cons] at h1 h2
      have hl2 : 2 * k + 2 ≤ tail.length := by
        simp only [List.length_cons] at hl; omega
      have hx : (List.replicate a h).length ≤ x := by rw [List.length_replicate]; omega
      rw [p218M2_O_cons, heights, List.getElem?_append_right hx, List.length_replicate,
        ih tail (h - b) (x - a) hl2 (by omega) (by omega)]
      omega
-- (H2) the length of `heights h l`
theorem p218M2_heights_len : ∀ (l : List ℕ) (h : ℕ),
    (heights h l).length = p218M2_E l (l.length / 2)
  | [], _ => rfl
  | [c], h => by
    have h1 : heights h [c] = [] := rfl
    have h2 : [c].length / 2 = 0 := by simp only [List.length_cons, List.length_nil]
    simp only [h1, h2, p218M2_E_zero, List.length_nil]
  | a :: b :: tail, h => by
    have h2 : (a :: b :: tail).length / 2 = tail.length / 2 + 1 := by
      simp only [List.length_cons]; omega
    rw [heights, List.length_append, List.length_replicate, p218M2_heights_len tail (h - b), h2,
      p218M2_E_cons]
-- ---- internal: the list halfRuns n ++ (halfRuns n).reverse ----
def p218M2_rho (n j : ℕ) : ℕ := p218_e n j - p218_e n (j + 1)
theorem p218M2_rho_cast (n j : ℕ) (hj : 1 ≤ j) :
    (p218M2_rho n j : ℤ) = (p218_e n j : ℤ) - (p218_e n (j + 1) : ℤ) := by
  unfold p218M2_rho
  rw [Nat.cast_sub (p218_e_anti n j hj)]
theorem p218M2_T_one : p218_T 1 = 1 := rfl
theorem p218M2_m_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ p218_m n :=
  (p218_m_spec n 1).2 (by rw [p218M2_T_one]; exact hn)
theorem p218M2_m_zero (n : ℕ) (h : p218_m n = 0) : n = 0 := by
  by_contra hc
  have h1 := p218M2_m_pos n (by omega)
  omega
theorem p218M2_e_big (n j : ℕ) (h : p218_m n < j) : p218_e n j = 0 := by
  apply p218_e_zero
  right
  by_contra hc
  have h1 := (p218_m_spec n j).2 (by omega)
  omega
theorem p218M2_A_const (n s : ℕ) (h : p218_m n ≤ s) : p218_A n s = p218_A n (p218_m n) := by
  induction s with
  | zero =>
    have h0 : p218_m n = 0 := by omega
    rw [h0]
  | succ s ih =>
    by_cases hs : p218_m n ≤ s
    · rw [← ih hs]
      show (if s % 2 = 0 then p218_A n s + (p218_e n (s + 1) : ℤ)
        else p218_A n s - (p218_e n (s + 1) : ℤ)) = p218_A n s
      rw [p218M2_e_big n (s + 1) (by omega)]
      simp only [Nat.cast_zero, add_zero, sub_zero, ite_self]
    · have h0 : p218_m n = s + 1 := by omega
      rw [h0]
theorem p218M2_len (n : ℕ) : (halfRuns n).length = p218_m n := by
  rw [p218_halfRuns_eq, List.length_map, List.length_range]
theorem p218M2_lget (n i : ℕ) :
    (halfRuns n ++ (halfRuns n).reverse)[i]?.getD 0 =
      if i < p218_m n then p218M2_rho n (i + 1) else p218M2_rho n (2 * p218_m n - i) := by
  have hlen := p218M2_len n
  by_cases h : i < p218_m n
  · have h1 : i < (halfRuns n).length := by omega
    rw [if_pos h, List.getElem?_append_left h1, p218_halfRuns_getD]
    rfl
  · have h1 : (halfRuns n).length ≤ i := by omega
    rw [if_neg h, List.getElem?_append_right h1, hlen]
    by_cases h2 : i < 2 * p218_m n
    · have h3 : i - p218_m n < (halfRuns n).length := by omega
      rw [List.getElem?_reverse h3, hlen, p218_halfRuns_getD]
      unfold p218M2_rho
      rw [show p218_m n - 1 - (i - p218_m n) + 2 = 2 * p218_m n - i + 1 by omega,
        show p218_m n - 1 - (i - p218_m n) + 1 = 2 * p218_m n - i by omega]
    · have h3 : (halfRuns n).reverse.length ≤ i - p218_m n := by rw [List.length_reverse]; omega
      rw [List.getElem?_eq_none h3, show 2 * p218_m n - i = 0 by omega]
      unfold p218M2_rho
      rw [p218_e_zero n 0 (Or.inl rfl), Option.getD_none, Nat.zero_sub]
def p218M2_Es (n k : ℕ) : ℕ := p218M2_E (halfRuns n ++ (halfRuns n).reverse) k
def p218M2_Os (n k : ℕ) : ℕ := p218M2_O (halfRuns n ++ (halfRuns n).reverse) k
theorem p218M2_Es_zero (n : ℕ) : p218M2_Es n 0 = 0 := rfl
theorem p218M2_Os_zero (n : ℕ) : p218M2_Os n 0 = 0 := rfl
theorem p218M2_Es_succ (n k : ℕ) : p218M2_Es n (k + 1) = p218M2_Es n k +
    (if 2 * k < p218_m n then p218M2_rho n (2 * k + 1) else p218M2_rho n (2 * p218_m n - 2 * k)) :=
  congrArg (fun z => p218M2_Es n k + z) (p218M2_lget n (2 * k))
theorem p218M2_Os_succ (n k : ℕ) : p218M2_Os n (k + 1) = p218M2_Os n k +
    (if 2 * k + 1 < p218_m n then p218M2_rho n (2 * k + 2)
      else p218M2_rho n (2 * p218_m n - (2 * k + 1))) :=
  congrArg (fun z => p218M2_Os n k + z) (p218M2_lget n (2 * k + 1))
-- (S1), (S3): the even partial sums are a_(2k) in the first half and a_(2u+1), u = m - k, in the second half
theorem p218M2_Ecl (n : ℕ) : ∀ k u : ℕ, k + u = p218_m n →
    (k ≤ u → (p218M2_Es n k : ℤ) = p218_A n (2 * k)) ∧
    (u ≤ k → (p218M2_Es n k : ℤ) = p218_A n (2 * u + 1)) := by
  intro k
  induction k with
  | zero =>
    intro u hu
    refine ⟨fun _ => ?_, fun h => ?_⟩
    · rw [p218M2_Es_zero, Nat.cast_zero]
      rfl
    · have h0 : u = 0 := by omega
      subst h0
      have hn : n = 0 := p218M2_m_zero n (by omega)
      rw [p218M2_Es_zero, Nat.cast_zero]
      show (0 : ℤ) = p218_A n 1
      rw [p218_A_one]
      omega
  | succ k ih =>
    intro u hu
    obtain ⟨ih1, ih2⟩ := ih (u + 1) (by omega)
    have a1 : p218_A n (2 * k + 1) = p218_A n (2 * k) + (p218_e n (2 * k + 1) : ℤ) :=
      p218_A_succ_even n k
    have a2 : p218_A n (2 * k + 2) = p218_A n (2 * k + 1) - (p218_e n (2 * k + 2) : ℤ) :=
      p218_A_succ_odd n k
    have b2 : p218_A n (2 * u + 2) = p218_A n (2 * u + 1) - (p218_e n (2 * u + 2) : ℤ) :=
      p218_A_succ_odd n u
    have b3 : p218_A n (2 * u + 3) = p218_A n (2 * u + 2) + (p218_e n (2 * u + 3) : ℤ) :=
      p218_A_succ_even n (u + 1)
    have hs := p218M2_Es_succ n k
    by_cases hk : k ≤ u
    · rw [if_pos (by omega)] at hs
      have r : (p218M2_rho n (2 * k + 1) : ℤ) = (p218_e n (2 * k + 1) : ℤ) - (p218_e n (2 * k + 2) : ℤ) :=
        p218M2_rho_cast n (2 * k + 1) (by omega)
      have e1 := ih1 (by omega)
      have key : (p218M2_Es n (k + 1) : ℤ) = p218_A n (2 * k + 2) := by
        rw [hs]; push_cast; omega
      refine ⟨fun _ => key, fun h => ?_⟩
      rw [key, p218M2_A_const n (2 * k + 2) (by omega), p218M2_A_const n (2 * u + 1) (by omega)]
    · rw [if_neg (by omega), show 2 * p218_m n - 2 * k = 2 * u + 2 by omega] at hs
      have r : (p218M2_rho n (2 * u + 2) : ℤ) = (p218_e n (2 * u + 2) : ℤ) - (p218_e n (2 * u + 3) : ℤ) :=
        p218M2_rho_cast n (2 * u + 2) (by omega)
      have e2 : (p218M2_Es n k : ℤ) = p218_A n (2 * u + 3) := ih2 (by omega)
      refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
      rw [hs]; push_cast; omega
-- (S2), (S4): n minus the odd partial sums is a_(2k+1) in the first half and a_(2u), u = m - k, in the second
theorem p218M2_Ocl (n : ℕ) : ∀ k u : ℕ, k + u = p218_m n →
    (k + 1 ≤ u → (n : ℤ) - (p218M2_Os n k : ℤ) = p218_A n (2 * k + 1)) ∧
    (u ≤ k + 1 → (n : ℤ) - (p218M2_Os n k : ℤ) = p218_A n (2 * u)) := by
  intro k
  induction k with
  | zero =>
    intro u hu
    refine ⟨fun _ => ?_, fun h => ?_⟩
    · rw [p218M2_Os_zero, Nat.cast_zero, sub_zero]
      show (n : ℤ) = p218_A n 1
      rw [p218_A_one]
    · rw [p218M2_Os_zero, Nat.cast_zero, sub_zero, p218M2_A_const n (2 * u) (by omega)]
      rcases (by omega : p218_m n = 0 ∨ p218_m n = 1) with h0 | h0
      · have hn : n = 0 := p218M2_m_zero n h0
        have hz : p218_A n 0 = 0 := rfl
        rw [h0, hz]
        omega
      · rw [h0, p218_A_one]
  | succ k ih =>
    intro u hu
    obtain ⟨ih1, ih2⟩ := ih (u + 1) (by omega)
    have a2 : p218_A n (2 * k + 2) = p218_A n (2 * k + 1) - (p218_e n (2 * k + 2) : ℤ) :=
      p218_A_succ_odd n k
    have a3 : p218_A n (2 * k + 3) = p218_A n (2 * k + 2) + (p218_e n (2 * k + 3) : ℤ) :=
      p218_A_succ_even n (k + 1)
    have b1 : p218_A n (2 * u + 1) = p218_A n (2 * u) + (p218_e n (2 * u + 1) : ℤ) :=
      p218_A_succ_even n u
    have b2 : p218_A n (2 * u + 2) = p218_A n (2 * u + 1) - (p218_e n (2 * u + 2) : ℤ) :=
      p218_A_succ_odd n u
    have hs := p218M2_Os_succ n k
    by_cases hk : k < u
    · rw [if_pos (by omega)] at hs
      have r : (p218M2_rho n (2 * k + 2) : ℤ) = (p218_e n (2 * k + 2) : ℤ) - (p218_e n (2 * k + 3) : ℤ) :=
        p218M2_rho_cast n (2 * k + 2) (by omega)
      have e1 := ih1 (by omega)
      have key : (n : ℤ) - (p218M2_Os n (k + 1) : ℤ) = p218_A n (2 * k + 3) := by
        rw [hs]; push_cast; omega
      refine ⟨fun _ => key, fun h => ?_⟩
      rw [key, p218M2_A_const n (2 * k + 3) (by omega), p218M2_A_const n (2 * u) (by omega)]
    · rw [if_neg (by omega), show 2 * p218_m n - (2 * k + 1) = 2 * u + 1 by omega] at hs
      have r : (p218M2_rho n (2 * u + 1) : ℤ) = (p218_e n (2 * u + 1) : ℤ) - (p218_e n (2 * u + 2) : ℤ) :=
        p218M2_rho_cast n (2 * u + 1) (by omega)
      have e2 : (n : ℤ) - (p218M2_Os n k : ℤ) = p218_A n (2 * u + 2) := ih2 (by omega)
      refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
      rw [hs]; push_cast; omega
theorem p218M2_Es_m (n : ℕ) : p218M2_Es n (p218_m n) = n := by
  have h : (p218M2_Es n (p218_m n) : ℤ) = p218_A n 1 := ((p218M2_Ecl n (p218_m n) 0 rfl).2 (by omega))
  rw [p218_A_one] at h
  omega
theorem p218M2_find (n x : ℕ) : ∀ K : ℕ, x < p218M2_Es n K →
    ∃ k : ℕ, k < K ∧ p218M2_Es n k ≤ x ∧ x < p218M2_Es n (k + 1) := by
  intro K
  induction K with
  | zero =>
    intro h
    rw [p218M2_Es_zero] at h
    omega
  | succ K ih =>
    intro h
    by_cases h1 : x < p218M2_Es n K
    · obtain ⟨k, hk, h2, h3⟩ := ih h1
      exact ⟨k, by omega, h2, h3⟩
    · exact ⟨K, by omega, by omega, h⟩
-- ---- internal: column form ----
theorem p218M2_col_zero (n x : ℕ) (h : n ≤ x) : p218_col n x = 0 := by
  unfold p218_col
  rw [List.getElem?_eq_none, Option.getD_none]
  rw [p218M2_heights_len, List.length_append, List.length_reverse, p218M2_len,
    show (p218_m n + p218_m n) / 2 = p218_m n by omega]
  have h1 := p218M2_Es_m n
  unfold p218M2_Es at h1
  omega
theorem p218M2_colform (n x : ℕ) (hx : x < n) :
    (∃ t : ℕ, p218_A n (2 * t) ≤ (x : ℤ) ∧ (x : ℤ) < p218_A n (2 * t + 2) ∧
      (p218_col n x : ℤ) = p218_A n (2 * t + 1)) ∨
    (∃ t : ℕ, p218_A n (2 * t + 3) ≤ (x : ℤ) ∧ (x : ℤ) < p218_A n (2 * t + 1) ∧
      (p218_col n x : ℤ) = p218_A n (2 * t + 2)) := by
  obtain ⟨k, hk, h1, h2⟩ := p218M2_find n x (p218_m n) (by rw [p218M2_Es_m]; exact hx)
  have hcol : p218_col n x = n - p218M2_Os n k := by
    unfold p218_col p218M2_Os
    apply p218M2_heights_get k _ n x _ h1 h2
    rw [List.length_append, List.length_reverse, p218M2_len]
    omega
  obtain ⟨u, hu⟩ : ∃ u : ℕ, k + 1 + u = p218_m n := ⟨p218_m n - k - 1, by omega⟩
  obtain ⟨o1, o2⟩ := p218M2_Ocl n k (u + 1) (by omega)
  obtain ⟨e1, e2⟩ := p218M2_Ecl n k (u + 1) (by omega)
  obtain ⟨f1, f2⟩ := p218M2_Ecl n (k + 1) u (by omega)
  by_cases hku : k ≤ u
  · left
    have g1 := e1 (by omega)
    have g3 := o1 (by omega)
    have g4 := p218_A_nonneg n (2 * k + 1)
    have g2 : (p218M2_Es n (k + 1) : ℤ) = p218_A n (2 * k + 2) := by
      by_cases hk2 : k + 1 ≤ u
      · exact f1 hk2
      · rw [f2 (by omega), p218M2_A_const n (2 * u + 1) (by omega),
          p218M2_A_const n (2 * k + 2) (by omega)]
    exact ⟨k, by omega, by omega, by omega⟩
  · right
    have g1 : (p218M2_Es n k : ℤ) = p218_A n (2 * u + 3) := e2 (by omega)
    have g2 := f2 (by omega)
    have g3 : (n : ℤ) - (p218M2_Os n k : ℤ) = p218_A n (2 * u + 2) := o2 (by omega)
    have g4 := p218_A_nonneg n (2 * u + 2)
    exact ⟨u, by omega, by omega, by omega⟩
theorem p218M2_col_le (n x : ℕ) : p218_col n x ≤ n := by
  by_cases hx : x < n
  · rcases p218M2_colform n x hx with ⟨t, _, _, h3⟩ | ⟨t, _, _, h3⟩
    · have h4 := p218_A_le n (2 * t + 1)
      omega
    · have h4 := p218_A_le n (2 * t + 2)
      omega
  · rw [p218M2_col_zero n x (by omega)]
    omega
-- for x < n: the column form, for x ≥ n: height 0
theorem p218M2_cases (n x : ℕ) :
    (n ≤ x ∧ p218_col n x = 0) ∨
    (∃ t : ℕ, p218_A n (2 * t) ≤ (x : ℤ) ∧ (x : ℤ) < p218_A n (2 * t + 2) ∧
      (p218_col n x : ℤ) = p218_A n (2 * t + 1)) ∨
    (∃ t : ℕ, p218_A n (2 * t + 3) ≤ (x : ℤ) ∧ (x : ℤ) < p218_A n (2 * t + 1) ∧
      (p218_col n x : ℤ) = p218_A n (2 * t + 2)) := by
  by_cases hx : x < n
  · exact Or.inr (p218M2_colform n x hx)
  · exact Or.inl ⟨by omega, p218M2_col_zero n x (by omega)⟩
-- monotonicity of A in a form convenient for omega (indices 2*t+c)
theorem p218M2_ev (n s t : ℕ) (h : s ≤ t) : p218_A n (2 * s + 2) ≤ p218_A n (2 * t + 2) :=
  p218_A_even_mono n (s + 1) (t + 1) (by omega)
theorem p218M2_ev0 (n s t : ℕ) (h : s + 1 ≤ t) : p218_A n (2 * s + 2) ≤ p218_A n (2 * t) :=
  p218_A_even_mono n (s + 1) t h
theorem p218M2_od (n s t : ℕ) (h : s ≤ t) : p218_A n (2 * t + 3) ≤ p218_A n (2 * s + 3) :=
  p218_A_odd_anti n (s + 1) (t + 1) (by omega)
theorem p218M2_od1 (n s t : ℕ) (h : s + 1 ≤ t) : p218_A n (2 * t + 1) ≤ p218_A n (2 * s + 3) :=
  p218_A_odd_anti n (s + 1) t h
theorem p218M2_eo (n s t : ℕ) : p218_A n (2 * s + 2) ≤ p218_A n (2 * t + 1) :=
  p218_A_even_le_odd n (s + 1) t
theorem p218M2_eo3 (n s t : ℕ) : p218_A n (2 * s + 2) ≤ p218_A n (2 * t + 3) :=
  p218_A_even_le_odd n (s + 1) (t + 1)
theorem p218M2_col_out (n t x : ℕ) (h : p218_A n (2 * t) ≤ (x : ℤ)) :
    (p218_col n x : ℤ) ≤ p218_A n (2 * t + 1) := by
  rcases p218M2_cases n x with ⟨_, h0⟩ | ⟨k, h1, h2, h3⟩ | ⟨u, h1, h2, h3⟩
  · have h4 := p218_A_nonneg n (2 * t + 1)
    omega
  · by_cases hkt : t ≤ k
    · have h4 := p218_A_odd_anti n t k hkt
      omega
    · have h4 := p218M2_ev0 n k t (by omega)
      omega
  · have h4 := p218M2_eo n u t
    omega
theorem p218M2_col_first (n t x : ℕ) (h1 : p218_A n (2 * t) ≤ (x : ℤ))
    (h2 : (x : ℤ) < p218_A n (2 * t + 2)) : (p218_col n x : ℤ) = p218_A n (2 * t + 1) := by
  rcases p218M2_cases n x with ⟨h0, _⟩ | ⟨k, k1, k2, k3⟩ | ⟨u, k1, k2, k3⟩
  · have h4 := p218_A_le n (2 * t + 2)
    omega
  · rcases Nat.lt_trichotomy k t with hc | hc | hc
    · have h4 := p218M2_ev0 n k t (by omega)
      omega
    · subst hc
      exact k3
    · have h4 := p218M2_ev0 n t k (by omega)
      omega
  · have h4 := p218M2_eo3 n t u
    omega
theorem p218M2_col_second (n t x : ℕ) (h1 : p218_A n (2 * t + 3) ≤ (x : ℤ))
    (h2 : (x : ℤ) < p218_A n (2 * t + 1)) : (p218_col n x : ℤ) = p218_A n (2 * t + 2) := by
  rcases p218M2_cases n x with ⟨h0, _⟩ | ⟨k, k1, k2, k3⟩ | ⟨u, k1, k2, k3⟩
  · have h4 := p218_A_le n (2 * t + 1)
    omega
  · have h4 := p218M2_eo3 n k t
    omega
  · rcases Nat.lt_trichotomy u t with hc | hc | hc
    · have h4 := p218M2_od1 n u t (by omega)
      omega
    · subst hc
      exact k3
    · have h4 := p218M2_od1 n t u (by omega)
      omega
theorem p218M2_col_iff (n x y : ℕ) :
    y < p218_col n x ↔ ∃ t : ℕ,
      ((x : ℤ) < p218_A n (2 * t + 2) ∧ (y : ℤ) < p218_A n (2 * t + 1)) ∨
      ((x : ℤ) < p218_A n (2 * t + 1) ∧ (y : ℤ) < p218_A n (2 * t + 2)) := by
  constructor
  · intro hy
    rcases p218M2_cases n x with ⟨_, h0⟩ | ⟨k, k1, k2, k3⟩ | ⟨u, k1, k2, k3⟩
    · omega
    · exact ⟨k, Or.inl ⟨k2, by omega⟩⟩
    · exact ⟨u, Or.inr ⟨k2, by omega⟩⟩
  · rintro ⟨t, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rcases p218M2_cases n x with ⟨h0, _⟩ | ⟨k, k1, k2, k3⟩ | ⟨u, k1, k2, k3⟩
      · have h4 := p218_A_le n (2 * t + 2)
        omega
      · by_cases hkt : k ≤ t
        · have h4 := p218_A_odd_anti n k t hkt
          omega
        · have h4 := p218M2_ev0 n t k (by omega)
          omega
      · have h4 := p218M2_eo3 n t u
        omega
    · rcases p218M2_cases n x with ⟨h0, _⟩ | ⟨k, k1, k2, k3⟩ | ⟨u, k1, k2, k3⟩
      · have h4 := p218_A_le n (2 * t + 1)
        omega
      · have h4 := p218M2_eo n t k
        omega
      · by_cases hut : t ≤ u
        · have h4 := p218M2_ev n t u hut
          omega
        · have h4 := p218M2_od1 n u t (by omega)
          omega
theorem p218M2_A_two_pos (n : ℕ) (hn : 1 ≤ n) : 0 < p218_A n 2 := by
  have h2 : p218_A n 2 = p218_A n 1 - (p218_e n 2 : ℤ) := p218_A_succ_odd n 0
  have h3 : p218_e n 2 < p218_e n 1 := p218_e_lt n 1 (le_refl 1) (by rw [p218M2_T_one]; exact hn)
  have h4 := p218_e_one n
  rw [h2, p218_A_one]
  omega
-- ---- interface lemmas of M2 (skeleton statements, skeleton order) ----
theorem p218_mem_area (n x y : ℕ) : (x, y) ∈ area n ↔ y < p218_col n x := by
  have hc : (x, y) ∈ area n ↔ ((x < n ∧ y < n) ∧ y < p218_col n x) := by
    unfold area p218_col
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  rw [hc]
  constructor
  · exact fun h => h.2
  · intro h
    have h1 := p218M2_col_le n x
    refine ⟨⟨?_, by omega⟩, h⟩
    by_contra hx
    rw [p218M2_col_zero n x (by omega)] at h
    omega
theorem p218_col_iff (n x y : ℕ) :
    y < p218_col n x ↔ ∃ t : ℕ,
      ((x : ℤ) < p218_A n (2 * t + 2) ∧ (y : ℤ) < p218_A n (2 * t + 1)) ∨
      ((x : ℤ) < p218_A n (2 * t + 1) ∧ (y : ℤ) < p218_A n (2 * t + 2)) :=
  p218M2_col_iff n x y
theorem p218_col_first (n t x : ℕ) (h1 : p218_A n (2 * t) ≤ (x : ℤ)) (h2 : (x : ℤ) < p218_A n (2 * t + 2)) :
    (p218_col n x : ℤ) = p218_A n (2 * t + 1) :=
  p218M2_col_first n t x h1 h2
theorem p218_col_second (n t x : ℕ) (h1 : p218_A n (2 * t + 3) ≤ (x : ℤ))
    (h2 : (x : ℤ) < p218_A n (2 * t + 1)) : (p218_col n x : ℤ) = p218_A n (2 * t + 2) :=
  p218M2_col_second n t x h1 h2
theorem p218_col_out (n t x : ℕ) (h : p218_A n (2 * t) ≤ (x : ℤ)) :
    (p218_col n x : ℤ) ≤ p218_A n (2 * t + 1) :=
  p218M2_col_out n t x h
theorem p218_col_anti (n x x' : ℕ) (h : x ≤ x') : p218_col n x' ≤ p218_col n x := by
  by_contra hc
  have h1 : p218_col n x < p218_col n x' := by omega
  rw [p218_col_iff] at h1
  have h2 : p218_col n x < p218_col n x := by
    rw [p218_col_iff]
    obtain ⟨t, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := h1
    · exact ⟨t, Or.inl ⟨by omega, h4⟩⟩
    · exact ⟨t, Or.inr ⟨by omega, h4⟩⟩
  omega
theorem p218_col_le (n x : ℕ) : p218_col n x ≤ n :=
  p218M2_col_le n x
theorem p218_col_pos (n x : ℕ) (h : x < n) : 1 ≤ p218_col n x := by
  have h1 : 0 < p218_col n x := by
    rw [p218_col_iff]
    refine ⟨0, Or.inr ⟨?_, ?_⟩⟩
    · show (x : ℤ) < p218_A n 1
      rw [p218_A_one]
      omega
    · have h2 := p218M2_A_two_pos n (by omega)
      show ((0 : ℕ) : ℤ) < p218_A n 2
      rw [Nat.cast_zero]
      exact h2
  omega
theorem p218_col_zero (n x : ℕ) (h : n ≤ x) : p218_col n x = 0 :=
  p218M2_col_zero n x h
theorem p218_col_swap (n x y : ℕ) : y < p218_col n x ↔ x < p218_col n y := by
  rw [p218_col_iff, p218_col_iff]
  constructor
  · rintro ⟨t, h | h⟩
    · exact ⟨t, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨t, Or.inl ⟨h.2, h.1⟩⟩
  · rintro ⟨t, h | h⟩
    · exact ⟨t, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨t, Or.inl ⟨h.2, h.1⟩⟩
theorem p218_mem_layer (n x y : ℕ) :
    (x, y) ∈ layer n ↔ (p218_col (n - 1) x ≤ y ∧ y < p218_col n x) := by
  unfold layer
  rw [Finset.mem_sdiff, p218_mem_area, p218_mem_area]
  omega
theorem p218_layer_swap (n x y : ℕ) : (x, y) ∈ layer n ↔ (y, x) ∈ layer n := by
  rw [p218_mem_layer, p218_mem_layer]
  have h1 := p218_col_swap n x y
  have h2 := p218_col_swap (n - 1) x y
  omega
theorem p218_layer_corner (n : ℕ) (hn : 1 ≤ n) : (0, n - 1) ∈ layer n := by
  rw [p218_mem_layer]
  have h1 := p218_col_le (n - 1) 0
  have h2 := p218_col_pos n 0 (by omega)
  have h3 : (p218_col n 0 : ℤ) = p218_A n 1 := by
    apply p218_col_first n 0 0
    · have h0 : p218_A n (2 * 0) = ((0 : ℕ) : ℤ) := rfl
      exact le_of_eq h0
    · have h4 := p218M2_A_two_pos n hn
      show ((0 : ℕ) : ℤ) < p218_A n 2
      rw [Nat.cast_zero]
      exact h4
  rw [p218_A_one] at h3
  omega


-- ===== M3 =====


-- ============ MODULE M3 generic: connectivity, separation, transposition, linked columns (uses: nothing) ============
theorem p218_adjacent_iff (p q : Cell) :
    adjacent p q = true ↔
      ((p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨ (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))) := by
  unfold adjacent
  rw [decide_eq_true_iff]
  rcases Nat.le_total p.1 q.1 with h1 | h1
  · rcases Nat.le_total p.2 q.2 with h2 | h2
    · rw [Nat.min_eq_left h1, Nat.min_eq_left h2]
      omega
    · rw [Nat.min_eq_left h1, Nat.min_eq_right h2]
      omega
  · rcases Nat.le_total p.2 q.2 with h2 | h2
    · rw [Nat.min_eq_right h1, Nat.min_eq_left h2]
      omega
    · rw [Nat.min_eq_right h1, Nat.min_eq_right h2]
      omega

theorem p218M3_mem_spread (s C : Finset Cell) (q : Cell) :
    q ∈ spread s C ↔ (q ∈ C ∨ (q ∈ s ∧ ∃ a ∈ C, adjacent a q = true)) := by
  unfold spread
  rw [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h | ⟨h1, a, ha⟩)
    · exact Or.inl h
    · rw [Finset.mem_filter] at ha
      exact Or.inr ⟨h1, a, ha.1, ha.2⟩
  · rintro (h | ⟨h1, a, ha1, ha2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, a, Finset.mem_filter.mpr ⟨ha1, ha2⟩⟩

theorem p218M3_subset_spread (s C : Finset Cell) : C ⊆ spread s C := by
  intro q hq
  exact (p218M3_mem_spread s C q).mpr (Or.inl hq)

-- the start lies in every iterate
theorem p218M3_start_mem (s : Finset Cell) (p : Cell) (k : ℕ) : p ∈ (spread s)^[k] {p} := by
  induction k with
  | zero => exact Finset.mem_singleton_self p
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact p218M3_subset_spread s _ ih

-- the iterates stay inside s
theorem p218M3_iter_subset (s : Finset Cell) (p : Cell) (hp : p ∈ s) (k : ℕ) :
    (spread s)^[k] {p} ⊆ s := by
  induction k with
  | zero =>
    intro q hq
    rw [Function.iterate_zero, id_eq, Finset.mem_singleton] at hq
    rw [hq]
    exact hp
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply', p218M3_mem_spread] at hq
    rcases hq with h | h
    · exact ih h
    · exact h.1

-- every cell of an iterate is chain-reachable from the start
theorem p218M3_iter_reach (s : Finset Cell) (p : Cell) (k : ℕ) :
    ∀ q : Cell, q ∈ (spread s)^[k] {p} → p218_Reach s p q := by
  induction k with
  | zero =>
    intro q hq
    rw [Function.iterate_zero, id_eq, Finset.mem_singleton] at hq
    rw [hq]
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply', p218M3_mem_spread] at hq
    rcases hq with h | ⟨h1, a, ha1, ha2⟩
    · exact ih q h
    · exact Relation.ReflTransGen.tail (ih a ha1) ⟨h1, ha2⟩

-- a spread-closed set contains everything chain-reachable from its cells
theorem p218M3_closed_reach (s C : Finset Cell) (hC : spread s C = C) (a q : Cell) (ha : a ∈ C)
    (hr : p218_Reach s a q) : q ∈ C := by
  unfold p218_Reach at hr
  induction hr with
  | refl => exact ha
  | tail _ hbc ih =>
    rw [← hC, p218M3_mem_spread]
    exact Or.inr ⟨hbc.1, _, ih, hbc.2⟩

-- the iteration either has stabilised or has gained a cell in every step
theorem p218M3_iter_grow (s : Finset Cell) (p : Cell) (k : ℕ) :
    (∃ j : ℕ, j ≤ k ∧ spread s ((spread s)^[j] {p}) = (spread s)^[j] {p}) ∨
      k + 1 ≤ ((spread s)^[k] {p}).card := by
  induction k with
  | zero =>
    right
    rw [Function.iterate_zero, id_eq, Finset.card_singleton]
  | succ k ih =>
    rcases ih with ⟨j, hj, hfix⟩ | hcard
    · exact Or.inl ⟨j, Nat.le_succ_of_le hj, hfix⟩
    · by_cases hfix : spread s ((spread s)^[k] {p}) = (spread s)^[k] {p}
      · exact Or.inl ⟨k, Nat.le_succ k, hfix⟩
      · right
        rw [Function.iterate_succ_apply']
        have hss : (spread s)^[k] {p} ⊂ spread s ((spread s)^[k] {p}) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨p218M3_subset_spread s _, fun h => hfix h.symm⟩
        have hlt := Finset.card_lt_card hss
        omega

-- after card s steps the iteration is spread-closed
theorem p218M3_iter_closed (s : Finset Cell) (p : Cell) (hp : p ∈ s) :
    spread s ((spread s)^[s.card] {p}) = (spread s)^[s.card] {p} := by
  rcases p218M3_iter_grow s p s.card with ⟨j, hj, hfix⟩ | hcard
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    have h1 : (spread s)^[s.card] {p} = (spread s)^[j] {p} := by
      rw [hd, Nat.add_comm j d, Function.iterate_add_apply]
      exact Function.iterate_fixed hfix d
    rw [h1]
    exact hfix
  · have hle := Finset.card_le_card (p218M3_iter_subset s p hp s.card)
    omega

theorem p218_connected_iff (s : Finset Cell) :
    connected s ↔ (s.Nonempty ∧ ∀ p ∈ s, ∀ q ∈ s, p218_Reach s p q) := by
  unfold connected
  rw [Finset.filter_eq_self]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    intro p hp q hq
    apply p218M3_iter_reach s p s.card q
    rw [h p hp]
    exact hq
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    intro p hp
    apply Finset.Subset.antisymm (p218M3_iter_subset s p hp s.card)
    intro q hq
    exact p218M3_closed_reach s _ (p218M3_iter_closed s p hp) p q (p218M3_start_mem s p s.card)
      (h p hp q hq)

theorem p218_reach_mono (s L : Finset Cell) (h : s ⊆ L) (p q : Cell) (hr : p218_Reach s p q) :
    p218_Reach L p q := by
  unfold p218_Reach at hr ⊢
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih ⟨h hbc.1, hbc.2⟩

theorem p218_reach_closed (L R : Finset Cell)
    (hcl : ∀ a ∈ R, ∀ b ∈ L, adjacent a b = true → b ∈ R) (p q : Cell) (hp : p ∈ R)
    (hr : p218_Reach L p q) : q ∈ R := by
  unfold p218_Reach at hr
  induction hr with
  | refl => exact hp
  | tail _ hbc ih => exact hcl _ ih _ hbc.1 hbc.2

theorem p218_separated_iff (s t : Finset Cell) :
    separated s t ↔ ∀ p ∈ s, ∀ q ∈ t, adjacent p q = false := by
  unfold separated
  rw [Finset.filter_eq_empty_iff]
  constructor
  · intro h p hp q hq
    have h2 : ¬ (adjacent p q = true) := @h (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)
    exact Bool.eq_false_iff.mpr h2
  · intro h x hx hadj
    rw [Finset.mem_product] at hx
    exact Bool.false_ne_true ((h x.1 hx.1 x.2 hx.2).symm.trans hadj)

theorem p218M3_adj_symm (p q : Cell) (h : adjacent p q = true) : adjacent q p = true := by
  rw [p218_adjacent_iff] at h ⊢
  omega

theorem p218_separated_comm (s t : Finset Cell) (h : separated s t) : separated t s := by
  rw [p218_separated_iff] at h ⊢
  intro p hp q hq
  apply Bool.eq_false_iff.mpr
  intro hadj
  have h2 := h q hq p hp
  rw [p218M3_adj_symm p q hadj] at h2
  exact Bool.false_ne_true h2.symm

theorem p218_reach_part (L s t : Finset Cell) (hst : s ∪ t = L) (hsep : separated s t) (p q : Cell)
    (hp : p ∈ s) (hr : p218_Reach L p q) : q ∈ s := by
  rw [p218_separated_iff] at hsep
  unfold p218_Reach at hr
  induction hr with
  | refl => exact hp
  | tail _ hbc ih =>
    have hb := hbc.1
    rw [← hst, Finset.mem_union] at hb
    rcases hb with hb | hb
    · exact hb
    · have h2 := hsep _ ih _ hb
      rw [hbc.2] at h2
      exact absurd h2.symm Bool.false_ne_true

theorem p218_widthOne_iff (s : Finset Cell) :
    widthOne s ↔ ∀ p ∈ s, ∀ q ∈ s, (p.1 : ℤ) - (p.2 : ℤ) = (q.1 : ℤ) - (q.2 : ℤ) → p = q := by
  unfold widthOne
  rw [Finset.card_image_iff]
  constructor
  · intro h p hp q hq e
    exact h (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hq) e
  · intro h p hp q hq e
    exact h p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq) e

theorem p218_mem_tr (s : Finset Cell) (x y : ℕ) : (x, y) ∈ p218_tr s ↔ (y, x) ∈ s := by
  unfold p218_tr
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨a1, a2⟩, ha, hsw⟩
    have h1 : a2 = x := congrArg Prod.fst hsw
    have h2 : a1 = y := congrArg Prod.snd hsw
    rw [← h1, ← h2]
    exact ha
  · intro h
    exact ⟨(y, x), h, rfl⟩

theorem p218M3_tr_tr (s : Finset Cell) : p218_tr (p218_tr s) = s := by
  ext ⟨x, y⟩
  rw [p218_mem_tr, p218_mem_tr]

theorem p218M3_adj_swap (a b : Cell) (h : adjacent a b = true) :
    adjacent (Prod.swap a) (Prod.swap b) = true := by
  rw [p218_adjacent_iff] at h ⊢
  rw [Prod.fst_swap, Prod.fst_swap, Prod.snd_swap, Prod.snd_swap]
  omega

theorem p218M3_reach_swap (s : Finset Cell) (p q : Cell) (hr : p218_Reach s p q) :
    p218_Reach (p218_tr s) (Prod.swap p) (Prod.swap q) := by
  unfold p218_Reach at hr ⊢
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    refine Relation.ReflTransGen.tail ih ⟨?_, p218M3_adj_swap _ _ hbc.2⟩
    unfold p218_tr
    exact Finset.mem_image_of_mem Prod.swap hbc.1

theorem p218M3_tr_reach_all (s : Finset Cell) (h : ∀ p ∈ s, ∀ q ∈ s, p218_Reach s p q) :
    ∀ p ∈ p218_tr s, ∀ q ∈ p218_tr s, p218_Reach (p218_tr s) p q := by
  intro p hp q hq
  obtain ⟨px, py⟩ := p
  obtain ⟨qx, qy⟩ := q
  rw [p218_mem_tr] at hp hq
  exact p218M3_reach_swap s (py, px) (qy, qx) (h _ hp _ hq)

theorem p218_tr_connected (s : Finset Cell) : connected (p218_tr s) ↔ connected s := by
  rw [p218_connected_iff, p218_connected_iff]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨⟨x, y⟩, hx⟩ := hne
      exact ⟨(y, x), (p218_mem_tr s x y).mp hx⟩
    · have h2 := p218M3_tr_reach_all (p218_tr s) h
      rw [p218M3_tr_tr] at h2
      exact h2
  · rintro ⟨hne, h⟩
    refine ⟨?_, p218M3_tr_reach_all s h⟩
    obtain ⟨⟨x, y⟩, hx⟩ := hne
    exact ⟨(y, x), (p218_mem_tr s y x).mpr hx⟩

theorem p218M3_tr_widthOne_imp (s : Finset Cell) (h : widthOne s) : widthOne (p218_tr s) := by
  rw [p218_widthOne_iff] at h ⊢
  intro p hp q hq e
  obtain ⟨px, py⟩ := p
  obtain ⟨qx, qy⟩ := q
  rw [p218_mem_tr] at hp hq
  have e1 : (px : ℤ) - (py : ℤ) = (qx : ℤ) - (qy : ℤ) := e
  have e2 : (py : ℤ) - (px : ℤ) = (qy : ℤ) - (qx : ℤ) := by omega
  have h2 : (py, px) = (qy, qx) := h (py, px) hp (qy, qx) hq e2
  rw [Prod.mk.injEq] at h2 ⊢
  exact ⟨h2.2, h2.1⟩

theorem p218_tr_widthOne (s : Finset Cell) : widthOne (p218_tr s) ↔ widthOne s := by
  constructor
  · intro h
    have h2 := p218M3_tr_widthOne_imp (p218_tr s) h
    rw [p218M3_tr_tr] at h2
    exact h2
  · exact p218M3_tr_widthOne_imp s

-- inside one column: a cell and the cell d rows above it are linked both ways
theorem p218M3_col_up (s : Finset Cell) (x0 x1 : ℕ) (lo hi : ℕ → ℕ)
    (hs : ∀ x y : ℕ, (x, y) ∈ s ↔ (x0 ≤ x ∧ x < x1 ∧ lo x ≤ y ∧ y < hi x)) (x y : ℕ) :
    ∀ d : ℕ, (x, y) ∈ s → (x, y + d) ∈ s →
      p218_Reach s (x, y) (x, y + d) ∧ p218_Reach s (x, y + d) (x, y) := by
  intro d
  induction d with
  | zero =>
    intro _ _
    exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | succ d ih =>
    intro h1 h2
    have h3 : (x, y + d) ∈ s := by
      rw [hs] at h1 h2 ⊢
      omega
    obtain ⟨ihu, ihd⟩ := ih h1 h3
    constructor
    · refine Relation.ReflTransGen.tail ihu ⟨h2, ?_⟩
      rw [p218_adjacent_iff]
      exact Or.inl ⟨rfl, Or.inl rfl⟩
    · refine Relation.ReflTransGen.head ⟨h3, ?_⟩ ihd
      rw [p218_adjacent_iff]
      exact Or.inl ⟨rfl, Or.inr rfl⟩

theorem p218M3_col_reach (s : Finset Cell) (x0 x1 : ℕ) (lo hi : ℕ → ℕ)
    (hs : ∀ x y : ℕ, (x, y) ∈ s ↔ (x0 ≤ x ∧ x < x1 ∧ lo x ≤ y ∧ y < hi x)) (x y y' : ℕ)
    (h1 : (x, y) ∈ s) (h2 : (x, y') ∈ s) : p218_Reach s (x, y) (x, y') := by
  rcases Nat.le_total y y' with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (p218M3_col_up s x0 x1 lo hi hs x y d h1 h2).1
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (p218M3_col_up s x0 x1 lo hi hs x y' d h2 h1).2

-- neighbouring columns are linked both ways through their common row
theorem p218M3_col_step (s : Finset Cell) (x0 x1 : ℕ) (lo hi : ℕ → ℕ)
    (hs : ∀ x y : ℕ, (x, y) ∈ s ↔ (x0 ≤ x ∧ x < x1 ∧ lo x ≤ y ∧ y < hi x))
    (hlink : ∀ x : ℕ, x0 ≤ x → x + 1 < x1 →
      ∃ y : ℕ, lo x ≤ y ∧ y < hi x ∧ lo (x + 1) ≤ y ∧ y < hi (x + 1))
    (x y y' : ℕ) (h1 : (x, y) ∈ s) (h2 : (x + 1, y') ∈ s) :
    p218_Reach s (x, y) (x + 1, y') ∧ p218_Reach s (x + 1, y') (x, y) := by
  have hx : x0 ≤ x ∧ x + 1 < x1 := by
    rw [hs] at h1 h2
    omega
  obtain ⟨yc, c1, c2, c3, c4⟩ := hlink x hx.1 hx.2
  have m1 : (x, yc) ∈ s := by
    rw [hs] at h1 ⊢
    omega
  have m2 : (x + 1, yc) ∈ s := by
    rw [hs] at h2 ⊢
    omega
  have a1 : adjacent (x, yc) (x + 1, yc) = true := by
    rw [p218_adjacent_iff]
    exact Or.inr ⟨rfl, Or.inl rfl⟩
  have a2 : adjacent (x + 1, yc) (x, yc) = true := by
    rw [p218_adjacent_iff]
    exact Or.inr ⟨rfl, Or.inr rfl⟩
  constructor
  · exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.tail (p218M3_col_reach s x0 x1 lo hi hs x y yc h1 m1) ⟨m2, a1⟩)
      (p218M3_col_reach s x0 x1 lo hi hs (x + 1) yc y' m2 h2)
  · exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.tail (p218M3_col_reach s x0 x1 lo hi hs (x + 1) y' yc h2 m2) ⟨m1, a2⟩)
      (p218M3_col_reach s x0 x1 lo hi hs x yc y m1 h1)

-- columns at distance d are linked both ways
theorem p218M3_cols_far (s : Finset Cell) (x0 x1 : ℕ) (lo hi : ℕ → ℕ)
    (hs : ∀ x y : ℕ, (x, y) ∈ s ↔ (x0 ≤ x ∧ x < x1 ∧ lo x ≤ y ∧ y < hi x))
    (hlink : ∀ x : ℕ, x0 ≤ x → x + 1 < x1 →
      ∃ y : ℕ, lo x ≤ y ∧ y < hi x ∧ lo (x + 1) ≤ y ∧ y < hi (x + 1))
    (x y : ℕ) (h1 : (x, y) ∈ s) :
    ∀ d y' : ℕ, (x + d, y') ∈ s →
      p218_Reach s (x, y) (x + d, y') ∧ p218_Reach s (x + d, y') (x, y) := by
  intro d
  induction d with
  | zero =>
    intro y' h2
    exact ⟨p218M3_col_reach s x0 x1 lo hi hs x y y' h1 h2,
      p218M3_col_reach s x0 x1 lo hi hs x y' y h2 h1⟩
  | succ d ih =>
    intro y' h2
    have hx : x0 ≤ x + d ∧ x + d + 1 < x1 := by
      rw [hs] at h1 h2
      omega
    obtain ⟨yc, c1, c2, c3, c4⟩ := hlink (x + d) hx.1 hx.2
    have m1 : (x + d, yc) ∈ s := by
      rw [hs]
      omega
    obtain ⟨i1, i2⟩ := ih yc m1
    obtain ⟨j1, j2⟩ := p218M3_col_step s x0 x1 lo hi hs hlink (x + d) yc y' m1 h2
    exact ⟨Relation.ReflTransGen.trans i1 j1, Relation.ReflTransGen.trans j2 i2⟩

theorem p218_cols_reach (s : Finset Cell) (x0 x1 : ℕ) (lo hi : ℕ → ℕ)
    (hs : ∀ x y : ℕ, (x, y) ∈ s ↔ (x0 ≤ x ∧ x < x1 ∧ lo x ≤ y ∧ y < hi x))
    (hlink : ∀ x : ℕ, x0 ≤ x → x + 1 < x1 →
      ∃ y : ℕ, lo x ≤ y ∧ y < hi x ∧ lo (x + 1) ≤ y ∧ y < hi (x + 1)) :
    ∀ p ∈ s, ∀ q ∈ s, p218_Reach s p q := by
  intro p hp q hq
  obtain ⟨px, py⟩ := p
  obtain ⟨qx, qy⟩ := q
  rcases Nat.le_total px qx with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (p218M3_cols_far s x0 x1 lo hi hs hlink px py hp d qy hq).1
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (p218M3_cols_far s x0 x1 lo hi hs hlink qx qy hq d py hp).2

-- x - lo x grows by at least 1 per column of a ribbon
theorem p218M3_ribbon_diag (x0 x1 : ℕ) (lo hi : ℕ → ℕ)
    (hne : ∀ x : ℕ, x0 ≤ x → x < x1 → lo x < hi x)
    (hlink : ∀ x : ℕ, x0 ≤ x → x + 1 < x1 → hi (x + 1) = lo x + 1) (x : ℕ) (hx : x0 ≤ x) :
    ∀ d : ℕ, x + d < x1 →
      (x : ℤ) - (lo x : ℤ) + (d : ℤ) ≤ ((x + d : ℕ) : ℤ) - (lo (x + d) : ℤ) := by
  intro d
  induction d with
  | zero =>
    intro _
    rw [Nat.add_zero, Nat.cast_zero, add_zero]
  | succ d ih =>
    intro h
    have i1 := ih (by omega)
    have i2 : lo (x + (d + 1)) < hi (x + (d + 1)) := hne (x + (d + 1)) (by omega) h
    have i3 : hi (x + (d + 1)) = lo (x + d) + 1 := hlink (x + d) (by omega) (by omega)
    omega

theorem p218_ribbon_widthOne (s : Finset Cell) (x0 x1 : ℕ) (lo hi : ℕ → ℕ)
    (hs : ∀ x y : ℕ, (x, y) ∈ s ↔ (x0 ≤ x ∧ x < x1 ∧ lo x ≤ y ∧ y < hi x))
    (hne : ∀ x : ℕ, x0 ≤ x → x < x1 → lo x < hi x)
    (hlink : ∀ x : ℕ, x0 ≤ x → x + 1 < x1 → hi (x + 1) = lo x + 1) : widthOne s := by
  rw [p218_widthOne_iff]
  have key : ∀ x y x' y' : ℕ, (x, y) ∈ s → (x', y') ∈ s → x < x' →
      (x : ℤ) - (y : ℤ) < (x' : ℤ) - (y' : ℤ) := by
    intro x y x' y' h1 h2 hlt
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hs] at h1 h2
    have i1 := p218M3_ribbon_diag x0 x1 lo hi hne hlink x h1.1 d (by omega)
    have i3 : hi (x + d + 1) = lo (x + d) + 1 := hlink (x + d) (by omega) (by omega)
    omega
  intro p hp q hq e
  obtain ⟨px, py⟩ := p
  obtain ⟨qx, qy⟩ := q
  have e1 : (px : ℤ) - (py : ℤ) = (qx : ℤ) - (qy : ℤ) := e
  rcases Nat.lt_trichotomy px qx with h | h | h
  · have h2 := key px py qx qy hp hq h
    omega
  · have h3 : py = qy := by omega
    rw [h, h3]
  · have h2 := key qx qy px py hq hp h
    omega


-- ===== M4 =====


-- ============ MODULE M4 generic: corners (uses: p218_adjacent_iff of M3 only) ============
-- membership flag with integer coordinates
theorem p218M4_has_iff (s : Finset Cell) (x y : ℤ) :
    p218_has s x y = true ↔ ∃ a b : ℕ, (a : ℤ) = x ∧ (b : ℤ) = y ∧ (a, b) ∈ s := by
  unfold p218_has
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨x.toNat, y.toNat, by omega, by omega, h3⟩
  · rintro ⟨a, b, h1, h2, h3⟩
    subst h1
    subst h2
    rw [Int.toNat_natCast, Int.toNat_natCast]
    exact ⟨by omega, by omega, h3⟩

-- the number of cells of s at a given integer position is the flag
theorem p218M4_sum_pt (s : Finset Cell) (x y : ℤ) :
    (∑ p ∈ s, (if ((p.1 : ℤ) = x ∧ (p.2 : ℤ) = y) then (1 : ℕ) else 0)) = (p218_has s x y).toNat := by
  by_cases h : p218_has s x y = true
  · rw [h, Bool.toNat_true]
    obtain ⟨a, b, h1, h2, h3⟩ := (p218M4_has_iff s x y).mp h
    have e : ∀ p ∈ s, (if ((p.1 : ℤ) = x ∧ (p.2 : ℤ) = y) then (1 : ℕ) else 0) =
        (if p = (a, b) then (1 : ℕ) else 0) := by
      intro p _
      obtain ⟨px, py⟩ := p
      dsimp only
      by_cases hp : (px, py) = (a, b)
      · have hp' : ((px : ℤ) = x ∧ (py : ℤ) = y) := by
          rw [Prod.mk.injEq] at hp
          omega
        rw [if_pos hp, if_pos hp']
      · have hp' : ¬ ((px : ℤ) = x ∧ (py : ℤ) = y) := by
          rw [Prod.mk.injEq] at hp
          omega
        rw [if_neg hp, if_neg hp']
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq', if_pos h3]
  · have h' : p218_has s x y = false := by
      rw [← Bool.not_eq_true]
      exact h
    rw [h', Bool.toNat_false]
    apply Finset.sum_eq_zero
    intro p hp
    have hp' : ¬ ((p.1 : ℤ) = x ∧ (p.2 : ℤ) = y) := by
      intro hc
      exact h ((p218M4_has_iff s x y).mpr ⟨p.1, p.2, hc.1, hc.2, hp⟩)
    rw [if_neg hp']

-- the cells of s around a vertex: their number
theorem p218M4_near_card (s : Finset Cell) (vx vy : ℕ) :
    (s.filter fun p => (vx, vy) ∈ vertices p).card =
      (p218_has s ((vx : ℤ) - 1) ((vy : ℤ) - 1)).toNat + (p218_has s (vx : ℤ) ((vy : ℤ) - 1)).toNat
        + (p218_has s ((vx : ℤ) - 1) (vy : ℤ)).toNat + (p218_has s (vx : ℤ) (vy : ℤ)).toNat := by
  rw [Finset.card_filter, ← p218M4_sum_pt, ← p218M4_sum_pt, ← p218M4_sum_pt, ← p218M4_sum_pt,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  obtain ⟨px, py⟩ := p
  unfold vertices
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  split_ifs <;> omega

-- the cells of s around a vertex: no adjacent pair iff no two flags of a side
theorem p218M4_near_adj (s : Finset Cell) (vx vy : ℕ) :
    (((s.filter fun p => (vx, vy) ∈ vertices p) ×ˢ (s.filter fun p => (vx, vy) ∈ vertices p)).filter
        fun p => adjacent p.1 p.2) = ∅ ↔
      (¬ (p218_has s ((vx : ℤ) - 1) ((vy : ℤ) - 1) = true ∧ p218_has s (vx : ℤ) ((vy : ℤ) - 1) = true) ∧
       ¬ (p218_has s ((vx : ℤ) - 1) ((vy : ℤ) - 1) = true ∧ p218_has s ((vx : ℤ) - 1) (vy : ℤ) = true) ∧
       ¬ (p218_has s (vx : ℤ) ((vy : ℤ) - 1) = true ∧ p218_has s (vx : ℤ) (vy : ℤ) = true) ∧
       ¬ (p218_has s ((vx : ℤ) - 1) (vy : ℤ) = true ∧ p218_has s (vx : ℤ) (vy : ℤ) = true)) := by
  have hv : ∀ px py : ℕ, (vx, vy) ∈ vertices (px, py) ↔
      ((vx = px ∨ vx = px + 1) ∧ (vy = py ∨ vy = py + 1)) := by
    intro px py
    unfold vertices
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [Finset.filter_eq_empty_iff]
  constructor
  · intro H
    have key : ∀ x y x' y' : ℤ, p218_has s x y = true → p218_has s x' y' = true →
        (x = (vx : ℤ) - 1 ∨ x = (vx : ℤ)) → (y = (vy : ℤ) - 1 ∨ y = (vy : ℤ)) →
        (x' = (vx : ℤ) - 1 ∨ x' = (vx : ℤ)) → (y' = (vy : ℤ) - 1 ∨ y' = (vy : ℤ)) →
        ((x = x' ∧ (y + 1 = y' ∨ y' + 1 = y)) ∨ (y = y' ∧ (x + 1 = x' ∨ x' + 1 = x))) → False := by
      intro x y x' y' h1 h2 hx hy hx' hy' hadj
      obtain ⟨a, b, ha, hb, hab⟩ := (p218M4_has_iff _ _ _).mp h1
      obtain ⟨c, d, hc, hd, hcd⟩ := (p218M4_has_iff _ _ _).mp h2
      have m1 : (vx, vy) ∈ vertices (a, b) := (hv a b).mpr (by omega)
      have m2 : (vx, vy) ∈ vertices (c, d) := (hv c d).mpr (by omega)
      have m3 : adjacent (a, b) (c, d) = true := by
        rw [p218_adjacent_iff]
        dsimp only
        omega
      exact @H ((a, b), (c, d))
        (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hab, m1⟩, Finset.mem_filter.mpr ⟨hcd, m2⟩⟩) m3
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun h => key _ _ _ _ h.1 h.2 (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact fun h => key _ _ _ _ h.1 h.2 (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact fun h => key _ _ _ _ h.1 h.2 (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact fun h => key _ _ _ _ h.1 h.2 (by omega) (by omega) (by omega) (by omega) (by omega)
  · rintro ⟨hAB, hAC, hBD, hCD⟩ ⟨⟨px, py⟩, ⟨qx, qy⟩⟩ hm hadj
    simp only [Finset.mem_product, Finset.mem_filter, hv] at hm
    obtain ⟨⟨hps, hpv⟩, ⟨hqs, hqv⟩⟩ := hm
    have hadj' := (p218_adjacent_iff (px, py) (qx, qy)).mp hadj
    dsimp only at hadj'
    have fA : ∀ a b : ℕ, (a, b) ∈ s → a + 1 = vx → b + 1 = vy →
        p218_has s ((vx : ℤ) - 1) ((vy : ℤ) - 1) = true :=
      fun a b h e1 e2 => (p218M4_has_iff _ _ _).mpr ⟨a, b, by omega, by omega, h⟩
    have fB : ∀ a b : ℕ, (a, b) ∈ s → a = vx → b + 1 = vy →
        p218_has s (vx : ℤ) ((vy : ℤ) - 1) = true :=
      fun a b h e1 e2 => (p218M4_has_iff _ _ _).mpr ⟨a, b, by omega, by omega, h⟩
    have fC : ∀ a b : ℕ, (a, b) ∈ s → a + 1 = vx → b = vy →
        p218_has s ((vx : ℤ) - 1) (vy : ℤ) = true :=
      fun a b h e1 e2 => (p218M4_has_iff _ _ _).mpr ⟨a, b, by omega, by omega, h⟩
    have fD : ∀ a b : ℕ, (a, b) ∈ s → a = vx → b = vy →
        p218_has s (vx : ℤ) (vy : ℤ) = true :=
      fun a b h e1 e2 => (p218M4_has_iff _ _ _).mpr ⟨a, b, by omega, by omega, h⟩
    by_cases e1 : vx = px <;> by_cases e2 : vy = py <;> by_cases e3 : vx = qx <;> by_cases e4 : vy = qy <;>
    first
      | omega
      | exact hAB ⟨fA _ _ hps (by omega) (by omega), fB _ _ hqs (by omega) (by omega)⟩
      | exact hAB ⟨fA _ _ hqs (by omega) (by omega), fB _ _ hps (by omega) (by omega)⟩
      | exact hAC ⟨fA _ _ hps (by omega) (by omega), fC _ _ hqs (by omega) (by omega)⟩
      | exact hAC ⟨fA _ _ hqs (by omega) (by omega), fC _ _ hps (by omega) (by omega)⟩
      | exact hBD ⟨fB _ _ hps (by omega) (by omega), fD _ _ hqs (by omega) (by omega)⟩
      | exact hBD ⟨fB _ _ hqs (by omega) (by omega), fD _ _ hps (by omega) (by omega)⟩
      | exact hCD ⟨fC _ _ hps (by omega) (by omega), fD _ _ hqs (by omega) (by omega)⟩
      | exact hCD ⟨fC _ _ hqs (by omega) (by omega), fD _ _ hps (by omega) (by omega)⟩

-- the corner table in terms of the number of cells and the adjacency condition
theorem p218M4_tbl (N : ℕ) (E : Prop) [Decidable E] (a b c d : Bool)
    (hN : N = a.toNat + b.toNat + c.toNat + d.toNat)
    (hE : E ↔ (¬ (a = true ∧ b = true) ∧ ¬ (a = true ∧ c = true) ∧ ¬ (b = true ∧ d = true) ∧
      ¬ (c = true ∧ d = true))) :
    (if N = 1 ∨ N = 3 then 1 else if N = 2 ∧ E then 2 else 0) = p218_g a b c d := by
  subst hN
  by_cases hE' : E
  · have h := hE.mp hE'
    simp only [hE', and_true]
    revert h
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  · have h : ¬ (¬ (a = true ∧ b = true) ∧ ¬ (a = true ∧ c = true) ∧ ¬ (b = true ∧ d = true) ∧
        ¬ (c = true ∧ d = true)) := fun h' => hE' (hE.mpr h')
    simp only [hE', and_false, if_false]
    revert h
    cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem p218_cornersAt_bool (s : Finset Cell) (vx vy : ℕ) :
    cornersAt s (vx, vy) =
      p218_g (p218_has s ((vx : ℤ) - 1) ((vy : ℤ) - 1)) (p218_has s (vx : ℤ) ((vy : ℤ) - 1))
        (p218_has s ((vx : ℤ) - 1) (vy : ℤ)) (p218_has s (vx : ℤ) (vy : ℤ)) := by
  unfold cornersAt
  exact p218M4_tbl _ _ _ _ _ _ (p218M4_near_card s vx vy) (p218M4_near_adj s vx vy)

-- a vertex touched by no cell has no corner
theorem p218M4_cornersAt_zero (s : Finset Cell) (v : Cell) (h : ∀ p ∈ s, v ∉ vertices p) :
    cornersAt s v = 0 := by
  have e : (s.filter fun p => v ∈ vertices p) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp
    exact h p hp
  unfold cornersAt
  simp only [e, Finset.card_empty]
  have h1 : ¬ ((0 : ℕ) = 1 ∨ (0 : ℕ) = 3) := by omega
  rw [if_neg h1, if_neg]
  intro h2
  exact absurd h2.1 (by omega)

theorem p218_sides_box (s : Finset Cell) (X Y : ℕ) (h : ∀ p ∈ s, p.1 < X ∧ p.2 < Y) :
    sides s = ∑ vx ∈ Finset.range (X + 1), ∑ vy ∈ Finset.range (Y + 1), cornersAt s (vx, vy) := by
  have hv : ∀ (v p : Cell), v ∈ vertices p → v.1 ≤ p.1 + 1 ∧ v.2 ≤ p.2 + 1 := by
    intro v p hvp
    obtain ⟨vx, vy⟩ := v
    obtain ⟨px, py⟩ := p
    unfold vertices at hvp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hvp
    dsimp only
    omega
  unfold sides
  rw [← Finset.sum_product (Finset.range (X + 1)) (Finset.range (Y + 1)) (cornersAt s)]
  apply Finset.sum_subset
  · intro v hv'
    rw [Finset.mem_biUnion] at hv'
    obtain ⟨p, hp, hvp⟩ := hv'
    have h1 := hv v p hvp
    have h2 := h p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    omega
  · intro v _ hv'
    apply p218M4_cornersAt_zero
    intro p hp hvp
    exact hv' (Finset.mem_biUnion.mpr ⟨p, hp, hvp⟩)

theorem p218M4_has_tr (s : Finset Cell) (x y : ℤ) : p218_has (p218_tr s) x y = p218_has s y x := by
  have e : (x.toNat, y.toNat) ∈ p218_tr s ↔ (y.toNat, x.toNat) ∈ s := by
    unfold p218_tr
    rw [Finset.mem_image]
    constructor
    · rintro ⟨⟨a, b⟩, hab, e⟩
      rw [Prod.swap_prod_mk, Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1
      subst e2
      exact hab
    · intro h
      exact ⟨(y.toNat, x.toNat), h, rfl⟩
  unfold p218_has
  rw [decide_eq_decide, e]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, h3⟩

theorem p218M4_g_symm (a b c d : Bool) : p218_g a b c d = p218_g a c b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem p218_tr_sides (s : Finset Cell) : sides (p218_tr s) = sides s := by
  have hb : ∀ p ∈ s, p.1 < s.sup (fun p : Cell => p.1 + p.2) + 1 ∧
      p.2 < s.sup (fun p : Cell => p.1 + p.2) + 1 := by
    intro p hp
    have h1 := Finset.le_sup (f := fun p : Cell => p.1 + p.2) hp
    omega
  have hb' : ∀ p ∈ p218_tr s, p.1 < s.sup (fun p : Cell => p.1 + p.2) + 1 ∧
      p.2 < s.sup (fun p : Cell => p.1 + p.2) + 1 := by
    intro p hp
    unfold p218_tr at hp
    rw [Finset.mem_image] at hp
    obtain ⟨q, hq, e⟩ := hp
    have h1 := hb q hq
    subst e
    exact ⟨h1.2, h1.1⟩
  rw [p218_sides_box _ _ _ hb', p218_sides_box _ _ _ hb, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [p218_cornersAt_bool, p218_cornersAt_bool, p218M4_has_tr, p218M4_has_tr, p218M4_has_tr,
    p218M4_has_tr, p218M4_g_symm]

-- ---- the ribbon: flags of a column are an interval ----
def p218M4_iv (l h : ℕ) (y : ℤ) : Bool := decide ((l : ℤ) ≤ y ∧ y < (h : ℤ))

theorem p218M4_iv_cases (l h : ℕ) (y : ℤ) :
    (p218M4_iv l h y = true ∧ (l : ℤ) ≤ y ∧ y < (h : ℤ)) ∨
      (p218M4_iv l h y = false ∧ (y < (l : ℤ) ∨ (h : ℤ) ≤ y)) := by
  unfold p218M4_iv
  by_cases hc : ((l : ℤ) ≤ y ∧ y < (h : ℤ))
  · left
    exact ⟨decide_eq_true hc, hc⟩
  · right
    exact ⟨decide_eq_false hc, by omega⟩

theorem p218M4_has_col (s : Finset Cell) (x0 x1 : ℕ) (lo hi : ℕ → ℕ)
    (hs : ∀ x y : ℕ, (x, y) ∈ s ↔ (x0 ≤ x ∧ x < x1 ∧ lo x ≤ y ∧ y < hi x))
    (a : ℕ) (ha0 : x0 ≤ a) (ha1 : a < x1) (x y : ℤ) (hx : x = (a : ℤ)) :
    p218_has s x y = p218M4_iv (lo a) (hi a) y := by
  subst hx
  unfold p218_has p218M4_iv
  rw [decide_eq_decide, hs, Int.toNat_natCast]
  omega

theorem p218M4_has_out (s : Finset Cell) (x0 x1 : ℕ) (lo hi : ℕ → ℕ)
    (hs : ∀ x y : ℕ, (x, y) ∈ s ↔ (x0 ≤ x ∧ x < x1 ∧ lo x ≤ y ∧ y < hi x))
    (x y : ℤ) (hx : x < (x0 : ℤ) ∨ (x1 : ℤ) ≤ x) : p218_has s x y = false := by
  unfold p218_has
  rw [decide_eq_false_iff_not, hs]
  omega

-- per-vertex corner tables
theorem p218M4_pt_edgeL (l h vy : ℕ) (hlh : l < h) :
    p218_g false (p218M4_iv l h ((vy : ℤ) - 1)) false (p218M4_iv l h (vy : ℤ)) =
      (if vy = l then 1 else 0) + (if vy = h then 1 else 0) := by
  rcases p218M4_iv_cases l h ((vy : ℤ) - 1) with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
  rcases p218M4_iv_cases l h (vy : ℤ) with ⟨hd, hd'⟩ | ⟨hd, hd'⟩ <;>
  rw [hb, hd] <;> split_ifs <;> first | omega | decide

theorem p218M4_pt_edgeR (l h vy : ℕ) (hlh : l < h) :
    p218_g (p218M4_iv l h ((vy : ℤ) - 1)) false (p218M4_iv l h (vy : ℤ)) false =
      (if vy = l then 1 else 0) + (if vy = h then 1 else 0) := by
  rcases p218M4_iv_cases l h ((vy : ℤ) - 1) with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
  rcases p218M4_iv_cases l h (vy : ℤ) with ⟨hd, hd'⟩ | ⟨hd, hd'⟩ <;>
  rw [hb, hd] <;> split_ifs <;> first | omega | decide

theorem p218M4_pt_inner (l1 h1 l2 vy : ℕ) (h21 : l2 ≤ l1) (h11 : l1 < h1) :
    p218_g (p218M4_iv l1 h1 ((vy : ℤ) - 1)) (p218M4_iv l2 (l1 + 1) ((vy : ℤ) - 1))
        (p218M4_iv l1 h1 (vy : ℤ)) (p218M4_iv l2 (l1 + 1) (vy : ℤ)) =
      (if vy = l2 ∧ l2 < l1 then 1 else 0) + (if vy = l1 ∧ l2 < l1 then 1 else 0)
        + (if vy = l1 + 1 ∧ l1 + 1 < h1 then 1 else 0) + (if vy = h1 ∧ l1 + 1 < h1 then 1 else 0) := by
  rcases p218M4_iv_cases l1 h1 ((vy : ℤ) - 1) with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
  rcases p218M4_iv_cases l2 (l1 + 1) ((vy : ℤ) - 1) with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
  rcases p218M4_iv_cases l1 h1 (vy : ℤ) with ⟨hc, hc'⟩ | ⟨hc, hc'⟩ <;>
  rcases p218M4_iv_cases l2 (l1 + 1) (vy : ℤ) with ⟨hd, hd'⟩ | ⟨hd, hd'⟩ <;>
  first
    | omega
    | (rw [ha, hb, hc, hd]; split_ifs <;> first | omega | decide)

-- sums of point indicators
theorem p218M4_sum_ind0 (Y c : ℕ) (hc : c ≤ Y) :
    (∑ vy ∈ Finset.range (Y + 1), (if vy = c then (1 : ℕ) else 0)) = 1 := by
  have hm : c ∈ Finset.range (Y + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_ite_eq', if_pos hm]

theorem p218M4_sum_ind (Y c : ℕ) (P : Prop) [Decidable P] (hc : c ≤ Y) :
    (∑ vy ∈ Finset.range (Y + 1), (if vy = c ∧ P then (1 : ℕ) else 0)) = if P then 1 else 0 := by
  by_cases hP : P
  · have e : ∀ vy ∈ Finset.range (Y + 1), (if vy = c ∧ P then (1 : ℕ) else 0) =
        (if vy = c then (1 : ℕ) else 0) := by
      intro vy _
      by_cases h : vy = c
      · have h2 : vy = c ∧ P := ⟨h, hP⟩
        rw [if_pos h, if_pos h2]
      · have h2 : ¬ (vy = c ∧ P) := fun h' => h h'.1
        rw [if_neg h, if_neg h2]
    rw [if_pos hP, Finset.sum_congr rfl e, p218M4_sum_ind0 Y c hc]
  · rw [if_neg hP]
    apply Finset.sum_eq_zero
    intro vy _
    have h2 : ¬ (vy = c ∧ P) := fun h' => hP h'.2
    rw [if_neg h2]

-- column sums of corners
theorem p218M4_colsum_out (s : Finset Cell) (x0 x1 : ℕ) (lo hi : ℕ → ℕ)
    (hs : ∀ x y : ℕ, (x, y) ∈ s ↔ (x0 ≤ x ∧ x < x1 ∧ lo x ≤ y ∧ y < hi x))
    (Y vx : ℕ) (h : vx < x0) :
    (∑ vy ∈ Finset.range (Y + 1), cornersAt s (vx, vy)) = 0 := by
  have eL : ∀ y : ℤ, p218_has s ((vx : ℤ) - 1) y = false :=
    fun y => p218M4_has_out s x0 x1 lo hi hs _ y (Or.inl (by omega))
  have eR : ∀ y : ℤ, p218_has s (vx : ℤ) y = false :=
    fun y => p218M4_has_out s x0 x1 lo hi hs _ y (Or.inl (by omega))
  apply Finset.sum_eq_zero
  intro vy _
  rw [p218_cornersAt_bool, eL, eL, eR, eR]
  rfl

theorem p218M4_colsum_first (s : Finset Cell) (x0 x1 : ℕ) (lo hi : ℕ → ℕ)
    (hs : ∀ x y : ℕ, (x, y) ∈ s ↔ (x0 ≤ x ∧ x < x1 ∧ lo x ≤ y ∧ y < hi x))
    (Y : ℕ) (h01 : x0 < x1) (hne : lo x0 < hi x0) (hY : hi x0 ≤ Y) :
    (∑ vy ∈ Finset.range (Y + 1), cornersAt s (x0, vy)) = 2 := by
  have eL : ∀ y : ℤ, p218_has s ((x0 : ℤ) - 1) y = false :=
    fun y => p218M4_has_out s x0 x1 lo hi hs _ y (Or.inl (by omega))
  have eR : ∀ y : ℤ, p218_has s (x0 : ℤ) y = p218M4_iv (lo x0) (hi x0) y :=
    fun y => p218M4_has_col s x0 x1 lo hi hs x0 (le_refl x0) h01 _ y rfl
  have e : ∀ vy ∈ Finset.range (Y + 1), cornersAt s (x0, vy) =
      (if vy = lo x0 then 1 else 0) + (if vy = hi x0 then 1 else 0) := by
    intro vy _
    rw [p218_cornersAt_bool, eL, eL, eR, eR]
    exact p218M4_pt_edgeL (lo x0) (hi x0) vy hne
  have hl : lo x0 ≤ Y := by omega
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, p218M4_sum_ind0 Y (lo x0) hl,
    p218M4_sum_ind0 Y (hi x0) hY]

theorem p218M4_colsum_last (s : Finset Cell) (x0 x1 : ℕ) (lo hi : ℕ → ℕ)
    (hs : ∀ x y : ℕ, (x, y) ∈ s ↔ (x0 ≤ x ∧ x < x1 ∧ lo x ≤ y ∧ y < hi x))
    (Y : ℕ) (h01 : x0 < x1) (hne : lo (x1 - 1) < hi (x1 - 1)) (hY : hi (x1 - 1) ≤ Y) :
    (∑ vy ∈ Finset.range (Y + 1), cornersAt s (x1, vy)) = 2 := by
  have eL : ∀ y : ℤ, p218_has s ((x1 : ℤ) - 1) y = p218M4_iv (lo (x1 - 1)) (hi (x1 - 1)) y :=
    fun y => p218M4_has_col s x0 x1 lo hi hs (x1 - 1) (by omega) (by omega) _ y (by omega)
  have eR : ∀ y : ℤ, p218_has s (x1 : ℤ) y = false :=
    fun y => p218M4_has_out s x0 x1 lo hi hs _ y (Or.inr (by omega))
  have e : ∀ vy ∈ Finset.range (Y + 1), cornersAt s (x1, vy) =
      (if vy = lo (x1 - 1) then 1 else 0) + (if vy = hi (x1 - 1) then 1 else 0) := by
    intro vy _
    rw [p218_cornersAt_bool, eL, eL, eR, eR]
    exact p218M4_pt_edgeR (lo (x1 - 1)) (hi (x1 - 1)) vy hne
  have hl : lo (x1 - 1) ≤ Y := by omega
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, p218M4_sum_ind0 Y (lo (x1 - 1)) hl,
    p218M4_sum_ind0 Y (hi (x1 - 1)) hY]

theorem p218M4_colsum_inner (s : Finset Cell) (x0 x1 : ℕ) (lo hi : ℕ → ℕ)
    (hs : ∀ x y : ℕ, (x, y) ∈ s ↔ (x0 ≤ x ∧ x < x1 ∧ lo x ≤ y ∧ y < hi x))
    (Y vx : ℕ) (h0 : x0 < vx) (h1 : vx < x1) (hne : lo (vx - 1) < hi (vx - 1))
    (hlink : hi vx = lo (vx - 1) + 1) (hne2 : lo vx < hi vx) (hY : hi (vx - 1) ≤ Y) :
    (∑ vy ∈ Finset.range (Y + 1), cornersAt s (vx, vy)) =
      2 * (if lo (vx - 1) + 2 ≤ hi (vx - 1) then 1 else 0) + 2 * (if lo vx + 2 ≤ hi vx then 1 else 0) := by
  have eL : ∀ y : ℤ, p218_has s ((vx : ℤ) - 1) y = p218M4_iv (lo (vx - 1)) (hi (vx - 1)) y :=
    fun y => p218M4_has_col s x0 x1 lo hi hs (vx - 1) (by omega) (by omega) _ y (by omega)
  have eR : ∀ y : ℤ, p218_has s (vx : ℤ) y = p218M4_iv (lo vx) (lo (vx - 1) + 1) y := by
    intro y
    rw [p218M4_has_col s x0 x1 lo hi hs vx (le_of_lt h0) h1 (vx : ℤ) y rfl, hlink]
  have e : ∀ vy ∈ Finset.range (Y + 1), cornersAt s (vx, vy) =
      (if vy = lo vx ∧ lo vx < lo (vx - 1) then 1 else 0)
        + (if vy = lo (vx - 1) ∧ lo vx < lo (vx - 1) then 1 else 0)
        + (if vy = lo (vx - 1) + 1 ∧ lo (vx - 1) + 1 < hi (vx - 1) then 1 else 0)
        + (if vy = hi (vx - 1) ∧ lo (vx - 1) + 1 < hi (vx - 1) then 1 else 0) := by
    intro vy _
    rw [p218_cornersAt_bool, eL, eL, eR, eR]
    exact p218M4_pt_inner (lo (vx - 1)) (hi (vx - 1)) (lo vx) vy (by omega) hne
  have b1 : lo vx ≤ Y := by omega
  have b2 : lo (vx - 1) ≤ Y := by omega
  have b3 : lo (vx - 1) + 1 ≤ Y := by omega
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    p218M4_sum_ind Y (lo vx) _ b1, p218M4_sum_ind Y (lo (vx - 1)) _ b2,
    p218M4_sum_ind Y (lo (vx - 1) + 1) _ b3, p218M4_sum_ind Y (hi (vx - 1)) _ hY, hlink]
  split_ifs <;> omega

-- summation over the vertex columns
theorem p218M4_sum_cols (C L : ℕ → ℕ) (x0 x1 : ℕ) (h01 : x0 < x1)
    (h1 : ∀ vx : ℕ, vx < x0 → C vx = 0) (h2 : C x0 = 2) (h3 : C x1 = 2)
    (h4 : ∀ vx : ℕ, x0 < vx → vx < x1 → C vx = 2 * L (vx - 1) + 2 * L vx) :
    (∑ vx ∈ Finset.range (x1 + 1), C vx) =
      4 + 2 * (∑ x ∈ Finset.Ico x0 (x1 - 1), L x) + 2 * (∑ x ∈ Finset.Ico (x0 + 1) x1, L x) := by
  have s1 : (∑ vx ∈ Finset.Ico 0 (x1 + 1), C vx) = (∑ vx ∈ Finset.Ico 0 x1, C vx) + C x1 :=
    Finset.sum_Ico_succ_top (Nat.zero_le x1) C
  have s2 : (∑ vx ∈ Finset.Ico 0 x0, C vx) + (∑ vx ∈ Finset.Ico x0 x1, C vx) =
      ∑ vx ∈ Finset.Ico 0 x1, C vx :=
    Finset.sum_Ico_consecutive C (Nat.zero_le x0) (le_of_lt h01)
  have s3 : (∑ vx ∈ Finset.Ico x0 x1, C vx) = C x0 + ∑ vx ∈ Finset.Ico (x0 + 1) x1, C vx :=
    Finset.sum_eq_sum_Ico_succ_bot h01 C
  have s4 : (∑ vx ∈ Finset.Ico 0 x0, C vx) = 0 := by
    apply Finset.sum_eq_zero
    intro vx hvx
    rw [Finset.mem_Ico] at hvx
    exact h1 vx hvx.2
  have s5 : (∑ vx ∈ Finset.Ico (x0 + 1) x1, C vx) =
      2 * (∑ vx ∈ Finset.Ico (x0 + 1) x1, L (vx - 1)) + 2 * (∑ vx ∈ Finset.Ico (x0 + 1) x1, L vx) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro vx hvx
    rw [Finset.mem_Ico] at hvx
    exact h4 vx (by omega) hvx.2
  have s6 : (∑ vx ∈ Finset.Ico (x0 + 1) x1, L (vx - 1)) = ∑ x ∈ Finset.Ico x0 (x1 - 1), L x := by
    have e : (∑ x ∈ Finset.Ico x0 (x1 - 1), L (x + 1 - 1)) =
        ∑ x ∈ Finset.Ico (x0 + 1) (x1 - 1 + 1), L (x - 1) :=
      Finset.sum_Ico_add' (fun z => L (z - 1)) x0 (x1 - 1) 1
    have e2 : x1 - 1 + 1 = x1 := by omega
    rw [e2] at e
    rw [← e]
    apply Finset.sum_congr rfl
    intro x _
    rw [Nat.add_sub_cancel]
  rw [Finset.range_eq_Ico, s1, ← s2, s3, s4, s5, s6, h2, h3]
  omega

theorem p218_ribbon_sides (s : Finset Cell) (x0 x1 : ℕ) (lo hi : ℕ → ℕ) (h01 : x0 < x1)
    (hs : ∀ x y : ℕ, (x, y) ∈ s ↔ (x0 ≤ x ∧ x < x1 ∧ lo x ≤ y ∧ y < hi x))
    (hne : ∀ x : ℕ, x0 ≤ x → x < x1 → lo x < hi x)
    (hlink : ∀ x : ℕ, x0 ≤ x → x + 1 < x1 → hi (x + 1) = lo x + 1) :
    sides s = 4 + 2 * (∑ x ∈ Finset.Ico x0 (x1 - 1), (if lo x + 2 ≤ hi x then 1 else 0))
      + 2 * (∑ x ∈ Finset.Ico (x0 + 1) x1, (if lo x + 2 ≤ hi x then 1 else 0)) := by
  have hY : ∀ x : ℕ, x < x1 → hi x ≤ (Finset.range x1).sup hi :=
    fun x hx => Finset.le_sup (Finset.mem_range.mpr hx)
  have hbox : ∀ p ∈ s, p.1 < x1 ∧ p.2 < (Finset.range x1).sup hi := by
    intro p hp
    obtain ⟨px, py⟩ := p
    rw [hs] at hp
    have h1 := hY px hp.2.1
    dsimp only
    omega
  have hl : ∀ vx : ℕ, x0 < vx → vx < x1 → hi vx = lo (vx - 1) + 1 := by
    intro vx h0 h1
    have h2 := hlink (vx - 1) (by omega) (by omega)
    have h3 : vx - 1 + 1 = vx := by omega
    rw [h3] at h2
    exact h2
  rw [p218_sides_box s x1 _ hbox]
  exact p218M4_sum_cols
    (fun vx => ∑ vy ∈ Finset.range ((Finset.range x1).sup hi + 1), cornersAt s (vx, vy))
    (fun x => if lo x + 2 ≤ hi x then 1 else 0) x0 x1 h01
    (fun vx h => p218M4_colsum_out s x0 x1 lo hi hs _ vx h)
    (p218M4_colsum_first s x0 x1 lo hi hs _ h01 (hne x0 (le_refl x0) h01) (hY x0 h01))
    (p218M4_colsum_last s x0 x1 lo hi hs _ h01 (hne (x1 - 1) (by omega) (by omega))
      (hY (x1 - 1) (by omega)))
    (fun vx h0 h1 => p218M4_colsum_inner s x0 x1 lo hi hs _ vx h0 h1
      (hne (vx - 1) (by omega) (by omega)) (hl vx h0 h1) (hne vx (le_of_lt h0) h1)
      (hY (vx - 1) (by omega)))


-- ===== M5 =====


-- ============ MODULE M5 pattern, divisors, case split on W (uses: M1) ============
theorem p218_difference (n i : ℕ) (hn : 1 ≤ n) :
    difference n i = (p218_D n (i + 1) : ℤ) - (p218_D n (i + 2) : ℤ) := by
  unfold difference
  rw [p218_halfRuns_getD, p218_halfRuns_getD]
  have h1 : p218_e n (i + 2) ≤ p218_e n (i + 1) := p218_e_anti n (i + 1) (by omega)
  have h2 : p218_e (n - 1) (i + 2) ≤ p218_e (n - 1) (i + 1) := p218_e_anti (n - 1) (i + 1) (by omega)
  have h3 := p218_e_pred n (i + 1) hn
  have h4 := p218_e_pred n (i + 2) hn
  rw [Nat.cast_sub h1, Nat.cast_sub h2]
  omega

-- element i of the list [1] ++ replicate N 0 ++ [-1, 1]
theorem p218M5_list_getD (N i : ℕ) :
    (([1] : List ℤ) ++ List.replicate N 0 ++ [-1, 1])[i]?.getD 0 =
      if i = 0 then 1 else if i = N + 1 then -1 else if i = N + 2 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    rfl
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hne : ¬ (i' + 1 = 0) := by omega
    rw [List.append_assoc, List.singleton_append, List.getElem?_cons_succ, if_neg hne]
    by_cases h1 : i' < N
    · have hlen : i' < (List.replicate N (0 : ℤ)).length := by
        rw [List.length_replicate]; exact h1
      have hn1 : ¬ (i' + 1 = N + 1) := by omega
      have hn2 : ¬ (i' + 1 = N + 2) := by omega
      rw [List.getElem?_append_left hlen, List.getElem?_replicate, if_pos h1, if_neg hn1, if_neg hn2]
      rfl
    · have hlen : (List.replicate N (0 : ℤ)).length ≤ i' := by
        rw [List.length_replicate]; omega
      rw [List.getElem?_append_right hlen, List.length_replicate]
      obtain ⟨d, rfl⟩ : ∃ d, i' = N + d := ⟨i' - N, by omega⟩
      rw [Nat.add_sub_cancel_left]
      rcases d with _ | _ | d
      · have e1 : N + 0 + 1 = N + 1 := by omega
        rw [if_pos e1]
        rfl
      · have e1 : ¬ (N + (0 + 1) + 1 = N + 1) := by omega
        have e2 : N + (0 + 1) + 1 = N + 2 := by omega
        rw [if_neg e1, if_pos e2]
        rfl
      · have e1 : ¬ (N + (d + 1 + 1) + 1 = N + 1) := by omega
        have e2 : ¬ (N + (d + 1 + 1) + 1 = N + 2) := by omega
        rw [if_neg e1, if_neg e2]
        rfl

theorem p218M5_four_le (k : ℕ) (hk : 1 ≤ k) : 4 ≤ 2 ^ (k + 1) := by
  have h : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have e : (2 : ℕ) ^ 2 = 4 := by norm_num
  omega

theorem p218M5_expected_getD (k i : ℕ) (hk : 1 ≤ k) :
    (expected k)[i]?.getD 0 =
      if i = 0 then 1 else if i + 2 = 2 ^ (k + 1) then -1 else if i + 1 = 2 ^ (k + 1) then 1 else 0 := by
  have hJ := p218M5_four_le k hk
  unfold expected
  rw [p218M5_list_getD]
  generalize 2 ^ (k + 1) = J at hJ
  split_ifs <;> first | rfl | omega

theorem p218M5_D_le (n j : ℕ) (h : p218_D n j = 1) : j ≤ n := by
  obtain ⟨h1, h2⟩ := p218_D_T n j h
  unfold p218_T at h2
  have h3 : j * 2 ≤ j * (j + 1) := Nat.mul_le_mul_left j (by omega)
  have h4 : j ≤ j * (j + 1) / 2 := (Nat.le_div_iff_mul_le (by omega)).2 h3
  omega

theorem p218M5_pattern_bwd (n J : ℕ) (hJ : 4 ≤ J)
    (h : ∀ j : ℕ, (p218_D n j = 1 ↔ (j = 1 ∨ j = J))) (i : ℕ) :
    (p218_D n (i + 1) : ℤ) - (p218_D n (i + 2) : ℤ) =
      if i = 0 then 1 else if i + 2 = J then -1 else if i + 1 = J then 1 else 0 := by
  have hv : ∀ j : ℕ, p218_D n j = if (j = 1 ∨ j = J) then 1 else 0 := by
    intro j
    by_cases hj : j = 1 ∨ j = J
    · rw [if_pos hj]; exact (h j).2 hj
    · rw [if_neg hj]
      rcases p218_D_cases n j with h0 | h1
      · exact h0
      · exact absurd ((h j).1 h1) hj
  rw [hv (i + 1), hv (i + 2)]
  split_ifs <;> omega

theorem p218M5_pattern_fwd (n J : ℕ) (hJ : 4 ≤ J) (hn : 1 ≤ n)
    (h : ∀ i : ℕ, (p218_D n (i + 1) : ℤ) - (p218_D n (i + 2) : ℤ) =
      if i = 0 then 1 else if i + 2 = J then -1 else if i + 1 = J then 1 else 0) :
    ∀ j : ℕ, (p218_D n j = 1 ↔ (j = 1 ∨ j = J)) := by
  -- beyond J the values are constant, hence 0
  have hc : ∀ i : ℕ, J ≤ i → p218_D n (i + 1) = p218_D n (i + 2) := by
    intro i hi
    have h1 := h i
    have n1 : ¬ (i = 0) := by omega
    have n2 : ¬ (i + 2 = J) := by omega
    have n3 : ¬ (i + 1 = J) := by omega
    rw [if_neg n1, if_neg n2, if_neg n3] at h1
    omega
  have hc2 : ∀ d i : ℕ, J ≤ i → p218_D n (i + 1) = p218_D n (i + d + 1) := by
    intro d
    induction d with
    | zero => intro i _; rfl
    | succ d ih =>
      intro i hi
      have h1 := hc (i + d) (by omega)
      have e : i + (d + 1) + 1 = i + d + 2 := by omega
      rw [e, ← h1]
      exact ih i hi
  have hbig : ∀ i : ℕ, J ≤ i → p218_D n (i + 1) = 0 := by
    intro i hi
    rw [hc2 n i hi]
    rcases p218_D_cases n (i + n + 1) with h0 | h1
    · exact h0
    · have h2 := p218M5_D_le n (i + n + 1) h1
      omega
  have hJ1 : p218_D n J = 1 := by
    obtain ⟨i, rfl⟩ : ∃ i, J = i + 1 := ⟨J - 1, by omega⟩
    have h1 := h i
    have n1 : ¬ (i = 0) := by omega
    have n2 : ¬ (i + 2 = i + 1) := by omega
    rw [if_neg n1, if_neg n2, if_pos rfl] at h1
    have h2 := hbig (i + 1) (by omega)
    have e : i + 1 + 1 = i + 2 := by omega
    rw [e] at h2
    rw [h2] at h1
    have h3 := p218_D_cases n (i + 1)
    omega
  -- downwards from J - 1: the values are 0 for 2 <= j <= J - 1; index i + 2 = J - 1 - d
  have hmid : ∀ d i : ℕ, i + 2 + d + 1 = J → p218_D n (i + 2) = 0 := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have h1 := h (i + 1)
      have n1 : ¬ (i + 1 = 0) := by omega
      have p2 : i + 1 + 2 = J := by omega
      rw [if_neg n1, if_pos p2] at h1
      have e : p218_D n (i + 1 + 2) = 1 := by rw [p2]; exact hJ1
      rw [e] at h1
      have e2 : i + 1 + 1 = i + 2 := by omega
      rw [e2] at h1
      have h3 := p218_D_cases n (i + 2)
      omega
    | succ d ih =>
      intro i hi
      have h1 := h (i + 1)
      have n1 : ¬ (i + 1 = 0) := by omega
      have n2 : ¬ (i + 1 + 2 = J) := by omega
      have n3 : ¬ (i + 1 + 1 = J) := by omega
      rw [if_neg n1, if_neg n2, if_neg n3] at h1
      have h2 := ih (i + 1) (by omega)
      have e : i + 1 + 2 = i + 3 := by omega
      rw [e] at h2
      have e2 : i + 1 + 1 = i + 2 := by omega
      rw [e2, e, h2] at h1
      have h3 := p218_D_cases n (i + 2)
      omega
  intro j
  constructor
  · intro hj
    by_contra hne
    have h1 := (p218_D_T n j hj).1
    rcases Nat.lt_or_ge J j with hlt | hge
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h2 := hbig i (by omega)
      omega
    · have hj2 : 2 ≤ j := by
        by_contra hc1
        exact hne (Or.inl (by omega))
      have hjJ : j ≠ J := fun hc1 => hne (Or.inr hc1)
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
      have h2 := hmid (J - (i + 2) - 1) i (by omega)
      omega
  · rintro (rfl | rfl)
    · exact p218_D_one n hn
    · exact hJ1

theorem p218_pattern_iff (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (∀ i : ℕ, difference n i = (expected k)[i]?.getD 0) ↔
      ∀ j : ℕ, (p218_D n j = 1 ↔ (j = 1 ∨ j = 2 ^ (k + 1))) := by
  have hJ := p218M5_four_le k hk
  constructor
  · intro h
    apply p218M5_pattern_fwd n (2 ^ (k + 1)) hJ hn
    intro i
    rw [← p218_difference n i hn, h i, p218M5_expected_getD k i hk]
  · intro h i
    rw [p218_difference n i hn, p218M5_expected_getD k i hk]
    exact p218M5_pattern_bwd n (2 ^ (k + 1)) hJ h i

theorem p218M5_T_odd (u : ℕ) : p218_T (2 * u + 1) = (2 * u + 1) * (u + 1) := by
  unfold p218_T
  have e : (2 * u + 1) * (2 * u + 1 + 1) = (2 * u + 1) * (u + 1) * 2 := by ring
  rw [e, Nat.mul_div_cancel _ (by omega)]

theorem p218M5_T_even (h : ℕ) : p218_T (2 * h) = h * (2 * h + 1) := by
  unfold p218_T
  have e : 2 * h * (2 * h + 1) = h * (2 * h + 1) * 2 := by ring
  rw [e, Nat.mul_div_cancel _ (by omega)]

theorem p218M5_T_mono (a b : ℕ) (h : a ≤ b) : p218_T a ≤ p218_T b := by
  unfold p218_T
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem p218M5_D_iff (n j : ℕ) :
    p218_D n j = 1 ↔ (1 ≤ j ∧ p218_T j ≤ n ∧ j ∣ n - p218_T j) := by
  unfold p218_D
  constructor
  · intro h
    by_contra hc
    rw [if_neg hc] at h
    omega
  · intro h
    rw [if_pos h]

theorem p218_D_odd (n j : ℕ) (hj : j % 2 = 1) : p218_D n j = 1 ↔ (p218_T j ≤ n ∧ j ∣ n) := by
  obtain ⟨u, rfl⟩ : ∃ u, j = 2 * u + 1 := ⟨j / 2, by omega⟩
  rw [p218M5_D_iff]
  have hT : (2 * u + 1) ∣ p218_T (2 * u + 1) := by
    rw [p218M5_T_odd]; exact Dvd.intro _ rfl
  constructor
  · rintro ⟨_, h2, h3⟩
    refine ⟨h2, ?_⟩
    have h4 := Nat.dvd_add h3 hT
    rw [Nat.sub_add_cancel h2] at h4
    exact h4
  · rintro ⟨h2, h3⟩
    exact ⟨by omega, h2, Nat.dvd_sub h3 hT⟩

-- n = h * a and 2 * h does not divide n: a is odd
theorem p218M5_odd_cofactor (n h a : ℕ) (ha : n = h * a) (hna : ¬ 2 * h ∣ n) : a % 2 = 1 := by
  by_contra hx
  obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
  exact hna ⟨a', by rw [ha]; ring⟩

theorem p218_D_even (n h : ℕ) (hh : 1 ≤ h) :
    p218_D n (2 * h) = 1 ↔ (p218_T (2 * h) ≤ n ∧ h ∣ n ∧ ¬ 2 * h ∣ n) := by
  rw [p218M5_D_iff, p218M5_T_even]
  constructor
  · rintro ⟨_, h2, c, hc⟩
    have hn : n = h * (2 * c + 2 * h + 1) := by
      have e : n = 2 * h * c + h * (2 * h + 1) := by omega
      rw [e]; ring
    refine ⟨h2, ⟨_, hn⟩, ?_⟩
    rintro ⟨d, hd⟩
    have e : h * (2 * c + 2 * h + 1) = h * (2 * d) := by rw [← hn, hd]; ring
    have e2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < h) e
    omega
  · rintro ⟨h2, ⟨c, hc⟩, h3⟩
    refine ⟨by omega, h2, ?_⟩
    have hodd := p218M5_odd_cofactor n h c hc h3
    have hge : 2 * h + 1 ≤ c := by
      rw [hc] at h2
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
    obtain ⟨d, rfl⟩ : ∃ d, c = 2 * h + 1 + 2 * d := ⟨(c - (2 * h + 1)) / 2, by omega⟩
    refine ⟨d, ?_⟩
    have e2 : h * (2 * h + 1 + 2 * d) = h * (2 * h + 1) + 2 * h * d := by ring
    rw [hc, e2, Nat.add_sub_cancel_left]

theorem p218_next_odd (n J s1 : ℕ) (hJ : J % 2 = 0) (hJ1 : p218_D n J = 1)
    (hlow : ∀ j : ℕ, 1 < j → j < J → p218_D n j = 0) (h1 : J < s1) (hs1 : p218_D n s1 = 1)
    (hmid : ∀ j : ℕ, J < j → j < s1 → p218_D n j = 0) : s1 % 2 = 1 := by
  by_contra hne
  have hJpos := (p218_D_T n J hJ1).1
  obtain ⟨h, rfl⟩ : ∃ h, J = 2 * h := ⟨J / 2, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g, s1 = 2 * g := ⟨s1 / 2, by omega⟩
  have hh : 1 ≤ h := by omega
  have hg : 1 ≤ g := by omega
  obtain ⟨-, ⟨a, ha⟩, hna⟩ := (p218_D_even n h hh).1 hJ1
  obtain ⟨hTg, ⟨b, hb⟩, hnb⟩ := (p218_D_even n g hg).1 hs1
  obtain ⟨d, d', hcop, hgd, hhd⟩ := Nat.exists_coprime g h
  generalize Nat.gcd g h = c at hgd hhd
  have hd'pos : 1 ≤ d' := by
    rcases Nat.eq_zero_or_pos d' with h0 | h0
    · rw [h0, Nat.zero_mul] at hhd; omega
    · exact h0
  have hc : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, Nat.mul_zero] at hhd; omega
    · exact h0
  have haodd := p218M5_odd_cofactor n h a ha hna
  have hbodd := p218M5_odd_cofactor n g b hb hnb
  have hprod : d' * a = d * b := by
    have e : c * (d' * a) = c * (d * b) := by
      calc c * (d' * a) = (d' * c) * a := by ring
        _ = h * a := by rw [← hhd]
        _ = g * b := by rw [← ha, hb]
        _ = (d * c) * b := by rw [← hgd]
        _ = c * (d * b) := by ring
    exact Nat.eq_of_mul_eq_mul_left hc e
  have hdodd : d % 2 = 1 := by
    by_contra hx
    have h2d : 2 ∣ d' * a := by
      rw [hprod]; exact Dvd.dvd.mul_right (by omega) b
    rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h2d with h3 | h3
    · have h4 : 2 ∣ Nat.gcd d d' := Nat.dvd_gcd (by omega) h3
      have h5 : Nat.gcd d d' = 1 := hcop
      rw [h5] at h4
      omega
    · omega
  have hda : d ∣ a := Nat.Coprime.dvd_of_dvd_mul_left hcop ⟨b, hprod⟩
  have hdn : d ∣ n := by rw [ha]; exact Dvd.dvd.mul_left hda h
  have hd1 : 1 < d := by
    by_contra hx
    have hd0 : d = 1 := by omega
    rw [hd0, Nat.one_mul] at hgd
    have h6 := Nat.mul_le_mul_right c hd'pos
    rw [Nat.one_mul] at h6
    omega
  have hdg : d ≤ g := by
    have h6 := Nat.mul_le_mul_left d hc
    rw [Nat.mul_one] at h6
    omega
  have hDd : p218_D n d = 1 :=
    (p218_D_odd n d hdodd).2 ⟨le_trans (p218M5_T_mono d (2 * g) (by omega)) hTg, hdn⟩
  rcases Nat.lt_or_ge d (2 * h) with hlt | hge
  · have h7 := hlow d hd1 hlt
    omega
  · have h7 := hmid d (by omega) (by omega)
    omega

theorem p218_D_two_prime (p j : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    p218_D (2 * p) j = 1 ↔ (j = 1 ∨ j = 4) := by
  have hpodd : p % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hp with h | h
    · omega
    · exact h
  constructor
  · intro hD
    obtain ⟨hj1, hT⟩ := p218_D_T (2 * p) j hD
    rcases Nat.mod_two_eq_zero_or_one j with hev | hodd
    · right
      obtain ⟨h, rfl⟩ : ∃ h, j = 2 * h := ⟨j / 2, by omega⟩
      have hh : 1 ≤ h := by omega
      obtain ⟨hT2, hdvd, hnd⟩ := (p218_D_even (2 * p) h hh).1 hD
      rw [p218M5_T_even] at hT2
      have hnp : ¬ p ∣ h := by
        rintro ⟨q, rfl⟩
        have hq : 1 ≤ q := by
          rcases Nat.eq_zero_or_pos q with h0 | h0
          · rw [h0, Nat.mul_zero] at hh; omega
          · exact h0
        have h6 := Nat.mul_le_mul_left p hq
        rw [Nat.mul_one] at h6
        have h7 : p * q * 3 ≤ p * q * (2 * (p * q) + 1) := Nat.mul_le_mul_left (p * q) (by omega)
        omega
      have hcop : Nat.Coprime h p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hnp).symm
      have h2 : h ∣ 2 := Nat.Coprime.dvd_of_dvd_mul_right hcop hdvd
      have hle : h ≤ 2 := Nat.le_of_dvd (by omega) h2
      rcases Nat.lt_or_ge h 2 with hlt | hge
      · exfalso
        have h1 : h = 1 := by omega
        apply hnd
        rw [h1]
        exact ⟨p, by ring⟩
      · omega
    · left
      obtain ⟨hT2, hdvd⟩ := (p218_D_odd (2 * p) j hodd).1 hD
      have hcop2 : Nat.Coprime j 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
      have hjp : j ∣ p := Nat.Coprime.dvd_of_dvd_mul_left hcop2 hdvd
      rcases (Nat.dvd_prime hp).1 hjp with h | h
      · exact h
      · exfalso
        rw [h] at hT2
        obtain ⟨u, rfl⟩ : ∃ u, p = 2 * u + 1 := ⟨p / 2, by omega⟩
        rw [p218M5_T_odd] at hT2
        have h6 := Nat.mul_le_mul_left (2 * u + 1) (show 3 ≤ u + 1 by omega)
        omega
  · rintro (rfl | rfl)
    · exact p218_D_one (2 * p) (by omega)
    · show p218_D (2 * p) (2 * 2) = 1
      apply (p218_D_even (2 * p) 2 (by omega)).2
      refine ⟨?_, ⟨p, rfl⟩, ?_⟩
      · rw [p218M5_T_even]; omega
      · rintro ⟨q, hq⟩; omega

theorem p218M5_W_one (n : ℕ) (hn : 1 ≤ n) : p218_W n 1 = 1 := by
  have h : p218_W n 1 = p218_W n 0 + (p218_D n 1 : ℤ) := p218_W_succ_even n 0
  have h0 : p218_W n 0 = 0 := rfl
  rw [h0, p218_D_one n hn, Nat.cast_one, zero_add] at h
  exact h

theorem p218M5_W_even_step (n t : ℕ) :
    p218_W n (2 * t) ≤ p218_W n (2 * t + 1) ∧ p218_W n (2 * t + 1) ≤ p218_W n (2 * t) + 1 := by
  have h := p218_W_succ_even n t
  have h0 := p218_D_cases n (2 * t + 1)
  omega

theorem p218M5_W_odd_step (n t : ℕ) :
    p218_W n (2 * t + 2) ≤ p218_W n (2 * t + 1) ∧ p218_W n (2 * t + 1) ≤ p218_W n (2 * t + 2) + 1 := by
  have h := p218_W_succ_odd n t
  have h0 := p218_D_cases n (2 * t + 2)
  omega

theorem p218M5_least (P : ℕ → Prop) (h : ∃ s, P s) : ∃ s, P s ∧ ∀ r, r < s → ¬ P r := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun r hr => Nat.find_min h hr⟩

theorem p218_W_cases (n : ℕ) (hn : 1 ≤ n) :
    (∀ s : ℕ, 1 ≤ s → 1 ≤ p218_W n s) ∨
    (∃ t : ℕ, 1 ≤ t ∧ p218_W n (2 * t) = 1 ∧ p218_W n (2 * t + 1) = 2) ∨
    (∃ s0 : ℕ, p218_Strip n s0) := by
  have hW1 := p218M5_W_one n hn
  by_cases hA : ∀ s : ℕ, 1 ≤ s → 1 ≤ p218_W n s
  · exact Or.inl hA
  · right
    have hA' : ∃ s : ℕ, 1 ≤ s ∧ p218_W n s < 1 := by
      by_contra hc
      apply hA
      intro s hs
      by_contra hc2
      exact hc ⟨s, hs, by omega⟩
    obtain ⟨s0, hs0P, hmin⟩ := p218M5_least (fun s => 1 ≤ s ∧ p218_W n s < 1) hA'
    have hs01 : 1 ≤ s0 := hs0P.1
    have hs0W : p218_W n s0 < 1 := hs0P.2
    have hpos : ∀ r : ℕ, 1 ≤ r → r < s0 → 1 ≤ p218_W n r := by
      intro r hr1 hr2
      by_contra hc
      exact hmin r hr2 ⟨hr1, by omega⟩
    have hs02 : 2 ≤ s0 := by
      by_contra hc
      have e : s0 = 1 := by omega
      rw [e] at hs0W
      omega
    obtain ⟨t, rfl⟩ : ∃ t, s0 = 2 * t + 2 := by
      rcases Nat.mod_two_eq_zero_or_one s0 with he | ho
      · exact ⟨s0 / 2 - 1, by omega⟩
      · exfalso
        obtain ⟨u, rfl⟩ : ∃ u, s0 = 2 * u + 1 := ⟨s0 / 2, by omega⟩
        have h1 := hpos (2 * u) (by omega) (by omega)
        have h2 := p218M5_W_even_step n u
        omega
    have h1 := hpos (2 * t + 1) (by omega) (by omega)
    have h2 := p218M5_W_odd_step n t
    have hW0 : p218_W n (2 * t + 2) = 0 := by omega
    by_cases hB : ∀ s : ℕ, 1 ≤ s → s < 2 * t + 2 → p218_W n s = 1
    · right
      refine ⟨2 * t + 2, ?_⟩
      unfold p218_Strip
      exact ⟨hn, by omega, by omega, hB, hW0⟩
    · left
      have hB' : ∃ s : ℕ, 1 ≤ s ∧ s < 2 * t + 2 ∧ p218_W n s ≠ 1 := by
        by_contra hc
        apply hB
        intro s hs hs2
        by_contra hc2
        exact hc ⟨s, hs, hs2, hc2⟩
      obtain ⟨s, hsP, hmin2⟩ :=
        p218M5_least (fun s => 1 ≤ s ∧ s < 2 * t + 2 ∧ p218_W n s ≠ 1) hB'
      have hs1 : 1 ≤ s := hsP.1
      have hs2 : s < 2 * t + 2 := hsP.2.1
      have hsW : p218_W n s ≠ 1 := hsP.2.2
      have hsge := hpos s hs1 hs2
      have hone : ∀ r : ℕ, 1 ≤ r → r < s → p218_W n r = 1 := by
        intro r hr1 hr2
        by_contra hc
        exact hmin2 r hr2 ⟨hr1, by omega, hc⟩
      have hs2' : 2 ≤ s := by
        by_contra hc
        have e : s = 1 := by omega
        rw [e] at hsW
        exact hsW hW1
      rcases Nat.mod_two_eq_zero_or_one s with he | ho
      · exfalso
        obtain ⟨u, rfl⟩ : ∃ u, s = 2 * u + 2 := ⟨s / 2 - 1, by omega⟩
        have h3 := hone (2 * u + 1) (by omega) (by omega)
        have h4 := p218M5_W_odd_step n u
        omega
      · obtain ⟨u, rfl⟩ : ∃ u, s = 2 * u + 1 := ⟨s / 2, by omega⟩
        have h3 := hone (2 * u) (by omega) (by omega)
        have h4 := p218M5_W_even_step n u
        exact ⟨u, by omega, h3, by omega⟩


-- ===== M6 =====


-- ============ MODULE M6 strip lemma and the ribbon (uses: M1, M2, M3, M4) ============
-- ---- internal lemmas of M6 ----
theorem p218M6_T_mono (i j : ℕ) (h : i ≤ j) : p218_T i ≤ p218_T j := by
  unfold p218_T
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))
-- under the strip hypothesis every index up to s0 has T j ≤ n
theorem p218M6_T_le (n s0 j : ℕ) (H : p218_Strip n s0) (hj : j ≤ s0) : p218_T j ≤ n :=
  le_trans (p218M6_T_mono j s0 hj) (p218_D_T n s0 (p218_D_of_W n s0 H).1).2
-- index-shifted forms of the M1 / M2 interface
theorem p218M6_A3 (n t : ℕ) :
    p218_A n (2 * t + 3) = p218_A n (2 * t + 2) + (p218_e n (2 * t + 3) : ℤ) :=
  p218_A_succ_even n (t + 1)
theorem p218M6_A4 (n t : ℕ) :
    p218_A n (2 * t + 4) = p218_A n (2 * t + 3) - (p218_e n (2 * t + 4) : ℤ) :=
  p218_A_succ_odd n (t + 1)
theorem p218M6_col_first2 (n t x : ℕ) (h1 : p218_A n (2 * t + 2) ≤ (x : ℤ))
    (h2 : (x : ℤ) < p218_A n (2 * t + 4)) : (p218_col n x : ℤ) = p218_A n (2 * t + 3) :=
  p218_col_first n (t + 1) x h1 h2
theorem p218M6_col_out2 (n t x : ℕ) (h : p218_A n (2 * t + 2) ≤ (x : ℤ)) :
    (p218_col n x : ℤ) ≤ p218_A n (2 * t + 3) :=
  p218_col_out n (t + 1) x h
theorem p218M6_A0 (n : ℕ) : p218_A n (2 * 0) = 0 := rfl
theorem p218M6_W0 (n : ℕ) : p218_W n (2 * 0) = 0 := rfl
-- strict steps below s0
theorem p218M6_even_step (n s0 t : ℕ) (H : p218_Strip n s0) (ht : 2 * t + 1 ≤ s0) :
    p218_A n (2 * t) < p218_A n (2 * t + 2) := by
  have h1 := p218_A_succ_even n t
  have h2 := p218_A_succ_odd n t
  have h3 : p218_e n (2 * t + 2) < p218_e n (2 * t + 1) :=
    p218_e_lt n (2 * t + 1) (by omega) (p218M6_T_le n s0 (2 * t + 1) H ht)
  omega
theorem p218M6_odd_step (n s0 t : ℕ) (H : p218_Strip n s0) (ht : 2 * t + 2 ≤ s0) :
    p218_A n (2 * t + 3) < p218_A n (2 * t + 1) := by
  have h1 := p218M6_A3 n t
  have h2 := p218_A_succ_odd n t
  have h3 : p218_e n (2 * t + 3) < p218_e n (2 * t + 2) :=
    p218_e_lt n (2 * t + 2) (by omega) (p218M6_T_le n s0 (2 * t + 2) H ht)
  omega
theorem p218M6_even_step2 (n s0 t : ℕ) (H : p218_Strip n s0) (ht : 2 * t + 3 ≤ s0) :
    p218_A n (2 * t + 2) < p218_A n (2 * t + 4) :=
  p218M6_even_step n s0 (t + 1) H ht
-- the value of W below and at s0
theorem p218M6_W_lt (n s0 s : ℕ) (H : p218_Strip n s0) (h1 : 1 ≤ s) (h2 : s ≤ s0) :
    (s < s0 ∧ p218_W n s = 1) ∨ (s = s0 ∧ p218_W n s = 0) := by
  obtain ⟨hn, hs2, hev, hW1, hW0⟩ := H
  rcases Nat.lt_or_ge s s0 with h | h
  · left
    exact ⟨h, hW1 s h1 h⟩
  · right
    have h3 : s = s0 := by omega
    exact ⟨h3, h3 ▸ hW0⟩
theorem p218M6_W_even0 (n s0 t : ℕ) (H : p218_Strip n s0) (ht : 2 * t < s0) :
    p218_W n (2 * t) = 0 ∨ p218_W n (2 * t) = 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · left
    rfl
  · right
    exact H.2.2.2.1 (2 * t) (by omega) ht
-- column 0 never has two cells
theorem p218M6_col_zero_single (n : ℕ) : ¬ (p218_col (n - 1) 0 + 2 ≤ p218_col n 0) := by
  have h1 := p218_col_le n 0
  rcases Nat.lt_or_ge n 2 with hn | hn
  · omega
  · have hT : p218_T 1 ≤ n - 1 := by
      unfold p218_T
      omega
    have h2 : p218_e (n - 1) (1 + 1) < p218_e (n - 1) 1 := p218_e_lt (n - 1) 1 (le_refl 1) hT
    have h3 : p218_A (n - 1) (2 * 0 + 1) = p218_A (n - 1) (2 * 0) + (p218_e (n - 1) (2 * 0 + 1) : ℤ) :=
      p218_A_succ_even (n - 1) 0
    have h4 : p218_A (n - 1) (2 * 0 + 2) = p218_A (n - 1) (2 * 0 + 1) - (p218_e (n - 1) (2 * 0 + 2) : ℤ) :=
      p218_A_succ_odd (n - 1) 0
    have h5 : p218_A (n - 1) (2 * 0) = 0 := rfl
    have h6 : p218_A (n - 1) (2 * 0 + 1) = ((n - 1 : ℕ) : ℤ) := p218_A_one (n - 1)
    have h7 : p218_e (n - 1) (2 * 0 + 2) < p218_e (n - 1) (2 * 0 + 1) := h2
    have h8 := p218_col_first (n - 1) 0 0 (by rw [h5]; exact le_refl _) (by rw [h4, h3, h5]; omega)
    omega

-- ---- interface lemmas of M6 ----
theorem p218_strip_leg (n s0 x : ℕ) (hs : s0 % 2 = 0) (hx : (x : ℤ) < p218_A n s0) :
    ∃ t : ℕ, 2 * t + 2 ≤ s0 ∧ p218_A n (2 * t) ≤ (x : ℤ) ∧ (x : ℤ) < p218_A n (2 * t + 2) := by
  have key : ∀ u : ℕ, (x : ℤ) < p218_A n (2 * u) →
      ∃ t : ℕ, t < u ∧ p218_A n (2 * t) ≤ (x : ℤ) ∧ (x : ℤ) < p218_A n (2 * t + 2) := by
    intro u
    induction u with
    | zero =>
      intro h
      rw [p218M6_A0] at h
      omega
    | succ u ih =>
      intro h
      rcases lt_or_ge (x : ℤ) (p218_A n (2 * u)) with h1 | h1
      · obtain ⟨t, h2, h3, h4⟩ := ih h1
        exact ⟨t, by omega, h3, h4⟩
      · exact ⟨u, by omega, h1, h⟩
  obtain ⟨u, rfl⟩ : ∃ u : ℕ, s0 = 2 * u := ⟨s0 / 2, by omega⟩
  obtain ⟨t, h2, h3, h4⟩ := key u hx
  exact ⟨t, by omega, h3, h4⟩
theorem p218_strip_lo (n s0 t x : ℕ) (H : p218_Strip n s0) (ht : 2 * t + 2 ≤ s0)
    (h1 : p218_A n (2 * t) ≤ (x : ℤ))
    (h2 : (x : ℤ) + 1 < p218_A n (2 * t + 2) ∨ (2 * t + 2 = s0 ∧ (x : ℤ) < p218_A n (2 * t + 2))) :
    (p218_col (n - 1) x : ℤ) + 1 = p218_A n (2 * t + 1) := by
  have hn : 1 ≤ n := H.1
  have hev : s0 % 2 = 0 := H.2.2.1
  have hw0 := p218M6_W_even0 n s0 t H (by omega)
  have hw1 := p218M6_W_lt n s0 (2 * t + 1) H (by omega) (by omega)
  have hw2 := p218M6_W_lt n s0 (2 * t + 2) H (by omega) ht
  have p0 := p218_A_pred n (2 * t) hn
  have p1 := p218_A_pred n (2 * t + 1) hn
  have p2 := p218_A_pred n (2 * t + 2) hn
  have h4 := p218_col_first (n - 1) t x (by omega) (by omega)
  omega
theorem p218_strip_lo_last (n s0 t x : ℕ) (H : p218_Strip n s0) (ht : 2 * t + 2 < s0)
    (h : (x : ℤ) + 1 = p218_A n (2 * t + 2)) :
    (p218_col (n - 1) x : ℤ) + 1 = p218_A n (2 * t + 3) := by
  have hn : 1 ≤ n := H.1
  have hev : s0 % 2 = 0 := H.2.2.1
  have hw2 := p218M6_W_lt n s0 (2 * t + 2) H (by omega) (by omega)
  have hw3 := p218M6_W_lt n s0 (2 * t + 3) H (by omega) (by omega)
  have hw4 := p218M6_W_lt n s0 (2 * t + 4) H (by omega) (by omega)
  have hst := p218M6_even_step2 n s0 t H (by omega)
  have p2 := p218_A_pred n (2 * t + 2) hn
  have p3 := p218_A_pred n (2 * t + 3) hn
  have p4 := p218_A_pred n (2 * t + 4) hn
  have h4 := p218M6_col_first2 (n - 1) t x (by omega) (by omega)
  omega
theorem p218_rib_mem (n s0 x y : ℕ) :
    (x, y) ∈ p218_rib n s0 ↔ ((x : ℤ) < p218_A n s0 ∧ p218_col (n - 1) x ≤ y ∧ y < p218_col n x) := by
  unfold p218_rib
  rw [Finset.mem_filter, p218_mem_layer]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1⟩
theorem p218_rib_ne (n s0 x : ℕ) (H : p218_Strip n s0) (hx : (x : ℤ) < p218_A n s0) :
    p218_col (n - 1) x < p218_col n x := by
  obtain ⟨t, ht, h1, h2⟩ := p218_strip_leg n s0 x H.2.2.1 hx
  have hhi := p218_col_first n t x h1 h2
  rcases Nat.lt_or_ge (2 * t + 2) s0 with h3 | h3
  · rcases lt_or_ge ((x : ℤ) + 1) (p218_A n (2 * t + 2)) with h4 | h4
    · have hlo := p218_strip_lo n s0 t x H ht h1 (Or.inl h4)
      omega
    · have hlo := p218_strip_lo_last n s0 t x H h3 (by omega)
      have hst := p218M6_odd_step n s0 t H ht
      omega
  · have hlo := p218_strip_lo n s0 t x H ht h1 (Or.inr ⟨by omega, h2⟩)
    omega
theorem p218_rib_link (n s0 x : ℕ) (H : p218_Strip n s0) (hx : (x : ℤ) + 1 < p218_A n s0) :
    p218_col n (x + 1) = p218_col (n - 1) x + 1 := by
  obtain ⟨t, ht, h1, h2⟩ := p218_strip_leg n s0 x H.2.2.1 (by omega)
  rcases lt_or_ge ((x : ℤ) + 1) (p218_A n (2 * t + 2)) with h4 | h4
  · have hlo := p218_strip_lo n s0 t x H ht h1 (Or.inl h4)
    have hhi := p218_col_first n t (x + 1) (by push_cast; omega) (by push_cast; omega)
    omega
  · have h3 : 2 * t + 2 < s0 := by
      rcases Nat.lt_or_ge (2 * t + 2) s0 with h3 | h3
      · exact h3
      · have h5 : 2 * t + 2 = s0 := by omega
        rw [← h5] at hx
        omega
    have hlo := p218_strip_lo_last n s0 t x H h3 (by omega)
    have hst := p218M6_even_step2 n s0 t H (by omega)
    have hhi := p218M6_col_first2 n t (x + 1) (by push_cast; omega) (by push_cast; omega)
    omega
theorem p218_rib_corner (n s0 : ℕ) (H : p218_Strip n s0) : (0, n - 1) ∈ p218_rib n s0 := by
  unfold p218_rib
  rw [Finset.mem_filter]
  refine ⟨p218_layer_corner n H.1, ?_⟩
  have hev : s0 % 2 = 0 := H.2.2.1
  have hs2 : 2 ≤ s0 := H.2.1
  obtain ⟨u, rfl⟩ : ∃ u : ℕ, s0 = 2 * u := ⟨s0 / 2, by omega⟩
  have h1 := p218M6_even_step n (2 * u) 0 H (by omega)
  have h2 : p218_A n (2 * 0 + 2) ≤ p218_A n (2 * u) := p218_A_even_mono n 1 u (by omega)
  have h3 := p218M6_A0 n
  show ((0 : ℕ) : ℤ) < p218_A n (2 * u)
  omega
theorem p218_rib_reach (n s0 : ℕ) (H : p218_Strip n s0) :
    ∀ p ∈ p218_rib n s0, ∀ q ∈ p218_rib n s0, p218_Reach (p218_rib n s0) p q := by
  have hA := p218_A_nonneg n s0
  apply p218_cols_reach (p218_rib n s0) 0 (p218_A n s0).toNat (fun x => p218_col (n - 1) x)
    (fun x => p218_col n x)
  · intro x y
    rw [p218_rib_mem]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨Nat.zero_le _, by omega, h2, h3⟩
    · rintro ⟨_, h1, h2, h3⟩
      exact ⟨by omega, h2, h3⟩
  · intro x _ hx
    have hx' : (x : ℤ) + 1 < p218_A n s0 := by omega
    refine ⟨p218_col (n - 1) x, le_refl _, p218_rib_ne n s0 x H (by omega),
      p218_col_anti (n - 1) x (x + 1) (by omega), ?_⟩
    show p218_col (n - 1) x < p218_col n (x + 1)
    rw [p218_rib_link n s0 x H hx']
    omega
theorem p218_rib_widthOne (n s0 : ℕ) (H : p218_Strip n s0) : widthOne (p218_rib n s0) := by
  have hA := p218_A_nonneg n s0
  apply p218_ribbon_widthOne (p218_rib n s0) 0 (p218_A n s0).toNat (fun x => p218_col (n - 1) x)
    (fun x => p218_col n x)
  · intro x y
    rw [p218_rib_mem]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨Nat.zero_le _, by omega, h2, h3⟩
    · rintro ⟨_, h1, h2, h3⟩
      exact ⟨by omega, h2, h3⟩
  · intro x _ hx
    exact p218_rib_ne n s0 x H (by omega)
  · intro x _ hx
    exact p218_rib_link n s0 x H (by omega)
-- two-cell columns: indicator, its values on a leg, and the count
def p218M6_c (n x : ℕ) : ℕ := if p218_col (n - 1) x + 2 ≤ p218_col n x then 1 else 0
theorem p218M6_c_mid (n s0 t x : ℕ) (H : p218_Strip n s0) (ht : 2 * t + 2 ≤ s0)
    (h1 : p218_A n (2 * t) ≤ (x : ℤ))
    (h2 : (x : ℤ) + 1 < p218_A n (2 * t + 2) ∨ (2 * t + 2 = s0 ∧ (x : ℤ) < p218_A n (2 * t + 2))) :
    p218M6_c n x = 0 := by
  have hlo := p218_strip_lo n s0 t x H ht h1 h2
  have hhi := p218_col_first n t x h1 (by omega)
  unfold p218M6_c
  exact if_neg (by omega)
theorem p218M6_c_last (n s0 t x : ℕ) (H : p218_Strip n s0) (ht : 2 * t + 2 < s0)
    (h : (x : ℤ) + 1 = p218_A n (2 * t + 2)) : p218M6_c n x = 1 := by
  have hlo := p218_strip_lo_last n s0 t x H ht h
  have hst0 := p218M6_even_step n s0 t H (by omega)
  have hhi := p218_col_first n t x (by omega) (by omega)
  have hst := p218M6_odd_step n s0 t H (by omega)
  unfold p218M6_c
  exact if_pos (by omega)
theorem p218M6_count (n s0 : ℕ) (H : p218_Strip n s0) :
    ∀ u a : ℕ, 2 * u ≤ s0 → p218_A n (2 * u) = (a : ℤ) →
      (∑ x ∈ Finset.Ico 0 a, p218M6_c n x) + (if 2 * u = s0 then 1 else 0) = u := by
  have hs2 : 2 ≤ s0 := H.2.1
  intro u
  induction u with
  | zero =>
    intro a _ ha
    rw [p218M6_A0] at ha
    have e1 : ∑ x ∈ Finset.Ico 0 a, p218M6_c n x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_Ico] at hx
      omega
    have e2 : (if 2 * 0 = s0 then 1 else 0 : ℕ) = 0 := if_neg (by omega)
    omega
  | succ u ih =>
    intro b hu hb
    have hb' : p218_A n (2 * u + 2) = (b : ℤ) := hb
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (p218_A_nonneg n (2 * u))
    have hIH := ih a (by omega) ha
    have e0 : (if 2 * u = s0 then 1 else 0 : ℕ) = 0 := if_neg (by omega)
    have hst := p218M6_even_step n s0 u H (by omega)
    obtain ⟨b', rfl⟩ : ∃ b' : ℕ, b = b' + 1 := ⟨b - 1, by omega⟩
    push_cast at hb'
    have hab : a ≤ b' := by omega
    have hsplit : (∑ x ∈ Finset.Ico 0 a, p218M6_c n x) + (∑ x ∈ Finset.Ico a (b' + 1), p218M6_c n x)
        = ∑ x ∈ Finset.Ico 0 (b' + 1), p218M6_c n x :=
      Finset.sum_Ico_consecutive (p218M6_c n) (Nat.zero_le a) (by omega)
    have htop : ∑ x ∈ Finset.Ico a (b' + 1), p218M6_c n x
        = (∑ x ∈ Finset.Ico a b', p218M6_c n x) + p218M6_c n b' :=
      Finset.sum_Ico_succ_top hab (p218M6_c n)
    have hmid : ∑ x ∈ Finset.Ico a b', p218M6_c n x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_Ico] at hx
      exact p218M6_c_mid n s0 u x H (by omega) (by omega) (Or.inl (by omega))
    rcases Nat.lt_or_ge (2 * u + 2) s0 with h3 | h3
    · have hc := p218M6_c_last n s0 u b' H h3 (by omega)
      have e2 : (if 2 * (u + 1) = s0 then 1 else 0 : ℕ) = 0 := if_neg (by omega)
      omega
    · have hc := p218M6_c_mid n s0 u b' H (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩)
      have e2 : (if 2 * (u + 1) = s0 then 1 else 0 : ℕ) = 1 := if_pos (by omega)
      omega
theorem p218_rib_sides (n s0 : ℕ) (H : p218_Strip n s0) : sides (p218_rib n s0) = 2 * s0 := by
  have hev : s0 % 2 = 0 := H.2.2.1
  have hs2 : 2 ≤ s0 := H.2.1
  obtain ⟨v, rfl⟩ : ∃ v : ℕ, s0 = 2 * v + 2 := ⟨s0 / 2 - 1, by omega⟩
  obtain ⟨X, hX⟩ := Int.eq_ofNat_of_zero_le (p218_A_nonneg n (2 * v + 2))
  have hst := p218M6_even_step n (2 * v + 2) v H (by omega)
  have hA0 := p218_A_nonneg n (2 * v)
  have hpos : 0 < X := by omega
  have hs : ∀ x y : ℕ, (x, y) ∈ p218_rib n (2 * v + 2) ↔
      (0 ≤ x ∧ x < X ∧ p218_col (n - 1) x ≤ y ∧ y < p218_col n x) := by
    intro x y
    rw [p218_rib_mem]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨Nat.zero_le _, by omega, h2, h3⟩
    · rintro ⟨_, h1, h2, h3⟩
      exact ⟨by omega, h2, h3⟩
  have hmain := p218_ribbon_sides (p218_rib n (2 * v + 2)) 0 X (p218_col (n - 1)) (p218_col n) hpos hs
    (fun x _ hx => p218_rib_ne n (2 * v + 2) x H (by omega))
    (fun x _ hx => p218_rib_link n (2 * v + 2) x H (by omega))
  have hcount := p218M6_count n (2 * v + 2) H (v + 1) X (by omega) hX
  have e2 : (if 2 * (v + 1) = 2 * v + 2 then 1 else 0 : ℕ) = 1 := if_pos (by omega)
  obtain ⟨X', rfl⟩ : ∃ X' : ℕ, X = X' + 1 := ⟨X - 1, by omega⟩
  push_cast at hX
  have hmain' : sides (p218_rib n (2 * v + 2)) = 4 + 2 * (∑ x ∈ Finset.Ico 0 X', p218M6_c n x)
      + 2 * (∑ x ∈ Finset.Ico 1 (X' + 1), p218M6_c n x) := hmain
  have htop : ∑ x ∈ Finset.Ico 0 (X' + 1), p218M6_c n x
      = (∑ x ∈ Finset.Ico 0 X', p218M6_c n x) + p218M6_c n X' :=
    Finset.sum_Ico_succ_top (Nat.zero_le X') (p218M6_c n)
  have hbot : ∑ x ∈ Finset.Ico 0 (X' + 1), p218M6_c n x
      = p218M6_c n 0 + ∑ x ∈ Finset.Ico 1 (X' + 1), p218M6_c n x :=
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos X') (p218M6_c n)
  have hc0 : p218M6_c n 0 = 0 := by
    unfold p218M6_c
    exact if_neg (p218M6_col_zero_single n)
  have hcl : p218M6_c n X' = 0 :=
    p218M6_c_mid n (2 * v + 2) v X' H (le_refl _) (by omega) (Or.inr ⟨rfl, by omega⟩)
  omega
theorem p218_rib_low (n s0 : ℕ) (H : p218_Strip n s0) (p : Cell) (hp : p ∈ p218_rib n s0) :
    p218_A n s0 ≤ (p.2 : ℤ) := by
  obtain ⟨x, y⟩ := p
  rw [p218_rib_mem] at hp
  obtain ⟨hx, hlo, hhi⟩ := hp
  show p218_A n s0 ≤ (y : ℤ)
  by_contra hcon
  have hy : (y : ℤ) < p218_A n s0 := not_le.mp hcon
  have hev : s0 % 2 = 0 := H.2.2.1
  have hs2 : 2 ≤ s0 := H.2.1
  obtain ⟨v, rfl⟩ : ∃ v : ℕ, s0 = 2 * v + 2 := ⟨s0 / 2 - 1, by omega⟩
  have hw1 : p218_W n (2 * v + 1) = 1 := H.2.2.2.1 (2 * v + 1) (by omega) (by omega)
  have hw2 : p218_W n (2 * v + 2) = 0 := H.2.2.2.2
  have p1 := p218_A_pred n (2 * v + 1) H.1
  have p2 := p218_A_pred n (2 * v + 2) H.1
  have e2 := p218_A_succ_odd n v
  have hpos : 1 ≤ p218_e n (2 * v + 2) :=
    p218_e_pos n (2 * v + 2) (by omega) (p218M6_T_le n (2 * v + 2) (2 * v + 2) H (le_refl _))
  have hin : y < p218_col (n - 1) x := by
    rw [p218_col_iff]
    exact ⟨v, Or.inl ⟨by omega, by omega⟩⟩
  omega
theorem p218_rib_closed (n s0 : ℕ) (H : p218_Strip n s0) (p q : Cell) (hp : p ∈ p218_rib n s0)
    (hq : q ∈ layer n) (h : adjacent p q = true) : q ∈ p218_rib n s0 := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  rw [p218_adjacent_iff] at h
  have h' : (x = x' ∧ (y + 1 = y' ∨ y' + 1 = y)) ∨ (y = y' ∧ (x + 1 = x' ∨ x' + 1 = x)) := h
  rw [p218_rib_mem] at hp
  obtain ⟨hx, hlo, hhi⟩ := hp
  rcases lt_or_ge (x' : ℤ) (p218_A n s0) with hlt | hge
  · unfold p218_rib
    rw [Finset.mem_filter]
    exact ⟨hq, hlt⟩
  · exfalso
    rw [p218_mem_layer] at hq
    have hx1 : x' = x + 1 := by omega
    have hy1 : y' = y := by omega
    subst hx1
    subst hy1
    have hev : s0 % 2 = 0 := H.2.2.1
    have hs2 : 2 ≤ s0 := H.2.1
    obtain ⟨v, rfl⟩ : ∃ v : ℕ, s0 = 2 * v + 2 := ⟨s0 / 2 - 1, by omega⟩
    push_cast at hge
    have hst := p218M6_even_step n (2 * v + 2) v H (by omega)
    have hlo' := p218_strip_lo n (2 * v + 2) v x H (le_refl _) (by omega) (Or.inr ⟨rfl, by omega⟩)
    have hout := p218M6_col_out2 n v (x + 1) (by push_cast; omega)
    have e3 := p218M6_A3 n v
    have e2 := p218_A_succ_odd n v
    have hlt : p218_e n (2 * v + 3) < p218_e n (2 * v + 2) :=
      p218_e_lt n (2 * v + 2) (by omega) (p218M6_T_le n (2 * v + 2) (2 * v + 2) H (le_refl _))
    omega


-- ===== M7 =====


-- ============ MODULE M7 mirror strip, cover, cells for steps (A), (B), (D), assembly (uses: M1 .. M6) ============
theorem p218_no_block (L s t : Finset Cell) (hst : s ∪ t = L) (hsep : separated s t)
    (hws : widthOne s) (hwt : widthOne t) (x y : ℕ) (h1 : (x, y) ∈ L) (h2 : (x + 1, y) ∈ L)
    (h3 : (x, y + 1) ∈ L) (h4 : (x + 1, y + 1) ∈ L) : False := by
  subst hst
  have hsep1 := (p218_separated_iff s t).mp hsep
  have hsep2 := (p218_separated_iff t s).mp (p218_separated_comm s t hsep)
  have a12 : adjacent (x, y) (x + 1, y) = true :=
    (p218_adjacent_iff (x, y) (x + 1, y)).mpr (Or.inr ⟨rfl, Or.inl rfl⟩)
  have a24 : adjacent (x + 1, y) (x + 1, y + 1) = true :=
    (p218_adjacent_iff (x + 1, y) (x + 1, y + 1)).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
  have hS : ∀ p q : Cell, q ∈ s ∪ t → adjacent p q = true → p ∈ s → q ∈ s := by
    intro p q hq ha hp
    rcases Finset.mem_union.mp hq with h | h
    · exact h
    · rw [hsep1 p hp q h] at ha
      exact absurd ha Bool.false_ne_true
  have hT : ∀ p q : Cell, q ∈ s ∪ t → adjacent p q = true → p ∈ t → q ∈ t := by
    intro p q hq ha hp
    rcases Finset.mem_union.mp hq with h | h
    · rw [hsep2 p hp q h] at ha
      exact absurd ha Bool.false_ne_true
    · exact h
  have hdiag : (((x, y) : Cell).1 : ℤ) - (((x, y) : Cell).2 : ℤ)
      = (((x + 1, y + 1) : Cell).1 : ℤ) - (((x + 1, y + 1) : Cell).2 : ℤ) := by
    show (x : ℤ) - (y : ℤ) = ((x + 1 : ℕ) : ℤ) - ((y + 1 : ℕ) : ℤ)
    push_cast
    ring
  rcases Finset.mem_union.mp h1 with h | h
  · have q2 := hS _ _ h2 a12 h
    have q4 := hS _ _ h4 a24 q2
    have heq := (p218_widthOne_iff s).mp hws _ h _ q4 hdiag
    have hfst : x = x + 1 := congrArg Prod.fst heq
    omega
  · have q2 := hT _ _ h2 a12 h
    have q4 := hT _ _ h4 a24 q2
    have heq := (p218_widthOne_iff t).mp hwt _ h _ q4 hdiag
    have hfst : x = x + 1 := congrArg Prod.fst heq
    omega
theorem p218_twoParts_comm (n : ℕ) (s t : Finset Cell) (h : twoParts n s t) : twoParts n t s := by
  obtain ⟨hst, hdis, hcs, hct, hsep, hws, hwt⟩ := h
  refine ⟨?_, hdis.symm, hct, hcs, p218_separated_comm s t hsep, hwt, hws⟩
  rw [Finset.union_comm]
  exact hst
theorem p218_ribT_eq (n s0 : ℕ) : p218_ribT n s0 = p218_tr (p218_rib n s0) := by
  ext ⟨x, y⟩
  rw [p218_mem_tr]
  constructor
  · intro h
    have h1 : (x, y) ∈ layer n := (Finset.mem_filter.mp h).1
    have h2 : ((y : ℕ) : ℤ) < p218_A n s0 := (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨(p218_layer_swap n x y).mp h1, h2⟩
  · intro h
    have h1 : (y, x) ∈ layer n := (Finset.mem_filter.mp h).1
    have h2 : ((y : ℕ) : ℤ) < p218_A n s0 := (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨(p218_layer_swap n y x).mp h1, h2⟩
theorem p218_ribT_closed (n s0 : ℕ) (H : p218_Strip n s0) (p q : Cell) (hp : p ∈ p218_ribT n s0)
    (hq : q ∈ layer n) (h : adjacent p q = true) : q ∈ p218_ribT n s0 := by
  obtain ⟨px, py⟩ := p
  obtain ⟨qx, qy⟩ := q
  rw [p218_ribT_eq, p218_mem_tr] at hp ⊢
  have hq1 : (qy, qx) ∈ layer n := (p218_layer_swap n qx qy).mp hq
  have hadj : adjacent (py, px) (qy, qx) = true := by
    have h5 := (p218_adjacent_iff (px, py) (qx, qy)).mp h
    apply (p218_adjacent_iff (py, px) (qy, qx)).mpr
    dsimp only at h5 ⊢
    omega
  exact p218_rib_closed n s0 H (py, px) (qy, qx) hp hq1 hadj
theorem p218_layer_cover (n s0 : ℕ) (H : p218_Strip n s0) (h0 : ∀ s : ℕ, s0 ≤ s → p218_W n s = 0)
    (p : Cell) (hp : p ∈ layer n) : p ∈ p218_rib n s0 ∨ p ∈ p218_ribT n s0 := by
  obtain ⟨x, y⟩ := p
  obtain ⟨hn, hs2, hev, hW1, hW0⟩ := H
  obtain ⟨u, hu⟩ : ∃ u : ℕ, s0 = 2 * u := ⟨s0 / 2, by omega⟩
  subst hu
  by_contra hcon
  have hx : p218_A n (2 * u) ≤ (x : ℤ) := by
    by_contra hx
    exact hcon (Or.inl (Finset.mem_filter.mpr
      ⟨hp, show ((x : ℕ) : ℤ) < p218_A n (2 * u) by omega⟩))
  have hy : p218_A n (2 * u) ≤ (y : ℤ) := by
    by_contra hy
    exact hcon (Or.inr (Finset.mem_filter.mpr
      ⟨hp, show ((y : ℕ) : ℤ) < p218_A n (2 * u) by omega⟩))
  rw [p218_mem_layer] at hp
  obtain ⟨hlo, hhi⟩ := hp
  obtain ⟨t, ht⟩ := (p218_col_iff n x y).mp hhi
  have htu : u ≤ t := by
    by_contra hc
    have h5 : p218_A n (2 * t + 2) ≤ p218_A n (2 * u) := p218_A_even_mono n (t + 1) u (by omega)
    omega
  have w1 := h0 (2 * t + 1) (by omega)
  have w2 := h0 (2 * t + 2) (by omega)
  have p1 := p218_A_pred n (2 * t + 1) hn
  have p2 := p218_A_pred n (2 * t + 2) hn
  have hlt : y < p218_col (n - 1) x := by
    apply (p218_col_iff (n - 1) x y).mpr
    rcases ht with ht | ht
    · exact ⟨t, Or.inl ⟨by omega, by omega⟩⟩
    · exact ⟨t, Or.inr ⟨by omega, by omega⟩⟩
  omega
theorem p218M7_shift (n : ℕ) (hn : 1 ≤ n) (h : ∀ s : ℕ, 1 ≤ s → 1 ≤ p218_W n s) (x y : ℕ)
    (hy : y < p218_col (n - 1) x) : y + 1 < p218_col n (x + 1) := by
  obtain ⟨t, ht⟩ := (p218_col_iff (n - 1) x y).mp hy
  have w1 := h (2 * t + 1) (by omega)
  have w2 := h (2 * t + 2) (by omega)
  have p1 := p218_A_pred n (2 * t + 1) hn
  have p2 := p218_A_pred n (2 * t + 2) hn
  apply (p218_col_iff n (x + 1) (y + 1)).mpr
  rcases ht with ht | ht
  · exact ⟨t, Or.inl ⟨by push_cast; omega, by push_cast; omega⟩⟩
  · exact ⟨t, Or.inr ⟨by push_cast; omega, by push_cast; omega⟩⟩
theorem p218_layer_linked (n : ℕ) (hn : 1 ≤ n) (h : ∀ s : ℕ, 1 ≤ s → 1 ≤ p218_W n s) :
    ∀ p ∈ layer n, ∀ q ∈ layer n, p218_Reach (layer n) p q := by
  apply p218_cols_reach (layer n) 0 n (fun x => p218_col (n - 1) x) (fun x => p218_col n x)
  · intro x y
    rw [p218_mem_layer]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Nat.zero_le _, ?_, h1, h2⟩
      by_contra hc
      have h3 := p218_col_zero n x (by omega)
      omega
    · rintro ⟨_, _, h1, h2⟩
      exact ⟨h1, h2⟩
  · intro x _ hx
    have a1 := p218_col_anti n x (x + 1) (by omega)
    have a2 : p218_col (n - 1) (x + 1) ≤ p218_col (n - 1) x :=
      p218_col_anti (n - 1) x (x + 1) (by omega)
    have a3 : p218_col (n - 1) x < p218_col n (x + 1) := by
      rcases Nat.eq_zero_or_pos (p218_col (n - 1) x) with hz | hz
      · have h4 := p218_col_pos n (x + 1) hx
        omega
      · have h4 := p218M7_shift n hn h x (p218_col (n - 1) x - 1) (by omega)
        omega
    have a4 : p218_col (n - 1) x < p218_col n x := by omega
    exact ⟨p218_col (n - 1) x, le_refl _, a4, a2, a3⟩
theorem p218_layer_block (n t : ℕ) (hn : 1 ≤ n) (h0 : p218_W n (2 * t) = 1)
    (h1 : p218_W n (2 * t + 1) = 2) :
    ∃ x y : ℕ, (x, y) ∈ layer n ∧ (x + 1, y) ∈ layer n ∧ (x, y + 1) ∈ layer n ∧
      (x + 1, y + 1) ∈ layer n := by
  have hD : p218_D n (2 * t + 1) = 1 := by
    have h2 := p218_W_succ_even n t
    rw [h0, h1] at h2
    omega
  obtain ⟨_, hT⟩ := p218_D_T n _ hD
  have hlt : p218_e n (2 * t + 2) < p218_e n (2 * t + 1) := p218_e_lt n (2 * t + 1) (by omega) hT
  have e1 := p218_A_succ_even n t
  have e2 := p218_A_succ_odd n t
  have p0 := p218_A_pred n (2 * t) hn
  have p1 := p218_A_pred n (2 * t + 1) hn
  have n0 := p218_A_nonneg (n - 1) (2 * t)
  have n1 := p218_A_nonneg (n - 1) (2 * t + 1)
  obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le n0
  obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le n1
  have key : ∀ i j : ℕ, i ≤ 1 → j ≤ 1 → (x + i, y + j) ∈ layer n := by
    intro i j hi hj
    rw [p218_mem_layer]
    constructor
    · have h3 := p218_col_out (n - 1) t (x + i) (by rw [hx]; push_cast; omega)
      rw [hy] at h3
      omega
    · rw [p218_col_iff]
      refine ⟨t, Or.inl ⟨?_, ?_⟩⟩
      · push_cast
        omega
      · push_cast
        omega
  exact ⟨x, y, key 0 0 (by omega) (by omega), key 1 0 (by omega) (by omega),
    key 0 1 (by omega) (by omega), key 1 1 (by omega) (by omega)⟩
theorem p218_layer_extra (n s0 t : ℕ) (H : p218_Strip n s0) (ht : s0 ≤ 2 * t)
    (h0 : p218_W n (2 * t) = 0) (h1 : p218_W n (2 * t + 1) = 1) :
    ∃ p ∈ layer n, p ∉ p218_rib n s0 ∧ p ∉ p218_ribT n s0 := by
  obtain ⟨hn, hs2, hev, hW1, hW0⟩ := H
  obtain ⟨u, hu⟩ : ∃ u : ℕ, s0 = 2 * u := ⟨s0 / 2, by omega⟩
  subst hu
  have hD : p218_D n (2 * t + 1) = 1 := by
    have h2 := p218_W_succ_even n t
    rw [h0, h1] at h2
    omega
  obtain ⟨_, hT⟩ := p218_D_T n _ hD
  have hlt : p218_e n (2 * t + 2) < p218_e n (2 * t + 1) := p218_e_lt n (2 * t + 1) (by omega) hT
  have e1 := p218_A_succ_even n t
  have e2 := p218_A_succ_odd n t
  have p0 := p218_A_pred n (2 * t) hn
  have p1 := p218_A_pred n (2 * t + 1) hn
  have n0 := p218_A_nonneg (n - 1) (2 * t)
  have n1 := p218_A_nonneg (n - 1) (2 * t + 1)
  have hm := p218_A_even_mono n u t (by omega)
  obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le n0
  obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le n1
  refine ⟨(x, y), ?_, ?_, ?_⟩
  · rw [p218_mem_layer]
    constructor
    · have h3 := p218_col_out (n - 1) t x (le_of_eq hx)
      rw [hy] at h3
      omega
    · apply (p218_col_iff n x y).mpr
      exact ⟨t, Or.inl ⟨by omega, by omega⟩⟩
  · intro hmem
    have h5 : ((x : ℕ) : ℤ) < p218_A n (2 * u) := (Finset.mem_filter.mp hmem).2
    omega
  · intro hmem
    have h5 : ((y : ℕ) : ℤ) < p218_A n (2 * u) := (Finset.mem_filter.mp hmem).2
    omega
theorem p218_backward (k n : ℕ) (hn : 1 ≤ n)
    (h : ∀ j : ℕ, (p218_D n j = 1 ↔ (j = 1 ∨ j = 2 ^ (k + 1)))) : inColumn n (k + 1) := by
  have hJ2 : 2 ≤ 2 ^ (k + 1) := by
    have h1 : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_one] at h1
    exact h1
  have hJe : 2 ^ (k + 1) % 2 = 0 := by
    rw [pow_succ]; omega
  obtain ⟨H, h0⟩ := p218_W_of_pattern n (2 ^ (k + 1)) hn hJe hJ2 h
  have hcon : connected (p218_rib n (2 ^ (k + 1))) :=
    (p218_connected_iff _).mpr ⟨⟨_, p218_rib_corner n _ H⟩, p218_rib_reach n _ H⟩
  refine ⟨p218_rib n (2 ^ (k + 1)), p218_ribT n (2 ^ (k + 1)), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · ext p
    constructor
    · intro hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact (Finset.mem_filter.mp hp).1
      · exact (Finset.mem_filter.mp hp).1
    · intro hp
      exact Finset.mem_union.mpr (p218_layer_cover n _ H h0 p hp)
  · rw [Finset.disjoint_left]
    intro p hp hq
    have h1 := p218_rib_low n _ H p hp
    have h2 : (p.2 : ℤ) < p218_A n (2 ^ (k + 1)) := (Finset.mem_filter.mp hq).2
    omega
  · exact hcon
  · rw [p218_ribT_eq, p218_tr_connected]
    exact hcon
  · rw [p218_separated_iff]
    intro p hp q hq
    by_contra hadj
    have hadj1 : adjacent p q = true := Bool.eq_true_of_not_eq_false hadj
    have hq1 := p218_rib_closed n _ H p q hp (Finset.mem_filter.mp hq).1 hadj1
    have h1 := p218_rib_low n _ H q hq1
    have h2 : (q.2 : ℤ) < p218_A n (2 ^ (k + 1)) := (Finset.mem_filter.mp hq).2
    omega
  · exact p218_rib_widthOne n _ H
  · rw [p218_ribT_eq, p218_tr_widthOne]
    exact p218_rib_widthOne n _ H
  · rw [p218_rib_sides n _ H]
    ring
  · rw [p218_ribT_eq, p218_tr_sides, p218_rib_sides n _ H]
    ring
theorem p218M7_forward_aux (k n : ℕ) (hn : 1 ≤ n) (s t : Finset Cell) (h2 : twoParts n s t)
    (hs : sides s = 2 ^ (k + 1 + 1)) (h0 : (0, n - 1) ∈ s) :
    ∀ j : ℕ, (p218_D n j = 1 ↔ (j = 1 ∨ j = 2 ^ (k + 1))) := by
  obtain ⟨hst, hdis, hcs, hct, hsep, hws, hwt⟩ := h2
  have hsL : s ⊆ layer n := hst ▸ Finset.subset_union_left
  have htL : t ⊆ layer n := hst ▸ Finset.subset_union_right
  rcases p218_W_cases n hn with hA | ⟨u, hu, hu0, hu1⟩ | ⟨s0, H⟩
  · exfalso
    obtain ⟨q, hq⟩ := hct.1
    have hqs := p218_reach_part (layer n) s t hst hsep _ q h0
      (p218_layer_linked n hn hA _ (hsL h0) q (htL hq))
    exact Finset.disjoint_left.mp hdis hqs hq
  · exfalso
    obtain ⟨x, y, b1, b2, b3, b4⟩ := p218_layer_block n u hn hu0 hu1
    exact p218_no_block (layer n) s t hst hsep hws hwt x y b1 b2 b3 b4
  · have hsub : p218_rib n s0 ⊆ layer n := Finset.filter_subset _ _
    have hs_eq : s = p218_rib n s0 := by
      apply Finset.Subset.antisymm
      · intro q hq
        have hr := ((p218_connected_iff s).mp hcs).2 _ h0 q hq
        exact p218_reach_closed (layer n) (p218_rib n s0)
          (fun a ha b hb hab => p218_rib_closed n s0 H a b ha hb hab) _ q (p218_rib_corner n s0 H)
          (p218_reach_mono s (layer n) hsL _ _ hr)
      · intro q hq
        have hr := p218_rib_reach n s0 H _ (p218_rib_corner n s0 H) q hq
        exact p218_reach_part (layer n) s t hst hsep _ q h0 (p218_reach_mono _ _ hsub _ _ hr)
    have hs0 : s0 = 2 ^ (k + 1) := by
      have h3 := p218_rib_sides n s0 H
      rw [← hs_eq, hs, pow_succ] at h3
      omega
    have hcT : (n - 1, 0) ∈ p218_ribT n s0 := by
      rw [p218_ribT_eq, p218_mem_tr]
      exact p218_rib_corner n s0 H
    have hct1 : (n - 1, 0) ∈ t := by
      have h4 : (n - 1, 0) ∈ s ∪ t := by
        rw [hst]
        exact (Finset.mem_filter.mp hcT).1
      rcases Finset.mem_union.mp h4 with h5 | h5
      · exfalso
        rw [hs_eq] at h5
        have h6 := p218_rib_low n s0 H _ h5
        have h7 : ((n - 1, 0) : Cell).2 = 0 := rfl
        have h8 : (((n - 1, 0) : Cell).2 : ℤ) < p218_A n s0 := (Finset.mem_filter.mp hcT).2
        omega
      · exact h5
    have ht_sub : t ⊆ p218_ribT n s0 := by
      intro q hq
      have hr := ((p218_connected_iff t).mp hct).2 _ hct1 q hq
      exact p218_reach_closed (layer n) (p218_ribT n s0)
        (fun a ha b hb hab => p218_ribT_closed n s0 H a b ha hb hab) _ q hcT
        (p218_reach_mono t (layer n) htL _ _ hr)
    obtain ⟨hD1, hDlow⟩ := p218_D_of_W n s0 H
    have hbeyond : ∀ j : ℕ, s0 < j → p218_D n j = 0 := by
      by_contra hne
      have hex : ∃ j : ℕ, s0 < j ∧ p218_D n j = 1 := by
        by_contra hno
        apply hne
        intro j hj
        rcases p218_D_cases n j with h | h
        · exact h
        · exact absurd ⟨j, hj, h⟩ hno
      obtain ⟨hs1, hs1D⟩ := Nat.find_spec hex
      have hmid : ∀ j : ℕ, s0 < j → j < Nat.find hex → p218_D n j = 0 := by
        intro j hj hj1
        have h9 := Nat.find_min hex hj1
        rcases p218_D_cases n j with h | h
        · exact h
        · exact absurd ⟨hj, h⟩ h9
      have hodd := p218_next_odd n s0 (Nat.find hex) H.2.2.1 hD1 hDlow hs1 hs1D hmid
      obtain ⟨u, hu⟩ : ∃ u : ℕ, Nat.find hex = 2 * u + 1 := ⟨Nat.find hex / 2, by omega⟩
      rw [hu] at hs1 hs1D hmid
      have hW0 := p218_W_after n s0 (2 * u + 1) H.2.2.2.2 hmid (2 * u) (by have := H.2.2.1; omega) (by omega)
      have hW1 : p218_W n (2 * u + 1) = 1 := by
        rw [p218_W_succ_even, hW0, hs1D]
        norm_num
      obtain ⟨p, hpL, hp1, hp2⟩ := p218_layer_extra n s0 u H (by have := H.2.2.1; omega) hW0 hW1
      rw [← hst] at hpL
      rcases Finset.mem_union.mp hpL with hp | hp
      · exact hp1 (hs_eq ▸ hp)
      · exact hp2 (ht_sub hp)
    intro j
    constructor
    · intro hj
      obtain ⟨hj1, _⟩ := p218_D_T n j hj
      rcases Nat.lt_trichotomy j s0 with hlt | heq | hgt
      · by_cases hj2 : j = 1
        · exact Or.inl hj2
        · have h10 := hDlow j (by omega) hlt
          omega
      · exact Or.inr (heq.trans hs0)
      · have h10 := hbeyond j hgt
        omega
    · rintro (rfl | rfl)
      · exact p218_D_one n hn
      · rw [← hs0]
        exact hD1
theorem p218_forward (k n : ℕ) (hn : 1 ≤ n) (h : inColumn n (k + 1)) :
    ∀ j : ℕ, (p218_D n j = 1 ↔ (j = 1 ∨ j = 2 ^ (k + 1))) := by
  obtain ⟨s, t, h2, hs, ht⟩ := h
  have h0 : (0, n - 1) ∈ s ∪ t := by
    rw [h2.1]
    exact p218_layer_corner n hn
  rcases Finset.mem_union.mp h0 with h1 | h1
  · exact p218M7_forward_aux k n hn s t h2 hs h1
  · exact p218M7_forward_aux k n hn t s (p218_twoParts_comm n s t h2) ht h1
theorem p218_infinite : {n : ℕ | ∃ k : ℕ, 0 < k ∧ inColumn n k}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (a + 5)
  have h4 : (2 : ℕ) ^ (1 + 1) = 4 := by norm_num
  refine ⟨2 * p, ⟨2, by omega, ?_⟩, by omega⟩
  exact p218_backward 1 (2 * p) (by omega)
    (fun j => by rw [h4]; exact p218_D_two_prime p j hp2 (by omega))

end OeisA365440Corrected

open OMA.S_oeis_a365440 OeisA365440Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a365440.main := by
  refine ⟨?_, ?_, p218_infinite⟩
  · intro k n hk hn
    constructor
    · intro h
      exact (p218_pattern_iff k n hk hn).mpr (p218_forward k n hn h)
    · intro h
      exact p218_backward k n hn ((p218_pattern_iff k n hk hn).mp h)
  · intro k n _ h
    obtain ⟨s, t, h2, _, _⟩ := h
    exact ⟨s, t, h2⟩
