import OMAStatements.S_oeis_a205573

import Mathlib

/-!
# A205573: Conjecture 1 and Conjecture 2 (row generating functions)

Let W(k, h) be the entry of B_n^k in the corner row at distance h from the corner; it satisfies
W(k+1, h) = [h = 0] W(k, 0) + W(k, h−1) + W(k, h+1) with the evident boundary terms. For k + h ≤ 2n + 1 one
has W(k, h) = C(k, (k+h+1)/2), by induction with Pascal's rule; h = 0 gives Conjecture 1 (the folding of
walks described in issue 340451, from a note by Blake Stone, in closed form). For Conjecture 2 let
q_0 = q_1 = 1, q_(m+2) = q_(m+1) − X² q_m and D = q_(n+1) − X q_n. The generating functions G_h of W(·, h)
satisfy G_h = [h = 0] + X·N(G)_h, and w_h = X^h q_(n−h) satisfies w_h = [h = 0]·D + X·N(w)_h, so E = G·D − w
satisfies E = X·N(E), is divisible by every power of X and vanishes. Hence G_0 · D = q_n, and the two sums in
the statement are D and q_n.
-/

namespace OeisA205573Corrected
open OMA.S_oeis_a205573

def p468_W (n : ℕ) : ℕ → ℕ → ℕ
  | 0, h => if h = 0 then 1 else 0
  | (k + 1), h => (if h = 0 then p468_W n k 0 else 0) + (if 1 ≤ h then p468_W n k (h - 1) else 0)
      + (if h + 1 ≤ n then p468_W n k (h + 1) else 0)

theorem p468_W_zero (n h : ℕ) : p468_W n 0 h = if h = 0 then 1 else 0 := rfl

theorem p468_W_succ (n k h : ℕ) : p468_W n (k + 1) h =
    (if h = 0 then p468_W n k 0 else 0) + (if 1 ≤ h then p468_W n k (h - 1) else 0)
      + (if h + 1 ≤ n then p468_W n k (h + 1) else 0) := rfl

theorem p468_B_apply (n : ℕ) (l i : Fin (n + 1)) :
    B n l i = (if l.val + 1 = i.val then 1 else 0) + (if i.val + 1 = l.val then 1 else 0)
      + (if l.val = n ∧ i.val = n then 1 else 0) := by
  unfold B
  split_ifs <;> omega

theorem p468_single {R : Type*} [AddCommMonoid R] (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (f : ℕ → R) (a : ℕ)
    (hp : ∀ l ∈ s, p l → l = a) : ∑ l ∈ s, (if p l then f l else 0) = if a ∈ s ∧ p a then f a else 0 := by
  by_cases h : a ∈ s ∧ p a
  · rw [if_pos h, Finset.sum_eq_single_of_mem a h.1 (fun l hl hne => if_neg (fun hpl => hne (hp l hl hpl))), if_pos h.2]
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun l hl => if_neg (fun hpl => h ?_))
    have e := hp l hl hpl
    subst e
    exact ⟨hl, hpl⟩

theorem p468_sumB (n : ℕ) [ft : Fintype (Fin (n + 1))] (i : Fin (n + 1)) (f : ℕ → ℕ) :
    ∑ l : Fin (n + 1), f l.val * B n l i =
      (if i.val = n then f n else 0) + (if i.val + 1 ≤ n then f (i.val + 1) else 0)
        + (if 1 ≤ i.val then f (i.val - 1) else 0) := by
  have hft : ft = Fin.fintype (n + 1) := Subsingleton.elim _ _
  subst hft
  have hi := i.isLt
  have h1 : ∀ l : Fin (n + 1), f l.val * B n l i =
      (if l.val + 1 = i.val then f l.val else 0) + (if i.val + 1 = l.val then f l.val else 0)
        + (if l.val = n ∧ i.val = n then f l.val else 0) := by
    intro l
    rw [p468_B_apply]
    simp only [mul_add, mul_ite, mul_one, mul_zero]
  have h2 := Fin.sum_univ_eq_sum_range (fun l : ℕ => (if l + 1 = i.val then f l else 0) + (if i.val + 1 = l then f l else 0)
        + (if l = n ∧ i.val = n then f l else 0)) (n + 1)
  rw [Finset.sum_congr rfl (fun l _ => h1 l)]
  refine h2.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    p468_single _ (fun l => l + 1 = i.val) f (i.val - 1) (fun l _ (h : l + 1 = i.val) => by omega),
    p468_single _ (fun l => i.val + 1 = l) f (i.val + 1) (fun l _ (h : i.val + 1 = l) => by omega),
    p468_single _ (fun l => l = n ∧ i.val = n) f n (fun l _ (h : l = n ∧ i.val = n) => h.1)]
  simp only [Finset.mem_range, and_true, true_and]
  split_ifs <;> omega

theorem p468_bridge (n k : ℕ) : ∀ i : Fin (n + 1), (B n ^ k) (Fin.last n) i = p468_W n k (n - i.val) := by
  induction k with
  | zero =>
    intro i
    have hi := i.isLt
    rw [pow_zero, Matrix.one_apply, p468_W_zero]
    by_cases h : Fin.last n = i
    · rw [if_pos h, if_pos (by rw [← h, Fin.val_last, Nat.sub_self])]
    · rw [if_neg h, if_neg]
      intro h2
      apply h
      apply Fin.ext
      rw [Fin.val_last]
      omega
  | succ k ih =>
    intro i
    have hi := i.isLt
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih]
    rw [p468_sumB n i (fun l => p468_W n k (n - l)), p468_W_succ, Nat.sub_self, Nat.sub_add_eq]
    by_cases h1 : 1 ≤ i.val
    · rw [if_pos h1, if_pos (show n - i.val + 1 ≤ n by omega), show n - (i.val - 1) = n - i.val + 1 by omega]
      split_ifs <;> omega
    · rw [if_neg h1, if_neg (show ¬ (n - i.val + 1 ≤ n) by omega)]
      split_ifs <;> omega

theorem p468_half (k : ℕ) : Nat.choose k ((k + 1) / 2) = Nat.choose k (k / 2) :=
  Nat.choose_symm_of_eq_add (by omega)

theorem p468_closed (n : ℕ) : ∀ k h : ℕ, h ≤ n → k + h ≤ 2 * n + 1 → p468_W n k h = Nat.choose k ((k + h + 1) / 2) := by
  intro k
  induction k with
  | zero =>
    intro h _ _
    rw [p468_W_zero]
    by_cases h0 : h = 0
    · subst h0
      rw [if_pos rfl]
      rfl
    · rw [if_neg h0, Nat.choose_eq_zero_of_lt (by omega)]
  | succ k ih =>
    intro h hn hk
    rw [p468_W_succ]
    have t3 : (if h + 1 ≤ n then p468_W n k (h + 1) else 0) = Nat.choose k ((k + h) / 2 + 1) := by
      by_cases c : h + 1 ≤ n
      · rw [if_pos c, ih (h + 1) c (by omega)]
        congr 1
        omega
      · rw [if_neg c, Nat.choose_eq_zero_of_lt (by omega)]
    have t12 : (if h = 0 then p468_W n k 0 else 0) + (if 1 ≤ h then p468_W n k (h - 1) else 0) =
        Nat.choose k ((k + h) / 2) := by
      by_cases h0 : h = 0
      · subst h0
        rw [if_pos rfl, if_neg (by omega), ih 0 (by omega) (by omega), add_zero, Nat.add_zero]
        exact p468_half k
      · rw [if_neg h0, if_pos (by omega), ih (h - 1) (by omega) (by omega), zero_add]
        congr 1
        omega
    have e : (k + 1 + h + 1) / 2 = (k + h) / 2 + 1 := by omega
    rw [t12, t3, e, Nat.choose_succ_succ']

theorem p468_M (n k : ℕ) : M n k = p468_W n k 0 :=
  (p468_bridge n k (Fin.last n)).trans (by rw [Fin.val_last, Nat.sub_self])

theorem p468_c1 (n j : ℕ) (hj : j ≤ 2 * n + 1) : M n j = Nat.choose j (j / 2) := by
  rw [p468_M, p468_closed n j 0 (by omega) (by omega), Nat.add_zero]
  exact p468_half j

noncomputable def p468_q : ℕ → PowerSeries ℤ
  | 0 => 1
  | 1 => 1
  | (m + 2) => p468_q (m + 1) - PowerSeries.X ^ 2 * p468_q m

theorem p468_q0 : p468_q 0 = 1 := by
  rw [p468_q]

theorem p468_q1 : p468_q 1 = 1 := by
  rw [p468_q]

theorem p468_q2 (m : ℕ) : p468_q (m + 2) = p468_q (m + 1) - PowerSeries.X ^ 2 * p468_q m := by
  rw [p468_q]

def p468_qc (m k : ℕ) : ℤ := if k % 2 = 0 then (-1) ^ (k / 2) * ((m - k / 2).choose (k / 2) : ℤ) else 0

theorem p468_qc_even (m i : ℕ) : p468_qc m (2 * i) = (-1) ^ i * ((m - i).choose i : ℤ) := by
  unfold p468_qc
  rw [if_pos (by omega), show 2 * i / 2 = i by omega]

theorem p468_qc_odd (m i : ℕ) : p468_qc m (2 * i + 1) = 0 := by
  unfold p468_qc
  rw [if_neg (by omega)]

theorem p468_pascal (m j : ℕ) : (m + 1 - j).choose (j + 1) = (m - j).choose (j + 1) + (m - j).choose j := by
  by_cases h : j ≤ m
  · have e : m + 1 - j = (m - j) + 1 := by omega
    rw [e, Nat.choose_succ_succ', add_comm]
  · rw [Nat.choose_eq_zero_of_lt (show m + 1 - j < j + 1 by omega), Nat.choose_eq_zero_of_lt (show m - j < j + 1 by omega),
      Nat.choose_eq_zero_of_lt (show m - j < j by omega)]

theorem p468_qc_rec (m k : ℕ) :
    p468_qc (m + 2) k = p468_qc (m + 1) k - (if 2 ≤ k then p468_qc m (k - 2) else 0) := by
  obtain ⟨i, hi | hi⟩ : ∃ i, k = 2 * i ∨ k = 2 * i + 1 := ⟨k / 2, by omega⟩
  · subst hi
    rcases i with _ | j
    · rw [p468_qc_even, p468_qc_even, if_neg (by omega), Nat.choose_zero_right, Nat.choose_zero_right, sub_zero]
    · have e1 : m + 2 - (j + 1) = m + 1 - j := by omega
      have e2 : m + 1 - (j + 1) = m - j := by omega
      rw [p468_qc_even, p468_qc_even, if_pos (by omega), show 2 * (j + 1) - 2 = 2 * j by omega, p468_qc_even, e1, e2,
        p468_pascal, pow_succ]
      push_cast
      ring
  · subst hi
    rw [p468_qc_odd, p468_qc_odd]
    by_cases c : 2 ≤ 2 * i + 1
    · rw [if_pos c, show 2 * i + 1 - 2 = 2 * (i - 1) + 1 by omega, p468_qc_odd, sub_zero]
    · rw [if_neg c, sub_zero]

theorem p468_qc_small (m : ℕ) (hm : m ≤ 1) (k : ℕ) : p468_qc m k = if k = 0 then 1 else 0 := by
  obtain ⟨i, hi | hi⟩ : ∃ i, k = 2 * i ∨ k = 2 * i + 1 := ⟨k / 2, by omega⟩
  · subst hi
    rw [p468_qc_even]
    rcases i with _ | j
    · rw [if_pos rfl, Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul]
    · rw [if_neg (by omega), Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  · subst hi
    rw [p468_qc_odd, if_neg (by omega)]

theorem p468_q_coeff_aux (m : ℕ) : (∀ k, PowerSeries.coeff k (p468_q m) = p468_qc m k) ∧
    (∀ k, PowerSeries.coeff k (p468_q (m + 1)) = p468_qc (m + 1) k) := by
  induction m with
  | zero =>
    constructor
    · intro k
      rw [p468_q0, PowerSeries.coeff_one, p468_qc_small 0 (by omega)]
    · intro k
      rw [p468_q1, PowerSeries.coeff_one, p468_qc_small (0 + 1) (by omega)]
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    intro k
    rw [p468_q2 m, map_sub, PowerSeries.coeff_X_pow_mul', ih.2 k, p468_qc_rec]
    by_cases c : 2 ≤ k
    · rw [if_pos c, if_pos c, ih.1]
    · rw [if_neg c, if_neg c]

theorem p468_q_coeff (m k : ℕ) : PowerSeries.coeff k (p468_q m) = p468_qc m k :=
  (p468_q_coeff_aux m).1 k

theorem p468_cX_even (n i : ℕ) : PowerSeries.coeff (2 * i) (PowerSeries.X * p468_q n) = 0 := by
  rcases i with _ | j
  · exact PowerSeries.coeff_zero_X_mul _
  · rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, PowerSeries.coeff_succ_X_mul, p468_q_coeff, p468_qc_odd]

theorem p468_den (n : ℕ) : (∑ j ∈ Finset.range (n + 2),
          PowerSeries.C ((-1 : ℤ) ^ ((j + 1) / 2) * ((n + 1 - (j + 1) / 2).choose (j / 2) : ℤ)) * PowerSeries.X ^ j) = (p468_q (n + 1) - PowerSeries.X * p468_q n) := by
  ext k
  rw [map_sum]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [@p468_single ℤ _ (Finset.range (n + 2)) (fun j => k = j) _
    (fun j => (-1 : ℤ) ^ ((j + 1) / 2) * ((n + 1 - (j + 1) / 2).choose (j / 2) : ℤ)) k (fun l _ (h : k = l) => h.symm)]
  rw [map_sub, p468_q_coeff]
  obtain ⟨i, hi | hi⟩ : ∃ i, k = 2 * i ∨ k = 2 * i + 1 := ⟨k / 2, by omega⟩
  · subst hi
    rw [p468_cX_even, sub_zero, p468_qc_even, show (2 * i + 1) / 2 = i by omega, show 2 * i / 2 = i by omega]
    by_cases c : 2 * i ∈ Finset.range (n + 2) ∧ 2 * i = 2 * i
    · rw [if_pos c]
    · rw [if_neg c, Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at c; omega), Nat.cast_zero, mul_zero]
  · subst hi
    rw [PowerSeries.coeff_succ_X_mul, p468_q_coeff, p468_qc_odd, p468_qc_even, show (2 * i + 1 + 1) / 2 = i + 1 by omega,
      show (2 * i + 1) / 2 = i by omega, show n + 1 - (i + 1) = n - i by omega, pow_succ]
    by_cases c : 2 * i + 1 ∈ Finset.range (n + 2) ∧ 2 * i + 1 = 2 * i + 1
    · rw [if_pos c]
      ring
    · rw [if_neg c, Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at c; omega), Nat.cast_zero, mul_zero, sub_zero]

theorem p468_num (n : ℕ) : (∑ i ∈ Finset.range (n / 2 + 1),
          PowerSeries.C ((-1 : ℤ) ^ i * ((n - i).choose i : ℤ)) * PowerSeries.X ^ (2 * i)) = p468_q n := by
  ext k
  rw [map_sum, p468_q_coeff]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [@p468_single ℤ _ (Finset.range (n / 2 + 1)) (fun i => k = 2 * i) _
    (fun i => (-1 : ℤ) ^ i * ((n - i).choose i : ℤ)) (k / 2) (fun l _ (h : k = 2 * l) => by omega)]
  by_cases c : k / 2 ∈ Finset.range (n / 2 + 1) ∧ k = 2 * (k / 2)
  · rw [if_pos c]
    obtain ⟨c1, c2⟩ := c
    rw [c2, p468_qc_even, ← c2]
  · rw [if_neg c]
    unfold p468_qc
    by_cases hk : k % 2 = 0
    · rw [if_pos hk, Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at c; omega), Nat.cast_zero, mul_zero]
    · rw [if_neg hk]

noncomputable def p468_G (n h : ℕ) : PowerSeries ℤ := PowerSeries.mk (fun k => (p468_W n k h : ℤ))

noncomputable def p468_N (n : ℕ) (T : ℕ → PowerSeries ℤ) (h : ℕ) : PowerSeries ℤ :=
  (if h = 0 then T 0 else 0) + (if 1 ≤ h then T (h - 1) else 0) + (if h + 1 ≤ n then T (h + 1) else 0)

noncomputable def p468_w (n h : ℕ) : PowerSeries ℤ := PowerSeries.X ^ h * p468_q (n - h)

theorem p468_N_sub (n : ℕ) (S T : ℕ → PowerSeries ℤ) (h : ℕ) :
    p468_N n (fun j => S j - T j) h = p468_N n S h - p468_N n T h := by
  unfold p468_N
  split_ifs <;> ring

theorem p468_N_mul (n : ℕ) (S : ℕ → PowerSeries ℤ) (D : PowerSeries ℤ) (h : ℕ) :
    p468_N n (fun j => S j * D) h = p468_N n S h * D := by
  unfold p468_N
  split_ifs <;> ring

theorem p468_N_dvd (n m : ℕ) (T : ℕ → PowerSeries ℤ) (hT : ∀ j, j ≤ n → PowerSeries.X ^ m ∣ T j) (h : ℕ) (hh : h ≤ n) :
    PowerSeries.X ^ m ∣ p468_N n T h := by
  unfold p468_N
  refine dvd_add (dvd_add ?_ ?_) ?_
  · split_ifs
    · exact hT 0 (by omega)
    · exact dvd_zero _
  · split_ifs
    · exact hT _ (by omega)
    · exact dvd_zero _
  · split_ifs with c
    · exact hT _ c
    · exact dvd_zero _

theorem p468_ci (c : Prop) [Decidable c] (f : ℕ → ℕ) (k : ℕ) :
    PowerSeries.coeff k (if c then PowerSeries.mk (fun j => (f j : ℤ)) else 0) = ((if c then f k else 0 : ℕ) : ℤ) := by
  split_ifs
  · rw [PowerSeries.coeff_mk]
  · rw [map_zero, Nat.cast_zero]

theorem p468_G_rel (n h : ℕ) :
    p468_G n h = (if h = 0 then 1 else 0) + PowerSeries.X * p468_N n (p468_G n) h := by
  ext k
  rcases k with _ | k
  · rw [map_add, PowerSeries.coeff_zero_X_mul, add_zero]
    unfold p468_G
    rw [PowerSeries.coeff_mk, p468_W_zero]
    split_ifs
    · rw [PowerSeries.coeff_zero_one, Nat.cast_one]
    · rw [map_zero, Nat.cast_zero]
  · rw [map_add, PowerSeries.coeff_succ_X_mul]
    have e0 : PowerSeries.coeff (k + 1) (if h = 0 then (1 : PowerSeries ℤ) else 0) = 0 := by
      split_ifs
      · rw [PowerSeries.coeff_one, if_neg (by omega)]
      · rw [map_zero]
    rw [e0, zero_add]
    unfold p468_N p468_G
    rw [map_add, map_add, p468_ci, p468_ci, p468_ci, PowerSeries.coeff_mk, p468_W_succ, Nat.cast_add, Nat.cast_add]

theorem p468_w_rel (n h : ℕ) (hh : h ≤ n) :
    p468_w n h = (if h = 0 then 1 else 0) * (p468_q (n + 1) - PowerSeries.X * p468_q n) + PowerSeries.X * p468_N n (p468_w n) h := by
  unfold p468_N p468_w
  rcases h with _ | j
  · rcases n with _ | m
    · rw [if_pos (show (0 : ℕ) = 0 from rfl), if_pos (show (0 : ℕ) = 0 from rfl), if_neg (show ¬ (1 ≤ 0) by omega),
        if_neg (show ¬ (0 + 1 ≤ 0) by omega)]
      show PowerSeries.X ^ 0 * p468_q 0 = 1 * (p468_q 1 - PowerSeries.X * p468_q 0)
        + PowerSeries.X * (PowerSeries.X ^ 0 * p468_q 0 + 0 + 0)
      rw [p468_q0, p468_q1]
      ring
    · rw [if_pos (show (0 : ℕ) = 0 from rfl), if_pos (show (0 : ℕ) = 0 from rfl), if_neg (show ¬ (1 ≤ 0) by omega),
        if_pos (show 0 + 1 ≤ m + 1 by omega)]
      show PowerSeries.X ^ 0 * p468_q (m + 1) = 1 * (p468_q (m + 2) - PowerSeries.X * p468_q (m + 1))
        + PowerSeries.X * (PowerSeries.X ^ 0 * p468_q (m + 1) + 0 + PowerSeries.X ^ (0 + 1) * p468_q m)
      rw [p468_q2 m]
      ring
  · by_cases c : j + 1 + 1 ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, n = j + 1 + (m + 1) := ⟨n - j - 2, by omega⟩
      have e1 : j + 1 + (m + 1) - (j + 1) = m + 1 := by omega
      have e2 : j + 1 + (m + 1) - (j + 1 - 1) = m + 2 := by omega
      have e3 : j + 1 + (m + 1) - (j + 1 + 1) = m := by omega
      have e4 : j + 1 - 1 = j := by omega
      rw [if_neg (show ¬ (j + 1 = 0) by omega), if_neg (show ¬ (j + 1 = 0) by omega), if_pos (show 1 ≤ j + 1 by omega),
        if_pos c, e1, e2, e3, e4, p468_q2 m]
      ring
    · have e : n = j + 1 := by omega
      subst e
      have e2 : j + 1 - (j + 1 - 1) = 1 := by omega
      have e4 : j + 1 - 1 = j := by omega
      rw [if_neg (show ¬ (j + 1 = 0) by omega), if_neg (show ¬ (j + 1 = 0) by omega), if_pos (show 1 ≤ j + 1 by omega),
        if_neg c, Nat.sub_self, e2, e4, p468_q0, p468_q1]
      ring

theorem p468_E_rel (n h : ℕ) (hh : h ≤ n) :
    p468_G n h * (p468_q (n + 1) - PowerSeries.X * p468_q n) - p468_w n h =
      PowerSeries.X * p468_N n (fun j => p468_G n j * (p468_q (n + 1) - PowerSeries.X * p468_q n) - p468_w n j) h := by
  rw [p468_N_sub, p468_N_mul]
  have e1 := p468_G_rel n h
  have e2 := p468_w_rel n h hh
  linear_combination (p468_q (n + 1) - PowerSeries.X * p468_q n) * e1 - e2

theorem p468_E_dvd (n m : ℕ) :
    ∀ h, h ≤ n → PowerSeries.X ^ m ∣ (p468_G n h * (p468_q (n + 1) - PowerSeries.X * p468_q n) - p468_w n h) := by
  induction m with
  | zero =>
    intro h _
    rw [pow_zero]
    exact one_dvd _
  | succ m ih =>
    intro h hh
    rw [p468_E_rel n h hh, pow_succ']
    exact mul_dvd_mul_left _ (p468_N_dvd n m _ ih h hh)

theorem p468_E_zero (n h : ℕ) (hh : h ≤ n) : p468_G n h * (p468_q (n + 1) - PowerSeries.X * p468_q n) = p468_w n h := by
  rw [← sub_eq_zero]
  ext k
  rw [map_zero]
  exact PowerSeries.X_pow_dvd_iff.mp (p468_E_dvd n (k + 1) h hh) k (Nat.lt_succ_self k)

theorem p468_c3 (n : ℕ) : (PowerSeries.mk fun k => (M n k : ℤ)) *
        (∑ j ∈ Finset.range (n + 2),
          PowerSeries.C ((-1 : ℤ) ^ ((j + 1) / 2) * ((n + 1 - (j + 1) / 2).choose (j / 2) : ℤ)) * PowerSeries.X ^ j)
      = ∑ i ∈ Finset.range (n / 2 + 1),
          PowerSeries.C ((-1 : ℤ) ^ i * ((n - i).choose i : ℤ)) * PowerSeries.X ^ (2 * i) := by
  have e : (PowerSeries.mk fun k => (M n k : ℤ)) = p468_G n 0 := by
    ext k
    unfold p468_G
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, p468_M]
  rw [p468_den, p468_num, e, p468_E_zero n 0 (Nat.zero_le n)]
  unfold p468_w
  rw [pow_zero, one_mul, Nat.sub_zero]

end OeisA205573Corrected

open OMA.S_oeis_a205573 OeisA205573Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a205573.main := by
  exact ⟨⟨p468_c1, fun j => ⟨j, fun n hn => p468_c1 n j (by omega)⟩⟩, p468_c3⟩
