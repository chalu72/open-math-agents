import OMAStatements.S_oeis_a285964

import Mathlib

/-!
# OEIS A285964: a(n)/n → 5/4 for the positions of 0 in the {11->0}-transform of the Thue-Morse word

The Thue-Morse word is cut into blocks of four letters determined by pairs (t(j), t(j+1)); the transform acts blockwise.
A weighted count of zeros against length is controlled by a pair of sums that swap under doubling, which gives an error
O(log N), hence 4 a(n) = 5 n + O(√n).
-/

namespace A285964Corrected
open OMA.S_oeis_a285964

theorem q7_tm_le (i : ℕ) : tm i ≤ 1 := by
  unfold tm; omega

theorem q7_tm_even (j : ℕ) : tm (2 * j) = tm j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rfl
  · unfold tm
    rw [Nat.digits_def' (by norm_num) (by omega), List.sum_cons]
    have h1 : 2 * j % 2 = 0 := by omega
    have h2 : 2 * j / 2 = j := by omega
    rw [h1, h2]
    omega

theorem q7_tm_odd (j : ℕ) : tm (2 * j + 1) = 1 - tm j := by
  unfold tm
  rw [Nat.digits_def' (by norm_num) (by omega), List.sum_cons]
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  rw [h1, h2]
  omega

theorem q7_tm0 : tm 0 = 0 := rfl

theorem q7_tm1 : tm 1 = 1 := by
  rw [show 1 = 2 * 0 + 1 from rfl, q7_tm_odd, q7_tm0]

theorem q7_tm2 : tm 2 = 1 := by
  rw [show 2 = 2 * 1 from rfl, q7_tm_even, q7_tm1]

def q7S (x y : ℕ) : List ℕ := x :: (if y = 0 then [0, 1, 1] else [1, 0, 0])

def q7R (x y : ℕ) : List ℕ :=
  if x = 0 then (if y = 0 then [0, 0, 0] else [0, 1, 0, 0])
  else (if y = 0 then [1, 0, 0] else [0, 0, 0])

theorem q7_tmWord_succ (L : ℕ) : tmWord (L + 1) = tmWord L ++ [tm L] := by
  simp [tmWord, List.range_succ]

theorem q7_tmWord (m : ℕ) : tmWord (4 * m + 3) =
    [0, 1, 1] ++ (List.range m).flatMap (fun j => q7S (tm j) (tm (j + 1))) := by
  induction m with
  | zero =>
    rw [show 4 * 0 + 3 = 0 + 1 + 1 + 1 from rfl, q7_tmWord_succ, q7_tmWord_succ, q7_tmWord_succ]
    simp [tmWord, q7_tm0, q7_tm1, q7_tm2]
  | succ m ih =>
    rw [show 4 * (m + 1) + 3 = 4 * m + 3 + 1 + 1 + 1 + 1 by ring, q7_tmWord_succ, q7_tmWord_succ,
      q7_tmWord_succ, q7_tmWord_succ, ih, List.range_succ, List.flatMap_append]
    have h3 : tm (4 * m + 3) = tm m := by
      rw [show 4 * m + 3 = 2 * (2 * m + 1) + 1 by ring, q7_tm_odd, q7_tm_odd]
      have := q7_tm_le m
      omega
    have h4 : tm (4 * m + 3 + 1) = tm (m + 1) := by
      rw [show 4 * m + 3 + 1 = 2 * (2 * (m + 1)) by ring, q7_tm_even, q7_tm_even]
    have h5 : tm (4 * m + 3 + 1 + 1) = 1 - tm (m + 1) := by
      rw [show 4 * m + 3 + 1 + 1 = 2 * (2 * (m + 1)) + 1 by ring, q7_tm_odd, q7_tm_even]
    have h6 : tm (4 * m + 3 + 1 + 1 + 1) = 1 - tm (m + 1) := by
      rw [show 4 * m + 3 + 1 + 1 + 1 = 2 * (2 * (m + 1) + 1) by ring, q7_tm_even, q7_tm_odd]
    rw [h3, h4, h5, h6]
    have hy := q7_tm_le (m + 1)
    rcases (show tm (m + 1) = 0 ∨ tm (m + 1) = 1 by omega) with h | h <;> simp [q7S, h]

theorem q7_rep_S (x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) (r : List ℕ) :
    rep11 (q7S x y ++ r) = q7R x y ++ rep11 r := by
  interval_cases x <;> interval_cases y <;> simp [q7S, q7R, rep11]

theorem q7_rep_flat (l : List ℕ) : rep11 (l.flatMap (fun j => q7S (tm j) (tm (j + 1)))) =
    l.flatMap (fun j => q7R (tm j) (tm (j + 1))) := by
  induction l with
  | nil => simp [rep11]
  | cons j l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, q7_rep_S _ _ (q7_tm_le _) (q7_tm_le _), ih]

def q7Out (m : ℕ) : List ℕ := [0, 0] ++ (List.range m).flatMap (fun j => q7R (tm j) (tm (j + 1)))

theorem q7_rep011 (X : List ℕ) : rep11 (0 :: 1 :: 1 :: X) = 0 :: 0 :: rep11 X := by
  simp [rep11]

theorem q7_rep_tm (m : ℕ) : rep11 (tmWord (4 * m + 3)) = q7Out m := by
  rw [q7_tmWord, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
    q7_rep011, q7_rep_flat]
  rfl

theorem q7_rep_11 (w : List ℕ) : rep11 (1 :: 1 :: w) = 0 :: rep11 w := by
  simp [rep11]

theorem q7_rep_ne (c d : ℕ) (w : List ℕ) (h : ¬ (c = 1 ∧ d = 1)) :
    rep11 (c :: d :: w) = c :: rep11 (d :: w) := by
  rcases c with _ | _ | c <;> rcases d with _ | _ | d <;> simp_all [rep11]

theorem q7_rep_one (c : ℕ) : rep11 [c] = [c] := by
  rcases c with _ | _ | c <;> simp [rep11]

theorem q7_rep_cons_ne_nil (d : ℕ) (w : List ℕ) : rep11 (d :: w) ≠ [] := by
  rcases w with _ | ⟨e, w⟩
  · rw [q7_rep_one]; simp
  · by_cases h : d = 1 ∧ e = 1
    · obtain ⟨rfl, rfl⟩ := h
      rw [q7_rep_11]; simp
    · rw [q7_rep_ne _ _ _ h]; simp

theorem q7_rep_pre : ∀ (n : ℕ) (u v : List ℕ), u.length ≤ n →
    (rep11 u).dropLast <+: rep11 (u ++ v) := by
  intro n
  induction n with
  | zero =>
    intro u v hu
    obtain rfl : u = [] := List.length_eq_zero_iff.mp (by omega)
    simp [rep11]
  | succ n ih =>
    intro u v hu
    rcases u with _ | ⟨c, _ | ⟨d, w⟩⟩
    · simp [rep11]
    · rw [q7_rep_one]; simp
    · by_cases h : c = 1 ∧ d = 1
      · obtain ⟨rfl, rfl⟩ := h
        rw [q7_rep_11, List.cons_append, List.cons_append, q7_rep_11]
        by_cases hw : rep11 w = []
        · rw [hw]; simp
        · rw [List.dropLast_cons_of_ne_nil hw]
          exact (List.prefix_cons_inj _).mpr (ih w v (by simp at hu; omega))
      · rw [q7_rep_ne _ _ _ h, List.cons_append, List.cons_append, q7_rep_ne _ _ _ h,
          List.dropLast_cons_of_ne_nil (q7_rep_cons_ne_nil _ _)]
        exact (List.prefix_cons_inj _).mpr (ih (d :: w) v (by simp at hu ⊢; omega))

theorem q7_rep_len : ∀ (n : ℕ) (u : List ℕ), u.length ≤ n →
    u.length ≤ 2 * (rep11 u).length := by
  intro n
  induction n with
  | zero =>
    intro u hu
    omega
  | succ n ih =>
    intro u hu
    rcases u with _ | ⟨c, _ | ⟨d, w⟩⟩
    · simp
    · rw [q7_rep_one]; simp
    · by_cases h : c = 1 ∧ d = 1
      · obtain ⟨rfl, rfl⟩ := h
        rw [q7_rep_11]
        have := ih w (by simp at hu; omega)
        simp
        omega
      · rw [q7_rep_ne _ _ _ h]
        have := ih (d :: w) (by simp at hu ⊢; omega)
        simp at this ⊢
        omega

theorem q7_getD_prefix (i : ℕ) (l1 l2 : List ℕ) (hp : l1 <+: l2) (hi : i < l1.length) :
    l1.getD i 0 = l2.getD i 0 := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.getD_append _ _ _ _ hi]

theorem q7_tmWord_add (L d : ℕ) : ∃ v, tmWord (L + d) = tmWord L ++ v := by
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨v ++ [tm (L + d)], ?_⟩
    rw [← add_assoc, q7_tmWord_succ, hv, List.append_assoc]

theorem q7_A (i M : ℕ) (hi : 1 ≤ i) (hM : i + 1 ≤ M) :
    A285963 i = (q7Out M).getD (i - 1) 0 := by
  unfold A285963
  obtain ⟨v, hv⟩ := q7_tmWord_add (2 * i + 4) (4 * M + 3 - (2 * i + 4))
  rw [show 2 * i + 4 + (4 * M + 3 - (2 * i + 4)) = 4 * M + 3 by omega] at hv
  have h1 := q7_rep_pre _ (tmWord (2 * i + 4)) v le_rfl
  rw [← hv, q7_rep_tm] at h1
  have hlen := q7_rep_len _ (tmWord (2 * i + 4)) le_rfl
  have hl : (tmWord (2 * i + 4)).length = 2 * i + 4 := by simp [tmWord]
  rw [hl] at hlen
  have hd : i - 1 < (rep11 (tmWord (2 * i + 4))).dropLast.length := by
    rw [List.length_dropLast]; omega
  rw [← q7_getD_prefix _ _ _ (List.dropLast_prefix _) hd]
  exact q7_getD_prefix _ _ _ h1 hd

theorem q7_out_succ (m : ℕ) : q7Out (m + 1) = q7Out m ++ q7R (tm m) (tm (m + 1)) := by
  simp [q7Out, List.range_succ, List.flatMap_append]

theorem q7_R_len (x y : ℕ) : 3 ≤ (q7R x y).length ∧ (q7R x y).length ≤ 4 := by
  unfold q7R; split_ifs <;> simp

theorem q7_R_two (x y : ℕ) : (q7R x y).getD 2 0 = 0 := by
  unfold q7R; split_ifs <;> rfl

theorem q7_out_len (m : ℕ) : 3 * m + 2 ≤ (q7Out m).length := by
  induction m with
  | zero => simp [q7Out]
  | succ m ih =>
    rw [q7_out_succ, List.length_append]
    have := (q7_R_len (tm m) (tm (m + 1))).1
    omega

theorem q7_out_pre (m d : ℕ) : ∃ v, q7Out (m + d) = q7Out m ++ v := by
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨v, hv⟩ := ih
    exact ⟨v ++ q7R (tm (m + d)) (tm (m + d + 1)), by rw [← add_assoc, q7_out_succ, hv, List.append_assoc]⟩

theorem q7_count (N M : ℕ) (hM : N + 2 ≤ M) :
    Nat.count (fun i => 1 ≤ i ∧ A285963 i = 0) (N + 1) = ((q7Out M).take N).count 0 := by
  induction N with
  | zero => simp [Nat.count_succ]
  | succ N ih =>
    rw [Nat.count_succ, ih (by omega), List.take_add_one]
    have hl := q7_out_len M
    have hN : N < (q7Out M).length := by omega
    rw [List.getElem?_eq_getElem hN, Option.toList_some, List.count_append]
    have hA := q7_A (N + 1) M (by omega) (by omega)
    rw [show N + 1 - 1 = N by omega, List.getD_eq_getElem _ _ hN] at hA
    by_cases h : (q7Out M)[N] = 0
    · rw [if_pos ⟨by omega, by rw [hA, h]⟩, h]; simp
    · rw [if_neg (fun hh => h (hA ▸ hh.2)), List.count_singleton]
      simp [h]

def q7phi (x y : ℕ) : ℤ := if x = 0 then (if y = 0 then 3 else -1) else (if y = 0 then -2 else 3)

def q7psi (x y : ℕ) : ℤ := if x = 0 then (if y = 0 then -3 else 2) else (if y = 0 then 1 else -3)

def q7sum (f : ℕ → ℕ → ℤ) (m : ℕ) : ℤ := ∑ j ∈ Finset.range m, f (tm j) (tm (j + 1))

theorem q7_R_bal (x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) :
    5 * ((q7R x y).count 0 : ℤ) - 4 * (q7R x y).length = q7phi x y := by
  interval_cases x <;> interval_cases y <;> simp [q7R, q7phi]

theorem q7_bal (m : ℕ) : 5 * ((q7Out m).count 0 : ℤ) - 4 * (q7Out m).length = 2 + q7sum q7phi m := by
  induction m with
  | zero => simp [q7Out, q7sum]
  | succ m ih =>
    rw [q7_out_succ, List.count_append, List.length_append, q7sum, Finset.sum_range_succ, ← q7sum]
    have := q7_R_bal (tm m) (tm (m + 1)) (q7_tm_le _) (q7_tm_le _)
    push_cast
    linarith

theorem q7_pp (x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) :
    q7phi x (1 - x) + q7phi (1 - x) y = q7psi x y ∧ q7psi x (1 - x) + q7psi (1 - x) y = q7phi x y := by
  interval_cases x <;> interval_cases y <;> simp [q7phi, q7psi]

theorem q7_sum_two (f g : ℕ → ℕ → ℤ)
    (hfg : ∀ x y, x ≤ 1 → y ≤ 1 → f x (1 - x) + f (1 - x) y = g x y) (q : ℕ) :
    q7sum f (2 * q) = q7sum g q := by
  induction q with
  | zero => simp [q7sum]
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring]
    unfold q7sum at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      show 2 * q + 1 + 1 = 2 * (q + 1) by ring, q7_tm_even, q7_tm_odd, q7_tm_even,
      ← hfg _ _ (q7_tm_le q) (q7_tm_le (q + 1))]
    ring

theorem q7_phi_abs (x y : ℕ) : |q7phi x y| ≤ 3 := by
  unfold q7phi; split_ifs <;> norm_num

theorem q7_psi_abs (x y : ℕ) : |q7psi x y| ≤ 3 := by
  unfold q7psi; split_ifs <;> norm_num

theorem q7_bound (k : ℕ) : ∀ m, m < 2 ^ k →
    |q7sum q7phi m| ≤ 3 * (k : ℤ) ∧ |q7sum q7psi m| ≤ 3 * (k : ℤ) := by
  induction k with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by simpa using hm
    simp [q7sum]
  | succ k ih =>
    intro m hm
    have h1 : ∀ q, q < 2 ^ k →
        q7sum q7phi (2 * q) = q7sum q7psi q ∧ q7sum q7psi (2 * q) = q7sum q7phi q := fun q _ =>
      ⟨q7_sum_two _ _ (fun x y hx hy => (q7_pp x y hx hy).1) q,
        q7_sum_two _ _ (fun x y hx hy => (q7_pp x y hx hy).2) q⟩
    obtain ⟨q, hq | hq⟩ : ∃ q, m = 2 * q ∨ m = 2 * q + 1 := ⟨m / 2, by omega⟩
    · have hq2 : q < 2 ^ k := by rw [pow_succ] at hm; omega
      obtain ⟨a1, a2⟩ := ih q hq2
      obtain ⟨b1, b2⟩ := h1 q hq2
      subst hq
      rw [b1, b2]
      push_cast
      constructor <;> linarith
    · have hq2 : q < 2 ^ k := by rw [pow_succ] at hm; omega
      obtain ⟨a1, a2⟩ := ih q hq2
      obtain ⟨b1, b2⟩ := h1 q hq2
      subst hq
      unfold q7sum at b1 b2 a1 a2 ⊢
      rw [Finset.sum_range_succ, Finset.sum_range_succ, b1, b2]
      have c1 := q7_phi_abs (tm (2 * q)) (tm (2 * q + 1))
      have c2 := q7_psi_abs (tm (2 * q)) (tm (2 * q + 1))
      push_cast
      constructor
      · exact (abs_add_le _ _).trans (by linarith)
      · exact (abs_add_le _ _).trans (by linarith)

theorem q7_pow (L : ℕ) : (L + 1) ^ 2 ≤ 4 * 2 ^ L := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    rw [pow_succ 2]
    rcases Nat.lt_or_ge L 2 with h | h
    · interval_cases L <;> norm_num
    · nlinarith [ih]

theorem q7_sq (m : ℕ) : (q7sum q7phi m) ^ 2 ≤ 36 * (m : ℤ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [q7sum]
  · have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
    have h2 := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
    have h3 := q7_pow (Nat.log 2 m)
    have hb := (q7_bound _ m h1).1
    have h3' : (((Nat.log 2 m : ℕ) : ℤ) + 1) ^ 2 ≤ 4 * (m : ℤ) := by
      have : (Nat.log 2 m + 1) ^ 2 ≤ 4 * m := le_trans h3 (by omega)
      exact_mod_cast this
    have h4 : (q7sum q7phi m) ^ 2 ≤ (3 * (((Nat.log 2 m).succ : ℕ) : ℤ)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    push_cast at h4
    nlinarith

theorem q7_E (N : ℕ) (hN : 2 ≤ N) : ∃ m ≤ N,
    |5 * (Nat.count (fun i => 1 ≤ i ∧ A285963 i = 0) (N + 1) : ℤ) - 4 * N| ≤ 14 + |q7sum q7phi m| := by
  obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m, m ≤ N ∧ (q7Out m).length ≤ N ∧ N < (q7Out (m + 1)).length := by
    induction N, hN using Nat.le_induction with
    | base =>
      refine ⟨0, by omega, by simp [q7Out], ?_⟩
      have := q7_out_len (0 + 1)
      omega
    | succ N hN ih =>
      obtain ⟨m, h1, h2, h3⟩ := ih
      by_cases h : N + 1 < (q7Out (m + 1)).length
      · exact ⟨m, by omega, by omega, h⟩
      · refine ⟨m + 1, by omega, by omega, ?_⟩
        rw [q7_out_succ (m + 1), List.length_append]
        have := (q7_R_len (tm (m + 1)) (tm (m + 1 + 1))).1
        omega
  refine ⟨m, hm1, ?_⟩
  rw [q7_count N (N + 2) le_rfl]
  obtain ⟨v, hv⟩ := q7_out_pre (m + 1) (N + 2 - (m + 1))
  rw [show m + 1 + (N + 2 - (m + 1)) = N + 2 by omega, q7_out_succ m, List.append_assoc] at hv
  rw [hv, List.take_append, List.take_of_length_le hm2, List.count_append]
  rw [q7_out_succ, List.length_append] at hm3
  have hR := (q7_R_len (tm m) (tm (m + 1))).2
  have hc := List.count_le_length (a := 0) (l := List.take (N - (q7Out m).length)
    (q7R (tm m) (tm (m + 1)) ++ v))
  rw [List.length_take] at hc
  have hb := q7_bal m
  set δ := List.count 0 (List.take (N - (q7Out m).length) (q7R (tm m) (tm (m + 1)) ++ v))
  have hδ : δ ≤ N - (q7Out m).length := le_trans hc (min_le_left _ _)
  have e1 : ((N - (q7Out m).length : ℕ) : ℤ) = (N : ℤ) - (q7Out m).length := by
    push_cast [Nat.cast_sub hm2]; ring
  have hδ' : (δ : ℤ) ≤ (N : ℤ) - (q7Out m).length := by rw [← e1]; exact_mod_cast hδ
  have hd3 : (N : ℤ) - (q7Out m).length ≤ 3 := by
    have : N - (q7Out m).length ≤ 3 := by omega
    rw [← e1]; exact_mod_cast this
  have hδ0 : (0 : ℤ) ≤ δ := by positivity
  push_cast
  rw [abs_le]
  have := abs_le.mp (le_refl |q7sum q7phi m|)
  constructor <;> linarith [neg_abs_le (q7sum q7phi m), le_abs_self (q7sum q7phi m)]

theorem q7_inf : (Set.ofPred (fun i => 1 ≤ i ∧ A285963 i = 0)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  refine ⟨(q7Out b).length + 3, ?_, ?_⟩
  · show 1 ≤ (q7Out b).length + 3 ∧ A285963 ((q7Out b).length + 3) = 0
    refine ⟨by omega, ?_⟩
    rw [q7_A _ ((q7Out b).length + 4) (by omega) (by omega)]
    obtain ⟨v, hv⟩ := q7_out_pre (b + 1) ((q7Out b).length + 4 - (b + 1))
    have hl := q7_out_len b
    rw [show b + 1 + ((q7Out b).length + 4 - (b + 1)) = (q7Out b).length + 4 by omega,
      q7_out_succ b, List.append_assoc] at hv
    rw [hv, List.getD_append_right _ _ _ _ (by omega),
      show (q7Out b).length + 3 - 1 - (q7Out b).length = 2 by omega,
      List.getD_append _ _ _ _ (by have := (q7_R_len (tm b) (tm (b + 1))).1; omega), q7_R_two]
  · have := q7_out_len b
    omega

theorem q7_lim : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds (5 / 4)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_ge (200 / (ε * ε) + 20 / ε)
  refine ⟨K + 4, fun n hn => ?_⟩
  have hinf := q7_inf
  have hP : 1 ≤ a n ∧ A285963 (a n) = 0 := Nat.nth_mem_of_infinite hinf (n - 1)
  have hc : Nat.count (fun i => 1 ≤ i ∧ A285963 i = 0) (a n) = n - 1 :=
    Nat.count_nth_of_infinite hinf (n - 1)
  have hle : n - 1 ≤ a n := (Nat.nth_strictMono hinf).id_le (n - 1)
  obtain ⟨m, hmN, hE⟩ := q7_E (a n - 1) (by omega)
  rw [show a n - 1 + 1 = a n by omega, hc] at hE
  have hsq := q7_sq m
  have h1 : |4 * (a n : ℤ) - 5 * n| ≤ 15 + |q7sum q7phi m| := by
    push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub hP.1] at hE
    rw [abs_le] at hE ⊢
    constructor <;> linarith
  have h2 : |q7sum q7phi m| ^ 2 ≤ 36 * (a n : ℤ) := by
    rw [sq_abs]
    have : (m : ℤ) ≤ a n := by exact_mod_cast (show m ≤ a n by omega)
    linarith
  set x : ℤ := |q7sum q7phi m| with hx
  have hx0 : (0 : ℤ) ≤ x := abs_nonneg _
  have r1 : |4 * (a n : ℝ) - 5 * n| ≤ 15 + (x : ℝ) := by exact_mod_cast h1
  have r2 : (x : ℝ) ^ 2 ≤ 36 * (a n : ℝ) := by exact_mod_cast h2
  have r0 : (0 : ℝ) ≤ x := by exact_mod_cast hx0
  have hn4 : (K : ℝ) + 4 ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hn1 : 200 ≤ ε * ε * n := by
    have h3 : 200 / (ε * ε) ≤ n := by
      have : (0 : ℝ) ≤ 20 / ε := by positivity
      linarith
    rw [div_le_iff₀ (by positivity)] at h3
    linarith
  have hn2 : 20 ≤ ε * n := by
    have h3 : 20 / ε ≤ n := by
      have : (0 : ℝ) ≤ 200 / (ε * ε) := by positivity
      linarith
    rw [div_le_iff₀ hε] at h3
    linarith
  have hp0 : (0 : ℝ) ≤ a n := Nat.cast_nonneg _
  have r3 : (x : ℝ) ≤ (a n : ℝ) / 2 + 18 := by
    nlinarith [sq_nonneg ((a n : ℝ) / 2 - 18)]
  have r4 : (a n : ℝ) ≤ 11 * n := by
    have := (abs_le.mp r1).2
    nlinarith
  have r5 : (x : ℝ) < 2 * ε * n := by
    by_contra hcon
    push Not at hcon
    have : (2 * ε * n) ^ 2 ≤ (x : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hcon 2
    nlinarith
  rw [Real.dist_eq]
  have e : (a n : ℝ) / n - 5 / 4 = (4 * (a n : ℝ) - 5 * n) / (4 * n) := by
    field_simp
  rw [e, abs_div, abs_of_pos (show (0 : ℝ) < 4 * n by positivity),
    div_lt_iff₀ (show (0 : ℝ) < 4 * n by positivity)]
  linarith

end A285964Corrected

open OMA.S_oeis_a285964 A285964Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a285964.main := by
  exact q7_lim
