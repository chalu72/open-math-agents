import OMAStatements.S_oeis_a288934

import Mathlib

/-!
# OEIS A288934: a(n)/n -> 3/2, and -2/3 < 3/2 - a(n)/n < 1/2 for n >= 2

The word is the limit of T_0 = 10, T_(k+1) = T_k T_k 1; h(u) = 3 * ones(u) - 2 * length(u) satisfies
-1 - k <= h(u) <= 1 on the prefixes of T_k (doubling induction), a logarithmic bound.
-/

namespace A288934Corrected
open OMA.S_oeis_a288934

def p38T : ℕ → List ℕ
  | 0 => [1, 0]
  | k + 1 => p38T k ++ (p38T k ++ [1])

def p38R : ℕ → List ℕ
  | 0 => []
  | k + 1 => p38T k ++ p38R k

theorem p38_T_hd (k : ℕ) : ∃ t, p38T k = 1 :: t := by
  induction k with
  | zero => exact ⟨[0], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ (p38T k ++ [1]), ?_⟩
    have e : p38T k ++ (p38T k ++ [1]) = (1 :: t) ++ (p38T k ++ [1]) :=
      congrArg (fun u => u ++ (p38T k ++ [1])) ht
    exact e

theorem p38_s11 (r : List ℕ) : step (1 :: 1 :: r) = 1 :: step (1 :: r) := rfl

theorem p38_step_T : ∀ (k : ℕ) (r : List ℕ),
    step (p38T k ++ 1 :: r) = p38T (k + 1) ++ step (1 :: r) := by
  intro k
  induction k with
  | zero =>
    intro r
    rfl
  | succ k ih =>
    intro r
    obtain ⟨t, ht⟩ := p38_T_hd k
    have e1 : p38T (k + 1) ++ 1 :: r = p38T k ++ (p38T k ++ 1 :: 1 :: r) := by
      show (p38T k ++ (p38T k ++ [1])) ++ 1 :: r = _
      simp
    have e2 : p38T k ++ 1 :: 1 :: r = 1 :: (t ++ 1 :: 1 :: r) :=
      congrArg (fun u => u ++ 1 :: 1 :: r) ht
    rw [e1, e2, ih, ← e2, ih, p38_s11]
    show p38T (k + 1) ++ (p38T (k + 1) ++ 1 :: step (1 :: r)) =
      (p38T (k + 1) ++ (p38T (k + 1) ++ [1])) ++ step (1 :: r)
    simp

theorem p38_step_R : ∀ k : ℕ,
    step (p38R (k + 1) ++ [0, 0]) = p38R (k + 1 + 1) ++ [0, 0] := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨t, ht⟩ := p38_T_hd k
    have e : p38R (k + 1 + 1) ++ [0, 0] = p38T (k + 1) ++ 1 :: (t ++ (p38R k ++ [0, 0])) := by
      show (p38T (k + 1) ++ (p38T k ++ p38R k)) ++ [0, 0] = _
      simp [ht]
    have e' : 1 :: (t ++ (p38R k ++ [0, 0])) = p38R (k + 1) ++ [0, 0] := by
      show _ = (p38T k ++ p38R k) ++ [0, 0]
      simp [ht]
    rw [e, p38_step_T, e', ih]
    show p38T (k + 1 + 1) ++ (p38R (k + 1 + 1) ++ [0, 0]) =
      (p38T (k + 1 + 1) ++ p38R (k + 1 + 1)) ++ [0, 0]
    exact (List.append_assoc _ _ _).symm

theorem p38_iter (k : ℕ) : iter (k + 1) = p38R (k + 1) ++ [0, 0] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show step (iter (k + 1)) = _
    rw [ih, p38_step_R]

theorem p38_pow (j : ℕ) : j + 1 ≤ 2 ^ j ∧ 2 * j ≤ 2 ^ j := by
  induction j with
  | zero => exact ⟨by norm_num, by norm_num⟩
  | succ j ih =>
    obtain ⟨i1, i2⟩ := ih
    rw [pow_succ]
    constructor <;> omega

theorem p38_sq3 (j : ℕ) : (j + 3) * (j + 3) ≤ 2 * 2 ^ (j + 3) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have e : 2 ^ (j + 1 + 3) = 2 * 2 ^ (j + 3) := by ring
    rw [e]
    nlinarith [ih, Nat.zero_le (j * j), Nat.zero_le j]

theorem p38_sq (j : ℕ) : j * j ≤ 2 * 2 ^ j := by
  rcases j with _ | _ | _ | j
  · norm_num
  · norm_num
  · norm_num
  · exact p38_sq3 j

theorem p38_T_len (k : ℕ) : (p38T k).length + 1 = 3 * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (p38T k ++ (p38T k ++ [1])).length + 1 = 3 * 2 ^ (k + 1)
    rw [List.length_append, List.length_append, List.length_singleton, pow_succ]
    omega

theorem p38_T_pre (k d : ℕ) : p38T k <+: p38T (k + d) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans ⟨p38T (k + d) ++ [1], rfl⟩

theorem p38_getD_prefix (i : ℕ) (l1 l2 : List ℕ) (hp : l1 <+: l2) (hi : i < l1.length) :
    l1.getD i 0 = l2.getD i 0 := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.getD_append _ _ _ _ hi]

theorem p38_W_eq (i k : ℕ) (h : i < (p38T k).length) : W i = (p38T k).getD i 0 := by
  have hlen : i < (p38T i).length := by
    have h1 := p38_T_len i
    have h2 := (p38_pow i).1
    omega
  have hW : W i = (p38T i).getD i 0 := by
    show (iter (i + 1)).getD i 0 = _
    rw [p38_iter]
    show ((p38T i ++ p38R i) ++ [0, 0]).getD i 0 = _
    rw [List.append_assoc, List.getD_append _ _ _ _ hlen]
  rw [hW]
  rcases le_total i k with hk | hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact p38_getD_prefix _ _ _ (p38_T_pre _ _) hlen
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have h3 := p38_getD_prefix i _ _ (p38_T_pre k d) h
    rw [← hd] at h3
    exact h3.symm

def p38C (q : ℕ) : ℕ := Nat.count (fun i => W i = 1) q

def p38o : List ℕ → ℕ
  | [] => 0
  | x :: t => (if x = 1 then 1 else 0) + p38o t

theorem p38_C_succ (q : ℕ) : p38C (q + 1) = p38C q + if W q = 1 then 1 else 0 := by
  unfold p38C
  rw [Nat.count_succ]

theorem p38_C_add (l : List ℕ) : ∀ q : ℕ, (∀ j, j < l.length → W (q + j) = l.getD j 0) →
    p38C (q + l.length) = p38C q + p38o l := by
  induction l with
  | nil =>
    intro q _
    rfl
  | cons x t ih =>
    intro q h
    have h0 : W q = x := h 0 (Nat.succ_pos _)
    have ht : ∀ j, j < t.length → W (q + 1 + j) = t.getD j 0 := by
      intro j hj
      have h2 := h (j + 1) (Nat.succ_lt_succ hj)
      rw [List.getD_cons_succ] at h2
      rw [← h2]
      congr 1
      omega
    have e : q + (x :: t).length = q + 1 + t.length := by
      rw [List.length_cons]
      omega
    rw [e, ih (q + 1) ht, p38_C_succ, h0]
    exact Nat.add_assoc _ _ _

theorem p38_C_take (m k : ℕ) (h : m ≤ (p38T k).length) :
    p38C m = p38o ((p38T k).take m) := by
  have hl : ((p38T k).take m).length = m := by
    rw [List.length_take]
    omega
  have h1 := p38_C_add ((p38T k).take m) 0 (by
    intro j hj
    rw [Nat.zero_add, p38_getD_prefix j _ _ (List.take_prefix m (p38T k)) hj]
    exact p38_W_eq j k (by omega))
  have c0 : p38C 0 = 0 := Nat.count_zero _
  rw [hl, Nat.zero_add, c0, Nat.zero_add] at h1
  exact h1

theorem p38_a_of (p : ℕ) (h : W p = 1) : a (p38C p + 1) = p + 1 := by
  unfold a p38C
  rw [Nat.add_sub_cancel, Nat.nth_count (p := fun i => W i = 1) h]

def p38h (l : List ℕ) : ℤ := 3 * (p38o l : ℤ) - 2 * (l.length : ℤ)

theorem p38_o_app (l1 l2 : List ℕ) : p38o (l1 ++ l2) = p38o l1 + p38o l2 := by
  induction l1 with
  | nil => exact (Nat.zero_add _).symm
  | cons x t ih =>
    show (if x = 1 then 1 else 0) + p38o (t ++ l2) = (if x = 1 then 1 else 0) + p38o t + p38o l2
    rw [ih, Nat.add_assoc]

theorem p38_h_app (l1 l2 : List ℕ) : p38h (l1 ++ l2) = p38h l1 + p38h l2 := by
  unfold p38h
  rw [p38_o_app, List.length_append]
  push_cast
  ring

theorem p38_h_nil : p38h [] = 0 := by decide

theorem p38_h_1 : p38h [1] = 1 := by decide

theorem p38_h_T (k : ℕ) : p38h (p38T k) = -1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    show p38h (p38T k ++ (p38T k ++ [1])) = -1
    rw [p38_h_app, p38_h_app, ih, p38_h_1]
    norm_num

theorem p38_take_app (l1 l2 : List ℕ) : ∀ n : ℕ,
    (l1 ++ l2).take n = l1.take n ++ l2.take (n - l1.length) := by
  induction l1 with
  | nil =>
    intro n
    simp
  | cons x t ih =>
    intro n
    rcases n with _ | n
    · simp
    · simp [ih]

theorem p38_h_split (l1 l2 : List ℕ) (n : ℕ) :
    (p38h ((l1 ++ l2).take n) = p38h (l1.take n)) ∨
    (l1.length ≤ n ∧
      p38h ((l1 ++ l2).take n) = p38h l1 + p38h (l2.take (n - l1.length))) := by
  rw [p38_take_app, p38_h_app]
  rcases le_total n l1.length with h | h
  · left
    rw [Nat.sub_eq_zero_of_le h, List.take_zero, p38_h_nil, add_zero]
  · right
    exact ⟨h, by rw [List.take_of_length_le h]⟩

theorem p38_h_take1 (m : ℕ) :
    0 ≤ p38h (([1] : List ℕ).take m) ∧ p38h (([1] : List ℕ).take m) ≤ 1 := by
  rcases m with _ | m
  · decide
  · rw [List.take_succ_cons, List.take_nil]
    decide

theorem p38_inv (k : ℕ) : ∀ n : ℕ,
    -1 - (k : ℤ) ≤ p38h ((p38T k).take n) ∧ p38h ((p38T k).take n) ≤ 1 := by
  induction k with
  | zero =>
    intro n
    show -1 - ((0 : ℕ) : ℤ) ≤ p38h (([1, 0] : List ℕ).take n) ∧
      p38h (([1, 0] : List ℕ).take n) ≤ 1
    rcases n with _ | _ | n
    · decide
    · decide
    · rw [List.take_succ_cons, List.take_succ_cons, List.take_nil]
      decide
  | succ k ih =>
    intro n
    show -1 - ((k + 1 : ℕ) : ℤ) ≤ p38h ((p38T k ++ (p38T k ++ [1])).take n) ∧
      p38h ((p38T k ++ (p38T k ++ [1])).take n) ≤ 1
    rcases p38_h_split (p38T k) (p38T k ++ [1]) n with e | ⟨_, e⟩
    · obtain ⟨i1, i2⟩ := ih n
      rw [e]
      constructor <;> omega
    · rcases p38_h_split (p38T k) [1] (n - (p38T k).length) with e2 | ⟨_, e2⟩
      · obtain ⟨i1, i2⟩ := ih (n - (p38T k).length)
        rw [e, e2, p38_h_T]
        constructor <;> omega
      · obtain ⟨i1, i2⟩ := p38_h_take1 (n - (p38T k).length - (p38T k).length)
        rw [e, e2, p38_h_T]
        constructor <;> omega

theorem p38_pos (m j : ℕ) (h : m ≤ (p38T j).length) :
    -1 - (j : ℤ) ≤ 3 * (p38C m : ℤ) - 2 * (m : ℤ) ∧
    3 * (p38C m : ℤ) - 2 * (m : ℤ) ≤ 1 := by
  have hi := p38_inv j m
  unfold p38h at hi
  rw [← p38_C_take m j h, List.length_take, Nat.min_eq_left h] at hi
  exact hi

theorem p38_surj (n : ℕ) (hn : 1 ≤ n) : ∃ p, W p = 1 ∧ p38C p + 1 = n := by
  have hex : ∃ m, n ≤ p38C m := by
    refine ⟨(p38T n).length, ?_⟩
    obtain ⟨b1, _⟩ := p38_pos (p38T n).length n (Nat.le_refl _)
    have h1 := p38_T_len n
    have h2 := (p38_pow n).1
    omega
  have hm := Nat.find_spec hex
  have c0 : p38C 0 = 0 := Nat.count_zero _
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, c0] at hm
    omega
  obtain ⟨p, hp⟩ : ∃ p, Nat.find hex = p + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hlt : ¬ n ≤ p38C p := Nat.find_min hex (by omega : p < Nat.find hex)
  rw [hp] at hm
  have hsucc := p38_C_succ p
  by_cases hw : W p = 1
  · rw [if_pos hw] at hsucc
    exact ⟨p, hw, by omega⟩
  · rw [if_neg hw] at hsucc
    omega

theorem p38_key (n : ℕ) (hn : 1 ≤ n) : ∃ j : ℕ, 2 * a n ≤ 3 * n + 1 + j ∧
    3 * n ≤ 2 * a n + 1 ∧ 3 * (j + 1) < 4 * n ∧ (j + 1) * (j + 1) ≤ 7 * n := by
  obtain ⟨p, hw, hc⟩ := p38_surj n hn
  have ha : a n = p + 1 := by
    rw [← hc]
    exact p38_a_of p hw
  have hsucc := p38_C_succ p
  rw [if_pos hw, hc] at hsucc
  have hex : ∃ j, p + 1 ≤ (p38T j).length := by
    refine ⟨p + 1, ?_⟩
    have h1 := p38_T_len (p + 1)
    have h2 := (p38_pow (p + 1)).1
    omega
  obtain ⟨j, hj, hmin⟩ : ∃ j, p + 1 ≤ (p38T j).length ∧
      ∀ j', j' < j → ¬ p + 1 ≤ (p38T j').length :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j' h => Nat.find_min hex h⟩
  obtain ⟨b1, b2⟩ := p38_pos (p + 1) j hj
  rw [hsucc] at b1 b2
  rw [ha]
  rcases j with _ | j'
  · refine ⟨0, by omega, by omega, by omega, by omega⟩
  · have hm := hmin j' (Nat.lt_succ_self j')
    have h1 := p38_T_len j'
    have h2 := (p38_pow (j' + 1)).2
    have h3 := p38_sq (j' + 1)
    rw [pow_succ] at h2 h3
    have s1 : 3 * 2 ^ j' ≤ p + 1 := by omega
    have s2 : j' + 1 ≤ 2 ^ j' := by omega
    have s3 : 5 * j' + 4 ≤ 3 * n := by omega
    have g3 : 3 * (j' + 1 + 1) < 4 * n := by
      rcases Nat.eq_zero_or_pos j' with h0 | h0
      · subst h0
        omega
      · omega
    have e : (j' + 1 + 1) * (j' + 1 + 1) = (j' + 1) * (j' + 1) + 2 * j' + 3 := by ring
    refine ⟨j' + 1, by omega, by omega, g3, ?_⟩
    rw [e]
    generalize (j' + 1) * (j' + 1) = q at h3 ⊢
    omega

end A288934Corrected

open OMA.S_oeis_a288934 A288934Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a288934.main := by
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (7 / (4 * (ε * ε)))
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨j, k1, k2, _, k4⟩ := p38_key n (by omega)
    have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have c1 : (2 : ℝ) * (a n : ℝ) ≤ 3 * (n : ℝ) + 1 + (j : ℝ) := by exact_mod_cast k1
    have c2 : (3 : ℝ) * (n : ℝ) ≤ 2 * (a n : ℝ) + 1 := by exact_mod_cast k2
    have c4 : ((j : ℝ) + 1) * ((j : ℝ) + 1) ≤ 7 * (n : ℝ) := by exact_mod_cast k4
    have hNn : (N : ℝ) < n := by exact_mod_cast (by omega : N < n)
    have he : (0 : ℝ) < 4 * (ε * ε) := by positivity
    rw [div_lt_iff₀ he] at hN
    have h7 : 7 < (n : ℝ) * (4 * (ε * ε)) := lt_trans hN (mul_lt_mul_of_pos_right hNn he)
    have h7n := mul_lt_mul_of_pos_right h7 hpos
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hJ : (j : ℝ) + 1 < 2 * ε * n := by
      by_contra hh
      have hh' : 2 * ε * (n : ℝ) ≤ (j : ℝ) + 1 := not_lt.mp hh
      have hsq := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 2 * ε * n) hh'
      nlinarith [hsq, c4, h7n]
    rw [Real.dist_eq, abs_lt]
    constructor
    · have h := (lt_div_iff₀ hpos).mpr
        (by nlinarith [hJ, c2] : (3 / 2 - ε) * (n : ℝ) < (a n : ℝ))
      linarith
    · have h := (div_lt_iff₀ hpos).mpr
        (by nlinarith [hJ, c1] : (a n : ℝ) < (3 / 2 + ε) * (n : ℝ))
      linarith
  · intro n hn
    obtain ⟨j, k1, k2, k3, _⟩ := p38_key n (by omega)
    have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have c1 : (2 : ℝ) * (a n : ℝ) ≤ 3 * (n : ℝ) + 1 + (j : ℝ) := by exact_mod_cast k1
    have c2 : (3 : ℝ) * (n : ℝ) ≤ 2 * (a n : ℝ) + 1 := by exact_mod_cast k2
    have c3 : (3 : ℝ) * ((j : ℝ) + 1) < 4 * (n : ℝ) := by exact_mod_cast k3
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have u1 : (a n : ℝ) / n < 13 / 6 := by
      rw [div_lt_iff₀ hpos]
      linarith
    have u2 : 1 < (a n : ℝ) / n := by
      rw [lt_div_iff₀ hpos]
      linarith
    constructor
    · linarith
    · linarith

