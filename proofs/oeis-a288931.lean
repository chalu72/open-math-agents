import OMAStatements.S_oeis_a288931

import Mathlib

/-!
# OEIS A288931: a(n)/n -> 3/2, and -1/2 < 3/2 - a(n)/n < 3/2 for n >= 3

Blocks X_0 = 100, X_1 = 100110, X_(j+2) = X_(j+1) 1 X_j 11; h(u) = 2 * length(u) - 3 * ones(u) is 3 on every block and
between -1 and 2 * floor(j/2) + 3 on every prefix of X_j, so |2 a(n) - 3n| <= J with J^2 <= 16 n.
-/

namespace A288931Corrected
open OMA.S_oeis_a288931

def p40X : ℕ → List ℕ
  | 0 => [1, 0, 0]
  | 1 => [1, 0, 0, 1, 1, 0]
  | j + 2 => p40X (j + 1) ++ ([1] ++ (p40X j ++ [1, 1]))

theorem p40_X2 (j : ℕ) :
    p40X (j + 2) = p40X (j + 1) ++ ([1] ++ (p40X j ++ [1, 1])) := rfl

theorem p40_X_hd : ∀ j : ℕ, ∃ t, p40X j = 1 :: t
  | 0 => ⟨[0, 0], rfl⟩
  | 1 => ⟨[0, 0, 1, 1, 0], rfl⟩
  | j + 2 => by
    obtain ⟨t, ht⟩ := p40_X_hd (j + 1)
    refine ⟨t ++ ([1] ++ (p40X j ++ [1, 1])), ?_⟩
    rw [p40_X2, ht]
    rfl

theorem p40_s11 (r : List ℕ) : step (1 :: 1 :: r) = 1 :: step (1 :: r) := rfl

theorem p40_step1 (r : List ℕ) : ∃ r', step (1 :: r) = 1 :: r' := by
  rcases r with _ | ⟨x, l⟩
  · exact ⟨[], rfl⟩
  · rcases x with _ | x
    · exact ⟨0 :: 0 :: 1 :: 1 :: step l, rfl⟩
    · exact ⟨step ((x + 1) :: l), rfl⟩

theorem p40_step_X : ∀ (j : ℕ) (r : List ℕ),
    step (p40X j ++ 1 :: r) = p40X (j + 1) ++ step (1 :: r)
  | 0, r => rfl
  | 1, r => rfl
  | j + 2, r => by
    obtain ⟨t, ht⟩ := p40_X_hd j
    have e1 : p40X (j + 2) ++ 1 :: r =
        p40X (j + 1) ++ 1 :: (p40X j ++ 1 :: 1 :: 1 :: r) := by
      rw [p40_X2]
      simp
    have e2 : p40X j ++ 1 :: 1 :: 1 :: r = 1 :: (t ++ 1 :: 1 :: 1 :: r) := by
      rw [ht]
      rfl
    rw [e1, p40_step_X (j + 1), e2, p40_s11, ← e2, p40_step_X j, p40_s11, p40_s11]
    show _ = (p40X (j + 2) ++ ([1] ++ (p40X (j + 1) ++ [1, 1]))) ++ step (1 :: r)
    simp

theorem p40_iter_X (k : ℕ) : ∃ r, iter (k + 2) = p40X k ++ 1 :: 1 :: r := by
  induction k with
  | zero => exact ⟨[1, 0, 0, 0], rfl⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨r', hr'⟩ := p40_step1 r
    refine ⟨r', ?_⟩
    show step (iter (k + 2)) = _
    rw [hr, p40_step_X, p40_s11, hr']

theorem p40_len2 (j : ℕ) :
    (p40X (j + 2)).length = (p40X (j + 1)).length + (p40X j).length + 3 := by
  rw [p40_X2]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem p40_len_bd : ∀ j : ℕ, 4 * j + 2 ≤ (p40X j).length ∧
    3 * j + 3 ≤ (p40X j).length ∧ j * j ≤ (p40X j).length + 3
  | 0 => by decide
  | 1 => by decide
  | j + 2 => by
    obtain ⟨a1, a2, a3⟩ := p40_len_bd j
    obtain ⟨b1, b2, _⟩ := p40_len_bd (j + 1)
    have e : (j + 2) * (j + 2) = j * j + 4 * j + 4 := by ring
    rw [p40_len2, e]
    generalize j * j = q at a3 ⊢
    refine ⟨by omega, by omega, by omega⟩

theorem p40_pre1 : ∀ k : ℕ, p40X k <+: p40X (k + 1)
  | 0 => ⟨[1, 1, 0], rfl⟩
  | k + 1 => ⟨[1] ++ (p40X k ++ [1, 1]), rfl⟩

theorem p40_pre (k d : ℕ) : p40X k <+: p40X (k + d) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (p40_pre1 (k + d))

theorem p40_getD_prefix (i : ℕ) (l1 l2 : List ℕ) (hp : l1 <+: l2) (hi : i < l1.length) :
    l1.getD i 0 = l2.getD i 0 := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.getD_append _ _ _ _ hi]

theorem p40_W0 (i : ℕ) : ∃ k, i < (p40X k).length ∧ W i = (p40X k).getD i 0 := by
  rcases i with _ | i
  · exact ⟨0, by decide, rfl⟩
  · obtain ⟨r, hr⟩ := p40_iter_X i
    have hlen : i + 1 < (p40X i).length := by
      have h1 := (p40_len_bd i).1
      omega
    refine ⟨i, hlen, ?_⟩
    show (iter (i + 2)).getD (i + 1) 0 = _
    rw [hr, List.getD_append _ _ _ _ hlen]

theorem p40_W_eq (i k : ℕ) (h : i < (p40X k).length) : W i = (p40X k).getD i 0 := by
  obtain ⟨k0, hlen, hW⟩ := p40_W0 i
  rw [hW]
  rcases le_total k0 k with hk | hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact p40_getD_prefix _ _ _ (p40_pre _ _) hlen
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact (p40_getD_prefix i _ _ (p40_pre k d) h).symm

def p40C (q : ℕ) : ℕ := Nat.count (fun i => W i = 1) q

def p40o : List ℕ → ℕ
  | [] => 0
  | x :: t => (if x = 1 then 1 else 0) + p40o t

theorem p40_C_succ (q : ℕ) : p40C (q + 1) = p40C q + if W q = 1 then 1 else 0 := by
  unfold p40C
  rw [Nat.count_succ]

theorem p40_C_add (l : List ℕ) : ∀ q : ℕ, (∀ j, j < l.length → W (q + j) = l.getD j 0) →
    p40C (q + l.length) = p40C q + p40o l := by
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
    rw [e, ih (q + 1) ht, p40_C_succ, h0]
    exact Nat.add_assoc _ _ _

theorem p40_C_take (m k : ℕ) (h : m ≤ (p40X k).length) :
    p40C m = p40o ((p40X k).take m) := by
  have hl : ((p40X k).take m).length = m := by
    rw [List.length_take]
    omega
  have h1 := p40_C_add ((p40X k).take m) 0 (by
    intro j hj
    rw [Nat.zero_add, p40_getD_prefix j _ _ (List.take_prefix m (p40X k)) hj]
    exact p40_W_eq j k (by omega))
  have c0 : p40C 0 = 0 := Nat.count_zero _
  rw [hl, Nat.zero_add, c0, Nat.zero_add] at h1
  exact h1

theorem p40_a_of (p : ℕ) (h : W p = 1) : a (p40C p + 1) = p + 1 := by
  unfold a p40C
  rw [Nat.add_sub_cancel, Nat.nth_count (p := fun i => W i = 1) h]

def p40h (l : List ℕ) : ℤ := 2 * (l.length : ℤ) - 3 * (p40o l : ℤ)

theorem p40_z_app (l1 l2 : List ℕ) : p40o (l1 ++ l2) = p40o l1 + p40o l2 := by
  induction l1 with
  | nil => exact (Nat.zero_add _).symm
  | cons x t ih =>
    show (if x = 1 then 1 else 0) + p40o (t ++ l2) = (if x = 1 then 1 else 0) + p40o t + p40o l2
    rw [ih, Nat.add_assoc]

theorem p40_h_app (l1 l2 : List ℕ) : p40h (l1 ++ l2) = p40h l1 + p40h l2 := by
  unfold p40h
  rw [p40_z_app, List.length_append]
  push_cast
  ring

theorem p40_h_nil : p40h [] = 0 := by decide

theorem p40_h_1 : p40h [1] = -1 := by decide

theorem p40_h_11 : p40h [1, 1] = -2 := by decide

theorem p40_h_X : ∀ j : ℕ, p40h (p40X j) = 3
  | 0 => by decide
  | 1 => by decide
  | j + 2 => by
    rw [p40_X2, p40_h_app, p40_h_app, p40_h_app, p40_h_X (j + 1), p40_h_X j, p40_h_1,
      p40_h_11]
    norm_num

theorem p40_take_app (l1 l2 : List ℕ) : ∀ n : ℕ,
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

theorem p40_h_split (l1 l2 : List ℕ) (n : ℕ) :
    (p40h ((l1 ++ l2).take n) = p40h (l1.take n)) ∨
    (l1.length ≤ n ∧
      p40h ((l1 ++ l2).take n) = p40h l1 + p40h (l2.take (n - l1.length))) := by
  rw [p40_take_app, p40_h_app]
  rcases le_total n l1.length with h | h
  · left
    rw [Nat.sub_eq_zero_of_le h, List.take_zero, p40_h_nil, add_zero]
  · right
    exact ⟨h, by rw [List.take_of_length_le h]⟩

theorem p40_h_take1 (m : ℕ) :
    -1 ≤ p40h (([1] : List ℕ).take m) ∧ p40h (([1] : List ℕ).take m) ≤ 0 := by
  rcases m with _ | m
  · decide
  · rw [List.take_succ_cons, List.take_nil]
    decide

theorem p40_h_take11 (m : ℕ) :
    -2 ≤ p40h (([1, 1] : List ℕ).take m) ∧ p40h (([1, 1] : List ℕ).take m) ≤ 0 := by
  rcases m with _ | _ | m
  · decide
  · decide
  · rw [List.take_succ_cons, List.take_succ_cons, List.take_nil]
    decide

theorem p40_inv0 (n : ℕ) :
    -1 ≤ p40h ((p40X 0).take n) ∧ p40h ((p40X 0).take n) ≤ 3 := by
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> decide
  · have e : (p40X 0).take n = p40X 0 := List.take_of_length_le h
    rw [e]
    decide

theorem p40_inv1 (n : ℕ) :
    -1 ≤ p40h ((p40X 1).take n) ∧ p40h ((p40X 1).take n) ≤ 3 := by
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> decide
  · have e : (p40X 1).take n = p40X 1 := List.take_of_length_le h
    rw [e]
    decide

theorem p40_inv : ∀ (j n : ℕ), -1 ≤ p40h ((p40X j).take n) ∧
    p40h ((p40X j).take n) ≤ 2 * ((j / 2 : ℕ) : ℤ) + 3
  | 0, n => by
    obtain ⟨i1, i2⟩ := p40_inv0 n
    exact ⟨i1, by omega⟩
  | 1, n => by
    obtain ⟨i1, i2⟩ := p40_inv1 n
    exact ⟨i1, by omega⟩
  | j + 2, n => by
    have hX1 := p40_h_X (j + 1)
    have hX0 := p40_h_X j
    rw [p40_X2]
    rcases p40_h_split (p40X (j + 1)) ([1] ++ (p40X j ++ [1, 1])) n with e | ⟨_, e⟩
    · obtain ⟨i1, i2⟩ := p40_inv (j + 1) n
      rw [e]
      constructor <;> omega
    · rcases p40_h_split [1] (p40X j ++ [1, 1]) (n - (p40X (j + 1)).length) with
        e2 | ⟨_, e2⟩
      · obtain ⟨i1, i2⟩ := p40_h_take1 (n - (p40X (j + 1)).length)
        rw [e, e2, hX1]
        constructor <;> omega
      · rcases p40_h_split (p40X j) [1, 1]
          (n - (p40X (j + 1)).length - ([1] : List ℕ).length) with e3 | ⟨_, e3⟩
        · obtain ⟨i1, i2⟩ :=
            p40_inv j (n - (p40X (j + 1)).length - ([1] : List ℕ).length)
          rw [e, e2, e3, hX1, p40_h_1]
          constructor <;> omega
        · obtain ⟨i1, i2⟩ := p40_h_take11
            (n - (p40X (j + 1)).length - ([1] : List ℕ).length - (p40X j).length)
          rw [e, e2, e3, hX1, hX0, p40_h_1]
          constructor <;> omega

theorem p40_pos (m j : ℕ) (h : m ≤ (p40X j).length) :
    -1 ≤ 2 * (m : ℤ) - 3 * (p40C m : ℤ) ∧
    2 * (m : ℤ) - 3 * (p40C m : ℤ) ≤ 2 * ((j / 2 : ℕ) : ℤ) + 3 := by
  have hi := p40_inv j m
  unfold p40h at hi
  rw [← p40_C_take m j h, List.length_take, Nat.min_eq_left h] at hi
  exact hi

theorem p40_surj (n : ℕ) (hn : 1 ≤ n) : ∃ p, W p = 1 ∧ p40C p + 1 = n := by
  have hex : ∃ m, n ≤ p40C m := by
    refine ⟨(p40X n).length, ?_⟩
    obtain ⟨_, b1⟩ := p40_pos (p40X n).length n (Nat.le_refl _)
    have h1 := (p40_len_bd n).1
    omega
  have hm := Nat.find_spec hex
  have c0 : p40C 0 = 0 := Nat.count_zero _
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, c0] at hm
    omega
  obtain ⟨p, hp⟩ : ∃ p, Nat.find hex = p + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hlt : ¬ n ≤ p40C p := Nat.find_min hex (by omega : p < Nat.find hex)
  rw [hp] at hm
  have hsucc := p40_C_succ p
  by_cases hw : W p = 1
  · rw [if_pos hw] at hsucc
    exact ⟨p, hw, by omega⟩
  · rw [if_neg hw] at hsucc
    omega

theorem p40_small (p : ℕ) (hp : p < 12) : (p = 3 ∧ p40C p = 1) ∨ p ≤ 2 * p40C p := by
  have h2 : (p40X 2).length = 12 := rfl
  have e := p40_C_take p 2 (by omega)
  rw [e]
  interval_cases p <;> decide

theorem p40_key (n : ℕ) (hn : 1 ≤ n) : ∃ J : ℕ, 3 * n ≤ 2 * a n + J ∧ 2 * a n ≤ 3 * n + J ∧
    J * J ≤ 16 * n ∧ (3 ≤ n → a n < 2 * n) := by
  obtain ⟨p, hw, hc⟩ := p40_surj n hn
  have ha : a n = p + 1 := by
    rw [← hc]
    exact p40_a_of p hw
  have hsucc := p40_C_succ p
  rw [if_pos hw, hc] at hsucc
  have hex : ∃ j, p + 1 ≤ (p40X j).length := by
    refine ⟨p, ?_⟩
    have h1 := (p40_len_bd p).1
    omega
  obtain ⟨j, hj, hmin⟩ : ∃ j, p + 1 ≤ (p40X j).length ∧
      ∀ j', j' < j → ¬ p + 1 ≤ (p40X j').length :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j' h => Nat.find_min hex h⟩
  obtain ⟨b1, _⟩ := p40_pos (p + 1) j hj
  obtain ⟨_, c2⟩ := p40_pos p j (by omega)
  rw [hsucc] at b1
  rw [ha]
  by_cases hj3 : j < 3
  · have hp : p < 12 := by
      have h0 : (p40X 0).length = 3 := rfl
      have h1 : (p40X 1).length = 6 := rfl
      have h2 : (p40X 2).length = 12 := rfl
      interval_cases j <;> omega
    rcases p40_small p hp with ⟨s1, s2⟩ | s
    · exact ⟨4, by omega, by omega, by omega, fun h3 => by omega⟩
    · exact ⟨4, by omega, by omega, by omega, fun h3 => by omega⟩
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 3 := ⟨j - 3, by omega⟩
    have hm := hmin (j' + 2) (by omega)
    obtain ⟨l1, l2, l3⟩ := p40_len_bd (j' + 2)
    have e : (j' + 6) * (j' + 6) = (j' + 2) * (j' + 2) + 8 * j' + 32 := by ring
    refine ⟨j' + 6, by omega, by omega, ?_, fun h3 => by omega⟩
    rw [e]
    generalize (j' + 2) * (j' + 2) = q at l3 ⊢
    omega

end A288931Corrected

open OMA.S_oeis_a288931 A288931Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a288931.main := by
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (16 / (ε * ε))
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨J, k1, k2, k3, _⟩ := p40_key n (by omega)
    have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have c1 : (3 : ℝ) * (n : ℝ) ≤ 2 * (a n : ℝ) + (J : ℝ) := by exact_mod_cast k1
    have c2 : (2 : ℝ) * (a n : ℝ) ≤ 3 * (n : ℝ) + (J : ℝ) := by exact_mod_cast k2
    have c3 : (J : ℝ) * (J : ℝ) ≤ 16 * (n : ℝ) := by exact_mod_cast k3
    have hNn : (N : ℝ) < n := by exact_mod_cast (by omega : N < n)
    have he : (0 : ℝ) < ε * ε := by positivity
    rw [div_lt_iff₀ he] at hN
    have h16 : 16 < (n : ℝ) * (ε * ε) := lt_trans hN (mul_lt_mul_of_pos_right hNn he)
    have h16n := mul_lt_mul_of_pos_right h16 hpos
    have hen : (0 : ℝ) < ε * n := mul_pos hε hpos
    have hJ : (J : ℝ) < ε * n := by
      by_contra hh
      have hh' : ε * (n : ℝ) ≤ (J : ℝ) := not_lt.mp hh
      have hsq := mul_self_le_mul_self (le_of_lt hen) hh'
      nlinarith [hsq, c3, h16n]
    rw [Real.dist_eq, abs_lt]
    constructor
    · have h := (lt_div_iff₀ hpos).mpr
        (by nlinarith [hJ, c1, hen] : (3 / 2 - ε) * (n : ℝ) < (a n : ℝ))
      linarith
    · have h := (div_lt_iff₀ hpos).mpr
        (by nlinarith [hJ, c2, hen] : (a n : ℝ) < (3 / 2 + ε) * (n : ℝ))
      linarith
  · intro n hn
    obtain ⟨J, _, _, _, k4⟩ := p40_key n (by omega)
    have k4' := k4 hn
    have hap : 0 < a n := by
      unfold a
      omega
    have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have c0 : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast hap
    have c4 : (a n : ℝ) < 2 * (n : ℝ) := by exact_mod_cast k4'
    have u1 : (a n : ℝ) / n < 2 := by
      rw [div_lt_iff₀ hpos]
      linarith
    have u2 : 0 < (a n : ℝ) / n := div_pos c0 hpos
    constructor <;> linarith

