import OMAStatements.S_oeis_a288625

import Mathlib

/-!
# OEIS A288625: a(n)/n -> 2, and 0 < 2 - a(n)/n < 1/2 for n >= 3

Blocks X_0 = 100, X_1 = 10010, X_(j+2) = X_(j+1) X_j 1; iterate k+2 starts with X_k 1. Five linear facts on the prefixes of
X_j (zeros z, length L) give a(n) + 1 <= 2n <= a(n) + j + 1 and 3n < 2 a(n) for n >= 3.
-/

namespace A288625Corrected
open OMA.S_oeis_a288625

def p46X : ℕ → List Bool
  | 0 => [true, false, false]
  | 1 => [true, false, false, true, false]
  | j + 2 => p46X (j + 1) ++ (p46X j ++ [true])

theorem p46_X2 (j : ℕ) : p46X (j + 2) = p46X (j + 1) ++ (p46X j ++ [true]) := rfl

theorem p46_X_hd : ∀ j : ℕ, ∃ t, p46X j = true :: t
  | 0 => ⟨[false, false], rfl⟩
  | 1 => ⟨[false, false, true, false], rfl⟩
  | j + 2 => by
    obtain ⟨t, ht⟩ := p46_X_hd (j + 1)
    refine ⟨t ++ (p46X j ++ [true]), ?_⟩
    rw [p46_X2 j, ht]
    rfl

theorem p46_s11 (r : List Bool) : step (true :: true :: r) = true :: step (true :: r) := rfl

theorem p46_step1 (r : List Bool) : ∃ r', step (true :: r) = true :: r' := by
  rcases r with _ | ⟨x, l⟩
  · exact ⟨[], rfl⟩
  · cases x
    · exact ⟨false :: false :: true :: step l, rfl⟩
    · exact ⟨step (true :: l), rfl⟩

theorem p46_step_X : ∀ (j : ℕ) (r : List Bool),
    step (p46X j ++ true :: r) = p46X (j + 1) ++ step (true :: r)
  | 0, r => rfl
  | 1, r => rfl
  | j + 2, r => by
    obtain ⟨t, ht⟩ := p46_X_hd j
    have e1 : p46X (j + 2) ++ true :: r =
        p46X (j + 1) ++ true :: (t ++ true :: true :: r) := by
      rw [p46_X2 j, ht]
      simp
    have e2 : true :: (t ++ true :: true :: r) = p46X j ++ true :: true :: r := by
      rw [ht]
      rfl
    rw [e1, p46_step_X (j + 1), e2, p46_step_X j, p46_s11]
    show _ = (p46X (j + 2) ++ (p46X (j + 1) ++ [true])) ++ step (true :: r)
    simp

theorem p46_word_X (k : ℕ) : ∃ r, word (k + 2) = p46X k ++ true :: r := by
  induction k with
  | zero => exact ⟨[true, false, false, false], rfl⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨r', hr'⟩ := p46_step1 r
    refine ⟨r', ?_⟩
    show step (word (k + 2)) = _
    rw [hr, p46_step_X, hr']

theorem p46_pre1 : ∀ k : ℕ, p46X k <+: p46X (k + 1)
  | 0 => ⟨[true, false], rfl⟩
  | k + 1 => ⟨p46X k ++ [true], rfl⟩

theorem p46_pre (k d : ℕ) : p46X k <+: p46X (k + d) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (p46_pre1 (k + d))

def p46z : List Bool → ℕ
  | [] => 0
  | false :: t => p46z t + 1
  | true :: t => p46z t

theorem p46_z_app (l1 l2 : List Bool) : p46z (l1 ++ l2) = p46z l1 + p46z l2 := by
  induction l1 with
  | nil => exact (Nat.zero_add _).symm
  | cons x t ih =>
    cases x
    · show p46z (t ++ l2) + 1 = p46z t + 1 + p46z l2
      rw [ih]
      omega
    · exact ih

theorem p46_places_len : ∀ (l : List Bool) (q : ℕ),
    (places false q l).length = p46z l := by
  intro l
  induction l with
  | nil =>
    intro q
    rfl
  | cons c cs ih =>
    intro q
    cases c
    · show (q :: places false (q + 1) cs).length = p46z cs + 1
      rw [List.length_cons, ih]
    · exact ih (q + 1)

theorem p46_places_pre (t : List Bool) : ∀ (l : List Bool) (q : ℕ),
    places false q l <+: places false q (l ++ t) := by
  intro l
  induction l with
  | nil =>
    intro q
    exact List.nil_prefix
  | cons c cs ih =>
    intro q
    cases c
    · exact (List.prefix_cons_inj q).mpr (ih (q + 1))
    · exact ih (q + 1)

theorem p46_places_spec : ∀ (l : List Bool) (q i p : ℕ),
    (places false q l)[i]? = some p →
    ∃ m, p = q + m ∧ m < l.length ∧ p46z (l.take m) = i ∧ p46z (l.take (m + 1)) = i + 1 := by
  intro l
  induction l with
  | nil =>
    intro q i p h
    rw [show places false q [] = [] from rfl] at h
    exact absurd h (by simp)
  | cons c cs ih =>
    intro q i p h
    cases c
    · have h' : (q :: places false (q + 1) cs)[i]? = some p := h
      rcases i with _ | i
      · rw [List.getElem?_cons_zero] at h'
        have hp := Option.some.inj h'
        exact ⟨0, by omega, Nat.succ_pos _, rfl, rfl⟩
      · rw [List.getElem?_cons_succ] at h'
        obtain ⟨m, h1, h2, h3, h4⟩ := ih (q + 1) i p h'
        refine ⟨m + 1, by omega, Nat.succ_lt_succ h2, ?_, ?_⟩
        · show p46z (List.take m cs) + 1 = i + 1
          rw [h3]
        · show p46z (List.take (m + 1) cs) + 1 = i + 1 + 1
          rw [h4]
    · have h' : (places false (q + 1) cs)[i]? = some p := h
      obtain ⟨m, h1, h2, h3, h4⟩ := ih (q + 1) i p h'
      refine ⟨m + 1, by omega, Nat.succ_lt_succ h2, ?_, ?_⟩
      · show p46z (List.take m cs) = i
        exact h3
      · show p46z (List.take (m + 1) cs) = i + 1
        exact h4

theorem p46_take_app (l1 l2 : List Bool) : ∀ n : ℕ,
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

theorem p46_take_split (l1 l2 : List Bool) (n : ℕ) :
    (l1 ++ l2).take n = l1.take n ∨
    (l1.length ≤ n ∧ (l1 ++ l2).take n = l1 ++ l2.take (n - l1.length)) := by
  rcases le_total n l1.length with h | h
  · left
    rw [p46_take_app, Nat.sub_eq_zero_of_le h, List.take_zero, List.append_nil]
  · right
    exact ⟨h, by rw [p46_take_app, List.take_of_length_le h]⟩

theorem p46_blk : ∀ j : ℕ, 2 * p46z (p46X j) = (p46X j).length + 1 ∧
    2 * j + 3 ≤ (p46X j).length ∧ j + 2 ≤ p46z (p46X j) ∧ j * j ≤ 4 * p46z (p46X j)
  | 0 => by decide
  | 1 => by decide
  | j + 2 => by
    obtain ⟨a1, a2, a3, a4⟩ := p46_blk j
    obtain ⟨b1, b2, b3, b4⟩ := p46_blk (j + 1)
    have e : (j + 2) * (j + 2) = j * j + 4 * j + 4 := by ring
    have h1 : p46z [true] = 0 := rfl
    have ez : p46z (p46X (j + 2)) = p46z (p46X (j + 1)) + p46z (p46X j) := by
      rw [p46_X2 j, p46_z_app, p46_z_app, h1]
      omega
    have el : (p46X (j + 2)).length = (p46X (j + 1)).length + ((p46X j).length + 1) := by
      rw [p46_X2 j, List.length_append, List.length_append, List.length_singleton]
    rw [ez, el, e]
    generalize j * j = q at a4 ⊢
    refine ⟨by omega, by omega, by omega, by omega⟩

def p46I (j : ℕ) (T : List Bool) : Prop :=
  T.length ≤ 2 * p46z T + 1 ∧ (p46z T = 0 ∨ T.length ≤ 2 * p46z T) ∧
  2 * p46z T ≤ T.length + j + 1 ∧ 3 * p46z T ≤ 2 * T.length ∧
  (p46z T ≤ 2 ∨ 3 * p46z T + 1 ≤ 2 * T.length)

theorem p46_inv0 (n : ℕ) : p46I 0 ((p46X 0).take n) := by
  unfold p46I
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> decide
  · have e : (p46X 0).take n = p46X 0 := List.take_of_length_le h
    rw [e]
    decide

theorem p46_inv1 (n : ℕ) : p46I 1 ((p46X 1).take n) := by
  unfold p46I
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n <;> decide
  · have e : (p46X 1).take n = p46X 1 := List.take_of_length_le h
    rw [e]
    decide

theorem p46_take1 (m : ℕ) : p46z (([true] : List Bool).take m) = 0 ∧
    (([true] : List Bool).take m).length ≤ 1 := by
  rcases m with _ | m
  · decide
  · rw [List.take_succ_cons, List.take_nil]
    decide

theorem p46_inv : ∀ (j n : ℕ), p46I j ((p46X j).take n)
  | 0, n => p46_inv0 n
  | 1, n => p46_inv1 n
  | j + 2, n => by
    obtain ⟨b1, b2, _, _⟩ := p46_blk (j + 1)
    obtain ⟨a1, a2, _, _⟩ := p46_blk j
    rw [p46_X2 j]
    rcases p46_take_split (p46X (j + 1)) (p46X j ++ [true]) n with e | ⟨_, e⟩
    · have i := p46_inv (j + 1) n
      rw [e]
      unfold p46I at i ⊢
      obtain ⟨i1, i2, i3, i4, i5⟩ := i
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · rcases p46_take_split (p46X j) [true] (n - (p46X (j + 1)).length) with e2 | ⟨_, e2⟩
      · have i := p46_inv j (n - (p46X (j + 1)).length)
        rw [e, e2]
        unfold p46I at i ⊢
        obtain ⟨i1, i2, i3, i4, i5⟩ := i
        simp only [p46_z_app, List.length_append]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
      · obtain ⟨i1, i2⟩ := p46_take1 (n - (p46X (j + 1)).length - (p46X j).length)
        rw [e, e2]
        unfold p46I
        simp only [p46_z_app, List.length_append]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p46_stable (j i p : ℕ) (hlt : i < (places false 1 (p46X j)).length)
    (h : (places false 1 (p46X j))[i]? = some p) (t : ℕ) (ht : j + 2 ≤ t) :
    (places false 1 (word t))[i]? = some p := by
  obtain ⟨d, rfl⟩ : ∃ d, t = (j + d) + 2 := ⟨t - (j + 2), by omega⟩
  obtain ⟨r, hr⟩ := p46_word_X (j + d)
  obtain ⟨s, hs⟩ := p46_pre j d
  obtain ⟨s2, hs2⟩ := p46_places_pre (s ++ true :: r) (p46X j) 1
  rw [hr, ← hs, List.append_assoc, ← hs2, List.getElem?_append_left hlt]
  exact h

theorem p46_key (n : ℕ) : ∃ p : ℕ, 1 ≤ n → ∃ J T : ℕ,
    (∀ t, T ≤ t → (places false 1 (word t))[n - 1]? = some p) ∧
    p ≤ 2 * n ∧ 2 * n ≤ p + J ∧ J * J ≤ 8 * n ∧
    (3 ≤ n → p + 1 ≤ 2 * n ∧ 3 * n < 2 * p) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · exact ⟨0, fun h => by omega⟩
  have hex : ∃ j, n ≤ p46z (p46X j) := by
    refine ⟨n, ?_⟩
    have h1 := (p46_blk n).2.2.1
    omega
  obtain ⟨j, hj, hmin⟩ : ∃ j, n ≤ p46z (p46X j) ∧
      ∀ j', j' < j → ¬ n ≤ p46z (p46X j') :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j' h => Nat.find_min hex h⟩
  have hlen : n - 1 < (places false 1 (p46X j)).length := by
    rw [p46_places_len]
    omega
  have hget : (places false 1 (p46X j))[n - 1]? =
      some ((places false 1 (p46X j))[n - 1]) := List.getElem?_eq_getElem hlen
  generalize (places false 1 (p46X j))[n - 1] = p at hget
  obtain ⟨m, hm1, hm2, hm3, hm4⟩ := p46_places_spec _ 1 (n - 1) p hget
  have i1 := p46_inv j m
  have i2 := p46_inv j (m + 1)
  unfold p46I at i1 i2
  rw [hm3, List.length_take, Nat.min_eq_left (by omega)] at i1
  rw [hm4, List.length_take, Nat.min_eq_left (by omega)] at i2
  obtain ⟨u1, u2, _, _, _⟩ := i1
  obtain ⟨_, _, v3, _, v5⟩ := i2
  have hJ : (j + 1) * (j + 1) ≤ 8 * n := by
    rcases j with _ | j'
    · omega
    · have hm := hmin j' (Nat.lt_succ_self j')
      obtain ⟨_, _, l3, l4⟩ := p46_blk j'
      have e : (j' + 1 + 1) * (j' + 1 + 1) = j' * j' + 4 * j' + 4 := by ring
      rw [e]
      generalize j' * j' = q at l4 ⊢
      omega
  refine ⟨p, fun _ => ⟨j + 1, j + 2, fun t ht => p46_stable j (n - 1) p hlen hget t ht,
    by omega, by omega, hJ, fun h3 => ⟨by omega, by omega⟩⟩⟩

end A288625Corrected

open OMA.S_oeis_a288625 A288625Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a288625.main := by
  choose a ha using p46_key
  refine ⟨a, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨J, T, k0, _⟩ := ha n hn
    unfold isPosition
    rw [Filter.eventually_atTop]
    exact ⟨T, k0⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / (ε * ε))
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨J, T, _, k1, k2, k3, _⟩ := ha n (by omega)
    have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have c1 : (a n : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast k1
    have c2 : (2 : ℝ) * (n : ℝ) ≤ (a n : ℝ) + (J : ℝ) := by exact_mod_cast k2
    have c3 : (J : ℝ) * (J : ℝ) ≤ 8 * (n : ℝ) := by exact_mod_cast k3
    have hNn : (N : ℝ) < n := by exact_mod_cast (by omega : N < n)
    have he : (0 : ℝ) < ε * ε := by positivity
    rw [div_lt_iff₀ he] at hN
    have h8 : 8 < (n : ℝ) * (ε * ε) := lt_trans hN (mul_lt_mul_of_pos_right hNn he)
    have h8n := mul_lt_mul_of_pos_right h8 hpos
    have hen : (0 : ℝ) < ε * n := mul_pos hε hpos
    have hJ : (J : ℝ) < ε * n := by
      by_contra hh
      have hh' : ε * (n : ℝ) ≤ (J : ℝ) := not_lt.mp hh
      have hsq := mul_self_le_mul_self (le_of_lt hen) hh'
      nlinarith [hsq, c3, h8n]
    rw [Real.dist_eq, abs_lt]
    constructor
    · have h := (lt_div_iff₀ hpos).mpr
        (by nlinarith [hJ, c2] : (2 - ε) * (n : ℝ) < (a n : ℝ))
      linarith
    · have h := (div_lt_iff₀ hpos).mpr
        (by nlinarith [c1, hen] : (a n : ℝ) < (2 + ε) * (n : ℝ))
      linarith
  · intro n hn
    obtain ⟨J, T, _, _, _, _, k4⟩ := ha n (by omega)
    obtain ⟨k5, k6⟩ := k4 hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have c5 : (a n : ℝ) + 1 ≤ 2 * (n : ℝ) := by exact_mod_cast k5
    have c6 : (3 : ℝ) * (n : ℝ) < 2 * (a n : ℝ) := by exact_mod_cast k6
    have u1 : (a n : ℝ) / n < 2 := by
      rw [div_lt_iff₀ hpos]
      linarith
    have u2 : 3 / 2 < (a n : ℝ) / n := by
      rw [lt_div_iff₀ hpos]
      linarith
    constructor <;> linarith

