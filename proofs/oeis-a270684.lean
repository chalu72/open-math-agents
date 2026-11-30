import OMAStatements.S_oeis_a270684

import Mathlib

/-!
# OEIS A270684 (2D Rule 190, first differences of the number of ON cells)

With `s = |x| + |y|`, a cell is ON after `t` steps iff `s ≤ t` and (`s` is odd or `s ≥ t - 1`);
this is proved by induction on `t` from one local lemma about the rule. The ON cells of the square
`[-t, t]^2` are counted ring by ring (`4s` cells at distance `s`), which gives `t^2 + 4t` for even
`t ≥ 2` and `t^2 + 6t - 3` for odd `t ≥ 3`.
-/

namespace A270684Corrected
open OMA.S_oeis_a270684 PowerSeries

/-- The pattern of Rule 190 as a function of the l1-distance `s` of a cell from the origin:
after `t` steps a cell is ON iff `s ≤ t` and (`s` is odd or `s ≥ t - 1`). -/
def Q (t s : ℕ) : Prop := s ≤ t ∧ (s % 2 = 1 ∨ t ≤ s + 1)

instance (t s : ℕ) : Decidable (Q t s) := by unfold Q; infer_instance

/-- The local rule preserves the pattern. Here `u = |x|`, `v = |y|`, and `a`, `b`, `c`, `d` are the
l1-distances of the four neighbours: both neighbours in a direction are one step farther if the
coordinate is 0, otherwise one is farther and one is nearer. -/
lemma core (t u v a b c d : ℕ)
    (Hx : (u = 0 ∧ a = u + v + 1 ∧ b = u + v + 1) ∨
      (1 ≤ u ∧ ((a = u + v + 1 ∧ b = u + v - 1) ∨ (a = u + v - 1 ∧ b = u + v + 1))))
    (Hy : (v = 0 ∧ c = u + v + 1 ∧ d = u + v + 1) ∨
      (1 ≤ v ∧ ((c = u + v + 1 ∧ d = u + v - 1) ∨ (c = u + v - 1 ∧ d = u + v + 1)))) :
    Nat.testBit 190 ((decide (Q t (u + v))).toNat + 2 * ((decide (Q t a)).toNat +
      (decide (Q t b)).toNat + (decide (Q t c)).toNat + (decide (Q t d)).toNat)) =
      decide (Q (t + 1) (u + v)) := by
  rcases Hx with ⟨hu, rfl, rfl⟩ | ⟨hu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
  rcases Hy with ⟨hv, rfl, rfl⟩ | ⟨hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
  by_cases h0 : Q t (u + v) <;> by_cases h1 : Q t (u + v + 1) <;>
  by_cases h2 : Q t (u + v - 1) <;> by_cases h3 : Q (t + 1) (u + v) <;>
  first
  | (simp only [h0, h1, h2, h3, decide_true, decide_false]; decide)
  | (exfalso; simp only [Q] at h0 h1 h2 h3; omega)

/-- The pattern on the plane. -/
def P (t : ℕ) (x y : ℤ) : Prop := Q t (x.natAbs + y.natAbs)

instance (t : ℕ) (x y : ℤ) : Decidable (P t x y) := by unfold P; infer_instance

lemma cell_succ (t : ℕ) (x y : ℤ) : state (t + 1) x y =
    Nat.testBit 190 ((state t x y).toNat + 2 * ((state t (x - 1) y).toNat +
      (state t (x + 1) y).toNat + (state t x (y - 1)).toNat +
      (state t x (y + 1)).toNat)) := rfl

/-- Every row of the automaton is the pattern `P`. -/
lemma rows (t : ℕ) : ∀ x y : ℤ, state t x y = decide (P t x y) := by
  induction t with
  | zero =>
    intro x y
    show decide (x = 0 ∧ y = 0) = decide (P 0 x y)
    exact decide_eq_decide.mpr (by unfold P Q; omega)
  | succ t ih =>
    intro x y
    rw [cell_succ, ih, ih, ih, ih, ih]
    exact core t x.natAbs y.natAbs _ _ _ _ (by omega) (by omega)

lemma on_iff (t : ℕ) (x y : ℤ) : state t x y = true ↔ Q t (x.natAbs + y.natAbs) := by
  rw [rows]
  exact decide_eq_true_iff

/-- Folding a sum over `[-t, t]` of a function of `|x|`. -/
lemma fold (g : ℕ → ℕ) (t : ℕ) :
    ∑ i ∈ Finset.range (2 * t + 1), g (((i : ℤ) - (t : ℤ)).natAbs) =
      g 0 + 2 * ∑ u ∈ Finset.range t, g (u + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e : 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ (fun u => g (u + 1)) t, Finset.sum_range_succ,
      Finset.sum_range_succ']
    have h1 : ∀ i : ℕ, (((i + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ)).natAbs =
        ((i : ℤ) - (t : ℤ)).natAbs := by
      intro i
      omega
    have h2 : (((0 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ)).natAbs = t + 1 := by omega
    have h3 : (((2 * t + 1 + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ)).natAbs = t + 1 := by omega
    rw [h3, h2]
    simp only [h1]
    rw [ih]
    ring

/-- A sum over the open quadrant of a function of `x + y` that vanishes beyond `t`. -/
lemma tri (t : ℕ) : ∀ F : ℕ → ℕ, (∀ s, t < s → F s = 0) →
    ∑ u ∈ Finset.range t, ∑ w ∈ Finset.range t, F (u + 1 + (w + 1)) =
      ∑ s ∈ Finset.range t, s * F (s + 1) := by
  induction t with
  | zero =>
    intro F hF
    simp
  | succ t ih =>
    intro F hF
    have hI : ∑ u ∈ Finset.range t, ∑ w ∈ Finset.range t, F (u + 1 + (w + 1) + 1) =
        ∑ s ∈ Finset.range t, s * F (s + 1 + 1) :=
      ih (fun s => F (s + 1)) (fun s hs => hF (s + 1) (by omega))
    have hA : ∀ u : ℕ, ∑ w ∈ Finset.range (t + 1), F (u + 1 + (w + 1)) =
        ∑ w ∈ Finset.range t, F (u + 1 + (w + 1)) := by
      intro u
      rw [Finset.sum_range_succ, hF (u + 1 + (t + 1)) (by omega), add_zero]
    have hB : ∑ u ∈ Finset.range (t + 1), ∑ w ∈ Finset.range t, F (u + 1 + (w + 1)) =
        ∑ u ∈ Finset.range t, ∑ w ∈ Finset.range t, F (u + 1 + (w + 1) + 1) +
          ∑ w ∈ Finset.range t, F (w + 1 + 1) := by
      rw [Finset.sum_range_succ']
      congr 1
      · refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun w _ => ?_))
        have e : u + 1 + 1 + (w + 1) = u + 1 + (w + 1) + 1 := by omega
        rw [e]
      · refine Finset.sum_congr rfl (fun w _ => ?_)
        have e : 0 + 1 + (w + 1) = w + 1 + 1 := by omega
        rw [e]
    have hC : ∑ s ∈ Finset.range (t + 1), s * F (s + 1) =
        ∑ s ∈ Finset.range t, (s + 1) * F (s + 1 + 1) := by
      rw [Finset.sum_range_succ', Nat.zero_mul, add_zero]
    have hA' : ∑ u ∈ Finset.range (t + 1), ∑ w ∈ Finset.range (t + 1), F (u + 1 + (w + 1)) =
        ∑ u ∈ Finset.range (t + 1), ∑ w ∈ Finset.range t, F (u + 1 + (w + 1)) :=
      Finset.sum_congr rfl (fun u _ => hA u)
    rw [hA', hB, hI, hC, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    ring

/-- A sum over the square `[-t, t]²` of a function of `|x| + |y|` that vanishes beyond `t`:
there are `4 s` cells at l1-distance `s ≥ 1`. -/
lemma diamond (F : ℕ → ℕ) (t : ℕ) (hF : ∀ s, t < s → F s = 0) :
    ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
      F (((i : ℤ) - (t : ℤ)).natAbs + ((j : ℤ) - (t : ℤ)).natAbs) =
      F 0 + 4 * ∑ s ∈ Finset.range t, (s + 1) * F (s + 1) := by
  have h1 : ∀ u : ℕ, ∑ j ∈ Finset.range (2 * t + 1), F (u + ((j : ℤ) - (t : ℤ)).natAbs) =
      F u + 2 * ∑ w ∈ Finset.range t, F (u + (w + 1)) := by
    intro u
    exact fold (fun w => F (u + w)) t
  have h1' : ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
      F (((i : ℤ) - (t : ℤ)).natAbs + ((j : ℤ) - (t : ℤ)).natAbs) =
      ∑ i ∈ Finset.range (2 * t + 1), (F (((i : ℤ) - (t : ℤ)).natAbs) +
        2 * ∑ w ∈ Finset.range t, F (((i : ℤ) - (t : ℤ)).natAbs + (w + 1))) :=
    Finset.sum_congr rfl (fun i _ => h1 _)
  have h2 : ∑ i ∈ Finset.range (2 * t + 1), (F (((i : ℤ) - (t : ℤ)).natAbs) +
        2 * ∑ w ∈ Finset.range t, F (((i : ℤ) - (t : ℤ)).natAbs + (w + 1))) =
      (F 0 + 2 * ∑ w ∈ Finset.range t, F (0 + (w + 1))) +
        2 * ∑ u ∈ Finset.range t, (F (u + 1) + 2 * ∑ w ∈ Finset.range t, F (u + 1 + (w + 1))) :=
    fold (fun u => F u + 2 * ∑ w ∈ Finset.range t, F (u + (w + 1))) t
  have h3 := tri t F hF
  have h4 : ∑ s ∈ Finset.range t, (s + 1) * F (s + 1) =
      ∑ s ∈ Finset.range t, s * F (s + 1) + ∑ s ∈ Finset.range t, F (s + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun s _ => by ring)
  have h5 : ∑ u ∈ Finset.range t, (F (u + 1) + 2 * ∑ w ∈ Finset.range t, F (u + 1 + (w + 1))) =
      ∑ u ∈ Finset.range t, F (u + 1) +
        2 * ∑ u ∈ Finset.range t, ∑ w ∈ Finset.range t, F (u + 1 + (w + 1)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have h6 : ∑ w ∈ Finset.range t, F (0 + (w + 1)) = ∑ w ∈ Finset.range t, F (w + 1) :=
    Finset.sum_congr rfl (fun w _ => by rw [Nat.zero_add])
  rw [h1', h2, h5, h6, h4, h3]
  ring

/-- The number of ON cells after `t` steps, as a sum over the l1-distance. -/
def D (t : ℕ) : ℕ :=
  (if Q t 0 then 1 else 0) + 4 * ∑ s ∈ Finset.range t, (s + 1) * (if Q t (s + 1) then 1 else 0)

lemma dia (t : ℕ) : ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
    (if Q t (((i : ℤ) - (t : ℤ)).natAbs + ((j : ℤ) - (t : ℤ)).natAbs) then 1 else 0) = D t :=
  diamond (fun s : ℕ => if Q t s then (1 : ℕ) else 0) t
    (fun s hs => if_neg (show ¬ Q t s by unfold Q; omega))

lemma oddsum (k : ℕ) :
    (∑ s ∈ Finset.range (2 * k), (if s % 2 = 0 then s + 1 else 0)) = k ^ 2 ∧
    (∑ s ∈ Finset.range (2 * k + 1), (if s % 2 = 0 then s + 1 else 0)) = (k + 1) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨-, h2⟩ := ih
    have e1 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    have e2 : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by ring
    have s1 : (∑ s ∈ Finset.range (2 * k + 1 + 1), (if s % 2 = 0 then s + 1 else 0)) =
        (k + 1) ^ 2 := by
      rw [Finset.sum_range_succ, h2, if_neg (show ¬ ((2 * k + 1) % 2 = 0) by omega), add_zero]
    constructor
    · rw [e1]
      exact s1
    · rw [e2, Finset.sum_range_succ, s1, if_pos (show (2 * k + 1 + 1) % 2 = 0 by omega)]
      ring

lemma Dmid (m : ℕ) : D (m + 1 + 1) =
    4 * ((∑ s ∈ Finset.range m, (if s % 2 = 0 then s + 1 else 0)) + (2 * m + 3)) := by
  unfold D
  rw [if_neg (show ¬ Q (m + 1 + 1) 0 by unfold Q; omega), Finset.sum_range_succ,
    Finset.sum_range_succ, if_pos (show Q (m + 1 + 1) (m + 1) by unfold Q; omega),
    if_pos (show Q (m + 1 + 1) (m + 1 + 1) by unfold Q; omega)]
  have h : ∑ s ∈ Finset.range m, (s + 1) * (if Q (m + 1 + 1) (s + 1) then 1 else 0) =
      ∑ s ∈ Finset.range m, (if s % 2 = 0 then s + 1 else 0) := by
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have hs' := Finset.mem_range.mp hs
    by_cases h0 : s % 2 = 0
    · rw [if_pos (show Q (m + 1 + 1) (s + 1) by unfold Q; omega), if_pos h0, mul_one]
    · rw [if_neg (show ¬ Q (m + 1 + 1) (s + 1) by unfold Q; omega), if_neg h0, mul_zero]
  rw [h]
  ring

lemma D0 : D 0 = 1 := by
  decide

lemma D1 : D 1 = 5 := by
  decide

/-- Even steps from 2 on: `t ^ 2 + 4 t` cells. -/
lemma DE (k : ℕ) : D (2 * k + 2) = 4 * k ^ 2 + 16 * k + 12 := by
  have e : 2 * k + 2 = 2 * k + 1 + 1 := by ring
  rw [e, Dmid, (oddsum k).1]
  ring

/-- Odd steps from 3 on: `t ^ 2 + 6 t - 3` cells. -/
lemma DO (k : ℕ) : D (2 * k + 3) = 4 * k ^ 2 + 24 * k + 24 := by
  have e : 2 * k + 3 = (2 * k + 1) + 1 + 1 := by ring
  rw [e, Dmid, (oddsum k).2]
  ring

lemma cnt (t : ℕ) : onCount t = ((D t : ℕ) : ℤ) := by
  have e : ((Finset.range (2 * t + 1) ×ˢ Finset.range (2 * t + 1)).filter fun p : ℕ × ℕ =>
      state t ((p.1 : ℤ) - t) ((p.2 : ℤ) - t)).card =
      D t := by
    rw [← dia, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    exact if_congr (on_iff t _ _) rfl rfl
  unfold onCount
  rw [e]

lemma a_eq (n : ℕ) : a n = ((D (n + 1) : ℕ) : ℤ) - ((D n : ℕ) : ℤ) := by
  unfold a
  rw [cnt, cnt]

lemma aE (k : ℕ) : a (2 * k + 2) = 8 * (k : ℤ) + 12 := by
  have e : 2 * k + 2 + 1 = 2 * k + 3 := by ring
  rw [a_eq, e, DO, DE]
  push_cast
  ring

lemma aO (k : ℕ) : a (2 * k + 3) = 8 := by
  have e : 2 * k + 3 + 1 = 2 * (k + 1) + 2 := by ring
  rw [a_eq, e, DE, DO]
  push_cast
  ring

lemma a0 : a 0 = 4 := by
  have h : a 0 = ((D 1 : ℕ) : ℤ) - ((D 0 : ℕ) : ℤ) := a_eq 0
  have h1 : D 1 = 5 := D1
  have h2 : D 0 = 1 := D0
  omega
lemma a1 : a 1 = 7 := by
  have h : a 1 = ((D 2 : ℕ) : ℤ) - ((D 1 : ℕ) : ℤ) := a_eq 1
  have h1 : D 2 = 12 := DE 0
  have h2 : D 1 = 5 := D1
  omega
lemma a2 : a 2 = 12 := by
  have h : a 2 = ((D 3 : ℕ) : ℤ) - ((D 2 : ℕ) : ℤ) := a_eq 2
  have h1 : D 3 = 24 := DO 0
  have h2 : D 2 = 12 := DE 0
  omega
lemma a3 : a 3 = 8 := by
  have h : a 3 = ((D 4 : ℕ) : ℤ) - ((D 3 : ℕ) : ℤ) := a_eq 3
  have h1 : D 4 = 32 := DE 1
  have h2 : D 3 = 24 := DO 0
  omega
lemma a4 : a 4 = 20 := by
  have h : a 4 = ((D 5 : ℕ) : ℤ) - ((D 4 : ℕ) : ℤ) := a_eq 4
  have h1 : D 5 = 52 := DO 1
  have h2 : D 4 = 32 := DE 1
  omega
lemma a5 : a 5 = 8 := by
  have h : a 5 = ((D 6 : ℕ) : ℤ) - ((D 5 : ℕ) : ℤ) := a_eq 5
  have h1 : D 6 = 60 := DE 2
  have h2 : D 5 = 52 := DO 1
  omega

end A270684Corrected

open OMA.S_oeis_a270684 A270684Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a270684.main := by
  have hE : ∀ n : ℕ, 1 < n → n % 2 = 0 → a n = 4 * (n : ℤ) + 4 := by
    intro n hn he
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 2 := ⟨(n - 2) / 2, by omega⟩
    rw [aE]
    push_cast
    ring
  have hO : ∀ n : ℕ, 1 < n → n % 2 = 1 → a n = 8 := by
    intro n hn ho
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 3 := ⟨(n - 3) / 2, by omega⟩
    exact aO k
  have hcf : ∀ n : ℕ, 1 < n → a n = 2 * (3 - (-1) ^ n + (n : ℤ) + (-1) ^ n * (n : ℤ)) := by
    intro n hn
    rcases Nat.even_or_odd n with h | h
    · rw [hE n hn (Nat.even_iff.mp h), Even.neg_one_pow h]
      ring
    · rw [hO n hn (Nat.odd_iff.mp h), Odd.neg_one_pow h]
      ring
  have hrec : ∀ m : ℕ, a (m + 6) = 2 * a (m + 4) - a (m + 2) := by
    intro m
    rw [hcf (m + 6) (by omega), hcf (m + 4) (by omega), hcf (m + 2) (by omega)]
    push_cast
    ring
  refine ⟨hcf, hE, hO, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have e2 : m + 6 - 2 = m + 4 := by omega
    have e4 : m + 6 - 4 = m + 2 := by omega
    rw [e2, e4]
    exact hrec m
  · have el : ∀ S : PowerSeries ℤ, S * ((1 - X) ^ 2 * (1 + X) ^ 2 : PowerSeries ℤ) =
        C (1 : ℤ) * (S * X ^ 0) + C (-2 : ℤ) * (S * X ^ 2) + C (1 : ℤ) * (S * X ^ 4) := by
      intro S
      simp only [map_neg, map_one, map_ofNat]
      ring
    have er : (4 + 7 * X + 4 * X ^ 2 - 6 * X ^ 3 - X ^ 5 : PowerSeries ℤ) =
        C (4 : ℤ) * X ^ 0 + C (7 : ℤ) * X ^ 1 + C (4 : ℤ) * X ^ 2 + C (-6 : ℤ) * X ^ 3 + C (-1 : ℤ) * X ^ 5 := by
      simp only [map_neg, map_one, map_ofNat]
      ring
    rw [el, er]
    ext n
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      have e1 : m + 6 - 1 = m + 5 := by omega
      have e2 : m + 6 - 2 = m + 4 := by omega
      have e3 : m + 6 - 3 = m + 3 := by omega
      have e4 : m + 6 - 4 = m + 2 := by omega
      have e5 : m + 6 - 5 = m + 1 := by omega
      simp only [e1, e2, e3, e4, e5]
      have hr := hrec m
      norm_num [coeff_C]
      linarith

