import OMAStatements.S_oeis_a288308

import Mathlib

/-!
# OEIS A288308: -1 < 2 - a(n)/n < 1 for n >= 2

The word is 00 followed by blocks 1 0^k (k <= 3); a pass acts on the blocks as 0 -> 0 1, 1 -> 0 2, 2 -> 0 3 1, 3 -> 0 3 2.
Nonempty prefix sums of (k - 2) over an image word stay <= -1 from the start value -1, which gives n < a(n) <= 3n - 1 for n >= 2.
-/

namespace A288308Corrected
open OMA.S_oeis_a288308

inductive P45L where
  | z : P45L
  | o : P45L
  | t : P45L
  | h : P45L

def p45zs : P45L → List Bool → List Bool
  | P45L.z, r => r
  | P45L.o, r => false :: r
  | P45L.t, r => false :: false :: r
  | P45L.h, r => false :: false :: false :: r

def p45bl (x : P45L) (r : List Bool) : List Bool := true :: p45zs x r

def p45enc : List P45L → List Bool → List Bool
  | [], r => r
  | x :: v, r => p45bl x (p45enc v r)

def p45ph : P45L → List P45L
  | P45L.z => [P45L.z, P45L.o]
  | P45L.o => [P45L.z, P45L.t]
  | P45L.t => [P45L.z, P45L.h, P45L.o]
  | P45L.h => [P45L.z, P45L.h, P45L.t]

def p45fm : List P45L → List P45L
  | [] => []
  | x :: v => p45ph x ++ p45fm v

def p45v : ℕ → List P45L
  | 0 => []
  | t + 1 => P45L.o :: p45fm (p45v t)

def p45k : P45L → ℕ
  | P45L.z => 0
  | P45L.o => 1
  | P45L.t => 2
  | P45L.h => 3

theorem p45_enc_app : ∀ (u w : List P45L) (r : List Bool),
    p45enc (u ++ w) r = p45enc u (p45enc w r) := by
  intro u
  induction u with
  | nil =>
    intro w r
    rfl
  | cons x u ih =>
    intro w r
    show p45bl x (p45enc (u ++ w) r) = p45bl x (p45enc u (p45enc w r))
    rw [ih]

theorem p45_enc_nil : ∀ (u : List P45L) (r : List Bool), p45enc u r = p45enc u [] ++ r := by
  intro u
  induction u with
  | nil =>
    intro r
    rfl
  | cons x u ih =>
    intro r
    show p45bl x (p45enc u r) = p45bl x (p45enc u []) ++ r
    rw [ih r]
    cases x <;> rfl

theorem p45_sb (x : P45L) (Z : List Bool) :
    step (p45bl x (true :: Z)) = p45enc (p45ph x) (step (true :: Z)) := by
  cases x <;> rfl

theorem p45_sb_nil (x : P45L) : step (p45bl x []) = p45enc (p45ph x ++ []) [] := by
  cases x <;> rfl

theorem p45_im_step : ∀ v : List P45L, step (p45enc v []) = p45enc (p45fm v) [] := by
  intro v
  induction v with
  | nil => rfl
  | cons x v ih =>
    cases v with
    | nil => exact p45_sb_nil x
    | cons y v =>
      show step (p45bl x (true :: p45zs y (p45enc v []))) =
        p45enc (p45ph x ++ p45fm (y :: v)) []
      rw [p45_sb, p45_enc_app]
      exact congrArg (p45enc (p45ph x)) ih

theorem p45_word (t : ℕ) : word t = false :: false :: p45enc (p45v t) [] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show step (word t) = false :: false :: true :: false :: p45enc (p45fm (p45v t)) []
    rw [ih, ← p45_im_step]
    rfl

theorem p45_fm_app : ∀ u w : List P45L, p45fm (u ++ w) = p45fm u ++ p45fm w := by
  intro u
  induction u with
  | nil =>
    intro w
    rfl
  | cons x u ih =>
    intro w
    show p45ph x ++ p45fm (u ++ w) = (p45ph x ++ p45fm u) ++ p45fm w
    rw [ih, List.append_assoc]

theorem p45_v_pre (m : ℕ) : p45v m <+: p45v (m + 1) := by
  induction m with
  | zero => exact List.nil_prefix
  | succ m ihm =>
    obtain ⟨s, hs⟩ := ihm
    refine ⟨p45fm s, ?_⟩
    show P45L.o :: (p45fm (p45v m) ++ p45fm s) = P45L.o :: p45fm (p45v (m + 1))
    rw [← hs, p45_fm_app]

theorem p45_v_pre_add (t d : ℕ) : p45v t <+: p45v (t + d) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (p45_v_pre (t + d))

theorem p45_word_pre_add (t d : ℕ) : word t <+: word (t + d) := by
  obtain ⟨s, hs⟩ := p45_v_pre_add t d
  refine ⟨p45enc s [], ?_⟩
  rw [p45_word t, p45_word (t + d), ← hs, p45_enc_app, p45_enc_nil (p45v t) (p45enc s [])]
  rfl

theorem p45_fm_len : ∀ v : List P45L, v.length ≤ (p45fm v).length := by
  intro v
  induction v with
  | nil => exact Nat.le_refl _
  | cons x v ih =>
    cases x
    · show v.length + 1 ≤ (p45fm v).length + 1 + 1
      omega
    · show v.length + 1 ≤ (p45fm v).length + 1 + 1
      omega
    · show v.length + 1 ≤ (p45fm v).length + 1 + 1 + 1
      omega
    · show v.length + 1 ≤ (p45fm v).length + 1 + 1 + 1
      omega

theorem p45_v_len (t : ℕ) : t ≤ (p45v t).length := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    have h := p45_fm_len (p45v t)
    show t + 1 ≤ (p45fm (p45v t)).length + 1
    omega

theorem p45_places_ge (b : Bool) : ∀ (l : List Bool) (q i p : ℕ),
    (places b q l)[i]? = some p → q + i ≤ p := by
  intro l
  induction l with
  | nil =>
    intro q i p h
    rw [show places b q [] = [] from rfl] at h
    exact absurd h (by simp)
  | cons c cs ih =>
    intro q i p h
    rw [show places b q (c :: cs) =
      (if c = b then q :: places b (q + 1) cs else places b (q + 1) cs) from rfl] at h
    by_cases hc : c = b
    · rw [if_pos hc] at h
      cases i with
      | zero =>
        rw [List.getElem?_cons_zero] at h
        have hp := Option.some.inj h
        omega
      | succ i =>
        rw [List.getElem?_cons_succ] at h
        have h1 := ih (q + 1) i p h
        omega
    · rw [if_neg hc] at h
      have h1 := ih (q + 1) i p h
      omega

theorem p45_places_pre (t : List Bool) : ∀ (l : List Bool) (q : ℕ),
    places true q l <+: places true q (l ++ t) := by
  intro l
  induction l with
  | nil =>
    intro q
    exact List.nil_prefix
  | cons c cs ih =>
    intro q
    cases c
    · exact ih (q + 1)
    · exact (List.prefix_cons_inj q).mpr (ih (q + 1))

def p45e : P45L → ℤ
  | P45L.z => -2
  | P45L.o => -1
  | P45L.t => 0
  | P45L.h => 1

def p45go : ℤ → List P45L → Prop
  | _, [] => True
  | E, x :: l => E + p45e x ≤ -1 ∧ p45go (E + p45e x) l

theorem p45_pt_bl (x : P45L) (q : ℕ) (R : List Bool) :
    places true q (p45bl x R) = q :: places true (q + p45k x + 1) R := by
  cases x <;> rfl

theorem p45_ek (x : P45L) : p45e x = (p45k x : ℤ) - 2 := by
  cases x <;> rfl

theorem p45_go_fm : ∀ (v : List P45L) (E : ℤ), E ≤ -1 → p45go E (p45fm v) := by
  intro v
  induction v with
  | nil =>
    intro E _
    exact True.intro
  | cons x v ih =>
    intro E hE
    cases x
    · show E + -2 ≤ -1 ∧ E + -2 + -1 ≤ -1 ∧ p45go (E + -2 + -1) (p45fm v)
      exact ⟨by omega, by omega, ih _ (by omega)⟩
    · show E + -2 ≤ -1 ∧ E + -2 + 0 ≤ -1 ∧ p45go (E + -2 + 0) (p45fm v)
      exact ⟨by omega, by omega, ih _ (by omega)⟩
    · show E + -2 ≤ -1 ∧ E + -2 + 1 ≤ -1 ∧ E + -2 + 1 + -1 ≤ -1 ∧
        p45go (E + -2 + 1 + -1) (p45fm v)
      exact ⟨by omega, by omega, by omega, ih _ (by omega)⟩
    · show E + -2 ≤ -1 ∧ E + -2 + 1 ≤ -1 ∧ E + -2 + 1 + 0 ≤ -1 ∧
        p45go (E + -2 + 1 + 0) (p45fm v)
      exact ⟨by omega, by omega, by omega, ih _ (by omega)⟩

theorem p45_pos : ∀ (v : List P45L) (E : ℤ), E ≤ -1 → p45go E v → ∀ (i p q : ℕ),
    (places true q (p45enc v []))[i]? = some p →
      (p : ℤ) + E ≤ (q : ℤ) + 3 * (i : ℤ) - 1 := by
  intro v
  induction v with
  | nil =>
    intro E _ _ i p q h
    rw [show places true q (p45enc [] []) = [] from rfl] at h
    exact absurd h (by simp)
  | cons x v ih =>
    intro E hE hg i p q h
    have g : E + p45e x ≤ -1 ∧ p45go (E + p45e x) v := hg
    rw [show p45enc (x :: v) [] = p45bl x (p45enc v []) from rfl, p45_pt_bl] at h
    have hf := p45_ek x
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero] at h
      have hp := Option.some.inj h
      omega
    | succ j =>
      rw [List.getElem?_cons_succ] at h
      have i2 := ih (E + p45e x) g.1 g.2 j p (q + p45k x + 1) h
      push_cast at i2 ⊢
      omega

theorem p45_bound (t n p : ℕ) (ht : 1 ≤ t) (hn : 2 ≤ n)
    (h : (places true 1 (word t))[n - 1]? = some p) : n < p ∧ p < 3 * n := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
  have e : i + 2 - 1 = i + 1 := by omega
  have e2 : places true 1 (word (k + 1)) =
      3 :: places true 5 (p45enc (p45fm (p45v k)) []) := by
    rw [p45_word]
    rfl
  rw [e, e2, List.getElem?_cons_succ] at h
  have h1 := p45_places_ge true _ 5 i p h
  have h2 := p45_pos _ (-1) (by omega) (p45_go_fm _ (-1) (by omega)) i p 5 h
  push_cast at h2
  omega

theorem p45_pt_len : ∀ (v : List P45L) (q : ℕ),
    (places true q (p45enc v [])).length = v.length := by
  intro v
  induction v with
  | nil =>
    intro q
    rfl
  | cons x v ih =>
    intro q
    show (places true q (p45bl x (p45enc v []))).length = v.length + 1
    rw [p45_pt_bl, List.length_cons, ih]

theorem p45_count (t n : ℕ) (ht : n ≤ t) : n ≤ (places true 1 (word t)).length := by
  have e2 : places true 1 (word t) = places true 3 (p45enc (p45v t) []) := by
    rw [p45_word]
    rfl
  have h2 := p45_v_len t
  rw [e2, p45_pt_len]
  omega

def p45a (n : ℕ) : ℕ := ((places true 1 (word n))[n - 1]?).getD 0

theorem p45_stable (n : ℕ) (hn : 1 ≤ n) (t : ℕ) (ht : n ≤ t) :
    (places true 1 (word t))[n - 1]? = some (p45a n) := by
  have hc := p45_count n n (Nat.le_refl _)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨s, hs⟩ := p45_word_pre_add n d
  obtain ⟨s2, hs2⟩ := p45_places_pre s (word n) 1
  rw [← hs, ← hs2, List.getElem?_append_left (by omega)]
  unfold p45a
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

end A288308Corrected

open OMA.S_oeis_a288308 A288308Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a288308.main := by
  refine ⟨p45a, ?_, ?_⟩
  · intro n hn
    unfold isPosition
    rw [Filter.eventually_atTop]
    exact ⟨n, fun t ht => p45_stable n hn t ht⟩
  · intro n hn
    have h := p45_stable n (by omega) n (Nat.le_refl _)
    obtain ⟨h1, h2⟩ := p45_bound n n (p45a n) (by omega) hn h
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1' : (n : ℝ) < (p45a n : ℝ) := by exact_mod_cast h1
    have h2' : (p45a n : ℝ) < 3 * n := by exact_mod_cast h2
    constructor
    · have h3 : (p45a n : ℝ) / n < 3 := by
        rw [div_lt_iff₀ hn0]
        exact h2'
      linarith
    · have h3 : 1 < (p45a n : ℝ) / n := by
        rw [lt_div_iff₀ hn0]
        linarith
      linarith

