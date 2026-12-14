import OMAStatements.S_oeis_a288602

import Mathlib

/-!
# OEIS A288602: a(n)/n → 2 and -1/2 ≤ 2 - a(n)/n < 1

The iterates are 0 1 d_k 1 1 with d_0 = 00, d_1 = 0010, d_{k+2} = d_{k+1} 1 d_k 1. For the n-th one, a(n) = 2n + w with
2w ≤ n and w² ≤ 4n.
-/

namespace A288602Corrected
open OMA.S_oeis_a288602 Filter Topology

theorem p98_s00 (t : List Bool) :
    step (false :: false :: t) = false :: true :: false :: true :: step t := by
  rw [step]

theorem p98_s10 (t : List Bool) :
    step (true :: false :: t) = true :: false :: false :: true :: step t := by
  rw [step]

theorem p98_sb1 (b : Bool) (t : List Bool) : step (b :: true :: t) = b :: step (true :: t) := by
  cases b <;> simp [step]

theorem p98_s1 (b : Bool) : step [b] = [b] := by
  cases b <;> simp [step]

theorem p98_snil : step [] = [] := by
  simp [step]

theorem p98_split (v : List Bool) : ∀ (n : ℕ) (u : List Bool), u.length ≤ n →
    step (u ++ true :: v) = step u ++ step (true :: v) := by
  intro n
  induction n with
  | zero =>
    intro u hu
    have h0 : u = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hu)
    rw [h0, p98_snil]
    rfl
  | succ n ih =>
    intro u hu
    cases u with
    | nil =>
      rw [p98_snil]
      rfl
    | cons b u1 =>
      cases u1 with
      | nil =>
        rw [p98_s1]
        exact p98_sb1 b v
      | cons c u =>
        have hl : u.length ≤ n := by
          simp only [List.length_cons] at hu
          omega
        cases c with
        | true =>
          have h2 := ih (true :: u) (by simp only [List.length_cons] at hu ⊢; omega)
          show step (b :: true :: (u ++ true :: v)) = step (b :: true :: u) ++ step (true :: v)
          rw [p98_sb1, p98_sb1]
          rw [List.cons_append] at h2
          rw [h2]
          rfl
        | false =>
          have h2 := ih u hl
          cases b with
          | true =>
            show step (true :: false :: (u ++ true :: v)) =
              step (true :: false :: u) ++ step (true :: v)
            rw [p98_s10, p98_s10, h2]
            rfl
          | false =>
            show step (false :: false :: (u ++ true :: v)) =
              step (false :: false :: u) ++ step (true :: v)
            rw [p98_s00, p98_s00, h2]
            rfl

theorem p98_split' (u v : List Bool) :
    step (u ++ true :: v) = step u ++ step (true :: v) :=
  p98_split v u.length u (Nat.le_refl _)

def p98d : ℕ → List Bool
  | 0 => [false, false]
  | 1 => [false, false, true, false]
  | k + 2 => p98d (k + 1) ++ true :: (p98d k ++ [true])

theorem p98_d2 (k : ℕ) : p98d (k + 2) = p98d (k + 1) ++ true :: (p98d k ++ [true]) := by
  rw [p98d]

theorem p98_stepd : ∀ k : ℕ, step (true :: p98d k) = true :: p98d (k + 1) ∧
    step (true :: p98d (k + 1)) = true :: p98d (k + 2) := by
  intro k
  induction k with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih
    refine ⟨h1, ?_⟩
    have e : true :: p98d (k + 1 + 1) = (true :: p98d (k + 1)) ++ true :: (p98d k ++ [true]) := by
      rw [p98_d2 k]
      rfl
    have e2 : true :: (p98d k ++ [true]) = (true :: p98d k) ++ true :: [] := rfl
    rw [e, p98_split', h1, e2, p98_split', h0, p98_s1, p98_d2 (k + 1)]
    rfl

theorem p98_word : ∀ k : ℕ, word (k + 2) = false :: true :: (p98d k ++ [true, true]) := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    show step (word (k + 2)) = _
    have e : true :: (p98d k ++ [true, true]) = (true :: p98d k) ++ true :: [true] := rfl
    have e3 : step [true, true] = [true, true] := by decide
    rw [ih, p98_sb1, e, p98_split', (p98_stepd k).1, e3]
    rfl

theorem p98_cnt2 (k : ℕ) : (p98d (k + 2)).count true =
    (p98d (k + 1)).count true + (p98d k).count true + 2 := by
  rw [p98_d2, List.count_append, List.count_cons_self, List.count_append]
  have h : ([true] : List Bool).count true = 1 := rfl
  omega

theorem p98_len2 (k : ℕ) : (p98d (k + 2)).length =
    (p98d (k + 1)).length + (p98d k).length + 2 := by
  rw [p98_d2, List.length_append, List.length_cons, List.length_append]
  have h : ([true] : List Bool).length = 1 := rfl
  omega

theorem p98_bal : ∀ k : ℕ, (p98d k).length = 2 * (p98d k).count true + 2 ∧
    (p98d (k + 1)).length = 2 * (p98d (k + 1)).count true + 2 := by
  intro k
  induction k with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [p98_len2, p98_cnt2]
    omega

theorem p98_cge : ∀ k : ℕ, k ≤ (p98d k).count true ∧ k + 1 ≤ (p98d (k + 1)).count true := by
  intro k
  induction k with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [p98_cnt2]
    omega

theorem p98_cmono (k : ℕ) : (p98d k).count true ≤ (p98d (k + 1)).count true := by
  cases k with
  | zero => decide
  | succ k =>
    rw [p98_cnt2]
    omega

theorem p98_dpre (k : ℕ) : ∀ e : ℕ, ∃ s : List Bool, p98d (k + e) = p98d k ++ s := by
  intro e
  induction e with
  | zero => exact ⟨[], by simp⟩
  | succ e ih =>
    obtain ⟨s, hs⟩ := ih
    have h1 : ∃ s1 : List Bool, p98d (k + e + 1) = p98d (k + e) ++ s1 := by
      cases (k + e) with
      | zero => exact ⟨[true, false], rfl⟩
      | succ m => exact ⟨true :: (p98d m ++ [true]), p98_d2 m⟩
    obtain ⟨s1, hs1⟩ := h1
    refine ⟨s ++ s1, ?_⟩
    show p98d (k + e + 1) = _
    rw [hs1, hs, List.append_assoc]

def p98T : ℤ → ℤ → List Bool → Prop
  | _, _, [] => True
  | a, c, false :: w => p98T (a + 1) c w
  | a, c, true :: w =>
    (1 ≤ a ∧ 2 * a ≤ c + 4 ∧ a * a ≤ 4 * (c + 2)) ∧ p98T (a - 1) (c + 1) w

theorem p98_Tf (a c : ℤ) (w : List Bool) : p98T a c (false :: w) = p98T (a + 1) c w := rfl

theorem p98_Tt (a c : ℤ) (w : List Bool) : p98T a c (true :: w) =
    ((1 ≤ a ∧ 2 * a ≤ c + 4 ∧ a * a ≤ 4 * (c + 2)) ∧ p98T (a - 1) (c + 1) w) := rfl

theorem p98_Teq {a a' c c' : ℤ} {w : List Bool} (h : p98T a c w) (e1 : a = a') (e2 : c = c') :
    p98T a' c' w := e1 ▸ e2 ▸ h

theorem p98_Tapp : ∀ (u v : List Bool) (a c : ℤ), p98T a c u →
    p98T (a + (u.length : ℤ) - 2 * (u.count true : ℤ)) (c + (u.count true : ℤ)) v →
    p98T a c (u ++ v) := by
  intro u
  induction u with
  | nil =>
    intro v a c _ h
    exact p98_Teq h (by simp) (by simp)
  | cons b u ih =>
    intro v a c h1 h2
    cases b with
    | false =>
      rw [List.cons_append, p98_Tf]
      rw [p98_Tf] at h1
      apply ih v (a + 1) c h1
      apply p98_Teq h2
      · rw [List.length_cons, List.count_cons_of_ne (by decide)]
        push_cast
        ring
      · rw [List.count_cons_of_ne (by decide)]
    | true =>
      rw [List.cons_append, p98_Tt]
      rw [p98_Tt] at h1
      refine ⟨h1.1, ?_⟩
      apply ih v (a - 1) (c + 1) h1.2
      apply p98_Teq h2
      · rw [List.length_cons, List.count_cons_self]
        push_cast
        ring
      · rw [List.count_cons_self]
        push_cast
        ring

theorem p98_Tex : ∀ (u v : List Bool) (a c : ℤ), p98T a c (u ++ true :: v) →
    1 ≤ a + (u.length : ℤ) - 2 * (u.count true : ℤ) ∧
    2 * (a + (u.length : ℤ) - 2 * (u.count true : ℤ)) ≤ c + (u.count true : ℤ) + 4 ∧
    (a + (u.length : ℤ) - 2 * (u.count true : ℤ)) * (a + (u.length : ℤ) - 2 * (u.count true : ℤ))
      ≤ 4 * (c + (u.count true : ℤ) + 2) := by
  intro u
  induction u with
  | nil =>
    intro v a c h
    rw [List.nil_append, p98_Tt] at h
    have h1 := h.1
    simp only [List.length_nil, List.count_nil, Nat.cast_zero, mul_zero, sub_zero, add_zero]
    exact h1
  | cons b u ih =>
    intro v a c h
    cases b with
    | false =>
      rw [List.cons_append, p98_Tf] at h
      have h2 := ih v (a + 1) c h
      have eA : a + ((false :: u).length : ℤ) - 2 * ((false :: u).count true : ℤ) =
          a + 1 + (u.length : ℤ) - 2 * (u.count true : ℤ) := by
        rw [List.length_cons, List.count_cons_of_ne (by decide)]
        push_cast
        ring
      have eC : c + ((false :: u).count true : ℤ) = c + (u.count true : ℤ) := by
        rw [List.count_cons_of_ne (by decide)]
      rw [eA, eC]
      exact h2
    | true =>
      rw [List.cons_append, p98_Tt] at h
      have h2 := ih v (a - 1) (c + 1) h.2
      have eA : a + ((true :: u).length : ℤ) - 2 * ((true :: u).count true : ℤ) =
          a - 1 + (u.length : ℤ) - 2 * (u.count true : ℤ) := by
        rw [List.length_cons, List.count_cons_self]
        push_cast
        ring
      have eC : c + ((true :: u).count true : ℤ) = c + 1 + (u.count true : ℤ) := by
        rw [List.count_cons_self]
        push_cast
        ring
      rw [eA, eC]
      exact h2

theorem p98_Tshift : ∀ (w : List Bool) (a c D : ℤ), p98T a c w →
    c + (w.count true : ℤ) ≤ D → 2 ≤ D → p98T (a + 1) (c + D) w := by
  intro w
  induction w with
  | nil =>
    intro a c D _ _ _
    exact True.intro
  | cons b w ih =>
    intro a c D h hc hD
    cases b with
    | false =>
      rw [p98_Tf] at h ⊢
      rw [List.count_cons_of_ne (by decide)] at hc
      exact ih (a + 1) c D h hc hD
    | true =>
      rw [p98_Tt] at h ⊢
      rw [List.count_cons_self] at hc
      push_cast at hc
      obtain ⟨⟨h1, h2, h3⟩, hT⟩ := h
      have hw : (0 : ℤ) ≤ (w.count true : ℤ) := Int.natCast_nonneg _
      refine ⟨⟨by linarith, by linarith, by nlinarith⟩, ?_⟩
      exact p98_Teq (ih (a - 1) (c + 1) D hT (by linarith) hD) (by ring) (by ring)

theorem p98_S : ∀ k : ℕ, p98T 0 0 (p98d k) ∧ p98T 0 0 (p98d (k + 1)) := by
  intro k
  induction k with
  | zero =>
    constructor
    · exact True.intro
    · show ((1 : ℤ) ≤ 0 + 1 + 1 ∧ 2 * ((0 : ℤ) + 1 + 1) ≤ 0 + 4 ∧
        ((0 : ℤ) + 1 + 1) * (0 + 1 + 1) ≤ 4 * (0 + 2)) ∧ True
      norm_num
  | succ k ih =>
    obtain ⟨ih0, ih1⟩ := ih
    refine ⟨ih1, ?_⟩
    have hb := p98_bal k
    have hc := p98_cge k
    have hm := p98_cmono k
    have z0 : ((p98d k).length : ℤ) = 2 * ((p98d k).count true : ℤ) + 2 := by
      exact_mod_cast hb.1
    have z1 : ((p98d (k + 1)).length : ℤ) = 2 * ((p98d (k + 1)).count true : ℤ) + 2 := by
      exact_mod_cast hb.2
    have o1 : (1 : ℤ) ≤ ((p98d (k + 1)).count true : ℤ) := by
      exact_mod_cast (by omega : 1 ≤ (p98d (k + 1)).count true)
    have o0 : (0 : ℤ) ≤ ((p98d k).count true : ℤ) := Int.natCast_nonneg _
    have om : ((p98d k).count true : ℤ) ≤ ((p98d (k + 1)).count true : ℤ) := by
      exact_mod_cast hm
    rw [p98_d2]
    apply p98_Tapp _ _ 0 0 ih1
    have e1 : (0 : ℤ) + ((p98d (k + 1)).length : ℤ) - 2 * ((p98d (k + 1)).count true : ℤ) = 2 := by
      linarith
    rw [e1, zero_add, p98_Tt]
    refine ⟨⟨by norm_num, by linarith, by linarith⟩, ?_⟩
    have sh := p98_Tshift (p98d k) 0 0 (((p98d (k + 1)).count true : ℤ) + 1) ih0
      (by linarith) (by linarith)
    apply p98_Tapp _ _ _ _ (p98_Teq sh (by norm_num) (by ring))
    have e2 : (2 : ℤ) - 1 + ((p98d k).length : ℤ) - 2 * ((p98d k).count true : ℤ) = 3 := by
      linarith
    rw [e2, p98_Tt]
    exact ⟨⟨by norm_num, by linarith, by linarith⟩, True.intro⟩

theorem p98_places_len : ∀ (l : List Bool) (q : ℕ),
    (places true q l).length = l.count true := by
  intro l
  induction l with
  | nil =>
    intro q
    rfl
  | cons c cs ih =>
    intro q
    cases c
    · show (places true (q + 1) cs).length = (false :: cs).count true
      rw [ih, List.count_cons_of_ne (by decide)]
    · show (q :: places true (q + 1) cs).length = (true :: cs).count true
      rw [List.length_cons, ih, List.count_cons_self]

theorem p98_places_pre (t : List Bool) : ∀ (l : List Bool) (q : ℕ),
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

theorem p98_places_spec : ∀ (l : List Bool) (q i p : ℕ),
    (places true q l)[i]? = some p →
    ∃ u v : List Bool, l = u ++ true :: v ∧ u.count true = i ∧ p = q + u.length := by
  intro l
  induction l with
  | nil =>
    intro q i p h
    rw [show places true q [] = [] from rfl] at h
    exact absurd h (by simp)
  | cons c cs ih =>
    intro q i p h
    cases c
    · have h' : (places true (q + 1) cs)[i]? = some p := h
      obtain ⟨u, v, h1, h2, h3⟩ := ih (q + 1) i p h'
      refine ⟨false :: u, v, by rw [h1]; rfl, ?_, ?_⟩
      · rw [List.count_cons_of_ne (by decide), h2]
      · rw [List.length_cons]
        omega
    · have h' : (q :: places true (q + 1) cs)[i]? = some p := h
      rcases i with _ | i
      · rw [List.getElem?_cons_zero] at h'
        have hp := Option.some.inj h'
        exact ⟨[], cs, rfl, rfl, by simp [hp]⟩
      · rw [List.getElem?_cons_succ] at h'
        obtain ⟨u, v, h1, h2, h3⟩ := ih (q + 1) i p h'
        refine ⟨true :: u, v, by rw [h1]; rfl, ?_, ?_⟩
        · rw [List.count_cons_self, h2]
        · rw [List.length_cons]
          omega

def p98a (n : ℕ) : ℕ := ((places true 1 (false :: true :: p98d n))[n - 1]?).getD 0

theorem p98_count (n : ℕ) : n + 1 ≤ (false :: true :: p98d n).count true := by
  rw [List.count_cons_of_ne (by decide), List.count_cons_self]
  have h := (p98_cge n).1
  omega

theorem p98_get (n : ℕ) (hn : 1 ≤ n) :
    (places true 1 (false :: true :: p98d n))[n - 1]? = some (p98a n) := by
  have hc := p98_count n
  have hl := p98_places_len (false :: true :: p98d n) 1
  unfold p98a
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

theorem p98_stable (n : ℕ) (hn : 1 ≤ n) (t : ℕ) (ht : n + 2 ≤ t) :
    (places true 1 (word t))[n - 1]? = some (p98a n) := by
  have hc := p98_count n
  have hl := p98_places_len (false :: true :: p98d n) 1
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨s, hs⟩ := p98_dpre n e
  have hw : word (n + 2 + e) = (false :: true :: p98d n) ++ (s ++ [true, true]) := by
    have h : n + 2 + e = n + e + 2 := by ring
    rw [h, p98_word, hs]
    simp
  obtain ⟨s2, hs2⟩ := p98_places_pre (s ++ [true, true]) (false :: true :: p98d n) 1
  rw [hw, ← hs2, List.getElem?_append_left (by omega)]
  exact p98_get n hn

theorem p98_nat (n : ℕ) (hn : 1 ≤ n) : ∃ w : ℕ, p98a n = 2 * n + w ∧ 2 * w ≤ n ∧
    w * w ≤ 4 * n := by
  obtain ⟨u', v', e, hu, hp⟩ := p98_places_spec _ 1 (n - 1) (p98a n) (p98_get n hn)
  cases u' with
  | nil =>
    rw [List.nil_append] at e
    injection e with q1 q2
    exact absurd q1 (by decide)
  | cons x u1 =>
    cases u1 with
    | nil =>
      rw [List.cons_append, List.nil_append] at e
      injection e with q1 q2
      subst q1
      have h0 : ([false] : List Bool).count true = 0 := rfl
      rw [h0] at hu
      have hl : ([false] : List Bool).length = 1 := rfl
      rw [hl] at hp
      exact ⟨0, by omega, by omega, by omega⟩
    | cons y u =>
      rw [List.cons_append, List.cons_append] at e
      injection e with q1 q2
      injection q2 with q3 q4
      subst q1
      subst q3
      rw [List.count_cons_of_ne (by decide), List.count_cons_self] at hu
      rw [List.length_cons, List.length_cons] at hp
      have hS := (p98_S n).1
      rw [q4] at hS
      obtain ⟨t1, t2, t3⟩ := p98_Tex u v' 0 0 hS
      obtain ⟨w, hw⟩ : ∃ w : ℕ, u.length = 2 * u.count true + 1 + w :=
        ⟨u.length - (2 * u.count true + 1), by omega⟩
      have hwz : (u.length : ℤ) = 2 * (u.count true : ℤ) + 1 + (w : ℤ) := by exact_mod_cast hw
      have hnz : (n : ℤ) = (u.count true : ℤ) + 2 := by
        have : n = u.count true + 2 := by omega
        exact_mod_cast this
      refine ⟨w, by omega, by omega, ?_⟩
      have hz : (w : ℤ) * (w : ℤ) ≤ 4 * (n : ℤ) := by
        have hw0 : (0 : ℤ) ≤ (w : ℤ) := Int.natCast_nonneg _
        rw [hwz] at t3
        nlinarith
      exact_mod_cast hz

theorem p98_lim : Filter.Tendsto (fun n : ℕ => (p98a n : ℝ) / n) Filter.atTop (nhds 2) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / (ε * ε))
  refine ⟨K + 1, fun n hn => ?_⟩
  obtain ⟨w, h1, h2, h3⟩ := p98_nat n (by omega)
  have hKn : (K : ℝ) < n := by exact_mod_cast (by omega : K < n)
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (Nat.cast_nonneg K) hKn
  have r1 : (p98a n : ℝ) = 2 * n + w := by exact_mod_cast h1
  have r3 : (w : ℝ) * w ≤ 4 * n := by exact_mod_cast h3
  have r0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have he : (0 : ℝ) < ε * ε := by positivity
  rw [div_lt_iff₀ he] at hK
  have h4 : 4 < (n : ℝ) * (ε * ε) := lt_trans hK (mul_lt_mul_of_pos_right hKn he)
  have h4n := mul_lt_mul_of_pos_right h4 hnpos
  have r5 : (w : ℝ) < ε * n := by
    by_contra hcon
    have hcon' : ε * (n : ℝ) ≤ w := not_lt.mp hcon
    have hsq := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ ε * n) hcon'
    nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · have h : 2 ≤ (p98a n : ℝ) / n := by
      rw [le_div_iff₀ hnpos]
      linarith
    linarith
  · have h : (p98a n : ℝ) / n < 2 + ε := by
      rw [div_lt_iff₀ hnpos]
      nlinarith
    linarith

theorem p98_bounds (n : ℕ) (hn : 1 ≤ n) : -1/2 ≤ (2) - (p98a n : ℝ) / n ∧
    (2) - (p98a n : ℝ) / n < 1 := by
  obtain ⟨w, h1, h2, h3⟩ := p98_nat n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have r1 : (p98a n : ℝ) = 2 * n + w := by exact_mod_cast h1
  have r2 : 2 * (w : ℝ) ≤ n := by exact_mod_cast h2
  have r0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  constructor
  · have h : (p98a n : ℝ) / n ≤ 5 / 2 := by
      rw [div_le_iff₀ hnpos]
      linarith
    linarith
  · have h : 1 < (p98a n : ℝ) / n := by
      rw [lt_div_iff₀ hnpos]
      linarith
    linarith

end A288602Corrected

open OMA.S_oeis_a288602 A288602Corrected Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a288602.main := by
  refine ⟨p98a, ?_, p98_lim, p98_bounds⟩
  intro n hn
  unfold isPosition
  rw [Filter.eventually_atTop]
  exact ⟨n + 2, fun t ht => p98_stable n hn t ht⟩
