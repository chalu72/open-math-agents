import OMAStatements.S_oeis_a288169

import Mathlib

/-!
# OEIS A288169: -1 < 6 - a(n)/n < 3 for n >= 2

Every iterate is 001 followed by blocks a = 0001, b = 0000001, c = 00000001 and a short tail of zeros; a pass acts on the
blocks as a -> c, b -> aab, c -> aac. With e = #c - 3 #a and h = #a - 6 #b - 5 #c on prefixes of the block word, the
property e <= 3, h <= 3 is preserved, and it gives 4n - 1 <= a(n) <= 7n - 1 for n >= 2.
-/

namespace A288169Corrected
open OMA.S_oeis_a288169

theorem p41_ind (P : List Bool → Prop) (h0 : P []) (h1 : ∀ x, P [x])
    (h2 : ∀ x y l, P l → P (y :: l) → P (x :: y :: l)) : ∀ l, P l := by
  have h : ∀ l, P l ∧ ∀ x, P (x :: l) := by
    intro l
    induction l with
    | nil => exact ⟨h0, h1⟩
    | cons y t ih => exact ⟨ih.2 y, fun x => h2 x y t ih.1 (ih.2 y)⟩
  exact fun l => (h l).1

theorem p41_s00 (l : List Bool) :
    step (false :: false :: l) = false :: false :: true :: false :: step l := rfl

theorem p41_s01 (l : List Bool) :
    step (false :: true :: l) = false :: false :: false :: false :: step l := rfl

theorem p41_s1 (l : List Bool) : step (true :: l) = false :: false :: false :: step l := rfl

theorem p41_len : ∀ l : List Bool, l.length ≤ (step l).length := by
  refine p41_ind _ ?_ ?_ ?_
  · exact Nat.le_refl _
  · intro x
    cases x
    · exact Nat.le_refl _
    · show 1 ≤ 3
      omega
  · intro x y l ih1 ih2
    cases x
    · cases y
      · rw [p41_s00]
        simp only [List.length_cons]
        omega
      · rw [p41_s01]
        simp only [List.length_cons]
        omega
    · rw [p41_s1]
      simp only [List.length_cons] at ih2 ⊢
      omega

theorem p41_pre : ∀ l1 : List Bool, ∀ l2 : List Bool, l1 <+: l2 → step l1 <+: step l2 := by
  refine p41_ind _ ?_ ?_ ?_
  · intro l2 _
    exact List.nil_prefix
  · intro x l2 hp
    obtain ⟨t, rfl⟩ := hp
    cases x
    · rcases t with _ | ⟨y, t⟩
      · exact List.prefix_refl _
      · cases y
        · exact ⟨false :: true :: false :: step t, rfl⟩
        · exact ⟨false :: false :: false :: step t, rfl⟩
    · exact ⟨step t, rfl⟩
  · intro x y l ih1 ih2 l2 hp
    obtain ⟨t, rfl⟩ := hp
    cases x
    · obtain ⟨u, hu⟩ := ih1 (l ++ t) (List.prefix_append _ _)
      cases y
      · refine ⟨u, ?_⟩
        show false :: false :: true :: false :: (step l ++ u) =
          false :: false :: true :: false :: step (l ++ t)
        rw [hu]
      · refine ⟨u, ?_⟩
        show false :: false :: false :: false :: (step l ++ u) =
          false :: false :: false :: false :: step (l ++ t)
        rw [hu]
    · obtain ⟨u, hu⟩ := ih2 (y :: (l ++ t)) ⟨t, rfl⟩
      refine ⟨u, ?_⟩
      show false :: false :: false :: (step (y :: l) ++ u) =
        false :: false :: false :: step (y :: (l ++ t))
      rw [hu]

theorem p41_word_pre (t : ℕ) : word t <+: word (t + 1) := by
  induction t with
  | zero => exact ⟨[true, false], rfl⟩
  | succ t ih => exact p41_pre _ _ ih

theorem p41_word_pre_add (t d : ℕ) : word t <+: word (t + d) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (p41_word_pre (t + d))

theorem p41_word_len (t : ℕ) : 2 * t + 2 ≤ (word t).length := by
  induction t with
  | zero => exact Nat.le_refl 2
  | succ t ih =>
    have hp := p41_word_pre_add 0 t
    rw [Nat.zero_add] at hp
    obtain ⟨xs, hxs⟩ := hp
    have e : word t = false :: false :: xs := hxs.symm
    have h1 := p41_len xs
    show 2 * (t + 1) + 2 ≤ (step (word t)).length
    rw [e] at ih ⊢
    rw [p41_s00]
    simp only [List.length_cons] at ih ⊢
    omega

theorem p41_places_pre (t : List Bool) : ∀ (l : List Bool) (q : ℕ),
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

inductive P41B where
  | a : P41B
  | b : P41B
  | c : P41B

def p41bl : P41B → List Bool → List Bool
  | P41B.a, r => false :: false :: false :: true :: r
  | P41B.b, r => false :: false :: false :: false :: false :: false :: true :: r
  | P41B.c, r => false :: false :: false :: false :: false :: false :: false :: true :: r

def p41n : P41B → ℕ
  | P41B.a => 3
  | P41B.b => 6
  | P41B.c => 7

def p41enc : List P41B → List Bool → List Bool
  | [], r => r
  | x :: v, r => p41bl x (p41enc v r)

def p41pz : Bool → List Bool → List Bool
  | false, r => false :: false :: false :: false :: r
  | true, r => false :: false :: false :: false :: false :: r

def p41pb : Bool → P41B
  | false => P41B.b
  | true => P41B.c

def p41L : P41B → Bool
  | P41B.a => true
  | P41B.b => false
  | P41B.c => true

def p41P : P41B → List P41B
  | P41B.a => []
  | P41B.b => [P41B.a, P41B.a]
  | P41B.c => [P41B.a, P41B.a]

def p41im : Bool → List P41B → List P41B × Bool
  | q, [] => ([], q)
  | q, x :: v => (p41pb q :: (p41P x ++ (p41im (p41L x) v).1), (p41im (p41L x) v).2)

def p41fm : List P41B → List P41B
  | [] => []
  | x :: v => p41P x ++ p41pb (p41L x) :: p41fm v

def p41e : P41B → ℤ
  | P41B.a => -3
  | P41B.b => 0
  | P41B.c => 1

def p41h : P41B → ℤ
  | P41B.a => 1
  | P41B.b => -6
  | P41B.c => -5

def p41gd : ℤ → ℤ → List P41B → Prop
  | _, _, [] => True
  | E, H, x :: l => E + p41e x ≤ 3 ∧ H + p41h x ≤ 3 ∧ p41gd (E + p41e x) (H + p41h x) l

def p41T (r : List Bool) : Prop :=
  r = [false] ∨ r = [false, false] ∨ r = [false, false, false, false, false] ∨
    r = [false, false, false, false, false, false]

def p41Inv (w : List Bool) : Prop :=
  ∃ v r, w = false :: false :: true :: p41enc v r ∧ p41gd 0 0 v ∧ p41T r

theorem p41_enc_app : ∀ (u w : List P41B) (r : List Bool),
    p41enc (u ++ w) r = p41enc u (p41enc w r) := by
  intro u
  induction u with
  | nil =>
    intro w r
    rfl
  | cons x u ih =>
    intro w r
    show p41bl x (p41enc (u ++ w) r) = p41bl x (p41enc u (p41enc w r))
    rw [ih]

theorem p41_sb (q : Bool) (x : P41B) (rest : List Bool) :
    p41pz q (step (p41bl x rest)) = p41enc (p41pb q :: p41P x) (p41pz (p41L x) (step rest)) := by
  cases q <;> cases x <;> rfl

theorem p41_im_step : ∀ (v : List P41B) (q : Bool) (r : List Bool),
    p41pz q (step (p41enc v r)) = p41enc (p41im q v).1 (p41pz (p41im q v).2 (step r)) := by
  intro v
  induction v with
  | nil =>
    intro q r
    rfl
  | cons x v ih =>
    intro q r
    show p41pz q (step (p41bl x (p41enc v r))) =
      p41enc ((p41pb q :: p41P x) ++ (p41im (p41L x) v).1) (p41pz (p41im (p41L x) v).2 (step r))
    rw [p41_sb, ih, p41_enc_app]

theorem p41_im_eq : ∀ (v : List P41B) (q : Bool),
    (p41im q v).1 ++ [p41pb (p41im q v).2] = p41pb q :: p41fm v := by
  intro v
  induction v with
  | nil =>
    intro q
    rfl
  | cons x v ih =>
    intro q
    show p41pb q :: ((p41P x ++ (p41im (p41L x) v).1) ++ [p41pb (p41im (p41L x) v).2]) =
      p41pb q :: (p41P x ++ p41pb (p41L x) :: p41fm v)
    rw [List.append_assoc, ih]

theorem p41_tail (q : Bool) (r : List Bool) (h : p41T r) :
    ∃ u r', p41pz q (step r) = p41enc u r' ∧ p41T r' ∧ u <+: [p41pb q, P41B.a, P41B.a] := by
  rcases h with rfl | rfl | rfl | rfl
  · cases q
    · exact ⟨[], [false, false, false, false, false], rfl, Or.inr (Or.inr (Or.inl rfl)),
        List.nil_prefix⟩
    · exact ⟨[], [false, false, false, false, false, false], rfl, Or.inr (Or.inr (Or.inr rfl)),
        List.nil_prefix⟩
  · cases q
    · exact ⟨[P41B.b], [false], rfl, Or.inl rfl, ⟨[P41B.a, P41B.a], rfl⟩⟩
    · exact ⟨[P41B.c], [false], rfl, Or.inl rfl, ⟨[P41B.a, P41B.a], rfl⟩⟩
  · cases q
    · exact ⟨[P41B.b, P41B.a], [false, false], rfl, Or.inr (Or.inl rfl), ⟨[P41B.a], rfl⟩⟩
    · exact ⟨[P41B.c, P41B.a], [false, false], rfl, Or.inr (Or.inl rfl), ⟨[P41B.a], rfl⟩⟩
  · cases q
    · exact ⟨[P41B.b, P41B.a, P41B.a], [false], rfl, Or.inl rfl, ⟨[], rfl⟩⟩
    · exact ⟨[P41B.c, P41B.a, P41B.a], [false], rfl, Or.inl rfl, ⟨[], rfl⟩⟩

theorem p41_gd_pre : ∀ (l1 l2 : List P41B) (E H : ℤ), p41gd E H (l1 ++ l2) → p41gd E H l1 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 E H _
    exact True.intro
  | cons x l1 ih =>
    intro l2 E H h
    have h' : E + p41e x ≤ 3 ∧ H + p41h x ≤ 3 ∧
      p41gd (E + p41e x) (H + p41h x) (l1 ++ l2) := h
    show E + p41e x ≤ 3 ∧ H + p41h x ≤ 3 ∧ p41gd (E + p41e x) (H + p41h x) l1
    exact ⟨h'.1, h'.2.1, ih l2 _ _ h'.2.2⟩

theorem p41_tr : ∀ (v : List P41B) (E H E' H' : ℤ), p41gd E H v → E' ≤ H → H ≤ 3 → H' ≤ -6 →
    p41gd E' H' (p41fm v ++ [P41B.a, P41B.a]) := by
  intro v
  induction v with
  | nil =>
    intro E H E' H' _ hE hH hH'
    show E' + -3 ≤ 3 ∧ H' + 1 ≤ 3 ∧ E' + -3 + -3 ≤ 3 ∧ H' + 1 + 1 ≤ 3 ∧ True
    exact ⟨by omega, by omega, by omega, by omega, True.intro⟩
  | cons x v ih =>
    intro E H E' H' hg hE hH hH'
    cases x
    · have g : E + -3 ≤ 3 ∧ H + 1 ≤ 3 ∧ p41gd (E + -3) (H + 1) v := hg
      have i := ih (E + -3) (H + 1) (E' + 1) (H' + -5) g.2.2 (by omega) (by omega) (by omega)
      show E' + 1 ≤ 3 ∧ H' + -5 ≤ 3 ∧
        p41gd (E' + 1) (H' + -5) (p41fm v ++ [P41B.a, P41B.a])
      exact ⟨by omega, by omega, i⟩
    · have g : E + 0 ≤ 3 ∧ H + -6 ≤ 3 ∧ p41gd (E + 0) (H + -6) v := hg
      have i := ih (E + 0) (H + -6) (E' + -3 + -3 + 0) (H' + 1 + 1 + -6) g.2.2
        (by omega) (by omega) (by omega)
      show E' + -3 ≤ 3 ∧ H' + 1 ≤ 3 ∧ E' + -3 + -3 ≤ 3 ∧ H' + 1 + 1 ≤ 3 ∧
        E' + -3 + -3 + 0 ≤ 3 ∧ H' + 1 + 1 + -6 ≤ 3 ∧
        p41gd (E' + -3 + -3 + 0) (H' + 1 + 1 + -6) (p41fm v ++ [P41B.a, P41B.a])
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, i⟩
    · have g : E + 1 ≤ 3 ∧ H + -5 ≤ 3 ∧ p41gd (E + 1) (H + -5) v := hg
      have i := ih (E + 1) (H + -5) (E' + -3 + -3 + 1) (H' + 1 + 1 + -5) g.2.2
        (by omega) (by omega) (by omega)
      show E' + -3 ≤ 3 ∧ H' + 1 ≤ 3 ∧ E' + -3 + -3 ≤ 3 ∧ H' + 1 + 1 ≤ 3 ∧
        E' + -3 + -3 + 1 ≤ 3 ∧ H' + 1 + 1 + -5 ≤ 3 ∧
        p41gd (E' + -3 + -3 + 1) (H' + 1 + 1 + -5) (p41fm v ++ [P41B.a, P41B.a])
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, i⟩

theorem p41_inv_step (w : List Bool) (h : p41Inv w) : p41Inv (step w) := by
  obtain ⟨v, r, rfl, hg, hT⟩ := h
  have h1 : step (false :: false :: true :: p41enc v r) =
      false :: false :: true :: p41pz false (step (p41enc v r)) := rfl
  obtain ⟨u, r', hu, hT', hpre⟩ := p41_tail (p41im false v).2 r hT
  refine ⟨(p41im false v).1 ++ u, r', ?_, ?_, hT'⟩
  · rw [h1, p41_im_step, hu, p41_enc_app]
  · obtain ⟨s, hs⟩ := hpre
    apply p41_gd_pre ((p41im false v).1 ++ u) s 0 0
    rw [List.append_assoc, hs]
    have e : (p41im false v).1 ++ [p41pb (p41im false v).2, P41B.a, P41B.a] =
        ((p41im false v).1 ++ [p41pb (p41im false v).2]) ++ [P41B.a, P41B.a] := by
      rw [List.append_assoc]
      rfl
    rw [e, p41_im_eq]
    show (0 : ℤ) + 0 ≤ 3 ∧ (0 : ℤ) + -6 ≤ 3 ∧
      p41gd (0 + 0) (0 + -6) (p41fm v ++ [P41B.a, P41B.a])
    exact ⟨by omega, by omega, p41_tr v 0 0 (0 + 0) (0 + -6) hg (by omega) (by omega) (by omega)⟩

theorem p41_inv_word (t : ℕ) (ht : 1 ≤ t) : p41Inv (word t) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  clear ht
  induction k with
  | zero => exact ⟨[], [false], rfl, True.intro, Or.inl rfl⟩
  | succ k ih => exact p41_inv_step _ ih

theorem p41_places_bl (x : P41B) (q : ℕ) (rest : List Bool) :
    places true q (p41bl x rest) = (q + p41n x) :: places true (q + p41n x + 1) rest := by
  cases x <;> rfl

theorem p41_nx (x : P41B) : 3 ≤ p41n x ∧ (p41n x : ℤ) + 1 - 7 = p41e x := by
  cases x
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩

theorem p41_T_nil (r : List Bool) (h : p41T r) : ∀ q, places true q r = [] := by
  rcases h with rfl | rfl | rfl | rfl <;> intro q <;> rfl

theorem p41_T_len (r : List Bool) (h : p41T r) : r.length ≤ 6 := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem p41_pos (r : List Bool) (hr : ∀ q, places true q r = []) :
    ∀ (v : List P41B) (E H : ℤ), p41gd E H v → ∀ (i p q : ℕ),
      (places true q (p41enc v r))[i]? = some p →
      q + 4 * (i + 1) ≤ p + 1 ∧ (p : ℤ) + 1 ≤ (q : ℤ) + 7 * ((i : ℤ) + 1) + 3 - E := by
  intro v
  induction v with
  | nil =>
    intro E H _ i p q h
    rw [show p41enc [] r = r from rfl, hr q] at h
    exact absurd h (by simp)
  | cons x v ih =>
    intro E H hg i p q h
    have g : E + p41e x ≤ 3 ∧ H + p41h x ≤ 3 ∧ p41gd (E + p41e x) (H + p41h x) v := hg
    obtain ⟨hn1, hn2⟩ := p41_nx x
    rw [show p41enc (x :: v) r = p41bl x (p41enc v r) from rfl, p41_places_bl] at h
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero] at h
      have hp := Option.some.inj h
      have g1 := g.1
      constructor
      · omega
      · omega
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      have i2 := ih (E + p41e x) (H + p41h x) g.2.2 i p (q + p41n x + 1) h
      obtain ⟨i3, i4⟩ := i2
      constructor
      · omega
      · push_cast at i4 ⊢
        omega

theorem p41_bound (w : List Bool) (hw : p41Inv w) (n p : ℕ) (hn : 2 ≤ n)
    (h : (places true 1 w)[n - 1]? = some p) : 3 * n < p ∧ p < 7 * n := by
  obtain ⟨v, r, rfl, hg, hT⟩ := hw
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
  have e : i + 2 - 1 = i + 1 := by omega
  have e2 : places true 1 (false :: false :: true :: p41enc v r) =
      3 :: places true 4 (p41enc v r) := rfl
  rw [e, e2, List.getElem?_cons_succ] at h
  obtain ⟨h1, h2⟩ := p41_pos r (p41_T_nil r hT) v 0 0 hg i p 4 h
  constructor
  · omega
  · push_cast at h2
    omega

theorem p41_enc_len : ∀ (v : List P41B) (r : List Bool),
    (p41enc v r).length ≤ 8 * v.length + r.length := by
  intro v
  induction v with
  | nil =>
    intro r
    show r.length ≤ 8 * 0 + r.length
    omega
  | cons x v ih =>
    intro r
    have h1 := ih r
    show (p41bl x (p41enc v r)).length ≤ 8 * (v.length + 1) + r.length
    cases x
    · show (p41enc v r).length + 4 ≤ 8 * (v.length + 1) + r.length
      omega
    · show (p41enc v r).length + 7 ≤ 8 * (v.length + 1) + r.length
      omega
    · show (p41enc v r).length + 8 ≤ 8 * (v.length + 1) + r.length
      omega

theorem p41_pl_len : ∀ (v : List P41B) (r : List Bool) (q : ℕ),
    v.length ≤ (places true q (p41enc v r)).length := by
  intro v
  induction v with
  | nil =>
    intro r q
    exact Nat.zero_le _
  | cons x v ih =>
    intro r q
    have h1 := ih r (q + p41n x + 1)
    rw [show p41enc (x :: v) r = p41bl x (p41enc v r) from rfl, p41_places_bl]
    simp only [List.length_cons]
    omega

theorem p41_count (t n : ℕ) (ht : 4 * n + 4 ≤ t) : n ≤ (places true 1 (word t)).length := by
  obtain ⟨v, r, hw, _, hT⟩ := p41_inv_word t (by omega)
  have h1 := p41_word_len t
  have h2 := p41_enc_len v r
  have h3 := p41_T_len r hT
  have h4 := p41_pl_len v r 4
  have e2 : places true 1 (false :: false :: true :: p41enc v r) =
      3 :: places true 4 (p41enc v r) := rfl
  rw [hw] at h1 ⊢
  rw [e2]
  simp only [List.length_cons] at h1 ⊢
  omega

def p41a (n : ℕ) : ℕ := ((places true 1 (word (4 * n + 4)))[n - 1]?).getD 0

theorem p41_stable (n : ℕ) (hn : 1 ≤ n) (t : ℕ) (ht : 4 * n + 4 ≤ t) :
    (places true 1 (word t))[n - 1]? = some (p41a n) := by
  have hc := p41_count (4 * n + 4) n (Nat.le_refl _)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨s, hs⟩ := p41_word_pre_add (4 * n + 4) d
  obtain ⟨s2, hs2⟩ := p41_places_pre s (word (4 * n + 4)) 1
  rw [← hs, ← hs2, List.getElem?_append_left (by omega)]
  unfold p41a
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

end A288169Corrected

open OMA.S_oeis_a288169 A288169Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a288169.main := by
  refine ⟨p41a, ?_, ?_⟩
  · intro n hn
    unfold isPosition
    rw [Filter.eventually_atTop]
    exact ⟨4 * n + 4, fun t ht => p41_stable n hn t ht⟩
  · intro n hn
    have h := p41_stable n (by omega) (4 * n + 4) (Nat.le_refl _)
    obtain ⟨h1, h2⟩ := p41_bound _ (p41_inv_word (4 * n + 4) (by omega)) n (p41a n) hn h
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1' : (3 : ℝ) * n < (p41a n : ℝ) := by exact_mod_cast h1
    have h2' : (p41a n : ℝ) < 7 * n := by exact_mod_cast h2
    constructor
    · have h3 : (p41a n : ℝ) / n < 7 := by
        rw [div_lt_iff₀ hn0]
        exact h2'
      linarith
    · have h3 : 3 < (p41a n : ℝ) / n := by
        rw [lt_div_iff₀ hn0]
        exact h1'
      linarith

