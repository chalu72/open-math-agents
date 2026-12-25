import OMAStatements.S_mo_486794

import Mathlib

/-!
# Q-equivalent skew tableaux stay Q-equivalent under an inward slide and vacate the same cell

The statement is Lemma 2 of Appendix A.3 of Fulton's Young Tableaux. The proof here uses crystal operators on
the word of row labels; it does not standardise and does not compare the two slide routes.
Rows are labelled from the bottom (bottom row = label 0). For a filling t let E(t) be the list of pairs
(label, value) in the order of the reading word, and u(t) the list of labels after sorting the pairs by
(value, label).
(I) Symmetry (`p338_sym`): the insertion tableau of u(t) is the recording tableau of the reading word with each
    new box labelled by its row label. So two fillings of the same shape have the same `recordFrom` iff u(t), u(h)
    have the same insertion tableau (`p338_ext_inj` for the converse).
(II) Words with the same insertion tableau are Knuth equivalent (`p338_knuth_of_ins_eq`), and Knuth equivalent
    words have the same insertion tableau (`p338_ins_eq_of_knuth`).
(III) For a letter a let M_a(w) be the maximum over prefixes of #a − #(a+1), and f_a the operator replacing the
    a at the first position where the maximum is attained by a + 1. M_a is a Knuth invariant and f_a respects
    Knuth equivalence (`p338_M_knuth`, `p338_f_knuth`, `p338_Phi_knuth`).
(IV) The slide, followed step by step on the filling with a hole: an east step leaves the multiset of pairs
    unchanged; a south step moves one pair one label up, and on u it is exactly f_a, applied when M_a reaches a
    threshold that depends only on the shape and the hole; the slide stops exactly when the threshold is not
    reached (`p338_south_step`, `p338_stop_step`, `p338_slide_aux`).
Hence both fillings step south in the same rows and vacate the same cell, and the label words of the slid
fillings are again Knuth equivalent, which by (I) and (II) gives equal `recordFrom` (`p338_final`).
-/

namespace Mo486794Corrected
open OMA.S_mo_486794

/-! Module A: insertion basics -/

theorem p338_bump_nil (x : ℕ) : OMA.S_mo_486794.bump x [] = ([x], none) := rfl

theorem p338_bump_cons_lt (x y : ℕ) (ys : List ℕ) (h : x < y) :
    OMA.S_mo_486794.bump x (y :: ys) = (x :: ys, some y) := by
  simp only [OMA.S_mo_486794.bump, if_pos h]

theorem p338_bump_cons_ge (x y : ℕ) (ys : List ℕ) (h : ¬ x < y) :
    OMA.S_mo_486794.bump x (y :: ys) =
      (y :: (OMA.S_mo_486794.bump x ys).1, (OMA.S_mo_486794.bump x ys).2) := by
  simp only [OMA.S_mo_486794.bump, if_neg h]

theorem p338_insertRow_nil (x : ℕ) : OMA.S_mo_486794.insertRow x [] = ([[x]], 0) := rfl

theorem p338_insertRow_none (x : ℕ) (r : List ℕ) (rs : List (List ℕ))
    (h : (OMA.S_mo_486794.bump x r).2 = none) :
    OMA.S_mo_486794.insertRow x (r :: rs) = ((OMA.S_mo_486794.bump x r).1 :: rs, 0) := by
  simp only [OMA.S_mo_486794.insertRow, h]

theorem p338_insertRow_some (x y : ℕ) (r : List ℕ) (rs : List (List ℕ))
    (h : (OMA.S_mo_486794.bump x r).2 = some y) :
    OMA.S_mo_486794.insertRow x (r :: rs) =
      ((OMA.S_mo_486794.bump x r).1 :: (OMA.S_mo_486794.insertRow y rs).1,
        (OMA.S_mo_486794.insertRow y rs).2 + 1) := by
  simp only [OMA.S_mo_486794.insertRow, h]

theorem p338_recordFrom_cons (rs : List (List ℕ)) (x : ℕ) (xs : List ℕ) :
    OMA.S_mo_486794.recordFrom rs (x :: xs) =
      (OMA.S_mo_486794.insertRow x rs).2 ::
        OMA.S_mo_486794.recordFrom (OMA.S_mo_486794.insertRow x rs).1 xs := rfl

/-- `bump` returns `none` iff no entry is larger; then the letter is appended. -/
theorem p338_bump_none (x : ℕ) : ∀ (r : List ℕ), (OMA.S_mo_486794.bump x r).2 = none →
    (OMA.S_mo_486794.bump x r).1 = r ++ [x] ∧ ∀ e ∈ r, e ≤ x := by
  intro r
  induction r with
  | nil => intro _; exact ⟨rfl, by simp⟩
  | cons y ys ih =>
    intro h
    by_cases hxy : x < y
    · rw [p338_bump_cons_lt x y ys hxy] at h; exact absurd h (by simp)
    · rw [p338_bump_cons_ge x y ys hxy] at h ⊢
      obtain ⟨h1, h2⟩ := ih h
      refine ⟨by simp only [h1, List.cons_append], ?_⟩
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact Nat.le_of_not_lt hxy
      · exact h2 e he

theorem p338_bump_all_le (x : ℕ) : ∀ (r : List ℕ), (∀ e ∈ r, e ≤ x) →
    OMA.S_mo_486794.bump x r = (r ++ [x], none) := by
  intro r
  induction r with
  | nil => intro _; rfl
  | cons y ys ih =>
    intro h
    have hy : ¬ x < y := Nat.not_lt.2 (h y (List.mem_cons_self))
    rw [p338_bump_cons_ge x y ys hy, ih (fun e he => h e (List.mem_cons_of_mem _ he))]
    rfl

/-- If `bump` returns `some y`: `y` is an entry, `x < y`, and the new row consists of `x` and old entries. -/
theorem p338_bump_some (x : ℕ) : ∀ (r : List ℕ) (y : ℕ), (OMA.S_mo_486794.bump x r).2 = some y →
    y ∈ r ∧ x < y ∧ (∀ e ∈ (OMA.S_mo_486794.bump x r).1, e = x ∨ e ∈ r) := by
  intro r
  induction r with
  | nil => intro y h; exact absurd h (by simp [OMA.S_mo_486794.bump])
  | cons z zs ih =>
    intro y h
    by_cases hxz : x < z
    · rw [p338_bump_cons_lt x z zs hxz] at h ⊢
      have hzy : z = y := by simpa using h
      subst hzy
      refine ⟨List.mem_cons_self, hxz, ?_⟩
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ he)
    · rw [p338_bump_cons_ge x z zs hxz] at h ⊢
      obtain ⟨h1, h2, h3⟩ := ih y h
      refine ⟨List.mem_cons_of_mem _ h1, h2, ?_⟩
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact Or.inr List.mem_cons_self
      · rcases h3 e he with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)

theorem p338_bump_mem (x : ℕ) : ∀ (r : List ℕ) (e : ℕ), e ∈ (OMA.S_mo_486794.bump x r).1 → e = x ∨ e ∈ r := by
  intro r
  induction r with
  | nil => intro e he; exact Or.inl (by simpa [OMA.S_mo_486794.bump] using he)
  | cons z zs ih =>
    intro e he
    by_cases hxz : x < z
    · rw [p338_bump_cons_lt x z zs hxz] at he
      rcases List.mem_cons.1 he with rfl | he
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ he)
    · rw [p338_bump_cons_ge x z zs hxz] at he
      rcases List.mem_cons.1 he with rfl | he
      · exact Or.inr List.mem_cons_self
      · rcases ih e he with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)

theorem p338_bump_append_le (x : ℕ) (S : List ℕ) : ∀ (A : List ℕ), (∀ e ∈ A, e ≤ x) →
    OMA.S_mo_486794.bump x (A ++ S) =
      (A ++ (OMA.S_mo_486794.bump x S).1, (OMA.S_mo_486794.bump x S).2) := by
  intro A
  induction A with
  | nil => intro _; rfl
  | cons y ys ih =>
    intro h
    have hy : ¬ x < y := Nat.not_lt.2 (h y List.mem_cons_self)
    rw [List.cons_append, p338_bump_cons_ge x y (ys ++ S) hy,
      ih (fun e he => h e (List.mem_cons_of_mem _ he))]
    rfl

theorem p338_bump_append_some (x : ℕ) (S : List ℕ) : ∀ (r : List ℕ) (z : ℕ),
    (OMA.S_mo_486794.bump x r).2 = some z →
    OMA.S_mo_486794.bump x (r ++ S) = ((OMA.S_mo_486794.bump x r).1 ++ S, some z) := by
  intro r
  induction r with
  | nil => intro z h; exact absurd h (by simp [OMA.S_mo_486794.bump])
  | cons y ys ih =>
    intro z h
    by_cases hxy : x < y
    · rw [p338_bump_cons_lt x y ys hxy] at h ⊢
      rw [List.cons_append, p338_bump_cons_lt x y (ys ++ S) hxy]
      have hyz : y = z := by simpa using h
      rw [hyz]; rfl
    · rw [p338_bump_cons_ge x y ys hxy] at h ⊢
      rw [List.cons_append, p338_bump_cons_ge x y (ys ++ S) hxy, ih z h]
      rfl

def p338_ins : List (List ℕ) → List ℕ → List (List ℕ)
  | T, [] => T
  | T, x :: xs => p338_ins (OMA.S_mo_486794.insertRow x T).1 xs

def p338_addEnd (v : ℕ) : ℕ → List (List ℕ) → List (List ℕ)
  | _, [] => [[v]]
  | 0, r :: rs => (r ++ [v]) :: rs
  | k+1, r :: rs => r :: p338_addEnd v k rs

def p338_H (v : ℕ) : ℕ → List (List ℕ) → Prop
  | 0, T => ∀ r ∈ T, ∀ e ∈ r, e ≤ v
  | _+1, [] => False
  | k+1, r :: rs => (∀ e ∈ r, e < v) ∧ p338_H v k rs

theorem p338_H_zero (v : ℕ) (T : List (List ℕ)) : p338_H v 0 T ↔ ∀ r ∈ T, ∀ e ∈ r, e ≤ v := by
  cases T <;> simp only [p338_H]

theorem p338_H_succ_nil (v k : ℕ) : ¬ p338_H v (k+1) [] := by
  simp only [p338_H, not_false_eq_true]

theorem p338_H_succ_cons (v k : ℕ) (r : List ℕ) (rs : List (List ℕ)) :
    p338_H v (k+1) (r :: rs) ↔ (∀ e ∈ r, e < v) ∧ p338_H v k rs := by
  simp only [p338_H]

theorem p338_H_le (v : ℕ) : ∀ (k : ℕ) (T : List (List ℕ)), p338_H v k T → ∀ r ∈ T, ∀ e ∈ r, e ≤ v := by
  intro k
  induction k with
  | zero => intro T h; exact (p338_H_zero v T).1 h
  | succ k ih =>
    intro T h
    cases T with
    | nil => exact absurd h (p338_H_succ_nil v k)
    | cons r rs =>
      rw [p338_H_succ_cons] at h
      intro r' hr' e he
      rcases List.mem_cons.1 hr' with rfl | hr'
      · exact Nat.le_of_lt (h.1 e he)
      · exact ih rs h.2 r' hr' e he

theorem p338_insertRow_le (v : ℕ) : ∀ (T : List (List ℕ)) (x : ℕ), x ≤ v →
    (∀ r ∈ T, ∀ e ∈ r, e ≤ v) → ∀ r ∈ (OMA.S_mo_486794.insertRow x T).1, ∀ e ∈ r, e ≤ v := by
  intro T
  induction T with
  | nil =>
    intro x hx _ r hr e he
    rw [p338_insertRow_nil] at hr
    have : r = [x] := by simpa using hr
    subst this
    have : e = x := by simpa using he
    rw [this]; exact hx
  | cons r0 rs ih =>
    intro x hx hT r hr e he
    have hb : ∀ e ∈ (OMA.S_mo_486794.bump x r0).1, e ≤ v := by
      intro e he
      rcases p338_bump_mem x r0 e he with h | h
      · rw [h]; exact hx
      · exact hT r0 List.mem_cons_self e h
    cases hbo : (OMA.S_mo_486794.bump x r0).2 with
    | none =>
      rw [p338_insertRow_none x r0 rs hbo] at hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact hb e he
      · exact hT r (List.mem_cons_of_mem _ hr) e he
    | some y =>
      rw [p338_insertRow_some x y r0 rs hbo] at hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact hb e he
      · have hy : y ≤ v := hT r0 List.mem_cons_self y (p338_bump_some x r0 y hbo).1
        exact ih y hy (fun r' hr' => hT r' (List.mem_cons_of_mem _ hr')) r hr e he

/-- A1: a letter that is at least every entry is appended to the first row. -/
theorem p338_insertRow_max (v : ℕ) (T : List (List ℕ)) (h : p338_H v 0 T) :
    OMA.S_mo_486794.insertRow v T = (p338_addEnd v 0 T, 0) := by
  cases T with
  | nil => rfl
  | cons r rs =>
    rw [p338_H_zero] at h
    have hb := p338_bump_all_le v r (h r List.mem_cons_self)
    rw [p338_insertRow_none v r rs (by rw [hb]), hb]
    rfl

/-- A2 (BUMPMAX). -/
theorem p338_bumpmax (v : ℕ) : ∀ (T : List (List ℕ)) (k y : ℕ), y < v → p338_H v k T →
    OMA.S_mo_486794.insertRow y (p338_addEnd v k T) =
      (p338_addEnd v (if (OMA.S_mo_486794.insertRow y T).2 = k then k+1 else k)
        (OMA.S_mo_486794.insertRow y T).1,
       if (OMA.S_mo_486794.insertRow y T).2 = k then k+1 else (OMA.S_mo_486794.insertRow y T).2) ∧
    p338_H v (if (OMA.S_mo_486794.insertRow y T).2 = k then k+1 else k)
      (OMA.S_mo_486794.insertRow y T).1 := by
  intro T
  induction T with
  | nil =>
    intro k y hy h
    cases k with
    | zero =>
      have e1 : OMA.S_mo_486794.insertRow y (p338_addEnd v 0 []) = ([[y], [v]], 1) := by
        have hb : OMA.S_mo_486794.bump y [v] = ([y], some v) := p338_bump_cons_lt y v [] hy
        have := p338_insertRow_some y v [v] [] (by rw [hb])
        rw [hb] at this
        exact this
      rw [e1, p338_insertRow_nil]
      refine ⟨rfl, ?_⟩
      show p338_H v 1 [[y]]
      rw [p338_H_succ_cons, p338_H_zero]
      refine ⟨?_, by simp⟩
      intro e he
      have : e = y := by simpa using he
      rw [this]; exact hy
    | succ k => exact absurd h (p338_H_succ_nil v k)
  | cons r rs ih =>
    intro k y hy h
    have hle := p338_H_le v k (r :: rs) h
    cases k with
    | zero =>
      cases hbo : (OMA.S_mo_486794.bump y r).2 with
      | none =>
        obtain ⟨hb1, hb2⟩ := p338_bump_none y r hbo
        have e0 : OMA.S_mo_486794.insertRow y (r :: rs) = ((r ++ [y]) :: rs, 0) := by
          rw [p338_insertRow_none y r rs hbo, hb1]
        have hbv : OMA.S_mo_486794.bump y (r ++ [v]) = (r ++ [y], some v) := by
          rw [p338_bump_append_le y [v] r hb2, p338_bump_cons_lt y v [] hy]
        have hrs : p338_H v 0 rs := by
          rw [p338_H_zero]
          exact fun r' hr' => hle r' (List.mem_cons_of_mem _ hr')
        have e1 : OMA.S_mo_486794.insertRow y (p338_addEnd v 0 (r :: rs)) =
            ((r ++ [y]) :: p338_addEnd v 0 rs, 1) := by
          have := p338_insertRow_some y v (r ++ [v]) rs (by rw [hbv])
          rw [hbv, p338_insertRow_max v rs hrs] at this
          exact this
        rw [e1, e0]
        refine ⟨rfl, ?_⟩
        show p338_H v 1 ((r ++ [y]) :: rs)
        rw [p338_H_succ_cons]
        refine ⟨?_, hrs⟩
        intro e he
        rcases List.mem_append.1 he with he | he
        · exact Nat.lt_of_le_of_lt (hb2 e he) hy
        · have : e = y := by simpa using he
          rw [this]; exact hy
      | some z =>
        have hbs := p338_bump_some y r z hbo
        have e0 := p338_insertRow_some y z r rs hbo
        have hbv := p338_bump_append_some y [v] r z hbo
        have e1 : OMA.S_mo_486794.insertRow y (p338_addEnd v 0 (r :: rs)) =
            (((OMA.S_mo_486794.bump y r).1 ++ [v]) :: (OMA.S_mo_486794.insertRow z rs).1,
              (OMA.S_mo_486794.insertRow z rs).2 + 1) := by
          have := p338_insertRow_some y z (r ++ [v]) rs (by rw [hbv])
          rw [hbv] at this
          exact this
        rw [e1, e0]
        have hne : ¬ ((OMA.S_mo_486794.insertRow z rs).2 + 1 = 0) := Nat.succ_ne_zero _
        simp only [if_neg hne]
        refine ⟨rfl, ?_⟩
        rw [p338_H_zero]
        intro r' hr' e he
        rcases List.mem_cons.1 hr' with rfl | hr'
        · rcases p338_bump_mem y r e he with h1 | h1
          · rw [h1]; exact Nat.le_of_lt hy
          · exact hle r List.mem_cons_self e h1
        · exact p338_insertRow_le v rs z (hle r List.mem_cons_self z hbs.1)
            (fun r'' hr'' => hle r'' (List.mem_cons_of_mem _ hr'')) r' hr' e he
    | succ k =>
      rw [p338_H_succ_cons] at h
      cases hbo : (OMA.S_mo_486794.bump y r).2 with
      | none =>
        obtain ⟨hb1, hb2⟩ := p338_bump_none y r hbo
        have e0 := p338_insertRow_none y r rs hbo
        have e1 : OMA.S_mo_486794.insertRow y (p338_addEnd v (k+1) (r :: rs)) =
            ((OMA.S_mo_486794.bump y r).1 :: p338_addEnd v k rs, 0) :=
          p338_insertRow_none y r (p338_addEnd v k rs) hbo
        rw [e1, e0]
        have hne : ¬ ((0 : ℕ) = k + 1) := (Nat.succ_ne_zero k).symm
        simp only [if_neg hne]
        refine ⟨rfl, ?_⟩
        rw [p338_H_succ_cons]
        refine ⟨?_, h.2⟩
        intro e he
        rcases p338_bump_mem y r e he with h1 | h1
        · rw [h1]; exact hy
        · exact h.1 e h1
      | some z =>
        have hbs := p338_bump_some y r z hbo
        have hz : z < v := h.1 z hbs.1
        obtain ⟨i1, i2⟩ := ih k z hz h.2
        have e0 := p338_insertRow_some y z r rs hbo
        have e1 : OMA.S_mo_486794.insertRow y (p338_addEnd v (k+1) (r :: rs)) =
            ((OMA.S_mo_486794.bump y r).1 :: (OMA.S_mo_486794.insertRow z (p338_addEnd v k rs)).1,
              (OMA.S_mo_486794.insertRow z (p338_addEnd v k rs)).2 + 1) :=
          p338_insertRow_some y z r (p338_addEnd v k rs) hbo
        have hr1 : ∀ e ∈ (OMA.S_mo_486794.bump y r).1, e < v := by
          intro e he
          rcases p338_bump_mem y r e he with h1 | h1
          · rw [h1]; exact hy
          · exact h.1 e h1
        rw [e1, e0, i1]
        by_cases hj : (OMA.S_mo_486794.insertRow z rs).2 = k
        · have hj' : (OMA.S_mo_486794.insertRow z rs).2 + 1 = k + 1 := by rw [hj]
          rw [if_pos hj] at i2
          simp only [if_pos hj, if_pos hj']
          refine ⟨rfl, ?_⟩
          rw [p338_H_succ_cons]
          exact ⟨hr1, i2⟩
        · have hj' : ¬ ((OMA.S_mo_486794.insertRow z rs).2 + 1 = k + 1) := fun hh => hj (Nat.succ.inj hh)
          rw [if_neg hj] at i2
          simp only [if_neg hj, if_neg hj']
          refine ⟨rfl, ?_⟩
          rw [p338_H_succ_cons]
          exact ⟨hr1, i2⟩

def p338_wire : ℕ → List ℕ → List ℕ
  | _, [] => []
  | k, j :: js => if j = k then (k+1) :: p338_wire (k+1) js else j :: p338_wire k js

/-- A3 (W1). -/
theorem p338_record_addEnd (v : ℕ) : ∀ (β : List ℕ), (∀ y ∈ β, y < v) → ∀ (T : List (List ℕ)) (k : ℕ),
    p338_H v k T →
    OMA.S_mo_486794.recordFrom (p338_addEnd v k T) β = p338_wire k (OMA.S_mo_486794.recordFrom T β) := by
  intro β
  induction β with
  | nil => intro _ T k _; rfl
  | cons y β ih =>
    intro hβ T k h
    obtain ⟨h1, h2⟩ := p338_bumpmax v T k y (hβ y List.mem_cons_self) h
    have hβ' : ∀ y ∈ β, y < v := fun y' hy' => hβ y' (List.mem_cons_of_mem _ hy')
    rw [p338_recordFrom_cons, p338_recordFrom_cons, h1]
    by_cases hj : (OMA.S_mo_486794.insertRow y T).2 = k
    · rw [if_pos hj] at h2
      simp only [if_pos hj, p338_wire]
      rw [ih hβ' _ _ h2]
    · rw [if_neg hj] at h2
      simp only [if_neg hj, p338_wire]
      rw [ih hβ' _ _ h2]

theorem p338_bump_sorted (x : ℕ) : ∀ (r : List ℕ), r.Pairwise (· ≤ ·) →
    (OMA.S_mo_486794.bump x r).1.Pairwise (· ≤ ·) := by
  intro r
  induction r with
  | nil => intro _; exact List.pairwise_singleton _ _
  | cons y ys ih =>
    intro h
    rw [List.pairwise_cons] at h
    by_cases hxy : x < y
    · rw [p338_bump_cons_lt x y ys hxy, List.pairwise_cons]
      exact ⟨fun e he => Nat.le_trans (Nat.le_of_lt hxy) (h.1 e he), h.2⟩
    · rw [p338_bump_cons_ge x y ys hxy, List.pairwise_cons]
      refine ⟨?_, ih h.2⟩
      intro e he
      rcases p338_bump_mem x ys e he with h1 | h1
      · rw [h1]; exact Nat.le_of_not_lt hxy
      · exact h.1 e h1

/-- A0d: insertion keeps the rows weakly increasing. -/
theorem p338_insertRow_sorted : ∀ (T : List (List ℕ)), (∀ r ∈ T, r.Pairwise (· ≤ ·)) → ∀ (x : ℕ),
    ∀ r ∈ (OMA.S_mo_486794.insertRow x T).1, r.Pairwise (· ≤ ·) := by
  intro T
  induction T with
  | nil =>
    intro _ x r hr
    rw [p338_insertRow_nil] at hr
    have : r = [x] := by simpa using hr
    rw [this]; exact List.pairwise_singleton _ _
  | cons r0 rs ih =>
    intro hT x r hr
    have hb := p338_bump_sorted x r0 (hT r0 List.mem_cons_self)
    cases hbo : (OMA.S_mo_486794.bump x r0).2 with
    | none =>
      rw [p338_insertRow_none x r0 rs hbo] at hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact hb
      · exact hT r (List.mem_cons_of_mem _ hr)
    | some y =>
      rw [p338_insertRow_some x y r0 rs hbo] at hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact hb
      · exact ih (fun r' hr' => hT r' (List.mem_cons_of_mem _ hr')) y r hr

theorem p338_bump_bump_none (x x' : ℕ) (hx : x ≤ x') (r : List ℕ)
    (h : (OMA.S_mo_486794.bump x r).2 = none) :
    (OMA.S_mo_486794.bump x' (OMA.S_mo_486794.bump x r).1).2 = none := by
  obtain ⟨h1, h2⟩ := p338_bump_none x r h
  rw [h1, p338_bump_all_le x' (r ++ [x])]
  intro e he
  rcases List.mem_append.1 he with he | he
  · exact Nat.le_trans (h2 e he) hx
  · have : e = x := by simpa using he
    rw [this]; exact hx

theorem p338_bump_bump_some (x x' : ℕ) (hx : x ≤ x') : ∀ (r : List ℕ), r.Pairwise (· ≤ ·) →
    ∀ (y y' : ℕ), (OMA.S_mo_486794.bump x r).2 = some y →
    (OMA.S_mo_486794.bump x' (OMA.S_mo_486794.bump x r).1).2 = some y' → y ≤ y' := by
  intro r
  induction r with
  | nil => intro _ y y' h; exact absurd h (by simp [OMA.S_mo_486794.bump])
  | cons z zs ih =>
    intro hs y y' h h'
    rw [List.pairwise_cons] at hs
    by_cases hxz : x < z
    · rw [p338_bump_cons_lt x z zs hxz] at h h'
      have hzy : z = y := by simpa using h
      have hx'x : ¬ x' < x := Nat.not_lt.2 hx
      rw [p338_bump_cons_ge x' x zs hx'x] at h'
      rw [← hzy]
      exact hs.1 y' (p338_bump_some x' zs y' h').1
    · rw [p338_bump_cons_ge x z zs hxz] at h h'
      have hx'z : ¬ x' < z := Nat.not_lt.2 (Nat.le_trans (Nat.le_of_not_lt hxz) hx)
      rw [p338_bump_cons_ge x' z _ hx'z] at h'
      exact ih hs.2 y y' h h'

/-- A4 (row bumping lemma, weak form). -/
theorem p338_rbl : ∀ (T : List (List ℕ)), (∀ r ∈ T, r.Pairwise (· ≤ ·)) → ∀ (x x' : ℕ), x ≤ x' →
    (OMA.S_mo_486794.insertRow x' (OMA.S_mo_486794.insertRow x T).1).2 ≤
      (OMA.S_mo_486794.insertRow x T).2 := by
  intro T
  induction T with
  | nil =>
    intro _ x x' hx
    rw [p338_insertRow_nil]
    have hb : OMA.S_mo_486794.bump x' [x] = ([x] ++ [x'], none) :=
      p338_bump_all_le x' [x] (by intro e he; have : e = x := by simpa using he
                                  rw [this]; exact hx)
    rw [p338_insertRow_none x' [x] [] (by rw [hb])]
  | cons r rs ih =>
    intro hT x x' hx
    cases hbo : (OMA.S_mo_486794.bump x r).2 with
    | none =>
      rw [p338_insertRow_none x r rs hbo,
        p338_insertRow_none x' _ rs (p338_bump_bump_none x x' hx r hbo)]
    | some y =>
      rw [p338_insertRow_some x y r rs hbo]
      cases hbo' : (OMA.S_mo_486794.bump x' (OMA.S_mo_486794.bump x r).1).2 with
      | none =>
        rw [p338_insertRow_none x' _ _ hbo']
        exact Nat.zero_le _
      | some y' =>
        rw [p338_insertRow_some x' y' _ _ hbo']
        have hyy := p338_bump_bump_some x x' hx r (hT r List.mem_cons_self) y y' hbo hbo'
        exact Nat.succ_le_succ (ih (fun r' hr' => hT r' (List.mem_cons_of_mem _ hr')) y y' hyy)

/-! Module B: symmetry -/

def p338_ext : List (List ℕ) → List (ℕ × ℕ) → List (List ℕ)
  | T, [] => T
  | T, s :: ss => p338_ext (p338_addEnd s.1 s.2 T) ss

def p338_valid : List (List ℕ) → List (ℕ × ℕ) → Prop
  | _, [] => True
  | T, s :: ss => p338_H s.1 s.2 T ∧ p338_valid (p338_addEnd s.1 s.2 T) ss

def p338_LV (e e' : ℕ × ℕ) : Prop := e.1 < e'.1 ∨ (e.1 = e'.1 ∧ e.2 ≤ e'.2)

def p338_VL (e e' : ℕ × ℕ) : Prop := e.2 < e'.2 ∨ (e.2 = e'.2 ∧ e.1 ≤ e'.1)

theorem p338_ins_append : ∀ (α β : List ℕ) (T : List (List ℕ)),
    p338_ins T (α ++ β) = p338_ins (p338_ins T α) β := by
  intro α
  induction α with
  | nil => intro β T; rfl
  | cons x α ih => intro β T; exact ih β _

theorem p338_recordFrom_append : ∀ (α β : List ℕ) (T : List (List ℕ)),
    OMA.S_mo_486794.recordFrom T (α ++ β) =
      OMA.S_mo_486794.recordFrom T α ++ OMA.S_mo_486794.recordFrom (p338_ins T α) β := by
  intro α
  induction α with
  | nil => intro β T; rfl
  | cons x α ih =>
    intro β T
    rw [List.cons_append, p338_recordFrom_cons, p338_recordFrom_cons, ih β _]
    rfl

theorem p338_recordFrom_length : ∀ (α : List ℕ) (T : List (List ℕ)),
    (OMA.S_mo_486794.recordFrom T α).length = α.length := by
  intro α
  induction α with
  | nil => intro T; rfl
  | cons x α ih =>
    intro T
    rw [p338_recordFrom_cons, List.length_cons, List.length_cons, ih]

theorem p338_ext_append : ∀ (s1 s2 : List (ℕ × ℕ)) (T : List (List ℕ)),
    p338_ext T (s1 ++ s2) = p338_ext (p338_ext T s1) s2 := by
  intro s1
  induction s1 with
  | nil => intro s2 T; rfl
  | cons s s1 ih => intro s2 T; exact ih s2 _

theorem p338_valid_append : ∀ (s1 s2 : List (ℕ × ℕ)) (T : List (List ℕ)),
    p338_valid T (s1 ++ s2) ↔ p338_valid T s1 ∧ p338_valid (p338_ext T s1) s2 := by
  intro s1
  induction s1 with
  | nil => intro s2 T; simp only [List.nil_append, p338_valid, p338_ext, true_and]
  | cons s s1 ih =>
    intro s2 T
    simp only [List.cons_append, p338_valid, p338_ext, ih, and_assoc]

theorem p338_addEnd_mem (v : ℕ) : ∀ (T : List (List ℕ)) (k : ℕ), ∀ r ∈ p338_addEnd v k T, ∀ z ∈ r,
    z = v ∨ ∃ r' ∈ T, z ∈ r' := by
  intro T
  induction T with
  | nil =>
    intro k r hr z hz
    have h1 : p338_addEnd v k [] = [[v]] := by cases k <;> rfl
    rw [h1] at hr
    have : r = [v] := by simpa using hr
    rw [this] at hz
    exact Or.inl (by simpa using hz)
  | cons r0 rs ih =>
    intro k r hr z hz
    cases k with
    | zero =>
      have h1 : p338_addEnd v 0 (r0 :: rs) = (r0 ++ [v]) :: rs := rfl
      rw [h1] at hr
      rcases List.mem_cons.1 hr with rfl | hr
      · rcases List.mem_append.1 hz with hz | hz
        · exact Or.inr ⟨r0, List.mem_cons_self, hz⟩
        · exact Or.inl (by simpa using hz)
      · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, hz⟩
    | succ k =>
      have h1 : p338_addEnd v (k+1) (r0 :: rs) = r0 :: p338_addEnd v k rs := rfl
      rw [h1] at hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact Or.inr ⟨r, List.mem_cons_self, hz⟩
      · rcases ih k r hr z hz with h | ⟨r', hr', hz'⟩
        · exact Or.inl h
        · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', hz'⟩

theorem p338_ext_mem : ∀ (s : List (ℕ × ℕ)) (T : List (List ℕ)), ∀ r ∈ p338_ext T s, ∀ z ∈ r,
    (∃ e ∈ s, z = e.1) ∨ ∃ r' ∈ T, z ∈ r' := by
  intro s
  induction s with
  | nil => intro T r hr z hz; exact Or.inr ⟨r, hr, hz⟩
  | cons e s ih =>
    intro T r hr z hz
    rcases ih (p338_addEnd e.1 e.2 T) r hr z hz with ⟨e', he', h⟩ | ⟨r', hr', hz'⟩
    · exact Or.inl ⟨e', List.mem_cons_of_mem _ he', h⟩
    · rcases p338_addEnd_mem e.1 T e.2 r' hr' z hz' with h | h
      · exact Or.inl ⟨e, List.mem_cons_self, h⟩
      · exact Or.inr h

theorem p338_ins_le (v : ℕ) : ∀ (α : List ℕ) (T : List (List ℕ)), (∀ x ∈ α, x ≤ v) →
    (∀ r ∈ T, ∀ e ∈ r, e ≤ v) → ∀ r ∈ p338_ins T α, ∀ e ∈ r, e ≤ v := by
  intro α
  induction α with
  | nil => intro T _ hT; exact hT
  | cons x α ih =>
    intro T hα hT
    exact ih _ (fun y hy => hα y (List.mem_cons_of_mem _ hy))
      (p338_insertRow_le v T x (hα x List.mem_cons_self) hT)

theorem p338_ins_sorted : ∀ (α : List ℕ) (T : List (List ℕ)), (∀ r ∈ T, r.Pairwise (· ≤ ·)) →
    ∀ r ∈ p338_ins T α, r.Pairwise (· ≤ ·) := by
  intro α
  induction α with
  | nil => intro T hT; exact hT
  | cons x α ih => intro T hT; exact ih _ (p338_insertRow_sorted T hT x)

theorem p338_insertRow_snd_le : ∀ (T : List (List ℕ)) (x : ℕ),
    (OMA.S_mo_486794.insertRow x T).2 ≤ T.length := by
  intro T
  induction T with
  | nil => intro x; exact Nat.le_refl 0
  | cons r rs ih =>
    intro x
    cases hbo : (OMA.S_mo_486794.bump x r).2 with
    | none => rw [p338_insertRow_none x r rs hbo]; exact Nat.zero_le _
    | some y =>
      rw [p338_insertRow_some x y r rs hbo]
      exact Nat.succ_le_succ (ih y)

theorem p338_bump_length_some (x : ℕ) : ∀ (r : List ℕ) (y : ℕ),
    (OMA.S_mo_486794.bump x r).2 = some y → (OMA.S_mo_486794.bump x r).1.length = r.length := by
  intro r
  induction r with
  | nil => intro y h; exact absurd h (by simp [OMA.S_mo_486794.bump])
  | cons z zs ih =>
    intro y h
    by_cases hxz : x < z
    · rw [p338_bump_cons_lt x z zs hxz]; rfl
    · rw [p338_bump_cons_ge x z zs hxz] at h ⊢
      rw [List.length_cons, List.length_cons, ih y h]

/-- `insertRow` and `addEnd` at the new-box row change the shape in the same way. -/
theorem p338_shape_step (v : ℕ) : ∀ (T S : List (List ℕ)) (x : ℕ),
    T.map List.length = S.map List.length →
    (OMA.S_mo_486794.insertRow x T).1.map List.length =
      (p338_addEnd v (OMA.S_mo_486794.insertRow x T).2 S).map List.length := by
  intro T
  induction T with
  | nil =>
    intro S x h
    cases S with
    | nil => rfl
    | cons s ss => exact absurd h (by simp)
  | cons r rs ih =>
    intro S x h
    cases S with
    | nil => exact absurd h (by simp)
    | cons s ss =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at h
      cases hbo : (OMA.S_mo_486794.bump x r).2 with
      | none =>
        rw [p338_insertRow_none x r rs hbo, (p338_bump_none x r hbo).1]
        show (r ++ [x]).length :: rs.map List.length = (s ++ [v]).length :: ss.map List.length
        rw [List.length_append, List.length_append, h.1, h.2]
        rfl
      | some y =>
        rw [p338_insertRow_some x y r rs hbo]
        show (OMA.S_mo_486794.bump x r).1.length :: (OMA.S_mo_486794.insertRow y rs).1.map List.length
          = s.length :: (p338_addEnd v (OMA.S_mo_486794.insertRow y rs).2 ss).map List.length
        rw [p338_bump_length_some x r y hbo, h.1, ih ss y h.2]

theorem p338_H_of (v : ℕ) : ∀ (j : ℕ) (S : List (List ℕ)), j ≤ S.length →
    (∀ r ∈ S, ∀ e ∈ r, e ≤ v) → (∀ r ∈ S.take j, ∀ e ∈ r, e < v) → p338_H v j S := by
  intro j
  induction j with
  | zero => intro S _ h _; exact (p338_H_zero v S).2 h
  | succ j ih =>
    intro S hj h h'
    cases S with
    | nil => exact absurd hj (by simp)
    | cons r rs =>
      rw [p338_H_succ_cons]
      refine ⟨h' r (by simp), ih rs (Nat.le_of_succ_le_succ hj)
        (fun r' hr' => h r' (List.mem_cons_of_mem _ hr')) ?_⟩
      intro r' hr'
      exact h' r' (by rw [List.take_succ_cons]; exact List.mem_cons_of_mem _ hr')

theorem p338_addEnd_take (v : ℕ) : ∀ (j : ℕ) (S : List (List ℕ)), j ≤ S.length →
    (p338_addEnd v j S).take j = S.take j := by
  intro j
  induction j with
  | zero => intro S _; rfl
  | succ j ih =>
    intro S hj
    cases S with
    | nil => exact absurd hj (by simp)
    | cons r rs =>
      show (r :: p338_addEnd v j rs).take (j+1) = (r :: rs).take (j+1)
      rw [List.take_succ_cons, List.take_succ_cons, ih rs (Nat.le_of_succ_le_succ hj)]

theorem p338_valid_gen : ∀ (E : List (ℕ × ℕ)) (T S : List (List ℕ)), E.Pairwise p338_LV →
    T.map List.length = S.map List.length → (∀ r ∈ T, r.Pairwise (· ≤ ·)) →
    (∀ e ∈ E, ∀ r ∈ S, ∀ z ∈ r, z ≤ e.1) →
    (∀ e ∈ E.head?, ∃ jb, (∀ r ∈ S.take jb, ∀ z ∈ r, z < e.1) ∧
      (OMA.S_mo_486794.insertRow e.2 T).2 ≤ jb) →
    p338_valid S ((E.map Prod.fst).zip (OMA.S_mo_486794.recordFrom T (E.map Prod.snd))) := by
  intro E
  induction E with
  | nil => intro T S _ _ _ _ _; exact True.intro
  | cons e E ih =>
    intro T S hE hsh hT hle hhd
    rw [List.pairwise_cons] at hE
    obtain ⟨jb, hjb1, hjb2⟩ := hhd e (by simp)
    have hlen : T.length = S.length := by
      have := congrArg List.length hsh
      simpa using this
    have hj : (OMA.S_mo_486794.insertRow e.2 T).2 ≤ S.length := by
      rw [← hlen]; exact p338_insertRow_snd_le T e.2
    have hH : p338_H e.1 (OMA.S_mo_486794.insertRow e.2 T).2 S := by
      refine p338_H_of e.1 _ S hj (hle e List.mem_cons_self) ?_
      intro r hr
      exact hjb1 r ((List.take_sublist_take_left hjb2).subset hr)
    show p338_H e.1 (OMA.S_mo_486794.insertRow e.2 T).2 S ∧
      p338_valid (p338_addEnd e.1 (OMA.S_mo_486794.insertRow e.2 T).2 S)
        ((E.map Prod.fst).zip (OMA.S_mo_486794.recordFrom (OMA.S_mo_486794.insertRow e.2 T).1
          (E.map Prod.snd)))
    refine ⟨hH, ih _ _ hE.2 (p338_shape_step e.1 T S e.2 hsh) (p338_insertRow_sorted T hT e.2) ?_ ?_⟩
    · intro e' he' r hr z hz
      have hq : e.1 ≤ e'.1 := by
        rcases hE.1 e' he' with h | h
        · exact Nat.le_of_lt h
        · exact Nat.le_of_eq h.1
      rcases p338_addEnd_mem e.1 S _ r hr z hz with h | ⟨r', hr', hz'⟩
      · rw [h]; exact hq
      · exact Nat.le_trans (hle e List.mem_cons_self r' hr' z hz') hq
    · intro e' he'
      cases E with
      | nil => exact absurd he' (by simp)
      | cons e1 E1 =>
        have : e' = e1 := by simpa using he'.symm
        subst this
        rcases hE.1 e' List.mem_cons_self with h | h
        · refine ⟨(p338_addEnd e.1 (OMA.S_mo_486794.insertRow e.2 T).2 S).length, ?_, ?_⟩
          · intro r hr z hz
            rw [List.take_length] at hr
            rcases p338_addEnd_mem e.1 S _ r hr z hz with h1 | ⟨r', hr', hz'⟩
            · rw [h1]; exact h
            · exact Nat.lt_of_le_of_lt (hle e List.mem_cons_self r' hr' z hz') h
          · have h2 := p338_insertRow_snd_le (OMA.S_mo_486794.insertRow e.2 T).1 e'.2
            have h3 := congrArg List.length (p338_shape_step e.1 T S e.2 hsh)
            rw [List.length_map, List.length_map] at h3
            rw [← h3]; exact h2
        · refine ⟨(OMA.S_mo_486794.insertRow e.2 T).2, ?_, p338_rbl T hT e.2 e'.2 h.2⟩
          rw [p338_addEnd_take e.1 _ S hj]
          intro r hr z hz
          rw [← h.1]
          exact hjb1 r ((List.take_sublist_take_left hjb2).subset hr) z hz

/-- B2: the steps of the labelled recording tableau are valid. -/
theorem p338_valid_rec (E : List (ℕ × ℕ)) (hE : E.Pairwise p338_LV) :
    p338_valid [] ((E.map Prod.fst).zip (OMA.S_mo_486794.recordFrom [] (E.map Prod.snd))) := by
  refine p338_valid_gen E [] [] hE rfl (by simp) (by simp) ?_
  intro e _
  exact ⟨0, by simp, Nat.le_refl 0⟩

/-- Q1: inserting a small letter into an extended tableau. -/
theorem p338_insert_ext (y : ℕ) : ∀ (s : List (ℕ × ℕ)) (S0 : List (List ℕ)), p338_valid S0 s →
    (∀ e ∈ s, y < e.1) →
    (OMA.S_mo_486794.insertRow y (p338_ext S0 s)).1 =
      p338_ext (OMA.S_mo_486794.insertRow y S0).1
        ((s.map Prod.fst).zip (p338_wire (OMA.S_mo_486794.insertRow y S0).2 (s.map Prod.snd))) := by
  intro s
  induction s with
  | nil => intro S0 _ _; rfl
  | cons e s ih =>
    intro S0 hv hy
    have hv2 : p338_H e.1 e.2 S0 ∧ p338_valid (p338_addEnd e.1 e.2 S0) s := hv
    obtain ⟨h1, h2⟩ := p338_bumpmax e.1 S0 e.2 y (hy e List.mem_cons_self) hv2.1
    have ih' := ih (p338_addEnd e.1 e.2 S0) hv2.2 (fun e' he' => hy e' (List.mem_cons_of_mem _ he'))
    show (OMA.S_mo_486794.insertRow y (p338_ext (p338_addEnd e.1 e.2 S0) s)).1 = _
    rw [ih', h1]
    by_cases hj : (OMA.S_mo_486794.insertRow y S0).2 = e.2
    · simp only [if_pos hj, List.map_cons, p338_wire, if_pos hj.symm, List.zip_cons_cons, p338_ext]
      rw [hj]
    · simp only [if_neg hj, List.map_cons, p338_wire, if_neg (fun h : e.2 = (OMA.S_mo_486794.insertRow y S0).2 => hj h.symm),
        List.zip_cons_cons, p338_ext]

theorem p338_split_last (a : ℕ × ℕ) : ∀ (l : List (ℕ × ℕ)), a ∈ l →
    ∃ l1 l2, l = l1 ++ a :: l2 ∧ a ∉ l2 := by
  intro l
  induction l with
  | nil => intro h; exact absurd h (by simp)
  | cons b l ih =>
    intro h
    by_cases hl : a ∈ l
    · obtain ⟨l1, l2, h1, h2⟩ := ih hl
      exact ⟨b :: l1, l2, by rw [h1, List.cons_append], h2⟩
    · have hab : a = b := by
        rcases List.mem_cons.1 h with h | h
        · exact h
        · exact absurd h hl
      exact ⟨[], l, by rw [hab, List.nil_append], hl⟩

/-- B1 (symmetry), by induction on the length of `B`. -/
theorem p338_sym_aux : ∀ (n : ℕ) (B E : List (ℕ × ℕ)), B.length = n → B.Pairwise p338_VL →
    E.Pairwise p338_LV → E.Perm B →
    p338_ins [] (B.map Prod.fst) =
      p338_ext [] ((E.map Prod.fst).zip (OMA.S_mo_486794.recordFrom [] (E.map Prod.snd))) := by
  intro n
  induction n with
  | zero =>
    intro B E hn _ _ hp
    have hB : B = [] := List.length_eq_zero_iff.1 hn
    subst hB
    have hE : E = [] := hp.eq_nil
    subst hE
    rfl
  | succ n ih =>
    intro B E hn hB hE hp
    rcases List.eq_nil_or_concat B with hB0 | ⟨B0, e, hB0⟩
    · subst hB0; exact absurd hn (by simp)
    · rw [List.concat_eq_append] at hB0
      subst hB0
      have hn0 : B0.length = n := by simpa using hn
      rw [List.pairwise_append] at hB
      obtain ⟨hB1, _, hB3⟩ := hB
      have heE : e ∈ E := hp.symm.subset (by simp)
      obtain ⟨E1, E2, hEs, hE2⟩ := p338_split_last e E heE
      subst hEs
      have hp0 : (E1 ++ E2).Perm B0 :=
        ((List.perm_middle.symm.trans hp).trans (List.perm_append_singleton e B0)).cons_inv
      rw [List.pairwise_append] at hE
      obtain ⟨hE1, hE2s, hE12⟩ := hE
      rw [List.pairwise_cons] at hE2s
      have hE0 : (E1 ++ E2).Pairwise p338_LV :=
        List.pairwise_append.2 ⟨hE1, hE2s.2, fun a ha b hb => hE12 a ha b (List.mem_cons_of_mem _ hb)⟩
      have hmem : ∀ a ∈ E1 ++ E2, p338_VL a e := fun a ha => hB3 a (hp0.subset ha) e (by simp)
      have f1 : ∀ a ∈ E1, a.1 ≤ e.1 ∧ a.2 ≤ e.2 := by
        intro a ha
        have h1 := hE12 a ha e List.mem_cons_self
        have h2 := hmem a (List.mem_append_left _ ha)
        unfold p338_LV at h1
        unfold p338_VL at h2
        omega
      have f2 : ∀ a ∈ E2, e.1 < a.1 ∧ a.2 < e.2 := by
        intro a ha
        have h1 := hE2s.1 a ha
        have h2 := hmem a (List.mem_append_right _ ha)
        have hne : ¬ (a.1 = e.1 ∧ a.2 = e.2) := by
          intro h
          have : a = e := Prod.ext h.1 h.2
          rw [this] at ha
          exact hE2 ha
        unfold p338_LV at h1
        unfold p338_VL at h2
        omega
      have hl1 : (E1.map Prod.fst).length =
          (OMA.S_mo_486794.recordFrom [] (E1.map Prod.snd)).length := by
        rw [p338_recordFrom_length, List.length_map, List.length_map]
      have hl2 : (E2.map Prod.fst).length =
          (OMA.S_mo_486794.recordFrom (p338_ins [] (E1.map Prod.snd)) (E2.map Prod.snd)).length := by
        rw [p338_recordFrom_length, List.length_map, List.length_map]
      -- the tableau T = P(α) and the recording tableau S of E1
      have hT : p338_H e.2 0 (p338_ins [] (E1.map Prod.snd)) := by
        rw [p338_H_zero]
        refine p338_ins_le e.2 _ [] ?_ (by simp)
        intro x hx
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        exact (f1 a ha).2
      have hS : p338_H e.1 0 (p338_ext [] ((E1.map Prod.fst).zip
          (OMA.S_mo_486794.recordFrom [] (E1.map Prod.snd)))) := by
        rw [p338_H_zero]
        intro r hr z hz
        rcases p338_ext_mem _ [] r hr z hz with ⟨e', he', h⟩ | ⟨r', hr', _⟩
        · have h3 := (List.of_mem_zip (a := e'.1) (b := e'.2) he').1
          obtain ⟨a, ha, h4⟩ := List.mem_map.1 h3
          rw [h, ← h4]; exact (f1 a ha).1
        · exact absurd hr' (by simp)
      have hβ : ∀ y ∈ E2.map Prod.snd, y < e.2 := by
        intro y hy
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
        exact (f2 a ha).2
      -- validity of the steps of E2 from S
      have hval := p338_valid_rec (E1 ++ E2) hE0
      rw [List.map_append, List.map_append, p338_recordFrom_append, List.zip_append hl1,
        p338_valid_append] at hval
      have hlab : ∀ e' ∈ (E2.map Prod.fst).zip
          (OMA.S_mo_486794.recordFrom (p338_ins [] (E1.map Prod.snd)) (E2.map Prod.snd)),
          e.1 < e'.1 := by
        intro e' he'
        have h3 := (List.of_mem_zip (a := e'.1) (b := e'.2) he').1
        obtain ⟨a, ha, h4⟩ := List.mem_map.1 h3
        rw [← h4]; exact (f2 a ha).1
      -- left side
      have hL : p338_ins [] ((B0 ++ [e]).map Prod.fst) =
          (OMA.S_mo_486794.insertRow e.1 (p338_ins [] (B0.map Prod.fst))).1 := by
        rw [List.map_append, p338_ins_append]; rfl
      rw [hL, ih B0 (E1 ++ E2) hn0 hB1 hE0 hp0]
      rw [List.map_append, List.map_append, p338_recordFrom_append, List.zip_append hl1,
        p338_ext_append, p338_insert_ext e.1 _ _ hval.2 hlab, p338_insertRow_max e.1 _ hS,
        List.map_fst_zip (Nat.le_of_eq hl2), List.map_snd_zip (Nat.le_of_eq hl2.symm)]
      -- right side
      rw [List.map_append, List.map_append, List.map_cons, List.map_cons, p338_recordFrom_append,
        p338_recordFrom_cons, p338_insertRow_max e.2 _ hT, p338_record_addEnd e.2 _ hβ _ 0 hT,
        List.zip_append hl1, p338_ext_append]
      rfl

theorem p338_sym (B E : List (ℕ × ℕ)) (hB : B.Pairwise p338_VL) (hE : E.Pairwise p338_LV)
    (hp : E.Perm B) :
    p338_ins [] (B.map Prod.fst) =
      p338_ext [] ((E.map Prod.fst).zip (OMA.S_mo_486794.recordFrom [] (E.map Prod.snd))) :=
  p338_sym_aux B.length B E rfl hB hE hp

theorem p338_addEnd_ne_nil (v k : ℕ) (T : List (List ℕ)) : p338_addEnd v k T ≠ [] := by
  cases T with
  | nil => cases k <;> simp [p338_addEnd]
  | cons r rs => cases k <;> simp [p338_addEnd]

theorem p338_addEnd_rows_ne (v : ℕ) : ∀ (T : List (List ℕ)) (k : ℕ), (∀ r ∈ T, r ≠ []) →
    ∀ r ∈ p338_addEnd v k T, r ≠ [] := by
  intro T
  induction T with
  | nil =>
    intro k _ r hr
    have h1 : p338_addEnd v k [] = [[v]] := by cases k <;> rfl
    rw [h1] at hr
    have : r = [v] := by simpa using hr
    rw [this]; simp
  | cons r0 rs ih =>
    intro k h r hr
    cases k with
    | zero =>
      have h1 : p338_addEnd v 0 (r0 :: rs) = (r0 ++ [v]) :: rs := rfl
      rw [h1] at hr
      rcases List.mem_cons.1 hr with rfl | hr
      · simp
      · exact h r (List.mem_cons_of_mem _ hr)
    | succ k =>
      have h1 : p338_addEnd v (k+1) (r0 :: rs) = r0 :: p338_addEnd v k rs := rfl
      rw [h1] at hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact h r List.mem_cons_self
      · exact ih k (fun r' hr' => h r' (List.mem_cons_of_mem _ hr')) r hr

theorem p338_ext_rows_ne : ∀ (s : List (ℕ × ℕ)) (T : List (List ℕ)), (∀ r ∈ T, r ≠ []) →
    ∀ r ∈ p338_ext T s, r ≠ [] := by
  intro s
  induction s with
  | nil => intro T h; exact h
  | cons e s ih => intro T h; exact ih _ (p338_addEnd_rows_ne e.1 T e.2 h)

theorem p338_addEnd_inj (q : ℕ) : ∀ (T T' : List (List ℕ)) (j j' : ℕ), (∀ r ∈ T, r ≠ []) →
    (∀ r ∈ T', r ≠ []) → p338_H q j T → p338_H q j' T' →
    p338_addEnd q j T = p338_addEnd q j' T' → j = j' ∧ T = T' := by
  intro T
  induction T with
  | nil =>
    intro T' j j' _ hne' hH hH' h
    cases j with
    | succ k => exact absurd hH (p338_H_succ_nil q k)
    | zero =>
      cases T' with
      | nil =>
        cases j' with
        | zero => exact ⟨rfl, rfl⟩
        | succ k' => exact absurd hH' (p338_H_succ_nil q k')
      | cons r' rs' =>
        cases j' with
        | zero =>
          have h1 : [[q]] = (r' ++ [q]) :: rs' := h
          rw [List.cons.injEq] at h1
          have h2 : r' = [] := by
            have := (List.append_inj' (s₁ := []) (t₁ := [q]) h1.1 rfl).1
            exact this.symm
          exact absurd h2 (hne' r' List.mem_cons_self)
        | succ k' =>
          have h1 : [[q]] = r' :: p338_addEnd q k' rs' := h
          rw [List.cons.injEq] at h1
          exact absurd h1.2.symm (p338_addEnd_ne_nil q k' rs')
  | cons r rs ih =>
    intro T' j j' hne hne' hH hH' h
    cases T' with
    | nil =>
      cases j' with
      | succ k' => exact absurd hH' (p338_H_succ_nil q k')
      | zero =>
        cases j with
        | zero =>
          have h1 : (r ++ [q]) :: rs = [[q]] := h
          rw [List.cons.injEq] at h1
          have h2 : r = [] := (List.append_inj' (s₂ := []) (t₂ := [q]) h1.1 rfl).1
          exact absurd h2 (hne r List.mem_cons_self)
        | succ k =>
          have h1 : r :: p338_addEnd q k rs = [[q]] := h
          rw [List.cons.injEq] at h1
          exact absurd h1.2 (p338_addEnd_ne_nil q k rs)
    | cons r' rs' =>
      cases j with
      | zero =>
        cases j' with
        | zero =>
          have h1 : (r ++ [q]) :: rs = (r' ++ [q]) :: rs' := h
          rw [List.cons.injEq] at h1
          have h2 : r = r' := (List.append_inj' h1.1 rfl).1
          exact ⟨rfl, by rw [h2, h1.2]⟩
        | succ k' =>
          have h1 : (r ++ [q]) :: rs = r' :: p338_addEnd q k' rs' := h
          rw [List.cons.injEq] at h1
          rw [p338_H_succ_cons] at hH'
          have : q < q := hH'.1 q (by rw [← h1.1]; simp)
          exact absurd this (Nat.lt_irrefl q)
      | succ k =>
        cases j' with
        | zero =>
          have h1 : r :: p338_addEnd q k rs = (r' ++ [q]) :: rs' := h
          rw [List.cons.injEq] at h1
          rw [p338_H_succ_cons] at hH
          have : q < q := hH.1 q (by rw [h1.1]; simp)
          exact absurd this (Nat.lt_irrefl q)
        | succ k' =>
          have h1 : r :: p338_addEnd q k rs = r' :: p338_addEnd q k' rs' := h
          rw [List.cons.injEq] at h1
          rw [p338_H_succ_cons] at hH hH'
          obtain ⟨i1, i2⟩ := ih rs' k k' (fun r'' hr'' => hne r'' (List.mem_cons_of_mem _ hr''))
            (fun r'' hr'' => hne' r'' (List.mem_cons_of_mem _ hr'')) hH.2 hH'.2 h1.2
          exact ⟨by rw [i1], by rw [h1.1, i2]⟩

/-- B3: the row list is determined by the labelled recording tableau. -/
theorem p338_ext_inj_aux : ∀ (n : ℕ) (qs js js' : List ℕ), qs.length = n → js.length = qs.length →
    js'.length = qs.length → p338_valid [] (qs.zip js) → p338_valid [] (qs.zip js') →
    p338_ext [] (qs.zip js) = p338_ext [] (qs.zip js') → js = js' := by
  intro n
  induction n with
  | zero =>
    intro qs js js' hn hl hl' _ _ _
    rw [hn] at hl hl'
    rw [List.length_eq_zero_iff.1 hl, List.length_eq_zero_iff.1 hl']
  | succ n ih =>
    intro qs js js' hn hl hl' hv hv' h
    rcases List.eq_nil_or_concat qs with h0 | ⟨qs0, q, h0⟩
    · rw [h0] at hn; exact absurd hn (by simp)
    rcases List.eq_nil_or_concat js with h1 | ⟨js0, j, h1⟩
    · rw [h1, hn] at hl; exact absurd hl (by simp)
    rcases List.eq_nil_or_concat js' with h2 | ⟨js0', j', h2⟩
    · rw [h2, hn] at hl'; exact absurd hl' (by simp)
    rw [List.concat_eq_append] at h0 h1 h2
    subst h0 h1 h2
    have hn0 : qs0.length = n := by simpa using hn
    have hl0 : qs0.length = js0.length := by simpa using hl.symm
    have hl0' : qs0.length = js0'.length := by simpa using hl'.symm
    rw [List.zip_append hl0, p338_valid_append] at hv
    rw [List.zip_append hl0', p338_valid_append] at hv'
    rw [List.zip_append hl0, List.zip_append hl0', p338_ext_append, p338_ext_append] at h
    have hH : p338_H q j (p338_ext [] (qs0.zip js0)) := hv.2.1
    have hH' : p338_H q j' (p338_ext [] (qs0.zip js0')) := hv'.2.1
    have h' : p338_addEnd q j (p338_ext [] (qs0.zip js0)) =
        p338_addEnd q j' (p338_ext [] (qs0.zip js0')) := h
    obtain ⟨i1, i2⟩ := p338_addEnd_inj q _ _ j j' (p338_ext_rows_ne _ [] (by simp))
      (p338_ext_rows_ne _ [] (by simp)) hH hH' h'
    rw [ih qs0 js0 js0' hn0 hl0.symm hl0'.symm hv.1 hv'.1 i2, i1]

theorem p338_ext_inj (qs js js' : List ℕ) (hl : js.length = qs.length) (hl' : js'.length = qs.length)
    (hv : p338_valid [] (qs.zip js)) (hv' : p338_valid [] (qs.zip js'))
    (h : p338_ext [] (qs.zip js) = p338_ext [] (qs.zip js')) : js = js' :=
  p338_ext_inj_aux qs.length qs js js' rfl hl hl' hv hv' h

/-! Module C: Knuth equivalence -/

inductive p338_K : List ℕ → List ℕ → Prop
  | refl (w : List ℕ) : p338_K w w
  | symm {w w' : List ℕ} : p338_K w w' → p338_K w' w
  | trans {w1 w2 w3 : List ℕ} : p338_K w1 w2 → p338_K w2 w3 → p338_K w1 w3
  | k1 (α β : List ℕ) (x y z : ℕ) : x ≤ y → y < z →
      p338_K (α ++ x :: z :: y :: β) (α ++ z :: x :: y :: β)
  | k2 (α β : List ℕ) (x y z : ℕ) : x < y → y ≤ z →
      p338_K (α ++ y :: x :: z :: β) (α ++ y :: z :: x :: β)

theorem p338_K_of_eq {w w' : List ℕ} (h : w = w') : p338_K w w' := by
  rw [h]; exact p338_K.refl _

theorem p338_K_append_left (γ : List ℕ) {w w' : List ℕ} (h : p338_K w w') :
    p338_K (γ ++ w) (γ ++ w') := by
  induction h with
  | refl w => exact p338_K.refl _
  | symm _ ih => exact p338_K.symm ih
  | trans _ _ ih1 ih2 => exact p338_K.trans ih1 ih2
  | k1 α β x y z h1 h2 =>
    rw [← List.append_assoc, ← List.append_assoc]
    exact p338_K.k1 (γ ++ α) β x y z h1 h2
  | k2 α β x y z h1 h2 =>
    rw [← List.append_assoc, ← List.append_assoc]
    exact p338_K.k2 (γ ++ α) β x y z h1 h2

theorem p338_K_append_right (γ : List ℕ) {w w' : List ℕ} (h : p338_K w w') :
    p338_K (w ++ γ) (w' ++ γ) := by
  induction h with
  | refl w => exact p338_K.refl _
  | symm _ ih => exact p338_K.symm ih
  | trans _ _ ih1 ih2 => exact p338_K.trans ih1 ih2
  | k1 α β x y z h1 h2 =>
    have e1 : (α ++ x :: z :: y :: β) ++ γ = α ++ x :: z :: y :: (β ++ γ) := by
      simp only [List.append_assoc, List.cons_append]
    have e2 : (α ++ z :: x :: y :: β) ++ γ = α ++ z :: x :: y :: (β ++ γ) := by
      simp only [List.append_assoc, List.cons_append]
    rw [e1, e2]
    exact p338_K.k1 α (β ++ γ) x y z h1 h2
  | k2 α β x y z h1 h2 =>
    have e1 : (α ++ y :: x :: z :: β) ++ γ = α ++ y :: x :: z :: (β ++ γ) := by
      simp only [List.append_assoc, List.cons_append]
    have e2 : (α ++ y :: z :: x :: β) ++ γ = α ++ y :: z :: x :: (β ++ γ) := by
      simp only [List.append_assoc, List.cons_append]
    rw [e1, e2]
    exact p338_K.k2 α (β ++ γ) x y z h1 h2

theorem p338_K_cons (a : ℕ) {w w' : List ℕ} (h : p338_K w w') : p338_K (a :: w) (a :: w') :=
  p338_K_append_left [a] h

/-- moving a small letter to the left through a sorted row -/
theorem p338_K_move (x : ℕ) : ∀ (R0 : List ℕ) (r : ℕ), x < r → (r :: R0).Pairwise (· ≤ ·) →
    p338_K (r :: (R0 ++ [x])) (r :: x :: R0) := by
  intro R0
  induction R0 with
  | nil => intro r _ _; exact p338_K.refl _
  | cons p R1 ih =>
    intro r hxr hs
    rw [List.pairwise_cons] at hs
    have hrp : r ≤ p := hs.1 p List.mem_cons_self
    have h1 := p338_K_cons r (ih p (Nat.lt_of_lt_of_le hxr hrp) hs.2)
    have h2 : p338_K (r :: x :: p :: R1) (r :: p :: x :: R1) := p338_K.k2 [] R1 x r p hxr hrp
    exact p338_K.trans h1 (p338_K.symm h2)

theorem p338_bump_head (x : ℕ) : ∀ (R0 : List ℕ) (y : ℕ), (OMA.S_mo_486794.bump x R0).2 = some y →
    ∃ s R1, (OMA.S_mo_486794.bump x R0).1 = s :: R1 ∧ s < y ∧ (s = x ∨ s ∈ R0) := by
  intro R0 y h
  cases R0 with
  | nil => exact absurd h (by simp [OMA.S_mo_486794.bump])
  | cons z zs =>
    have hxy := (p338_bump_some x (z :: zs) y h).2.1
    by_cases hxz : x < z
    · rw [p338_bump_cons_lt x z zs hxz]
      exact ⟨x, zs, rfl, hxy, Or.inl rfl⟩
    · rw [p338_bump_cons_ge x z zs hxz]
      exact ⟨z, _, rfl, Nat.lt_of_le_of_lt (Nat.le_of_not_lt hxz) hxy, Or.inr List.mem_cons_self⟩

/-- C1 (row step). -/
theorem p338_row_step (x : ℕ) : ∀ (R : List ℕ), R.Pairwise (· ≤ ·) → ∀ (y : ℕ),
    (OMA.S_mo_486794.bump x R).2 = some y →
    p338_K (R ++ [x]) (y :: (OMA.S_mo_486794.bump x R).1) := by
  intro R
  induction R with
  | nil => intro _ y h; exact absurd h (by simp [OMA.S_mo_486794.bump])
  | cons r R0 ih =>
    intro hs y h
    by_cases hxr : x < r
    · rw [p338_bump_cons_lt x r R0 hxr] at h ⊢
      have hry : r = y := by simpa using h
      rw [← hry]
      exact p338_K_move x R0 r hxr hs
    · rw [p338_bump_cons_ge x r R0 hxr] at h ⊢
      have hs' := hs
      rw [List.pairwise_cons] at hs'
      have h1 := p338_K_cons r (ih hs'.2 y h)
      obtain ⟨s, R1, e1, hsy, hs2⟩ := p338_bump_head x R0 y h
      have hrs : r ≤ s := by
        rcases hs2 with h3 | h3
        · rw [h3]; exact Nat.le_of_not_lt hxr
        · exact hs'.1 s h3
      have h2 : p338_K (r :: y :: s :: R1) (y :: r :: s :: R1) := p338_K.k1 [] R1 r s y hrs hsy
      show p338_K (r :: (R0 ++ [x])) (y :: r :: (OMA.S_mo_486794.bump x R0).1)
      rw [e1] at h1 ⊢
      exact p338_K.trans h1 h2

def p338_tw : List (List ℕ) → List ℕ
  | [] => []
  | r :: rs => p338_tw rs ++ r

theorem p338_tw_insert : ∀ (T : List (List ℕ)), (∀ r ∈ T, r.Pairwise (· ≤ ·)) → ∀ (x : ℕ),
    p338_K (p338_tw T ++ [x]) (p338_tw (OMA.S_mo_486794.insertRow x T).1) := by
  intro T
  induction T with
  | nil => intro _ x; exact p338_K.refl _
  | cons r rs ih =>
    intro hT x
    have e0 : p338_tw (r :: rs) ++ [x] = p338_tw rs ++ (r ++ [x]) := List.append_assoc _ _ _
    rw [e0]
    cases hbo : (OMA.S_mo_486794.bump x r).2 with
    | none =>
      rw [p338_insertRow_none x r rs hbo, (p338_bump_none x r hbo).1]
      exact p338_K.refl _
    | some y =>
      rw [p338_insertRow_some x y r rs hbo]
      have h1 := p338_K_append_left (p338_tw rs) (p338_row_step x r (hT r List.mem_cons_self) y hbo)
      have h2 := p338_K_append_right (OMA.S_mo_486794.bump x r).1
        (ih (fun r' hr' => hT r' (List.mem_cons_of_mem _ hr')) y)
      have e1 : p338_tw rs ++ y :: (OMA.S_mo_486794.bump x r).1 =
          (p338_tw rs ++ [y]) ++ (OMA.S_mo_486794.bump x r).1 := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [e1] at h1
      exact p338_K.trans h1 h2

theorem p338_K_tw_ins : ∀ (w : List ℕ) (T : List (List ℕ)), (∀ r ∈ T, r.Pairwise (· ≤ ·)) →
    p338_K (p338_tw T ++ w) (p338_tw (p338_ins T w)) := by
  intro w
  induction w with
  | nil => intro T _; rw [List.append_nil]; exact p338_K.refl _
  | cons x w ih =>
    intro T hT
    have e1 : p338_tw T ++ x :: w = (p338_tw T ++ [x]) ++ w := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [e1]
    exact p338_K.trans (p338_K_append_right w (p338_tw_insert T hT x))
      (ih _ (p338_insertRow_sorted T hT x))

/-- C2: every word is Knuth equivalent to the word of its insertion tableau. -/
theorem p338_K_word (w : List ℕ) : p338_K w (p338_tw (p338_ins [] w)) := by
  have h := p338_K_tw_ins w [] (by simp)
  exact h

theorem p338_knuth_of_ins_eq (w w' : List ℕ) (h : p338_ins [] w = p338_ins [] w') : p338_K w w' := by
  have h1 := p338_K_word w
  rw [h] at h1
  exact p338_K.trans h1 (p338_K.symm (p338_K_word w'))

def p338_rowIns : List ℕ → List ℕ → List ℕ × List ℕ
  | R, [] => (R, [])
  | R, x :: w => match (OMA.S_mo_486794.bump x R).2 with
    | none => p338_rowIns (OMA.S_mo_486794.bump x R).1 w
    | some y => ((p338_rowIns (OMA.S_mo_486794.bump x R).1 w).1,
        y :: (p338_rowIns (OMA.S_mo_486794.bump x R).1 w).2)

theorem p338_rowIns_cons_none (R : List ℕ) (x : ℕ) (w : List ℕ)
    (h : (OMA.S_mo_486794.bump x R).2 = none) :
    p338_rowIns R (x :: w) = p338_rowIns (OMA.S_mo_486794.bump x R).1 w := by
  simp only [p338_rowIns, h]

theorem p338_rowIns_cons_some (R : List ℕ) (x : ℕ) (w : List ℕ) (y : ℕ)
    (h : (OMA.S_mo_486794.bump x R).2 = some y) :
    p338_rowIns R (x :: w) = ((p338_rowIns (OMA.S_mo_486794.bump x R).1 w).1,
        y :: (p338_rowIns (OMA.S_mo_486794.bump x R).1 w).2) := by
  simp only [p338_rowIns, h]

theorem p338_bump_at (t : ℕ) (P : List ℕ) (c : ℕ) (S : List ℕ) (hP : ∀ e ∈ P, e ≤ t) (hc : t < c) :
    OMA.S_mo_486794.bump t (P ++ c :: S) = (P ++ t :: S, some c) := by
  rw [p338_bump_append_le t (c :: S) P hP, p338_bump_cons_lt t c S hc]

theorem p338_rowIns_some (t : ℕ) (w R P : List ℕ) (c : ℕ) (S : List ℕ) (hR : R = P ++ c :: S)
    (hP : ∀ e ∈ P, e ≤ t) (hc : t < c) :
    p338_rowIns R (t :: w) =
      ((p338_rowIns (P ++ t :: S) w).1, c :: (p338_rowIns (P ++ t :: S) w).2) := by
  have hb := p338_bump_at t P c S hP hc
  rw [hR, p338_rowIns_cons_some _ t w c (by rw [hb]), hb]

theorem p338_rowIns_none (t : ℕ) (w R P : List ℕ) (hR : R = P) (hP : ∀ e ∈ P, e ≤ t) :
    p338_rowIns R (t :: w) = p338_rowIns (P ++ [t]) w := by
  have hb := p338_bump_all_le t P hP
  rw [hR, p338_rowIns_cons_none _ t w (by rw [hb]), hb]

theorem p338_split (x : ℕ) : ∀ (R : List ℕ), R.Pairwise (· ≤ ·) →
    ∃ A S, R = A ++ S ∧ (∀ e ∈ A, e ≤ x) ∧ (∀ e ∈ S, x < e) ∧ S.Pairwise (· ≤ ·) ∧
      A.Pairwise (· ≤ ·) := by
  intro R
  induction R with
  | nil => intro _; exact ⟨[], [], rfl, by simp, by simp, List.Pairwise.nil, List.Pairwise.nil⟩
  | cons r R ih =>
    intro hs
    have hs' := hs
    rw [List.pairwise_cons] at hs'
    by_cases hrx : r ≤ x
    · obtain ⟨A, S, h1, h2, h3, h4, h5⟩ := ih hs'.2
      refine ⟨r :: A, S, by rw [h1, List.cons_append], ?_, h3, h4, ?_⟩
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact hrx
        · exact h2 e he
      · rw [List.pairwise_cons]
        exact ⟨fun e he => hs'.1 e (by rw [h1]; exact List.mem_append_left _ he), h5⟩
    · refine ⟨[], r :: R, rfl, by simp, ?_, hs, List.Pairwise.nil⟩
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact Nat.lt_of_not_le hrx
      · exact Nat.lt_of_lt_of_le (Nat.lt_of_not_le hrx) (hs'.1 e he)

theorem p338_split4 (R : List ℕ) (hR : R.Pairwise (· ≤ ·)) (x y z : ℕ) :
    ∃ A B C D, R = A ++ (B ++ (C ++ D)) ∧ (∀ e ∈ A, e ≤ x) ∧ (∀ e ∈ B, x < e ∧ e ≤ y) ∧
      (∀ e ∈ C, y < e ∧ e ≤ z) ∧ (∀ e ∈ D, z < e) ∧ B.Pairwise (· ≤ ·) ∧ C.Pairwise (· ≤ ·) ∧
      D.Pairwise (· ≤ ·) := by
  obtain ⟨A, S1, h1, hA, hS1, hs1, _⟩ := p338_split x R hR
  obtain ⟨B, S2, h2, hB, hS2, hs2, hsB⟩ := p338_split y S1 hs1
  obtain ⟨C, D, h3, hC, hD, hsD, hsC⟩ := p338_split z S2 hs2
  refine ⟨A, B, C, D, by rw [h1, h2, h3], hA, ?_, ?_, hD, hsB, hsC, hsD⟩
  · intro e he
    exact ⟨hS1 e (by rw [h2]; exact List.mem_append_left _ he), hB e he⟩
  · intro e he
    exact ⟨hS2 e (by rw [h3]; exact List.mem_append_left _ he), hC e he⟩

theorem p338_tri1 (R : List ℕ) (hR : R.Pairwise (· ≤ ·)) (x y z : ℕ) (hxy : x ≤ y) (hyz : y < z) :
    (p338_rowIns R [x, z, y]).1 = (p338_rowIns R [z, x, y]).1 ∧
    p338_K (p338_rowIns R [x, z, y]).2 (p338_rowIns R [z, x, y]).2 := by
  obtain ⟨A, B, C, D, hRe, hA, hB, hC, hD, hsB, hsC, hsD⟩ := p338_split4 R hR x y z
  subst hRe
  cases B with
  | nil =>
    cases C with
    | nil =>
      cases D with
      | nil =>
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        have sa0 := p338_rowIns_none x [z, y] (A) (A) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega)
        have sa1 := p338_rowIns_none z [y] ((A) ++ [x]) (A ++ ([x])) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩)
        have sa2 := p338_rowIns_some y [] ((A ++ ([x])) ++ [z]) (A ++ ([x])) z ([]) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩) (by omega)
        have sb0 := p338_rowIns_none z [x, y] (A) (A) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega)
        have sb1 := p338_rowIns_some x [y] ((A) ++ [z]) (A) z ([]) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        have sb2 := p338_rowIns_none y [] ((A) ++ x :: ([])) (A ++ ([x])) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩)
        constructor
        · rw [sa0, sa1, sa2, sb0, sb1, sb2]
          try simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        · rw [sa0, sa1, sa2, sb0, sb1, sb2]
          simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          exact p338_K.refl _
      | cons d1 D1 =>
        rw [List.forall_mem_cons] at hD
        obtain ⟨hd1, hD1⟩ := hD
        rw [List.pairwise_cons] at hsD
        obtain ⟨hoD1, hsD1⟩ := hsD
        cases D1 with
        | nil =>
          simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          have sa0 := p338_rowIns_some x [z, y] (A ++ ([d1])) (A) d1 ([]) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          have sa1 := p338_rowIns_none z [y] ((A) ++ x :: ([])) (A ++ ([x])) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩)
          have sa2 := p338_rowIns_some y [] ((A ++ ([x])) ++ [z]) (A ++ ([x])) z ([]) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩) (by omega)
          have sb0 := p338_rowIns_some z [x, y] (A ++ ([d1])) (A) d1 ([]) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          have sb1 := p338_rowIns_some x [y] ((A) ++ z :: ([])) (A) z ([]) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          have sb2 := p338_rowIns_none y [] ((A) ++ x :: ([])) (A ++ ([x])) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩)
          constructor
          · rw [sa0, sa1, sa2, sb0, sb1, sb2]
            try simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          · rw [sa0, sa1, sa2, sb0, sb1, sb2]
            simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
            exact p338_K.refl _
        | cons d2 D2 =>
          rw [List.forall_mem_cons] at hD1
          obtain ⟨hd2, hD2⟩ := hD1
          rw [List.pairwise_cons] at hsD1
          obtain ⟨hoD2, hsD2⟩ := hsD1
          have hpd2 : d1 ≤ d2 := hoD1 d2 List.mem_cons_self
          simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          have sa0 := p338_rowIns_some x [z, y] (A ++ (d1 :: (d2 :: (D2)))) (A) d1 (d2 :: (D2)) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          have sa1 := p338_rowIns_some z [y] ((A) ++ x :: (d2 :: (D2))) (A ++ ([x])) d2 (D2) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩) (by omega)
          have sa2 := p338_rowIns_some y [] ((A ++ ([x])) ++ z :: (D2)) (A ++ ([x])) z (D2) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩) (by omega)
          have sb0 := p338_rowIns_some z [x, y] (A ++ (d1 :: (d2 :: (D2)))) (A) d1 (d2 :: (D2)) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          have sb1 := p338_rowIns_some x [y] ((A) ++ z :: (d2 :: (D2))) (A) z (d2 :: (D2)) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          have sb2 := p338_rowIns_some y [] ((A) ++ x :: (d2 :: (D2))) (A ++ ([x])) d2 (D2) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩) (by omega)
          constructor
          · rw [sa0, sa1, sa2, sb0, sb1, sb2]
            try simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          · rw [sa0, sa1, sa2, sb0, sb1, sb2]
            simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
            first | exact p338_K.k1 [] [] _ _ _ (by omega) (by omega) | exact p338_K.symm (p338_K.k1 [] [] _ _ _ (by omega) (by omega)) | exact p338_K.k2 [] [] _ _ _ (by omega) (by omega) | exact p338_K.symm (p338_K.k2 [] [] _ _ _ (by omega) (by omega))
    | cons c1 C1 =>
      rw [List.forall_mem_cons] at hC
      obtain ⟨hc1, hC1⟩ := hC
      rw [List.pairwise_cons] at hsC
      obtain ⟨hoC1, hsC1⟩ := hsC
      cases D with
      | nil =>
        cases C1 with
        | nil =>
          simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          have sa0 := p338_rowIns_some x [z, y] (A ++ ([c1])) (A) c1 ([]) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          have sa1 := p338_rowIns_none z [y] ((A) ++ x :: ([])) (A ++ ([x])) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩)
          have sa2 := p338_rowIns_some y [] ((A ++ ([x])) ++ [z]) (A ++ ([x])) z ([]) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩) (by omega)
          have sb0 := p338_rowIns_none z [x, y] (A ++ ([c1])) (A ++ ([c1])) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩)
          have sb1 := p338_rowIns_some x [y] ((A ++ ([c1])) ++ [z]) (A) c1 ([z]) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          have sb2 := p338_rowIns_some y [] ((A) ++ x :: ([z])) (A ++ ([x])) z ([]) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩) (by omega)
          constructor
          · rw [sa0, sa1, sa2, sb0, sb1, sb2]
            try simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          · rw [sa0, sa1, sa2, sb0, sb1, sb2]
            simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
            exact p338_K.refl _
        | cons c2 C2 =>
          rw [List.forall_mem_cons] at hC1
          obtain ⟨hc2, hC2⟩ := hC1
          rw [List.pairwise_cons] at hsC1
          obtain ⟨hoC2, hsC2⟩ := hsC1
          have hpc2 : c1 ≤ c2 := hoC1 c2 List.mem_cons_self
          simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          have sa0 := p338_rowIns_some x [z, y] (A ++ (c1 :: (c2 :: (C2)))) (A) c1 (c2 :: (C2)) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          have sa1 := p338_rowIns_none z [y] ((A) ++ x :: (c2 :: (C2))) (A ++ (x :: (c2 :: (C2)))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hC2 e he; omega)⟩)⟩)⟩)
          have sa2 := p338_rowIns_some y [] ((A ++ (x :: (c2 :: (C2)))) ++ [z]) (A ++ ([x])) c2 (C2 ++ ([z])) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩) (by omega)
          have sb0 := p338_rowIns_none z [x, y] (A ++ (c1 :: (c2 :: (C2)))) (A ++ (c1 :: (c2 :: (C2)))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hC2 e he; omega)⟩)⟩)⟩)
          have sb1 := p338_rowIns_some x [y] ((A ++ (c1 :: (c2 :: (C2)))) ++ [z]) (A) c1 (c2 :: (C2 ++ ([z]))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          have sb2 := p338_rowIns_some y [] ((A) ++ x :: (c2 :: (C2 ++ ([z])))) (A ++ ([x])) c2 (C2 ++ ([z])) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩) (by omega)
          constructor
          · rw [sa0, sa1, sa2, sb0, sb1, sb2]
            try simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          · rw [sa0, sa1, sa2, sb0, sb1, sb2]
            simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
            exact p338_K.refl _
      | cons d1 D1 =>
        rw [List.forall_mem_cons] at hD
        obtain ⟨hd1, hD1⟩ := hD
        rw [List.pairwise_cons] at hsD
        obtain ⟨hoD1, hsD1⟩ := hsD
        cases C1 with
        | nil =>
          simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          have sa0 := p338_rowIns_some x [z, y] (A ++ (c1 :: (d1 :: (D1)))) (A) c1 (d1 :: (D1)) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          have sa1 := p338_rowIns_some z [y] ((A) ++ x :: (d1 :: (D1))) (A ++ ([x])) d1 (D1) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩) (by omega)
          have sa2 := p338_rowIns_some y [] ((A ++ ([x])) ++ z :: (D1)) (A ++ ([x])) z (D1) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩) (by omega)
          have sb0 := p338_rowIns_some z [x, y] (A ++ (c1 :: (d1 :: (D1)))) (A ++ ([c1])) d1 (D1) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩) (by omega)
          have sb1 := p338_rowIns_some x [y] ((A ++ ([c1])) ++ z :: (D1)) (A) c1 (z :: (D1)) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          have sb2 := p338_rowIns_some y [] ((A) ++ x :: (z :: (D1))) (A ++ ([x])) z (D1) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩) (by omega)
          constructor
          · rw [sa0, sa1, sa2, sb0, sb1, sb2]
            try simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          · rw [sa0, sa1, sa2, sb0, sb1, sb2]
            simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
            first | exact p338_K.k1 [] [] _ _ _ (by omega) (by omega) | exact p338_K.symm (p338_K.k1 [] [] _ _ _ (by omega) (by omega)) | exact p338_K.k2 [] [] _ _ _ (by omega) (by omega) | exact p338_K.symm (p338_K.k2 [] [] _ _ _ (by omega) (by omega))
        | cons c2 C2 =>
          rw [List.forall_mem_cons] at hC1
          obtain ⟨hc2, hC2⟩ := hC1
          rw [List.pairwise_cons] at hsC1
          obtain ⟨hoC2, hsC2⟩ := hsC1
          have hpc2 : c1 ≤ c2 := hoC1 c2 List.mem_cons_self
          simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          have sa0 := p338_rowIns_some x [z, y] (A ++ (c1 :: (c2 :: (C2 ++ (d1 :: (D1)))))) (A) c1 (c2 :: (C2 ++ (d1 :: (D1)))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          have sa1 := p338_rowIns_some z [y] ((A) ++ x :: (c2 :: (C2 ++ (d1 :: (D1))))) (A ++ (x :: (c2 :: (C2)))) d1 (D1) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hC2 e he; omega)⟩)⟩)⟩) (by omega)
          have sa2 := p338_rowIns_some y [] ((A ++ (x :: (c2 :: (C2)))) ++ z :: (D1)) (A ++ ([x])) c2 (C2 ++ (z :: (D1))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩) (by omega)
          have sb0 := p338_rowIns_some z [x, y] (A ++ (c1 :: (c2 :: (C2 ++ (d1 :: (D1)))))) (A ++ (c1 :: (c2 :: (C2)))) d1 (D1) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hC2 e he; omega)⟩)⟩)⟩) (by omega)
          have sb1 := p338_rowIns_some x [y] ((A ++ (c1 :: (c2 :: (C2)))) ++ z :: (D1)) (A) c1 (c2 :: (C2 ++ (z :: (D1)))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          have sb2 := p338_rowIns_some y [] ((A) ++ x :: (c2 :: (C2 ++ (z :: (D1))))) (A ++ ([x])) c2 (C2 ++ (z :: (D1))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩) (by omega)
          constructor
          · rw [sa0, sa1, sa2, sb0, sb1, sb2]
            try simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          · rw [sa0, sa1, sa2, sb0, sb1, sb2]
            simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
            first | exact p338_K.k1 [] [] _ _ _ (by omega) (by omega) | exact p338_K.symm (p338_K.k1 [] [] _ _ _ (by omega) (by omega)) | exact p338_K.k2 [] [] _ _ _ (by omega) (by omega) | exact p338_K.symm (p338_K.k2 [] [] _ _ _ (by omega) (by omega))
  | cons b1 B1 =>
    rw [List.forall_mem_cons] at hB
    obtain ⟨hb1, hB1⟩ := hB
    rw [List.pairwise_cons] at hsB
    obtain ⟨hoB1, hsB1⟩ := hsB
    cases D with
    | nil =>
      cases C with
      | nil =>
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        have sa0 := p338_rowIns_some x [z, y] (A ++ (b1 :: (B1))) (A) b1 (B1) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        have sa1 := p338_rowIns_none z [y] ((A) ++ x :: (B1)) (A ++ (x :: (B1))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hB1 e he; omega)⟩)⟩)
        have sa2 := p338_rowIns_some y [] ((A ++ (x :: (B1))) ++ [z]) (A ++ (x :: (B1))) z ([]) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hB1 e he; omega)⟩)⟩) (by omega)
        have sb0 := p338_rowIns_none z [x, y] (A ++ (b1 :: (B1))) (A ++ (b1 :: (B1))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hB1 e he; omega)⟩)⟩)
        have sb1 := p338_rowIns_some x [y] ((A ++ (b1 :: (B1))) ++ [z]) (A) b1 (B1 ++ ([z])) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        have sb2 := p338_rowIns_some y [] ((A) ++ x :: (B1 ++ ([z]))) (A ++ (x :: (B1))) z ([]) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hB1 e he; omega)⟩)⟩) (by omega)
        constructor
        · rw [sa0, sa1, sa2, sb0, sb1, sb2]
          try simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        · rw [sa0, sa1, sa2, sb0, sb1, sb2]
          simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          exact p338_K.refl _
      | cons c1 C1 =>
        rw [List.forall_mem_cons] at hC
        obtain ⟨hc1, hC1⟩ := hC
        rw [List.pairwise_cons] at hsC
        obtain ⟨hoC1, hsC1⟩ := hsC
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        have sa0 := p338_rowIns_some x [z, y] (A ++ (b1 :: (B1 ++ (c1 :: (C1))))) (A) b1 (B1 ++ (c1 :: (C1))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        have sa1 := p338_rowIns_none z [y] ((A) ++ x :: (B1 ++ (c1 :: (C1)))) (A ++ (x :: (B1 ++ (c1 :: (C1))))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (List.forall_mem_append.2 ⟨(fun e he => by have h := hB1 e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hC1 e he; omega)⟩)⟩)⟩)⟩)
        have sa2 := p338_rowIns_some y [] ((A ++ (x :: (B1 ++ (c1 :: (C1))))) ++ [z]) (A ++ (x :: (B1))) c1 (C1 ++ ([z])) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hB1 e he; omega)⟩)⟩) (by omega)
        have sb0 := p338_rowIns_none z [x, y] (A ++ (b1 :: (B1 ++ (c1 :: (C1))))) (A ++ (b1 :: (B1 ++ (c1 :: (C1))))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (List.forall_mem_append.2 ⟨(fun e he => by have h := hB1 e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hC1 e he; omega)⟩)⟩)⟩)⟩)
        have sb1 := p338_rowIns_some x [y] ((A ++ (b1 :: (B1 ++ (c1 :: (C1))))) ++ [z]) (A) b1 (B1 ++ (c1 :: (C1 ++ ([z])))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        have sb2 := p338_rowIns_some y [] ((A) ++ x :: (B1 ++ (c1 :: (C1 ++ ([z]))))) (A ++ (x :: (B1))) c1 (C1 ++ ([z])) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hB1 e he; omega)⟩)⟩) (by omega)
        constructor
        · rw [sa0, sa1, sa2, sb0, sb1, sb2]
          try simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        · rw [sa0, sa1, sa2, sb0, sb1, sb2]
          simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          exact p338_K.refl _
    | cons d1 D1 =>
      rw [List.forall_mem_cons] at hD
      obtain ⟨hd1, hD1⟩ := hD
      rw [List.pairwise_cons] at hsD
      obtain ⟨hoD1, hsD1⟩ := hsD
      cases C with
      | nil =>
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        have sa0 := p338_rowIns_some x [z, y] (A ++ (b1 :: (B1 ++ (d1 :: (D1))))) (A) b1 (B1 ++ (d1 :: (D1))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        have sa1 := p338_rowIns_some z [y] ((A) ++ x :: (B1 ++ (d1 :: (D1)))) (A ++ (x :: (B1))) d1 (D1) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hB1 e he; omega)⟩)⟩) (by omega)
        have sa2 := p338_rowIns_some y [] ((A ++ (x :: (B1))) ++ z :: (D1)) (A ++ (x :: (B1))) z (D1) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hB1 e he; omega)⟩)⟩) (by omega)
        have sb0 := p338_rowIns_some z [x, y] (A ++ (b1 :: (B1 ++ (d1 :: (D1))))) (A ++ (b1 :: (B1))) d1 (D1) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hB1 e he; omega)⟩)⟩) (by omega)
        have sb1 := p338_rowIns_some x [y] ((A ++ (b1 :: (B1))) ++ z :: (D1)) (A) b1 (B1 ++ (z :: (D1))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        have sb2 := p338_rowIns_some y [] ((A) ++ x :: (B1 ++ (z :: (D1)))) (A ++ (x :: (B1))) z (D1) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hB1 e he; omega)⟩)⟩) (by omega)
        constructor
        · rw [sa0, sa1, sa2, sb0, sb1, sb2]
          try simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        · rw [sa0, sa1, sa2, sb0, sb1, sb2]
          simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          first | exact p338_K.k1 [] [] _ _ _ (by omega) (by omega) | exact p338_K.symm (p338_K.k1 [] [] _ _ _ (by omega) (by omega)) | exact p338_K.k2 [] [] _ _ _ (by omega) (by omega) | exact p338_K.symm (p338_K.k2 [] [] _ _ _ (by omega) (by omega))
      | cons c1 C1 =>
        rw [List.forall_mem_cons] at hC
        obtain ⟨hc1, hC1⟩ := hC
        rw [List.pairwise_cons] at hsC
        obtain ⟨hoC1, hsC1⟩ := hsC
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        have sa0 := p338_rowIns_some x [z, y] (A ++ (b1 :: (B1 ++ (c1 :: (C1 ++ (d1 :: (D1))))))) (A) b1 (B1 ++ (c1 :: (C1 ++ (d1 :: (D1))))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        have sa1 := p338_rowIns_some z [y] ((A) ++ x :: (B1 ++ (c1 :: (C1 ++ (d1 :: (D1)))))) (A ++ (x :: (B1 ++ (c1 :: (C1))))) d1 (D1) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (List.forall_mem_append.2 ⟨(fun e he => by have h := hB1 e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hC1 e he; omega)⟩)⟩)⟩)⟩) (by omega)
        have sa2 := p338_rowIns_some y [] ((A ++ (x :: (B1 ++ (c1 :: (C1))))) ++ z :: (D1)) (A ++ (x :: (B1))) c1 (C1 ++ (z :: (D1))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hB1 e he; omega)⟩)⟩) (by omega)
        have sb0 := p338_rowIns_some z [x, y] (A ++ (b1 :: (B1 ++ (c1 :: (C1 ++ (d1 :: (D1))))))) (A ++ (b1 :: (B1 ++ (c1 :: (C1))))) d1 (D1) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (List.forall_mem_append.2 ⟨(fun e he => by have h := hB1 e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hC1 e he; omega)⟩)⟩)⟩)⟩) (by omega)
        have sb1 := p338_rowIns_some x [y] ((A ++ (b1 :: (B1 ++ (c1 :: (C1))))) ++ z :: (D1)) (A) b1 (B1 ++ (c1 :: (C1 ++ (z :: (D1))))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        have sb2 := p338_rowIns_some y [] ((A) ++ x :: (B1 ++ (c1 :: (C1 ++ (z :: (D1)))))) (A ++ (x :: (B1))) c1 (C1 ++ (z :: (D1))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hB1 e he; omega)⟩)⟩) (by omega)
        constructor
        · rw [sa0, sa1, sa2, sb0, sb1, sb2]
          try simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        · rw [sa0, sa1, sa2, sb0, sb1, sb2]
          simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          first | exact p338_K.k1 [] [] _ _ _ (by omega) (by omega) | exact p338_K.symm (p338_K.k1 [] [] _ _ _ (by omega) (by omega)) | exact p338_K.k2 [] [] _ _ _ (by omega) (by omega) | exact p338_K.symm (p338_K.k2 [] [] _ _ _ (by omega) (by omega))

theorem p338_tri2 (R : List ℕ) (hR : R.Pairwise (· ≤ ·)) (x y z : ℕ) (hxy : x < y) (hyz : y ≤ z) :
    (p338_rowIns R [y, x, z]).1 = (p338_rowIns R [y, z, x]).1 ∧
    p338_K (p338_rowIns R [y, x, z]).2 (p338_rowIns R [y, z, x]).2 := by
  obtain ⟨A, B, C, D, hRe, hA, hB, hC, hD, hsB, hsC, hsD⟩ := p338_split4 R hR x y z
  subst hRe
  cases C with
  | nil =>
    cases D with
    | nil =>
      cases B with
      | nil =>
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        have sa0 := p338_rowIns_none y [x, z] (A) (A) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega)
        have sa1 := p338_rowIns_some x [z] ((A) ++ [y]) (A) y ([]) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        have sa2 := p338_rowIns_none z [] ((A) ++ x :: ([])) (A ++ ([x])) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩)
        have sb0 := p338_rowIns_none y [z, x] (A) (A) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega)
        have sb1 := p338_rowIns_none z [x] ((A) ++ [y]) (A ++ ([y])) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩)
        have sb2 := p338_rowIns_some x [] ((A ++ ([y])) ++ [z]) (A) y ([z]) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        constructor
        · rw [sa0, sa1, sa2, sb0, sb1, sb2]
          try simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        · rw [sa0, sa1, sa2, sb0, sb1, sb2]
          simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          exact p338_K.refl _
      | cons b1 B1 =>
        rw [List.forall_mem_cons] at hB
        obtain ⟨hb1, hB1⟩ := hB
        rw [List.pairwise_cons] at hsB
        obtain ⟨hoB1, hsB1⟩ := hsB
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        have sa0 := p338_rowIns_none y [x, z] (A ++ (b1 :: (B1))) (A ++ (b1 :: (B1))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hB1 e he; omega)⟩)⟩)
        have sa1 := p338_rowIns_some x [z] ((A ++ (b1 :: (B1))) ++ [y]) (A) b1 (B1 ++ ([y])) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        have sa2 := p338_rowIns_none z [] ((A) ++ x :: (B1 ++ ([y]))) (A ++ (x :: (B1 ++ ([y])))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (List.forall_mem_append.2 ⟨(fun e he => by have h := hB1 e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩)⟩)⟩)
        have sb0 := p338_rowIns_none y [z, x] (A ++ (b1 :: (B1))) (A ++ (b1 :: (B1))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hB1 e he; omega)⟩)⟩)
        have sb1 := p338_rowIns_none z [x] ((A ++ (b1 :: (B1))) ++ [y]) (A ++ (b1 :: (B1 ++ ([y])))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (List.forall_mem_append.2 ⟨(fun e he => by have h := hB1 e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩)⟩)⟩)
        have sb2 := p338_rowIns_some x [] ((A ++ (b1 :: (B1 ++ ([y])))) ++ [z]) (A) b1 (B1 ++ (y :: ([z]))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        constructor
        · rw [sa0, sa1, sa2, sb0, sb1, sb2]
          try simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        · rw [sa0, sa1, sa2, sb0, sb1, sb2]
          simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          exact p338_K.refl _
    | cons d1 D1 =>
      rw [List.forall_mem_cons] at hD
      obtain ⟨hd1, hD1⟩ := hD
      rw [List.pairwise_cons] at hsD
      obtain ⟨hoD1, hsD1⟩ := hsD
      cases B with
      | nil =>
        cases D1 with
        | nil =>
          simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          have sa0 := p338_rowIns_some y [x, z] (A ++ ([d1])) (A) d1 ([]) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          have sa1 := p338_rowIns_some x [z] ((A) ++ y :: ([])) (A) y ([]) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          have sa2 := p338_rowIns_none z [] ((A) ++ x :: ([])) (A ++ ([x])) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩)
          have sb0 := p338_rowIns_some y [z, x] (A ++ ([d1])) (A) d1 ([]) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          have sb1 := p338_rowIns_none z [x] ((A) ++ y :: ([])) (A ++ ([y])) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩)
          have sb2 := p338_rowIns_some x [] ((A ++ ([y])) ++ [z]) (A) y ([z]) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          constructor
          · rw [sa0, sa1, sa2, sb0, sb1, sb2]
            try simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          · rw [sa0, sa1, sa2, sb0, sb1, sb2]
            simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
            exact p338_K.refl _
        | cons d2 D2 =>
          rw [List.forall_mem_cons] at hD1
          obtain ⟨hd2, hD2⟩ := hD1
          rw [List.pairwise_cons] at hsD1
          obtain ⟨hoD2, hsD2⟩ := hsD1
          have hpd2 : d1 ≤ d2 := hoD1 d2 List.mem_cons_self
          simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          have sa0 := p338_rowIns_some y [x, z] (A ++ (d1 :: (d2 :: (D2)))) (A) d1 (d2 :: (D2)) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          have sa1 := p338_rowIns_some x [z] ((A) ++ y :: (d2 :: (D2))) (A) y (d2 :: (D2)) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          have sa2 := p338_rowIns_some z [] ((A) ++ x :: (d2 :: (D2))) (A ++ ([x])) d2 (D2) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩) (by omega)
          have sb0 := p338_rowIns_some y [z, x] (A ++ (d1 :: (d2 :: (D2)))) (A) d1 (d2 :: (D2)) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          have sb1 := p338_rowIns_some z [x] ((A) ++ y :: (d2 :: (D2))) (A ++ ([y])) d2 (D2) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩) (by omega)
          have sb2 := p338_rowIns_some x [] ((A ++ ([y])) ++ z :: (D2)) (A) y (z :: (D2)) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          constructor
          · rw [sa0, sa1, sa2, sb0, sb1, sb2]
            try simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          · rw [sa0, sa1, sa2, sb0, sb1, sb2]
            simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
            first | exact p338_K.k1 [] [] _ _ _ (by omega) (by omega) | exact p338_K.symm (p338_K.k1 [] [] _ _ _ (by omega) (by omega)) | exact p338_K.k2 [] [] _ _ _ (by omega) (by omega) | exact p338_K.symm (p338_K.k2 [] [] _ _ _ (by omega) (by omega))
      | cons b1 B1 =>
        rw [List.forall_mem_cons] at hB
        obtain ⟨hb1, hB1⟩ := hB
        rw [List.pairwise_cons] at hsB
        obtain ⟨hoB1, hsB1⟩ := hsB
        cases D1 with
        | nil =>
          simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          have sa0 := p338_rowIns_some y [x, z] (A ++ (b1 :: (B1 ++ ([d1])))) (A ++ (b1 :: (B1))) d1 ([]) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hB1 e he; omega)⟩)⟩) (by omega)
          have sa1 := p338_rowIns_some x [z] ((A ++ (b1 :: (B1))) ++ y :: ([])) (A) b1 (B1 ++ ([y])) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          have sa2 := p338_rowIns_none z [] ((A) ++ x :: (B1 ++ ([y]))) (A ++ (x :: (B1 ++ ([y])))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (List.forall_mem_append.2 ⟨(fun e he => by have h := hB1 e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩)⟩)⟩)
          have sb0 := p338_rowIns_some y [z, x] (A ++ (b1 :: (B1 ++ ([d1])))) (A ++ (b1 :: (B1))) d1 ([]) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hB1 e he; omega)⟩)⟩) (by omega)
          have sb1 := p338_rowIns_none z [x] ((A ++ (b1 :: (B1))) ++ y :: ([])) (A ++ (b1 :: (B1 ++ ([y])))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (List.forall_mem_append.2 ⟨(fun e he => by have h := hB1 e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩)⟩)⟩)
          have sb2 := p338_rowIns_some x [] ((A ++ (b1 :: (B1 ++ ([y])))) ++ [z]) (A) b1 (B1 ++ (y :: ([z]))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          constructor
          · rw [sa0, sa1, sa2, sb0, sb1, sb2]
            try simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          · rw [sa0, sa1, sa2, sb0, sb1, sb2]
            simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
            exact p338_K.refl _
        | cons d2 D2 =>
          rw [List.forall_mem_cons] at hD1
          obtain ⟨hd2, hD2⟩ := hD1
          rw [List.pairwise_cons] at hsD1
          obtain ⟨hoD2, hsD2⟩ := hsD1
          have hpd2 : d1 ≤ d2 := hoD1 d2 List.mem_cons_self
          simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          have sa0 := p338_rowIns_some y [x, z] (A ++ (b1 :: (B1 ++ (d1 :: (d2 :: (D2)))))) (A ++ (b1 :: (B1))) d1 (d2 :: (D2)) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hB1 e he; omega)⟩)⟩) (by omega)
          have sa1 := p338_rowIns_some x [z] ((A ++ (b1 :: (B1))) ++ y :: (d2 :: (D2))) (A) b1 (B1 ++ (y :: (d2 :: (D2)))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          have sa2 := p338_rowIns_some z [] ((A) ++ x :: (B1 ++ (y :: (d2 :: (D2))))) (A ++ (x :: (B1 ++ ([y])))) d2 (D2) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (List.forall_mem_append.2 ⟨(fun e he => by have h := hB1 e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩)⟩)⟩) (by omega)
          have sb0 := p338_rowIns_some y [z, x] (A ++ (b1 :: (B1 ++ (d1 :: (d2 :: (D2)))))) (A ++ (b1 :: (B1))) d1 (d2 :: (D2)) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hB1 e he; omega)⟩)⟩) (by omega)
          have sb1 := p338_rowIns_some z [x] ((A ++ (b1 :: (B1))) ++ y :: (d2 :: (D2))) (A ++ (b1 :: (B1 ++ ([y])))) d2 (D2) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (List.forall_mem_append.2 ⟨(fun e he => by have h := hB1 e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => absurd he List.not_mem_nil)⟩)⟩)⟩)⟩) (by omega)
          have sb2 := p338_rowIns_some x [] ((A ++ (b1 :: (B1 ++ ([y])))) ++ z :: (D2)) (A) b1 (B1 ++ (y :: (z :: (D2)))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
          constructor
          · rw [sa0, sa1, sa2, sb0, sb1, sb2]
            try simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          · rw [sa0, sa1, sa2, sb0, sb1, sb2]
            simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
            first | exact p338_K.k1 [] [] _ _ _ (by omega) (by omega) | exact p338_K.symm (p338_K.k1 [] [] _ _ _ (by omega) (by omega)) | exact p338_K.k2 [] [] _ _ _ (by omega) (by omega) | exact p338_K.symm (p338_K.k2 [] [] _ _ _ (by omega) (by omega))
  | cons c1 C1 =>
    rw [List.forall_mem_cons] at hC
    obtain ⟨hc1, hC1⟩ := hC
    rw [List.pairwise_cons] at hsC
    obtain ⟨hoC1, hsC1⟩ := hsC
    cases B with
    | nil =>
      cases D with
      | nil =>
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        have sa0 := p338_rowIns_some y [x, z] (A ++ (c1 :: (C1))) (A) c1 (C1) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        have sa1 := p338_rowIns_some x [z] ((A) ++ y :: (C1)) (A) y (C1) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        have sa2 := p338_rowIns_none z [] ((A) ++ x :: (C1)) (A ++ (x :: (C1))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hC1 e he; omega)⟩)⟩)
        have sb0 := p338_rowIns_some y [z, x] (A ++ (c1 :: (C1))) (A) c1 (C1) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        have sb1 := p338_rowIns_none z [x] ((A) ++ y :: (C1)) (A ++ (y :: (C1))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hC1 e he; omega)⟩)⟩)
        have sb2 := p338_rowIns_some x [] ((A ++ (y :: (C1))) ++ [z]) (A) y (C1 ++ ([z])) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        constructor
        · rw [sa0, sa1, sa2, sb0, sb1, sb2]
          try simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        · rw [sa0, sa1, sa2, sb0, sb1, sb2]
          simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          exact p338_K.refl _
      | cons d1 D1 =>
        rw [List.forall_mem_cons] at hD
        obtain ⟨hd1, hD1⟩ := hD
        rw [List.pairwise_cons] at hsD
        obtain ⟨hoD1, hsD1⟩ := hsD
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        have sa0 := p338_rowIns_some y [x, z] (A ++ (c1 :: (C1 ++ (d1 :: (D1))))) (A) c1 (C1 ++ (d1 :: (D1))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        have sa1 := p338_rowIns_some x [z] ((A) ++ y :: (C1 ++ (d1 :: (D1)))) (A) y (C1 ++ (d1 :: (D1))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        have sa2 := p338_rowIns_some z [] ((A) ++ x :: (C1 ++ (d1 :: (D1)))) (A ++ (x :: (C1))) d1 (D1) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hC1 e he; omega)⟩)⟩) (by omega)
        have sb0 := p338_rowIns_some y [z, x] (A ++ (c1 :: (C1 ++ (d1 :: (D1))))) (A) c1 (C1 ++ (d1 :: (D1))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        have sb1 := p338_rowIns_some z [x] ((A) ++ y :: (C1 ++ (d1 :: (D1)))) (A ++ (y :: (C1))) d1 (D1) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hC1 e he; omega)⟩)⟩) (by omega)
        have sb2 := p338_rowIns_some x [] ((A ++ (y :: (C1))) ++ z :: (D1)) (A) y (C1 ++ (z :: (D1))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        constructor
        · rw [sa0, sa1, sa2, sb0, sb1, sb2]
          try simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        · rw [sa0, sa1, sa2, sb0, sb1, sb2]
          simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          first | exact p338_K.k1 [] [] _ _ _ (by omega) (by omega) | exact p338_K.symm (p338_K.k1 [] [] _ _ _ (by omega) (by omega)) | exact p338_K.k2 [] [] _ _ _ (by omega) (by omega) | exact p338_K.symm (p338_K.k2 [] [] _ _ _ (by omega) (by omega))
    | cons b1 B1 =>
      rw [List.forall_mem_cons] at hB
      obtain ⟨hb1, hB1⟩ := hB
      rw [List.pairwise_cons] at hsB
      obtain ⟨hoB1, hsB1⟩ := hsB
      cases D with
      | nil =>
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        have sa0 := p338_rowIns_some y [x, z] (A ++ (b1 :: (B1 ++ (c1 :: (C1))))) (A ++ (b1 :: (B1))) c1 (C1) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hB1 e he; omega)⟩)⟩) (by omega)
        have sa1 := p338_rowIns_some x [z] ((A ++ (b1 :: (B1))) ++ y :: (C1)) (A) b1 (B1 ++ (y :: (C1))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        have sa2 := p338_rowIns_none z [] ((A) ++ x :: (B1 ++ (y :: (C1)))) (A ++ (x :: (B1 ++ (y :: (C1))))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (List.forall_mem_append.2 ⟨(fun e he => by have h := hB1 e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hC1 e he; omega)⟩)⟩)⟩)⟩)
        have sb0 := p338_rowIns_some y [z, x] (A ++ (b1 :: (B1 ++ (c1 :: (C1))))) (A ++ (b1 :: (B1))) c1 (C1) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hB1 e he; omega)⟩)⟩) (by omega)
        have sb1 := p338_rowIns_none z [x] ((A ++ (b1 :: (B1))) ++ y :: (C1)) (A ++ (b1 :: (B1 ++ (y :: (C1))))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (List.forall_mem_append.2 ⟨(fun e he => by have h := hB1 e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hC1 e he; omega)⟩)⟩)⟩)⟩)
        have sb2 := p338_rowIns_some x [] ((A ++ (b1 :: (B1 ++ (y :: (C1))))) ++ [z]) (A) b1 (B1 ++ (y :: (C1 ++ ([z])))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        constructor
        · rw [sa0, sa1, sa2, sb0, sb1, sb2]
          try simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        · rw [sa0, sa1, sa2, sb0, sb1, sb2]
          simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          exact p338_K.refl _
      | cons d1 D1 =>
        rw [List.forall_mem_cons] at hD
        obtain ⟨hd1, hD1⟩ := hD
        rw [List.pairwise_cons] at hsD
        obtain ⟨hoD1, hsD1⟩ := hsD
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        have sa0 := p338_rowIns_some y [x, z] (A ++ (b1 :: (B1 ++ (c1 :: (C1 ++ (d1 :: (D1))))))) (A ++ (b1 :: (B1))) c1 (C1 ++ (d1 :: (D1))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hB1 e he; omega)⟩)⟩) (by omega)
        have sa1 := p338_rowIns_some x [z] ((A ++ (b1 :: (B1))) ++ y :: (C1 ++ (d1 :: (D1)))) (A) b1 (B1 ++ (y :: (C1 ++ (d1 :: (D1))))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        have sa2 := p338_rowIns_some z [] ((A) ++ x :: (B1 ++ (y :: (C1 ++ (d1 :: (D1)))))) (A ++ (x :: (B1 ++ (y :: (C1))))) d1 (D1) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (List.forall_mem_append.2 ⟨(fun e he => by have h := hB1 e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hC1 e he; omega)⟩)⟩)⟩)⟩) (by omega)
        have sb0 := p338_rowIns_some y [z, x] (A ++ (b1 :: (B1 ++ (c1 :: (C1 ++ (d1 :: (D1))))))) (A ++ (b1 :: (B1))) c1 (C1 ++ (d1 :: (D1))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hB1 e he; omega)⟩)⟩) (by omega)
        have sb1 := p338_rowIns_some z [x] ((A ++ (b1 :: (B1))) ++ y :: (C1 ++ (d1 :: (D1)))) (A ++ (b1 :: (B1 ++ (y :: (C1))))) d1 (D1) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (List.forall_mem_append.2 ⟨(fun e he => by have h := hA e he; omega), (List.forall_mem_cons.2 ⟨by omega, (List.forall_mem_append.2 ⟨(fun e he => by have h := hB1 e he; omega), (List.forall_mem_cons.2 ⟨by omega, (fun e he => by have h := hC1 e he; omega)⟩)⟩)⟩)⟩) (by omega)
        have sb2 := p338_rowIns_some x [] ((A ++ (b1 :: (B1 ++ (y :: (C1))))) ++ z :: (D1)) (A) b1 (B1 ++ (y :: (C1 ++ (z :: (D1))))) (by first | rfl | simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) (fun e he => by have h := hA e he; omega) (by omega)
        constructor
        · rw [sa0, sa1, sa2, sb0, sb1, sb2]
          try simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        · rw [sa0, sa1, sa2, sb0, sb1, sb2]
          simp only [p338_rowIns, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          first | exact p338_K.k1 [] [] _ _ _ (by omega) (by omega) | exact p338_K.symm (p338_K.k1 [] [] _ _ _ (by omega) (by omega)) | exact p338_K.k2 [] [] _ _ _ (by omega) (by omega) | exact p338_K.symm (p338_K.k2 [] [] _ _ _ (by omega) (by omega))


theorem p338_rowIns_append : ∀ (α γ R : List ℕ), p338_rowIns R (α ++ γ) =
    ((p338_rowIns (p338_rowIns R α).1 γ).1,
      (p338_rowIns R α).2 ++ (p338_rowIns (p338_rowIns R α).1 γ).2) := by
  intro α
  induction α with
  | nil => intro γ R; rfl
  | cons x α ih =>
    intro γ R
    cases hbo : (OMA.S_mo_486794.bump x R).2 with
    | none =>
      rw [List.cons_append, p338_rowIns_cons_none R x _ hbo, p338_rowIns_cons_none R x _ hbo, ih]
    | some y =>
      rw [List.cons_append, p338_rowIns_cons_some R x _ y hbo, p338_rowIns_cons_some R x _ y hbo, ih]
      rfl

theorem p338_rowIns_sorted : ∀ (w R : List ℕ), R.Pairwise (· ≤ ·) →
    (p338_rowIns R w).1.Pairwise (· ≤ ·) := by
  intro w
  induction w with
  | nil => intro R h; exact h
  | cons x w ih =>
    intro R h
    cases hbo : (OMA.S_mo_486794.bump x R).2 with
    | none => rw [p338_rowIns_cons_none R x _ hbo]; exact ih _ (p338_bump_sorted x R h)
    | some y => rw [p338_rowIns_cons_some R x _ y hbo]; exact ih _ (p338_bump_sorted x R h)

theorem p338_rowIns_length : ∀ (w R : List ℕ), (p338_rowIns R w).2.length ≤ w.length := by
  intro w
  induction w with
  | nil => intro R; exact Nat.le_refl 0
  | cons x w ih =>
    intro R
    cases hbo : (OMA.S_mo_486794.bump x R).2 with
    | none =>
      rw [p338_rowIns_cons_none R x _ hbo]
      exact Nat.le_trans (ih _) (Nat.le_succ _)
    | some y =>
      rw [p338_rowIns_cons_some R x _ y hbo]
      exact Nat.succ_le_succ (ih _)

/-- C3 (row lemma). -/
theorem p338_rowIns_K {w w' : List ℕ} (h : p338_K w w') : ∀ (R : List ℕ), R.Pairwise (· ≤ ·) →
    (p338_rowIns R w).1 = (p338_rowIns R w').1 ∧ p338_K (p338_rowIns R w).2 (p338_rowIns R w').2 := by
  induction h with
  | refl w => intro R _; exact ⟨rfl, p338_K.refl _⟩
  | symm _ ih => intro R hR; exact ⟨(ih R hR).1.symm, p338_K.symm (ih R hR).2⟩
  | trans _ _ ih1 ih2 =>
    intro R hR
    exact ⟨(ih1 R hR).1.trans (ih2 R hR).1, p338_K.trans (ih1 R hR).2 (ih2 R hR).2⟩
  | k1 α β x y z h1 h2 =>
    intro R hR
    have hR1 := p338_rowIns_sorted α R hR
    obtain ⟨t1, t2⟩ := p338_tri1 (p338_rowIns R α).1 hR1 x y z h1 h2
    have e1 : p338_rowIns (p338_rowIns R α).1 (x :: z :: y :: β) = _ :=
      p338_rowIns_append [x, z, y] β (p338_rowIns R α).1
    have e2 : p338_rowIns (p338_rowIns R α).1 (z :: x :: y :: β) = _ :=
      p338_rowIns_append [z, x, y] β (p338_rowIns R α).1
    rw [p338_rowIns_append α _ R, p338_rowIns_append α _ R, e1, e2, t1]
    exact ⟨rfl, p338_K_append_left _ (p338_K_append_right _ t2)⟩
  | k2 α β x y z h1 h2 =>
    intro R hR
    have hR1 := p338_rowIns_sorted α R hR
    obtain ⟨t1, t2⟩ := p338_tri2 (p338_rowIns R α).1 hR1 x y z h1 h2
    have e1 : p338_rowIns (p338_rowIns R α).1 (y :: x :: z :: β) = _ :=
      p338_rowIns_append [y, x, z] β (p338_rowIns R α).1
    have e2 : p338_rowIns (p338_rowIns R α).1 (y :: z :: x :: β) = _ :=
      p338_rowIns_append [y, z, x] β (p338_rowIns R α).1
    rw [p338_rowIns_append α _ R, p338_rowIns_append α _ R, e1, e2, t1]
    exact ⟨rfl, p338_K_append_left _ (p338_K_append_right _ t2)⟩

theorem p338_ins_cons_row : ∀ (w R : List ℕ) (T : List (List ℕ)),
    p338_ins (R :: T) w = (p338_rowIns R w).1 :: p338_ins T (p338_rowIns R w).2 := by
  intro w
  induction w with
  | nil => intro R T; rfl
  | cons x w ih =>
    intro R T
    cases hbo : (OMA.S_mo_486794.bump x R).2 with
    | none =>
      rw [p338_rowIns_cons_none R x _ hbo]
      show p338_ins (OMA.S_mo_486794.insertRow x (R :: T)).1 w = _
      rw [p338_insertRow_none x R T hbo]
      exact ih _ T
    | some y =>
      rw [p338_rowIns_cons_some R x _ y hbo]
      show p338_ins (OMA.S_mo_486794.insertRow x (R :: T)).1 w = _
      rw [p338_insertRow_some x y R T hbo]
      exact ih _ _

theorem p338_K_length {w w' : List ℕ} (h : p338_K w w') : w.length = w'.length := by
  induction h with
  | refl w => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | k1 α β x y z h1 h2 => simp only [List.length_append, List.length_cons]
  | k2 α β x y z h1 h2 => simp only [List.length_append, List.length_cons]

theorem p338_ins_nil_cons (x : ℕ) (w : List ℕ) : p338_ins [] (x :: w) = p338_ins [[]] (x :: w) := rfl

theorem p338_ins_K_aux : ∀ (n : ℕ) (T : List (List ℕ)) (w w' : List ℕ), w.length ≤ n →
    (∀ r ∈ T, r.Pairwise (· ≤ ·)) → p338_K w w' → p338_ins T w = p338_ins T w' := by
  intro n
  induction n with
  | zero =>
    intro T w w' hn _ hK
    have hw : w = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)
    have hw' : w' = [] := by
      have := p338_K_length hK
      rw [hw] at this
      exact List.length_eq_zero_iff.1 this.symm
    rw [hw, hw']
  | succ n ih =>
    intro T
    induction T with
    | nil =>
      intro w w' hn _ hK
      cases w with
      | nil =>
        have hw' : w' = [] := List.length_eq_zero_iff.1 (p338_K_length hK).symm
        rw [hw']
      | cons x w1 =>
        cases w' with
        | nil => exact absurd (p338_K_length hK) (by simp)
        | cons x' w1' =>
          obtain ⟨r1, r2⟩ := p338_rowIns_K hK [] List.Pairwise.nil
          rw [p338_ins_nil_cons, p338_ins_nil_cons, p338_ins_cons_row, p338_ins_cons_row, r1]
          have hlen : (p338_rowIns [] (x :: w1)).2.length ≤ n := by
            have e : p338_rowIns [] (x :: w1) = p338_rowIns [x] w1 :=
              p338_rowIns_cons_none [] x w1 rfl
            rw [e]
            exact Nat.le_trans (p338_rowIns_length w1 [x]) (Nat.le_of_succ_le_succ hn)
          rw [ih [] _ _ hlen (by simp) r2]
    | cons R T0 ihT =>
      intro w w' hn hT hK
      obtain ⟨r1, r2⟩ := p338_rowIns_K hK R (hT R List.mem_cons_self)
      rw [p338_ins_cons_row, p338_ins_cons_row, r1]
      have hlen : (p338_rowIns R w).2.length ≤ n + 1 := Nat.le_trans (p338_rowIns_length w R) hn
      rw [ihT _ _ hlen (fun r hr => hT r (List.mem_cons_of_mem _ hr)) r2]

/-- C4: Knuth equivalent words have the same insertion tableau. -/
theorem p338_ins_eq_of_knuth (w w' : List ℕ) (h : p338_K w w') : p338_ins [] w = p338_ins [] w' :=
  p338_ins_K_aux w.length [] w w' (Nat.le_refl _) (by simp) h

/-! Module D: crystal operators -/

def p338_M (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: w => if x = a then p338_M a w + 1 else if x = a + 1 then p338_M a w - 1 else p338_M a w

def p338_f (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: w => if p338_M a w = 0 then (if x = a then (a+1) :: w else x :: w) else x :: p338_f a w

theorem p338_cr_k1_abs (a μ : ℕ) (β φ : List ℕ) (x y z : ℕ) (h1 : x ≤ y) (h2 : y < z) :
    (if x = a then (if z = a then (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ) + 1 else if z = a + 1 then (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ) - 1 else (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ)) + 1 else if x = a + 1 then (if z = a then (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ) + 1 else if z = a + 1 then (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ) - 1 else (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ)) - 1 else (if z = a then (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ) + 1 else if z = a + 1 then (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ) - 1 else (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ))) =
    (if z = a then (if x = a then (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ) + 1 else if x = a + 1 then (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ) - 1 else (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ)) + 1 else if z = a + 1 then (if x = a then (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ) + 1 else if x = a + 1 then (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ) - 1 else (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ)) - 1 else (if x = a then (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ) + 1 else if x = a + 1 then (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ) - 1 else (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ))) ∧
    (0 < (if x = a then (if z = a then (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ) + 1 else if z = a + 1 then (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ) - 1 else (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ)) + 1 else if x = a + 1 then (if z = a then (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ) + 1 else if z = a + 1 then (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ) - 1 else (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ)) - 1 else (if z = a then (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ) + 1 else if z = a + 1 then (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ) - 1 else (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ))) →
      p338_K (if (if z = a then (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ) + 1 else if z = a + 1 then (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ) - 1 else (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ)) = 0 then (if x = a then (a + 1) :: (z :: y :: β) else x :: (z :: y :: β)) else x :: (if (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ) = 0 then (if z = a then (a + 1) :: (y :: β) else z :: (y :: β)) else z :: (if μ = 0 then (if y = a then (a + 1) :: β else y :: β) else y :: φ)))
        (if (if x = a then (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ) + 1 else if x = a + 1 then (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ) - 1 else (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ)) = 0 then (if z = a then (a + 1) :: (x :: y :: β) else z :: (x :: y :: β)) else z :: (if (if y = a then μ + 1 else if y = a + 1 then μ - 1 else μ) = 0 then (if x = a then (a + 1) :: (y :: β) else x :: (y :: β)) else x :: (if μ = 0 then (if y = a then (a + 1) :: β else y :: β) else y :: φ)))) := by
  constructor
  · split_ifs <;> omega
  · split_ifs <;> first
      | contradiction
      | omega
      | (intro _
         subst_vars
         first
          | exact p338_K.refl _
          | exact p338_K.k1 [] _ _ _ _ (by omega) (by omega)
          | exact p338_K.symm (p338_K.k1 [] _ _ _ _ (by omega) (by omega))
          | exact p338_K.k2 [] _ _ _ _ (by omega) (by omega)
          | exact p338_K.symm (p338_K.k2 [] _ _ _ _ (by omega) (by omega))
          | omega)

theorem p338_cr_k2_abs (a μ : ℕ) (β φ : List ℕ) (x y z : ℕ) (h1 : x < y) (h2 : y ≤ z) :
    (if y = a then (if x = a then (if z = a then μ + 1 else if z = a + 1 then μ - 1 else μ) + 1 else if x = a + 1 then (if z = a then μ + 1 else if z = a + 1 then μ - 1 else μ) - 1 else (if z = a then μ + 1 else if z = a + 1 then μ - 1 else μ)) + 1 else if y = a + 1 then (if x = a then (if z = a then μ + 1 else if z = a + 1 then μ - 1 else μ) + 1 else if x = a + 1 then (if z = a then μ + 1 else if z = a + 1 then μ - 1 else μ) - 1 else (if z = a then μ + 1 else if z = a + 1 then μ - 1 else μ)) - 1 else (if x = a then (if z = a then μ + 1 else if z = a + 1 then μ - 1 else μ) + 1 else if x = a + 1 then (if z = a then μ + 1 else if z = a + 1 then μ - 1 else μ) - 1 else (if z = a then μ + 1 else if z = a + 1 then μ - 1 else μ))) =
    (if y = a then (if z = a then (if x = a then μ + 1 else if x = a + 1 then μ - 1 else μ) + 1 else if z = a + 1 then (if x = a then μ + 1 else if x = a + 1 then μ - 1 else μ) - 1 else (if x = a then μ + 1 else if x = a + 1 then μ - 1 else μ)) + 1 else if y = a + 1 then (if z = a then (if x = a then μ + 1 else if x = a + 1 then μ - 1 else μ) + 1 else if z = a + 1 then (if x = a then μ + 1 else if x = a + 1 then μ - 1 else μ) - 1 else (if x = a then μ + 1 else if x = a + 1 then μ - 1 else μ)) - 1 else (if z = a then (if x = a then μ + 1 else if x = a + 1 then μ - 1 else μ) + 1 else if z = a + 1 then (if x = a then μ + 1 else if x = a + 1 then μ - 1 else μ) - 1 else (if x = a then μ + 1 else if x = a + 1 then μ - 1 else μ))) ∧
    (0 < (if y = a then (if x = a then (if z = a then μ + 1 else if z = a + 1 then μ - 1 else μ) + 1 else if x = a + 1 then (if z = a then μ + 1 else if z = a + 1 then μ - 1 else μ) - 1 else (if z = a then μ + 1 else if z = a + 1 then μ - 1 else μ)) + 1 else if y = a + 1 then (if x = a then (if z = a then μ + 1 else if z = a + 1 then μ - 1 else μ) + 1 else if x = a + 1 then (if z = a then μ + 1 else if z = a + 1 then μ - 1 else μ) - 1 else (if z = a then μ + 1 else if z = a + 1 then μ - 1 else μ)) - 1 else (if x = a then (if z = a then μ + 1 else if z = a + 1 then μ - 1 else μ) + 1 else if x = a + 1 then (if z = a then μ + 1 else if z = a + 1 then μ - 1 else μ) - 1 else (if z = a then μ + 1 else if z = a + 1 then μ - 1 else μ))) →
      p338_K (if (if x = a then (if z = a then μ + 1 else if z = a + 1 then μ - 1 else μ) + 1 else if x = a + 1 then (if z = a then μ + 1 else if z = a + 1 then μ - 1 else μ) - 1 else (if z = a then μ + 1 else if z = a + 1 then μ - 1 else μ)) = 0 then (if y = a then (a + 1) :: (x :: z :: β) else y :: (x :: z :: β)) else y :: (if (if z = a then μ + 1 else if z = a + 1 then μ - 1 else μ) = 0 then (if x = a then (a + 1) :: (z :: β) else x :: (z :: β)) else x :: (if μ = 0 then (if z = a then (a + 1) :: β else z :: β) else z :: φ)))
        (if (if z = a then (if x = a then μ + 1 else if x = a + 1 then μ - 1 else μ) + 1 else if z = a + 1 then (if x = a then μ + 1 else if x = a + 1 then μ - 1 else μ) - 1 else (if x = a then μ + 1 else if x = a + 1 then μ - 1 else μ)) = 0 then (if y = a then (a + 1) :: (z :: x :: β) else y :: (z :: x :: β)) else y :: (if (if x = a then μ + 1 else if x = a + 1 then μ - 1 else μ) = 0 then (if z = a then (a + 1) :: (x :: β) else z :: (x :: β)) else z :: (if μ = 0 then (if x = a then (a + 1) :: β else x :: β) else x :: φ)))) := by
  constructor
  · split_ifs <;> omega
  · split_ifs <;> first
      | contradiction
      | omega
      | (intro _
         subst_vars
         first
          | exact p338_K.refl _
          | exact p338_K.k1 [] _ _ _ _ (by omega) (by omega)
          | exact p338_K.symm (p338_K.k1 [] _ _ _ _ (by omega) (by omega))
          | exact p338_K.k2 [] _ _ _ _ (by omega) (by omega)
          | exact p338_K.symm (p338_K.k2 [] _ _ _ _ (by omega) (by omega))
          | omega)

theorem p338_cr_k1 (a : ℕ) (β : List ℕ) (x y z : ℕ) (h1 : x ≤ y) (h2 : y < z) :
    p338_M a (x :: z :: y :: β) = p338_M a (z :: x :: y :: β) ∧
    (0 < p338_M a (x :: z :: y :: β) →
      p338_K (p338_f a (x :: z :: y :: β)) (p338_f a (z :: x :: y :: β))) :=
  p338_cr_k1_abs a (p338_M a β) β (p338_f a β) x y z h1 h2

theorem p338_cr_k2 (a : ℕ) (β : List ℕ) (x y z : ℕ) (h1 : x < y) (h2 : y ≤ z) :
    p338_M a (y :: x :: z :: β) = p338_M a (y :: z :: x :: β) ∧
    (0 < p338_M a (y :: x :: z :: β) →
      p338_K (p338_f a (y :: x :: z :: β)) (p338_f a (y :: z :: x :: β))) :=
  p338_cr_k2_abs a (p338_M a β) β (p338_f a β) x y z h1 h2

theorem p338_cr_prefix (a : ℕ) (w1 w2 : List ℕ) (hM : p338_M a w1 = p338_M a w2) (hK : p338_K w1 w2)
    (hf : 0 < p338_M a w1 → p338_K (p338_f a w1) (p338_f a w2)) : ∀ (α : List ℕ),
    p338_M a (α ++ w1) = p338_M a (α ++ w2) ∧ p338_K (α ++ w1) (α ++ w2) ∧
    (0 < p338_M a (α ++ w1) → p338_K (p338_f a (α ++ w1)) (p338_f a (α ++ w2))) := by
  intro α
  induction α with
  | nil => exact ⟨hM, hK, hf⟩
  | cons x α ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨?_, p338_K_cons x i2, ?_⟩
    · simp only [List.cons_append, p338_M, i1]
    · intro _
      simp only [List.cons_append, p338_f]
      rw [← i1]
      by_cases h0 : p338_M a (α ++ w1) = 0
      · rw [if_pos h0, if_pos h0]
        by_cases hx : x = a
        · rw [if_pos hx, if_pos hx]; exact p338_K_cons _ i2
        · rw [if_neg hx, if_neg hx]; exact p338_K_cons _ i2
      · rw [if_neg h0, if_neg h0]
        exact p338_K_cons _ (i3 (Nat.pos_of_ne_zero h0))

/-- D3. -/
theorem p338_cr (a : ℕ) {w w' : List ℕ} (h : p338_K w w') :
    p338_M a w = p338_M a w' ∧ (0 < p338_M a w → p338_K (p338_f a w) (p338_f a w')) := by
  induction h with
  | refl w => exact ⟨rfl, fun _ => p338_K.refl _⟩
  | symm _ ih => exact ⟨ih.1.symm, fun hp => p338_K.symm (ih.2 (by rw [ih.1]; exact hp))⟩
  | trans _ _ ih1 ih2 =>
    exact ⟨ih1.1.trans ih2.1, fun hp => p338_K.trans (ih1.2 hp) (ih2.2 (by rw [← ih1.1]; exact hp))⟩
  | k1 α β x y z h1 h2 =>
    obtain ⟨c1, c2⟩ := p338_cr_k1 a β x y z h1 h2
    obtain ⟨r1, _, r3⟩ := p338_cr_prefix a _ _ c1 (p338_K.k1 [] β x y z h1 h2) c2 α
    exact ⟨r1, r3⟩
  | k2 α β x y z h1 h2 =>
    obtain ⟨c1, c2⟩ := p338_cr_k2 a β x y z h1 h2
    obtain ⟨r1, _, r3⟩ := p338_cr_prefix a _ _ c1 (p338_K.k2 [] β x y z h1 h2) c2 α
    exact ⟨r1, r3⟩

theorem p338_M_knuth (a : ℕ) (w w' : List ℕ) (h : p338_K w w') : p338_M a w = p338_M a w' :=
  (p338_cr a h).1

theorem p338_f_knuth (a : ℕ) (w w' : List ℕ) (h : p338_K w w') (hpos : 0 < p338_M a w) :
    p338_K (p338_f a w) (p338_f a w') := (p338_cr a h).2 hpos

def p338_Phi (L : ℕ) (m : List ℕ) : ℕ → Bool → ℕ → List ℕ → List ℕ × ℕ
  | 0, _, i, u => (u, i)
  | n+1, first, i, u =>
    if i + 1 < L ∧ p338_M (L - 2 - i) u = m[i]?.getD 0 - m[i+1]?.getD 0 + (if first then 0 else 1)
    then p338_Phi L m n false (i+1) (p338_f (L - 2 - i) u) else (u, i)

/-- D4. -/
theorem p338_Phi_knuth (L : ℕ) (m : List ℕ) : ∀ (n : ℕ) (first : Bool) (i : ℕ) (u u' : List ℕ),
    p338_K u u' → (first = true → m[i+1]?.getD 0 < m[i]?.getD 0) →
    (p338_Phi L m n first i u).2 = (p338_Phi L m n first i u').2 ∧
    p338_K (p338_Phi L m n first i u).1 (p338_Phi L m n first i u').1 := by
  intro n
  induction n with
  | zero => intro first i u u' hK _; exact ⟨rfl, hK⟩
  | succ n ih =>
    intro first i u u' hK hfirst
    simp only [p338_Phi]
    rw [← p338_M_knuth (L - 2 - i) u u' hK]
    by_cases hc : i + 1 < L ∧ p338_M (L - 2 - i) u =
        m[i]?.getD 0 - m[i+1]?.getD 0 + (if first then 0 else 1)
    · rw [if_pos hc, if_pos hc]
      have hpos : 0 < p338_M (L - 2 - i) u := by
        rw [hc.2]
        cases first with
        | false => simp
        | true => have := hfirst rfl; simp; omega
      exact ih false (i+1) _ _ (p338_f_knuth _ u u' hK hpos) (fun h => absurd h (by simp))
    · rw [if_neg hc, if_neg hc]
      exact ⟨rfl, hK⟩

/-! Module E1: words - prefix sums, D1 -/

theorem p338_M_cons_a (a x : ℕ) (w : List ℕ) (h : x = a) : p338_M a (x :: w) = p338_M a w + 1 := by
  simp only [p338_M, if_pos h]

theorem p338_M_cons_b (a x : ℕ) (w : List ℕ) (h1 : ¬ x = a) (h : x = a + 1) :
    p338_M a (x :: w) = p338_M a w - 1 := by
  simp only [p338_M, if_neg h1, if_pos h]

theorem p338_M_cons_o (a x : ℕ) (w : List ℕ) (h1 : ¬ x = a) (h2 : ¬ x = a + 1) :
    p338_M a (x :: w) = p338_M a w := by
  simp only [p338_M, if_neg h1, if_neg h2]

theorem p338_M_le (a : ℕ) : ∀ (w : List ℕ) (θ : ℕ),
    (∀ k, (w.take k).count a ≤ (w.take k).count (a+1) + θ) → p338_M a w ≤ θ := by
  intro w
  induction w with
  | nil => intro θ _; exact Nat.zero_le _
  | cons x w ih =>
    intro θ h
    by_cases hxa : x = a
    · have h1 := h 1
      simp [List.count_cons, hxa] at h1
      have h' : ∀ k, (w.take k).count a ≤ (w.take k).count (a+1) + (θ - 1) := by
        intro k
        have h2 := h (k+1)
        simp [List.count_cons, hxa] at h2
        omega
      have := ih (θ - 1) h'
      rw [p338_M_cons_a a x w hxa]; omega
    · by_cases hxb : x = a + 1
      · have h' : ∀ k, (w.take k).count a ≤ (w.take k).count (a+1) + (θ + 1) := by
          intro k
          have h2 := h (k+1)
          simp [List.count_cons, hxb] at h2
          omega
        have := ih (θ + 1) h'
        rw [p338_M_cons_b a x w hxa hxb]; omega
      · have h' : ∀ k, (w.take k).count a ≤ (w.take k).count (a+1) + θ := by
          intro k
          have h2 := h (k+1)
          simp [List.count_cons, hxa, hxb] at h2
          omega
        rw [p338_M_cons_o a x w hxa hxb]; exact ih θ h'

/-- D1. -/
theorem p338_f_char (a : ℕ) (w2 : List ℕ) (h2 : p338_M a w2 = 0) : ∀ (w1 : List ℕ),
    (∀ k, (w1.drop k).count (a+1) ≤ (w1.drop k).count a) →
    p338_f a (w1 ++ a :: w2) = w1 ++ (a+1) :: w2 ∧
    p338_M a (w1 ++ a :: w2) + w1.count (a+1) = w1.count a + 1 := by
  intro w1
  induction w1 with
  | nil =>
    intro _
    refine ⟨?_, ?_⟩
    · show p338_f a (a :: w2) = (a+1) :: w2
      simp only [p338_f, if_pos h2, if_true]
    · show p338_M a (a :: w2) + 0 = 0 + 1
      rw [p338_M_cons_a a a w2 rfl, h2]
  | cons x w1 ih =>
    intro h
    have h' : ∀ k, (w1.drop k).count (a+1) ≤ (w1.drop k).count a := fun k => h (k+1)
    obtain ⟨i1, i2⟩ := ih h'
    have h0 := h' 0
    rw [List.drop_zero] at h0
    have hne : ¬ p338_M a (w1 ++ a :: w2) = 0 := by omega
    refine ⟨?_, ?_⟩
    · show p338_f a (x :: (w1 ++ a :: w2)) = x :: (w1 ++ (a+1) :: w2)
      simp only [p338_f, if_neg hne, i1]
    · show p338_M a (x :: (w1 ++ a :: w2)) + (x :: w1).count (a+1) = (x :: w1).count a + 1
      have hx0 := h 0
      rw [List.drop_zero] at hx0
      by_cases hxa : x = a
      · rw [p338_M_cons_a a x _ hxa]
        simp [List.count_cons, hxa] at hx0 ⊢ <;> omega
      · by_cases hxb : x = a + 1
        · rw [p338_M_cons_b a x _ hxa hxb]
          simp [List.count_cons, hxb] at hx0 ⊢ <;> omega
        · rw [p338_M_cons_o a x _ hxa hxb]
          simp [List.count_cons, hxa, hxb] at hx0 ⊢ <;> omega

theorem p338_take_append (v : List ℕ) (k : ℕ) : ∀ (u1 : List ℕ),
    (u1 ++ v).take (u1.length + k) = u1 ++ v.take k := by
  intro u1
  induction u1 with
  | nil => simp
  | cons x u1 ih =>
    rw [List.cons_append, List.length_cons, Nat.succ_add, List.take_succ_cons, ih]
    rfl

theorem p338_word_south (a θ : ℕ) (u1 u2 : List ℕ)
    (P1 : ∀ k, (u1.take k).count a + 1 ≤ (u1.take k).count (a+1) + θ)
    (P2 : u1.count (a+1) + θ ≤ u1.count a + 1)
    (P3 : ∀ k, ((u1 ++ a :: u2).take k).count a ≤ ((u1 ++ a :: u2).take k).count (a+1) + θ) :
    p338_M a (u1 ++ a :: u2) = θ ∧ p338_f a (u1 ++ a :: u2) = u1 ++ (a+1) :: u2 := by
  have hP2 : u1.count a + 1 = u1.count (a+1) + θ := by
    have := P1 u1.length
    rw [List.take_length] at this
    omega
  have hM2 : p338_M a u2 = 0 := by
    have : p338_M a u2 ≤ 0 := by
      apply p338_M_le
      intro k
      have h3 := P3 (u1.length + (k+1))
      rw [p338_take_append, List.take_succ_cons] at h3
      simp [List.count_append, List.count_cons] at h3
      omega
    omega
  have hsuf : ∀ k, (u1.drop k).count (a+1) ≤ (u1.drop k).count a := by
    intro k
    have h1 := P1 k
    have e : u1.count a = (u1.take k).count a + (u1.drop k).count a := by
      rw [← List.count_append, List.take_append_drop]
    have e' : u1.count (a+1) = (u1.take k).count (a+1) + (u1.drop k).count (a+1) := by
      rw [← List.count_append, List.take_append_drop]
    omega
  obtain ⟨d1, d2⟩ := p338_f_char a u2 hM2 u1 hsuf
  exact ⟨by omega, d1⟩

theorem p338_word_stop (a θ : ℕ) (u : List ℕ)
    (P : ∀ k, (u.take k).count a + 1 ≤ (u.take k).count (a+1) + θ) : p338_M a u < θ := by
  have h0 := P 0
  simp at h0
  have : p338_M a u ≤ θ - 1 := by
    apply p338_M_le
    intro k
    have := P k
    omega
  omega

/-! Module E2: sorted lists of pairs - counting -/

theorem p338_count_fst (a : ℕ) : ∀ (π : List (ℕ × ℕ)),
    (π.map Prod.fst).count a = π.countP (fun e => decide (e.1 = a)) := by
  intro π
  induction π with
  | nil => rfl
  | cons e π ih =>
    rw [List.map_cons, List.count_cons, List.countP_cons, ih]
    simp

theorem p338_prefix_cnt (a : ℕ) (π ρ : List (ℕ × ℕ)) (e0 : ℕ × ℕ)
    (hs : (π ++ e0 :: ρ).Pairwise p338_VL) :
    ((π ++ [e0]).map Prod.fst).count a ≤
      (π ++ e0 :: ρ).countP (fun e => decide (e.1 = a ∧ e.2 ≤ e0.2)) ∧
    (π ++ e0 :: ρ).countP (fun e => decide (e.1 = a + 1 ∧ e.2 < e0.2)) ≤
      ((π ++ [e0]).map Prod.fst).count (a+1) := by
  have hB : π ++ e0 :: ρ = (π ++ [e0]) ++ ρ := by simp
  rw [hB] at hs ⊢
  rw [List.pairwise_append] at hs
  obtain ⟨hπ, _, hcross⟩ := hs
  rw [List.pairwise_append] at hπ
  obtain ⟨_, _, hc2⟩ := hπ
  have hle : ∀ e ∈ π ++ [e0], e.2 ≤ e0.2 := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · have := hc2 e he e0 (List.mem_singleton.2 rfl)
      unfold p338_VL at this
      omega
    · rw [List.mem_singleton.1 he]
  have hge : ∀ e ∈ ρ, e0.2 ≤ e.2 := by
    intro e he
    have := hcross e0 (List.mem_append_right _ (List.mem_singleton.2 rfl)) e he
    unfold p338_VL at this
    omega
  rw [p338_count_fst, p338_count_fst]
  have a1 : ((π ++ [e0]) ++ ρ).countP (fun e => decide (e.1 = a ∧ e.2 ≤ e0.2)) =
      (π ++ [e0]).countP (fun e => decide (e.1 = a ∧ e.2 ≤ e0.2)) +
      ρ.countP (fun e => decide (e.1 = a ∧ e.2 ≤ e0.2)) := List.countP_append
  have a2 : ((π ++ [e0]) ++ ρ).countP (fun e => decide (e.1 = a + 1 ∧ e.2 < e0.2)) =
      (π ++ [e0]).countP (fun e => decide (e.1 = a + 1 ∧ e.2 < e0.2)) +
      ρ.countP (fun e => decide (e.1 = a + 1 ∧ e.2 < e0.2)) := List.countP_append
  have m1 : (π ++ [e0]).countP (fun e => decide (e.1 = a)) ≤
      (π ++ [e0]).countP (fun e => decide (e.1 = a ∧ e.2 ≤ e0.2)) := by
    apply List.countP_mono_left
    intro e he h
    simp only [decide_eq_true_eq] at h ⊢
    exact ⟨h, hle e he⟩
  have m2 : (π ++ [e0]).countP (fun e => decide (e.1 = a + 1 ∧ e.2 < e0.2)) ≤
      (π ++ [e0]).countP (fun e => decide (e.1 = a + 1)) := by
    apply List.countP_mono_left
    intro e he h
    simp only [decide_eq_true_eq] at h ⊢
    exact h.1
  have z : ρ.countP (fun e => decide (e.1 = a + 1 ∧ e.2 < e0.2)) = 0 := by
    rw [List.countP_eq_zero]
    intro e he
    simp only [decide_eq_true_eq]
    intro h
    have := hge e he
    omega
  omega

theorem p338_cnt_mid (a x y : ℕ) (B1 B2 : List (ℕ × ℕ)) (h : x ≤ y) :
    B1.countP (fun e => decide (e.1 = a ∧ e.2 ≤ y)) + 1 ≤
      (B1 ++ (a, x) :: B2).countP (fun e => decide (e.1 = a ∧ e.2 ≤ y)) := by
  rw [List.countP_append, List.countP_cons]
  have : (if decide ((a, x).1 = a ∧ (a, x).2 ≤ y) = true then 1 else 0) = 1 := by simp [h]
  omega

theorem p338_abs_south (a x θ : ℕ) (B : List (ℕ × ℕ)) (hB : B.Pairwise p338_VL)
    (hmem : (a, x) ∈ B)
    (H1 : ∀ y, B.countP (fun e => decide (e.1 = a ∧ e.2 ≤ y)) ≤
      B.countP (fun e => decide (e.1 = a + 1 ∧ e.2 < y)) + θ)
    (H2 : ∀ y, y < x → B.countP (fun e => decide (e.1 = a ∧ e.2 ≤ y)) + 1 ≤
      B.countP (fun e => decide (e.1 = a + 1 ∧ e.2 < y)) + θ)
    (H3 : B.countP (fun e => decide (e.1 = a + 1 ∧ e.2 < x)) + θ ≤
      B.countP (fun e => decide (e.1 = a ∧ e.2 ≤ x)))
    (hθ : 1 ≤ θ) :
    ∃ B1 B2, B = B1 ++ (a, x) :: B2 ∧ p338_M a (B.map Prod.fst) = θ ∧
      p338_f a (B.map Prod.fst) = (B1 ++ (a+1, x) :: B2).map Prod.fst ∧
      (B1 ++ (a+1, x) :: B2).Pairwise p338_VL := by
  obtain ⟨B1, B2, hsplit, hnot⟩ := p338_split_last (a, x) B hmem
  subst hsplit
  have hB' := hB
  rw [List.pairwise_append] at hB'
  obtain ⟨hB1, hB2', hc⟩ := hB'
  rw [List.pairwise_cons] at hB2'
  obtain ⟨hx2, hB2⟩ := hB2'
  have hB1x : ∀ e ∈ B1, e.2 < x ∨ (e.2 = x ∧ e.1 ≤ a) := fun e he => hc e he _ List.mem_cons_self
  have hB2x : ∀ e ∈ B2, x < e.2 ∨ (e.2 = x ∧ a + 1 ≤ e.1) := by
    intro e he
    have h1 : x < e.2 ∨ (x = e.2 ∧ a ≤ e.1) := hx2 e he
    rcases h1 with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · refine Or.inr ⟨h1.symm, ?_⟩
      by_contra hcon
      have h3 : e.1 = a := by omega
      have : e = (a, x) := Prod.ext h3 h1.symm
      rw [this] at he
      exact hnot he
  -- P1
  have P1 : ∀ k, ((B1.map Prod.fst).take k).count a + 1 ≤
      ((B1.map Prod.fst).take k).count (a+1) + θ := by
    intro k
    rw [← List.map_take]
    rcases List.eq_nil_or_concat (B1.take k) with hnil | ⟨π', e0, hcat⟩
    · rw [hnil]; simp; omega
    · rw [List.concat_eq_append] at hcat
      have hB1e : π' ++ e0 :: B1.drop k = B1 := by
        have := List.take_append_drop k B1
        rw [hcat] at this
        simpa using this
      have he0 : e0 ∈ B1 := by rw [← hB1e]; simp
      have s1 : (π' ++ e0 :: B1.drop k).Pairwise p338_VL := by rw [hB1e]; exact hB1
      have e2 : π' ++ e0 :: (B1.drop k ++ (a, x) :: B2) =
          (π' ++ e0 :: B1.drop k) ++ (a, x) :: B2 := by simp
      rw [hB1e] at e2
      have s2 : (π' ++ e0 :: (B1.drop k ++ (a, x) :: B2)).Pairwise p338_VL := by
        rw [e2]; exact hB
      have c1 := (p338_prefix_cnt a π' (B1.drop k) e0 s1).1
      have c2 := (p338_prefix_cnt a π' (B1.drop k ++ (a, x) :: B2) e0 s2).2
      rw [e2] at c2
      rw [hB1e] at c1
      rw [hcat]
      have hap : (B1 ++ (a, x) :: B2).countP (fun e => decide (e.1 = a ∧ e.2 ≤ e0.2)) =
          B1.countP (fun e => decide (e.1 = a ∧ e.2 ≤ e0.2)) +
          ((a, x) :: B2).countP (fun e => decide (e.1 = a ∧ e.2 ≤ e0.2)) := List.countP_append
      rcases hB1x e0 he0 with hlt | ⟨heq, _⟩
      · have := H2 e0.2 hlt
        omega
      · have h1 := H1 e0.2
        have h4 := p338_cnt_mid a x e0.2 B1 B2 (by omega)
        omega
  -- P2
  have P2 : (B1.map Prod.fst).count (a+1) + θ ≤ (B1.map Prod.fst).count a + 1 := by
    rw [p338_count_fst, p338_count_fst]
    have hap : (B1 ++ (a, x) :: B2).countP (fun e => decide (e.1 = a ∧ e.2 ≤ x)) =
        B1.countP (fun e => decide (e.1 = a ∧ e.2 ≤ x)) +
        ((a, x) :: B2).countP (fun e => decide (e.1 = a ∧ e.2 ≤ x)) := List.countP_append
    have hap2 : (B1 ++ (a, x) :: B2).countP (fun e => decide (e.1 = a + 1 ∧ e.2 < x)) =
        B1.countP (fun e => decide (e.1 = a + 1 ∧ e.2 < x)) +
        ((a, x) :: B2).countP (fun e => decide (e.1 = a + 1 ∧ e.2 < x)) := List.countP_append
    have z2 : B2.countP (fun e => decide (e.1 = a ∧ e.2 ≤ x)) = 0 := by
      rw [List.countP_eq_zero]
      intro e he
      simp only [decide_eq_true_eq]
      intro h
      have := hB2x e he
      omega
    have hc1 : ((a, x) :: B2).countP (fun e => decide (e.1 = a ∧ e.2 ≤ x)) ≤ 1 := by
      rw [List.countP_cons, z2]
      split_ifs <;> omega
    have m1 : B1.countP (fun e => decide (e.1 = a ∧ e.2 ≤ x)) ≤
        B1.countP (fun e => decide (e.1 = a)) := by
      apply List.countP_mono_left
      intro e _ h
      simp only [decide_eq_true_eq] at h ⊢
      exact h.1
    have m2 : B1.countP (fun e => decide (e.1 = a + 1)) ≤
        B1.countP (fun e => decide (e.1 = a + 1 ∧ e.2 < x)) := by
      apply List.countP_mono_left
      intro e he h
      simp only [decide_eq_true_eq] at h ⊢
      have := hB1x e he
      exact ⟨h, by omega⟩
    omega
  -- P3
  have P3 : ∀ k, (((B1 ++ (a, x) :: B2).map Prod.fst).take k).count a ≤
      (((B1 ++ (a, x) :: B2).map Prod.fst).take k).count (a+1) + θ := by
    intro k
    rw [← List.map_take]
    rcases List.eq_nil_or_concat ((B1 ++ (a, x) :: B2).take k) with hnil | ⟨π', e0, hcat⟩
    · rw [hnil]; simp
    · rw [List.concat_eq_append] at hcat
      have hBe : π' ++ e0 :: (B1 ++ (a, x) :: B2).drop k = B1 ++ (a, x) :: B2 := by
        have := List.take_append_drop k (B1 ++ (a, x) :: B2)
        rw [hcat] at this
        simpa using this
      have s1 : (π' ++ e0 :: (B1 ++ (a, x) :: B2).drop k).Pairwise p338_VL := by
        rw [hBe]; exact hB
      obtain ⟨c1, c2⟩ := p338_prefix_cnt a π' ((B1 ++ (a, x) :: B2).drop k) e0 s1
      rw [hBe] at c1 c2
      rw [hcat]
      have := H1 e0.2
      omega
  have e : (B1 ++ (a, x) :: B2).map Prod.fst = B1.map Prod.fst ++ a :: B2.map Prod.fst := by
    simp
  rw [e] at P3
  obtain ⟨w1, w2⟩ := p338_word_south a θ (B1.map Prod.fst) (B2.map Prod.fst) P1 P2 P3
  refine ⟨B1, B2, rfl, ?_, ?_, ?_⟩
  · rw [e]; exact w1
  · rw [e, w2]; simp
  · rw [List.pairwise_append]
    refine ⟨hB1, ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨?_, hB2⟩
      intro e he
      have := hB2x e he
      unfold p338_VL
      show x < e.2 ∨ (x = e.2 ∧ a + 1 ≤ e.1)
      omega
    · intro e he e' he'
      rcases List.mem_cons.1 he' with h1 | h1
      · rw [h1]
        have := hB1x e he
        unfold p338_VL
        show e.2 < x ∨ (e.2 = x ∧ e.1 ≤ a + 1)
        omega
      · exact hc e he e' (List.mem_cons_of_mem _ h1)

theorem p338_abs_stop (a θ : ℕ) (B : List (ℕ × ℕ)) (hB : B.Pairwise p338_VL)
    (H2 : ∀ y, B.countP (fun e => decide (e.1 = a ∧ e.2 ≤ y)) + 1 ≤
      B.countP (fun e => decide (e.1 = a + 1 ∧ e.2 < y)) + θ) (hθ : 1 ≤ θ) :
    p338_M a (B.map Prod.fst) < θ := by
  apply p338_word_stop
  intro k
  rw [← List.map_take]
  rcases List.eq_nil_or_concat (B.take k) with hnil | ⟨π', e0, hcat⟩
  · rw [hnil]; simp; omega
  · rw [List.concat_eq_append] at hcat
    have hBe : π' ++ e0 :: B.drop k = B := by
      have := List.take_append_drop k B
      rw [hcat] at this
      simpa using this
    have s1 : (π' ++ e0 :: B.drop k).Pairwise p338_VL := by rw [hBe]; exact hB
    obtain ⟨c1, c2⟩ := p338_prefix_cnt a π' (B.drop k) e0 s1
    rw [hBe] at c1 c2
    rw [hcat]
    have := H2 e0.2
    omega

/-! Module E3: the list of pairs of a filling -/

theorem p338_skew_iff (l m : List ℕ) (r j : ℕ) :
    OMA.S_mo_486794.skew l m (r, j) = true ↔ m[r]?.getD 0 ≤ j ∧ j < l[r]?.getD 0 := by
  unfold OMA.S_mo_486794.skew OMA.S_mo_486794.inside
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

theorem p338_after_iff (a : OMA.S_mo_486794.Cell → Bool) (c p q : OMA.S_mo_486794.Cell) :
    OMA.S_mo_486794.afterShape a c p q = true ↔ (a q = true ∨ q = c) ∧ q ≠ p := by
  unfold OMA.S_mo_486794.afterShape
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

def p338_row (l : List ℕ) (sh : OMA.S_mo_486794.Cell → Bool) (τ : OMA.S_mo_486794.Filling) (r : ℕ) :
    List (ℕ × ℕ) :=
  ((List.range (l[r]?.getD 0)).filter fun j => sh (r,j)).map fun j => (l.length - 1 - r, τ (r,j))

def p338_E (l : List ℕ) (sh : OMA.S_mo_486794.Cell → Bool) (τ : OMA.S_mo_486794.Filling) :
    List (ℕ × ℕ) :=
  (List.range l.length).reverse.flatMap (p338_row l sh τ)

theorem p338_E_snd (l : List ℕ) (sh : OMA.S_mo_486794.Cell → Bool) (τ : OMA.S_mo_486794.Filling) :
    (p338_E l sh τ).map Prod.snd = OMA.S_mo_486794.word l sh τ := by
  unfold p338_E OMA.S_mo_486794.word
  rw [List.map_flatMap]
  congr 1
  funext r
  unfold p338_row
  rw [List.map_map]
  rfl

theorem p338_E_fst (l : List ℕ) (sh : OMA.S_mo_486794.Cell → Bool) (τ τ' : OMA.S_mo_486794.Filling) :
    (p338_E l sh τ).map Prod.fst = (p338_E l sh τ').map Prod.fst := by
  unfold p338_E
  rw [List.map_flatMap, List.map_flatMap]
  congr 1
  funext r
  unfold p338_row
  rw [List.map_map, List.map_map]
  rfl

theorem p338_row_mem (l : List ℕ) (sh : OMA.S_mo_486794.Cell → Bool) (τ : OMA.S_mo_486794.Filling)
    (r : ℕ) (x : ℕ × ℕ) (hx : x ∈ p338_row l sh τ r) :
    ∃ j, j < l[r]?.getD 0 ∧ sh (r, j) = true ∧ x = (l.length - 1 - r, τ (r, j)) := by
  unfold p338_row at hx
  rw [List.mem_map] at hx
  obtain ⟨j, hj, hjx⟩ := hx
  rw [List.mem_filter] at hj
  exact ⟨j, List.mem_range.1 hj.1, hj.2, hjx.symm⟩

theorem p338_E_sorted (l : List ℕ) (sh : OMA.S_mo_486794.Cell → Bool) (τ : OMA.S_mo_486794.Filling)
    (h : ∀ r j j', j < j' → sh (r, j) = true → sh (r, j') = true → τ (r, j) ≤ τ (r, j')) :
    (p338_E l sh τ).Pairwise p338_LV := by
  unfold p338_E
  rw [List.pairwise_flatMap]
  constructor
  · intro r _
    unfold p338_row
    rw [List.pairwise_map]
    have h1 : ((List.range (l[r]?.getD 0)).filter fun j => sh (r,j)).Pairwise (fun x1 x2 => x1 < x2) :=
      List.Pairwise.filter _ List.pairwise_lt_range
    refine List.Pairwise.imp_of_mem ?_ h1
    intro j j' hj hj' hlt
    rw [List.mem_filter] at hj hj'
    exact Or.inr ⟨rfl, h r j j' hlt hj.2 hj'.2⟩
  · rw [List.pairwise_reverse]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := l.length))
    intro r1 r2 hr1 hr2 hlt x hx y hy
    obtain ⟨j, _, _, hxe⟩ := p338_row_mem l sh τ r2 x hx
    obtain ⟨j', _, _, hye⟩ := p338_row_mem l sh τ r1 y hy
    have := List.mem_range.1 hr2
    rw [hxe, hye]
    exact Or.inl (show l.length - 1 - r2 < l.length - 1 - r1 by omega)

theorem p338_E_mem (l : List ℕ) (sh : OMA.S_mo_486794.Cell → Bool) (τ : OMA.S_mo_486794.Filling)
    (r j : ℕ) (hr : r < l.length) (hj : j < l[r]?.getD 0) (hs : sh (r, j) = true) :
    (l.length - 1 - r, τ (r, j)) ∈ p338_E l sh τ := by
  unfold p338_E
  rw [List.mem_flatMap]
  refine ⟨r, List.mem_reverse.2 (List.mem_range.2 hr), ?_⟩
  unfold p338_row
  rw [List.mem_map]
  exact ⟨j, List.mem_filter.2 ⟨List.mem_range.2 hj, hs⟩, rfl⟩

theorem p338_rows_countP_zero (l : List ℕ) (sh : OMA.S_mo_486794.Cell → Bool)
    (τ : OMA.S_mo_486794.Filling) (r : ℕ) (hr : r < l.length) (Q : ℕ → Prop) [DecidablePred Q] :
    ∀ (Rws : List ℕ), (∀ r' ∈ Rws, r' < l.length) → r ∉ Rws →
    (Rws.flatMap (p338_row l sh τ)).countP (fun e => decide (e.1 = l.length - 1 - r ∧ Q e.2)) = 0 := by
  intro Rws hlt hnot
  rw [List.countP_eq_zero]
  intro x hx
  rw [List.mem_flatMap] at hx
  obtain ⟨r', hr', hx'⟩ := hx
  obtain ⟨j, _, _, hxe⟩ := p338_row_mem l sh τ r' x hx'
  have h1 := hlt r' hr'
  have h2 : r' ≠ r := fun h => hnot (h ▸ hr')
  simp only [decide_eq_true_eq]
  rw [hxe]
  intro h3
  have h4 : l.length - 1 - r' = l.length - 1 - r := h3.1
  omega

theorem p338_row_countP (l : List ℕ) (sh : OMA.S_mo_486794.Cell → Bool)
    (τ : OMA.S_mo_486794.Filling) (r : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    (p338_row l sh τ r).countP (fun e => decide (e.1 = l.length - 1 - r ∧ Q e.2)) =
      (List.range (l[r]?.getD 0)).countP (fun j => sh (r, j) && decide (Q (τ (r, j)))) := by
  unfold p338_row
  rw [List.countP_map, List.countP_filter]
  apply List.countP_congr
  intro j _
  simp only [Function.comp, Bool.and_eq_true, decide_eq_true_eq]
  tauto

theorem p338_rows_countP (l : List ℕ) (sh : OMA.S_mo_486794.Cell → Bool)
    (τ : OMA.S_mo_486794.Filling) (r : ℕ) (hr : r < l.length) (Q : ℕ → Prop) [DecidablePred Q] :
    ∀ (Rws : List ℕ), (∀ r' ∈ Rws, r' < l.length) → Rws.Nodup → r ∈ Rws →
    (Rws.flatMap (p338_row l sh τ)).countP (fun e => decide (e.1 = l.length - 1 - r ∧ Q e.2)) =
      (List.range (l[r]?.getD 0)).countP (fun j => sh (r, j) && decide (Q (τ (r, j)))) := by
  intro Rws
  induction Rws with
  | nil => intro _ _ h; exact absurd h List.not_mem_nil
  | cons r' Rws ih =>
    intro hlt hnd hmem
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.countP_append]
    have hlt' : ∀ r'' ∈ Rws, r'' < l.length := fun r'' h => hlt r'' (List.mem_cons_of_mem _ h)
    by_cases hrr : r = r'
    · subst hrr
      rw [p338_rows_countP_zero l sh τ r hr Q Rws hlt' hnd.1, p338_row_countP, Nat.add_zero]
    · have hm : r ∈ Rws := by
        rcases List.mem_cons.1 hmem with h | h
        · exact absurd h hrr
        · exact h
      rw [ih hlt' hnd.2 hm]
      have z : (p338_row l sh τ r').countP (fun e => decide (e.1 = l.length - 1 - r ∧ Q e.2)) = 0 := by
        have := p338_rows_countP_zero l sh τ r hr Q [r'] (by
          intro r'' h
          rw [List.mem_singleton.1 h]
          exact hlt r' List.mem_cons_self) (by
          intro h
          exact hrr (List.mem_singleton.1 h))
        simpa using this
      rw [z, Nat.zero_add]

theorem p338_E_countP (l : List ℕ) (sh : OMA.S_mo_486794.Cell → Bool)
    (τ : OMA.S_mo_486794.Filling) (r : ℕ) (hr : r < l.length) (Q : ℕ → Prop) [DecidablePred Q] :
    (p338_E l sh τ).countP (fun e => decide (e.1 = l.length - 1 - r ∧ Q e.2)) =
      (List.range (l[r]?.getD 0)).countP (fun j => sh (r, j) && decide (Q (τ (r, j)))) := by
  unfold p338_E
  apply p338_rows_countP l sh τ r hr Q
  · intro r' h
    exact List.mem_range.1 (List.mem_reverse.1 h)
  · exact List.nodup_reverse.2 List.nodup_range
  · exact List.mem_reverse.2 (List.mem_range.2 hr)

theorem p338_filter_split (P : ℕ → Bool) (x : ℕ) : ∀ (S : List ℕ), S.Nodup → x ∈ S → P x = true →
    (S.filter P).Perm (x :: S.filter (fun j => P j && decide (j ≠ x))) := by
  intro S
  induction S with
  | nil => intro _ h _; exact absurd h List.not_mem_nil
  | cons s S ih =>
    intro hnd hmem hP
    rw [List.nodup_cons] at hnd
    by_cases hsx : s = x
    · subst hsx
      have e1 : (s :: S).filter P = s :: S.filter P := by
        rw [List.filter_cons, if_pos hP]
      have e2 : (s :: S).filter (fun j => P j && decide (j ≠ s)) = S.filter P := by
        rw [List.filter_cons, if_neg (by simp)]
        apply List.filter_congr
        intro j hj
        have : j ≠ s := fun h => hnd.1 (h ▸ hj)
        simp [this]
      rw [e1, e2]
    · have hm : x ∈ S := by
        rcases List.mem_cons.1 hmem with h | h
        · exact absurd h.symm hsx
        · exact h
      have ih' := ih hnd.2 hm hP
      by_cases hPs : P s = true
      · have e1 : (s :: S).filter P = s :: S.filter P := by
          rw [List.filter_cons, if_pos hPs]
        have e2 : (s :: S).filter (fun j => P j && decide (j ≠ x)) =
            s :: S.filter (fun j => P j && decide (j ≠ x)) := by
          rw [List.filter_cons, if_pos (by simp [hPs, hsx])]
        rw [e1, e2]
        exact (List.Perm.cons s ih').trans (List.Perm.swap _ _ _)
      · have e1 : (s :: S).filter P = S.filter P := by
          rw [List.filter_cons, if_neg hPs]
        have e2 : (s :: S).filter (fun j => P j && decide (j ≠ x)) =
            S.filter (fun j => P j && decide (j ≠ x)) := by
          rw [List.filter_cons, if_neg (by simp [hPs])]
        rw [e1, e2]
        exact ih'

theorem p338_row_congr (l : List ℕ) (sh sh' : OMA.S_mo_486794.Cell → Bool)
    (τ τ' : OMA.S_mo_486794.Filling) (r : ℕ)
    (h1 : ∀ j, j < l[r]?.getD 0 → sh (r, j) = sh' (r, j))
    (h2 : ∀ j, j < l[r]?.getD 0 → sh (r, j) = true → τ (r, j) = τ' (r, j)) :
    p338_row l sh τ r = p338_row l sh' τ' r := by
  unfold p338_row
  have e : ((List.range (l[r]?.getD 0)).filter fun j => sh (r,j)) =
      ((List.range (l[r]?.getD 0)).filter fun j => sh' (r,j)) :=
    List.filter_congr (fun j hj => h1 j (List.mem_range.1 hj))
  rw [← e]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_filter] at hj
  rw [h2 j (List.mem_range.1 hj.1) hj.2]

/-- `sh'` is `sh` plus the cell `(r,e)`; the fillings agree on `sh`. -/
theorem p338_row_ins (l : List ℕ) (sh sh' : OMA.S_mo_486794.Cell → Bool)
    (τ τ' : OMA.S_mo_486794.Filling) (r e : ℕ) (he : e < l[r]?.getD 0)
    (h0 : sh (r, e) = false) (h1 : sh' (r, e) = true)
    (h2 : ∀ j, j < l[r]?.getD 0 → j ≠ e → sh (r, j) = sh' (r, j))
    (h3 : ∀ j, j < l[r]?.getD 0 → j ≠ e → τ (r, j) = τ' (r, j)) :
    (p338_row l sh' τ' r).Perm ((l.length - 1 - r, τ' (r, e)) :: p338_row l sh τ r) := by
  have hp := p338_filter_split (fun j => sh' (r, j)) e (List.range (l[r]?.getD 0)) List.nodup_range
    (List.mem_range.2 he) h1
  have e1 : (List.range (l[r]?.getD 0)).filter (fun j => sh' (r, j) && decide (j ≠ e)) =
      (List.range (l[r]?.getD 0)).filter (fun j => sh (r, j)) := by
    apply List.filter_congr
    intro j hj
    by_cases hje : j = e
    · subst hje; simp [h0]
    · rw [h2 j (List.mem_range.1 hj) hje]; simp [hje]
  rw [e1] at hp
  have hp2 := List.Perm.map (fun j => (l.length - 1 - r, τ' (r, j))) hp
  have e2 : ((List.range (l[r]?.getD 0)).filter (fun j => sh (r, j))).map
      (fun j => (l.length - 1 - r, τ' (r, j))) = p338_row l sh τ r := by
    unfold p338_row
    apply List.map_congr_left
    intro j hj
    rw [List.mem_filter] at hj
    have hje : j ≠ e := by
      intro h
      rw [h, h0] at hj
      exact absurd hj.2 (by simp)
    rw [h3 j (List.mem_range.1 hj.1) hje]
  rw [List.map_cons, e2] at hp2
  exact hp2

theorem p338_flatMap_congr (f f' : ℕ → List (ℕ × ℕ)) : ∀ (Rws : List ℕ),
    (∀ r ∈ Rws, f' r = f r) → Rws.flatMap f' = Rws.flatMap f := by
  intro Rws
  induction Rws with
  | nil => intro _; rfl
  | cons r Rws ih =>
    intro h
    rw [List.flatMap_cons, List.flatMap_cons, h r List.mem_cons_self,
      ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))]

theorem p338_fm2 (f f' : ℕ → List (ℕ × ℕ)) (i i' : ℕ) (p q : ℕ × ℕ) (Rws : List ℕ)
    (hnd : Rws.Nodup) (hi : i ∈ Rws) (hi' : i' ∈ Rws) (hne : i ≠ i')
    (hrest : ∀ r ∈ Rws, r ≠ i → r ≠ i' → f' r = f r)
    (h1 : (f i').Perm (p :: f' i')) (h2 : (f' i).Perm (q :: f i)) :
    ∃ E0, (Rws.flatMap f).Perm (p :: E0) ∧ (Rws.flatMap f').Perm (q :: E0) := by
  have hi'' : i' ∈ Rws.erase i := (List.mem_erase_of_ne (Ne.symm hne)).2 hi'
  have hperm : Rws.Perm (i :: i' :: (Rws.erase i).erase i') :=
    (List.perm_cons_erase hi).trans (List.Perm.cons i (List.perm_cons_erase hi''))
  have hnd1 : (Rws.erase i).Nodup := List.Nodup.erase i hnd
  have hrest' : ∀ r ∈ (Rws.erase i).erase i', f' r = f r := by
    intro r hr
    have h3 := (List.Nodup.mem_erase_iff hnd1).1 hr
    have h4 := (List.Nodup.mem_erase_iff hnd).1 h3.2
    exact hrest r h4.2 h4.1 h3.1
  have hG := p338_flatMap_congr f f' ((Rws.erase i).erase i') hrest'
  have p1 := List.Perm.flatMap_right f hperm
  have p2 := List.Perm.flatMap_right f' hperm
  rw [List.flatMap_cons, List.flatMap_cons] at p1 p2
  rw [hG] at p2
  refine ⟨f i ++ (f' i' ++ ((Rws.erase i).erase i').flatMap f), ?_, ?_⟩
  · refine p1.trans ?_
    refine (List.Perm.append_left (f i) (List.Perm.append_right _ h1)).trans ?_
    exact List.perm_middle
  · refine p2.trans ?_
    exact List.Perm.append_right _ h2

/-! Module E4: counting in two rows, shapes with a hole, the invariant -/

theorem p338_countP_Ico (μ e : ℕ) : ∀ (n : ℕ),
    (List.range n).countP (fun j => decide (μ ≤ j ∧ j < e)) = min n e - min n μ := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, List.countP_cons, List.countP_nil]
    by_cases h : μ ≤ n ∧ n < e
    · rw [if_pos (by simpa using h)]; omega
    · rw [if_neg (by simpa using h)]; omega

theorem p338_countP_or (P Q : ℕ → Bool) : ∀ (S : List ℕ),
    S.countP (fun j => P j || Q j) ≤ S.countP P + S.countP Q := by
  intro S
  induction S with
  | nil => simp
  | cons s S ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons]
    cases P s <;> cases Q s <;> simp <;> omega

theorem p338_cnt_b (shT shB : ℕ → Bool) (T S : ℕ → ℕ) (μ e li m' l' y : ℕ)
    (hT : ∀ j, j < li → (shT j = true ↔ μ ≤ j ∧ j ≠ e))
    (hB : ∀ j, j < l' → (shB j = true ↔ m' ≤ j))
    (hll : l' ≤ li)
    (hcol : ∀ j, μ ≤ j → j ≠ e → j < l' → T j < S j) :
    (List.range l').countP (fun j => shB j && decide (S j ≤ y)) ≤
      (List.range li).countP (fun j => shT j && decide (T j < y)) + (μ - m' + 1) := by
  have s1 : (List.range l').countP (fun j => shB j && decide (S j ≤ y)) ≤
      (List.range l').countP (fun j => decide (m' ≤ j ∧ j < μ) ||
        (decide (e ≤ j ∧ j < e + 1) || (shT j && decide (T j < y)))) := by
    apply List.countP_mono_left
    intro j hj h
    have hjl := List.mem_range.1 hj
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    have h1 := (hB j hjl).1 h.1
    by_cases h2 : j < μ
    · exact Or.inl ⟨h1, h2⟩
    · by_cases h3 : j = e
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · refine Or.inr (Or.inr ⟨(hT j (by omega)).2 ⟨by omega, h3⟩, ?_⟩)
        have := hcol j (by omega) h3 hjl
        omega
  have s2 := p338_countP_or (fun j => decide (m' ≤ j ∧ j < μ))
    (fun j => decide (e ≤ j ∧ j < e + 1) || (shT j && decide (T j < y))) (List.range l')
  have s3 := p338_countP_or (fun j => decide (e ≤ j ∧ j < e + 1))
    (fun j => shT j && decide (T j < y)) (List.range l')
  have s4 := p338_countP_Ico m' μ l'
  have s5 := p338_countP_Ico e (e+1) l'
  have s6 : (List.range l').countP (fun j => shT j && decide (T j < y)) ≤
      (List.range li).countP (fun j => shT j && decide (T j < y)) :=
    List.Sublist.countP_le (List.range_sublist.2 hll)
  omega

theorem p338_cnt_c (shT shB : ℕ → Bool) (T S : ℕ → ℕ) (μ e li m' l' y : ℕ)
    (hT : ∀ j, j < li → (shT j = true ↔ μ ≤ j ∧ j ≠ e))
    (hB : ∀ j, j < l' → (shB j = true ↔ m' ≤ j))
    (hll : l' ≤ li)
    (hcol : ∀ j, μ ≤ j → j ≠ e → j < l' → T j < S j)
    (hy : ∀ j, j < l' → m' ≤ j → S j ≤ y → j < e) :
    (List.range l').countP (fun j => shB j && decide (S j ≤ y)) + 1 ≤
      (List.range li).countP (fun j => shT j && decide (T j < y)) + (μ - m' + 1) := by
  have s1 : (List.range l').countP (fun j => shB j && decide (S j ≤ y)) ≤
      (List.range l').countP (fun j => decide (m' ≤ j ∧ j < μ) || (shT j && decide (T j < y))) := by
    apply List.countP_mono_left
    intro j hj h
    have hjl := List.mem_range.1 hj
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    have h1 := (hB j hjl).1 h.1
    have h4 := hy j hjl h1 h.2
    by_cases h2 : j < μ
    · exact Or.inl ⟨h1, h2⟩
    · refine Or.inr ⟨(hT j (by omega)).2 ⟨by omega, by omega⟩, ?_⟩
      have := hcol j (by omega) (by omega) hjl
      omega
  have s2 := p338_countP_or (fun j => decide (m' ≤ j ∧ j < μ))
    (fun j => shT j && decide (T j < y)) (List.range l')
  have s4 := p338_countP_Ico m' μ l'
  have s6 : (List.range l').countP (fun j => shT j && decide (T j < y)) ≤
      (List.range li).countP (fun j => shT j && decide (T j < y)) :=
    List.Sublist.countP_le (List.range_sublist.2 hll)
  omega

theorem p338_cnt_d (shT shB : ℕ → Bool) (T S : ℕ → ℕ) (μ e li m' l' x : ℕ)
    (hT : ∀ j, j < li → (shT j = true ↔ μ ≤ j ∧ j ≠ e))
    (hB : ∀ j, j < l' → (shB j = true ↔ m' ≤ j))
    (hmu : m' ≤ μ) (hμe : μ ≤ e) (hel : e < l')
    (hS : ∀ j, m' ≤ j → j ≤ e → S j ≤ x)
    (hTx : ∀ j, j < li → e < j → x ≤ T j) :
    (List.range li).countP (fun j => shT j && decide (T j < x)) + (μ - m' + 1) ≤
      (List.range l').countP (fun j => shB j && decide (S j ≤ x)) := by
  have t1 : (List.range l').countP (fun j => decide (m' ≤ j ∧ j < e + 1)) ≤
      (List.range l').countP (fun j => shB j && decide (S j ≤ x)) := by
    apply List.countP_mono_left
    intro j hj h
    have hjl := List.mem_range.1 hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨(hB j hjl).2 h.1, hS j h.1 (by omega)⟩
  have t2 := p338_countP_Ico m' (e+1) l'
  have t3 : (List.range li).countP (fun j => shT j && decide (T j < x)) ≤
      (List.range li).countP (fun j => decide (μ ≤ j ∧ j < e)) := by
    apply List.countP_mono_left
    intro j hj h
    have hjl := List.mem_range.1 hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    have h1 := (hT j hjl).1 h.1
    refine ⟨h1.1, ?_⟩
    by_contra hcon
    have := hTx j hjl (by omega)
    omega
  have t4 := p338_countP_Ico μ e li
  omega

theorem p338_getD_anti (m : List ℕ) (h : m.Pairwise (· ≥ ·)) (i : ℕ) :
    m[i+1]?.getD 0 ≤ m[i]?.getD 0 := by
  by_cases hi : i + 1 < m.length
  · have hi' : i < m.length := by omega
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi']
    exact (List.pairwise_iff_getElem.1 h) i (i+1) hi' hi (by omega)
  · rw [List.getElem?_eq_none (by omega)]
    exact Nat.zero_le _

theorem p338_lt_length (l : List ℕ) (i : ℕ) (h : 0 < l[i]?.getD 0) : i < l.length := by
  by_contra hcon
  rw [List.getElem?_eq_none (by omega)] at h
  exact absurd h (by simp)

theorem p338_le_sum : ∀ (l : List ℕ) (i : ℕ), l[i]?.getD 0 ≤ l.sum := by
  intro l
  induction l with
  | nil => intro i; simp
  | cons x l ih =>
    intro i
    cases i with
    | zero => simp
    | succ i =>
      have := ih i
      simp only [List.getElem?_cons_succ, List.sum_cons]
      omega

def p338_upd (τ : OMA.S_mo_486794.Filling) (p : OMA.S_mo_486794.Cell) (v : ℕ) :
    OMA.S_mo_486794.Filling := fun x => if x = p then v else τ x

theorem p338_upd_self (τ : OMA.S_mo_486794.Filling) (p : OMA.S_mo_486794.Cell) (v : ℕ) :
    p338_upd τ p v p = v := if_pos rfl

theorem p338_upd_ne (τ : OMA.S_mo_486794.Filling) (p q : OMA.S_mo_486794.Cell) (v : ℕ)
    (h : q ≠ p) : p338_upd τ p v q = τ q := if_neg h

theorem p338_after_swap (a : OMA.S_mo_486794.Cell → Bool) (c p p' q : OMA.S_mo_486794.Cell)
    (h : OMA.S_mo_486794.afterShape a c p' q = true) (hq : q ≠ p) :
    OMA.S_mo_486794.afterShape a c p q = true := by
  rw [p338_after_iff] at h ⊢
  exact ⟨h.1, hq⟩

theorem p338_after_eq_of_ne (a : OMA.S_mo_486794.Cell → Bool) (c p p' q : OMA.S_mo_486794.Cell)
    (h1 : q ≠ p) (h2 : q ≠ p') :
    OMA.S_mo_486794.afterShape a c p q = OMA.S_mo_486794.afterShape a c p' q := by
  unfold OMA.S_mo_486794.afterShape
  simp [h1, h2]

theorem p338_after_hole (a : OMA.S_mo_486794.Cell → Bool) (c p : OMA.S_mo_486794.Cell) :
    OMA.S_mo_486794.afterShape a c p p = false := by
  unfold OMA.S_mo_486794.afterShape
  simp

theorem p338_sh_below (l m : List ℕ) (ci cj i e r j : ℕ) (hci : ci ≤ i) (hr : i < r) :
    OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e) (r,j) = true ↔
      m[r]?.getD 0 ≤ j ∧ j < l[r]?.getD 0 := by
  rw [p338_after_iff, p338_skew_iff]
  simp only [Prod.mk.injEq, ne_eq]
  omega

def p338_Inv (l m : List ℕ) (c p : OMA.S_mo_486794.Cell) (τ : OMA.S_mo_486794.Filling)
    (first : Bool) : Prop :=
  (first = true → p.1 = c.1 ∧ c.2 ≤ p.2) ∧
  (first = false → c.1 < p.1 ∧ m[p.1]?.getD 0 ≤ p.2) ∧
  p.2 < l[p.1]?.getD 0 ∧
  (∀ r j j', j < j' →
    OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) c p (r,j) = true →
    OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) c p (r,j') = true → τ (r,j) ≤ τ (r,j')) ∧
  (∀ r j, p.1 ≤ r →
    OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) c p (r,j) = true →
    OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) c p (r+1,j) = true → τ (r,j) < τ (r+1,j))

theorem p338_mu (l m : List ℕ) (hm : m.Pairwise (· ≥ ·)) (ci cj i e : ℕ) (first : Bool)
    (hc1 : cj + 1 = m[ci]?.getD 0) (hc2 : m[ci+1]?.getD 0 ≤ cj)
    (h1 : first = true → i = ci ∧ cj ≤ e) (h2 : first = false → ci < i ∧ m[i]?.getD 0 ≤ e)
    (h3 : e < l[i]?.getD 0) :
    ∃ μ, (∀ j, (OMA.S_mo_486794.skew l m (i,j) = true ∨ (i,j) = (ci,cj)) ↔
        μ ≤ j ∧ j < l[i]?.getD 0) ∧
      m[i+1]?.getD 0 ≤ μ ∧ μ ≤ e ∧ m[i]?.getD 0 ≤ μ + 1 ∧ ci ≤ i ∧
      m[i]?.getD 0 - m[i+1]?.getD 0 + (if first = true then 0 else 1) = μ - m[i+1]?.getD 0 + 1 := by
  have hanti := p338_getD_anti m hm i
  cases first with
  | true =>
    obtain ⟨hi, h1'⟩ := h1 rfl
    subst hi
    refine ⟨cj, ?_, hc2, h1', by omega, Nat.le_refl _, ?_⟩
    · intro j
      rw [p338_skew_iff]
      constructor
      · rintro (h | h)
        · omega
        · have := (Prod.mk.inj h).2
          omega
      · intro h
        by_cases hj : j = cj
        · right; rw [hj]
        · left; omega
    · rw [if_pos rfl]; omega
  | false =>
    obtain ⟨h2a, h2b⟩ := h2 rfl
    refine ⟨m[i]?.getD 0, ?_, hanti, h2b, by omega, by omega, ?_⟩
    · intro j
      rw [p338_skew_iff]
      simp only [Prod.mk.injEq]
      omega
    · rw [if_neg (by simp)]

/-! Module E5: route, shifted filling, the steps of the slide -/

theorem p338_route_succ (a : OMA.S_mo_486794.Cell → Bool) (t : OMA.S_mo_486794.Filling)
    (p : OMA.S_mo_486794.Cell) (n : ℕ) :
    OMA.S_mo_486794.route a t p (n+1) =
      if (a (OMA.S_mo_486794.south p) && (!a (OMA.S_mo_486794.east p) ||
          decide (t (OMA.S_mo_486794.south p) ≤ t (OMA.S_mo_486794.east p)))) = true
      then p :: OMA.S_mo_486794.route a t (OMA.S_mo_486794.south p) n
      else if a (OMA.S_mo_486794.east p) = true then p :: OMA.S_mo_486794.route a t (OMA.S_mo_486794.east p) n
      else [p] := rfl

theorem p338_route_congr (a : OMA.S_mo_486794.Cell → Bool) (t t' : OMA.S_mo_486794.Filling) :
    ∀ (n : ℕ) (p : OMA.S_mo_486794.Cell),
    (∀ q : OMA.S_mo_486794.Cell, p.1 + p.2 < q.1 + q.2 → t q = t' q) →
    OMA.S_mo_486794.route a t p n = OMA.S_mo_486794.route a t' p n := by
  intro n
  induction n with
  | zero => intro p _; rfl
  | succ n ih =>
    intro p h
    have hs : t (OMA.S_mo_486794.south p) = t' (OMA.S_mo_486794.south p) :=
      h _ (by show p.1 + p.2 < (p.1 + 1) + p.2; omega)
    have he : t (OMA.S_mo_486794.east p) = t' (OMA.S_mo_486794.east p) :=
      h _ (by show p.1 + p.2 < p.1 + (p.2 + 1); omega)
    have is := ih (OMA.S_mo_486794.south p) (fun q hq => h q (by
      have : (OMA.S_mo_486794.south p).1 + (OMA.S_mo_486794.south p).2 = p.1 + 1 + p.2 := rfl
      omega))
    have ie := ih (OMA.S_mo_486794.east p) (fun q hq => h q (by
      have : (OMA.S_mo_486794.east p).1 + (OMA.S_mo_486794.east p).2 = p.1 + (p.2 + 1) := rfl
      omega))
    rw [p338_route_succ, p338_route_succ, hs, he, is, ie]

theorem p338_route_sum (a : OMA.S_mo_486794.Cell → Bool) (t : OMA.S_mo_486794.Filling) :
    ∀ (n : ℕ) (p q : OMA.S_mo_486794.Cell), q ∈ OMA.S_mo_486794.route a t p n →
    p.1 + p.2 ≤ q.1 + q.2 := by
  intro n
  induction n with
  | zero =>
    intro p q h
    have h' : q ∈ [p] := h
    rw [List.mem_singleton.1 h']
  | succ n ih =>
    intro p q h
    rw [p338_route_succ] at h
    split_ifs at h
    · rcases List.mem_cons.1 h with h | h
      · rw [h]
      · have := ih (OMA.S_mo_486794.south p) q h
        have e : (OMA.S_mo_486794.south p).1 + (OMA.S_mo_486794.south p).2 = p.1 + 1 + p.2 := rfl
        omega
    · rcases List.mem_cons.1 h with h | h
      · rw [h]
      · have := ih (OMA.S_mo_486794.east p) q h
        have e : (OMA.S_mo_486794.east p).1 + (OMA.S_mo_486794.east p).2 = p.1 + (p.2 + 1) := rfl
        omega
    · rw [List.mem_singleton.1 h]

theorem p338_route_head (a : OMA.S_mo_486794.Cell → Bool) (t : OMA.S_mo_486794.Filling) :
    ∀ (n : ℕ) (p : OMA.S_mo_486794.Cell), ∃ R, OMA.S_mo_486794.route a t p n = p :: R := by
  intro n p
  cases n with
  | zero => exact ⟨[], rfl⟩
  | succ n =>
    rw [p338_route_succ]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem p338_shifted_upd (τ : OMA.S_mo_486794.Filling) (p : OMA.S_mo_486794.Cell) (v : ℕ) :
    ∀ (R : List OMA.S_mo_486794.Cell), p ∉ R →
    OMA.S_mo_486794.shifted (p338_upd τ p v) R = p338_upd (OMA.S_mo_486794.shifted τ R) p v := by
  intro R
  induction R with
  | nil => intro _; rfl
  | cons p1 R ih =>
    intro h
    cases R with
    | nil => rfl
    | cons p2 R2 =>
      have h1 : p ≠ p1 := fun e => h (e ▸ List.mem_cons_self)
      have h2 : p2 ≠ p := fun e => h (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have ih' := ih (fun hh => h (List.mem_cons_of_mem _ hh))
      funext x
      show (if x = p1 then p338_upd τ p v p2 else
          OMA.S_mo_486794.shifted (p338_upd τ p v) (p2 :: R2) x) =
        (if x = p then v else (if x = p1 then τ p2 else OMA.S_mo_486794.shifted τ (p2 :: R2) x))
      rw [ih', p338_upd_ne τ p p2 v h2]
      by_cases hx1 : x = p1
      · rw [if_pos hx1, if_neg (by rw [hx1]; exact Ne.symm h1), if_pos hx1]
      · rw [if_neg hx1, if_neg hx1]
        rfl

theorem p338_shifted_step (a : OMA.S_mo_486794.Cell → Bool) (τ : OMA.S_mo_486794.Filling)
    (p p' : OMA.S_mo_486794.Cell) (n : ℕ) (hsum : p.1 + p.2 < p'.1 + p'.2) :
    OMA.S_mo_486794.route a (p338_upd τ p (τ p')) p' n = OMA.S_mo_486794.route a τ p' n ∧
    OMA.S_mo_486794.shifted τ (p :: OMA.S_mo_486794.route a τ p' n) =
      OMA.S_mo_486794.shifted (p338_upd τ p (τ p')) (OMA.S_mo_486794.route a τ p' n) := by
  constructor
  · apply p338_route_congr
    intro q hq
    exact p338_upd_ne τ p q (τ p') (by intro h; rw [h] at hq; omega)
  · obtain ⟨R, hR⟩ := p338_route_head a τ n p'
    have hnot : p ∉ OMA.S_mo_486794.route a τ p' n := by
      intro h
      have := p338_route_sum a τ n p' p h
      omega
    rw [p338_shifted_upd τ p (τ p') _ hnot, hR]
    rfl

theorem p338_inv_south (l m : List ℕ) (hm : m.Pairwise (· ≥ ·)) (ci cj : ℕ)
    (hc1 : cj + 1 = m[ci]?.getD 0) (hc2 : m[ci+1]?.getD 0 ≤ cj) (i e : ℕ)
    (τ : OMA.S_mo_486794.Filling) (first : Bool)
    (hInv : p338_Inv l m (ci,cj) (i,e) τ first)
    (hS1 : OMA.S_mo_486794.skew l m (i+1, e) = true)
    (hS2 : OMA.S_mo_486794.skew l m (i, e+1) = true → τ (i+1, e) ≤ τ (i, e+1)) :
    p338_Inv l m (ci,cj) (i+1,e) (p338_upd τ (i,e) (τ (i+1,e))) false := by
  unfold p338_Inv at hInv ⊢
  dsimp only at hInv ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := hInv
  obtain ⟨μ, hfull, hm'μ, hμe, hmμ, hci, _⟩ := p338_mu l m hm ci cj i e first hc1 hc2 h1 h2 h3
  have hS1' := (p338_skew_iff l m (i+1) e).1 hS1
  have hbel : ∀ j, OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e) (i+1,j) = true ↔ m[i+1]?.getD 0 ≤ j ∧ j < l[i+1]?.getD 0 :=
    fun j => p338_sh_below l m ci cj i e (i+1) j hci (Nat.lt_succ_self i)
  refine ⟨fun h => absurd h (by simp), fun _ => ⟨by omega, hS1'.1⟩, hS1'.2, ?_, ?_⟩
  · intro r j j' hjj hs hs'
    by_cases hr : r = i
    · subst hr
      rw [p338_after_iff] at hs hs'
      have b1 := (hfull j).1 hs.1
      have b2 := (hfull j').1 hs'.1
      have sh_of : ∀ k, μ ≤ k → k < l[r]?.getD 0 → k ≠ e → OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (r,e) (r,k) = true := by
        intro k k1 k2 k3
        rw [p338_after_iff]
        exact ⟨(hfull k).2 ⟨k1, k2⟩, by intro h; exact k3 (Prod.mk.inj h).2⟩
      by_cases hje : j = e
      · subst hje
        rw [p338_upd_self, p338_upd_ne _ _ _ _ (by intro h; have := (Prod.mk.inj h).2; omega)]
        have hE : OMA.S_mo_486794.skew l m (r, j+1) = true := (p338_skew_iff l m r (j+1)).2 ⟨by omega, by omega⟩
        have x1 := hS2 hE
        by_cases hj' : j' = j + 1
        · rw [hj']; exact x1
        · exact Nat.le_trans x1 (h4 r (j+1) j' (by omega) (sh_of _ (by omega) (by omega) (by omega))
            (sh_of _ b2.1 b2.2 (by omega)))
      · by_cases hje' : j' = e
        · subst hje'
          rw [p338_upd_self, p338_upd_ne _ _ _ _ (by intro h; exact hje (Prod.mk.inj h).2)]
          have y1 := h5 r j (Nat.le_refl _) (sh_of j b1.1 b1.2 hje) ((hbel j).2 ⟨by omega, by omega⟩)
          have y2 := h4 (r+1) j j' hjj ((hbel j).2 ⟨by omega, by omega⟩) ((hbel j').2 ⟨hS1'.1, hS1'.2⟩)
          omega
        · rw [p338_upd_ne _ _ _ _ (by intro h; exact hje (Prod.mk.inj h).2),
            p338_upd_ne _ _ _ _ (by intro h; exact hje' (Prod.mk.inj h).2)]
          exact h4 r j j' hjj (sh_of j b1.1 b1.2 hje) (sh_of j' b2.1 b2.2 hje')
    · rw [p338_upd_ne _ _ _ _ (by intro h; exact hr (Prod.mk.inj h).1),
        p338_upd_ne _ _ _ _ (by intro h; exact hr (Prod.mk.inj h).1)]
      exact h4 r j j' hjj
        (p338_after_swap _ _ _ _ _ hs (by intro h; exact hr (Prod.mk.inj h).1))
        (p338_after_swap _ _ _ _ _ hs' (by intro h; exact hr (Prod.mk.inj h).1))
  · intro r j hr hs hs'
    rw [p338_upd_ne _ _ _ _ (by intro h; have := (Prod.mk.inj h).1; omega),
      p338_upd_ne _ _ _ _ (by intro h; have := (Prod.mk.inj h).1; omega)]
    exact h5 r j (by omega)
      (p338_after_swap _ _ _ _ _ hs (by intro h; have := (Prod.mk.inj h).1; omega))
      (p338_after_swap _ _ _ _ _ hs' (by intro h; have := (Prod.mk.inj h).1; omega))

theorem p338_inv_east (l m : List ℕ) (hm : m.Pairwise (· ≥ ·)) (ci cj : ℕ)
    (hc1 : cj + 1 = m[ci]?.getD 0) (hc2 : m[ci+1]?.getD 0 ≤ cj) (i e : ℕ)
    (τ : OMA.S_mo_486794.Filling) (first : Bool)
    (hInv : p338_Inv l m (ci,cj) (i,e) τ first)
    (hE : OMA.S_mo_486794.skew l m (i, e+1) = true)
    (hnS : OMA.S_mo_486794.skew l m (i+1, e) = true → τ (i, e+1) < τ (i+1, e)) :
    p338_Inv l m (ci,cj) (i,e+1) (p338_upd τ (i,e) (τ (i,e+1))) first := by
  unfold p338_Inv at hInv ⊢
  dsimp only at hInv ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := hInv
  obtain ⟨μ, hfull, hm'μ, hμe, hmμ, hci, _⟩ := p338_mu l m hm ci cj i e first hc1 hc2 h1 h2 h3
  have hE' := (p338_skew_iff l m i (e+1)).1 hE
  have shE : OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e) (i,e+1) = true := by
    rw [p338_after_iff]
    exact ⟨Or.inl hE, by intro h; have := (Prod.mk.inj h).2; omega⟩
  refine ⟨fun h => ⟨(h1 h).1, by have := (h1 h).2; omega⟩, fun h => ⟨(h2 h).1, hE'.1⟩, hE'.2, ?_, ?_⟩
  · intro r j j' hjj hs hs'
    by_cases hr : r = i
    · subst hr
      have sh_of : ∀ k, OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (r,e+1) (r,k) = true → k ≠ e → OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (r,e) (r,k) = true := by
        intro k k1 k3
        exact p338_after_swap _ _ _ _ _ k1 (by intro h; exact k3 (Prod.mk.inj h).2)
      have hj1 : j ≠ e + 1 := by
        intro h; rw [p338_after_iff] at hs; exact hs.2 (by rw [h])
      have hj1' : j' ≠ e + 1 := by
        intro h; rw [p338_after_iff] at hs'; exact hs'.2 (by rw [h])
      by_cases hje : j = e
      · subst hje
        rw [p338_upd_self, p338_upd_ne _ _ _ _ (by intro h; have := (Prod.mk.inj h).2; omega)]
        exact h4 r (j+1) j' (by omega) shE (sh_of j' hs' (by omega))
      · by_cases hje' : j' = e
        · subst hje'
          rw [p338_upd_self, p338_upd_ne _ _ _ _ (by intro h; exact hje (Prod.mk.inj h).2)]
          exact h4 r j (j'+1) (by omega) (sh_of j hs hje) shE
        · rw [p338_upd_ne _ _ _ _ (by intro h; exact hje (Prod.mk.inj h).2),
            p338_upd_ne _ _ _ _ (by intro h; exact hje' (Prod.mk.inj h).2)]
          exact h4 r j j' hjj (sh_of j hs hje) (sh_of j' hs' hje')
    · rw [p338_upd_ne _ _ _ _ (by intro h; exact hr (Prod.mk.inj h).1),
        p338_upd_ne _ _ _ _ (by intro h; exact hr (Prod.mk.inj h).1)]
      exact h4 r j j' hjj
        (p338_after_swap _ _ _ _ _ hs (by intro h; exact hr (Prod.mk.inj h).1))
        (p338_after_swap _ _ _ _ _ hs' (by intro h; exact hr (Prod.mk.inj h).1))
  · intro r j hr hs hs'
    have e2 : p338_upd τ (i,e) (τ (i,e+1)) (r+1,j) = τ (r+1,j) :=
      p338_upd_ne _ _ _ _ (by intro h; have := (Prod.mk.inj h).1; omega)
    rw [e2]
    have s2 : OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e) (r+1,j) = true :=
      p338_after_swap _ _ _ _ _ hs' (by intro h; have := (Prod.mk.inj h).1; omega)
    by_cases hrj : r = i ∧ j = e
    · obtain ⟨hr1, hj1⟩ := hrj
      subst hr1
      subst hj1
      rw [p338_upd_self]
      apply hnS
      rw [p338_after_iff] at hs'
      rcases hs'.1 with h | h
      · exact h
      · have := (Prod.mk.inj h).1
        omega
    · rw [p338_upd_ne _ _ _ _ (by intro h; exact hrj ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩)]
      exact h5 r j hr
        (p338_after_swap _ _ _ _ _ hs (by intro h; exact hrj ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩)) s2

theorem p338_east_perm (l m : List ℕ) (hm : m.Pairwise (· ≥ ·)) (ci cj : ℕ)
    (hc1 : cj + 1 = m[ci]?.getD 0) (hc2 : m[ci+1]?.getD 0 ≤ cj) (i e : ℕ)
    (τ : OMA.S_mo_486794.Filling) (first : Bool)
    (hInv : p338_Inv l m (ci,cj) (i,e) τ first)
    (hE : OMA.S_mo_486794.skew l m (i, e+1) = true) :
    (p338_E l (OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e+1)) (p338_upd τ (i,e) (τ (i,e+1)))).Perm (p338_E l (OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e)) τ) := by
  unfold p338_Inv at hInv
  dsimp only at hInv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hInv
  obtain ⟨μ, hfull, hm'μ, hμe, hmμ, hci, _⟩ := p338_mu l m hm ci cj i e first hc1 hc2 h1 h2 h3
  have hE' := (p338_skew_iff l m i (e+1)).1 hE
  unfold p338_E
  apply List.Perm.flatMap_left
  intro r _
  by_cases hr : r = i
  · subst hr
    have A1 := p338_row_ins l (fun q => OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (r,e) q && OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (r,e+1) q) (OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (r,e)) τ τ r (e+1) hE'.2
      (by simp [p338_after_hole])
      (by rw [p338_after_iff]; exact ⟨Or.inl hE, by intro h; have := (Prod.mk.inj h).2; omega⟩)
      (by
        intro j _ hj
        try dsimp only
        by_cases hje : j = e
        · subst hje; simp [p338_after_hole]
        · rw [p338_after_eq_of_ne _ _ (r,e) (r,e+1) (r,j) (by intro h; exact hje (Prod.mk.inj h).2)
            (by intro h; exact hj (Prod.mk.inj h).2)]
          simp)
      (fun _ _ _ => rfl)
    have A2 := p338_row_ins l (fun q => OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (r,e) q && OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (r,e+1) q) (OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (r,e+1)) τ
      (p338_upd τ (r,e) (τ (r,e+1))) r e h3
      (by simp [p338_after_hole])
      (by rw [p338_after_iff]; exact ⟨(hfull e).2 ⟨hμe, h3⟩, by intro h; have := (Prod.mk.inj h).2; omega⟩)
      (by
        intro j _ hj
        try dsimp only
        by_cases hje : j = e + 1
        · subst hje; simp [p338_after_hole]
        · rw [p338_after_eq_of_ne _ _ (r,e) (r,e+1) (r,j) (by intro h; exact hj (Prod.mk.inj h).2)
            (by intro h; exact hje (Prod.mk.inj h).2)]
          simp)
      (by intro j _ hj; exact (p338_upd_ne _ _ _ _ (by intro h; exact hj (Prod.mk.inj h).2)).symm)
    rw [p338_upd_self] at A2
    exact A2.trans A1.symm
  · rw [p338_row_congr l (OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e+1)) (OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e)) (p338_upd τ (i,e) (τ (i,e+1))) τ r
      (fun j _ => p338_after_eq_of_ne _ _ _ _ _ (by intro h; exact hr (Prod.mk.inj h).1)
        (by intro h; exact hr (Prod.mk.inj h).1))
      (fun j _ _ => p338_upd_ne _ _ _ _ (by intro h; exact hr (Prod.mk.inj h).1))]

/-- The three counting facts for the rows `i`, `i+1` of a filling with a hole at `(i,e)`. -/
theorem p338_counts (l m : List ℕ) (hl : l.Pairwise (· ≥ ·)) (ci cj i e μ : ℕ)
    (τ : OMA.S_mo_486794.Filling) (hci : ci ≤ i)
    (hfull : ∀ j, (OMA.S_mo_486794.skew l m (i,j) = true ∨ (i,j) = (ci,cj)) ↔ μ ≤ j ∧ j < l[i]?.getD 0)
    (hm'μ : m[i+1]?.getD 0 ≤ μ) (hμe : μ ≤ e) (hmμ : m[i]?.getD 0 ≤ μ + 1)
    (h4 : ∀ r j j', j < j' → OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e) (r,j) = true → OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e) (r,j') = true → τ (r,j) ≤ τ (r,j'))
    (h5 : ∀ r j, i ≤ r → OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e) (r,j) = true → OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e) (r+1,j) = true → τ (r,j) < τ (r+1,j))
    (hL : i + 1 < l.length)
    (B : List (ℕ × ℕ)) (hp : B.Perm (p338_E l (OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e)) τ)) :
    (∀ y, B.countP (fun x => decide (x.1 = l.length - 1 - (i+1) ∧ x.2 ≤ y)) ≤
      B.countP (fun x => decide (x.1 = l.length - 1 - (i+1) + 1 ∧ x.2 < y)) +
        (μ - m[i+1]?.getD 0 + 1)) ∧
    (∀ y, (∀ j, j < l[i+1]?.getD 0 → m[i+1]?.getD 0 ≤ j → τ (i+1,j) ≤ y → j < e) →
      B.countP (fun x => decide (x.1 = l.length - 1 - (i+1) ∧ x.2 ≤ y)) + 1 ≤
      B.countP (fun x => decide (x.1 = l.length - 1 - (i+1) + 1 ∧ x.2 < y)) +
        (μ - m[i+1]?.getD 0 + 1)) ∧
    (e < l[i+1]?.getD 0 → (OMA.S_mo_486794.skew l m (i, e+1) = true → τ (i+1, e) ≤ τ (i, e+1)) →
      B.countP (fun x => decide (x.1 = l.length - 1 - (i+1) + 1 ∧ x.2 < τ (i+1,e))) +
        (μ - m[i+1]?.getD 0 + 1) ≤
      B.countP (fun x => decide (x.1 = l.length - 1 - (i+1) ∧ x.2 ≤ τ (i+1,e)))) := by
  have hll := p338_getD_anti l hl i
  have hbel : ∀ j, OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e) (i+1,j) = true ↔ m[i+1]?.getD 0 ≤ j ∧ j < l[i+1]?.getD 0 :=
    fun j => p338_sh_below l m ci cj i e (i+1) j hci (Nat.lt_succ_self i)
  have hrow : ∀ j, OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e) (i,j) = true ↔ (μ ≤ j ∧ j < l[i]?.getD 0) ∧ j ≠ e := by
    intro j
    rw [p338_after_iff, hfull j]
    constructor
    · intro h; exact ⟨h.1, fun hh => h.2 (by rw [hh])⟩
    · intro h; exact ⟨h.1, fun hh => h.2 (Prod.mk.inj hh).2⟩
  have hT : ∀ j, j < l[i]?.getD 0 → ((fun j => OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e) (i,j)) j = true ↔ μ ≤ j ∧ j ≠ e) := by
    intro j hj
    show OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e) (i,j) = true ↔ μ ≤ j ∧ j ≠ e
    rw [hrow j]
    constructor
    · intro h; exact ⟨h.1.1, h.2⟩
    · intro h; exact ⟨⟨h.1, hj⟩, h.2⟩
  have hBm : ∀ j, j < l[i+1]?.getD 0 →
      ((fun j => OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e) (i+1,j)) j = true ↔ m[i+1]?.getD 0 ≤ j) := by
    intro j hj
    show OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e) (i+1,j) = true ↔ m[i+1]?.getD 0 ≤ j
    rw [hbel j]
    constructor
    · intro h; exact h.1
    · intro h; exact ⟨h, hj⟩
  have hcol : ∀ j, μ ≤ j → j ≠ e → j < l[i+1]?.getD 0 →
      (fun j => τ (i,j)) j < (fun j => τ (i+1,j)) j := by
    intro j k1 k2 k3
    exact h5 i j (Nat.le_refl _) ((hrow j).2 ⟨⟨k1, by omega⟩, k2⟩) ((hbel j).2 ⟨by omega, k3⟩)
  have hmonoB : ∀ j j', m[i+1]?.getD 0 ≤ j → j ≤ j' → j' < l[i+1]?.getD 0 →
      τ (i+1,j) ≤ τ (i+1,j') := by
    intro j j' k1 k2 k3
    by_cases hjj : j = j'
    · rw [hjj]
    · exact h4 (i+1) j j' (by omega) ((hbel j).2 ⟨k1, by omega⟩) ((hbel j').2 ⟨by omega, k3⟩)
  have hb : l.length - 1 - (i+1) + 1 = l.length - 1 - i := by omega
  have hi : i < l.length := by omega
  have cA : ∀ y, B.countP (fun x => decide (x.1 = l.length - 1 - (i+1) ∧ x.2 ≤ y)) =
      (List.range (l[i+1]?.getD 0)).countP
        (fun j => OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e) (i+1,j) && decide (τ (i+1,j) ≤ y)) := by
    intro y
    rw [List.Perm.countP_eq _ hp]
    exact p338_E_countP l _ τ (i+1) hL (fun v => v ≤ y)
  have cB : ∀ y, B.countP (fun x => decide (x.1 = l.length - 1 - (i+1) + 1 ∧ x.2 < y)) =
      (List.range (l[i]?.getD 0)).countP
        (fun j => OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e) (i,j) && decide (τ (i,j) < y)) := by
    intro y
    rw [List.Perm.countP_eq _ hp, hb]
    exact p338_E_countP l _ τ i hi (fun v => v < y)
  refine ⟨?_, ?_, ?_⟩
  · intro y
    rw [cA, cB]
    exact p338_cnt_b (fun j => OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e) (i,j)) (fun j => OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e) (i+1,j))
      (fun j => τ (i,j)) (fun j => τ (i+1,j)) μ e _ _ _ y hT hBm hll hcol
  · intro y hy
    rw [cA, cB]
    exact p338_cnt_c (fun j => OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e) (i,j)) (fun j => OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e) (i+1,j))
      (fun j => τ (i,j)) (fun j => τ (i+1,j)) μ e _ _ _ y hT hBm hll hcol hy
  · intro hel hS2
    rw [cA, cB]
    refine p338_cnt_d (fun j => OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e) (i,j)) (fun j => OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e) (i+1,j))
      (fun j => τ (i,j)) (fun j => τ (i+1,j)) μ e _ _ _ (τ (i+1,e)) hT hBm hm'μ hμe hel ?_ ?_
    · intro j k1 k2
      exact hmonoB j e k1 k2 hel
    · intro j k1 k2
      have hE : OMA.S_mo_486794.skew l m (i, e+1) = true := (p338_skew_iff l m i (e+1)).2 ⟨by omega, by omega⟩
      have x1 := hS2 hE
      by_cases hj' : j = e + 1
      · rw [hj']; exact x1
      · exact Nat.le_trans x1 (h4 i (e+1) j (by omega)
          ((hrow _).2 ⟨⟨by omega, by omega⟩, by omega⟩) ((hrow _).2 ⟨⟨by omega, k1⟩, by omega⟩))

theorem p338_south_step (l m : List ℕ) (hl : l.Pairwise (· ≥ ·)) (hm : m.Pairwise (· ≥ ·))
    (ci cj : ℕ) (hc1 : cj + 1 = m[ci]?.getD 0) (hc2 : m[ci+1]?.getD 0 ≤ cj) (i e : ℕ)
    (τ : OMA.S_mo_486794.Filling) (first : Bool)
    (hInv : p338_Inv l m (ci,cj) (i,e) τ first)
    (hS1 : OMA.S_mo_486794.skew l m (i+1, e) = true)
    (hS2 : OMA.S_mo_486794.skew l m (i, e+1) = true → τ (i+1, e) ≤ τ (i, e+1))
    (B : List (ℕ × ℕ)) (hB : B.Pairwise p338_VL) (hp : B.Perm (p338_E l (OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e)) τ)) :
    ∃ B' : List (ℕ × ℕ), B'.Pairwise p338_VL ∧
      B'.Perm (p338_E l (OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i+1,e)) (p338_upd τ (i,e) (τ (i+1,e)))) ∧
      i + 1 < l.length ∧
      p338_M (l.length - 2 - i) (B.map Prod.fst) =
        m[i]?.getD 0 - m[i+1]?.getD 0 + (if first = true then 0 else 1) ∧
      p338_f (l.length - 2 - i) (B.map Prod.fst) = B'.map Prod.fst := by
  unfold p338_Inv at hInv
  dsimp only at hInv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hInv
  obtain ⟨μ, hfull, hm'μ, hμe, hmμ, hci, hθ⟩ := p338_mu l m hm ci cj i e first hc1 hc2 h1 h2 h3
  have hS1' := (p338_skew_iff l m (i+1) e).1 hS1
  have hL : i + 1 < l.length := p338_lt_length l (i+1) (by omega)
  have hi : i < l.length := by omega
  have hbel : ∀ j, OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e) (i+1,j) = true ↔ m[i+1]?.getD 0 ≤ j ∧ j < l[i+1]?.getD 0 :=
    fun j => p338_sh_below l m ci cj i e (i+1) j hci (Nat.lt_succ_self i)
  have hmonoB : ∀ j j', m[i+1]?.getD 0 ≤ j → j ≤ j' → j' < l[i+1]?.getD 0 →
      τ (i+1,j) ≤ τ (i+1,j') := by
    intro j j' k1 k2 k3
    by_cases hjj : j = j'
    · rw [hjj]
    · exact h4 (i+1) j j' (by omega) ((hbel j).2 ⟨k1, by omega⟩) ((hbel j').2 ⟨by omega, k3⟩)
  obtain ⟨H1, H2c, H3c⟩ := p338_counts l m hl ci cj i e μ τ hci hfull hm'μ hμe hmμ h4 h5 hL B hp
  have ha : l.length - 2 - i = l.length - 1 - (i+1) := by omega
  have hb : l.length - 1 - (i+1) + 1 = l.length - 1 - i := by omega
  rw [ha]
  have hmem : (l.length - 1 - (i+1), τ (i+1,e)) ∈ B :=
    (hp.mem_iff).2 (p338_E_mem l _ τ (i+1) e hL hS1'.2 ((hbel e).2 hS1'))
  have H2 : ∀ y, y < τ (i+1,e) →
      B.countP (fun x => decide (x.1 = l.length - 1 - (i+1) ∧ x.2 ≤ y)) + 1 ≤
      B.countP (fun x => decide (x.1 = l.length - 1 - (i+1) + 1 ∧ x.2 < y)) +
        (μ - m[i+1]?.getD 0 + 1) := by
    intro y hy
    apply H2c
    intro j k1 k2 k3
    by_contra hcon
    have := hmonoB e j hS1'.1 (by omega) k1
    omega
  obtain ⟨B1, B2, hBeq, hM, hf, hsorted⟩ := p338_abs_south (l.length - 1 - (i+1)) (τ (i+1,e))
    (μ - m[i+1]?.getD 0 + 1) B hB hmem H1 H2 (H3c hS1'.2 hS2) (by omega)
  refine ⟨B1 ++ (l.length - 1 - (i+1) + 1, τ (i+1,e)) :: B2, hsorted, ?_, hL, hM.trans hθ.symm, hf⟩
  obtain ⟨E0, pE, pE'⟩ := p338_fm2 (p338_row l (OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e)) τ)
    (p338_row l (OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i+1,e)) (p338_upd τ (i,e) (τ (i+1,e)))) i (i+1)
    (l.length - 1 - (i+1), τ (i+1,e)) (l.length - 1 - (i+1) + 1, τ (i+1,e))
    (List.range l.length).reverse
    (List.nodup_reverse.2 List.nodup_range) (List.mem_reverse.2 (List.mem_range.2 hi))
    (List.mem_reverse.2 (List.mem_range.2 hL)) (by omega)
    (by
      intro r _ hr1 hr2
      exact p338_row_congr l _ _ _ _ r
        (fun j _ => p338_after_eq_of_ne _ _ _ _ _ (by intro h; exact hr2 (Prod.mk.inj h).1)
          (by intro h; exact hr1 (Prod.mk.inj h).1))
        (fun j _ _ => p338_upd_ne _ _ _ _ (by intro h; exact hr1 (Prod.mk.inj h).1)))
    (p338_row_ins l (OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i+1,e)) (OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e)) (p338_upd τ (i,e) (τ (i+1,e))) τ (i+1) e hS1'.2
        (p338_after_hole _ _ _) ((hbel e).2 hS1')
        (fun j _ hj => p338_after_eq_of_ne _ _ _ _ _ (by intro h; exact hj (Prod.mk.inj h).2)
          (by intro h; have := (Prod.mk.inj h).1; omega))
        (fun j _ _ => p338_upd_ne _ _ _ _ (by intro h; have := (Prod.mk.inj h).1; omega)))
    (by
      have := p338_row_ins l (OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e)) (OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i+1,e)) τ (p338_upd τ (i,e) (τ (i+1,e))) i e h3
        (p338_after_hole _ _ _)
        (by rw [p338_after_iff]
            exact ⟨(hfull e).2 ⟨hμe, h3⟩, by intro h; have := (Prod.mk.inj h).1; omega⟩)
        (fun j _ hj => p338_after_eq_of_ne _ _ _ _ _ (by intro h; exact hj (Prod.mk.inj h).2)
          (by intro h; have := (Prod.mk.inj h).1; omega))
        (fun j _ hj => (p338_upd_ne _ _ _ _ (by intro h; exact hj (Prod.mk.inj h).2)).symm)
      rw [p338_upd_self, ← hb] at this
      exact this)
  have pB : B.Perm ((l.length - 1 - (i+1), τ (i+1,e)) :: (B1 ++ B2)) := by
    rw [hBeq]; exact List.perm_middle
  have p0 : (B1 ++ B2).Perm E0 := List.Perm.cons_inv (pB.symm.trans (hp.trans pE))
  exact (List.perm_middle.trans (List.Perm.cons _ p0)).trans pE'.symm

theorem p338_stop_step (l m : List ℕ) (hl : l.Pairwise (· ≥ ·)) (hm : m.Pairwise (· ≥ ·))
    (ci cj : ℕ) (hc1 : cj + 1 = m[ci]?.getD 0) (hc2 : m[ci+1]?.getD 0 ≤ cj) (i e : ℕ)
    (τ : OMA.S_mo_486794.Filling) (first : Bool)
    (hInv : p338_Inv l m (ci,cj) (i,e) τ first)
    (hnE : OMA.S_mo_486794.skew l m (i, e+1) = false) (hnS : OMA.S_mo_486794.skew l m (i+1, e) = false)
    (B : List (ℕ × ℕ)) (hB : B.Pairwise p338_VL) (hp : B.Perm (p338_E l (OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e)) τ)) :
    e = l[i]?.getD 0 - 1 ∧ (i + 1 < l.length →
      p338_M (l.length - 2 - i) (B.map Prod.fst) <
        m[i]?.getD 0 - m[i+1]?.getD 0 + (if first = true then 0 else 1)) := by
  unfold p338_Inv at hInv
  dsimp only at hInv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hInv
  obtain ⟨μ, hfull, hm'μ, hμe, hmμ, hci, hθ⟩ := p338_mu l m hm ci cj i e first hc1 hc2 h1 h2 h3
  have hnE' : ¬ (m[i]?.getD 0 ≤ e + 1 ∧ e + 1 < l[i]?.getD 0) := by
    intro h
    rw [(p338_skew_iff l m i (e+1)).2 h] at hnE
    exact absurd hnE (by simp)
  have hnS' : ¬ (m[i+1]?.getD 0 ≤ e ∧ e < l[i+1]?.getD 0) := by
    intro h
    rw [(p338_skew_iff l m (i+1) e).2 h] at hnS
    exact absurd hnS (by simp)
  refine ⟨by omega, ?_⟩
  intro hL
  obtain ⟨_, H2c, _⟩ := p338_counts l m hl ci cj i e μ τ hci hfull hm'μ hμe hmμ h4 h5 hL B hp
  have ha : l.length - 2 - i = l.length - 1 - (i+1) := by omega
  rw [ha, hθ]
  refine p338_abs_stop _ _ B hB ?_ (by omega)
  intro y
  apply H2c
  intro j k1 k2 k3
  omega

/-! Module E6: the slide (induction along the route) -/

theorem p338_Phi_succ (L : ℕ) (m : List ℕ) (n : ℕ) (first : Bool) (i : ℕ) (u : List ℕ) :
    p338_Phi L m (n+1) first i u =
      if i + 1 < L ∧ p338_M (L - 2 - i) u =
          m[i]?.getD 0 - m[i+1]?.getD 0 + (if first = true then 0 else 1)
      then p338_Phi L m n false (i+1) (p338_f (L - 2 - i) u) else (u, i) := rfl

/-- E5 (generalised over the position of the hole). -/
theorem p338_slide_aux (l m : List ℕ) (hl : l.Pairwise (· ≥ ·)) (hm : m.Pairwise (· ≥ ·))
    (ci cj : ℕ) (hc1 : cj + 1 = m[ci]?.getD 0) (hc2 : m[ci+1]?.getD 0 ≤ cj) :
    ∀ (n i e : ℕ) (τ : OMA.S_mo_486794.Filling) (first : Bool) (B : List (ℕ × ℕ)),
      l.length + l.sum ≤ n + i + e + 1 →
      p338_Inv l m (ci,cj) (i,e) τ first →
      B.Pairwise p338_VL →
      B.Perm (p338_E l (OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (i,e)) τ) →
      ∃ (B' : List (ℕ × ℕ)) (i1 : ℕ),
        B'.Pairwise p338_VL ∧
        B'.Perm (p338_E l (OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) ((OMA.S_mo_486794.route (OMA.S_mo_486794.skew l m) τ (i,e) n).getLastD (ci,cj)))
          (OMA.S_mo_486794.shifted τ (OMA.S_mo_486794.route (OMA.S_mo_486794.skew l m) τ (i,e) n))) ∧
        (p338_E l (OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) ((OMA.S_mo_486794.route (OMA.S_mo_486794.skew l m) τ (i,e) n).getLastD (ci,cj)))
          (OMA.S_mo_486794.shifted τ (OMA.S_mo_486794.route (OMA.S_mo_486794.skew l m) τ (i,e) n))).Pairwise p338_LV ∧
        p338_Phi l.length m (l.length - i) first i (B.map Prod.fst) = (B'.map Prod.fst, i1) ∧
        (OMA.S_mo_486794.route (OMA.S_mo_486794.skew l m) τ (i,e) n).getLastD (ci,cj) = (i1, l[i1]?.getD 0 - 1) := by
  intro n
  induction n with
  | zero =>
    intro i e τ first B hfuel hInv _ _
    exfalso
    unfold p338_Inv at hInv
    dsimp only at hInv
    have h3 := hInv.2.2.1
    have s1 := p338_le_sum l i
    have s2 := p338_lt_length l i (by omega)
    omega
  | succ n ih =>
    intro i e τ first B hfuel hInv hB hp
    have hInv' := hInv
    unfold p338_Inv at hInv'
    dsimp only at hInv'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hInv'
    have hiL : i < l.length := p338_lt_length l i (by omega)
    have hs : OMA.S_mo_486794.south (i,e) = (i+1,e) := rfl
    have he : OMA.S_mo_486794.east (i,e) = (i,e+1) := rfl
    rw [p338_route_succ]
    by_cases hc : ((OMA.S_mo_486794.skew l m) (OMA.S_mo_486794.south (i,e)) && (!(OMA.S_mo_486794.skew l m) (OMA.S_mo_486794.east (i,e)) ||
        decide (τ (OMA.S_mo_486794.south (i,e)) ≤ τ (OMA.S_mo_486794.east (i,e))))) = true
    · rw [if_pos hc, hs]
      have hc' : (OMA.S_mo_486794.skew l m) (i+1,e) = true ∧ ((OMA.S_mo_486794.skew l m) (i,e+1) = true → τ (i+1,e) ≤ τ (i,e+1)) := by
        have hc2' : ((OMA.S_mo_486794.skew l m) (i+1,e) && (!(OMA.S_mo_486794.skew l m) (i,e+1) || decide (τ (i+1,e) ≤ τ (i,e+1)))) = true := hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc2'
        refine ⟨hc2'.1, fun h => ?_⟩
        rcases hc2'.2 with h' | h'
        · rw [h] at h'; exact absurd h' (by simp)
        · exact h'
      obtain ⟨B', hB', hp', hL, hM, hf⟩ := p338_south_step l m hl hm ci cj hc1 hc2 i e τ first hInv
        hc'.1 hc'.2 B hB hp
      have hInvS := p338_inv_south l m hm ci cj hc1 hc2 i e τ first hInv hc'.1 hc'.2
      obtain ⟨r1, r2⟩ := p338_shifted_step (OMA.S_mo_486794.skew l m) τ (i,e) (i+1,e) n (by show i + e < i + 1 + e; omega)
      obtain ⟨B'', i1, g1, g2, g3, g4, g5⟩ := ih (i+1) e (p338_upd τ (i,e) (τ (i+1,e))) false B'
        (by omega) hInvS hB' hp'
      rw [r1] at g2 g3 g5
      have hlast : ((i,e) :: OMA.S_mo_486794.route (OMA.S_mo_486794.skew l m) τ (i+1,e) n).getLastD (ci,cj) =
          (OMA.S_mo_486794.route (OMA.S_mo_486794.skew l m) τ (i+1,e) n).getLastD (ci,cj) := by
        obtain ⟨R, hR⟩ := p338_route_head (OMA.S_mo_486794.skew l m) τ n (i+1,e)
        rw [hR]
        simp only [List.getLastD_cons]
      rw [hlast, r2]
      refine ⟨B'', i1, g1, g2, g3, ?_, g5⟩
      have hLi : l.length - i = (l.length - (i+1)) + 1 := by omega
      rw [hLi, p338_Phi_succ, if_pos ⟨hL, hM⟩, hf]
      exact g4
    · rw [if_neg hc]
      by_cases hE : (OMA.S_mo_486794.skew l m) (OMA.S_mo_486794.east (i,e)) = true
      · rw [if_pos hE, he]
        have hE' : (OMA.S_mo_486794.skew l m) (i,e+1) = true := hE
        have hnS : (OMA.S_mo_486794.skew l m) (i+1,e) = true → τ (i,e+1) < τ (i+1,e) := by
          intro hS
          by_contra hlt
          apply hc
          show ((OMA.S_mo_486794.skew l m) (i+1,e) && (!(OMA.S_mo_486794.skew l m) (i,e+1) || decide (τ (i+1,e) ≤ τ (i,e+1)))) = true
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
          exact ⟨hS, Or.inr (by omega)⟩
        have hInvE := p338_inv_east l m hm ci cj hc1 hc2 i e τ first hInv hE' hnS
        have hpE := hp.trans (p338_east_perm l m hm ci cj hc1 hc2 i e τ first hInv hE').symm
        obtain ⟨r1, r2⟩ := p338_shifted_step (OMA.S_mo_486794.skew l m) τ (i,e) (i,e+1) n (by show i + e < i + (e + 1); omega)
        obtain ⟨B'', i1, g1, g2, g3, g4, g5⟩ := ih i (e+1) (p338_upd τ (i,e) (τ (i,e+1))) first B
          (by omega) hInvE hB hpE
        rw [r1] at g2 g3 g5
        have hlast : ((i,e) :: OMA.S_mo_486794.route (OMA.S_mo_486794.skew l m) τ (i,e+1) n).getLastD (ci,cj) =
            (OMA.S_mo_486794.route (OMA.S_mo_486794.skew l m) τ (i,e+1) n).getLastD (ci,cj) := by
          obtain ⟨R, hR⟩ := p338_route_head (OMA.S_mo_486794.skew l m) τ n (i,e+1)
          rw [hR]
          simp only [List.getLastD_cons]
        rw [hlast, r2]
        exact ⟨B'', i1, g1, g2, g3, g4, g5⟩
      · rw [if_neg hE]
        have hnE : (OMA.S_mo_486794.skew l m) (i,e+1) = false := by
          have : ¬ (OMA.S_mo_486794.skew l m) (i,e+1) = true := hE
          simpa using this
        have hnS : (OMA.S_mo_486794.skew l m) (i+1,e) = false := by
          cases hS : (OMA.S_mo_486794.skew l m) (i+1,e) with
          | false => rfl
          | true =>
            exfalso
            apply hc
            show ((OMA.S_mo_486794.skew l m) (i+1,e) && (!(OMA.S_mo_486794.skew l m) (i,e+1) || decide (τ (i+1,e) ≤ τ (i,e+1)))) = true
            rw [hS, hnE]
            rfl
        obtain ⟨hel, hMlt⟩ := p338_stop_step l m hl hm ci cj hc1 hc2 i e τ first hInv hnE hnS B hB hp
        refine ⟨B, i, hB, hp, p338_E_sorted l _ τ h4, ?_, ?_⟩
        · have hLi : l.length - i = (l.length - (i+1)) + 1 := by omega
          rw [hLi, p338_Phi_succ, if_neg]
          intro hcon
          have := hMlt hcon.1
          omega
        · show (i,e) = (i, l[i]?.getD 0 - 1)
          rw [← hel]

/-! Module F: assembly -/

theorem p338_SS_row (l m : List ℕ) (t : OMA.S_mo_486794.Filling) (ht : OMA.S_mo_486794.SS (OMA.S_mo_486794.skew l m) t) (r : ℕ) :
    ∀ (d j : ℕ), (OMA.S_mo_486794.skew l m) (r,j) = true → (OMA.S_mo_486794.skew l m) (r,j+d) = true → t (r,j) ≤ t (r,j+d) := by
  intro d
  induction d with
  | zero => intro j _ _; exact Nat.le_refl _
  | succ d ih =>
    intro j h1 h2
    have h1' := (p338_skew_iff l m r j).1 h1
    have h2' := (p338_skew_iff l m r (j+(d+1))).1 h2
    have h3 : (OMA.S_mo_486794.skew l m) (r, j+d) = true := (p338_skew_iff l m r (j+d)).2 ⟨by omega, by omega⟩
    have h4 := (ht (r, j+d) h3).1 h2
    exact Nat.le_trans (ih j h1 h3) h4

theorem p338_SS_row' (l m : List ℕ) (t : OMA.S_mo_486794.Filling) (ht : OMA.S_mo_486794.SS (OMA.S_mo_486794.skew l m) t) :
    ∀ r j j', j < j' → (OMA.S_mo_486794.skew l m) (r,j) = true → (OMA.S_mo_486794.skew l m) (r,j') = true → t (r,j) ≤ t (r,j') := by
  intro r j j' hjj h1 h2
  have e : j + (j' - j) = j' := by omega
  have := p338_SS_row l m t ht r (j' - j) j h1 (by rw [e]; exact h2)
  rw [e] at this
  exact this

theorem p338_inv_init (l m : List ℕ) (hml : ∀ i : ℕ, m[i]?.getD 0 ≤ l[i]?.getD 0) (ci cj : ℕ)
    (hc1 : cj + 1 = m[ci]?.getD 0) (t : OMA.S_mo_486794.Filling) (ht : OMA.S_mo_486794.SS (OMA.S_mo_486794.skew l m) t) :
    p338_Inv l m (ci,cj) (ci,cj) t true := by
  unfold p338_Inv
  dsimp only
  have hsub : ∀ q, OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) (ci,cj) q = true → (OMA.S_mo_486794.skew l m) q = true := by
    intro q hq
    rw [p338_after_iff] at hq
    rcases hq.1 with h | h
    · exact h
    · exact absurd h hq.2
  refine ⟨fun _ => ⟨rfl, Nat.le_refl _⟩, fun h => absurd h (by simp),
    by have := hml ci; omega, ?_, ?_⟩
  · intro r j j' hjj hs hs'
    exact p338_SS_row' l m t ht r j j' hjj (hsub _ hs) (hsub _ hs')
  · intro r j _ hs hs'
    exact (ht (r,j) (hsub _ hs)).2 (hsub _ hs')

theorem p338_after_init (a : OMA.S_mo_486794.Cell → Bool) (c : OMA.S_mo_486794.Cell) (h : a c = false) :
    OMA.S_mo_486794.afterShape a c c = a := by
  funext q
  unfold OMA.S_mo_486794.afterShape
  by_cases hq : q = c
  · subst hq; simp [h]
  · simp [hq]

theorem p338_VL_insert (x : ℕ × ℕ) : ∀ (B : List (ℕ × ℕ)), B.Pairwise p338_VL →
    ∃ B' : List (ℕ × ℕ), B'.Pairwise p338_VL ∧ B'.Perm (x :: B) := by
  intro B
  induction B with
  | nil => intro _; exact ⟨[x], List.pairwise_singleton _ _, List.Perm.refl _⟩
  | cons y B ih =>
    intro h
    have h' := h
    rw [List.pairwise_cons] at h'
    by_cases hxy : p338_VL x y
    · refine ⟨x :: y :: B, ?_, List.Perm.refl _⟩
      rw [List.pairwise_cons]
      refine ⟨?_, h⟩
      intro z hz
      rcases List.mem_cons.1 hz with hz | hz
      · rw [hz]; exact hxy
      · have := h'.1 z hz
        unfold p338_VL at hxy this ⊢
        omega
    · obtain ⟨B'', s1, s2⟩ := ih h'.2
      refine ⟨y :: B'', ?_, (List.Perm.cons y s2).trans (List.Perm.swap x y B)⟩
      rw [List.pairwise_cons]
      refine ⟨?_, s1⟩
      intro z hz
      rcases List.mem_cons.1 (s2.mem_iff.1 hz) with hz | hz
      · rw [hz]
        unfold p338_VL at hxy ⊢
        omega
      · exact h'.1 z hz

theorem p338_exists_sorted : ∀ (E : List (ℕ × ℕ)),
    ∃ B : List (ℕ × ℕ), B.Pairwise p338_VL ∧ B.Perm E := by
  intro E
  induction E with
  | nil => exact ⟨[], List.Pairwise.nil, List.Perm.refl _⟩
  | cons x E ih =>
    obtain ⟨B, b1, b2⟩ := ih
    obtain ⟨B', c1, c2⟩ := p338_VL_insert x B b1
    exact ⟨B', c1, c2.trans (List.Perm.cons x b2)⟩

theorem p338_final (l m : List ℕ) (hl : l.Pairwise (· ≥ ·)) (hm : m.Pairwise (· ≥ ·))
    (hml : ∀ i : ℕ, m[i]?.getD 0 ≤ l[i]?.getD 0) (t h : OMA.S_mo_486794.Filling) (ci cj : ℕ)
    (hc : OMA.S_mo_486794.inside m (ci,cj) = true)
    (hce : OMA.S_mo_486794.inside m (OMA.S_mo_486794.east (ci,cj)) = false)
    (hcs : OMA.S_mo_486794.inside m (OMA.S_mo_486794.south (ci,cj)) = false)
    (ht : OMA.S_mo_486794.SS (OMA.S_mo_486794.skew l m) t) (hh : OMA.S_mo_486794.SS (OMA.S_mo_486794.skew l m) h)
    (hrec : OMA.S_mo_486794.recordFrom [] (OMA.S_mo_486794.word l (OMA.S_mo_486794.skew l m) t) = OMA.S_mo_486794.recordFrom [] (OMA.S_mo_486794.word l (OMA.S_mo_486794.skew l m) h)) :
    OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) ((OMA.S_mo_486794.route (OMA.S_mo_486794.skew l m) t (ci,cj) (l.length+l.sum)).getLastD (ci,cj)) = OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) ((OMA.S_mo_486794.route (OMA.S_mo_486794.skew l m) h (ci,cj) (l.length+l.sum)).getLastD (ci,cj)) ∧
    OMA.S_mo_486794.recordFrom [] (OMA.S_mo_486794.word l (OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) ((OMA.S_mo_486794.route (OMA.S_mo_486794.skew l m) t (ci,cj) (l.length+l.sum)).getLastD (ci,cj))) (OMA.S_mo_486794.shifted t (OMA.S_mo_486794.route (OMA.S_mo_486794.skew l m) t (ci,cj) (l.length+l.sum)))) =
      OMA.S_mo_486794.recordFrom [] (OMA.S_mo_486794.word l (OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) ((OMA.S_mo_486794.route (OMA.S_mo_486794.skew l m) h (ci,cj) (l.length+l.sum)).getLastD (ci,cj))) (OMA.S_mo_486794.shifted h (OMA.S_mo_486794.route (OMA.S_mo_486794.skew l m) h (ci,cj) (l.length+l.sum)))) := by
  have hc1 : cj + 1 = m[ci]?.getD 0 := by
    unfold OMA.S_mo_486794.inside at hc hce
    unfold OMA.S_mo_486794.east at hce
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc hce
    omega
  have hc2 : m[ci+1]?.getD 0 ≤ cj := by
    unfold OMA.S_mo_486794.inside at hcs
    unfold OMA.S_mo_486794.south at hcs
    simp only [decide_eq_false_iff_not] at hcs
    omega
  have hac : (OMA.S_mo_486794.skew l m) (ci,cj) = false := by
    unfold OMA.S_mo_486794.skew
    rw [hc]
    simp
  have hinit := p338_after_init (OMA.S_mo_486794.skew l m) (ci,cj) hac
  have sEt := p338_E_sorted l (OMA.S_mo_486794.skew l m) t (p338_SS_row' l m t ht)
  have sEh := p338_E_sorted l (OMA.S_mo_486794.skew l m) h (p338_SS_row' l m h hh)
  obtain ⟨Bt, bt1, bt2⟩ := p338_exists_sorted (p338_E l (OMA.S_mo_486794.skew l m) t)
  obtain ⟨Bh, bh1, bh2⟩ := p338_exists_sorted (p338_E l (OMA.S_mo_486794.skew l m) h)
  have symT := p338_sym Bt _ bt1 sEt bt2.symm
  have symH := p338_sym Bh _ bh1 sEh bh2.symm
  rw [p338_E_snd] at symT symH
  rw [p338_E_fst l (OMA.S_mo_486794.skew l m) t h, hrec] at symT
  have hK := p338_knuth_of_ins_eq _ _ (symT.trans symH.symm)
  obtain ⟨Bt', i1, gt1, gt2, gt3, gt4, gt5⟩ := p338_slide_aux l m hl hm ci cj hc1 hc2
    (l.length + l.sum) ci cj t true Bt (by omega) (p338_inv_init l m hml ci cj hc1 t ht) bt1
    (by rw [hinit]; exact bt2)
  obtain ⟨Bh', i2, gh1, gh2, gh3, gh4, gh5⟩ := p338_slide_aux l m hl hm ci cj hc1 hc2
    (l.length + l.sum) ci cj h true Bh (by omega) (p338_inv_init l m hml ci cj hc1 h hh) bh1
    (by rw [hinit]; exact bh2)
  obtain ⟨d1, d2⟩ := p338_Phi_knuth l.length m (l.length - ci) true ci _ _ hK (fun _ => by omega)
  rw [gt4, gh4] at d1 d2
  have hi : i1 = i2 := d1
  have d2' : p338_K (Bt'.map Prod.fst) (Bh'.map Prod.fst) := d2
  subst hi
  have hlast : ((OMA.S_mo_486794.route (OMA.S_mo_486794.skew l m) t (ci,cj) (l.length+l.sum)).getLastD (ci,cj)) = ((OMA.S_mo_486794.route (OMA.S_mo_486794.skew l m) h (ci,cj) (l.length+l.sum)).getLastD (ci,cj)) := gt5.trans gh5.symm
  refine ⟨by rw [hlast], ?_⟩
  have hins := p338_ins_eq_of_knuth _ _ d2'
  rw [← hlast] at gh2 gh3 ⊢
  have symT' := p338_sym Bt' _ gt1 gt3 gt2.symm
  have symH' := p338_sym Bh' _ gh1 gh3 gh2.symm
  have hv := p338_valid_rec _ gt3
  have hv' := p338_valid_rec _ gh3
  rw [p338_E_snd] at symT' symH' hv hv'
  have hfst := p338_E_fst l (OMA.S_mo_486794.afterShape (OMA.S_mo_486794.skew l m) (ci,cj) ((OMA.S_mo_486794.route (OMA.S_mo_486794.skew l m) t (ci,cj) (l.length+l.sum)).getLastD (ci,cj))) (OMA.S_mo_486794.shifted t (OMA.S_mo_486794.route (OMA.S_mo_486794.skew l m) t (ci,cj) (l.length+l.sum))) (OMA.S_mo_486794.shifted h (OMA.S_mo_486794.route (OMA.S_mo_486794.skew l m) h (ci,cj) (l.length+l.sum)))
  rw [← hfst] at symH' hv'
  refine p338_ext_inj _ _ _ ?_ ?_ hv hv' (symT'.symm.trans (hins.trans symH'))
  · rw [p338_recordFrom_length, ← p338_E_snd, List.length_map, List.length_map]
  · rw [p338_recordFrom_length, ← p338_E_snd, List.length_map, hfst, List.length_map]

end Mo486794Corrected

open OMA.S_mo_486794 Mo486794Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_486794.main := by
  intro l m hl hm hml t h c hc hce hcs ht hh hrec
  obtain ⟨ci, cj⟩ := c
  intro a r s b d
  exact p338_final l m hl hm hml t h ci cj hc hce hcs ht hh hrec
