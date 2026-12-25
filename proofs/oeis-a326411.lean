import OMAStatements.S_oeis_a326411

import Mathlib

/-!
# OEIS A326411: the three diagonal formulas T(n+4, n), T(n+5, n), T(n+6, n)

The proof follows the statement's own recursion `List.permutations' (t :: ts) = flatMap (permutations'Aux t)`:
the guests N-1, …, 2, 1 are inserted one by one into the closed sequence 0, q, 0.
1. Insertion lemma (`p344_ins`): the i-th list of `permutations'Aux t q` is q with t placed in the i-th gap,
   and a sum over the pairs of neighbours changes by −f(g) + f(g.1, t) + f(t, g.2).
2. Each gap is of one of seven types (`p344_class`); the number of gaps of each type is determined by four
   statistics of q (the number s of kept pairs and three flags), which gives a master formula (`p344_master`).
3. Five weighted counts A, B, D, BD, E satisfy a closed linear recurrence (`p344_recA`, `p344_recB`, `p344_recD`,
   `p344_recBD`, `p344_recE`) with an explicit base (`p344_base`) and vanish outside 0 ≤ s ≤ k (`p344_neg`,
   `p344_top`).
4. On the diagonals s = k − δ, δ ≤ 6, the counts are explicit polynomials, by induction.
5. The last insertion of guest 1 (`p344_recF`) and the reflection symmetry (`p344_half`, `p344_table_eq`) give
   2·table N K = A(1, N−1, K); `p344_diag4`, `p344_diag5`, `p344_diag6` reduce the three identities to
   polynomial identities.
-/

namespace OeisA326411Corrected
open OMA.S_oeis_a326411

/-- The gaps (consecutive pairs) of the sequence `a, q, z`. -/
def p344_G (a : ℕ) (q : List ℕ) (z : ℕ) : List (ℕ × ℕ) := (a :: q).zip (q ++ [z])

/-- Sum of `f` over the gaps of the closed sequence `0, q, 0`. -/
def p344_gs (f : ℕ × ℕ → ℚ) (q : List ℕ) : ℚ := ((p344_G 0 q 0).map f).sum

theorem p344_G_nil (a z : ℕ) : p344_G a [] z = [(a, z)] := rfl

theorem p344_G_cons (a y : ℕ) (ys : List ℕ) (z : ℕ) :
    p344_G a (y :: ys) z = (a, y) :: p344_G y ys z := rfl

theorem p344_G_length (a : ℕ) (q : List ℕ) (z : ℕ) : (p344_G a q z).length = q.length + 1 := by
  unfold p344_G
  rw [List.length_zip, List.length_cons, List.length_append, List.length_singleton, Nat.min_self]

/-- Insertion lemma: the `i`-th list of `permutations'Aux t q` is `q` with `t` inserted into the `i`-th gap. -/
theorem p344_ins (t z : ℕ) (q : List ℕ) : ∀ a : ℕ,
    List.Forall₂ (fun p g => ∀ f : ℕ × ℕ → ℚ,
      ((p344_G a p z).map f).sum = ((p344_G a q z).map f).sum - f g + f (g.1, t) + f (t, g.2))
      (List.permutations'Aux t q) (p344_G a q z) := by
  induction q with
  | nil =>
    intro a
    simp only [List.permutations'Aux, p344_G_nil]
    refine List.Forall₂.cons ?_ List.Forall₂.nil
    intro f
    simp only [p344_G_cons, p344_G_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  | cons y ys ih =>
    intro a
    simp only [List.permutations'Aux, p344_G_cons]
    refine List.Forall₂.cons ?_ ?_
    · intro f
      simp only [p344_G_cons, List.map_cons, List.sum_cons]
      ring
    · rw [List.forall₂_map_left_iff]
      refine List.Forall₂.imp ?_ (ih y)
      intro p g h f
      simp only [p344_G_cons, List.map_cons, List.sum_cons]
      rw [h f]; ring

theorem p344_fa2_sum {α β : Type} (R : α → β → Prop) (F : α → ℚ) (H : β → ℚ) :
    ∀ (l₁ : List α) (l₂ : List β), List.Forall₂ R l₁ l₂ →
      (∀ a b, b ∈ l₂ → R a b → F a = H b) → (l₁.map F).sum = (l₂.map H).sum := by
  intro l₁ l₂ h
  induction h with
  | nil => intro _; rfl
  | cons hab _ ih =>
    intro hh
    simp only [List.map_cons, List.sum_cons]
    rw [hh _ _ List.mem_cons_self hab, ih (fun a b hb hR => hh a b (List.mem_cons_of_mem _ hb) hR)]

theorem p344_gap_mem (q : List ℕ) (g : ℕ × ℕ) (hg : g ∈ p344_G 0 q 0) :
    (g.1 = 0 ∨ g.1 ∈ q) ∧ (g.2 = 0 ∨ g.2 ∈ q) := by
  obtain ⟨x, y⟩ := g
  have h := List.of_mem_zip hg
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
  exact ⟨h.1, h.2.symm⟩

theorem p344_gap_ne (z : ℕ) : ∀ (q : List ℕ) (a : ℕ), (a :: q).Nodup → z ∉ q → (q = [] → a ≠ z) →
    ∀ g ∈ p344_G a q z, g.1 ≠ g.2 := by
  intro q
  induction q with
  | nil =>
    intro a _ _ h g hg
    simp only [p344_G_nil, List.mem_singleton] at hg
    subst hg
    exact h rfl
  | cons y ys ih =>
    intro a hnd hz _ g hg
    rw [p344_G_cons, List.mem_cons] at hg
    rcases hg with rfl | hg
    · have h1 := (List.nodup_cons.mp hnd).1
      simp only [List.mem_cons, not_or] at h1
      exact h1.1
    · refine ih y (List.nodup_cons.mp hnd).2 (fun h => hz (List.mem_cons_of_mem _ h)) ?_ g hg
      intro _ h
      apply hz
      rw [← h]
      exact List.mem_cons_self

theorem p344_sum_fst (F : ℕ → ℚ) : ∀ (l1 l2 : List ℕ), l1.length = l2.length →
    ((List.zip l1 l2).map (fun g => F g.1)).sum = (l1.map F).sum := by
  intro l1
  induction l1 with
  | nil => intro l2 _; rfl
  | cons a l ih =>
    intro l2 h
    cases l2 with
    | nil => exact absurd h (Nat.succ_ne_zero _)
    | cons b l2 =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [ih l2 (Nat.succ.inj h)]

theorem p344_sum_snd (F : ℕ → ℚ) : ∀ (l1 l2 : List ℕ), l1.length = l2.length →
    ((List.zip l1 l2).map (fun g => F g.2)).sum = (l2.map F).sum := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 h
    cases l2 with
    | nil => rfl
    | cons b l2 => exact absurd h.symm (Nat.succ_ne_zero _)
  | cons a l ih =>
    intro l2 h
    cases l2 with
    | nil => exact absurd h (Nat.succ_ne_zero _)
    | cons b l2 =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [ih l2 (Nat.succ.inj h)]

theorem p344_sum_ind_zero (c : ℕ) : ∀ l : List ℕ, c ∉ l →
    (l.map (fun x => if x = c then (1:ℚ) else 0)).sum = 0 := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    simp only [List.mem_cons, not_or] at h
    simp only [List.map_cons, List.sum_cons]
    rw [ih h.2, if_neg (fun e => h.1 e.symm)]
    norm_num

theorem p344_sum_ind_one (c : ℕ) : ∀ l : List ℕ, l.Nodup → c ∈ l →
    (l.map (fun x => if x = c then (1:ℚ) else 0)).sum = 1 := by
  intro l
  induction l with
  | nil => intro _ h; cases h
  | cons a l ih =>
    intro hnd h
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hac : a = c
    · rw [if_pos hac, p344_sum_ind_zero c l (by rw [← hac]; exact hnd'.1)]
      norm_num
    · rw [if_neg hac, ih hnd'.2 (by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hac
        · exact h)]
      norm_num

/-- Linear combinations under a list sum. -/
theorem p344_sum_lin {α : Type} (f1 f2 f3 f4 f5 f6 : α → ℚ) (c0 c1 c2 c3 c4 c5 c6 : ℚ) :
    ∀ l : List α, (l.map (fun g => c0 + f1 g * c1 + f2 g * c2 + f3 g * c3 + f4 g * c4 + f5 g * c5
        + f6 g * c6)).sum
      = (l.length : ℚ) * c0 + (l.map f1).sum * c1 + (l.map f2).sum * c2 + (l.map f3).sum * c3
        + (l.map f4).sum * c4 + (l.map f5).sum * c5 + (l.map f6).sum * c6 := by
  intro l
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero]
    ring
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih]
    push_cast
    ring

-- Indicator functions of gaps.
def p344_U (v : ℕ) (g : ℕ × ℕ) : ℚ := (if g.1 = v + 1 then 1 else 0) + (if g.2 = v + 1 then 1 else 0)
def p344_O (N : ℕ) (g : ℕ × ℕ) : ℚ := if OMA.S_oeis_a326411.oldPair N g.1 g.2 = true then 1 else 0
def p344_Z (g : ℕ × ℕ) : ℚ := (if g.1 = 0 then 1 else 0) + (if g.2 = 0 then 1 else 0)
def p344_PB (v : ℕ) (g : ℕ × ℕ) : ℚ :=
  if (g.1 = v ∧ g.2 = v + 1) ∨ (g.1 = v + 1 ∧ g.2 = v) then 1 else 0
def p344_PD (N : ℕ) (g : ℕ × ℕ) : ℚ :=
  if (g.1 + 1 = N ∧ g.2 = 0) ∨ (g.1 = 0 ∧ g.2 + 1 = N) then 1 else 0
def p344_PE (v : ℕ) (g : ℕ × ℕ) : ℚ :=
  if (g.1 = v ∧ g.2 = 0) ∨ (g.1 = 0 ∧ g.2 = v) then 1 else 0

/-- The statistics of a list. -/
def p344_sQ (N : ℕ) (q : List ℕ) : ℚ := p344_gs (p344_O N) q
def p344_bQ (v : ℕ) (q : List ℕ) : ℚ := p344_gs (p344_PB v) q
def p344_dQ (N : ℕ) (q : List ℕ) : ℚ := p344_gs (p344_PD N) q
def p344_eQ (v : ℕ) (q : List ℕ) : ℚ := p344_gs (p344_PE v) q

def p344_valid (v N : ℕ) (g : ℕ × ℕ) : Prop :=
  (g.1 = 0 ∨ (v + 1 ≤ g.1 ∧ g.1 < N)) ∧ (g.2 = 0 ∨ (v + 1 ≤ g.2 ∧ g.2 < N)) ∧ g.1 ≠ g.2

theorem p344_old_iff (N a b : ℕ) (ha : a < N) (hb : b < N) :
    OMA.S_oeis_a326411.oldPair N a b = true ↔
      (a + 1 = b ∨ b + 1 = a ∨ (a + 1 = N ∧ b = 0) ∨ (b + 1 = N ∧ a = 0)) := by
  unfold OMA.S_oeis_a326411.oldPair
  rw [decide_eq_true_iff]
  have h1 : (a + 1) % N = if a + 1 = N then 0 else a + 1 := by
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have h2 : (b + 1) % N = if b + 1 = N then 0 else b + 1 := by
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]
  split_ifs <;> omega

theorem p344_O_eq (N x y : ℕ) (hx : x < N) (hy : y < N) :
    p344_O N (x, y) = if (x + 1 = y ∨ y + 1 = x ∨ (x + 1 = N ∧ y = 0) ∨ (y + 1 = N ∧ x = 0)) then 1 else 0 :=
  if_congr (p344_old_iff N x y hx hy) rfl rfl


theorem p344_class_0 (v N x y : ℕ) (hv1 : 1 ≤ v) (hN : v + 3 ≤ N) (hx : x = 0 ∨ (v + 1 ≤ x ∧ x < N))
    (hy : y = 0 ∨ (v + 1 ≤ y ∧ y < N)) (hxy : x ≠ y) (h : x = v+1 ∧ y = v+2) :
    (p344_U v (x, y) = 1 ∧ p344_O N (x, y) = 1 ∧ p344_Z (x, y) = 0 ∧ p344_PB (v+1) (x, y) = 1 ∧ p344_PD N (x, y) = 0 ∧ p344_PE (v+1) (x, y) = 0) := by
  have hO := p344_O_eq N x y (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [p344_U, p344_Z, p344_PB, p344_PD, p344_PE, hO]; split_ifs <;> first | omega | norm_num)

theorem p344_class_1 (v N x y : ℕ) (hv1 : 1 ≤ v) (hN : v + 3 ≤ N) (hx : x = 0 ∨ (v + 1 ≤ x ∧ x < N))
    (hy : y = 0 ∨ (v + 1 ≤ y ∧ y < N)) (hxy : x ≠ y) (h : x = v+2 ∧ y = v+1) :
    (p344_U v (x, y) = 1 ∧ p344_O N (x, y) = 1 ∧ p344_Z (x, y) = 0 ∧ p344_PB (v+1) (x, y) = 1 ∧ p344_PD N (x, y) = 0 ∧ p344_PE (v+1) (x, y) = 0) := by
  have hO := p344_O_eq N x y (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [p344_U, p344_Z, p344_PB, p344_PD, p344_PE, hO]; split_ifs <;> first | omega | norm_num)

theorem p344_class_2 (v N x y : ℕ) (hv1 : 1 ≤ v) (hN : v + 3 ≤ N) (hx : x = 0 ∨ (v + 1 ≤ x ∧ x < N))
    (hy : y = 0 ∨ (v + 1 ≤ y ∧ y < N)) (hxy : x ≠ y) (h : x = v+1 ∧ y = 0) :
    (p344_U v (x, y) = 1 ∧ p344_O N (x, y) = 0 ∧ p344_Z (x, y) = 1 ∧ p344_PB (v+1) (x, y) = 0 ∧ p344_PD N (x, y) = 0 ∧ p344_PE (v+1) (x, y) = 1) := by
  have hO := p344_O_eq N x y (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [p344_U, p344_Z, p344_PB, p344_PD, p344_PE, hO]; split_ifs <;> first | omega | norm_num)

theorem p344_class_3 (v N x y : ℕ) (hv1 : 1 ≤ v) (hN : v + 3 ≤ N) (hx : x = 0 ∨ (v + 1 ≤ x ∧ x < N))
    (hy : y = 0 ∨ (v + 1 ≤ y ∧ y < N)) (hxy : x ≠ y) (h : x = 0 ∧ y = v+1) :
    (p344_U v (x, y) = 1 ∧ p344_O N (x, y) = 0 ∧ p344_Z (x, y) = 1 ∧ p344_PB (v+1) (x, y) = 0 ∧ p344_PD N (x, y) = 0 ∧ p344_PE (v+1) (x, y) = 1) := by
  have hO := p344_O_eq N x y (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [p344_U, p344_Z, p344_PB, p344_PD, p344_PE, hO]; split_ifs <;> first | omega | norm_num)

theorem p344_class_4 (v N x y : ℕ) (hv1 : 1 ≤ v) (hN : v + 3 ≤ N) (hx : x = 0 ∨ (v + 1 ≤ x ∧ x < N))
    (hy : y = 0 ∨ (v + 1 ≤ y ∧ y < N)) (hxy : x ≠ y) (h : x = v+1 ∧ v+3 ≤ y) :
    (p344_U v (x, y) = 1 ∧ p344_O N (x, y) = 0 ∧ p344_Z (x, y) = 0 ∧ p344_PB (v+1) (x, y) = 0 ∧ p344_PD N (x, y) = 0 ∧ p344_PE (v+1) (x, y) = 0) := by
  have hO := p344_O_eq N x y (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [p344_U, p344_Z, p344_PB, p344_PD, p344_PE, hO]; split_ifs <;> first | omega | norm_num)

theorem p344_class_5 (v N x y : ℕ) (hv1 : 1 ≤ v) (hN : v + 3 ≤ N) (hx : x = 0 ∨ (v + 1 ≤ x ∧ x < N))
    (hy : y = 0 ∨ (v + 1 ≤ y ∧ y < N)) (hxy : x ≠ y) (h : y = v+1 ∧ v+3 ≤ x) :
    (p344_U v (x, y) = 1 ∧ p344_O N (x, y) = 0 ∧ p344_Z (x, y) = 0 ∧ p344_PB (v+1) (x, y) = 0 ∧ p344_PD N (x, y) = 0 ∧ p344_PE (v+1) (x, y) = 0) := by
  have hO := p344_O_eq N x y (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [p344_U, p344_Z, p344_PB, p344_PD, p344_PE, hO]; split_ifs <;> first | omega | norm_num)

theorem p344_class_6 (v N x y : ℕ) (hv1 : 1 ≤ v) (hN : v + 3 ≤ N) (hx : x = 0 ∨ (v + 1 ≤ x ∧ x < N))
    (hy : y = 0 ∨ (v + 1 ≤ y ∧ y < N)) (hxy : x ≠ y) (h : x+1 = N ∧ y = 0) :
    (p344_U v (x, y) = 0 ∧ p344_O N (x, y) = 1 ∧ p344_Z (x, y) = 1 ∧ p344_PB (v+1) (x, y) = 0 ∧ p344_PD N (x, y) = 1 ∧ p344_PE (v+1) (x, y) = 0) := by
  have hO := p344_O_eq N x y (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [p344_U, p344_Z, p344_PB, p344_PD, p344_PE, hO]; split_ifs <;> first | omega | norm_num)

theorem p344_class_7 (v N x y : ℕ) (hv1 : 1 ≤ v) (hN : v + 3 ≤ N) (hx : x = 0 ∨ (v + 1 ≤ x ∧ x < N))
    (hy : y = 0 ∨ (v + 1 ≤ y ∧ y < N)) (hxy : x ≠ y) (h : x = 0 ∧ y+1 = N) :
    (p344_U v (x, y) = 0 ∧ p344_O N (x, y) = 1 ∧ p344_Z (x, y) = 1 ∧ p344_PB (v+1) (x, y) = 0 ∧ p344_PD N (x, y) = 1 ∧ p344_PE (v+1) (x, y) = 0) := by
  have hO := p344_O_eq N x y (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [p344_U, p344_Z, p344_PB, p344_PD, p344_PE, hO]; split_ifs <;> first | omega | norm_num)

theorem p344_class_8 (v N x y : ℕ) (hv1 : 1 ≤ v) (hN : v + 3 ≤ N) (hx : x = 0 ∨ (v + 1 ≤ x ∧ x < N))
    (hy : y = 0 ∨ (v + 1 ≤ y ∧ y < N)) (hxy : x ≠ y) (h : x = 0 ∧ v+2 ≤ y ∧ y+1 < N) :
    (p344_U v (x, y) = 0 ∧ p344_O N (x, y) = 0 ∧ p344_Z (x, y) = 1 ∧ p344_PB (v+1) (x, y) = 0 ∧ p344_PD N (x, y) = 0 ∧ p344_PE (v+1) (x, y) = 0) := by
  have hO := p344_O_eq N x y (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [p344_U, p344_Z, p344_PB, p344_PD, p344_PE, hO]; split_ifs <;> first | omega | norm_num)

theorem p344_class_9 (v N x y : ℕ) (hv1 : 1 ≤ v) (hN : v + 3 ≤ N) (hx : x = 0 ∨ (v + 1 ≤ x ∧ x < N))
    (hy : y = 0 ∨ (v + 1 ≤ y ∧ y < N)) (hxy : x ≠ y) (h : y = 0 ∧ v+2 ≤ x ∧ x+1 < N) :
    (p344_U v (x, y) = 0 ∧ p344_O N (x, y) = 0 ∧ p344_Z (x, y) = 1 ∧ p344_PB (v+1) (x, y) = 0 ∧ p344_PD N (x, y) = 0 ∧ p344_PE (v+1) (x, y) = 0) := by
  have hO := p344_O_eq N x y (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [p344_U, p344_Z, p344_PB, p344_PD, p344_PE, hO]; split_ifs <;> first | omega | norm_num)

theorem p344_class_10 (v N x y : ℕ) (hv1 : 1 ≤ v) (hN : v + 3 ≤ N) (hx : x = 0 ∨ (v + 1 ≤ x ∧ x < N))
    (hy : y = 0 ∨ (v + 1 ≤ y ∧ y < N)) (hxy : x ≠ y) (h : v+2 ≤ x ∧ v+2 ≤ y ∧ (x+1 = y ∨ y+1 = x)) :
    (p344_U v (x, y) = 0 ∧ p344_O N (x, y) = 1 ∧ p344_Z (x, y) = 0 ∧ p344_PB (v+1) (x, y) = 0 ∧ p344_PD N (x, y) = 0 ∧ p344_PE (v+1) (x, y) = 0) := by
  have hO := p344_O_eq N x y (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [p344_U, p344_Z, p344_PB, p344_PD, p344_PE, hO]; split_ifs <;> first | omega | norm_num)

theorem p344_class_11 (v N x y : ℕ) (hv1 : 1 ≤ v) (hN : v + 3 ≤ N) (hx : x = 0 ∨ (v + 1 ≤ x ∧ x < N))
    (hy : y = 0 ∨ (v + 1 ≤ y ∧ y < N)) (hxy : x ≠ y) (h : v+2 ≤ x ∧ v+2 ≤ y ∧ x+1 ≠ y ∧ y+1 ≠ x) :
    (p344_U v (x, y) = 0 ∧ p344_O N (x, y) = 0 ∧ p344_Z (x, y) = 0 ∧ p344_PB (v+1) (x, y) = 0 ∧ p344_PD N (x, y) = 0 ∧ p344_PE (v+1) (x, y) = 0) := by
  have hO := p344_O_eq N x y (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [p344_U, p344_Z, p344_PB, p344_PD, p344_PE, hO]; split_ifs <;> first | omega | norm_num)

/-- Classification of a valid gap into the seven types. -/
theorem p344_class (v N : ℕ) (hv1 : 1 ≤ v) (hN : v + 3 ≤ N) (g : ℕ × ℕ) (hg : p344_valid v N g) :
    (p344_U v g = 1 ∧ p344_O N g = 1 ∧ p344_Z g = 0 ∧ p344_PB (v+1) g = 1 ∧ p344_PD N g = 0 ∧ p344_PE (v+1) g = 0) ∨
    (p344_U v g = 1 ∧ p344_O N g = 0 ∧ p344_Z g = 1 ∧ p344_PB (v+1) g = 0 ∧ p344_PD N g = 0 ∧ p344_PE (v+1) g = 1) ∨
    (p344_U v g = 1 ∧ p344_O N g = 0 ∧ p344_Z g = 0 ∧ p344_PB (v+1) g = 0 ∧ p344_PD N g = 0 ∧ p344_PE (v+1) g = 0) ∨
    (p344_U v g = 0 ∧ p344_O N g = 1 ∧ p344_Z g = 1 ∧ p344_PB (v+1) g = 0 ∧ p344_PD N g = 1 ∧ p344_PE (v+1) g = 0) ∨
    (p344_U v g = 0 ∧ p344_O N g = 0 ∧ p344_Z g = 1 ∧ p344_PB (v+1) g = 0 ∧ p344_PD N g = 0 ∧ p344_PE (v+1) g = 0) ∨
    (p344_U v g = 0 ∧ p344_O N g = 1 ∧ p344_Z g = 0 ∧ p344_PB (v+1) g = 0 ∧ p344_PD N g = 0 ∧ p344_PE (v+1) g = 0) ∨
    (p344_U v g = 0 ∧ p344_O N g = 0 ∧ p344_Z g = 0 ∧ p344_PB (v+1) g = 0 ∧ p344_PD N g = 0 ∧ p344_PE (v+1) g = 0) := by
  obtain ⟨x, y⟩ := g
  obtain ⟨hx, hy, hxy⟩ := hg
  simp only at hx hy hxy
  have hx' := hx
  have hy' := hy
  rcases hx' with hx0 | hx1 <;> rcases hy' with hy0 | hy1
  · exact absurd (hx0.trans hy0.symm) hxy
  · by_cases h1 : y = v + 1
    · exact Or.inr (Or.inl (p344_class_3 v N x y hv1 hN hx hy hxy (by omega)))
    · by_cases h2 : y + 1 = N
      · exact Or.inr (Or.inr (Or.inr (Or.inl (p344_class_7 v N x y hv1 hN hx hy hxy (by omega)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (p344_class_8 v N x y hv1 hN hx hy hxy (by omega))))))
  · by_cases h1 : x = v + 1
    · exact Or.inr (Or.inl (p344_class_2 v N x y hv1 hN hx hy hxy (by omega)))
    · by_cases h2 : x + 1 = N
      · exact Or.inr (Or.inr (Or.inr (Or.inl (p344_class_6 v N x y hv1 hN hx hy hxy (by omega)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (p344_class_9 v N x y hv1 hN hx hy hxy (by omega))))))
  · by_cases h1 : x = v + 1
    · by_cases h2 : y = v + 2
      · exact Or.inl (p344_class_0 v N x y hv1 hN hx hy hxy (by omega))
      · exact Or.inr (Or.inr (Or.inl (p344_class_4 v N x y hv1 hN hx hy hxy (by omega))))
    · by_cases h3 : y = v + 1
      · by_cases h4 : x = v + 2
        · exact Or.inl (p344_class_1 v N x y hv1 hN hx hy hxy (by omega))
        · exact Or.inr (Or.inr (Or.inl (p344_class_5 v N x y hv1 hN hx hy hxy (by omega))))
      · by_cases h5 : x + 1 = y ∨ y + 1 = x
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (p344_class_10 v N x y hv1 hN hx hy hxy (by omega)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (p344_class_11 v N x y hv1 hN hx hy hxy (by omega)))))))

/-- The master expression: sum over the gaps of a function of the six indicators. -/
def p344_M (Ψ : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ) (k s b d e : ℚ) : ℚ :=
  (k + 1) * Ψ 0 0 0 0 0 0 + b * (Ψ 1 1 0 1 0 0 - Ψ 1 0 0 0 0 0 - Ψ 0 1 0 0 0 0 + Ψ 0 0 0 0 0 0)
    + e * (Ψ 1 0 1 0 0 1 - Ψ 1 0 0 0 0 0 - Ψ 0 0 1 0 0 0 + Ψ 0 0 0 0 0 0)
    + d * (Ψ 0 1 1 0 1 0 - Ψ 0 1 0 0 0 0 - Ψ 0 0 1 0 0 0 + Ψ 0 0 0 0 0 0)
    + 2 * (Ψ 1 0 0 0 0 0 - Ψ 0 0 0 0 0 0) + s * (Ψ 0 1 0 0 0 0 - Ψ 0 0 0 0 0 0)
    + 2 * (Ψ 0 0 1 0 0 0 - Ψ 0 0 0 0 0 0)

theorem p344_master_pt (v N : ℕ) (hv1 : 1 ≤ v) (hN : v + 3 ≤ N) (Ψ : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ) (g : ℕ × ℕ)
    (hg : p344_valid v N g) :
    Ψ (p344_U v g) (p344_O N g) (p344_Z g) (p344_PB (v+1) g) (p344_PD N g) (p344_PE (v+1) g) =
      Ψ 0 0 0 0 0 0
      + p344_PB (v+1) g * (Ψ 1 1 0 1 0 0 - Ψ 1 0 0 0 0 0 - Ψ 0 1 0 0 0 0 + Ψ 0 0 0 0 0 0)
      + p344_PE (v+1) g * (Ψ 1 0 1 0 0 1 - Ψ 1 0 0 0 0 0 - Ψ 0 0 1 0 0 0 + Ψ 0 0 0 0 0 0)
      + p344_PD N g * (Ψ 0 1 1 0 1 0 - Ψ 0 1 0 0 0 0 - Ψ 0 0 1 0 0 0 + Ψ 0 0 0 0 0 0)
      + p344_U v g * (Ψ 1 0 0 0 0 0 - Ψ 0 0 0 0 0 0)
      + p344_O N g * (Ψ 0 1 0 0 0 0 - Ψ 0 0 0 0 0 0)
      + p344_Z g * (Ψ 0 0 1 0 0 0 - Ψ 0 0 0 0 0 0) := by
  rcases p344_class v N hv1 hN g hg with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ |
    ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ |
    ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  all_goals (rw [h1, h2, h3, h4, h5, h6]; ring)

/-- Facts about a permutation of `[v+1, ..., v+k]`. -/
theorem p344_qfacts (v k : ℕ) (q : List ℕ) (hq : q ∈ List.permutations' (List.range' (v+1) k)) :
    q.length = k ∧ q.Nodup ∧ ∀ x ∈ q, v + 1 ≤ x ∧ x < v + 1 + k := by
  have hp : q.Perm (List.range' (v+1) k) := List.mem_permutations'.mp hq
  refine ⟨?_, ?_, ?_⟩
  · rw [hp.length_eq, List.length_range']
  · exact hp.nodup_iff.mpr List.nodup_range'
  · intro x hx
    exact List.mem_range'_1.mp (hp.mem_iff.mp hx)

theorem p344_valid_of_mem (v k N : ℕ) (hN : v + 1 + k = N) (hk : 1 ≤ k) (q : List ℕ)
    (hq : q ∈ List.permutations' (List.range' (v+1) k)) (g : ℕ × ℕ) (hg : g ∈ p344_G 0 q 0) :
    p344_valid v N g := by
  obtain ⟨hl, hnd, hm⟩ := p344_qfacts v k q hq
  have h0 : (0 : ℕ) ∉ q := fun h => by have := hm 0 h; omega
  have hmem := p344_gap_mem q g hg
  refine ⟨?_, ?_, ?_⟩
  · rcases hmem.1 with h | h
    · exact Or.inl h
    · have := hm _ h; exact Or.inr (by omega)
  · rcases hmem.2 with h | h
    · exact Or.inl h
    · have := hm _ h; exact Or.inr (by omega)
  · refine p344_gap_ne 0 q 0 (List.nodup_cons.mpr ⟨h0, hnd⟩) h0 ?_ g hg
    intro hnil
    rw [hnil, List.length_nil] at hl
    omega

/-- Sums of the basic indicators over the gaps. -/
theorem p344_sum_U (v k : ℕ) (hk : 1 ≤ k) (q : List ℕ)
    (hq : q ∈ List.permutations' (List.range' (v+1) k)) :
    ((p344_G 0 q 0).map (p344_U v)).sum = 2 := by
  obtain ⟨hl, hnd, hm⟩ := p344_qfacts v k q hq
  have hv : v + 1 ∈ q := by
    have hp : q.Perm (List.range' (v+1) k) := List.mem_permutations'.mp hq
    exact hp.mem_iff.mpr (List.mem_range'_1.mpr (by omega))
  have h0 : (0 : ℕ) ∉ q := fun h => by have := hm 0 h; omega
  have hlen : (0 :: q).length = (q ++ [0]).length := by
    rw [List.length_cons, List.length_append, List.length_singleton]
  have e1 := p344_sum_fst (fun x => if x = v + 1 then (1:ℚ) else 0) (0 :: q) (q ++ [0]) hlen
  have e2 := p344_sum_snd (fun x => if x = v + 1 then (1:ℚ) else 0) (0 :: q) (q ++ [0]) hlen
  have e3 := p344_sum_ind_one (v+1) (0 :: q) (List.nodup_cons.mpr ⟨h0, hnd⟩) (List.mem_cons_of_mem _ hv)
  have e4 := p344_sum_ind_one (v+1) (q ++ [0])
    (List.nodup_append.mpr ⟨hnd, List.nodup_singleton 0, by
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      rw [hb]; intro h; rw [h] at ha; exact h0 ha⟩) (List.mem_append_left _ hv)
  have key : ((p344_G 0 q 0).map (p344_U v)).sum =
      ((List.zip (0 :: q) (q ++ [0])).map (fun g => (fun x => if x = v + 1 then (1:ℚ) else 0) g.1)).sum
      + ((List.zip (0 :: q) (q ++ [0])).map (fun g => (fun x => if x = v + 1 then (1:ℚ) else 0) g.2)).sum := by
    unfold p344_G
    generalize List.zip (0 :: q) (q ++ [0]) = L
    induction L with
    | nil => simp only [List.map_nil, List.sum_nil, add_zero]
    | cons a L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      simp only [p344_U]
      ring
  rw [key, e1, e2, e3, e4]
  norm_num

theorem p344_sum_Z (v k : ℕ) (q : List ℕ)
    (hq : q ∈ List.permutations' (List.range' (v+1) k)) :
    ((p344_G 0 q 0).map p344_Z).sum = 2 := by
  obtain ⟨hl, hnd, hm⟩ := p344_qfacts v k q hq
  have h0 : (0 : ℕ) ∉ q := fun h => by have := hm 0 h; omega
  have hlen : (0 :: q).length = (q ++ [0]).length := by
    rw [List.length_cons, List.length_append, List.length_singleton]
  have e1 := p344_sum_fst (fun x => if x = 0 then (1:ℚ) else 0) (0 :: q) (q ++ [0]) hlen
  have e2 := p344_sum_snd (fun x => if x = 0 then (1:ℚ) else 0) (0 :: q) (q ++ [0]) hlen
  have e3 := p344_sum_ind_one 0 (0 :: q) (List.nodup_cons.mpr ⟨h0, hnd⟩) List.mem_cons_self
  have e4 := p344_sum_ind_one 0 (q ++ [0])
    (List.nodup_append.mpr ⟨hnd, List.nodup_singleton 0, by
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      rw [hb]; intro h; rw [h] at ha; exact h0 ha⟩) (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have key : ((p344_G 0 q 0).map p344_Z).sum =
      ((List.zip (0 :: q) (q ++ [0])).map (fun g => (fun x => if x = 0 then (1:ℚ) else 0) g.1)).sum
      + ((List.zip (0 :: q) (q ++ [0])).map (fun g => (fun x => if x = 0 then (1:ℚ) else 0) g.2)).sum := by
    unfold p344_G
    generalize List.zip (0 :: q) (q ++ [0]) = L
    induction L with
    | nil => simp only [List.map_nil, List.sum_nil, add_zero]
    | cons a L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      simp only [p344_Z]
      ring
  rw [key, e1, e2, e3, e4]
  norm_num

/-- Master formula: the sum over the gaps of any function of the six indicators. -/
theorem p344_master (v k N : ℕ) (hv1 : 1 ≤ v) (hN : v + 1 + k = N) (hk : 2 ≤ k) (q : List ℕ)
    (hq : q ∈ List.permutations' (List.range' (v+1) k)) (Ψ : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ) :
    ((p344_G 0 q 0).map (fun g => Ψ (p344_U v g) (p344_O N g) (p344_Z g) (p344_PB (v+1) g)
        (p344_PD N g) (p344_PE (v+1) g))).sum
      = p344_M Ψ k (p344_sQ N q) (p344_bQ (v+1) q) (p344_dQ N q) (p344_eQ (v+1) q) := by
  have hpt : ∀ g ∈ p344_G 0 q 0,
      Ψ (p344_U v g) (p344_O N g) (p344_Z g) (p344_PB (v+1) g) (p344_PD N g) (p344_PE (v+1) g) =
      Ψ 0 0 0 0 0 0
      + p344_PB (v+1) g * (Ψ 1 1 0 1 0 0 - Ψ 1 0 0 0 0 0 - Ψ 0 1 0 0 0 0 + Ψ 0 0 0 0 0 0)
      + p344_PE (v+1) g * (Ψ 1 0 1 0 0 1 - Ψ 1 0 0 0 0 0 - Ψ 0 0 1 0 0 0 + Ψ 0 0 0 0 0 0)
      + p344_PD N g * (Ψ 0 1 1 0 1 0 - Ψ 0 1 0 0 0 0 - Ψ 0 0 1 0 0 0 + Ψ 0 0 0 0 0 0)
      + p344_U v g * (Ψ 1 0 0 0 0 0 - Ψ 0 0 0 0 0 0)
      + p344_O N g * (Ψ 0 1 0 0 0 0 - Ψ 0 0 0 0 0 0)
      + p344_Z g * (Ψ 0 0 1 0 0 0 - Ψ 0 0 0 0 0 0) :=
    fun g hg => p344_master_pt v N hv1 (by omega) Ψ g (p344_valid_of_mem v k N hN (by omega) q hq g hg)
  rw [List.map_congr_left hpt, p344_sum_lin, p344_sum_U v k (by omega) q hq, p344_sum_Z v k q hq,
    p344_G_length, (p344_qfacts v k q hq).1]
  simp only [p344_M, p344_sQ, p344_bQ, p344_dQ, p344_eQ, p344_gs]
  push_cast
  ring

theorem p344_O_left (N v x : ℕ) (hv : 2 ≤ v) (hN : v + 2 ≤ N) (hx : x = 0 ∨ (v + 1 ≤ x ∧ x < N)) :
    p344_O N (x, v) = if x = v + 1 then 1 else 0 := by
  rw [p344_O_eq N x v (by omega) (by omega)]
  exact if_congr (by constructor <;> intro h <;> omega) rfl rfl

theorem p344_O_right (N v y : ℕ) (hv : 2 ≤ v) (hN : v + 2 ≤ N) (hy : y = 0 ∨ (v + 1 ≤ y ∧ y < N)) :
    p344_O N (v, y) = if y = v + 1 then 1 else 0 := by
  rw [p344_O_eq N v y (by omega) (by omega)]
  exact if_congr (by constructor <;> intro h <;> omega) rfl rfl

/-- The statistics of the list obtained by inserting `v` into the gap `g` of `q` (regular step). -/
theorem p344_newstats (N v k : ℕ) (hv : 2 ≤ v) (hN : v + 1 + k = N) (hk : 2 ≤ k) (q : List ℕ)
    (hq : q ∈ List.permutations' (List.range' (v+1) k)) (p : List ℕ) (g : ℕ × ℕ)
    (hg : g ∈ p344_G 0 q 0)
    (hR : ∀ f : ℕ × ℕ → ℚ, ((p344_G 0 p 0).map f).sum
      = ((p344_G 0 q 0).map f).sum - f g + f (g.1, v) + f (v, g.2)) :
    p344_sQ N p = p344_sQ N q - p344_O N g + p344_U v g ∧ p344_bQ v p = p344_U v g ∧
    p344_dQ N p = p344_dQ N q - p344_PD N g ∧ p344_eQ v p = p344_Z g := by
  have hval := p344_valid_of_mem v k N hN (by omega) q hq
  obtain ⟨hx, hy, hxy⟩ := hval g hg
  have hb0 : ((p344_G 0 q 0).map (p344_PB v)).sum = 0 := by
    apply List.sum_eq_zero
    intro r hr
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hr
    obtain ⟨hx', hy', _⟩ := hval g' hg'
    simp only [p344_PB]
    split_ifs <;> first | omega | rfl
  have he0 : ((p344_G 0 q 0).map (p344_PE v)).sum = 0 := by
    apply List.sum_eq_zero
    intro r hr
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hr
    obtain ⟨hx', hy', _⟩ := hval g' hg'
    simp only [p344_PE]
    split_ifs <;> first | omega | rfl
  have hb1 : p344_PB v g = 0 := by
    simp only [p344_PB]
    split_ifs <;> first | omega | rfl
  have he1 : p344_PE v g = 0 := by
    simp only [p344_PE]
    split_ifs <;> first | omega | rfl
  have hb2 : p344_PB v (g.1, v) + p344_PB v (v, g.2) = p344_U v g := by
    unfold p344_PB p344_U
    dsimp only
    split_ifs <;> first | omega | norm_num
  have he2 : p344_PE v (g.1, v) + p344_PE v (v, g.2) = p344_Z g := by
    unfold p344_PE p344_Z
    dsimp only
    split_ifs <;> first | omega | norm_num
  have hd1 : p344_PD N (g.1, v) = 0 := by
    simp only [p344_PD]
    split_ifs <;> first | omega | rfl
  have hd2 : p344_PD N (v, g.2) = 0 := by
    simp only [p344_PD]
    split_ifs <;> first | omega | rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [p344_sQ, p344_gs]
    rw [hR, p344_O_left N v g.1 hv (by omega) hx, p344_O_right N v g.2 hv (by omega) hy]
    simp only [p344_U]
    ring
  · simp only [p344_bQ, p344_gs]
    rw [hR, hb0, hb1, ← hb2]
    ring
  · simp only [p344_dQ, p344_gs]
    rw [hR, hd1, hd2]
    ring
  · simp only [p344_eQ, p344_gs]
    rw [hR, he0, he1, ← he2]
    ring

/-- Sum over all insertions of `v` into `q` (regular step). -/
theorem p344_perq (N v k : ℕ) (hv : 2 ≤ v) (hN : v + 1 + k = N) (hk : 2 ≤ k) (q : List ℕ)
    (hq : q ∈ List.permutations' (List.range' (v+1) k)) (H : ℚ → ℚ → ℚ → ℚ → ℚ) :
    ((List.permutations'Aux v q).map
        (fun p => H (p344_sQ N p) (p344_bQ v p) (p344_dQ N p) (p344_eQ v p))).sum
      = p344_M (fun u o w _ pd _ => H (p344_sQ N q - o + u) u (p344_dQ N q - pd) w) (k : ℚ)
          (p344_sQ N q) (p344_bQ (v+1) q) (p344_dQ N q) (p344_eQ (v+1) q) := by
  rw [← p344_master v k N (by omega) hN hk q hq]
  refine p344_fa2_sum _ _ _ _ _ (p344_ins v 0 q 0) ?_
  intro p g hg hR
  obtain ⟨h1, h2, h3, h4⟩ := p344_newstats N v k hv hN hk q hq p g hg hR
  simp only [h1, h2, h3, h4]

/-- Weighted count of the permutations of `[v, ..., v+k-1]` with `s` old pairs. -/
def p344_W (N v k : ℕ) (f : List ℕ → ℚ) (s : ℚ) : ℚ :=
  ((List.permutations' (List.range' v k)).map (fun q => if p344_sQ N q = s then f q else 0)).sum

def p344_A (N v k : ℕ) (s : ℚ) : ℚ := p344_W N v k (fun _ => 1) s
def p344_B (N v k : ℕ) (s : ℚ) : ℚ := p344_W N v k (p344_bQ v) s
def p344_D (N v k : ℕ) (s : ℚ) : ℚ := p344_W N v k (p344_dQ N) s
def p344_BD (N v k : ℕ) (s : ℚ) : ℚ := p344_W N v k (fun q => p344_bQ v q * p344_dQ N q) s
def p344_E (N v k : ℕ) (s : ℚ) : ℚ := p344_W N v k (p344_eQ v) s

theorem p344_sum_flatMap {α β : Type} (g : α → List β) (F : β → ℚ) : ∀ L : List α,
    ((L.flatMap g).map F).sum = (L.map (fun q => ((g q).map F).sum)).sum := by
  intro L
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

theorem p344_step_sum (N v k : ℕ) (f : List ℕ → ℚ) (s' : ℚ) :
    p344_W N v (k+1) f s' = ((List.permutations' (List.range' (v+1) k)).map
      (fun q => ((List.permutations'Aux v q).map
        (fun p => if p344_sQ N p = s' then f p else 0)).sum)).sum := by
  unfold p344_W
  rw [List.range'_succ]
  exact p344_sum_flatMap _ _ _

/-- The master expression for a weight of the form `[new s = s'] * w`. -/
theorem p344_alg (w : ℚ → ℚ → ℚ → ℚ) (k s b d e s' : ℚ) :
    p344_M (fun u o z _ pd _ => if s - o + u = s' then w u (d - pd) z else 0) k s b d e
    = (if s = s' then (k+1) * w 0 d 0 + b * (w 1 d 0 + w 0 d 0) + e * (- w 0 d 1 + w 0 d 0)
          + d * (- w 0 d 1 + w 0 d 0) - 2 * w 0 d 0 - s * w 0 d 0 + 2 * (w 0 d 1 - w 0 d 0) else 0)
      + (if s = s' - 1 then b * (- w 1 d 0) + e * (w 1 d 1 - w 1 d 0) + 2 * w 1 d 0 else 0)
      + (if s = s' + 1 then b * (- w 0 d 0) + d * (w 0 (d-1) 1 - w 0 d 0) + s * w 0 d 0 else 0) := by
  simp only [p344_M, sub_zero, add_zero, sub_add_cancel]
  by_cases h0 : s = s'
  · have h1 : ¬ (s + 1 = s') := by intro h; linarith
    have h2 : ¬ (s - 1 = s') := by intro h; linarith
    have h3 : ¬ (s = s' - 1) := by intro h; linarith
    have h4 : ¬ (s = s' + 1) := by intro h; linarith
    simp only [if_pos h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
    ring
  · by_cases h1 : s + 1 = s'
    · have h2 : ¬ (s - 1 = s') := by intro h; linarith
      have h3 : s = s' - 1 := by linarith
      have h4 : ¬ (s = s' + 1) := by intro h; linarith
      simp only [if_neg h0, if_pos h1, if_neg h2, if_pos h3, if_neg h4]
      ring
    · by_cases h2 : s - 1 = s'
      · have h3 : ¬ (s = s' - 1) := by intro h; exact h1 (by linarith)
        have h4 : s = s' + 1 := by linarith
        simp only [if_neg h0, if_neg h1, if_pos h2, if_neg h3, if_pos h4]
        ring
      · have h3 : ¬ (s = s' - 1) := by intro h; exact h1 (by linarith)
        have h4 : ¬ (s = s' + 1) := by intro h; exact h2 (by linarith)
        simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
        ring

theorem p344_algA (k s b d e s' : ℚ) :
    p344_M (fun u o z _ pd _ => if s - o + u = s' then (1:ℚ) else 0) k s b d e
    = 2 * (if s = s' - 1 then (1:ℚ) else 0) - (if s = s' - 1 then b else 0) + ((k:ℚ) - 1 - s') * (if s = s' then (1:ℚ) else 0) + 2 * (if s = s' then b else 0) + (s' + 1) * (if s = s' + 1 then (1:ℚ) else 0) - (if s = s' + 1 then b else 0) := by
  refine (p344_alg (fun _ _ _ => (1:ℚ)) k s b d e s').trans ?_
  split_ifs with h0 h1 h2 <;> first | (exfalso; linarith) | (subst_vars; ring)

theorem p344_recA (N v k : ℕ) (hv : 2 ≤ v) (hN : v + 1 + k = N) (hk : 2 ≤ k) (s' : ℚ) :
    p344_A N v (k+1) s' = 2 * p344_A N (v+1) k (s' - 1) - p344_B N (v+1) k (s' - 1) + ((k:ℚ) - 1 - s') * p344_A N (v+1) k (s') + 2 * p344_B N (v+1) k (s') + (s' + 1) * p344_A N (v+1) k (s' + 1) - p344_B N (v+1) k (s' + 1) := by
  simp only [p344_A, p344_B, p344_D, p344_BD, p344_E]
  rw [p344_step_sum]
  have hpt : ∀ q ∈ List.permutations' (List.range' (v+1) k),
      ((List.permutations'Aux v q).map (fun p => if p344_sQ N p = s' then (fun _ => (1:ℚ)) p else 0)).sum
      = 2 * (if p344_sQ N q = s' - 1 then (1:ℚ) else 0) - (if p344_sQ N q = s' - 1 then p344_bQ (v+1) q else 0) + ((k:ℚ) - 1 - s') * (if p344_sQ N q = s' then (1:ℚ) else 0) + 2 * (if p344_sQ N q = s' then p344_bQ (v+1) q else 0) + (s' + 1) * (if p344_sQ N q = s' + 1 then (1:ℚ) else 0) - (if p344_sQ N q = s' + 1 then p344_bQ (v+1) q else 0) := by
    intro q hq
    exact (p344_perq N v k hv hN hk q hq (fun σ _ _ _ => if σ = s' then (1:ℚ) else 0)).trans (p344_algA _ _ _ _ _ _)
  rw [List.map_congr_left hpt]
  simp only [p344_W]
  generalize List.permutations' (List.range' (v+1) k) = L
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    ring
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

theorem p344_algB (k s b d e s' : ℚ) :
    p344_M (fun u o z _ pd _ => if s - o + u = s' then u else 0) k s b d e
    = (if s = s' then b else 0) + 2 * (if s = s' - 1 then (1:ℚ) else 0) - (if s = s' - 1 then b else 0) := by
  refine (p344_alg (fun β _ _ => β) k s b d e s').trans ?_
  split_ifs with h0 h1 h2 <;> first | (exfalso; linarith) | (subst_vars; ring)

theorem p344_recB (N v k : ℕ) (hv : 2 ≤ v) (hN : v + 1 + k = N) (hk : 2 ≤ k) (s' : ℚ) :
    p344_B N v (k+1) s' = p344_B N (v+1) k (s') + 2 * p344_A N (v+1) k (s' - 1) - p344_B N (v+1) k (s' - 1) := by
  simp only [p344_A, p344_B, p344_D, p344_BD, p344_E]
  rw [p344_step_sum]
  have hpt : ∀ q ∈ List.permutations' (List.range' (v+1) k),
      ((List.permutations'Aux v q).map (fun p => if p344_sQ N p = s' then (p344_bQ v) p else 0)).sum
      = (if p344_sQ N q = s' then p344_bQ (v+1) q else 0) + 2 * (if p344_sQ N q = s' - 1 then (1:ℚ) else 0) - (if p344_sQ N q = s' - 1 then p344_bQ (v+1) q else 0) := by
    intro q hq
    exact (p344_perq N v k hv hN hk q hq (fun σ β _ _ => if σ = s' then β else 0)).trans (p344_algB _ _ _ _ _ _)
  rw [List.map_congr_left hpt]
  simp only [p344_W]
  generalize List.permutations' (List.range' (v+1) k) = L
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    ring
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

theorem p344_algD (k s b d e s' : ℚ) :
    p344_M (fun u o z _ pd _ => if s - o + u = s' then d - pd else 0) k s b d e
    = 2 * (if s = s' - 1 then d else 0) - (if s = s' - 1 then b * d else 0) + ((k:ℚ) - 1 - s') * (if s = s' then d else 0) + 2 * (if s = s' then b * d else 0) + s' * (if s = s' + 1 then d else 0) - (if s = s' + 1 then b * d else 0) := by
  refine (p344_alg (fun _ δ _ => δ) k s b d e s').trans ?_
  split_ifs with h0 h1 h2 <;> first | (exfalso; linarith) | (subst_vars; ring)

theorem p344_recD (N v k : ℕ) (hv : 2 ≤ v) (hN : v + 1 + k = N) (hk : 2 ≤ k) (s' : ℚ) :
    p344_D N v (k+1) s' = 2 * p344_D N (v+1) k (s' - 1) - p344_BD N (v+1) k (s' - 1) + ((k:ℚ) - 1 - s') * p344_D N (v+1) k (s') + 2 * p344_BD N (v+1) k (s') + s' * p344_D N (v+1) k (s' + 1) - p344_BD N (v+1) k (s' + 1) := by
  simp only [p344_A, p344_B, p344_D, p344_BD, p344_E]
  rw [p344_step_sum]
  have hpt : ∀ q ∈ List.permutations' (List.range' (v+1) k),
      ((List.permutations'Aux v q).map (fun p => if p344_sQ N p = s' then (p344_dQ N) p else 0)).sum
      = 2 * (if p344_sQ N q = s' - 1 then p344_dQ N q else 0) - (if p344_sQ N q = s' - 1 then p344_bQ (v+1) q * p344_dQ N q else 0) + ((k:ℚ) - 1 - s') * (if p344_sQ N q = s' then p344_dQ N q else 0) + 2 * (if p344_sQ N q = s' then p344_bQ (v+1) q * p344_dQ N q else 0) + s' * (if p344_sQ N q = s' + 1 then p344_dQ N q else 0) - (if p344_sQ N q = s' + 1 then p344_bQ (v+1) q * p344_dQ N q else 0) := by
    intro q hq
    exact (p344_perq N v k hv hN hk q hq (fun σ _ δ _ => if σ = s' then δ else 0)).trans (p344_algD _ _ _ _ _ _)
  rw [List.map_congr_left hpt]
  simp only [p344_W]
  generalize List.permutations' (List.range' (v+1) k) = L
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    ring
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

theorem p344_algBD (k s b d e s' : ℚ) :
    p344_M (fun u o z _ pd _ => if s - o + u = s' then u * (d - pd) else 0) k s b d e
    = (if s = s' then b * d else 0) + 2 * (if s = s' - 1 then d else 0) - (if s = s' - 1 then b * d else 0) := by
  refine (p344_alg (fun β δ _ => β * δ) k s b d e s').trans ?_
  split_ifs with h0 h1 h2 <;> first | (exfalso; linarith) | (subst_vars; ring)

theorem p344_recBD (N v k : ℕ) (hv : 2 ≤ v) (hN : v + 1 + k = N) (hk : 2 ≤ k) (s' : ℚ) :
    p344_BD N v (k+1) s' = p344_BD N (v+1) k (s') + 2 * p344_D N (v+1) k (s' - 1) - p344_BD N (v+1) k (s' - 1) := by
  simp only [p344_A, p344_B, p344_D, p344_BD, p344_E]
  rw [p344_step_sum]
  have hpt : ∀ q ∈ List.permutations' (List.range' (v+1) k),
      ((List.permutations'Aux v q).map (fun p => if p344_sQ N p = s' then (fun q => p344_bQ v q * p344_dQ N q) p else 0)).sum
      = (if p344_sQ N q = s' then p344_bQ (v+1) q * p344_dQ N q else 0) + 2 * (if p344_sQ N q = s' - 1 then p344_dQ N q else 0) - (if p344_sQ N q = s' - 1 then p344_bQ (v+1) q * p344_dQ N q else 0) := by
    intro q hq
    exact (p344_perq N v k hv hN hk q hq (fun σ β δ _ => if σ = s' then β * δ else 0)).trans (p344_algBD _ _ _ _ _ _)
  rw [List.map_congr_left hpt]
  simp only [p344_W]
  generalize List.permutations' (List.range' (v+1) k) = L
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    ring
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

theorem p344_algE (k s b d e s' : ℚ) :
    p344_M (fun u o z _ pd _ => if s - o + u = s' then z else 0) k s b d e
    = (if s = s' + 1 then d else 0) + (if s = s' - 1 then e else 0) + 2 * (if s = s' then (1:ℚ) else 0) - (if s = s' then d else 0) - (if s = s' then e else 0) := by
  refine (p344_alg (fun _ _ ε => ε) k s b d e s').trans ?_
  split_ifs with h0 h1 h2 <;> first | (exfalso; linarith) | (subst_vars; ring)

theorem p344_recE (N v k : ℕ) (hv : 2 ≤ v) (hN : v + 1 + k = N) (hk : 2 ≤ k) (s' : ℚ) :
    p344_E N v (k+1) s' = p344_D N (v+1) k (s' + 1) + p344_E N (v+1) k (s' - 1) + 2 * p344_A N (v+1) k (s') - p344_D N (v+1) k (s') - p344_E N (v+1) k (s') := by
  simp only [p344_A, p344_B, p344_D, p344_BD, p344_E]
  rw [p344_step_sum]
  have hpt : ∀ q ∈ List.permutations' (List.range' (v+1) k),
      ((List.permutations'Aux v q).map (fun p => if p344_sQ N p = s' then (p344_eQ v) p else 0)).sum
      = (if p344_sQ N q = s' + 1 then p344_dQ N q else 0) + (if p344_sQ N q = s' - 1 then p344_eQ (v+1) q else 0) + 2 * (if p344_sQ N q = s' then (1:ℚ) else 0) - (if p344_sQ N q = s' then p344_dQ N q else 0) - (if p344_sQ N q = s' then p344_eQ (v+1) q else 0) := by
    intro q hq
    exact (p344_perq N v k hv hN hk q hq (fun σ _ _ ε => if σ = s' then ε else 0)).trans (p344_algE _ _ _ _ _ _)
  rw [List.map_congr_left hpt]
  simp only [p344_W]
  generalize List.permutations' (List.range' (v+1) k) = L
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    ring
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

theorem p344_O_val1 (N x y : ℕ) (hx : x < N) (hy : y < N)
    (h : x + 1 = y ∨ y + 1 = x ∨ (x + 1 = N ∧ y = 0) ∨ (y + 1 = N ∧ x = 0)) : p344_O N (x, y) = 1 := by
  rw [p344_O_eq N x y hx hy]
  exact if_pos h

theorem p344_O_val0 (N x y : ℕ) (hx : x < N) (hy : y < N)
    (h : ¬ (x + 1 = y ∨ y + 1 = x ∨ (x + 1 = N ∧ y = 0) ∨ (y + 1 = N ∧ x = 0))) : p344_O N (x, y) = 0 := by
  rw [p344_O_eq N x y hx hy]
  exact if_neg h

/-- Base of the recursion: the two arrangements of `[v, v+1]` (`N = v + 2`). -/
theorem p344_base (N v : ℕ) (hv : 2 ≤ v) (hN : v + 2 = N) (s : ℚ) :
    p344_A N v 2 s = (if s = 2 then 2 else 0) ∧ p344_B N v 2 s = (if s = 2 then 2 else 0) ∧
    p344_D N v 2 s = (if s = 2 then 2 else 0) ∧ p344_BD N v 2 s = (if s = 2 then 2 else 0) ∧
    p344_E N v 2 s = (if s = 2 then 2 else 0) := by
  have hL : List.permutations' (List.range' v 2) = [[v, v+1], [v+1, v]] := rfl
  have hG1 : p344_G 0 [v, v+1] 0 = [(0, v), (v, v+1), (v+1, 0)] := rfl
  have hG2 : p344_G 0 [v+1, v] 0 = [(0, v+1), (v+1, v), (v, 0)] := rfl
  have o1 := p344_O_val0 N 0 v (by omega) (by omega) (by omega)
  have o2 := p344_O_val1 N v (v+1) (by omega) (by omega) (by omega)
  have o3 := p344_O_val1 N (v+1) 0 (by omega) (by omega) (by omega)
  have o4 := p344_O_val1 N 0 (v+1) (by omega) (by omega) (by omega)
  have o5 := p344_O_val1 N (v+1) v (by omega) (by omega) (by omega)
  have o6 := p344_O_val0 N v 0 (by omega) (by omega) (by omega)
  have b1 : p344_PB v (0, v) = 0 := by unfold p344_PB; exact if_neg (by dsimp only; omega)
  have b2 : p344_PB v (v, v+1) = 1 := by unfold p344_PB; exact if_pos (by dsimp only; omega)
  have b3 : p344_PB v (v+1, 0) = 0 := by unfold p344_PB; exact if_neg (by dsimp only; omega)
  have b4 : p344_PB v (0, v+1) = 0 := by unfold p344_PB; exact if_neg (by dsimp only; omega)
  have b5 : p344_PB v (v+1, v) = 1 := by unfold p344_PB; exact if_pos (by dsimp only; omega)
  have b6 : p344_PB v (v, 0) = 0 := by unfold p344_PB; exact if_neg (by dsimp only; omega)
  have d1 : p344_PD N (0, v) = 0 := by unfold p344_PD; exact if_neg (by dsimp only; omega)
  have d2 : p344_PD N (v, v+1) = 0 := by unfold p344_PD; exact if_neg (by dsimp only; omega)
  have d3 : p344_PD N (v+1, 0) = 1 := by unfold p344_PD; exact if_pos (by dsimp only; omega)
  have d4 : p344_PD N (0, v+1) = 1 := by unfold p344_PD; exact if_pos (by dsimp only; omega)
  have d5 : p344_PD N (v+1, v) = 0 := by unfold p344_PD; exact if_neg (by dsimp only; omega)
  have d6 : p344_PD N (v, 0) = 0 := by unfold p344_PD; exact if_neg (by dsimp only; omega)
  have e1 : p344_PE v (0, v) = 1 := by unfold p344_PE; exact if_pos (by dsimp only; omega)
  have e2 : p344_PE v (v, v+1) = 0 := by unfold p344_PE; exact if_neg (by dsimp only; omega)
  have e3 : p344_PE v (v+1, 0) = 0 := by unfold p344_PE; exact if_neg (by dsimp only; omega)
  have e4 : p344_PE v (0, v+1) = 0 := by unfold p344_PE; exact if_neg (by dsimp only; omega)
  have e5 : p344_PE v (v+1, v) = 0 := by unfold p344_PE; exact if_neg (by dsimp only; omega)
  have e6 : p344_PE v (v, 0) = 1 := by unfold p344_PE; exact if_pos (by dsimp only; omega)
  have s1 : p344_sQ N [v, v+1] = 2 := by
    simp only [p344_sQ, p344_gs, hG1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, o1, o2, o3]
    norm_num
  have s2 : p344_sQ N [v+1, v] = 2 := by
    simp only [p344_sQ, p344_gs, hG2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, o4, o5, o6]
    norm_num
  have bb1 : p344_bQ v [v, v+1] = 1 := by
    simp only [p344_bQ, p344_gs, hG1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, b1, b2, b3]
    norm_num
  have bb2 : p344_bQ v [v+1, v] = 1 := by
    simp only [p344_bQ, p344_gs, hG2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, b4, b5, b6]
    norm_num
  have dd1 : p344_dQ N [v, v+1] = 1 := by
    simp only [p344_dQ, p344_gs, hG1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, d1, d2, d3]
    norm_num
  have dd2 : p344_dQ N [v+1, v] = 1 := by
    simp only [p344_dQ, p344_gs, hG2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, d4, d5, d6]
    norm_num
  have ee1 : p344_eQ v [v, v+1] = 1 := by
    simp only [p344_eQ, p344_gs, hG1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e1, e2, e3]
    norm_num
  have ee2 : p344_eQ v [v+1, v] = 1 := by
    simp only [p344_eQ, p344_gs, hG2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e4, e5, e6]
    norm_num
  simp only [p344_A, p344_B, p344_D, p344_BD, p344_E, p344_W, hL, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, s1, s2, bb1, bb2, dd1, dd2, ee1, ee2]
  by_cases h : s = 2
  · have h' : (2:ℚ) = s := h.symm
    simp only [if_pos h, if_pos h']
    norm_num
  · have h' : ¬ ((2:ℚ) = s) := fun e => h e.symm
    simp only [if_neg h, if_neg h']
    norm_num

theorem p344_sQ_nonneg (N : ℕ) (q : List ℕ) : 0 ≤ p344_sQ N q := by
  unfold p344_sQ p344_gs
  apply List.sum_nonneg
  intro r hr
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hr
  unfold p344_O
  split_ifs <;> norm_num

theorem p344_W_neg (N v k : ℕ) (f : List ℕ → ℚ) (s : ℚ) (hs : s < 0) : p344_W N v k f s = 0 := by
  unfold p344_W
  apply List.sum_eq_zero
  intro r hr
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
  have h := p344_sQ_nonneg N q
  exact if_neg (fun e => by linarith)

theorem p344_neg (N v k : ℕ) (s : ℚ) (hs : s < 0) :
    p344_A N v k s = 0 ∧ p344_B N v k s = 0 ∧ p344_D N v k s = 0 ∧ p344_BD N v k s = 0 ∧
    p344_E N v k s = 0 :=
  ⟨p344_W_neg N v k _ s hs, p344_W_neg N v k _ s hs, p344_W_neg N v k _ s hs,
    p344_W_neg N v k _ s hs, p344_W_neg N v k _ s hs⟩

/-- No arrangement of `k` guests has more than `k` old pairs. -/
theorem p344_top (N : ℕ) : ∀ k, 2 ≤ k → ∀ v, 2 ≤ v → v + k = N → ∀ s : ℚ, (k:ℚ) < s →
    p344_A N v k s = 0 ∧ p344_B N v k s = 0 ∧ p344_D N v k s = 0 ∧ p344_BD N v k s = 0 ∧
    p344_E N v k s = 0 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro v hv hN s hs
    obtain ⟨a, b, c, d, e⟩ := p344_base N v hv hN s
    have h : ¬ (s = 2) := by
      intro h
      rw [h] at hs
      norm_num at hs
    rw [a, b, c, d, e]
    exact ⟨if_neg h, if_neg h, if_neg h, if_neg h, if_neg h⟩
  | succ k hk ih =>
    intro v hv hN s hs
    push_cast at hs
    obtain ⟨a1, b1, d1, bd1, e1⟩ := ih (v+1) (by omega) (by omega) (s - 1) (by linarith)
    obtain ⟨a2, b2, d2, bd2, e2⟩ := ih (v+1) (by omega) (by omega) s (by linarith)
    obtain ⟨a3, b3, d3, bd3, e3⟩ := ih (v+1) (by omega) (by omega) (s + 1) (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [p344_recA N v k hv (by omega) hk s, a1, b1, a2, b2, a3, b3]; ring
    · rw [p344_recB N v k hv (by omega) hk s, b2, a1, b1]; ring
    · rw [p344_recD N v k hv (by omega) hk s, d1, bd1, d2, bd2, d3, bd3]; ring
    · rw [p344_recBD N v k hv (by omega) hk s, bd2, d1, bd1]; ring
    · rw [p344_recE N v k hv (by omega) hk s, d3, e1, a2, d2, e2]; ring
theorem p344_AB0 (N : ℕ) : ∀ c, 2 ≤ c → ∀ (v k : ℕ) (s : ℚ), k = c → 2 ≤ v → v + k = N →
    s = (c : ℚ) → p344_A N v k s = (2 : ℚ) ∧
      p344_B N v k s = (2 : ℚ) := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base =>
    intro v k s hk hv hN hs
    have hk' : k = 2 := by omega
    subst hk'
    have hs1 : s = 2 := by rw [hs]; norm_num
    subst hs1
    obtain ⟨a, b, dd, bd, e⟩ := p344_base N v hv hN 2
    refine ⟨?_, ?_⟩
    · rw [a]; norm_num
    · rw [b]; norm_num
  | succ c hc ih =>
    intro v k s hk hv hN hs
    have hk' : k = c + 1 := by omega
    subst hk'
    have hsm : s - 1 = ((c : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hsp : s + 1 = ((c + 2 : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hkq : ((c : ℕ) : ℚ) = s - 1 + 0 := by rw [hs]; push_cast; ring
    obtain ⟨mA, mB⟩ := ih (v+1) (c) (s - 1) rfl (by omega) (by omega) hsm
    obtain ⟨zA, zB, zD, zBD, zE⟩ := p344_top N (c) (by omega) (v+1) (by omega) (by omega) s (by rw [hs]; push_cast; linarith)
    obtain ⟨pA, pB, pD, pBD, pE⟩ := p344_top N (c) (by omega) (v+1) (by omega) (by omega) (s + 1) (by rw [hs]; push_cast; linarith)
    refine ⟨?_, ?_⟩
    · refine (p344_recA N v (c) hv (by omega) (by omega) s).trans ?_
      rw [mA, mB, zA, zB, pA, pB, hkq]
      ring
    · refine (p344_recB N v (c) hv (by omega) (by omega) s).trans ?_
      rw [zB, mA, mB]
      ring

theorem p344_DBD0 (N : ℕ) : ∀ c, 2 ≤ c → ∀ (v k : ℕ) (s : ℚ), k = c → 2 ≤ v → v + k = N →
    s = (c : ℚ) → p344_D N v k s = (2 : ℚ) ∧
      p344_BD N v k s = (2 : ℚ) := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base =>
    intro v k s hk hv hN hs
    have hk' : k = 2 := by omega
    subst hk'
    have hs1 : s = 2 := by rw [hs]; norm_num
    subst hs1
    obtain ⟨a, b, dd, bd, e⟩ := p344_base N v hv hN 2
    refine ⟨?_, ?_⟩
    · rw [dd]; norm_num
    · rw [bd]; norm_num
  | succ c hc ih =>
    intro v k s hk hv hN hs
    have hk' : k = c + 1 := by omega
    subst hk'
    have hsm : s - 1 = ((c : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hsp : s + 1 = ((c + 2 : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hkq : ((c : ℕ) : ℚ) = s - 1 + 0 := by rw [hs]; push_cast; ring
    obtain ⟨mD, mBD⟩ := ih (v+1) (c) (s - 1) rfl (by omega) (by omega) hsm
    obtain ⟨zA, zB, zD, zBD, zE⟩ := p344_top N (c) (by omega) (v+1) (by omega) (by omega) s (by rw [hs]; push_cast; linarith)
    obtain ⟨pA, pB, pD, pBD, pE⟩ := p344_top N (c) (by omega) (v+1) (by omega) (by omega) (s + 1) (by rw [hs]; push_cast; linarith)
    refine ⟨?_, ?_⟩
    · refine (p344_recD N v (c) hv (by omega) (by omega) s).trans ?_
      rw [mD, mBD, zD, zBD, pD, pBD, hkq]
      ring
    · refine (p344_recBD N v (c) hv (by omega) (by omega) s).trans ?_
      rw [zBD, mD, mBD]
      ring

theorem p344_E0 (N : ℕ) : ∀ c, 2 ≤ c → ∀ (v k : ℕ) (s : ℚ), k = c → 2 ≤ v → v + k = N →
    s = (c : ℚ) → p344_E N v k s = (2 : ℚ) := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base =>
    intro v k s hk hv hN hs
    have hk' : k = 2 := by omega
    subst hk'
    have hs1 : s = 2 := by rw [hs]; norm_num
    subst hs1
    obtain ⟨a, b, dd, bd, e⟩ := p344_base N v hv hN 2
    rw [e]; norm_num
  | succ c hc ih =>
    intro v k s hk hv hN hs
    have hk' : k = c + 1 := by omega
    subst hk'
    have hsm : s - 1 = ((c : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hsp : s + 1 = ((c + 2 : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hkq : ((c : ℕ) : ℚ) = s - 1 + 0 := by rw [hs]; push_cast; ring
    have mE := ih (v+1) (c) (s - 1) rfl (by omega) (by omega) hsm
    obtain ⟨zA, zB, zD, zBD, zE⟩ := p344_top N (c) (by omega) (v+1) (by omega) (by omega) s (by rw [hs]; push_cast; linarith)
    obtain ⟨pA, pB, pD, pBD, pE⟩ := p344_top N (c) (by omega) (v+1) (by omega) (by omega) (s + 1) (by rw [hs]; push_cast; linarith)
    refine (p344_recE N v (c) hv (by omega) (by omega) s).trans ?_
    rw [pD, mE, zA, zD, zE]
    ring

theorem p344_AB1 (N : ℕ) : ∀ c, 1 ≤ c → ∀ (v k : ℕ) (s : ℚ), k = c + 1 → 2 ≤ v → v + k = N →
    s = (c : ℚ) → p344_A N v k s = (-2 : ℚ) + (2 : ℚ) * s ∧
      p344_B N v k s = (-2 : ℚ) + (2 : ℚ) * s := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base =>
    intro v k s hk hv hN hs
    have hk' : k = 2 := by omega
    subst hk'
    have hs1 : s = 1 := by rw [hs]; norm_num
    subst hs1
    obtain ⟨a, b, dd, bd, e⟩ := p344_base N v hv hN 1
    refine ⟨?_, ?_⟩
    · rw [a]; norm_num
    · rw [b]; norm_num
  | succ c hc ih =>
    intro v k s hk hv hN hs
    have hk' : k = c + 1 + 1 := by omega
    subst hk'
    have hsm : s - 1 = ((c : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hsp : s + 1 = ((c + 2 : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hkq : ((c + 1 : ℕ) : ℚ) = s - 1 + 1 := by rw [hs]; push_cast; ring
    obtain ⟨mA, mB⟩ := ih (v+1) (c + 1) (s - 1) rfl (by omega) (by omega) hsm
    obtain ⟨zA, zB⟩ := p344_AB0 N (c + 1) (by omega) (v+1) (c + 1) (s) (by omega) (by omega) (by omega) (hs)
    obtain ⟨pA, pB, pD, pBD, pE⟩ := p344_top N (c + 1) (by omega) (v+1) (by omega) (by omega) (s + 1) (by rw [hs]; push_cast; linarith)
    refine ⟨?_, ?_⟩
    · refine (p344_recA N v (c + 1) hv (by omega) (by omega) s).trans ?_
      rw [mA, mB, zA, zB, pA, pB, hkq]
      ring
    · refine (p344_recB N v (c + 1) hv (by omega) (by omega) s).trans ?_
      rw [zB, mA, mB]
      ring

theorem p344_DBD1 (N : ℕ) : ∀ c, 1 ≤ c → ∀ (v k : ℕ) (s : ℚ), k = c + 1 → 2 ≤ v → v + k = N →
    s = (c : ℚ) → p344_D N v k s = (-2 : ℚ) + (2 : ℚ) * s ∧
      p344_BD N v k s = (-2 : ℚ) + (2 : ℚ) * s := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base =>
    intro v k s hk hv hN hs
    have hk' : k = 2 := by omega
    subst hk'
    have hs1 : s = 1 := by rw [hs]; norm_num
    subst hs1
    obtain ⟨a, b, dd, bd, e⟩ := p344_base N v hv hN 1
    refine ⟨?_, ?_⟩
    · rw [dd]; norm_num
    · rw [bd]; norm_num
  | succ c hc ih =>
    intro v k s hk hv hN hs
    have hk' : k = c + 1 + 1 := by omega
    subst hk'
    have hsm : s - 1 = ((c : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hsp : s + 1 = ((c + 2 : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hkq : ((c + 1 : ℕ) : ℚ) = s - 1 + 1 := by rw [hs]; push_cast; ring
    obtain ⟨mD, mBD⟩ := ih (v+1) (c + 1) (s - 1) rfl (by omega) (by omega) hsm
    obtain ⟨zD, zBD⟩ := p344_DBD0 N (c + 1) (by omega) (v+1) (c + 1) (s) (by omega) (by omega) (by omega) (hs)
    obtain ⟨pA, pB, pD, pBD, pE⟩ := p344_top N (c + 1) (by omega) (v+1) (by omega) (by omega) (s + 1) (by rw [hs]; push_cast; linarith)
    refine ⟨?_, ?_⟩
    · refine (p344_recD N v (c + 1) hv (by omega) (by omega) s).trans ?_
      rw [mD, mBD, zD, zBD, pD, pBD, hkq]
      ring
    · refine (p344_recBD N v (c + 1) hv (by omega) (by omega) s).trans ?_
      rw [zBD, mD, mBD]
      ring

theorem p344_E1 (N : ℕ) : ∀ c, 1 ≤ c → ∀ (v k : ℕ) (s : ℚ), k = c + 1 → 2 ≤ v → v + k = N →
    s = (c : ℚ) → p344_E N v k s = (0:ℚ) := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base =>
    intro v k s hk hv hN hs
    have hk' : k = 2 := by omega
    subst hk'
    have hs1 : s = 1 := by rw [hs]; norm_num
    subst hs1
    obtain ⟨a, b, dd, bd, e⟩ := p344_base N v hv hN 1
    rw [e]; norm_num
  | succ c hc ih =>
    intro v k s hk hv hN hs
    have hk' : k = c + 1 + 1 := by omega
    subst hk'
    have hsm : s - 1 = ((c : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hsp : s + 1 = ((c + 2 : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hkq : ((c + 1 : ℕ) : ℚ) = s - 1 + 1 := by rw [hs]; push_cast; ring
    have mE := ih (v+1) (c + 1) (s - 1) rfl (by omega) (by omega) hsm
    obtain ⟨zA, zB⟩ := p344_AB0 N (c + 1) (by omega) (v+1) (c + 1) (s) (by omega) (by omega) (by omega) (hs)
    obtain ⟨zD, zBD⟩ := p344_DBD0 N (c + 1) (by omega) (v+1) (c + 1) (s) (by omega) (by omega) (by omega) (hs)
    have zE := p344_E0 N (c + 1) (by omega) (v+1) (c + 1) (s) (by omega) (by omega) (by omega) (hs)
    obtain ⟨pA, pB, pD, pBD, pE⟩ := p344_top N (c + 1) (by omega) (v+1) (by omega) (by omega) (s + 1) (by rw [hs]; push_cast; linarith)
    refine (p344_recE N v (c + 1) hv (by omega) (by omega) s).trans ?_
    rw [pD, mE, zA, zD, zE]
    ring

theorem p344_Z2 (N v : ℕ) (hv : 2 ≤ v) (hN : v + 2 = N) :
    p344_A N v 2 0 = 0 ∧ p344_B N v 2 0 = 0 ∧ p344_D N v 2 0 = 0 ∧ p344_BD N v 2 0 = 0 ∧ p344_E N v 2 0 = 0 := by
  obtain ⟨a, b, c, dd, e⟩ := p344_base N v hv hN 0
  rw [a, b, c, dd, e]
  norm_num

theorem p344_AB2 (N : ℕ) : ∀ c, 1 ≤ c → ∀ (v k : ℕ) (s : ℚ), k = c + 2 → 2 ≤ v → v + k = N →
    s = (c : ℚ) → p344_A N v k s = (2 : ℚ) + (-5 : ℚ) * s + (5 : ℚ) * s^2 ∧
      p344_B N v k s = (4 : ℚ) + (-9 : ℚ) * s + (5 : ℚ) * s^2 := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base =>
    intro v k s hk hv hN hs
    have hk' : k = 2 + 1 := by omega
    subst hk'
    have hs1 : s = 1 := by rw [hs]; norm_num
    subst hs1
    have e0 : (1:ℚ) - 1 = 0 := by norm_num
    obtain ⟨mA, mB, mD, mBD, mE⟩ := p344_Z2 N (v+1) (by omega) (by omega)
    obtain ⟨zA, zB⟩ := p344_AB1 N (1) (by omega) (v+1) (2) (1) (by omega) (by omega) (by omega) (by norm_num)
    obtain ⟨pA, pB⟩ := p344_AB0 N (2) (by omega) (v+1) (2) (1 + 1) (by omega) (by omega) (by omega) (by norm_num)
    refine ⟨?_, ?_⟩
    · refine (p344_recA N v 2 hv (by omega) (by omega) 1).trans ?_
      rw [e0, mA, mB, zA, zB, pA, pB]
      norm_num
    · refine (p344_recB N v 2 hv (by omega) (by omega) 1).trans ?_
      rw [e0, zB, mA, mB]
      norm_num
  | succ c hc ih =>
    intro v k s hk hv hN hs
    have hk' : k = c + 2 + 1 := by omega
    subst hk'
    have hsm : s - 1 = ((c : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hsp : s + 1 = ((c + 2 : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hkq : ((c + 2 : ℕ) : ℚ) = s - 1 + 2 := by rw [hs]; push_cast; ring
    obtain ⟨mA, mB⟩ := ih (v+1) (c + 2) (s - 1) rfl (by omega) (by omega) hsm
    obtain ⟨zA, zB⟩ := p344_AB1 N (c + 1) (by omega) (v+1) (c + 2) (s) (by omega) (by omega) (by omega) (hs)
    obtain ⟨pA, pB⟩ := p344_AB0 N (c + 2) (by omega) (v+1) (c + 2) (s + 1) (by omega) (by omega) (by omega) (hsp)
    refine ⟨?_, ?_⟩
    · refine (p344_recA N v (c + 2) hv (by omega) (by omega) s).trans ?_
      rw [mA, mB, zA, zB, pA, pB, hkq]
      ring
    · refine (p344_recB N v (c + 2) hv (by omega) (by omega) s).trans ?_
      rw [zB, mA, mB]
      ring

theorem p344_DBD2 (N : ℕ) : ∀ c, 1 ≤ c → ∀ (v k : ℕ) (s : ℚ), k = c + 2 → 2 ≤ v → v + k = N →
    s = (c : ℚ) → p344_D N v k s = (4 : ℚ) + (-9 : ℚ) * s + (5 : ℚ) * s^2 ∧
      p344_BD N v k s = (8 : ℚ) + (-13 : ℚ) * s + (5 : ℚ) * s^2 := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base =>
    intro v k s hk hv hN hs
    have hk' : k = 2 + 1 := by omega
    subst hk'
    have hs1 : s = 1 := by rw [hs]; norm_num
    subst hs1
    have e0 : (1:ℚ) - 1 = 0 := by norm_num
    obtain ⟨mA, mB, mD, mBD, mE⟩ := p344_Z2 N (v+1) (by omega) (by omega)
    obtain ⟨zD, zBD⟩ := p344_DBD1 N (1) (by omega) (v+1) (2) (1) (by omega) (by omega) (by omega) (by norm_num)
    obtain ⟨pD, pBD⟩ := p344_DBD0 N (2) (by omega) (v+1) (2) (1 + 1) (by omega) (by omega) (by omega) (by norm_num)
    refine ⟨?_, ?_⟩
    · refine (p344_recD N v 2 hv (by omega) (by omega) 1).trans ?_
      rw [e0, mD, mBD, zD, zBD, pD, pBD]
      norm_num
    · refine (p344_recBD N v 2 hv (by omega) (by omega) 1).trans ?_
      rw [e0, zBD, mD, mBD]
      norm_num
  | succ c hc ih =>
    intro v k s hk hv hN hs
    have hk' : k = c + 2 + 1 := by omega
    subst hk'
    have hsm : s - 1 = ((c : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hsp : s + 1 = ((c + 2 : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hkq : ((c + 2 : ℕ) : ℚ) = s - 1 + 2 := by rw [hs]; push_cast; ring
    obtain ⟨mD, mBD⟩ := ih (v+1) (c + 2) (s - 1) rfl (by omega) (by omega) hsm
    obtain ⟨zD, zBD⟩ := p344_DBD1 N (c + 1) (by omega) (v+1) (c + 2) (s) (by omega) (by omega) (by omega) (hs)
    obtain ⟨pD, pBD⟩ := p344_DBD0 N (c + 2) (by omega) (v+1) (c + 2) (s + 1) (by omega) (by omega) (by omega) (hsp)
    refine ⟨?_, ?_⟩
    · refine (p344_recD N v (c + 2) hv (by omega) (by omega) s).trans ?_
      rw [mD, mBD, zD, zBD, pD, pBD, hkq]
      ring
    · refine (p344_recBD N v (c + 2) hv (by omega) (by omega) s).trans ?_
      rw [zBD, mD, mBD]
      ring

theorem p344_E2 (N : ℕ) : ∀ c, 1 ≤ c → ∀ (v k : ℕ) (s : ℚ), k = c + 2 → 2 ≤ v → v + k = N →
    s = (c : ℚ) → p344_E N v k s = (1 : ℚ) * s + (1 : ℚ) * s^2 := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base =>
    intro v k s hk hv hN hs
    have hk' : k = 2 + 1 := by omega
    subst hk'
    have hs1 : s = 1 := by rw [hs]; norm_num
    subst hs1
    have e0 : (1:ℚ) - 1 = 0 := by norm_num
    obtain ⟨mA, mB, mD, mBD, mE⟩ := p344_Z2 N (v+1) (by omega) (by omega)
    obtain ⟨zA, zB⟩ := p344_AB1 N (1) (by omega) (v+1) (2) (1) (by omega) (by omega) (by omega) (by norm_num)
    obtain ⟨zD, zBD⟩ := p344_DBD1 N (1) (by omega) (v+1) (2) (1) (by omega) (by omega) (by omega) (by norm_num)
    obtain ⟨pD, pBD⟩ := p344_DBD0 N (2) (by omega) (v+1) (2) (1 + 1) (by omega) (by omega) (by omega) (by norm_num)
    have zE := p344_E1 N (1) (by omega) (v+1) (2) (1) (by omega) (by omega) (by omega) (by norm_num)
    refine (p344_recE N v 2 hv (by omega) (by omega) 1).trans ?_
    rw [e0, pD, mE, zA, zD, zE]
    norm_num
  | succ c hc ih =>
    intro v k s hk hv hN hs
    have hk' : k = c + 2 + 1 := by omega
    subst hk'
    have hsm : s - 1 = ((c : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hsp : s + 1 = ((c + 2 : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hkq : ((c + 2 : ℕ) : ℚ) = s - 1 + 2 := by rw [hs]; push_cast; ring
    have mE := ih (v+1) (c + 2) (s - 1) rfl (by omega) (by omega) hsm
    obtain ⟨zA, zB⟩ := p344_AB1 N (c + 1) (by omega) (v+1) (c + 2) (s) (by omega) (by omega) (by omega) (hs)
    obtain ⟨zD, zBD⟩ := p344_DBD1 N (c + 1) (by omega) (v+1) (c + 2) (s) (by omega) (by omega) (by omega) (hs)
    have zE := p344_E1 N (c + 1) (by omega) (v+1) (c + 2) (s) (by omega) (by omega) (by omega) (hs)
    obtain ⟨pD, pBD⟩ := p344_DBD0 N (c + 2) (by omega) (v+1) (c + 2) (s + 1) (by omega) (by omega) (by omega) (hsp)
    refine (p344_recE N v (c + 2) hv (by omega) (by omega) s).trans ?_
    rw [pD, mE, zA, zD, zE]
    ring

theorem p344_Z3 (N v : ℕ) (hv : 2 ≤ v) (hN : v + 3 = N) :
    p344_A N v 3 0 = 0 ∧ p344_B N v 3 0 = 0 ∧ p344_D N v 3 0 = 0 ∧ p344_BD N v 3 0 = 0 ∧ p344_E N v 3 0 = 0 := by
  obtain ⟨zA, zB, zD, zBD, zE⟩ := p344_Z2 N (v+1) (by omega) (by omega)
  obtain ⟨mA, mB, mD, mBD, mE⟩ := p344_neg N (v+1) 2 (0 - 1) (by norm_num)
  obtain ⟨pA, pB⟩ := p344_AB1 N (1) (by omega) (v+1) (2) (0 + 1) (by omega) (by omega) (by omega) (by norm_num)
  obtain ⟨pD, pBD⟩ := p344_DBD1 N (1) (by omega) (v+1) (2) (0 + 1) (by omega) (by omega) (by omega) (by norm_num)
  have pE := p344_E1 N (1) (by omega) (v+1) (2) (0 + 1) (by omega) (by omega) (by omega) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (p344_recA N v 2 hv (by omega) (by omega) 0).trans ?_
    rw [mA, mB, zA, zB, pA, pB]
    norm_num
  · refine (p344_recB N v 2 hv (by omega) (by omega) 0).trans ?_
    rw [zB, mA, mB]
    norm_num
  · refine (p344_recD N v 2 hv (by omega) (by omega) 0).trans ?_
    rw [mD, mBD, zD, zBD, pD, pBD]
    norm_num
  · refine (p344_recBD N v 2 hv (by omega) (by omega) 0).trans ?_
    rw [zBD, mD, mBD]
    norm_num
  · refine (p344_recE N v 2 hv (by omega) (by omega) 0).trans ?_
    rw [pD, mE, zA, zD, zE]
    norm_num

theorem p344_AB3 (N : ℕ) : ∀ c, 1 ≤ c → ∀ (v k : ℕ) (s : ℚ), k = c + 3 → 2 ≤ v → v + k = N →
    s = (c : ℚ) → p344_A N v k s = (-6 : ℚ) + (49/3 : ℚ) * s + (-16 : ℚ) * s^2 + (29/3 : ℚ) * s^3 ∧
      p344_B N v k s = (-12 : ℚ) + (91/3 : ℚ) * s + (-28 : ℚ) * s^2 + (29/3 : ℚ) * s^3 := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base =>
    intro v k s hk hv hN hs
    have hk' : k = 3 + 1 := by omega
    subst hk'
    have hs1 : s = 1 := by rw [hs]; norm_num
    subst hs1
    have e0 : (1:ℚ) - 1 = 0 := by norm_num
    obtain ⟨mA, mB, mD, mBD, mE⟩ := p344_Z3 N (v+1) (by omega) (by omega)
    obtain ⟨zA, zB⟩ := p344_AB2 N (1) (by omega) (v+1) (3) (1) (by omega) (by omega) (by omega) (by norm_num)
    obtain ⟨pA, pB⟩ := p344_AB1 N (2) (by omega) (v+1) (3) (1 + 1) (by omega) (by omega) (by omega) (by norm_num)
    refine ⟨?_, ?_⟩
    · refine (p344_recA N v 3 hv (by omega) (by omega) 1).trans ?_
      rw [e0, mA, mB, zA, zB, pA, pB]
      norm_num
    · refine (p344_recB N v 3 hv (by omega) (by omega) 1).trans ?_
      rw [e0, zB, mA, mB]
      norm_num
  | succ c hc ih =>
    intro v k s hk hv hN hs
    have hk' : k = c + 3 + 1 := by omega
    subst hk'
    have hsm : s - 1 = ((c : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hsp : s + 1 = ((c + 2 : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hkq : ((c + 3 : ℕ) : ℚ) = s - 1 + 3 := by rw [hs]; push_cast; ring
    obtain ⟨mA, mB⟩ := ih (v+1) (c + 3) (s - 1) rfl (by omega) (by omega) hsm
    obtain ⟨zA, zB⟩ := p344_AB2 N (c + 1) (by omega) (v+1) (c + 3) (s) (by omega) (by omega) (by omega) (hs)
    obtain ⟨pA, pB⟩ := p344_AB1 N (c + 2) (by omega) (v+1) (c + 3) (s + 1) (by omega) (by omega) (by omega) (hsp)
    refine ⟨?_, ?_⟩
    · refine (p344_recA N v (c + 3) hv (by omega) (by omega) s).trans ?_
      rw [mA, mB, zA, zB, pA, pB, hkq]
      ring
    · refine (p344_recB N v (c + 3) hv (by omega) (by omega) s).trans ?_
      rw [zB, mA, mB]
      ring

theorem p344_DBD3 (N : ℕ) : ∀ c, 1 ≤ c → ∀ (v k : ℕ) (s : ℚ), k = c + 3 → 2 ≤ v → v + k = N →
    s = (c : ℚ) → p344_D N v k s = (-12 : ℚ) + (91/3 : ℚ) * s + (-28 : ℚ) * s^2 + (29/3 : ℚ) * s^3 ∧
      p344_BD N v k s = (-24 : ℚ) + (163/3 : ℚ) * s + (-40 : ℚ) * s^2 + (29/3 : ℚ) * s^3 := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base =>
    intro v k s hk hv hN hs
    have hk' : k = 3 + 1 := by omega
    subst hk'
    have hs1 : s = 1 := by rw [hs]; norm_num
    subst hs1
    have e0 : (1:ℚ) - 1 = 0 := by norm_num
    obtain ⟨mA, mB, mD, mBD, mE⟩ := p344_Z3 N (v+1) (by omega) (by omega)
    obtain ⟨zD, zBD⟩ := p344_DBD2 N (1) (by omega) (v+1) (3) (1) (by omega) (by omega) (by omega) (by norm_num)
    obtain ⟨pD, pBD⟩ := p344_DBD1 N (2) (by omega) (v+1) (3) (1 + 1) (by omega) (by omega) (by omega) (by norm_num)
    refine ⟨?_, ?_⟩
    · refine (p344_recD N v 3 hv (by omega) (by omega) 1).trans ?_
      rw [e0, mD, mBD, zD, zBD, pD, pBD]
      norm_num
    · refine (p344_recBD N v 3 hv (by omega) (by omega) 1).trans ?_
      rw [e0, zBD, mD, mBD]
      norm_num
  | succ c hc ih =>
    intro v k s hk hv hN hs
    have hk' : k = c + 3 + 1 := by omega
    subst hk'
    have hsm : s - 1 = ((c : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hsp : s + 1 = ((c + 2 : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hkq : ((c + 3 : ℕ) : ℚ) = s - 1 + 3 := by rw [hs]; push_cast; ring
    obtain ⟨mD, mBD⟩ := ih (v+1) (c + 3) (s - 1) rfl (by omega) (by omega) hsm
    obtain ⟨zD, zBD⟩ := p344_DBD2 N (c + 1) (by omega) (v+1) (c + 3) (s) (by omega) (by omega) (by omega) (hs)
    obtain ⟨pD, pBD⟩ := p344_DBD1 N (c + 2) (by omega) (v+1) (c + 3) (s + 1) (by omega) (by omega) (by omega) (hsp)
    refine ⟨?_, ?_⟩
    · refine (p344_recD N v (c + 3) hv (by omega) (by omega) s).trans ?_
      rw [mD, mBD, zD, zBD, pD, pBD, hkq]
      ring
    · refine (p344_recBD N v (c + 3) hv (by omega) (by omega) s).trans ?_
      rw [zBD, mD, mBD]
      ring

theorem p344_E3 (N : ℕ) : ∀ c, 1 ≤ c → ∀ (v k : ℕ) (s : ℚ), k = c + 3 → 2 ≤ v → v + k = N →
    s = (c : ℚ) → p344_E N v k s = (2/3 : ℚ) * s + (2 : ℚ) * s^2 + (4/3 : ℚ) * s^3 := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base =>
    intro v k s hk hv hN hs
    have hk' : k = 3 + 1 := by omega
    subst hk'
    have hs1 : s = 1 := by rw [hs]; norm_num
    subst hs1
    have e0 : (1:ℚ) - 1 = 0 := by norm_num
    obtain ⟨mA, mB, mD, mBD, mE⟩ := p344_Z3 N (v+1) (by omega) (by omega)
    obtain ⟨zA, zB⟩ := p344_AB2 N (1) (by omega) (v+1) (3) (1) (by omega) (by omega) (by omega) (by norm_num)
    obtain ⟨zD, zBD⟩ := p344_DBD2 N (1) (by omega) (v+1) (3) (1) (by omega) (by omega) (by omega) (by norm_num)
    obtain ⟨pD, pBD⟩ := p344_DBD1 N (2) (by omega) (v+1) (3) (1 + 1) (by omega) (by omega) (by omega) (by norm_num)
    have zE := p344_E2 N (1) (by omega) (v+1) (3) (1) (by omega) (by omega) (by omega) (by norm_num)
    refine (p344_recE N v 3 hv (by omega) (by omega) 1).trans ?_
    rw [e0, pD, mE, zA, zD, zE]
    norm_num
  | succ c hc ih =>
    intro v k s hk hv hN hs
    have hk' : k = c + 3 + 1 := by omega
    subst hk'
    have hsm : s - 1 = ((c : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hsp : s + 1 = ((c + 2 : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hkq : ((c + 3 : ℕ) : ℚ) = s - 1 + 3 := by rw [hs]; push_cast; ring
    have mE := ih (v+1) (c + 3) (s - 1) rfl (by omega) (by omega) hsm
    obtain ⟨zA, zB⟩ := p344_AB2 N (c + 1) (by omega) (v+1) (c + 3) (s) (by omega) (by omega) (by omega) (hs)
    obtain ⟨zD, zBD⟩ := p344_DBD2 N (c + 1) (by omega) (v+1) (c + 3) (s) (by omega) (by omega) (by omega) (hs)
    have zE := p344_E2 N (c + 1) (by omega) (v+1) (c + 3) (s) (by omega) (by omega) (by omega) (hs)
    obtain ⟨pD, pBD⟩ := p344_DBD1 N (c + 2) (by omega) (v+1) (c + 3) (s + 1) (by omega) (by omega) (by omega) (hsp)
    refine (p344_recE N v (c + 3) hv (by omega) (by omega) s).trans ?_
    rw [pD, mE, zA, zD, zE]
    ring

theorem p344_Z4 (N v : ℕ) (hv : 2 ≤ v) (hN : v + 4 = N) :
    p344_A N v 4 0 = 2 ∧ p344_B N v 4 0 = 0 ∧ p344_D N v 4 0 = 0 ∧ p344_BD N v 4 0 = 0 ∧ p344_E N v 4 0 = 0 := by
  obtain ⟨zA, zB, zD, zBD, zE⟩ := p344_Z3 N (v+1) (by omega) (by omega)
  obtain ⟨mA, mB, mD, mBD, mE⟩ := p344_neg N (v+1) 3 (0 - 1) (by norm_num)
  obtain ⟨pA, pB⟩ := p344_AB2 N (1) (by omega) (v+1) (3) (0 + 1) (by omega) (by omega) (by omega) (by norm_num)
  obtain ⟨pD, pBD⟩ := p344_DBD2 N (1) (by omega) (v+1) (3) (0 + 1) (by omega) (by omega) (by omega) (by norm_num)
  have pE := p344_E2 N (1) (by omega) (v+1) (3) (0 + 1) (by omega) (by omega) (by omega) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (p344_recA N v 3 hv (by omega) (by omega) 0).trans ?_
    rw [mA, mB, zA, zB, pA, pB]
    norm_num
  · refine (p344_recB N v 3 hv (by omega) (by omega) 0).trans ?_
    rw [zB, mA, mB]
    norm_num
  · refine (p344_recD N v 3 hv (by omega) (by omega) 0).trans ?_
    rw [mD, mBD, zD, zBD, pD, pBD]
    norm_num
  · refine (p344_recBD N v 3 hv (by omega) (by omega) 0).trans ?_
    rw [zBD, mD, mBD]
    norm_num
  · refine (p344_recE N v 3 hv (by omega) (by omega) 0).trans ?_
    rw [pD, mE, zA, zD, zE]
    norm_num

theorem p344_AB4 (N : ℕ) : ∀ c, 1 ≤ c → ∀ (v k : ℕ) (s : ℚ), k = c + 4 → 2 ≤ v → v + k = N →
    s = (c : ℚ) → p344_A N v k s = (26 : ℚ) + (-383/6 : ℚ) * s + (1075/12 : ℚ) * s^2 + (-247/6 : ℚ) * s^3 + (233/12 : ℚ) * s^4 ∧
      p344_B N v k s = (48 : ℚ) + (-797/6 : ℚ) * s + (1735/12 : ℚ) * s^2 + (-451/6 : ℚ) * s^3 + (233/12 : ℚ) * s^4 := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base =>
    intro v k s hk hv hN hs
    have hk' : k = 4 + 1 := by omega
    subst hk'
    have hs1 : s = 1 := by rw [hs]; norm_num
    subst hs1
    have e0 : (1:ℚ) - 1 = 0 := by norm_num
    obtain ⟨mA, mB, mD, mBD, mE⟩ := p344_Z4 N (v+1) (by omega) (by omega)
    obtain ⟨zA, zB⟩ := p344_AB3 N (1) (by omega) (v+1) (4) (1) (by omega) (by omega) (by omega) (by norm_num)
    obtain ⟨pA, pB⟩ := p344_AB2 N (2) (by omega) (v+1) (4) (1 + 1) (by omega) (by omega) (by omega) (by norm_num)
    refine ⟨?_, ?_⟩
    · refine (p344_recA N v 4 hv (by omega) (by omega) 1).trans ?_
      rw [e0, mA, mB, zA, zB, pA, pB]
      norm_num
    · refine (p344_recB N v 4 hv (by omega) (by omega) 1).trans ?_
      rw [e0, zB, mA, mB]
      norm_num
  | succ c hc ih =>
    intro v k s hk hv hN hs
    have hk' : k = c + 4 + 1 := by omega
    subst hk'
    have hsm : s - 1 = ((c : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hsp : s + 1 = ((c + 2 : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hkq : ((c + 4 : ℕ) : ℚ) = s - 1 + 4 := by rw [hs]; push_cast; ring
    obtain ⟨mA, mB⟩ := ih (v+1) (c + 4) (s - 1) rfl (by omega) (by omega) hsm
    obtain ⟨zA, zB⟩ := p344_AB3 N (c + 1) (by omega) (v+1) (c + 4) (s) (by omega) (by omega) (by omega) (hs)
    obtain ⟨pA, pB⟩ := p344_AB2 N (c + 2) (by omega) (v+1) (c + 4) (s + 1) (by omega) (by omega) (by omega) (hsp)
    refine ⟨?_, ?_⟩
    · refine (p344_recA N v (c + 4) hv (by omega) (by omega) s).trans ?_
      rw [mA, mB, zA, zB, pA, pB, hkq]
      ring
    · refine (p344_recB N v (c + 4) hv (by omega) (by omega) s).trans ?_
      rw [zB, mA, mB]
      ring

theorem p344_DBD4 (N : ℕ) : ∀ c, 1 ≤ c → ∀ (v k : ℕ) (s : ℚ), k = c + 4 → 2 ≤ v → v + k = N →
    s = (c : ℚ) → p344_D N v k s = (48 : ℚ) + (-797/6 : ℚ) * s + (1735/12 : ℚ) * s^2 + (-451/6 : ℚ) * s^3 + (233/12 : ℚ) * s^4 ∧
      p344_BD N v k s = (96 : ℚ) + (-1505/6 : ℚ) * s + (2935/12 : ℚ) * s^2 + (-655/6 : ℚ) * s^3 + (233/12 : ℚ) * s^4 := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base =>
    intro v k s hk hv hN hs
    have hk' : k = 4 + 1 := by omega
    subst hk'
    have hs1 : s = 1 := by rw [hs]; norm_num
    subst hs1
    have e0 : (1:ℚ) - 1 = 0 := by norm_num
    obtain ⟨mA, mB, mD, mBD, mE⟩ := p344_Z4 N (v+1) (by omega) (by omega)
    obtain ⟨zD, zBD⟩ := p344_DBD3 N (1) (by omega) (v+1) (4) (1) (by omega) (by omega) (by omega) (by norm_num)
    obtain ⟨pD, pBD⟩ := p344_DBD2 N (2) (by omega) (v+1) (4) (1 + 1) (by omega) (by omega) (by omega) (by norm_num)
    refine ⟨?_, ?_⟩
    · refine (p344_recD N v 4 hv (by omega) (by omega) 1).trans ?_
      rw [e0, mD, mBD, zD, zBD, pD, pBD]
      norm_num
    · refine (p344_recBD N v 4 hv (by omega) (by omega) 1).trans ?_
      rw [e0, zBD, mD, mBD]
      norm_num
  | succ c hc ih =>
    intro v k s hk hv hN hs
    have hk' : k = c + 4 + 1 := by omega
    subst hk'
    have hsm : s - 1 = ((c : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hsp : s + 1 = ((c + 2 : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hkq : ((c + 4 : ℕ) : ℚ) = s - 1 + 4 := by rw [hs]; push_cast; ring
    obtain ⟨mD, mBD⟩ := ih (v+1) (c + 4) (s - 1) rfl (by omega) (by omega) hsm
    obtain ⟨zD, zBD⟩ := p344_DBD3 N (c + 1) (by omega) (v+1) (c + 4) (s) (by omega) (by omega) (by omega) (hs)
    obtain ⟨pD, pBD⟩ := p344_DBD2 N (c + 2) (by omega) (v+1) (c + 4) (s + 1) (by omega) (by omega) (by omega) (hsp)
    refine ⟨?_, ?_⟩
    · refine (p344_recD N v (c + 4) hv (by omega) (by omega) s).trans ?_
      rw [mD, mBD, zD, zBD, pD, pBD, hkq]
      ring
    · refine (p344_recBD N v (c + 4) hv (by omega) (by omega) s).trans ?_
      rw [zBD, mD, mBD]
      ring

theorem p344_E4 (N : ℕ) : ∀ c, 1 ≤ c → ∀ (v k : ℕ) (s : ℚ), k = c + 4 → 2 ≤ v → v + k = N →
    s = (c : ℚ) → p344_E N v k s = (7/6 : ℚ) * s + (35/12 : ℚ) * s^2 + (23/6 : ℚ) * s^3 + (25/12 : ℚ) * s^4 := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base =>
    intro v k s hk hv hN hs
    have hk' : k = 4 + 1 := by omega
    subst hk'
    have hs1 : s = 1 := by rw [hs]; norm_num
    subst hs1
    have e0 : (1:ℚ) - 1 = 0 := by norm_num
    obtain ⟨mA, mB, mD, mBD, mE⟩ := p344_Z4 N (v+1) (by omega) (by omega)
    obtain ⟨zA, zB⟩ := p344_AB3 N (1) (by omega) (v+1) (4) (1) (by omega) (by omega) (by omega) (by norm_num)
    obtain ⟨zD, zBD⟩ := p344_DBD3 N (1) (by omega) (v+1) (4) (1) (by omega) (by omega) (by omega) (by norm_num)
    obtain ⟨pD, pBD⟩ := p344_DBD2 N (2) (by omega) (v+1) (4) (1 + 1) (by omega) (by omega) (by omega) (by norm_num)
    have zE := p344_E3 N (1) (by omega) (v+1) (4) (1) (by omega) (by omega) (by omega) (by norm_num)
    refine (p344_recE N v 4 hv (by omega) (by omega) 1).trans ?_
    rw [e0, pD, mE, zA, zD, zE]
    norm_num
  | succ c hc ih =>
    intro v k s hk hv hN hs
    have hk' : k = c + 4 + 1 := by omega
    subst hk'
    have hsm : s - 1 = ((c : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hsp : s + 1 = ((c + 2 : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hkq : ((c + 4 : ℕ) : ℚ) = s - 1 + 4 := by rw [hs]; push_cast; ring
    have mE := ih (v+1) (c + 4) (s - 1) rfl (by omega) (by omega) hsm
    obtain ⟨zA, zB⟩ := p344_AB3 N (c + 1) (by omega) (v+1) (c + 4) (s) (by omega) (by omega) (by omega) (hs)
    obtain ⟨zD, zBD⟩ := p344_DBD3 N (c + 1) (by omega) (v+1) (c + 4) (s) (by omega) (by omega) (by omega) (hs)
    have zE := p344_E3 N (c + 1) (by omega) (v+1) (c + 4) (s) (by omega) (by omega) (by omega) (hs)
    obtain ⟨pD, pBD⟩ := p344_DBD2 N (c + 2) (by omega) (v+1) (c + 4) (s + 1) (by omega) (by omega) (by omega) (hsp)
    refine (p344_recE N v (c + 4) hv (by omega) (by omega) s).trans ?_
    rw [pD, mE, zA, zD, zE]
    ring

theorem p344_Z5 (N v : ℕ) (hv : 2 ≤ v) (hN : v + 5 = N) :
    p344_A N v 5 0 = 10 ∧ p344_B N v 5 0 = 0 ∧ p344_D N v 5 0 = 0 ∧ p344_BD N v 5 0 = 0 ∧ p344_E N v 5 0 = 4 := by
  obtain ⟨zA, zB, zD, zBD, zE⟩ := p344_Z4 N (v+1) (by omega) (by omega)
  obtain ⟨mA, mB, mD, mBD, mE⟩ := p344_neg N (v+1) 4 (0 - 1) (by norm_num)
  obtain ⟨pA, pB⟩ := p344_AB3 N (1) (by omega) (v+1) (4) (0 + 1) (by omega) (by omega) (by omega) (by norm_num)
  obtain ⟨pD, pBD⟩ := p344_DBD3 N (1) (by omega) (v+1) (4) (0 + 1) (by omega) (by omega) (by omega) (by norm_num)
  have pE := p344_E3 N (1) (by omega) (v+1) (4) (0 + 1) (by omega) (by omega) (by omega) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (p344_recA N v 4 hv (by omega) (by omega) 0).trans ?_
    rw [mA, mB, zA, zB, pA, pB]
    norm_num
  · refine (p344_recB N v 4 hv (by omega) (by omega) 0).trans ?_
    rw [zB, mA, mB]
    norm_num
  · refine (p344_recD N v 4 hv (by omega) (by omega) 0).trans ?_
    rw [mD, mBD, zD, zBD, pD, pBD]
    norm_num
  · refine (p344_recBD N v 4 hv (by omega) (by omega) 0).trans ?_
    rw [zBD, mD, mBD]
    norm_num
  · refine (p344_recE N v 4 hv (by omega) (by omega) 0).trans ?_
    rw [pD, mE, zA, zD, zE]
    norm_num

theorem p344_AB5 (N : ℕ) : ∀ c, 1 ≤ c → ∀ (v k : ℕ) (s : ℚ), k = c + 5 → 2 ≤ v → v + k = N →
    s = (c : ℚ) → p344_A N v k s = (-110 : ℚ) + (12163/30 : ℚ) * s + (-4993/12 : ℚ) * s^2 + (1471/4 : ℚ) * s^3 + (-1223/12 : ℚ) * s^4 + (2329/60 : ℚ) * s^5 ∧
      p344_B N v k s = (-240 : ℚ) + (21473/30 : ℚ) * s + (-3419/4 : ℚ) * s^2 + (6641/12 : ℚ) * s^3 + (-757/4 : ℚ) * s^4 + (2329/60 : ℚ) * s^5 := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base =>
    intro v k s hk hv hN hs
    have hk' : k = 5 + 1 := by omega
    subst hk'
    have hs1 : s = 1 := by rw [hs]; norm_num
    subst hs1
    have e0 : (1:ℚ) - 1 = 0 := by norm_num
    obtain ⟨mA, mB, mD, mBD, mE⟩ := p344_Z5 N (v+1) (by omega) (by omega)
    obtain ⟨zA, zB⟩ := p344_AB4 N (1) (by omega) (v+1) (5) (1) (by omega) (by omega) (by omega) (by norm_num)
    obtain ⟨pA, pB⟩ := p344_AB3 N (2) (by omega) (v+1) (5) (1 + 1) (by omega) (by omega) (by omega) (by norm_num)
    refine ⟨?_, ?_⟩
    · refine (p344_recA N v 5 hv (by omega) (by omega) 1).trans ?_
      rw [e0, mA, mB, zA, zB, pA, pB]
      norm_num
    · refine (p344_recB N v 5 hv (by omega) (by omega) 1).trans ?_
      rw [e0, zB, mA, mB]
      norm_num
  | succ c hc ih =>
    intro v k s hk hv hN hs
    have hk' : k = c + 5 + 1 := by omega
    subst hk'
    have hsm : s - 1 = ((c : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hsp : s + 1 = ((c + 2 : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hkq : ((c + 5 : ℕ) : ℚ) = s - 1 + 5 := by rw [hs]; push_cast; ring
    obtain ⟨mA, mB⟩ := ih (v+1) (c + 5) (s - 1) rfl (by omega) (by omega) hsm
    obtain ⟨zA, zB⟩ := p344_AB4 N (c + 1) (by omega) (v+1) (c + 5) (s) (by omega) (by omega) (by omega) (hs)
    obtain ⟨pA, pB⟩ := p344_AB3 N (c + 2) (by omega) (v+1) (c + 5) (s + 1) (by omega) (by omega) (by omega) (hsp)
    refine ⟨?_, ?_⟩
    · refine (p344_recA N v (c + 5) hv (by omega) (by omega) s).trans ?_
      rw [mA, mB, zA, zB, pA, pB, hkq]
      ring
    · refine (p344_recB N v (c + 5) hv (by omega) (by omega) s).trans ?_
      rw [zB, mA, mB]
      ring

theorem p344_DBD5 (N : ℕ) : ∀ c, 1 ≤ c → ∀ (v k : ℕ) (s : ℚ), k = c + 5 → 2 ≤ v → v + k = N →
    s = (c : ℚ) → p344_D N v k s = (-240 : ℚ) + (21473/30 : ℚ) * s + (-3419/4 : ℚ) * s^2 + (6641/12 : ℚ) * s^3 + (-757/4 : ℚ) * s^4 + (2329/60 : ℚ) * s^5 ∧
      p344_BD N v k s = (-480 : ℚ) + (41053/30 : ℚ) * s + (-18569/12 : ℚ) * s^2 + (3587/4 : ℚ) * s^3 + (-3319/12 : ℚ) * s^4 + (2329/60 : ℚ) * s^5 := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base =>
    intro v k s hk hv hN hs
    have hk' : k = 5 + 1 := by omega
    subst hk'
    have hs1 : s = 1 := by rw [hs]; norm_num
    subst hs1
    have e0 : (1:ℚ) - 1 = 0 := by norm_num
    obtain ⟨mA, mB, mD, mBD, mE⟩ := p344_Z5 N (v+1) (by omega) (by omega)
    obtain ⟨zD, zBD⟩ := p344_DBD4 N (1) (by omega) (v+1) (5) (1) (by omega) (by omega) (by omega) (by norm_num)
    obtain ⟨pD, pBD⟩ := p344_DBD3 N (2) (by omega) (v+1) (5) (1 + 1) (by omega) (by omega) (by omega) (by norm_num)
    refine ⟨?_, ?_⟩
    · refine (p344_recD N v 5 hv (by omega) (by omega) 1).trans ?_
      rw [e0, mD, mBD, zD, zBD, pD, pBD]
      norm_num
    · refine (p344_recBD N v 5 hv (by omega) (by omega) 1).trans ?_
      rw [e0, zBD, mD, mBD]
      norm_num
  | succ c hc ih =>
    intro v k s hk hv hN hs
    have hk' : k = c + 5 + 1 := by omega
    subst hk'
    have hsm : s - 1 = ((c : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hsp : s + 1 = ((c + 2 : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hkq : ((c + 5 : ℕ) : ℚ) = s - 1 + 5 := by rw [hs]; push_cast; ring
    obtain ⟨mD, mBD⟩ := ih (v+1) (c + 5) (s - 1) rfl (by omega) (by omega) hsm
    obtain ⟨zD, zBD⟩ := p344_DBD4 N (c + 1) (by omega) (v+1) (c + 5) (s) (by omega) (by omega) (by omega) (hs)
    obtain ⟨pD, pBD⟩ := p344_DBD3 N (c + 2) (by omega) (v+1) (c + 5) (s + 1) (by omega) (by omega) (by omega) (hsp)
    refine ⟨?_, ?_⟩
    · refine (p344_recD N v (c + 5) hv (by omega) (by omega) s).trans ?_
      rw [mD, mBD, zD, zBD, pD, pBD, hkq]
      ring
    · refine (p344_recBD N v (c + 5) hv (by omega) (by omega) s).trans ?_
      rw [zBD, mD, mBD]
      ring

theorem p344_E5 (N : ℕ) : ∀ c, 1 ≤ c → ∀ (v k : ℕ) (s : ℚ), k = c + 5 → 2 ≤ v → v + k = N →
    s = (c : ℚ) → p344_E N v k s = (4 : ℚ) + (188/15 : ℚ) * s + (59/3 : ℚ) * s^2 + (16 : ℚ) * s^3 + (25/3 : ℚ) * s^4 + (52/15 : ℚ) * s^5 := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base =>
    intro v k s hk hv hN hs
    have hk' : k = 5 + 1 := by omega
    subst hk'
    have hs1 : s = 1 := by rw [hs]; norm_num
    subst hs1
    have e0 : (1:ℚ) - 1 = 0 := by norm_num
    obtain ⟨mA, mB, mD, mBD, mE⟩ := p344_Z5 N (v+1) (by omega) (by omega)
    obtain ⟨zA, zB⟩ := p344_AB4 N (1) (by omega) (v+1) (5) (1) (by omega) (by omega) (by omega) (by norm_num)
    obtain ⟨zD, zBD⟩ := p344_DBD4 N (1) (by omega) (v+1) (5) (1) (by omega) (by omega) (by omega) (by norm_num)
    obtain ⟨pD, pBD⟩ := p344_DBD3 N (2) (by omega) (v+1) (5) (1 + 1) (by omega) (by omega) (by omega) (by norm_num)
    have zE := p344_E4 N (1) (by omega) (v+1) (5) (1) (by omega) (by omega) (by omega) (by norm_num)
    refine (p344_recE N v 5 hv (by omega) (by omega) 1).trans ?_
    rw [e0, pD, mE, zA, zD, zE]
    norm_num
  | succ c hc ih =>
    intro v k s hk hv hN hs
    have hk' : k = c + 5 + 1 := by omega
    subst hk'
    have hsm : s - 1 = ((c : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hsp : s + 1 = ((c + 2 : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hkq : ((c + 5 : ℕ) : ℚ) = s - 1 + 5 := by rw [hs]; push_cast; ring
    have mE := ih (v+1) (c + 5) (s - 1) rfl (by omega) (by omega) hsm
    obtain ⟨zA, zB⟩ := p344_AB4 N (c + 1) (by omega) (v+1) (c + 5) (s) (by omega) (by omega) (by omega) (hs)
    obtain ⟨zD, zBD⟩ := p344_DBD4 N (c + 1) (by omega) (v+1) (c + 5) (s) (by omega) (by omega) (by omega) (hs)
    have zE := p344_E4 N (c + 1) (by omega) (v+1) (c + 5) (s) (by omega) (by omega) (by omega) (hs)
    obtain ⟨pD, pBD⟩ := p344_DBD3 N (c + 2) (by omega) (v+1) (c + 5) (s + 1) (by omega) (by omega) (by omega) (hsp)
    refine (p344_recE N v (c + 5) hv (by omega) (by omega) s).trans ?_
    rw [pD, mE, zA, zD, zE]
    ring

theorem p344_Z6 (N v : ℕ) (hv : 2 ≤ v) (hN : v + 6 = N) :
    p344_A N v 6 0 = 66 ∧ p344_B N v 6 0 = 0 ∧ p344_D N v 6 0 = 0 ∧ p344_BD N v 6 0 = 0 ∧ p344_E N v 6 0 = 20 := by
  obtain ⟨zA, zB, zD, zBD, zE⟩ := p344_Z5 N (v+1) (by omega) (by omega)
  obtain ⟨mA, mB, mD, mBD, mE⟩ := p344_neg N (v+1) 5 (0 - 1) (by norm_num)
  obtain ⟨pA, pB⟩ := p344_AB4 N (1) (by omega) (v+1) (5) (0 + 1) (by omega) (by omega) (by omega) (by norm_num)
  obtain ⟨pD, pBD⟩ := p344_DBD4 N (1) (by omega) (v+1) (5) (0 + 1) (by omega) (by omega) (by omega) (by norm_num)
  have pE := p344_E4 N (1) (by omega) (v+1) (5) (0 + 1) (by omega) (by omega) (by omega) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (p344_recA N v 5 hv (by omega) (by omega) 0).trans ?_
    rw [mA, mB, zA, zB, pA, pB]
    norm_num
  · refine (p344_recB N v 5 hv (by omega) (by omega) 0).trans ?_
    rw [zB, mA, mB]
    norm_num
  · refine (p344_recD N v 5 hv (by omega) (by omega) 0).trans ?_
    rw [mD, mBD, zD, zBD, pD, pBD]
    norm_num
  · refine (p344_recBD N v 5 hv (by omega) (by omega) 0).trans ?_
    rw [zBD, mD, mBD]
    norm_num
  · refine (p344_recE N v 5 hv (by omega) (by omega) 0).trans ?_
    rw [pD, mE, zA, zD, zE]
    norm_num

theorem p344_E6 (N : ℕ) : ∀ c, 1 ≤ c → ∀ (v k : ℕ) (s : ℚ), k = c + 6 → 2 ≤ v → v + k = N →
    s = (c : ℚ) → p344_E N v k s = (20 : ℚ) + (1081/15 : ℚ) * s + (6239/60 : ℚ) * s^2 + (2303/24 : ℚ) * s^3 + (441/8 : ℚ) * s^4 + (679/40 : ℚ) * s^5 + (707/120 : ℚ) * s^6 := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base =>
    intro v k s hk hv hN hs
    have hk' : k = 6 + 1 := by omega
    subst hk'
    have hs1 : s = 1 := by rw [hs]; norm_num
    subst hs1
    have e0 : (1:ℚ) - 1 = 0 := by norm_num
    obtain ⟨mA, mB, mD, mBD, mE⟩ := p344_Z6 N (v+1) (by omega) (by omega)
    obtain ⟨zA, zB⟩ := p344_AB5 N (1) (by omega) (v+1) (6) (1) (by omega) (by omega) (by omega) (by norm_num)
    obtain ⟨zD, zBD⟩ := p344_DBD5 N (1) (by omega) (v+1) (6) (1) (by omega) (by omega) (by omega) (by norm_num)
    obtain ⟨pD, pBD⟩ := p344_DBD4 N (2) (by omega) (v+1) (6) (1 + 1) (by omega) (by omega) (by omega) (by norm_num)
    have zE := p344_E5 N (1) (by omega) (v+1) (6) (1) (by omega) (by omega) (by omega) (by norm_num)
    refine (p344_recE N v 6 hv (by omega) (by omega) 1).trans ?_
    rw [e0, pD, mE, zA, zD, zE]
    norm_num
  | succ c hc ih =>
    intro v k s hk hv hN hs
    have hk' : k = c + 6 + 1 := by omega
    subst hk'
    have hsm : s - 1 = ((c : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hsp : s + 1 = ((c + 2 : ℕ) : ℚ) := by rw [hs]; push_cast; ring
    have hkq : ((c + 6 : ℕ) : ℚ) = s - 1 + 6 := by rw [hs]; push_cast; ring
    have mE := ih (v+1) (c + 6) (s - 1) rfl (by omega) (by omega) hsm
    obtain ⟨zA, zB⟩ := p344_AB5 N (c + 1) (by omega) (v+1) (c + 6) (s) (by omega) (by omega) (by omega) (hs)
    obtain ⟨zD, zBD⟩ := p344_DBD5 N (c + 1) (by omega) (v+1) (c + 6) (s) (by omega) (by omega) (by omega) (hs)
    have zE := p344_E5 N (c + 1) (by omega) (v+1) (c + 6) (s) (by omega) (by omega) (by omega) (hs)
    obtain ⟨pD, pBD⟩ := p344_DBD4 N (c + 2) (by omega) (v+1) (c + 6) (s + 1) (by omega) (by omega) (by omega) (hsp)
    refine (p344_recE N v (c + 6) hv (by omega) (by omega) s).trans ?_
    rw [pD, mE, zA, zD, zE]
    ring


theorem p344_O_left1 (N x : ℕ) (hN : 4 ≤ N) (hx : x = 0 ∨ (1 + 1 ≤ x ∧ x < N)) :
    p344_O N (x, 1) = (if x = 1 + 1 then 1 else 0) + (if x = 0 then 1 else 0) := by
  rcases hx with h | h
  · rw [h, p344_O_val1 N 0 1 (by omega) (by omega) (by omega)]
    norm_num
  · by_cases h2 : x = 1 + 1
    · rw [h2, p344_O_val1 N (1+1) 1 (by omega) (by omega) (by omega)]
      norm_num
    · rw [p344_O_val0 N x 1 (by omega) (by omega) (by omega), if_neg h2, if_neg (by omega)]
      norm_num

theorem p344_O_right1 (N y : ℕ) (hN : 4 ≤ N) (hy : y = 0 ∨ (1 + 1 ≤ y ∧ y < N)) :
    p344_O N (1, y) = (if y = 1 + 1 then 1 else 0) + (if y = 0 then 1 else 0) := by
  rcases hy with h | h
  · rw [h, p344_O_val1 N 1 0 (by omega) (by omega) (by omega)]
    norm_num
  · by_cases h2 : y = 1 + 1
    · rw [h2, p344_O_val1 N 1 (1+1) (by omega) (by omega) (by omega)]
      norm_num
    · rw [p344_O_val0 N 1 y (by omega) (by omega) (by omega), if_neg h2, if_neg (by omega)]
      norm_num

/-- Sum over all insertions of the last guest `1` into `q`. -/
theorem p344_perq1 (N k : ℕ) (hN : 1 + 1 + k = N) (hk : 2 ≤ k) (q : List ℕ)
    (hq : q ∈ List.permutations' (List.range' (1+1) k)) (φ : ℚ → ℚ) :
    ((List.permutations'Aux 1 q).map (fun p => φ (p344_sQ N p))).sum
      = p344_M (fun u o w _ _ _ => φ (p344_sQ N q - o + u + w)) (k : ℚ)
          (p344_sQ N q) (p344_bQ (1+1) q) (p344_dQ N q) (p344_eQ (1+1) q) := by
  rw [← p344_master 1 k N (by omega) hN hk q hq]
  refine p344_fa2_sum _ _ _ _ _ (p344_ins 1 0 q 0) ?_
  intro p g hg hR
  obtain ⟨hx, hy, _⟩ := p344_valid_of_mem 1 k N hN (by omega) q hq g hg
  have h1 : p344_sQ N p = p344_sQ N q - p344_O N g + p344_U 1 g + p344_Z g := by
    simp only [p344_sQ, p344_gs]
    rw [hR, p344_O_left1 N g.1 (by omega) hx, p344_O_right1 N g.2 (by omega) hy]
    simp only [p344_U, p344_Z]
    ring
  simp only [h1]

theorem p344_algF (k s b d e K : ℚ) :
    p344_M (fun u o w _ _ _ => if s - o + u + w = K then (1:ℚ) else 0) k s b d e
    = (if s = K - 2 then e else 0) + 4 * (if s = K - 1 then 1 else 0) - (if s = K - 1 then b else 0)
      - (if s = K - 1 then d else 0) - 2 * (if s = K - 1 then e else 0)
      + (k + 1 - 4 - K) * (if s = K then 1 else 0) + (if s = K then e else 0)
      + 2 * (if s = K then b else 0) + 2 * (if s = K then d else 0)
      + (K + 1) * (if s = K + 1 then 1 else 0) - (if s = K + 1 then b else 0)
      - (if s = K + 1 then d else 0) := by
  simp only [p344_M, sub_zero, add_zero, sub_add_cancel]
  by_cases h0 : s = K
  · have h1 : ¬ (s + 1 = K) := by intro h; linarith
    have h2 : ¬ (s - 1 = K) := by intro h; linarith
    have h3 : ¬ (s + 1 + 1 = K) := by intro h; linarith
    have h4 : ¬ (s = K - 2) := by intro h; exact h3 (by linarith)
    have h5 : ¬ (s = K - 1) := by intro h; exact h1 (by linarith)
    have h6 : ¬ (s = K + 1) := by intro h; exact h2 (by linarith)
    simp only [if_pos h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]
    subst h0
    ring
  · by_cases h1 : s + 1 = K
    · have h2 : ¬ (s - 1 = K) := by intro h; linarith
      have h3 : ¬ (s + 1 + 1 = K) := by intro h; linarith
      have h4 : ¬ (s = K - 2) := by intro h; exact h3 (by linarith)
      have h5 : s = K - 1 := by linarith
      have h6 : ¬ (s = K + 1) := by intro h; exact h2 (by linarith)
      simp only [if_neg h0, if_pos h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5, if_neg h6]
      subst h1
      ring
    · by_cases h2 : s - 1 = K
      · have h3 : ¬ (s + 1 + 1 = K) := by intro h; linarith
        have h4 : ¬ (s = K - 2) := by intro h; exact h3 (by linarith)
        have h5 : ¬ (s = K - 1) := by intro h; exact h1 (by linarith)
        have h6 : s = K + 1 := by linarith
        simp only [if_neg h0, if_neg h1, if_pos h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
        subst h2
        ring
      · by_cases h3 : s + 1 + 1 = K
        · have h4 : s = K - 2 := by linarith
          have h5 : ¬ (s = K - 1) := by intro h; exact h1 (by linarith)
          have h6 : ¬ (s = K + 1) := by intro h; exact h2 (by linarith)
          simp only [if_neg h0, if_neg h1, if_neg h2, if_pos h3, if_pos h4, if_neg h5, if_neg h6]
          subst h3
          ring
        · have h4 : ¬ (s = K - 2) := by intro h; exact h3 (by linarith)
          have h5 : ¬ (s = K - 1) := by intro h; exact h1 (by linarith)
          have h6 : ¬ (s = K + 1) := by intro h; exact h2 (by linarith)
          simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]
          ring

/-- The last insertion: the number of all arrangements with `K` old pairs. -/
theorem p344_recF (N k : ℕ) (hN : 1 + 1 + k = N) (hk : 2 ≤ k) (K : ℚ) :
    p344_A N 1 (k+1) K = p344_E N (1+1) k (K - 2) + 4 * p344_A N (1+1) k (K - 1) - p344_B N (1+1) k (K - 1) - p344_D N (1+1) k (K - 1) - 2 * p344_E N (1+1) k (K - 1) + ((k:ℚ) + 1 - 4 - K) * p344_A N (1+1) k (K) + p344_E N (1+1) k (K) + 2 * p344_B N (1+1) k (K) + 2 * p344_D N (1+1) k (K) + (K + 1) * p344_A N (1+1) k (K + 1) - p344_B N (1+1) k (K + 1) - p344_D N (1+1) k (K + 1) := by
  simp only [p344_A, p344_B, p344_D, p344_BD, p344_E]
  rw [p344_step_sum]
  have hpt : ∀ q ∈ List.permutations' (List.range' (1+1) k),
      ((List.permutations'Aux 1 q).map (fun p => if p344_sQ N p = K then (fun _ => (1:ℚ)) p else 0)).sum
      = (if p344_sQ N q = K - 2 then p344_eQ (1+1) q else 0) + 4 * (if p344_sQ N q = K - 1 then (1:ℚ) else 0) - (if p344_sQ N q = K - 1 then p344_bQ (1+1) q else 0) - (if p344_sQ N q = K - 1 then p344_dQ N q else 0) - 2 * (if p344_sQ N q = K - 1 then p344_eQ (1+1) q else 0) + ((k:ℚ) + 1 - 4 - K) * (if p344_sQ N q = K then (1:ℚ) else 0) + (if p344_sQ N q = K then p344_eQ (1+1) q else 0) + 2 * (if p344_sQ N q = K then p344_bQ (1+1) q else 0) + 2 * (if p344_sQ N q = K then p344_dQ N q else 0) + (K + 1) * (if p344_sQ N q = K + 1 then (1:ℚ) else 0) - (if p344_sQ N q = K + 1 then p344_bQ (1+1) q else 0) - (if p344_sQ N q = K + 1 then p344_dQ N q else 0) := by
    intro q hq
    exact (p344_perq1 N k hN hk q hq (fun σ => if σ = K then 1 else 0)).trans (p344_algF _ _ _ _ _ _)
  rw [List.map_congr_left hpt]
  simp only [p344_W]
  generalize List.permutations' (List.range' (1+1) k) = L
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    ring
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

theorem p344_shared_eq (N : ℕ) (p : List ℕ) :
    ((OMA.S_oeis_a326411.shared N p : ℕ) : ℚ) = p344_sQ N p := by
  unfold OMA.S_oeis_a326411.shared p344_sQ p344_gs p344_G
  generalize (0 :: p).zip (p ++ [0]) = L
  induction L with
  | nil => simp only [List.countP_nil, List.map_nil, List.sum_nil, Nat.cast_zero]
  | cons a L ih =>
    by_cases h : OMA.S_oeis_a326411.oldPair N a.1 a.2 = true
    · rw [List.countP_cons_of_pos (p := fun ab => OMA.S_oeis_a326411.oldPair N ab.1 ab.2) (a := a)
        (l := L) h, List.map_cons, List.sum_cons, ← ih]
      have h1 : p344_O N a = 1 := if_pos h
      rw [h1]
      push_cast
      ring
    · rw [List.countP_cons_of_neg (p := fun ab => OMA.S_oeis_a326411.oldPair N ab.1 ab.2) (a := a)
        (l := L) h, List.map_cons, List.sum_cons, ← ih]
      have h1 : p344_O N a = 0 := if_neg h
      rw [h1]
      ring

theorem p344_A_count (N v k K : ℕ) :
    p344_A N v k (K : ℚ) = (((List.permutations' (List.range' v k)).countP
      (fun p => decide (OMA.S_oeis_a326411.shared N p = K)) : ℕ) : ℚ) := by
  unfold p344_A p344_W
  generalize List.permutations' (List.range' v k) = L
  induction L with
  | nil => simp only [List.countP_nil, List.map_nil, List.sum_nil, Nat.cast_zero]
  | cons a L ih =>
    by_cases h : OMA.S_oeis_a326411.shared N a = K
    · have h1 : p344_sQ N a = (K : ℚ) := by rw [← p344_shared_eq, h]
      rw [List.countP_cons_of_pos (p := fun p => decide (OMA.S_oeis_a326411.shared N p = K)) (a := a)
        (l := L) (decide_eq_true h), List.map_cons, List.sum_cons, ih, if_pos h1]
      push_cast
      ring
    · have h1 : ¬ (p344_sQ N a = (K : ℚ)) := by
        intro e
        rw [← p344_shared_eq] at e
        exact h (Nat.cast_injective e)
      rw [List.countP_cons_of_neg (p := fun p => decide (OMA.S_oeis_a326411.shared N p = K)) (a := a)
        (l := L) (fun hd => h (of_decide_eq_true hd)), List.map_cons, List.sum_cons, ih, if_neg h1]
      ring

theorem p344_old_symm (N a b : ℕ) :
    OMA.S_oeis_a326411.oldPair N a b = OMA.S_oeis_a326411.oldPair N b a := by
  unfold OMA.S_oeis_a326411.oldPair
  exact decide_eq_decide.mpr or_comm

theorem p344_shared_reverse (N : ℕ) (p : List ℕ) :
    OMA.S_oeis_a326411.shared N p.reverse = OMA.S_oeis_a326411.shared N p := by
  unfold OMA.S_oeis_a326411.shared
  have e1 : 0 :: p.reverse = (p ++ [0]).reverse := by
    rw [List.reverse_append]
    rfl
  have e2 : p.reverse ++ [0] = (0 :: p).reverse := by rw [List.reverse_cons]
  have e3 : List.zip (p ++ [0]).reverse (0 :: p).reverse = (List.zip (p ++ [0]) (0 :: p)).reverse := by
    unfold List.zip
    exact (List.reverse_zipWith (by
      rw [List.length_cons, List.length_append, List.length_singleton])).symm
  rw [e1, e2, e3, List.countP_reverse, ← List.zip_swap, List.countP_map]
  apply List.countP_congr
  intro ab _
  simp only [Function.comp, Prod.fst_swap, Prod.snd_swap]
  rw [p344_old_symm]

theorem p344_countP_split {α : Type} (P Q Q' : α → Bool) : ∀ L : List α,
    (∀ p ∈ L, (P p = true ↔ (Q p = true ∨ Q' p = true)) ∧ ¬ (Q p = true ∧ Q' p = true)) →
    L.countP P = L.countP Q + L.countP Q' := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons a L ih =>
    intro h
    have ha := h a List.mem_cons_self
    rw [List.countP_cons, List.countP_cons, List.countP_cons,
      ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    obtain ⟨h1, h2⟩ := ha
    by_cases hQ : Q a = true
    · have hP : P a = true := h1.mpr (Or.inl hQ)
      have hQ' : ¬ (Q' a = true) := fun h => h2 ⟨hQ, h⟩
      rw [if_pos hP, if_pos hQ, if_neg hQ']
      omega
    · by_cases hQ' : Q' a = true
      · have hP : P a = true := h1.mpr (Or.inr hQ')
        rw [if_pos hP, if_neg hQ, if_pos hQ']
        omega
      · have hP : ¬ (P a = true) := fun h => (h1.mp h).elim hQ hQ'
        rw [if_neg hP, if_neg hQ, if_neg hQ']
        omega

theorem p344_head_ne_last (p : List ℕ) (hnd : p.Nodup) (hl : 2 ≤ p.length) :
    p.headD 0 ≠ p.getLastD 0 := by
  match p, hnd, hl with
  | a :: b :: t, hnd, _ =>
    have h1 : (a :: b :: t).getLastD 0 = (b :: t).getLast (List.cons_ne_nil _ _) := rfl
    have h2 : (b :: t).getLast (List.cons_ne_nil _ _) ∈ b :: t := List.getLast_mem _
    have h3 : a ∉ b :: t := (List.nodup_cons.mp hnd).1
    rw [h1]
    intro h
    apply h3
    have h4 : (a :: b :: t).headD 0 = a := rfl
    rw [h4] at h
    rw [h]
    exact h2

/-- Reflection: exactly half of the arrangements have the smaller neighbour of `0` first. -/
theorem p344_half (l : List ℕ) (hl : l.Nodup) (hlen : 2 ≤ l.length) (P : List ℕ → Bool)
    (hP : ∀ p, P p.reverse = P p) :
    2 * (List.permutations' l).countP (fun p => decide (p.headD 0 < p.getLastD 0) && P p)
      = (List.permutations' l).countP P := by
  have hnd2 : (List.permutations' l).Nodup :=
    (List.permutations_perm_permutations' l).nodup_iff.mp (List.nodup_permutations l hl)
  have hnd1 : ((List.permutations' l).map List.reverse).Nodup :=
    hnd2.map List.reverse_injective
  have hperm : ((List.permutations' l).map List.reverse).Perm (List.permutations' l) := by
    refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr ?_
    intro p
    simp only [List.mem_map, List.mem_permutations']
    constructor
    · rintro ⟨p', hp', rfl⟩
      exact (List.reverse_perm p').trans hp'
    · intro hp
      exact ⟨p.reverse, (List.reverse_perm p).trans hp, List.reverse_reverse p⟩
  have h1 := hperm.countP_eq (fun p => decide (p.headD 0 < p.getLastD 0) && P p)
  rw [List.countP_map] at h1
  have h2 : (List.permutations' l).countP
        ((fun p => decide (p.headD 0 < p.getLastD 0) && P p) ∘ List.reverse)
      = (List.permutations' l).countP (fun p => decide (p.getLastD 0 < p.headD 0) && P p) := by
    apply List.countP_congr
    intro p _
    have e1 : p.reverse.headD 0 = p.getLastD 0 := by
      rw [List.headD_eq_head?_getD, List.getLastD_eq_getLast?, List.head?_reverse]
    have e2 : p.reverse.getLastD 0 = p.headD 0 := by
      rw [List.headD_eq_head?_getD, List.getLastD_eq_getLast?, List.getLast?_reverse]
    simp only [Function.comp, e1, e2, hP]
  have h3 := p344_countP_split P (fun p => decide (p.headD 0 < p.getLastD 0) && P p)
    (fun p => decide (p.getLastD 0 < p.headD 0) && P p) (List.permutations' l) (by
      intro p hp
      have hpp : p.Perm l := List.mem_permutations'.mp hp
      have hne := p344_head_ne_last p (hpp.nodup_iff.mpr hl) (by rw [hpp.length_eq]; exact hlen)
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · constructor
        · intro h
          rcases Nat.lt_or_gt_of_ne hne with h' | h'
          · exact Or.inl ⟨h', h⟩
          · exact Or.inr ⟨h', h⟩
        · rintro (h | h)
          · exact h.2
          · exact h.2
      · rintro ⟨h, h'⟩
        omega)
  rw [h3, ← h2, h1]
  ring

theorem p344_table_eq (k K : ℕ) :
    2 * ((OMA.S_oeis_a326411.table (k+3) K : ℕ) : ℚ) = p344_A (k+3) 1 (k+2) (K : ℚ) := by
  rw [p344_A_count]
  have hr : (List.range (k+3-1)).map (· + 1) = List.range' 1 (k+2) := by
    rw [List.range'_eq_map_range]
    exact List.map_congr_left (fun x _ => Nat.add_comm x 1)
  have ht : OMA.S_oeis_a326411.table (k+3) K = (List.permutations' (List.range' 1 (k+2))).countP
      (fun p => decide (p.headD 0 < p.getLastD 0) && decide (OMA.S_oeis_a326411.shared (k+3) p = K)) := by
    unfold OMA.S_oeis_a326411.table
    rw [if_neg (by omega), hr, List.countP_eq_length_filter]
  have hh := p344_half (List.range' 1 (k+2)) List.nodup_range' (by rw [List.length_range']; omega)
    (fun p => decide (OMA.S_oeis_a326411.shared (k+3) p = K)) (by
      intro p
      rw [p344_shared_reverse])
  rw [ht, ← hh]
  push_cast
  ring

theorem p344_diag4 (m : ℕ) : ((OMA.S_oeis_a326411.table (m+6+4) (m+6) : ℕ) : ℚ)
    = OMA.S_oeis_a326411.fourth ((m+6 : ℕ) : ℚ) := by
  have h1 : 2 * ((OMA.S_oeis_a326411.table (m+6+4) (m+6) : ℕ) : ℚ)
      = p344_A (m+6+4) 1 (m+8+1) ((m+6 : ℕ) : ℚ) := p344_table_eq (m+7) (m+6)
  have h2 := p344_recF (m+6+4) (m+8) (by omega) (by omega) ((m+6 : ℕ) : ℚ)
  have e0 := p344_E4 (m+6+4) (m+4) (by omega) (1+1) (m+8) (((m+6 : ℕ) : ℚ) - 2) (by omega) (by omega) (by omega) (by push_cast; ring)
  obtain ⟨a1, b1⟩ := p344_AB3 (m+6+4) (m+5) (by omega) (1+1) (m+8) (((m+6 : ℕ) : ℚ) - 1) (by omega) (by omega) (by omega) (by push_cast; ring)
  obtain ⟨d1, _⟩ := p344_DBD3 (m+6+4) (m+5) (by omega) (1+1) (m+8) (((m+6 : ℕ) : ℚ) - 1) (by omega) (by omega) (by omega) (by push_cast; ring)
  have e1 := p344_E3 (m+6+4) (m+5) (by omega) (1+1) (m+8) (((m+6 : ℕ) : ℚ) - 1) (by omega) (by omega) (by omega) (by push_cast; ring)
  obtain ⟨a2, b2⟩ := p344_AB2 (m+6+4) (m+6) (by omega) (1+1) (m+8) (((m+6 : ℕ) : ℚ)) (by omega) (by omega) (by omega) (rfl)
  obtain ⟨d2, _⟩ := p344_DBD2 (m+6+4) (m+6) (by omega) (1+1) (m+8) (((m+6 : ℕ) : ℚ)) (by omega) (by omega) (by omega) (rfl)
  have e2 := p344_E2 (m+6+4) (m+6) (by omega) (1+1) (m+8) (((m+6 : ℕ) : ℚ)) (by omega) (by omega) (by omega) (rfl)
  obtain ⟨a3, b3⟩ := p344_AB1 (m+6+4) (m+7) (by omega) (1+1) (m+8) (((m+6 : ℕ) : ℚ) + 1) (by omega) (by omega) (by omega) (by push_cast; ring)
  obtain ⟨d3, _⟩ := p344_DBD1 (m+6+4) (m+7) (by omega) (1+1) (m+8) (((m+6 : ℕ) : ℚ) + 1) (by omega) (by omega) (by omega) (by push_cast; ring)
  rw [e0, a1, b1, d1, e1, a2, e2, b2, d2, a3, b3, d3] at h2
  rw [h2] at h1
  unfold OMA.S_oeis_a326411.fourth
  push_cast at h1 ⊢
  linear_combination (1/2 : ℚ) * h1

theorem p344_diag5 (m : ℕ) : ((OMA.S_oeis_a326411.table (m+6+5) (m+6) : ℕ) : ℚ)
    = OMA.S_oeis_a326411.fifth ((m+6 : ℕ) : ℚ) := by
  have h1 : 2 * ((OMA.S_oeis_a326411.table (m+6+5) (m+6) : ℕ) : ℚ)
      = p344_A (m+6+5) 1 (m+9+1) ((m+6 : ℕ) : ℚ) := p344_table_eq (m+8) (m+6)
  have h2 := p344_recF (m+6+5) (m+9) (by omega) (by omega) ((m+6 : ℕ) : ℚ)
  have e0 := p344_E5 (m+6+5) (m+4) (by omega) (1+1) (m+9) (((m+6 : ℕ) : ℚ) - 2) (by omega) (by omega) (by omega) (by push_cast; ring)
  obtain ⟨a1, b1⟩ := p344_AB4 (m+6+5) (m+5) (by omega) (1+1) (m+9) (((m+6 : ℕ) : ℚ) - 1) (by omega) (by omega) (by omega) (by push_cast; ring)
  obtain ⟨d1, _⟩ := p344_DBD4 (m+6+5) (m+5) (by omega) (1+1) (m+9) (((m+6 : ℕ) : ℚ) - 1) (by omega) (by omega) (by omega) (by push_cast; ring)
  have e1 := p344_E4 (m+6+5) (m+5) (by omega) (1+1) (m+9) (((m+6 : ℕ) : ℚ) - 1) (by omega) (by omega) (by omega) (by push_cast; ring)
  obtain ⟨a2, b2⟩ := p344_AB3 (m+6+5) (m+6) (by omega) (1+1) (m+9) (((m+6 : ℕ) : ℚ)) (by omega) (by omega) (by omega) (rfl)
  obtain ⟨d2, _⟩ := p344_DBD3 (m+6+5) (m+6) (by omega) (1+1) (m+9) (((m+6 : ℕ) : ℚ)) (by omega) (by omega) (by omega) (rfl)
  have e2 := p344_E3 (m+6+5) (m+6) (by omega) (1+1) (m+9) (((m+6 : ℕ) : ℚ)) (by omega) (by omega) (by omega) (rfl)
  obtain ⟨a3, b3⟩ := p344_AB2 (m+6+5) (m+7) (by omega) (1+1) (m+9) (((m+6 : ℕ) : ℚ) + 1) (by omega) (by omega) (by omega) (by push_cast; ring)
  obtain ⟨d3, _⟩ := p344_DBD2 (m+6+5) (m+7) (by omega) (1+1) (m+9) (((m+6 : ℕ) : ℚ) + 1) (by omega) (by omega) (by omega) (by push_cast; ring)
  rw [e0, a1, b1, d1, e1, a2, e2, b2, d2, a3, b3, d3] at h2
  rw [h2] at h1
  unfold OMA.S_oeis_a326411.fifth
  push_cast at h1 ⊢
  linear_combination (1/2 : ℚ) * h1

theorem p344_diag6 (m : ℕ) : ((OMA.S_oeis_a326411.table (m+6+6) (m+6) : ℕ) : ℚ)
    = OMA.S_oeis_a326411.sixth ((m+6 : ℕ) : ℚ) := by
  have h1 : 2 * ((OMA.S_oeis_a326411.table (m+6+6) (m+6) : ℕ) : ℚ)
      = p344_A (m+6+6) 1 (m+10+1) ((m+6 : ℕ) : ℚ) := p344_table_eq (m+9) (m+6)
  have h2 := p344_recF (m+6+6) (m+10) (by omega) (by omega) ((m+6 : ℕ) : ℚ)
  have e0 := p344_E6 (m+6+6) (m+4) (by omega) (1+1) (m+10) (((m+6 : ℕ) : ℚ) - 2) (by omega) (by omega) (by omega) (by push_cast; ring)
  obtain ⟨a1, b1⟩ := p344_AB5 (m+6+6) (m+5) (by omega) (1+1) (m+10) (((m+6 : ℕ) : ℚ) - 1) (by omega) (by omega) (by omega) (by push_cast; ring)
  obtain ⟨d1, _⟩ := p344_DBD5 (m+6+6) (m+5) (by omega) (1+1) (m+10) (((m+6 : ℕ) : ℚ) - 1) (by omega) (by omega) (by omega) (by push_cast; ring)
  have e1 := p344_E5 (m+6+6) (m+5) (by omega) (1+1) (m+10) (((m+6 : ℕ) : ℚ) - 1) (by omega) (by omega) (by omega) (by push_cast; ring)
  obtain ⟨a2, b2⟩ := p344_AB4 (m+6+6) (m+6) (by omega) (1+1) (m+10) (((m+6 : ℕ) : ℚ)) (by omega) (by omega) (by omega) (rfl)
  obtain ⟨d2, _⟩ := p344_DBD4 (m+6+6) (m+6) (by omega) (1+1) (m+10) (((m+6 : ℕ) : ℚ)) (by omega) (by omega) (by omega) (rfl)
  have e2 := p344_E4 (m+6+6) (m+6) (by omega) (1+1) (m+10) (((m+6 : ℕ) : ℚ)) (by omega) (by omega) (by omega) (rfl)
  obtain ⟨a3, b3⟩ := p344_AB3 (m+6+6) (m+7) (by omega) (1+1) (m+10) (((m+6 : ℕ) : ℚ) + 1) (by omega) (by omega) (by omega) (by push_cast; ring)
  obtain ⟨d3, _⟩ := p344_DBD3 (m+6+6) (m+7) (by omega) (1+1) (m+10) (((m+6 : ℕ) : ℚ) + 1) (by omega) (by omega) (by omega) (by push_cast; ring)
  rw [e0, a1, b1, d1, e1, a2, e2, b2, d2, a3, b3, d3] at h2
  rw [h2] at h1
  unfold OMA.S_oeis_a326411.sixth
  push_cast at h1 ⊢
  linear_combination (1/2 : ℚ) * h1

end OeisA326411Corrected

open OMA.S_oeis_a326411 OeisA326411Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a326411.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    exact p344_diag4 m
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    exact p344_diag5 m
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    exact p344_diag6 m
