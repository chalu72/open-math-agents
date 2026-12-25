import OMAStatements.S_oeis_a002294

import Mathlib

/-!
# OEIS A002294: the 4-uniform words on [n] avoiding 231 and 221 are counted by binomial(5n, n)/(4n + 1)

After reversing the alphabet (letter c becomes n − 1 − c) and passing to lists of natural numbers
(`p336_transfer`), avoiding both patterns means: no positions i < j < k with l_j ≤ l_i < l_k.
Let U(n, r, b) be the number of such words in which every letter < n occurs four times, the letter n occurs
r times, and the first b letters are strictly increasing and < n (`p336_Good`). Inserting one more copy of n at
position b, as the new first copy, keeps the word avoiding exactly when the first b letters are strictly
increasing and < n (`p336_decomp`, `p336_insert`). This gives
  U(n, r + 1, b) = U(n, r + 1, b + 1) + U(n, r, b),  U(n + 1, 0, b + 1) = U(n, 4, b),  U(n + 1, 0, 0) = U(n, 4, 0),
  U(n, r, b) = 0 for b > n,  U(0, 0, 0) = 1
(`p336_U_rec`, `p336_U_next`, `p336_U_next0`, `p336_U_zero`, `p336_U_base`). By Pascal's rule (`p336_G_pascal`,
`p336_closed`), U(n, r, b) = C(4n + r + k, k) − 4·C(4n + r + k, k − 1) with k = n − b, computed in ℤ. Hence
count n = U(n, 0, 0) = C(5n, n) − 4·C(5n, n − 1), and count n · (4n + 1) = C(5n, n) (`p336_arith`).
-/

namespace OeisA002294Corrected
open OMA.S_oeis_a002294

/-! ### M4: arithmetic -/

/-- Ballot-type numbers `C(m,k) - 4 C(m,k-1)` (with value `1` at `k = 0`). -/
def p336_G (m : ℕ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => (m.choose (k + 1) : ℤ) - 4 * (m.choose k : ℤ)

theorem p336_G_zero (m : ℕ) : p336_G m 0 = 1 := rfl

theorem p336_G_succ (m k : ℕ) :
    p336_G m (k + 1) = (m.choose (k + 1) : ℤ) - 4 * (m.choose k : ℤ) := rfl

theorem p336_G_pascal (m k : ℕ) :
    p336_G (m + 1) (k + 1) = p336_G m (k + 1) + p336_G m k := by
  cases k with
  | zero =>
    rw [p336_G_succ, p336_G_succ, p336_G_zero, Nat.zero_add, Nat.choose_one_right,
      Nat.choose_one_right, Nat.choose_zero_right, Nat.choose_zero_right]
    push_cast
    ring
  | succ j =>
    rw [p336_G_succ, p336_G_succ, p336_G_succ, Nat.choose_succ_succ m (j + 1),
      Nat.choose_succ_succ m j]
    push_cast
    ring

theorem p336_G_bdry (n : ℕ) : p336_G (5 * n + 4) (n + 1) = 0 := by
  have h := Nat.choose_succ_right_eq (5 * n + 4) n
  have h2 : 5 * n + 4 - n = 4 * (n + 1) := by omega
  rw [h2] at h
  have h3 : (5 * n + 4).choose (n + 1) = 4 * (5 * n + 4).choose n := by
    have h4 : (5 * n + 4).choose (n + 1) * (n + 1) = (4 * (5 * n + 4).choose n) * (n + 1) := by
      rw [h]
      ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) h4
  rw [p336_G_succ, h3]
  push_cast
  ring

theorem p336_closed_step (U : ℕ → ℕ → ℕ → ℕ) (hz : ∀ n r b, n < b → U n r b = 0)
    (hr : ∀ n r b, U n (r + 1) b = U n (r + 1) (b + 1) + U n r b) (n r : ℕ)
    (ih : ∀ k b, b + k = n → (U n r b : ℤ) = p336_G (4 * n + r + k) k) :
    ∀ k b, b + k = n → (U n (r + 1) b : ℤ) = p336_G (4 * n + (r + 1) + k) k := by
  intro k
  induction k with
  | zero =>
    intro b hb
    have hb' : b = n := by omega
    subst hb'
    rw [hr b r b, hz b (r + 1) (b + 1) (Nat.lt_succ_self b), Nat.zero_add, ih 0 b hb,
      p336_G_zero, p336_G_zero]
  | succ k ihk =>
    intro b hb
    have e1 : 4 * n + (r + 1) + (k + 1) = (4 * n + r + (k + 1)) + 1 := by omega
    have e2 : 4 * n + (r + 1) + k = 4 * n + r + (k + 1) := by omega
    rw [hr n r b, Nat.cast_add, ihk (b + 1) (by omega), ih (k + 1) b hb, e1, e2, p336_G_pascal]
    ring

theorem p336_closed (U : ℕ → ℕ → ℕ → ℕ) (h0 : U 0 0 0 = 1)
    (hz : ∀ n r b, n < b → U n r b = 0)
    (hr : ∀ n r b, U n (r + 1) b = U n (r + 1) (b + 1) + U n r b)
    (hn : ∀ n b, U (n + 1) 0 (b + 1) = U n 4 b)
    (hn0 : ∀ n, U (n + 1) 0 0 = U n 4 0) :
    ∀ n r k b, b + k = n → (U n r b : ℤ) = p336_G (4 * n + r + k) k := by
  intro n
  induction n with
  | zero =>
    intro r
    induction r with
    | zero =>
      intro k b h
      have hk : k = 0 := by omega
      have hb : b = 0 := by omega
      subst hk
      subst hb
      rw [h0, p336_G_zero]
      rfl
    | succ r ihr => exact p336_closed_step U hz hr 0 r ihr
  | succ n ihn =>
    intro r
    induction r with
    | zero =>
      intro k b h
      cases b with
      | zero =>
        have hk : k = n + 1 := by omega
        subst hk
        have e1 : 4 * (n + 1) + 0 + (n + 1) = (5 * n + 4) + 1 := by omega
        have e2 : 4 * n + 4 + n = 5 * n + 4 := by omega
        rw [hn0 n, ihn 4 n 0 (by omega), e1, e2, p336_G_pascal, p336_G_bdry]
        ring
      | succ b' =>
        have e1 : 4 * (n + 1) + 0 + k = 4 * n + 4 + k := by omega
        rw [hn n b', ihn 4 k b' (by omega), e1]
    | succ r ihr => exact p336_closed_step U hz hr (n + 1) r ihr

theorem p336_arith (U : ℕ → ℕ → ℕ → ℕ) (h0 : U 0 0 0 = 1)
    (hz : ∀ n r b, n < b → U n r b = 0)
    (hr : ∀ n r b, U n (r + 1) b = U n (r + 1) (b + 1) + U n r b)
    (hn : ∀ n b, U (n + 1) 0 (b + 1) = U n 4 b)
    (hn0 : ∀ n, U (n + 1) 0 0 = U n 4 0) :
    ∀ n, U n 0 0 * (4 * n + 1) = (5 * n).choose n := by
  intro n
  have h := p336_closed U h0 hz hr hn hn0 n 0 n 0 (by omega)
  have e : 4 * n + 0 + n = 5 * n := by omega
  rw [e] at h
  cases n with
  | zero =>
    rw [h0]
    rfl
  | succ j =>
    rw [p336_G_succ] at h
    have hc := Nat.choose_succ_right_eq (5 * (j + 1)) j
    have e2 : 5 * (j + 1) - j = 4 * (j + 1) + 1 := by omega
    rw [e2] at hc
    have hc' : ((5 * (j + 1)).choose (j + 1) : ℤ) * ((j : ℤ) + 1)
        = ((5 * (j + 1)).choose j : ℤ) * (4 * ((j : ℤ) + 1) + 1) := by
      exact_mod_cast hc
    have h5 : ((U (j + 1) 0 0 * (4 * (j + 1) + 1) : ℕ) : ℤ)
        = (((5 * (j + 1)).choose (j + 1) : ℕ) : ℤ) := by
      push_cast
      rw [h]
      linear_combination (4 : ℤ) * hc'
    exact_mod_cast h5

/-! ### M2: words as lists -/

/-- No positions `i < j < k` with `l j ≤ l i < l k` (the two patterns after reversing the
letter order). -/
def p336_Av (l : List ℕ) : Prop :=
  List.Triplewise (fun a b c => ¬ (b ≤ a ∧ a < c)) l

/-- Letters `< n` occur 4 times, the letter `n` occurs `r` times, nothing else occurs. -/
def p336_P (n r : ℕ) (l : List ℕ) : Prop :=
  (∀ c, List.count c l = if c < n then 4 else if c = n then r else 0) ∧ p336_Av l

/-- The first `b` letters are strictly increasing and `< n`. -/
def p336_Good (n b : ℕ) (l : List ℕ) : Prop :=
  b ≤ l.length ∧ List.Pairwise (fun x y => x < y) (List.take b l) ∧ ∀ x ∈ List.take b l, x < n

theorem p336_KL (n : ℕ) (A B : List ℕ) (hA : ∀ x ∈ A, x < n) (hB : ∀ x ∈ B, x ≤ n) :
    p336_Av (A ++ n :: B) ↔ p336_Av (A ++ B) ∧ List.Pairwise (fun x y => x < y) A := by
  unfold p336_Av
  rw [List.triplewise_append, List.triplewise_append, List.triplewise_cons]
  constructor
  · rintro ⟨h1, ⟨_, h3⟩, h4, h5⟩
    refine ⟨⟨h1, h3, fun a ha => (List.pairwise_cons.mp (h4 a ha)).2,
      fun a ha => h5 a (List.mem_cons_of_mem _ ha)⟩, ?_⟩
    have h6 := h5 n List.mem_cons_self
    exact h6.imp_of_mem (fun {x y} hx _ h => Nat.lt_of_not_le (fun hle => h ⟨hle, hA x hx⟩))
  · rintro ⟨⟨h1, h3, h4, h5⟩, h6⟩
    refine ⟨h1, ⟨?_, h3⟩, ?_, ?_⟩
    · exact List.pairwise_of_forall_mem_list
        (fun b _ c hc h => absurd h.2 (Nat.not_lt.mpr (hB c hc)))
    · intro a ha
      exact List.pairwise_cons.mpr
        ⟨fun c _ h => absurd h.1 (Nat.not_le.mpr (hA a ha)), h4 a ha⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact h6.imp (fun {x y} hxy h => absurd h.1 (Nat.not_le.mpr hxy))
      · exact h5 a ha'

theorem p336_GC1 (n b : ℕ) (A B : List ℕ) (hA : ∀ x ∈ A, x < n)
    (hs : List.Pairwise (fun x y => x < y) A) :
    p336_Good n b (A ++ n :: B) ↔ b ≤ A.length := by
  unfold p336_Good
  constructor
  · rintro ⟨_, _, h3⟩
    by_contra hlt
    obtain ⟨d, rfl⟩ : ∃ d, b = A.length + (d + 1) := ⟨b - A.length - 1, by omega⟩
    have hmem : n ∈ List.take (A.length + (d + 1)) (A ++ n :: B) := by
      rw [List.take_length_add_append, List.take_succ_cons]
      exact List.mem_append_right _ List.mem_cons_self
    exact absurd (h3 n hmem) (Nat.lt_irrefl n)
  · intro hb
    have ht : List.take b (A ++ n :: B) = List.take b A := List.take_append_of_le_length hb
    rw [ht]
    refine ⟨?_, hs.sublist (List.take_sublist b A), fun x hx => hA x (List.mem_of_mem_take hx)⟩
    rw [List.length_append]
    omega

theorem p336_GC2 (n b : ℕ) (A B : List ℕ) (hA : ∀ x ∈ A, x < n)
    (hs : List.Pairwise (fun x y => x < y) A) (hB : ∀ x ∈ B, x ≤ n) :
    p336_Good (n + 1) b (A ++ n :: B) ↔ b ≤ A.length + 1 := by
  unfold p336_Good
  constructor
  · rintro ⟨h1, h2, _⟩
    by_contra hlt
    obtain ⟨d, rfl⟩ : ∃ d, b = A.length + (d + 2) := ⟨b - A.length - 2, by omega⟩
    cases B with
    | nil =>
      rw [List.length_append, List.length_cons, List.length_nil] at h1
      omega
    | cons x B' =>
      rw [List.take_length_add_append, List.take_succ_cons, List.take_succ_cons] at h2
      have h4 := (List.pairwise_append.mp h2).2.1
      have h5 : n < x := (List.pairwise_cons.mp h4).1 x List.mem_cons_self
      have h6 : x ≤ n := hB x List.mem_cons_self
      omega
  · intro hb
    have e : A ++ n :: B = (A ++ [n]) ++ B := List.append_cons A n B
    have hl : b ≤ (A ++ [n]).length := by
      rw [List.length_append, List.length_singleton]
      exact hb
    have ht : List.take b (A ++ n :: B) = List.take b (A ++ [n]) := by
      rw [e]
      exact List.take_append_of_le_length hl
    have hs' : List.Pairwise (fun x y => x < y) (A ++ [n]) := by
      rw [List.pairwise_append]
      refine ⟨hs, List.pairwise_singleton _ _, ?_⟩
      intro a ha c hc
      rw [List.mem_singleton] at hc
      rw [hc]
      exact hA a ha
    rw [ht]
    refine ⟨?_, hs'.sublist (List.take_sublist b _), ?_⟩
    · rw [List.length_append, List.length_cons]
      omega
    · intro x hx
      rcases List.mem_append.mp (List.mem_of_mem_take hx) with h | h
      · exact Nat.lt_succ_of_lt (hA x h)
      · rw [List.mem_singleton] at h
        omega

theorem p336_Good_mono (n b b' : ℕ) (l : List ℕ) (hbb : b ≤ b') (h : p336_Good n b' l) :
    p336_Good n b l := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨le_trans hbb h1, h2.sublist (List.take_sublist_take_left hbb),
    fun x hx => h3 x (List.take_subset_take_left l hbb hx)⟩

theorem p336_Good_zero (n : ℕ) (l : List ℕ) : p336_Good n 0 l := by
  refine ⟨Nat.zero_le _, ?_, ?_⟩
  · rw [List.take_zero]
    exact List.Pairwise.nil
  · intro x hx
    rw [List.take_zero] at hx
    exact absurd hx List.not_mem_nil

theorem p336_bnd (n b : ℕ) (l : List ℕ) (h : p336_Good n b l) : b ≤ n := by
  obtain ⟨h1, h2, h3⟩ := h
  have hnd : (List.take b l).Nodup := h2.imp (fun {x y} hxy => Nat.ne_of_lt hxy)
  have hsub : (List.take b l).toFinset ⊆ Finset.range n := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact Finset.mem_range.mpr (h3 x hx)
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_take_of_le h1, Finset.card_range] at hc
  exact hc

theorem p336_len_aux (N : ℕ) (l : List ℕ) (h : ∀ x ∈ l, x < N) :
    l.length = ∑ c ∈ Finset.range N, List.count c l := by
  induction l with
  | nil =>
    rw [List.length_nil]
    exact (Finset.sum_eq_zero (fun c _ => List.count_nil)).symm
  | cons a l ih =>
    have ha : a < N := h a List.mem_cons_self
    have hl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have hcnt : ∀ c, List.count c (a :: l) = List.count c l + if a = c then 1 else 0 := by
      intro c
      by_cases hc : a = c
      · rw [hc, List.count_cons_self, if_pos rfl]
      · rw [List.count_cons_of_ne hc, if_neg hc, Nat.add_zero]
    rw [List.length_cons, hl, Finset.sum_congr rfl (fun c _ => hcnt c), Finset.sum_add_distrib,
      Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr ha)]

theorem p336_P_le (n r : ℕ) (l : List ℕ) (h : p336_P n r l) : ∀ x ∈ l, x ≤ n := by
  intro x hx
  by_contra hlt
  have h1 := h.1 x
  rw [if_neg (by omega), if_neg (by omega)] at h1
  exact (List.count_eq_zero.mp h1) hx

theorem p336_P_len (n r : ℕ) (l : List ℕ) (h : p336_P n r l) : l.length = 4 * n + r := by
  have h1 : ∑ c ∈ Finset.range n, List.count c l = ∑ c ∈ Finset.range n, 4 :=
    Finset.sum_congr rfl (fun c hc => by rw [h.1 c, if_pos (Finset.mem_range.mp hc)])
  rw [p336_len_aux (n + 1) l (fun x hx => Nat.lt_succ_of_le (p336_P_le n r l h x hx)),
    Finset.sum_range_succ, h.1 n, if_neg (Nat.lt_irrefl n), if_pos rfl, h1, Finset.sum_const,
    Finset.card_range, smul_eq_mul, Nat.mul_comm]

theorem p336_P_finite (n r : ℕ) : Set.Finite {l : List ℕ | p336_P n r l} := by
  have hf : Set.Finite (List.map (Fin.val : Fin (n + 1) → ℕ) ''
      {l : List (Fin (n + 1)) | l.length = 4 * n + r}) :=
    (List.finite_length_eq (Fin (n + 1)) (4 * n + r)).image _
  refine hf.subset ?_
  intro l hl
  have hle := p336_P_le n r l hl
  refine ⟨List.pmap (fun x hx => (⟨x, hx⟩ : Fin (n + 1))) l
    (fun x hx => Nat.lt_succ_of_le (hle x hx)), ?_, ?_⟩
  · show (List.pmap _ l _).length = 4 * n + r
    rw [List.length_pmap]
    exact p336_P_len n r l hl
  · rw [List.map_pmap]
    exact (List.pmap_eq_map _).trans (List.map_id l)

theorem p336_decomp (n r : ℕ) (l : List ℕ) (h : p336_P n (r + 1) l) :
    ∃ A B, l = A ++ n :: B ∧ (∀ x ∈ A, x < n) ∧ (∀ x ∈ B, x ≤ n) ∧
      List.Pairwise (fun x y => x < y) A ∧ p336_P n r (A ++ B) := by
  have hn : n ∈ l := by
    have h1 := h.1 n
    rw [if_neg (Nat.lt_irrefl n), if_pos rfl] at h1
    exact List.count_pos_iff.mp (by omega)
  obtain ⟨A, B, rfl, hnA⟩ := List.eq_append_cons_of_mem hn
  have hle := p336_P_le n (r + 1) _ h
  have hA : ∀ x ∈ A, x < n := by
    intro x hx
    have h1 := hle x (List.mem_append_left _ hx)
    have h2 : x ≠ n := by
      intro e
      rw [e] at hx
      exact hnA hx
    omega
  have hB : ∀ x ∈ B, x ≤ n :=
    fun x hx => hle x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hk := (p336_KL n A B hA hB).mp h.2
  refine ⟨A, B, rfl, hA, hB, hk.2, ?_, hk.1⟩
  intro c
  have h1 := h.1 c
  rw [List.count_append] at h1 ⊢
  by_cases hc : c = n
  · rw [hc] at h1 ⊢
    rw [List.count_cons_self] at h1
    rw [if_neg (Nat.lt_irrefl n), if_pos rfl] at h1 ⊢
    omega
  · rw [List.count_cons_of_ne (Ne.symm hc)] at h1
    rw [if_neg hc] at h1 ⊢
    exact h1

theorem p336_insert (n r b : ℕ) (l : List ℕ) (h : p336_P n r l) (hg : p336_Good n b l) :
    p336_P n (r + 1) (List.take b l ++ n :: List.drop b l) := by
  obtain ⟨_, h2, h3⟩ := hg
  have hle := p336_P_le n r l h
  have hB : ∀ x ∈ List.drop b l, x ≤ n := fun x hx => hle x (List.mem_of_mem_drop hx)
  constructor
  · intro c
    have h1 : List.count c (List.take b l ++ List.drop b l)
        = if c < n then 4 else if c = n then r else 0 := by
      rw [List.take_append_drop]
      exact h.1 c
    rw [List.count_append] at h1 ⊢
    by_cases hc : c = n
    · rw [hc] at h1 ⊢
      rw [List.count_cons_self]
      rw [if_neg (Nat.lt_irrefl n), if_pos rfl] at h1 ⊢
      omega
    · rw [List.count_cons_of_ne (Ne.symm hc)]
      rw [if_neg hc] at h1 ⊢
      exact h1
  · rw [p336_KL n _ _ h3 hB, List.take_append_drop]
    exact ⟨h.2, h2⟩

/-! ### M3: the refined counts and their recurrences -/

noncomputable def p336_U (n r b : ℕ) : ℕ :=
  Set.ncard {l : List ℕ | p336_P n r l ∧ p336_Good n b l}

theorem p336_U_zero (n r b : ℕ) (h : n < b) : p336_U n r b = 0 := by
  unfold p336_U
  have he : {l : List ℕ | p336_P n r l ∧ p336_Good n b l} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro l ⟨_, hg⟩
    have h1 := p336_bnd n b l hg
    omega
  rw [he, Set.ncard_empty]

theorem p336_U_base : p336_U 0 0 0 = 1 := by
  unfold p336_U
  have he : {l : List ℕ | p336_P 0 0 l ∧ p336_Good 0 0 l} = {[]} := by
    apply Set.eq_singleton_iff_unique_mem.mpr
    constructor
    · refine ⟨⟨fun c => ?_, List.Triplewise.nil⟩, p336_Good_zero 0 []⟩
      rw [List.count_nil]
      split_ifs <;> omega
    · rintro l ⟨hp, _⟩
      have h1 := p336_P_len 0 0 l hp
      exact List.eq_nil_of_length_eq_zero h1
  rw [he, Set.ncard_singleton]

theorem p336_P_shift (n : ℕ) (l : List ℕ) : p336_P (n + 1) 0 l ↔ p336_P n 4 l := by
  unfold p336_P
  refine and_congr (forall_congr' fun c => ?_) Iff.rfl
  have e : (if c < n + 1 then 4 else if c = n + 1 then 0 else 0 : ℕ)
      = (if c < n then 4 else if c = n then 4 else 0) := by
    split_ifs <;> omega
  rw [e]

theorem p336_Good_shift (n b : ℕ) (l : List ℕ) (h : p336_P n 4 l) :
    p336_Good (n + 1) (b + 1) l ↔ p336_Good n b l := by
  obtain ⟨A, B, rfl, hA, hB, hs, _⟩ := p336_decomp n 3 l h
  rw [p336_GC1 n b A B hA hs, p336_GC2 n (b + 1) A B hA hs hB]
  omega

theorem p336_U_next (n b : ℕ) : p336_U (n + 1) 0 (b + 1) = p336_U n 4 b := by
  unfold p336_U
  have he : {l : List ℕ | p336_P (n + 1) 0 l ∧ p336_Good (n + 1) (b + 1) l}
      = {l : List ℕ | p336_P n 4 l ∧ p336_Good n b l} := by
    apply Set.ext
    intro l
    constructor
    · rintro ⟨hp, hg⟩
      have hp' := (p336_P_shift n l).mp hp
      exact ⟨hp', (p336_Good_shift n b l hp').mp hg⟩
    · rintro ⟨hp, hg⟩
      exact ⟨(p336_P_shift n l).mpr hp, (p336_Good_shift n b l hp).mpr hg⟩
  rw [he]

theorem p336_U_next0 (n : ℕ) : p336_U (n + 1) 0 0 = p336_U n 4 0 := by
  unfold p336_U
  have he : {l : List ℕ | p336_P (n + 1) 0 l ∧ p336_Good (n + 1) 0 l}
      = {l : List ℕ | p336_P n 4 l ∧ p336_Good n 0 l} := by
    apply Set.ext
    intro l
    constructor
    · rintro ⟨hp, _⟩
      exact ⟨(p336_P_shift n l).mp hp, p336_Good_zero n l⟩
    · rintro ⟨hp, _⟩
      exact ⟨(p336_P_shift n l).mpr hp, p336_Good_zero (n + 1) l⟩
  rw [he]

theorem p336_U_bij (n r b : ℕ) :
    Set.ncard {l : List ℕ | p336_P n r l ∧ p336_Good n b l}
      = Set.ncard {l : List ℕ | p336_P n (r + 1) l ∧ p336_Good n b l ∧ ¬ p336_Good n (b + 1) l} := by
  refine Set.ncard_congr (fun l _ => List.take b l ++ n :: List.drop b l) ?_ ?_ ?_
  · rintro l ⟨hp, hg⟩
    have hins := p336_insert n r b l hp hg
    obtain ⟨h1, h2, h3⟩ := hg
    have hlen : (List.take b l).length = b := List.length_take_of_le h1
    have hgc := p336_GC1 n b (List.take b l) (List.drop b l) h3 h2
    have hgc' := p336_GC1 n (b + 1) (List.take b l) (List.drop b l) h3 h2
    refine ⟨hins, hgc.mpr (by omega), fun hh => ?_⟩
    have h4 := hgc'.mp hh
    omega
  · rintro l1 l2 ⟨_, hg1⟩ ⟨_, hg2⟩ heq
    have hl1 : (List.take b l1).length = b := List.length_take_of_le hg1.1
    have hl2 : (List.take b l2).length = b := List.length_take_of_le hg2.1
    have h1 := List.append_inj heq (by rw [hl1, hl2])
    have h2 := List.cons.inj h1.2
    rw [← List.take_append_drop b l1, ← List.take_append_drop b l2, h1.1, h2.2]
  · rintro l ⟨hp, hg, hng⟩
    obtain ⟨A, B, rfl, hA, hB, hs, hp'⟩ := p336_decomp n r l hp
    have hb : b = A.length := by
      have h1 := (p336_GC1 n b A B hA hs).mp hg
      have h2 : ¬ (b + 1 ≤ A.length) := fun hh => hng ((p336_GC1 n (b + 1) A B hA hs).mpr hh)
      omega
    subst hb
    refine ⟨A ++ B, ⟨hp', ?_, ?_, ?_⟩, ?_⟩
    · rw [List.length_append]
      omega
    · rw [List.take_left]
      exact hs
    · rw [List.take_left]
      exact hA
    · show List.take A.length (A ++ B) ++ n :: List.drop A.length (A ++ B) = A ++ n :: B
      rw [List.take_left, List.drop_left]

theorem p336_U_rec (n r b : ℕ) :
    p336_U n (r + 1) b = p336_U n (r + 1) (b + 1) + p336_U n r b := by
  unfold p336_U
  have hfin : Set.Finite {l : List ℕ | p336_P n (r + 1) l} := p336_P_finite n (r + 1)
  have hsplit : {l : List ℕ | p336_P n (r + 1) l ∧ p336_Good n b l}
      = {l : List ℕ | p336_P n (r + 1) l ∧ p336_Good n (b + 1) l}
        ∪ {l : List ℕ | p336_P n (r + 1) l ∧ p336_Good n b l ∧ ¬ p336_Good n (b + 1) l} := by
    apply Set.ext
    intro l
    constructor
    · rintro ⟨hp, hg⟩
      by_cases hg' : p336_Good n (b + 1) l
      · exact Or.inl ⟨hp, hg'⟩
      · exact Or.inr ⟨hp, hg, hg'⟩
    · rintro (⟨hp, hg⟩ | ⟨hp, hg, _⟩)
      · exact ⟨hp, p336_Good_mono n b (b + 1) l (Nat.le_succ b) hg⟩
      · exact ⟨hp, hg⟩
  have hdisj : Disjoint {l : List ℕ | p336_P n (r + 1) l ∧ p336_Good n (b + 1) l}
      {l : List ℕ | p336_P n (r + 1) l ∧ p336_Good n b l ∧ ¬ p336_Good n (b + 1) l} := by
    rw [Set.disjoint_left]
    rintro l ⟨_, hg⟩ ⟨_, _, hng⟩
    exact hng hg
  rw [hsplit, Set.ncard_union_eq hdisj (hfin.subset (fun l hl => hl.1))
    (hfin.subset (fun l hl => hl.1)), p336_U_bij n r b]

/-! ### M1: transfer to the statement -/

theorem p336_count_ofFn (m : ℕ) (f : Fin m → ℕ) (c : ℕ) :
    List.count c (List.ofFn f) = (Finset.univ.filter (fun i => f i = c)).card := by
  rw [Finset.card_filter]
  induction m with
  | zero => rw [List.ofFn_zero, List.count_nil, Finset.univ_eq_empty, Finset.sum_empty]
  | succ m ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ, ← ih (fun i => f i.succ)]
    by_cases h : f 0 = c
    · rw [h, List.count_cons_self, if_pos rfl, Nat.add_comm]
    · rw [List.count_cons_of_ne h, if_neg h, Nat.zero_add]

theorem p336_E1 (m n : ℕ) (w : Fin m → Fin n) :
    (∀ c : Fin n, (Finset.univ.filter fun i => w i = c).card = 4) ↔
      ∀ c : ℕ, List.count c (List.ofFn (fun i => n - 1 - (w i).val))
        = if c < n then 4 else if c = n then 0 else 0 := by
  have hcongr : ∀ (c : ℕ) (hc : c < n),
      (Finset.univ.filter fun i => n - 1 - (w i).val = c)
        = (Finset.univ.filter fun i => w i = (⟨n - 1 - c, by omega⟩ : Fin n)) := by
    intro c hc
    apply Finset.filter_congr
    intro i _
    have h1 := (w i).isLt
    rw [Fin.ext_iff]
    show n - 1 - (w i).val = c ↔ (w i).val = n - 1 - c
    omega
  constructor
  · intro h c
    rw [p336_count_ofFn]
    by_cases hc : c < n
    · rw [if_pos hc, hcongr c hc]
      exact h _
    · rw [if_neg hc]
      have he : (Finset.univ.filter fun i => n - 1 - (w i).val = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _
        have h1 := (w i).isLt
        omega
      rw [he, Finset.card_empty]
      split_ifs <;> rfl
  · intro h c
    have hc := c.isLt
    have h1 := h (n - 1 - c.val)
    rw [p336_count_ofFn, if_pos (by omega), hcongr _ (by omega)] at h1
    have e : c = (⟨n - 1 - (n - 1 - c.val), by omega⟩ : Fin n) := by
      apply Fin.ext
      show c.val = n - 1 - (n - 1 - c.val)
      omega
    rw [e]
    exact h1

theorem p336_E2 (m n : ℕ) (w : Fin m → Fin n) :
    ((∀ i j k : Fin m, i < j → j < k → ¬ (w k < w i ∧ w i < w j)) ∧
     (∀ i j k : Fin m, i < j → j < k → ¬ (w k < w i ∧ w i = w j))) ↔
      p336_Av (List.ofFn (fun i => n - 1 - (w i).val)) := by
  unfold p336_Av
  rw [List.triplewise_iff_getElem]
  constructor
  · rintro ⟨h1, h2⟩ i j k hij hjk hk
    have hk' : k < m := by
      rw [List.length_ofFn] at hk
      exact hk
    have key : ∀ I J K : Fin m, I < J → J < K →
        ¬ (n - 1 - (w J).val ≤ n - 1 - (w I).val ∧ n - 1 - (w I).val < n - 1 - (w K).val) := by
      intro I J K hIJ hJK
      have a1 := h1 I J K hIJ hJK
      have a2 := h2 I J K hIJ hJK
      rw [Fin.lt_def, Fin.lt_def] at a1
      rw [Fin.lt_def, Fin.ext_iff] at a2
      have b1 := (w I).isLt
      have b2 := (w J).isLt
      have b3 := (w K).isLt
      omega
    simp only [List.getElem_ofFn]
    exact key ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, hk'⟩ (Fin.mk_lt_mk.mpr hij) (Fin.mk_lt_mk.mpr hjk)
  · intro h
    have key : ∀ I J K : Fin m, I < J → J < K →
        ¬ (n - 1 - (w J).val ≤ n - 1 - (w I).val ∧ n - 1 - (w I).val < n - 1 - (w K).val) := by
      intro I J K hIJ hJK
      have h1 := h I.val J.val K.val (Fin.lt_def.mp hIJ) (Fin.lt_def.mp hJK)
        (by rw [List.length_ofFn]; exact K.isLt)
      simpa only [List.getElem_ofFn, Fin.eta] using h1
    constructor
    · intro I J K hIJ hJK
      have a := key I J K hIJ hJK
      have b1 := (w I).isLt
      have b2 := (w J).isLt
      have b3 := (w K).isLt
      rw [Fin.lt_def, Fin.lt_def]
      omega
    · intro I J K hIJ hJK
      have a := key I J K hIJ hJK
      have b1 := (w I).isLt
      have b2 := (w J).isLt
      have b3 := (w K).isLt
      rw [Fin.lt_def, Fin.ext_iff]
      omega

theorem p336_transfer (n : ℕ) : OMA.S_oeis_a002294.count n = p336_U n 0 0 := by
  unfold OMA.S_oeis_a002294.count p336_U
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun w _ => List.ofFn (fun i => n - 1 - (w i).val)) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_coe, Finset.mem_filter] at hw
    obtain ⟨_, h1, h2, h3⟩ := hw
    exact ⟨⟨(p336_E1 (4 * n) n w).mp h1, (p336_E2 (4 * n) n w).mp ⟨h2, h3⟩⟩, p336_Good_zero n _⟩
  · intro w1 w2 _ _ heq
    have h1 := List.ofFn_injective heq
    funext i
    have hi : n - 1 - (w1 i).val = n - 1 - (w2 i).val := congrFun h1 i
    have b1 := (w1 i).isLt
    have b2 := (w2 i).isLt
    apply Fin.ext
    omega
  · rintro l ⟨hp, _⟩
    have hlen : l.length = 4 * n + 0 := p336_P_len n 0 l hp
    have hlt : ∀ x ∈ l, x < n := by
      intro x hx
      have h1 := hp.1 x
      have h2 := List.count_pos_iff.mpr hx
      by_contra hxn
      rw [if_neg hxn] at h1
      split_ifs at h1 <;> omega
    have hw : ∀ i : Fin (4 * n), n - 1 - l[i.val]'(by have := i.isLt; omega) < n := by
      intro i
      have := i.isLt
      omega
    have hofn : List.ofFn (fun i : Fin (4 * n) =>
        n - 1 - (n - 1 - l[i.val]'(by have := i.isLt; omega))) = l := by
      apply List.ext_getElem
      · rw [List.length_ofFn]
        omega
      · intro i h1 h2
        rw [List.getElem_ofFn]
        have h3 := hlt l[i] (List.getElem_mem h2)
        show n - 1 - (n - 1 - l[i]) = l[i]
        omega
    refine ⟨fun i => ⟨n - 1 - l[i.val]'(by have := i.isLt; omega), hw i⟩, ?_, hofn⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have a1 := (p336_E1 (4 * n) n
      (fun i => ⟨n - 1 - l[i.val]'(by have := i.isLt; omega), hw i⟩)).mpr
        (by rw [hofn]; exact hp.1)
    have a2 := (p336_E2 (4 * n) n
      (fun i => ⟨n - 1 - l[i.val]'(by have := i.isLt; omega), hw i⟩)).mpr
        (by rw [hofn]; exact hp.2)
    exact ⟨a1, a2.1, a2.2⟩

end OeisA002294Corrected

open OMA.S_oeis_a002294 OeisA002294Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a002294.main := by
  intro n
  rw [p336_transfer]
  exact p336_arith p336_U p336_U_base p336_U_zero p336_U_rec p336_U_next p336_U_next0 n
