import OMAStatements.S_oeis_a285354

import Mathlib

/-!
# OEIS A285354: 3n/2 + 1 - a(n) is in {0, 1/2, 1}

a(n) = n + (number of 1s in the prefix of length n of the fixed point of 0 -> 10, 1 -> 1100), and the excess of 1s
over 0s in a prefix is 0, 1 or 2.
-/

namespace A285354Corrected
open OMA.S_oeis_a285354

theorem p23_sigma_len (x : ℕ) : (sigma x).length = if x = 0 then 2 else 4 := by
  cases x <;> simp [sigma]

theorem p23_sigma_ne (x : ℕ) (h : x ≠ 0) : sigma x = [1, 1, 0, 0] := by
  cases x with
  | zero => exact absurd rfl h
  | succ y => rfl

theorem p23_iter_succ (k : ℕ) : iter (k + 1) = (iter k).flatMap sigma := by
  unfold iter
  rw [Function.iterate_succ_apply']

theorem p23_flatMap_prefix {l1 l2 : List ℕ} (h : l1 <+: l2) :
    l1.flatMap sigma <+: l2.flatMap sigma := by
  obtain ⟨t, rfl⟩ := h
  rw [List.flatMap_append]
  exact List.prefix_append _ _

theorem p23_iter_prefix (k : ℕ) : iter k <+: iter (k + 1) := by
  induction k with
  | zero => exact ⟨[1, 0, 0], by decide⟩
  | succ k ih =>
    have h := p23_flatMap_prefix ih
    rwa [← p23_iter_succ, ← p23_iter_succ] at h

theorem p23_iter_prefix_add (k d : ℕ) : iter k <+: iter (k + d) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (p23_iter_prefix (k + d))

theorem p23_flatMap_len (l : List ℕ) : l.length + l.length ≤ (l.flatMap sigma).length := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.flatMap_cons, List.length_append, p23_sigma_len, List.length_cons]
    split_ifs <;> omega

theorem p23_iter_len (k : ℕ) : k + 1 ≤ (iter k).length := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [p23_iter_succ]
    have h := p23_flatMap_len (iter k)
    omega

def p23W (i : ℕ) : ℕ := A285345 (i + 1)

theorem p23_getD_prefix (i : ℕ) (l1 l2 : List ℕ) (hp : l1 <+: l2) (hi : i < l1.length) :
    l1.getD i 0 = l2.getD i 0 := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.getD_append _ _ _ _ hi]

theorem p23_W_eq (i k : ℕ) (h : i < (iter k).length) : p23W i = (iter k).getD i 0 := by
  have h1 : i < (iter (i + 1)).length := by
    have h2 := p23_iter_len (i + 1)
    omega
  show (iter (i + 1)).getD (i + 1 - 1) 0 = _
  rw [Nat.add_sub_cancel]
  rcases le_total (i + 1) k with hk | hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact p23_getD_prefix i _ _ (p23_iter_prefix_add _ _) h1
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    rw [hd]
    exact (p23_getD_prefix i _ _ (p23_iter_prefix_add _ _) h).symm

def p23pl (l : List ℕ) (n : ℕ) : ℕ := ((l.take n).flatMap sigma).length

theorem p23_pl_succ (l : List ℕ) (n : ℕ) (h : n < l.length) :
    p23pl l (n + 1) = p23pl l n + (sigma (l.getD n 0)).length := by
  induction l generalizing n with
  | nil => simp at h
  | cons x t ih =>
    cases n with
    | zero => simp [p23pl]
    | succ m =>
      have hm : m < t.length := by simpa using h
      have h2 := ih m hm
      simp only [p23pl, List.take_succ_cons, List.flatMap_cons, List.length_append,
        List.getD_cons_succ] at h2 ⊢
      omega

theorem p23_get_flatMap (l : List ℕ) (n j : ℕ) (h : n < l.length)
    (hj : j < (sigma (l.getD n 0)).length) :
    (l.flatMap sigma).getD (p23pl l n + j) 0 = (sigma (l.getD n 0)).getD j 0 := by
  induction l generalizing n with
  | nil => simp at h
  | cons x t ih =>
    cases n with
    | zero =>
      simp only [p23pl, List.take_zero, List.flatMap_nil, List.length_nil, zero_add,
        List.flatMap_cons, List.getD_cons_zero] at hj ⊢
      rw [List.getD_append _ _ _ _ hj]
    | succ m =>
      have hm : m < t.length := by simpa using h
      have hj2 : j < (sigma (t.getD m 0)).length := by simpa using hj
      have h2 := ih m hm hj2
      simp only [p23pl, List.take_succ_cons, List.flatMap_cons, List.length_append,
        List.getD_cons_succ] at h2 ⊢
      rw [add_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
      exact h2

theorem p23_pl_le (l : List ℕ) (n : ℕ) : p23pl l n ≤ (l.flatMap sigma).length := by
  unfold p23pl
  exact (p23_flatMap_prefix (List.take_prefix n l)).length_le

def p23O : ℕ → ℕ
  | 0 => 0
  | n + 1 => p23O n + (if p23W n = 0 then 0 else 1)

theorem p23_O_succ (n : ℕ) : p23O (n + 1) = p23O n + (if p23W n = 0 then 0 else 1) := rfl

theorem p23_O_pos (k k2 : ℕ) (hk : k2 = k + 1) (h : p23W k = 0) : p23O k2 = p23O k := by
  subst hk
  rw [p23_O_succ, if_pos h, add_zero]

theorem p23_O_neg (k k2 : ℕ) (hk : k2 = k + 1) (h : p23W k ≠ 0) : p23O k2 = p23O k + 1 := by
  subst hk
  rw [p23_O_succ, if_neg h]

theorem p23_pl_iter (n k : ℕ) (h : n ≤ (iter k).length) :
    p23pl (iter k) n = 2 * (n + p23O n) := by
  induction n with
  | zero => simp [p23pl, p23O]
  | succ n ih =>
    have hn : n < (iter k).length := h
    rw [p23_pl_succ _ _ hn, ih (le_of_lt hn), ← p23_W_eq n k hn, p23_sigma_len, p23_O_succ]
    split_ifs <;> omega

theorem p23_struct (n j : ℕ) (hj : j < (sigma (p23W n)).length) :
    p23W (2 * (n + p23O n) + j) = (sigma (p23W n)).getD j 0 := by
  have hn : n < (iter (n + 1)).length := by
    have h2 := p23_iter_len (n + 1)
    omega
  have hW := p23_W_eq n (n + 1) hn
  have e1 := p23_pl_iter n (n + 1) (le_of_lt hn)
  have e2 := p23_pl_succ (iter (n + 1)) n hn
  have e3 := p23_pl_le (iter (n + 1)) (n + 1)
  rw [← p23_iter_succ] at e3
  rw [← hW] at e2
  have hlt : 2 * (n + p23O n) + j < (iter (n + 1 + 1)).length := by omega
  rw [p23_W_eq _ (n + 1 + 1) hlt, p23_iter_succ (n + 1), ← e1, hW]
  exact p23_get_flatMap _ _ _ hn (by rw [← hW]; exact hj)

theorem p23_struct0 (n : ℕ) (h : p23W n = 0) :
    p23W (2 * (n + p23O n)) = 1 ∧ p23W (2 * (n + p23O n) + 1) = 0 := by
  have h0 := p23_struct n 0 (by rw [h]; decide)
  have h1 := p23_struct n 1 (by rw [h]; decide)
  rw [h] at h0 h1
  exact ⟨h0, h1⟩

theorem p23_struct1 (n : ℕ) (h : p23W n ≠ 0) :
    p23W (2 * (n + p23O n)) = 1 ∧ p23W (2 * (n + p23O n) + 1) = 1 ∧
    p23W (2 * (n + p23O n) + 2) = 0 ∧ p23W (2 * (n + p23O n) + 3) = 0 := by
  have hs := p23_sigma_ne _ h
  have h0 := p23_struct n 0 (by rw [hs]; decide)
  have h1 := p23_struct n 1 (by rw [hs]; decide)
  have h2 := p23_struct n 2 (by rw [hs]; decide)
  have h3 := p23_struct n 3 (by rw [hs]; decide)
  rw [hs] at h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3⟩

def p23E (m : ℕ) : Prop := 2 * p23O m = m ∨ 2 * p23O m = m + 1 ∨ 2 * p23O m = m + 2

theorem p23_bal_step0 (M : ℕ) (s0 : p23W (2 * M) = 1) (s1 : p23W (2 * M + 1) = 0)
    (hb : p23O (2 * M) = M) (ihm : ∀ m, m ≤ 2 * M → p23E m) :
    p23O (2 * M + 2) = M + 1 ∧ ∀ m, m ≤ 2 * M + 2 → p23E m := by
  have o1 := p23_O_neg (2 * M) (2 * M + 1) rfl (by omega)
  have o2 := p23_O_pos (2 * M + 1) (2 * M + 2) rfl s1
  refine ⟨by omega, ?_⟩
  intro m hm
  rcases Nat.lt_or_ge (2 * M) m with h | h
  · have h3 : m = 2 * M + 1 ∨ m = 2 * M + 2 := by omega
    unfold p23E
    rcases h3 with rfl | rfl <;> omega
  · exact ihm m h

theorem p23_bal_step1 (M : ℕ) (s0 : p23W (2 * M) = 1) (s1 : p23W (2 * M + 1) = 1)
    (s2 : p23W (2 * M + 2) = 0) (s3 : p23W (2 * M + 3) = 0)
    (hb : p23O (2 * M) = M) (ihm : ∀ m, m ≤ 2 * M → p23E m) :
    p23O (2 * M + 4) = M + 2 ∧ ∀ m, m ≤ 2 * M + 4 → p23E m := by
  have o1 := p23_O_neg (2 * M) (2 * M + 1) rfl (by omega)
  have o2 := p23_O_neg (2 * M + 1) (2 * M + 2) rfl (by omega)
  have o3 := p23_O_pos (2 * M + 2) (2 * M + 3) rfl s2
  have o4 := p23_O_pos (2 * M + 3) (2 * M + 4) rfl s3
  refine ⟨by omega, ?_⟩
  intro m hm
  rcases Nat.lt_or_ge (2 * M) m with h | h
  · have h3 : m = 2 * M + 1 ∨ m = 2 * M + 2 ∨ m = 2 * M + 3 ∨ m = 2 * M + 4 := by omega
    unfold p23E
    rcases h3 with rfl | rfl | rfl | rfl <;> omega
  · exact ihm m h

theorem p23_bal (n : ℕ) : p23O (2 * (n + p23O n)) = n + p23O n ∧
    ∀ m, m ≤ 2 * (n + p23O n) → p23E m := by
  induction n with
  | zero =>
    refine ⟨by simp [p23O], ?_⟩
    intro m hm
    have h0 : m = 0 := by simpa [p23O] using hm
    subst h0
    left
    simp [p23O]
  | succ n ih =>
    obtain ⟨ihb, ihm⟩ := ih
    by_cases hW : p23W n = 0
    · obtain ⟨s0, s1⟩ := p23_struct0 n hW
      have hO := p23_O_pos n (n + 1) rfl hW
      have e : 2 * (n + 1 + p23O (n + 1)) = 2 * (n + p23O n) + 2 := by omega
      have e2 : n + 1 + p23O (n + 1) = n + p23O n + 1 := by omega
      rw [e, e2]
      exact p23_bal_step0 _ s0 s1 ihb ihm
    · obtain ⟨s0, s1, s2, s3⟩ := p23_struct1 n hW
      have hO := p23_O_neg n (n + 1) rfl hW
      have e : 2 * (n + 1 + p23O (n + 1)) = 2 * (n + p23O n) + 4 := by omega
      have e2 : n + 1 + p23O (n + 1) = n + p23O n + 2 := by omega
      rw [e, e2]
      exact p23_bal_step1 _ s0 s1 s2 s3 ihb ihm

theorem p23_exc (m : ℕ) : p23E m :=
  (p23_bal m).2 m (by omega)

def p23C0 (m : ℕ) : ℕ := Nat.count (fun i => 1 ≤ i ∧ A285345 i = 0) m

noncomputable def p23C1 (m : ℕ) : ℕ := Nat.count (fun i => 1 ≤ i ∧ A285351 i = 1) m

theorem p23_c0_pos (k k2 m : ℕ) (hk : k = m + 1) (hk2 : k2 = k + 1) (h : p23W m = 0) :
    p23C0 k2 = p23C0 k + 1 := by
  subst hk
  subst hk2
  unfold p23C0
  rw [Nat.count_succ, if_pos ⟨by omega, h⟩]

theorem p23_c0_neg (k k2 m : ℕ) (hk : k = m + 1) (hk2 : k2 = k + 1) (h : p23W m ≠ 0) :
    p23C0 k2 = p23C0 k := by
  subst hk
  subst hk2
  unfold p23C0
  rw [Nat.count_succ, if_neg (fun hh => h hh.2), add_zero]

theorem p23_c1_pos (k k2 : ℕ) (hk : 1 ≤ k) (hk2 : k2 = k + 1) (h : A285351 k = 1) :
    p23C1 k2 = p23C1 k + 1 := by
  subst hk2
  unfold p23C1
  rw [Nat.count_succ, if_pos ⟨hk, h⟩]

theorem p23_c1_neg (k k2 : ℕ) (hk2 : k2 = k + 1) (h : A285351 k ≠ 1) :
    p23C1 k2 = p23C1 k := by
  subst hk2
  unfold p23C1
  rw [Nat.count_succ, if_neg (fun hh => h hh.2), add_zero]

theorem p23_nth0 (m : ℕ) (h : p23W m = 0) :
    Nat.nth (fun i => 1 ≤ i ∧ A285345 i = 0) (p23C0 (m + 1)) = m + 1 := by
  unfold p23C0
  exact Nat.nth_count (p := fun i => 1 ≤ i ∧ A285345 i = 0) ⟨by omega, h⟩

theorem p23_T (j m k : ℕ) (hk : k = m + 1) (hW : p23W m = 0) (hc : p23C0 k + 1 = j) :
    A285351 j = 2 * (j : ℤ) + 1 - ((m : ℤ) + 1) := by
  subst hk
  subst hc
  unfold A285351 A285346
  rw [Nat.add_sub_cancel, p23_nth0 m hW]
  push_cast
  ring

theorem p23_a_of (n j : ℕ) (hj : 1 ≤ j) (h : A285351 j = 1) (hc : p23C1 j = n) :
    a (n + 1) = j := by
  unfold a
  rw [Nat.add_sub_cancel, ← hc]
  unfold p23C1
  exact Nat.nth_count (p := fun i => 1 ≤ i ∧ A285351 i = 1) ⟨hj, h⟩

theorem p23_cnt_step0 (n M : ℕ) (s0 : p23W (2 * M) = 1) (s1 : p23W (2 * M + 1) = 0)
    (ih0 : p23C0 (2 * M + 1) = M) (ih1 : p23C1 (M + 1) = n) :
    p23C0 (2 * M + 3) = M + 1 ∧ p23C1 (M + 2) = n + 1 ∧ a (n + 1) = M + 1 := by
  have c2 : p23C0 (2 * M + 2) = M := by
    rw [p23_c0_neg (2 * M + 1) (2 * M + 2) (2 * M) rfl rfl (by omega), ih0]
  have c3 : p23C0 (2 * M + 3) = M + 1 := by
    rw [p23_c0_pos (2 * M + 2) (2 * M + 3) (2 * M + 1) rfl rfl s1, c2]
  have t1 : A285351 (M + 1) = 1 := by
    rw [p23_T (M + 1) (2 * M + 1) (2 * M + 2) rfl s1 (by rw [c2])]
    push_cast
    ring
  refine ⟨c3, ?_, ?_⟩
  · rw [p23_c1_pos (M + 1) (M + 2) (by omega) rfl t1, ih1]
  · exact p23_a_of n (M + 1) (by omega) t1 ih1

theorem p23_cnt_step1 (n M : ℕ) (s0 : p23W (2 * M) = 1) (s1 : p23W (2 * M + 1) = 1)
    (s2 : p23W (2 * M + 2) = 0) (s3 : p23W (2 * M + 3) = 0)
    (ih0 : p23C0 (2 * M + 1) = M) (ih1 : p23C1 (M + 1) = n) :
    p23C0 (2 * M + 5) = M + 2 ∧ p23C1 (M + 3) = n + 1 ∧ a (n + 1) = M + 2 := by
  have c2 : p23C0 (2 * M + 2) = M := by
    rw [p23_c0_neg (2 * M + 1) (2 * M + 2) (2 * M) rfl rfl (by omega), ih0]
  have c3 : p23C0 (2 * M + 3) = M := by
    rw [p23_c0_neg (2 * M + 2) (2 * M + 3) (2 * M + 1) rfl rfl (by omega), c2]
  have c4 : p23C0 (2 * M + 4) = M + 1 := by
    rw [p23_c0_pos (2 * M + 3) (2 * M + 4) (2 * M + 2) rfl rfl s2, c3]
  have c5 : p23C0 (2 * M + 5) = M + 2 := by
    rw [p23_c0_pos (2 * M + 4) (2 * M + 5) (2 * M + 3) rfl rfl s3, c4]
  have t1 : A285351 (M + 1) = 0 := by
    rw [p23_T (M + 1) (2 * M + 2) (2 * M + 3) rfl s2 (by rw [c3])]
    push_cast
    ring
  have t2 : A285351 (M + 2) = 1 := by
    rw [p23_T (M + 2) (2 * M + 3) (2 * M + 4) rfl s3 (by rw [c4])]
    push_cast
    ring
  have d2 : p23C1 (M + 2) = n := by
    rw [p23_c1_neg (M + 1) (M + 2) rfl (by rw [t1]; decide), ih1]
  refine ⟨c5, ?_, ?_⟩
  · rw [p23_c1_pos (M + 2) (M + 3) (by omega) rfl t2, d2]
  · exact p23_a_of n (M + 2) (by omega) t2 d2

theorem p23_cnt_succ (n : ℕ) (ih0 : p23C0 (2 * (n + p23O n) + 1) = n + p23O n)
    (ih1 : p23C1 (n + p23O n + 1) = n) :
    p23C0 (2 * (n + 1 + p23O (n + 1)) + 1) = n + 1 + p23O (n + 1) ∧
    p23C1 (n + 1 + p23O (n + 1) + 1) = n + 1 ∧ a (n + 1) = n + 1 + p23O (n + 1) := by
  by_cases hW : p23W n = 0
  · obtain ⟨s0, s1⟩ := p23_struct0 n hW
    have hO := p23_O_pos n (n + 1) rfl hW
    have h := p23_cnt_step0 n _ s0 s1 ih0 ih1
    have e : 2 * (n + 1 + p23O (n + 1)) + 1 = 2 * (n + p23O n) + 3 := by omega
    have e2 : n + 1 + p23O (n + 1) = n + p23O n + 1 := by omega
    rw [e, e2]
    exact h
  · obtain ⟨s0, s1, s2, s3⟩ := p23_struct1 n hW
    have hO := p23_O_neg n (n + 1) rfl hW
    have h := p23_cnt_step1 n _ s0 s1 s2 s3 ih0 ih1
    have e : 2 * (n + 1 + p23O (n + 1)) + 1 = 2 * (n + p23O n) + 5 := by omega
    have e2 : n + 1 + p23O (n + 1) = n + p23O n + 2 := by omega
    rw [e, e2]
    exact h

theorem p23_cnt (n : ℕ) : p23C0 (2 * (n + p23O n) + 1) = n + p23O n ∧
    p23C1 (n + p23O n + 1) = n := by
  induction n with
  | zero =>
    constructor
    · simp [p23C0, p23O, Nat.count_succ]
    · simp [p23C1, p23O, Nat.count_succ]
  | succ n ih =>
    have h := p23_cnt_succ n ih.1 ih.2
    exact ⟨h.1, h.2.1⟩

theorem p23_a (n : ℕ) : a (n + 1) = n + 1 + p23O (n + 1) :=
  (p23_cnt_succ n (p23_cnt n).1 (p23_cnt n).2).2.2

end A285354Corrected

open OMA.S_oeis_a285354 A285354Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a285354.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [p23_a k]
  have h := p23_exc (k + 1)
  unfold p23E at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases h with h | h | h
  · right; right
    have h2 : (2 * (p23O (k + 1) : ℚ)) = ((k + 1 : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at h2 ⊢
    linarith
  · right; left
    have h2 : (2 * (p23O (k + 1) : ℚ)) = ((k + 1 : ℕ) : ℚ) + 1 := by exact_mod_cast h
    push_cast at h2 ⊢
    linarith
  · left
    have h2 : (2 * (p23O (k + 1) : ℚ)) = ((k + 1 : ℕ) : ℚ) + 2 := by exact_mod_cast h
    push_cast at h2 ⊢
    linarith

