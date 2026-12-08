import OMAStatements.S_oeis_a284946

import Mathlib

/-!
# OEIS A284946: -1 < n sqrt 2 - a(n) < 3

h(m) = sqrt 2 * O(m) - m, with O(m) the number of 1s in the prefix of length m of the fixed point of 0 -> 01, 1 -> 1110,
is contracted by the morphism by the factor 2 - sqrt 2, and -1 <= h <= 1 + sqrt 2.
-/

namespace A284946Corrected
open OMA.S_oeis_a284946

theorem p29_sigma_len (x : ℕ) : (sigma x).length = if x = 0 then 2 else 4 := by
  cases x <;> simp [sigma]

theorem p29_sigma_ne (x : ℕ) (h : x ≠ 0) : sigma x = [1, 1, 1, 0] := by
  cases x with
  | zero => exact absurd rfl h
  | succ y => rfl

theorem p29_iter_succ (k : ℕ) : iter (k + 1) = (iter k).flatMap sigma := by
  unfold iter
  rw [Function.iterate_succ_apply']

theorem p29_flatMap_prefix {l1 l2 : List ℕ} (h : l1 <+: l2) :
    l1.flatMap sigma <+: l2.flatMap sigma := by
  obtain ⟨t, rfl⟩ := h
  rw [List.flatMap_append]
  exact List.prefix_append _ _

theorem p29_iter_prefix (k : ℕ) : iter k <+: iter (k + 1) := by
  induction k with
  | zero => exact ⟨[1], by decide⟩
  | succ k ih =>
    have h := p29_flatMap_prefix ih
    rwa [← p29_iter_succ, ← p29_iter_succ] at h

theorem p29_iter_prefix_add (k d : ℕ) : iter k <+: iter (k + d) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (p29_iter_prefix (k + d))

theorem p29_flatMap_len (l : List ℕ) : l.length + l.length ≤ (l.flatMap sigma).length := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.flatMap_cons, List.length_append, p29_sigma_len, List.length_cons]
    split_ifs <;> omega

theorem p29_iter_len (k : ℕ) : k + 1 ≤ (iter k).length := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [p29_iter_succ]
    have h := p29_flatMap_len (iter k)
    omega

def p29W (i : ℕ) : ℕ := A284944 (i + 1)

theorem p29_getD_prefix (i : ℕ) (l1 l2 : List ℕ) (hp : l1 <+: l2) (hi : i < l1.length) :
    l1.getD i 0 = l2.getD i 0 := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.getD_append _ _ _ _ hi]

theorem p29_W_eq (i k : ℕ) (h : i < (iter k).length) : p29W i = (iter k).getD i 0 := by
  have h1 : i < (iter (i + 1)).length := by
    have h2 := p29_iter_len (i + 1)
    omega
  show (iter (i + 1)).getD (i + 1 - 1) 0 = _
  rw [Nat.add_sub_cancel]
  rcases le_total (i + 1) k with hk | hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact p29_getD_prefix i _ _ (p29_iter_prefix_add _ _) h1
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    rw [hd]
    exact (p29_getD_prefix i _ _ (p29_iter_prefix_add _ _) h).symm

def p29pl (l : List ℕ) (n : ℕ) : ℕ := ((l.take n).flatMap sigma).length

theorem p29_pl_succ (l : List ℕ) (n : ℕ) (h : n < l.length) :
    p29pl l (n + 1) = p29pl l n + (sigma (l.getD n 0)).length := by
  induction l generalizing n with
  | nil => simp at h
  | cons x t ih =>
    cases n with
    | zero => simp [p29pl]
    | succ m =>
      have hm : m < t.length := by simpa using h
      have h2 := ih m hm
      simp only [p29pl, List.take_succ_cons, List.flatMap_cons, List.length_append,
        List.getD_cons_succ] at h2 ⊢
      omega

theorem p29_get_flatMap (l : List ℕ) (n j : ℕ) (h : n < l.length)
    (hj : j < (sigma (l.getD n 0)).length) :
    (l.flatMap sigma).getD (p29pl l n + j) 0 = (sigma (l.getD n 0)).getD j 0 := by
  induction l generalizing n with
  | nil => simp at h
  | cons x t ih =>
    cases n with
    | zero =>
      simp only [p29pl, List.take_zero, List.flatMap_nil, List.length_nil, zero_add,
        List.flatMap_cons, List.getD_cons_zero] at hj ⊢
      rw [List.getD_append _ _ _ _ hj]
    | succ m =>
      have hm : m < t.length := by simpa using h
      have hj2 : j < (sigma (t.getD m 0)).length := by simpa using hj
      have h2 := ih m hm hj2
      simp only [p29pl, List.take_succ_cons, List.flatMap_cons, List.length_append,
        List.getD_cons_succ] at h2 ⊢
      rw [add_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
      exact h2

theorem p29_pl_le (l : List ℕ) (n : ℕ) : p29pl l n ≤ (l.flatMap sigma).length := by
  unfold p29pl
  exact (p29_flatMap_prefix (List.take_prefix n l)).length_le

def p29O : ℕ → ℕ
  | 0 => 0
  | n + 1 => p29O n + (if p29W n = 0 then 0 else 1)

theorem p29_O_succ (n : ℕ) : p29O (n + 1) = p29O n + (if p29W n = 0 then 0 else 1) := rfl

theorem p29_O_pos (k k2 : ℕ) (hk : k2 = k + 1) (h : p29W k = 0) : p29O k2 = p29O k := by
  subst hk
  rw [p29_O_succ, if_pos h, add_zero]

theorem p29_O_neg (k k2 : ℕ) (hk : k2 = k + 1) (h : p29W k ≠ 0) : p29O k2 = p29O k + 1 := by
  subst hk
  rw [p29_O_succ, if_neg h]

theorem p29_pl_iter (n k : ℕ) (h : n ≤ (iter k).length) :
    p29pl (iter k) n = 2 * (n + p29O n) := by
  induction n with
  | zero => simp [p29pl, p29O]
  | succ n ih =>
    have hn : n < (iter k).length := h
    rw [p29_pl_succ _ _ hn, ih (le_of_lt hn), ← p29_W_eq n k hn, p29_sigma_len, p29_O_succ]
    split_ifs <;> omega

theorem p29_struct (n j : ℕ) (hj : j < (sigma (p29W n)).length) :
    p29W (2 * (n + p29O n) + j) = (sigma (p29W n)).getD j 0 := by
  have hn : n < (iter (n + 1)).length := by
    have h2 := p29_iter_len (n + 1)
    omega
  have hW := p29_W_eq n (n + 1) hn
  have e1 := p29_pl_iter n (n + 1) (le_of_lt hn)
  have e2 := p29_pl_succ (iter (n + 1)) n hn
  have e3 := p29_pl_le (iter (n + 1)) (n + 1)
  rw [← p29_iter_succ] at e3
  rw [← hW] at e2
  have hlt : 2 * (n + p29O n) + j < (iter (n + 1 + 1)).length := by omega
  rw [p29_W_eq _ (n + 1 + 1) hlt, p29_iter_succ (n + 1), ← e1, hW]
  exact p29_get_flatMap _ _ _ hn (by rw [← hW]; exact hj)

theorem p29_struct0 (n : ℕ) (h : p29W n = 0) :
    p29W (2 * (n + p29O n)) = 0 ∧ p29W (2 * (n + p29O n) + 1) = 1 := by
  have h0 := p29_struct n 0 (by rw [h]; decide)
  have h1 := p29_struct n 1 (by rw [h]; decide)
  rw [h] at h0 h1
  exact ⟨h0, h1⟩

theorem p29_struct1 (n : ℕ) (h : p29W n ≠ 0) :
    p29W (2 * (n + p29O n)) = 1 ∧ p29W (2 * (n + p29O n) + 1) = 1 ∧
    p29W (2 * (n + p29O n) + 2) = 1 ∧ p29W (2 * (n + p29O n) + 3) = 0 := by
  have hs := p29_sigma_ne _ h
  have h0 := p29_struct n 0 (by rw [hs]; decide)
  have h1 := p29_struct n 1 (by rw [hs]; decide)
  have h2 := p29_struct n 2 (by rw [hs]; decide)
  have h3 := p29_struct n 3 (by rw [hs]; decide)
  rw [hs] at h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3⟩

theorem p29_O_blk0 (M : ℕ) (s0 : p29W (2 * M) = 0) (s1 : p29W (2 * M + 1) = 1) :
    p29O (2 * M + 1) = p29O (2 * M) ∧ p29O (2 * M + 2) = p29O (2 * M) + 1 := by
  have o1 := p29_O_pos (2 * M) (2 * M + 1) rfl s0
  have o2 := p29_O_neg (2 * M + 1) (2 * M + 2) rfl (by omega)
  exact ⟨by omega, by omega⟩

theorem p29_O_blk1 (M : ℕ) (s0 : p29W (2 * M) = 1) (s1 : p29W (2 * M + 1) = 1)
    (s2 : p29W (2 * M + 2) = 1) (s3 : p29W (2 * M + 3) = 0) :
    p29O (2 * M + 1) = p29O (2 * M) + 1 ∧ p29O (2 * M + 2) = p29O (2 * M) + 2 ∧
    p29O (2 * M + 3) = p29O (2 * M) + 3 ∧ p29O (2 * M + 4) = p29O (2 * M) + 3 := by
  have o1 := p29_O_neg (2 * M) (2 * M + 1) rfl (by omega)
  have o2 := p29_O_neg (2 * M + 1) (2 * M + 2) rfl (by omega)
  have o3 := p29_O_neg (2 * M + 2) (2 * M + 3) rfl (by omega)
  have o4 := p29_O_pos (2 * M + 3) (2 * M + 4) rfl s3
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem p29_OL (n : ℕ) : p29O (2 * (n + p29O n)) = n + 2 * p29O n := by
  induction n with
  | zero => simp [p29O]
  | succ n ih =>
    by_cases hW : p29W n = 0
    · obtain ⟨s0, s1⟩ := p29_struct0 n hW
      have hO := p29_O_pos n (n + 1) rfl hW
      obtain ⟨b1, b2⟩ := p29_O_blk0 _ s0 s1
      have e : 2 * (n + 1 + p29O (n + 1)) = 2 * (n + p29O n) + 2 := by omega
      rw [e]
      omega
    · obtain ⟨s0, s1, s2, s3⟩ := p29_struct1 n hW
      have hO := p29_O_neg n (n + 1) rfl hW
      obtain ⟨b1, b2, b3, b4⟩ := p29_O_blk1 _ s0 s1 s2 s3
      have e : 2 * (n + 1 + p29O (n + 1)) = 2 * (n + p29O n) + 4 := by omega
      rw [e]
      omega

theorem p29_iter_mem (k : ℕ) : ∀ x ∈ iter k, x = 0 ∨ x = 1 := by
  induction k with
  | zero =>
    intro x hx
    simp [iter] at hx
    exact Or.inl hx
  | succ k ih =>
    intro x hx
    rw [p29_iter_succ, List.mem_flatMap] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    cases y with
    | zero =>
      simp [sigma] at hxy
      omega
    | succ z =>
      simp [sigma] at hxy
      omega

theorem p29_W_01 (n : ℕ) : p29W n = 0 ∨ p29W n = 1 := by
  have hn : n < (iter (n + 1)).length := by
    have h2 := p29_iter_len (n + 1)
    omega
  rw [p29_W_eq n (n + 1) hn, List.getD_eq_getElem _ _ hn]
  exact p29_iter_mem (n + 1) _ (List.getElem_mem hn)

def p29C (m : ℕ) : ℕ := Nat.count (fun i => 1 ≤ i ∧ A284944 i = 1) m

theorem p29_c_pos (m : ℕ) (h : p29W m = 1) : p29C (m + 1 + 1) = p29C (m + 1) + 1 := by
  unfold p29C
  rw [Nat.count_succ, if_pos ⟨by omega, h⟩]

theorem p29_c_neg (m : ℕ) (h : p29W m ≠ 1) : p29C (m + 1 + 1) = p29C (m + 1) := by
  unfold p29C
  rw [Nat.count_succ, if_neg (fun hh => h hh.2), add_zero]

theorem p29_C_O (m : ℕ) : p29C (m + 1) = p29O m := by
  induction m with
  | zero => simp [p29C, p29O, Nat.count_succ]
  | succ m ih =>
    rcases p29_W_01 m with h | h
    · rw [p29_c_neg m (by omega), ih, p29_O_pos m (m + 1) rfl h]
    · rw [p29_c_pos m h, ih, p29_O_neg m (m + 1) rfl (by omega)]

theorem p29_inf : (Set.ofPred (fun i => 1 ≤ i ∧ A284944 i = 1)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨b, hb⟩
  have h1 : p29W (2 * (b + p29O b) + 1) = 1 := by
    rcases p29_W_01 b with h | h
    · exact (p29_struct0 b h).2
    · exact (p29_struct1 b (by omega)).2.1
  have h2 : 2 * (b + p29O b) + 1 + 1 ≤ b :=
    hb (show 1 ≤ 2 * (b + p29O b) + 1 + 1 ∧ A284944 (2 * (b + p29O b) + 1 + 1) = 1 from
      ⟨by omega, h1⟩)
  omega

theorem p29_a_spec (k : ℕ) : ∃ j, a (k + 1) = j + 1 ∧ p29O j = k ∧ p29O (j + 1) = k + 1 := by
  have ha : a (k + 1) = Nat.nth (fun i => 1 ≤ i ∧ A284944 i = 1) k := by
    unfold a
    rw [Nat.add_sub_cancel]
  have hp : 1 ≤ a (k + 1) ∧ A284944 (a (k + 1)) = 1 := by
    rw [ha]
    exact Nat.nth_mem_of_infinite p29_inf k
  have hc : p29C (a (k + 1)) = k := by
    rw [ha]
    exact Nat.count_nth_of_infinite p29_inf k
  obtain ⟨j, hj⟩ : ∃ j, a (k + 1) = j + 1 := ⟨a (k + 1) - 1, by omega⟩
  rw [hj] at hp hc
  have hW : p29W j = 1 := hp.2
  have hO : p29O j = k := by
    rw [← p29_C_O]
    exact hc
  exact ⟨j, hj, hO, by rw [p29_O_neg j (j + 1) rfl (by omega), hO]⟩

theorem p29_s_sq : Real.sqrt 2 * Real.sqrt 2 = 2 :=
  Real.mul_self_sqrt (by norm_num)

theorem p29_s_ge : 7 / 5 ≤ Real.sqrt 2 := by
  by_contra h
  have h2 : Real.sqrt 2 ≤ 7 / 5 := (not_le.mp h).le
  linarith [p29_s_sq, mul_nonneg (Real.sqrt_nonneg 2) (sub_nonneg.mpr h2)]

theorem p29_s_le : Real.sqrt 2 ≤ 3 / 2 := by
  nlinarith [Real.sqrt_nonneg 2, p29_s_sq, mul_self_nonneg (Real.sqrt 2 - 3 / 2)]

theorem p29_key (s N o : ℝ) (hs : s * s = 2) :
    s * (N + 2 * o) - 2 * (N + o) = (2 - s) * (s * o - N) := by
  linear_combination o * hs

theorem p29_r0 (s N o : ℝ) (hs : s * s = 2) (h1 : 7 / 5 ≤ s) (h2 : s ≤ 3 / 2)
    (hx1 : -1 ≤ s * o - (N + 1)) (hxu : s * o - N ≤ 1 + s) :
    (-1 ≤ s * (N + 2 * o) - (2 * (N + o) + 1) ∧
      s * (N + 2 * o) - (2 * (N + o) + 1) ≤ 1 + s) ∧
    (-1 ≤ s * (N + 2 * o + 1) - (2 * (N + o) + 2) ∧
      s * (N + 2 * o + 1) - (2 * (N + o) + 2) ≤ 1 + s) := by
  have key := p29_key s N o hs
  have q1 : 0 ≤ (2 - s) * (s * o - N) := mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ (2 - s) * (1 + s - (s * o - N)) := mul_nonneg (by linarith) (by linarith)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [key, q1, q2, hs]

theorem p29_r1 (s N o : ℝ) (hs : s * s = 2) (h1 : 7 / 5 ≤ s) (h2 : s ≤ 3 / 2)
    (hx0 : -1 ≤ s * o - N) (hx1 : s * (o + 1) - (N + 1) ≤ 1 + s) :
    (-1 ≤ s * (N + 2 * o + 1) - (2 * (N + o) + 1) ∧
      s * (N + 2 * o + 1) - (2 * (N + o) + 1) ≤ 1 + s) ∧
    (-1 ≤ s * (N + 2 * o + 2) - (2 * (N + o) + 2) ∧
      s * (N + 2 * o + 2) - (2 * (N + o) + 2) ≤ 1 + s) ∧
    (-1 ≤ s * (N + 2 * o + 3) - (2 * (N + o) + 3) ∧
      s * (N + 2 * o + 3) - (2 * (N + o) + 3) ≤ 1 + s) ∧
    (-1 ≤ s * (N + 2 * o + 3) - (2 * (N + o) + 4) ∧
      s * (N + 2 * o + 3) - (2 * (N + o) + 4) ≤ 1 + s) := by
  have key := p29_key s N o hs
  have p1 : 0 ≤ (2 - s) * (s * o - N + 1) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ (2 - s) * (2 - (s * o - N)) := mul_nonneg (by linarith) (by linarith)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [key, p1, p2, hs]

def p29B (m : ℕ) : Prop :=
  -1 ≤ Real.sqrt 2 * (p29O m : ℝ) - (m : ℝ) ∧
    Real.sqrt 2 * (p29O m : ℝ) - (m : ℝ) ≤ 1 + Real.sqrt 2

theorem p29_B_of (m k : ℕ) (hO : p29O m = k)
    (h : -1 ≤ Real.sqrt 2 * (k : ℝ) - (m : ℝ) ∧
      Real.sqrt 2 * (k : ℝ) - (m : ℝ) ≤ 1 + Real.sqrt 2) : p29B m := by
  unfold p29B
  rw [hO]
  exact h

theorem p29_B_step0 (n : ℕ) (hB : p29B n) (hB1 : p29B (n + 1)) (hW : p29W n = 0) :
    p29B (2 * (n + p29O n) + 1) ∧ p29B (2 * (n + p29O n) + 2) := by
  obtain ⟨s0, s1⟩ := p29_struct0 n hW
  have hOL := p29_OL n
  obtain ⟨b1, b2⟩ := p29_O_blk0 _ s0 s1
  have hO := p29_O_pos n (n + 1) rfl hW
  unfold p29B at hB hB1
  rw [hO, Nat.cast_add_one] at hB1
  have r := p29_r0 (Real.sqrt 2) (n : ℝ) (p29O n : ℝ) p29_s_sq p29_s_ge p29_s_le hB1.1 hB.2
  refine ⟨p29_B_of _ (n + 2 * p29O n) (by omega) ?_,
    p29_B_of _ (n + 2 * p29O n + 1) (by omega) ?_⟩
  · push_cast
    exact ⟨by linarith [r.1.1], by linarith [r.1.2]⟩
  · push_cast
    exact ⟨by linarith [r.2.1], by linarith [r.2.2]⟩

theorem p29_B_step1 (n : ℕ) (hB : p29B n) (hB1 : p29B (n + 1)) (hW : p29W n ≠ 0) :
    p29B (2 * (n + p29O n) + 1) ∧ p29B (2 * (n + p29O n) + 2) ∧
    p29B (2 * (n + p29O n) + 3) ∧ p29B (2 * (n + p29O n) + 4) := by
  obtain ⟨s0, s1, s2, s3⟩ := p29_struct1 n hW
  have hOL := p29_OL n
  obtain ⟨b1, b2, b3, b4⟩ := p29_O_blk1 _ s0 s1 s2 s3
  have hO := p29_O_neg n (n + 1) rfl hW
  unfold p29B at hB hB1
  rw [hO, Nat.cast_add_one, Nat.cast_add_one] at hB1
  have r := p29_r1 (Real.sqrt 2) (n : ℝ) (p29O n : ℝ) p29_s_sq p29_s_ge p29_s_le hB.1 hB1.2
  refine ⟨p29_B_of _ (n + 2 * p29O n + 1) (by omega) ?_,
    p29_B_of _ (n + 2 * p29O n + 2) (by omega) ?_,
    p29_B_of _ (n + 2 * p29O n + 3) (by omega) ?_,
    p29_B_of _ (n + 2 * p29O n + 3) (by omega) ?_⟩
  · push_cast
    exact ⟨by linarith [r.1.1], by linarith [r.1.2]⟩
  · push_cast
    exact ⟨by linarith [r.2.1.1], by linarith [r.2.1.2]⟩
  · push_cast
    exact ⟨by linarith [r.2.2.1.1], by linarith [r.2.2.1.2]⟩
  · push_cast
    exact ⟨by linarith [r.2.2.2.1], by linarith [r.2.2.2.2]⟩

theorem p29_B0 : p29B 0 := by
  refine p29_B_of 0 0 rfl ⟨?_, ?_⟩
  · push_cast
    linarith [p29_s_ge]
  · push_cast
    linarith [p29_s_ge]

theorem p29_O1 : p29O 1 = 0 := by
  rw [p29_O_pos 0 1 rfl (by decide)]
  rfl

theorem p29_B1 : p29B 1 := by
  refine p29_B_of 1 0 p29_O1 ⟨?_, ?_⟩
  · push_cast
    linarith [p29_s_ge, p29_s_le]
  · push_cast
    linarith [p29_s_ge, p29_s_le]

theorem p29_inv (n : ℕ) : ∀ m, m ≤ 2 * (n + p29O n) → p29B m := by
  induction n with
  | zero =>
    intro m hm
    have h0 : m = 0 := by simpa [p29O] using hm
    subst h0
    exact p29_B0
  | succ n ih =>
    have hB : p29B n := ih n (by omega)
    have hB1 : p29B (n + 1) := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        exact p29_B1
      · exact ih (n + 1) (by omega)
    intro m hm
    by_cases hW : p29W n = 0
    · have hO := p29_O_pos n (n + 1) rfl hW
      obtain ⟨c1, c2⟩ := p29_B_step0 n hB hB1 hW
      rcases Nat.lt_or_ge (2 * (n + p29O n)) m with h | h
      · have h3 : m = 2 * (n + p29O n) + 1 ∨ m = 2 * (n + p29O n) + 2 := by omega
        rcases h3 with rfl | rfl
        · exact c1
        · exact c2
      · exact ih m h
    · have hO := p29_O_neg n (n + 1) rfl hW
      obtain ⟨c1, c2, c3, c4⟩ := p29_B_step1 n hB hB1 hW
      rcases Nat.lt_or_ge (2 * (n + p29O n)) m with h | h
      · have h3 : m = 2 * (n + p29O n) + 1 ∨ m = 2 * (n + p29O n) + 2 ∨
            m = 2 * (n + p29O n) + 3 ∨ m = 2 * (n + p29O n) + 4 := by omega
        rcases h3 with rfl | rfl | rfl | rfl
        · exact c1
        · exact c2
        · exact c3
        · exact c4
      · exact ih m h

theorem p29_B_all (m : ℕ) : p29B m :=
  p29_inv m m (by omega)

end A284946Corrected

open OMA.S_oeis_a284946 A284946Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a284946.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, hj, hO, hO1⟩ := p29_a_spec k
  rw [hj]
  have hB := p29_B_all j
  have hB1 := p29_B_all (j + 1)
  unfold p29B at hB hB1
  rw [hO] at hB
  rw [hO1] at hB1
  have hs := p29_s_le
  have hs1 := p29_s_ge
  push_cast at hB hB1 ⊢
  exact ⟨by linarith [hB.1], by linarith [hB1.2]⟩

