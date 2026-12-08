import OMAStatements.S_oeis_a285374

import Mathlib

/-!
# OEIS A285374: -4 < n(2 + sqrt 2) - a(n) < 1

a(n) = 2n + 2 O(n) with O(n) the number of 1s in the prefix of length n of the fixed point of 0 -> 10, 1 -> 1110;
the morphism contracts h(m) = sqrt 2 * m - 2 O(m) by the factor 2 - sqrt 2, and -(2 + sqrt 2) <= h <= 0.
-/

namespace A285374Corrected
open OMA.S_oeis_a285374

theorem p28_sigma_len (x : ℕ) : (sigma x).length = if x = 0 then 2 else 4 := by
  cases x <;> simp [sigma]

theorem p28_sigma_ne (x : ℕ) (h : x ≠ 0) : sigma x = [1, 1, 1, 0] := by
  cases x with
  | zero => exact absurd rfl h
  | succ y => rfl

theorem p28_iter_succ (k : ℕ) : iter (k + 1) = (iter k).flatMap sigma := by
  unfold iter
  rw [Function.iterate_succ_apply']

theorem p28_flatMap_prefix {l1 l2 : List ℕ} (h : l1 <+: l2) :
    l1.flatMap sigma <+: l2.flatMap sigma := by
  obtain ⟨t, rfl⟩ := h
  rw [List.flatMap_append]
  exact List.prefix_append _ _

theorem p28_iter_prefix (k : ℕ) : iter k <+: iter (k + 1) := by
  induction k with
  | zero => exact ⟨[1, 1, 0], by decide⟩
  | succ k ih =>
    have h := p28_flatMap_prefix ih
    rwa [← p28_iter_succ, ← p28_iter_succ] at h

theorem p28_iter_prefix_add (k d : ℕ) : iter k <+: iter (k + d) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (p28_iter_prefix (k + d))

theorem p28_flatMap_len (l : List ℕ) : l.length + l.length ≤ (l.flatMap sigma).length := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.flatMap_cons, List.length_append, p28_sigma_len, List.length_cons]
    split_ifs <;> omega

theorem p28_iter_len (k : ℕ) : k + 1 ≤ (iter k).length := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [p28_iter_succ]
    have h := p28_flatMap_len (iter k)
    omega

def p28W (i : ℕ) : ℕ := A285373 (i + 1)

theorem p28_getD_prefix (i : ℕ) (l1 l2 : List ℕ) (hp : l1 <+: l2) (hi : i < l1.length) :
    l1.getD i 0 = l2.getD i 0 := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.getD_append _ _ _ _ hi]

theorem p28_W_eq (i k : ℕ) (h : i < (iter k).length) : p28W i = (iter k).getD i 0 := by
  have h1 : i < (iter (i + 1)).length := by
    have h2 := p28_iter_len (i + 1)
    omega
  show (iter (i + 1)).getD (i + 1 - 1) 0 = _
  rw [Nat.add_sub_cancel]
  rcases le_total (i + 1) k with hk | hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact p28_getD_prefix i _ _ (p28_iter_prefix_add _ _) h1
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    rw [hd]
    exact (p28_getD_prefix i _ _ (p28_iter_prefix_add _ _) h).symm

def p28pl (l : List ℕ) (n : ℕ) : ℕ := ((l.take n).flatMap sigma).length

theorem p28_pl_succ (l : List ℕ) (n : ℕ) (h : n < l.length) :
    p28pl l (n + 1) = p28pl l n + (sigma (l.getD n 0)).length := by
  induction l generalizing n with
  | nil => simp at h
  | cons x t ih =>
    cases n with
    | zero => simp [p28pl]
    | succ m =>
      have hm : m < t.length := by simpa using h
      have h2 := ih m hm
      simp only [p28pl, List.take_succ_cons, List.flatMap_cons, List.length_append,
        List.getD_cons_succ] at h2 ⊢
      omega

theorem p28_get_flatMap (l : List ℕ) (n j : ℕ) (h : n < l.length)
    (hj : j < (sigma (l.getD n 0)).length) :
    (l.flatMap sigma).getD (p28pl l n + j) 0 = (sigma (l.getD n 0)).getD j 0 := by
  induction l generalizing n with
  | nil => simp at h
  | cons x t ih =>
    cases n with
    | zero =>
      simp only [p28pl, List.take_zero, List.flatMap_nil, List.length_nil, zero_add,
        List.flatMap_cons, List.getD_cons_zero] at hj ⊢
      rw [List.getD_append _ _ _ _ hj]
    | succ m =>
      have hm : m < t.length := by simpa using h
      have hj2 : j < (sigma (t.getD m 0)).length := by simpa using hj
      have h2 := ih m hm hj2
      simp only [p28pl, List.take_succ_cons, List.flatMap_cons, List.length_append,
        List.getD_cons_succ] at h2 ⊢
      rw [add_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
      exact h2

theorem p28_pl_le (l : List ℕ) (n : ℕ) : p28pl l n ≤ (l.flatMap sigma).length := by
  unfold p28pl
  exact (p28_flatMap_prefix (List.take_prefix n l)).length_le

def p28O : ℕ → ℕ
  | 0 => 0
  | n + 1 => p28O n + (if p28W n = 0 then 0 else 1)

theorem p28_O_succ (n : ℕ) : p28O (n + 1) = p28O n + (if p28W n = 0 then 0 else 1) := rfl

theorem p28_O_pos (k k2 : ℕ) (hk : k2 = k + 1) (h : p28W k = 0) : p28O k2 = p28O k := by
  subst hk
  rw [p28_O_succ, if_pos h, add_zero]

theorem p28_O_neg (k k2 : ℕ) (hk : k2 = k + 1) (h : p28W k ≠ 0) : p28O k2 = p28O k + 1 := by
  subst hk
  rw [p28_O_succ, if_neg h]

theorem p28_pl_iter (n k : ℕ) (h : n ≤ (iter k).length) :
    p28pl (iter k) n = 2 * (n + p28O n) := by
  induction n with
  | zero => simp [p28pl, p28O]
  | succ n ih =>
    have hn : n < (iter k).length := h
    rw [p28_pl_succ _ _ hn, ih (le_of_lt hn), ← p28_W_eq n k hn, p28_sigma_len, p28_O_succ]
    split_ifs <;> omega

theorem p28_struct (n j : ℕ) (hj : j < (sigma (p28W n)).length) :
    p28W (2 * (n + p28O n) + j) = (sigma (p28W n)).getD j 0 := by
  have hn : n < (iter (n + 1)).length := by
    have h2 := p28_iter_len (n + 1)
    omega
  have hW := p28_W_eq n (n + 1) hn
  have e1 := p28_pl_iter n (n + 1) (le_of_lt hn)
  have e2 := p28_pl_succ (iter (n + 1)) n hn
  have e3 := p28_pl_le (iter (n + 1)) (n + 1)
  rw [← p28_iter_succ] at e3
  rw [← hW] at e2
  have hlt : 2 * (n + p28O n) + j < (iter (n + 1 + 1)).length := by omega
  rw [p28_W_eq _ (n + 1 + 1) hlt, p28_iter_succ (n + 1), ← e1, hW]
  exact p28_get_flatMap _ _ _ hn (by rw [← hW]; exact hj)

theorem p28_struct0 (n : ℕ) (h : p28W n = 0) :
    p28W (2 * (n + p28O n)) = 1 ∧ p28W (2 * (n + p28O n) + 1) = 0 := by
  have h0 := p28_struct n 0 (by rw [h]; decide)
  have h1 := p28_struct n 1 (by rw [h]; decide)
  rw [h] at h0 h1
  exact ⟨h0, h1⟩

theorem p28_struct1 (n : ℕ) (h : p28W n ≠ 0) :
    p28W (2 * (n + p28O n)) = 1 ∧ p28W (2 * (n + p28O n) + 1) = 1 ∧
    p28W (2 * (n + p28O n) + 2) = 1 ∧ p28W (2 * (n + p28O n) + 3) = 0 := by
  have hs := p28_sigma_ne _ h
  have h0 := p28_struct n 0 (by rw [hs]; decide)
  have h1 := p28_struct n 1 (by rw [hs]; decide)
  have h2 := p28_struct n 2 (by rw [hs]; decide)
  have h3 := p28_struct n 3 (by rw [hs]; decide)
  rw [hs] at h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3⟩

theorem p28_O_blk0 (M : ℕ) (s0 : p28W (2 * M) = 1) (s1 : p28W (2 * M + 1) = 0) :
    p28O (2 * M + 1) = p28O (2 * M) + 1 ∧ p28O (2 * M + 2) = p28O (2 * M) + 1 := by
  have o1 := p28_O_neg (2 * M) (2 * M + 1) rfl (by omega)
  have o2 := p28_O_pos (2 * M + 1) (2 * M + 2) rfl s1
  exact ⟨by omega, by omega⟩

theorem p28_O_blk1 (M : ℕ) (s0 : p28W (2 * M) = 1) (s1 : p28W (2 * M + 1) = 1)
    (s2 : p28W (2 * M + 2) = 1) (s3 : p28W (2 * M + 3) = 0) :
    p28O (2 * M + 1) = p28O (2 * M) + 1 ∧ p28O (2 * M + 2) = p28O (2 * M) + 2 ∧
    p28O (2 * M + 3) = p28O (2 * M) + 3 ∧ p28O (2 * M + 4) = p28O (2 * M) + 3 := by
  have o1 := p28_O_neg (2 * M) (2 * M + 1) rfl (by omega)
  have o2 := p28_O_neg (2 * M + 1) (2 * M + 2) rfl (by omega)
  have o3 := p28_O_neg (2 * M + 2) (2 * M + 3) rfl (by omega)
  have o4 := p28_O_pos (2 * M + 3) (2 * M + 4) rfl s3
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem p28_OL (n : ℕ) : p28O (2 * (n + p28O n)) = n + 2 * p28O n := by
  induction n with
  | zero => simp [p28O]
  | succ n ih =>
    by_cases hW : p28W n = 0
    · obtain ⟨s0, s1⟩ := p28_struct0 n hW
      have hO := p28_O_pos n (n + 1) rfl hW
      obtain ⟨b1, b2⟩ := p28_O_blk0 _ s0 s1
      have e : 2 * (n + 1 + p28O (n + 1)) = 2 * (n + p28O n) + 2 := by omega
      rw [e]
      omega
    · obtain ⟨s0, s1, s2, s3⟩ := p28_struct1 n hW
      have hO := p28_O_neg n (n + 1) rfl hW
      obtain ⟨b1, b2, b3, b4⟩ := p28_O_blk1 _ s0 s1 s2 s3
      have e : 2 * (n + 1 + p28O (n + 1)) = 2 * (n + p28O n) + 4 := by omega
      rw [e]
      omega

def p28C0 (m : ℕ) : ℕ := Nat.count (fun i => 1 ≤ i ∧ A285373 i = 0) m

theorem p28_c0_pos (k k2 m : ℕ) (hk : k = m + 1) (hk2 : k2 = k + 1) (h : p28W m = 0) :
    p28C0 k2 = p28C0 k + 1 := by
  subst hk
  subst hk2
  unfold p28C0
  rw [Nat.count_succ, if_pos ⟨by omega, h⟩]

theorem p28_c0_neg (k k2 m : ℕ) (hk : k = m + 1) (hk2 : k2 = k + 1) (h : p28W m ≠ 0) :
    p28C0 k2 = p28C0 k := by
  subst hk
  subst hk2
  unfold p28C0
  rw [Nat.count_succ, if_neg (fun hh => h hh.2), add_zero]

theorem p28_nth0 (m k c : ℕ) (hk : k = m + 1) (h : p28W m = 0) (hc : p28C0 k = c) :
    Nat.nth (fun i => 1 ≤ i ∧ A285373 i = 0) c = k := by
  subst hk
  subst hc
  unfold p28C0
  exact Nat.nth_count (p := fun i => 1 ≤ i ∧ A285373 i = 0) ⟨by omega, h⟩

theorem p28_a_of (n k : ℕ) (h : Nat.nth (fun i => 1 ≤ i ∧ A285373 i = 0) n = k) :
    a (n + 1) = k := by
  unfold a
  rw [Nat.add_sub_cancel]
  exact h

theorem p28_cnt_step0 (n M : ℕ) (s0 : p28W (2 * M) = 1) (s1 : p28W (2 * M + 1) = 0)
    (ih0 : p28C0 (2 * M + 1) = n) :
    p28C0 (2 * M + 3) = n + 1 ∧ a (n + 1) = 2 * M + 2 := by
  have c2 : p28C0 (2 * M + 2) = n := by
    rw [p28_c0_neg (2 * M + 1) (2 * M + 2) (2 * M) rfl rfl (by omega), ih0]
  have c3 : p28C0 (2 * M + 3) = n + 1 := by
    rw [p28_c0_pos (2 * M + 2) (2 * M + 3) (2 * M + 1) rfl rfl s1, c2]
  exact ⟨c3, p28_a_of n (2 * M + 2) (p28_nth0 (2 * M + 1) (2 * M + 2) n rfl s1 c2)⟩

theorem p28_cnt_step1 (n M : ℕ) (s0 : p28W (2 * M) = 1) (s1 : p28W (2 * M + 1) = 1)
    (s2 : p28W (2 * M + 2) = 1) (s3 : p28W (2 * M + 3) = 0)
    (ih0 : p28C0 (2 * M + 1) = n) :
    p28C0 (2 * M + 5) = n + 1 ∧ a (n + 1) = 2 * M + 4 := by
  have c2 : p28C0 (2 * M + 2) = n := by
    rw [p28_c0_neg (2 * M + 1) (2 * M + 2) (2 * M) rfl rfl (by omega), ih0]
  have c3 : p28C0 (2 * M + 3) = n := by
    rw [p28_c0_neg (2 * M + 2) (2 * M + 3) (2 * M + 1) rfl rfl (by omega), c2]
  have c4 : p28C0 (2 * M + 4) = n := by
    rw [p28_c0_neg (2 * M + 3) (2 * M + 4) (2 * M + 2) rfl rfl (by omega), c3]
  have c5 : p28C0 (2 * M + 5) = n + 1 := by
    rw [p28_c0_pos (2 * M + 4) (2 * M + 5) (2 * M + 3) rfl rfl s3, c4]
  exact ⟨c5, p28_a_of n (2 * M + 4) (p28_nth0 (2 * M + 3) (2 * M + 4) n rfl s3 c4)⟩

theorem p28_cnt_succ (n : ℕ) (ih0 : p28C0 (2 * (n + p28O n) + 1) = n) :
    p28C0 (2 * (n + 1 + p28O (n + 1)) + 1) = n + 1 ∧
    a (n + 1) = 2 * (n + 1 + p28O (n + 1)) := by
  by_cases hW : p28W n = 0
  · obtain ⟨s0, s1⟩ := p28_struct0 n hW
    have hO := p28_O_pos n (n + 1) rfl hW
    have h := p28_cnt_step0 n _ s0 s1 ih0
    have e : 2 * (n + 1 + p28O (n + 1)) + 1 = 2 * (n + p28O n) + 3 := by omega
    have e2 : 2 * (n + 1 + p28O (n + 1)) = 2 * (n + p28O n) + 2 := by omega
    rw [e, e2]
    exact h
  · obtain ⟨s0, s1, s2, s3⟩ := p28_struct1 n hW
    have hO := p28_O_neg n (n + 1) rfl hW
    have h := p28_cnt_step1 n _ s0 s1 s2 s3 ih0
    have e : 2 * (n + 1 + p28O (n + 1)) + 1 = 2 * (n + p28O n) + 5 := by omega
    have e2 : 2 * (n + 1 + p28O (n + 1)) = 2 * (n + p28O n) + 4 := by omega
    rw [e, e2]
    exact h

theorem p28_cnt (n : ℕ) : p28C0 (2 * (n + p28O n) + 1) = n := by
  induction n with
  | zero => simp [p28C0, p28O, Nat.count_succ]
  | succ n ih => exact (p28_cnt_succ n ih).1

theorem p28_a (n : ℕ) : a (n + 1) = 2 * (n + 1 + p28O (n + 1)) :=
  (p28_cnt_succ n (p28_cnt n)).2

theorem p28_s_sq : Real.sqrt 2 * Real.sqrt 2 = 2 :=
  Real.mul_self_sqrt (by norm_num)

theorem p28_s_ge : 1 ≤ Real.sqrt 2 := by
  by_contra h
  have h2 : Real.sqrt 2 ≤ 1 := (not_le.mp h).le
  linarith [p28_s_sq, mul_nonneg (Real.sqrt_nonneg 2) (sub_nonneg.mpr h2)]

theorem p28_s_le : Real.sqrt 2 ≤ 3 / 2 := by
  nlinarith [Real.sqrt_nonneg 2, p28_s_sq, mul_self_nonneg (Real.sqrt 2 - 3 / 2)]

theorem p28_key (s N o : ℝ) (hs : s * s = 2) :
    s * (2 * (N + o)) - 2 * (N + 2 * o) = (2 - s) * (s * N - 2 * o) := by
  linear_combination N * hs

theorem p28_r1 (s N o : ℝ) (hs : s * s = 2) (h1 : 1 ≤ s) (h2 : s ≤ 3 / 2)
    (hx0 : s * N - 2 * o ≤ 0) (hx1 : -(2 + s) ≤ s * (N + 1) - 2 * (o + 1)) :
    (-(2 + s) ≤ s * (2 * (N + o) + 1) - 2 * (N + 2 * o + 1) ∧
      s * (2 * (N + o) + 1) - 2 * (N + 2 * o + 1) ≤ 0) ∧
    (-(2 + s) ≤ s * (2 * (N + o) + 2) - 2 * (N + 2 * o + 2) ∧
      s * (2 * (N + o) + 2) - 2 * (N + 2 * o + 2) ≤ 0) ∧
    (-(2 + s) ≤ s * (2 * (N + o) + 3) - 2 * (N + 2 * o + 3) ∧
      s * (2 * (N + o) + 3) - 2 * (N + 2 * o + 3) ≤ 0) ∧
    (-(2 + s) ≤ s * (2 * (N + o) + 4) - 2 * (N + 2 * o + 3) ∧
      s * (2 * (N + o) + 4) - 2 * (N + 2 * o + 3) ≤ 0) := by
  have key := p28_key s N o hs
  have p1 : 0 ≤ (2 - s) * (0 - (s * N - 2 * o)) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ (2 - s) * (s * N - 2 * o + 2 * s) := mul_nonneg (by linarith) (by linarith)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [key, p1, p2, hs]

theorem p28_r0 (s N o : ℝ) (hs : s * s = 2) (h1 : 1 ≤ s) (h2 : s ≤ 3 / 2)
    (hx0 : -(2 + s) ≤ s * N - 2 * o) (hx1 : s * (N + 1) - 2 * o ≤ 0) :
    (-(2 + s) ≤ s * (2 * (N + o) + 1) - 2 * (N + 2 * o + 1) ∧
      s * (2 * (N + o) + 1) - 2 * (N + 2 * o + 1) ≤ 0) ∧
    (-(2 + s) ≤ s * (2 * (N + o) + 2) - 2 * (N + 2 * o + 1) ∧
      s * (2 * (N + o) + 2) - 2 * (N + 2 * o + 1) ≤ 0) := by
  have key := p28_key s N o hs
  have q1 : 0 ≤ (2 - s) * (s * N - 2 * o + (2 + s)) := mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ (2 - s) * (0 - (s * N - 2 * o + s)) := mul_nonneg (by linarith) (by linarith)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [key, q1, q2, hs]

def p28B (m : ℕ) : Prop :=
  -(2 + Real.sqrt 2) ≤ Real.sqrt 2 * (m : ℝ) - 2 * (p28O m : ℝ) ∧
    Real.sqrt 2 * (m : ℝ) - 2 * (p28O m : ℝ) ≤ 0

theorem p28_B_of (m k : ℕ) (hO : p28O m = k)
    (h : -(2 + Real.sqrt 2) ≤ Real.sqrt 2 * (m : ℝ) - 2 * (k : ℝ) ∧
      Real.sqrt 2 * (m : ℝ) - 2 * (k : ℝ) ≤ 0) : p28B m := by
  unfold p28B
  rw [hO]
  exact h

theorem p28_B_step0 (n : ℕ) (hB : p28B n) (hB1 : p28B (n + 1)) (hW : p28W n = 0) :
    p28B (2 * (n + p28O n) + 1) ∧ p28B (2 * (n + p28O n) + 2) := by
  obtain ⟨s0, s1⟩ := p28_struct0 n hW
  have hOL := p28_OL n
  obtain ⟨b1, b2⟩ := p28_O_blk0 _ s0 s1
  have hO := p28_O_pos n (n + 1) rfl hW
  unfold p28B at hB hB1
  rw [hO, Nat.cast_add_one] at hB1
  have r := p28_r0 (Real.sqrt 2) (n : ℝ) (p28O n : ℝ) p28_s_sq p28_s_ge p28_s_le hB.1 hB1.2
  refine ⟨p28_B_of _ (n + 2 * p28O n + 1) (by omega) ?_,
    p28_B_of _ (n + 2 * p28O n + 1) (by omega) ?_⟩
  · push_cast
    exact ⟨by linarith [r.1.1], by linarith [r.1.2]⟩
  · push_cast
    exact ⟨by linarith [r.2.1], by linarith [r.2.2]⟩

theorem p28_B_step1 (n : ℕ) (hB : p28B n) (hB1 : p28B (n + 1)) (hW : p28W n ≠ 0) :
    p28B (2 * (n + p28O n) + 1) ∧ p28B (2 * (n + p28O n) + 2) ∧
    p28B (2 * (n + p28O n) + 3) ∧ p28B (2 * (n + p28O n) + 4) := by
  obtain ⟨s0, s1, s2, s3⟩ := p28_struct1 n hW
  have hOL := p28_OL n
  obtain ⟨b1, b2, b3, b4⟩ := p28_O_blk1 _ s0 s1 s2 s3
  have hO := p28_O_neg n (n + 1) rfl hW
  unfold p28B at hB hB1
  rw [hO, Nat.cast_add_one, Nat.cast_add_one] at hB1
  have r := p28_r1 (Real.sqrt 2) (n : ℝ) (p28O n : ℝ) p28_s_sq p28_s_ge p28_s_le hB.2 hB1.1
  refine ⟨p28_B_of _ (n + 2 * p28O n + 1) (by omega) ?_,
    p28_B_of _ (n + 2 * p28O n + 2) (by omega) ?_,
    p28_B_of _ (n + 2 * p28O n + 3) (by omega) ?_,
    p28_B_of _ (n + 2 * p28O n + 3) (by omega) ?_⟩
  · push_cast
    exact ⟨by linarith [r.1.1], by linarith [r.1.2]⟩
  · push_cast
    exact ⟨by linarith [r.2.1.1], by linarith [r.2.1.2]⟩
  · push_cast
    exact ⟨by linarith [r.2.2.1.1], by linarith [r.2.2.1.2]⟩
  · push_cast
    exact ⟨by linarith [r.2.2.2.1], by linarith [r.2.2.2.2]⟩

theorem p28_B0 : p28B 0 := by
  refine p28_B_of 0 0 rfl ⟨?_, ?_⟩
  · push_cast
    linarith [p28_s_ge]
  · push_cast
    linarith [p28_s_ge]

theorem p28_O1 : p28O 1 = 1 := by
  rw [p28_O_neg 0 1 rfl (by decide)]
  rfl

theorem p28_B1 : p28B 1 := by
  refine p28_B_of 1 1 p28_O1 ⟨?_, ?_⟩
  · push_cast
    linarith [p28_s_ge, p28_s_le]
  · push_cast
    linarith [p28_s_ge, p28_s_le]

theorem p28_inv (n : ℕ) : ∀ m, m ≤ 2 * (n + p28O n) → p28B m := by
  induction n with
  | zero =>
    intro m hm
    have h0 : m = 0 := by simpa [p28O] using hm
    subst h0
    exact p28_B0
  | succ n ih =>
    have hB : p28B n := ih n (by omega)
    have hB1 : p28B (n + 1) := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        exact p28_B1
      · exact ih (n + 1) (by omega)
    intro m hm
    by_cases hW : p28W n = 0
    · have hO := p28_O_pos n (n + 1) rfl hW
      obtain ⟨c1, c2⟩ := p28_B_step0 n hB hB1 hW
      rcases Nat.lt_or_ge (2 * (n + p28O n)) m with h | h
      · have h3 : m = 2 * (n + p28O n) + 1 ∨ m = 2 * (n + p28O n) + 2 := by omega
        rcases h3 with rfl | rfl
        · exact c1
        · exact c2
      · exact ih m h
    · have hO := p28_O_neg n (n + 1) rfl hW
      obtain ⟨c1, c2, c3, c4⟩ := p28_B_step1 n hB hB1 hW
      rcases Nat.lt_or_ge (2 * (n + p28O n)) m with h | h
      · have h3 : m = 2 * (n + p28O n) + 1 ∨ m = 2 * (n + p28O n) + 2 ∨
            m = 2 * (n + p28O n) + 3 ∨ m = 2 * (n + p28O n) + 4 := by omega
        rcases h3 with rfl | rfl | rfl | rfl
        · exact c1
        · exact c2
        · exact c3
        · exact c4
      · exact ih m h

theorem p28_B_all (m : ℕ) : p28B m :=
  p28_inv m m (by omega)

end A285374Corrected

open OMA.S_oeis_a285374 A285374Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a285374.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [p28_a k]
  have h := p28_B_all (k + 1)
  unfold p28B at h
  have hs := p28_s_le
  push_cast at h ⊢
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

