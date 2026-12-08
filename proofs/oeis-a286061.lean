import OMAStatements.S_oeis_a286061

import Mathlib

/-!
# OEIS A286061: a(n)/n -> m = 1.8019..., and -2 < a(n)/n - m < 1 for n >= 2

Same word and substitution as A286060; a 1 is a block B or the second letter of a block D, and the rectangle invariant
gives -1/2 <= (mu - 1) a(n) - mu n <= 3 with mu the root of x^3 - 2x^2 - x + 1.
-/

namespace A286061Corrected
open OMA.S_oeis_a286061

def p32tau : ℕ → List ℕ
  | 0 => [0, 1]
  | 1 => [2, 1]
  | _ => [0, 1, 1]

def p32cod : ℕ → List ℕ
  | 0 => [0, 0]
  | 1 => [1]
  | _ => [0, 1]

theorem p32_tau_else (x : ℕ) (h0 : x ≠ 0) (h1 : x ≠ 1) : p32tau x = [0, 1, 1] := by
  rcases x with _ | _ | x
  · exact absurd rfl h0
  · exact absurd rfl h1
  · rfl

theorem p32_cod_else (x : ℕ) (h0 : x ≠ 0) (h1 : x ≠ 1) : p32cod x = [0, 1] := by
  rcases x with _ | _ | x
  · exact absurd rfl h0
  · exact absurd rfl h1
  · rfl

theorem p32_tau_lenA (x : ℕ) (h : x = 0) : (p32tau x).length = 2 := by
  subst h
  rfl

theorem p32_tau_lenB (x : ℕ) (h : x = 1) : (p32tau x).length = 2 := by
  subst h
  rfl

theorem p32_tau_lenD (x : ℕ) (h0 : x ≠ 0) (h1 : x ≠ 1) : (p32tau x).length = 3 := by
  rcases x with _ | _ | x
  · exact absurd rfl h0
  · exact absurd rfl h1
  · rfl

theorem p32_cod_lenA (x : ℕ) (h : x = 0) : (p32cod x).length = 2 := by
  subst h
  rfl

theorem p32_cod_lenB (x : ℕ) (h : x = 1) : (p32cod x).length = 1 := by
  subst h
  rfl

theorem p32_cod_lenD (x : ℕ) (h0 : x ≠ 0) (h1 : x ≠ 1) : (p32cod x).length = 2 := by
  rcases x with _ | _ | x
  · exact absurd rfl h0
  · exact absurd rfl h1
  · rfl

theorem p32_tau_ge (x : ℕ) : 2 ≤ (p32tau x).length := by
  by_cases h0 : x = 0
  · have e := p32_tau_lenA x h0
    omega
  · by_cases h1 : x = 1
    · have e := p32_tau_lenB x h1
      omega
    · have e := p32_tau_lenD x h0 h1
      omega

theorem p32_cod_pos (x : ℕ) : 1 ≤ (p32cod x).length := by
  by_cases h0 : x = 0
  · have e := p32_cod_lenA x h0
    omega
  · by_cases h1 : x = 1
    · have e := p32_cod_lenB x h1
      omega
    · have e := p32_cod_lenD x h0 h1
      omega

theorem p32_step_cod (l : List ℕ) :
    step (l.flatMap p32cod) = (l.flatMap p32tau).flatMap p32cod := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, ← ih]
    rcases x with _ | _ | x
    · rfl
    · rfl
    · rfl

def p32T (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap p32tau)^[k] [0]

theorem p32_T_succ (k : ℕ) : p32T (k + 1) = (p32T k).flatMap p32tau := by
  unfold p32T
  rw [Function.iterate_succ_apply']

theorem p32_iter_T (k : ℕ) : iter k = (p32T k).flatMap p32cod := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show step (iter k) = _
    rw [ih, p32_step_cod, ← p32_T_succ]

theorem p32_flatMap_prefix (g : ℕ → List ℕ) {l1 l2 : List ℕ} (h : l1 <+: l2) :
    l1.flatMap g <+: l2.flatMap g := by
  obtain ⟨t, rfl⟩ := h
  rw [List.flatMap_append]
  exact List.prefix_append _ _

theorem p32_T_prefix (k : ℕ) : p32T k <+: p32T (k + 1) := by
  induction k with
  | zero => exact ⟨[1], by decide⟩
  | succ k ih =>
    have h := p32_flatMap_prefix p32tau ih
    rwa [← p32_T_succ, ← p32_T_succ] at h

theorem p32_T_prefix_add (k d : ℕ) : p32T k <+: p32T (k + d) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (p32_T_prefix (k + d))

theorem p32_iter_prefix_add (k d : ℕ) : iter k <+: iter (k + d) := by
  rw [p32_iter_T, p32_iter_T]
  exact p32_flatMap_prefix p32cod (p32_T_prefix_add k d)

theorem p32_tau_len2 (l : List ℕ) : l.length + l.length ≤ (l.flatMap p32tau).length := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have h := p32_tau_ge x
    omega

theorem p32_cod_len1 (l : List ℕ) : l.length ≤ (l.flatMap p32cod).length := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have h := p32_cod_pos x
    omega

theorem p32_T_len (k : ℕ) : k + 1 ≤ (p32T k).length := by
  induction k with
  | zero => simp [p32T]
  | succ k ih =>
    rw [p32_T_succ]
    have h := p32_tau_len2 (p32T k)
    omega

theorem p32_iter_len (k : ℕ) : k + 1 ≤ (iter k).length := by
  rw [p32_iter_T]
  have h := p32_cod_len1 (p32T k)
  have h2 := p32_T_len k
  omega

theorem p32_getD_prefix (i : ℕ) (l1 l2 : List ℕ) (hp : l1 <+: l2) (hi : i < l1.length) :
    l1.getD i 0 = l2.getD i 0 := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.getD_append _ _ _ _ hi]

def p32V (i : ℕ) : ℕ := (p32T (i + 1)).getD i 0

theorem p32_V_eq (i k : ℕ) (h : i < (p32T k).length) : p32V i = (p32T k).getD i 0 := by
  have h1 : i < (p32T (i + 1)).length := by
    have h2 := p32_T_len (i + 1)
    omega
  show (p32T (i + 1)).getD i 0 = _
  rcases le_total (i + 1) k with hk | hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact p32_getD_prefix i _ _ (p32_T_prefix_add _ _) h1
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    rw [hd]
    exact (p32_getD_prefix i _ _ (p32_T_prefix_add _ _) h).symm

theorem p32_W_eq (i k : ℕ) (h : i < (iter k).length) : W i = (iter k).getD i 0 := by
  have h1 : i < (iter (i + 1)).length := by
    have h2 := p32_iter_len (i + 1)
    omega
  show (iter (i + 1)).getD i 0 = _
  rcases le_total (i + 1) k with hk | hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact p32_getD_prefix i _ _ (p32_iter_prefix_add _ _) h1
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    rw [hd]
    exact (p32_getD_prefix i _ _ (p32_iter_prefix_add _ _) h).symm

def p32pl (g : ℕ → List ℕ) (l : List ℕ) (n : ℕ) : ℕ := ((l.take n).flatMap g).length

theorem p32_pl_succ (g : ℕ → List ℕ) (l : List ℕ) (n : ℕ) (h : n < l.length) :
    p32pl g l (n + 1) = p32pl g l n + (g (l.getD n 0)).length := by
  induction l generalizing n with
  | nil => simp at h
  | cons x t ih =>
    cases n with
    | zero => simp [p32pl]
    | succ m =>
      have hm : m < t.length := by simpa using h
      have h2 := ih m hm
      simp only [p32pl, List.take_succ_cons, List.flatMap_cons, List.length_append,
        List.getD_cons_succ] at h2 ⊢
      omega

theorem p32_get_flatMap (g : ℕ → List ℕ) (l : List ℕ) (n j : ℕ) (h : n < l.length)
    (hj : j < (g (l.getD n 0)).length) :
    (l.flatMap g).getD (p32pl g l n + j) 0 = (g (l.getD n 0)).getD j 0 := by
  induction l generalizing n with
  | nil => simp at h
  | cons x t ih =>
    cases n with
    | zero =>
      simp only [p32pl, List.take_zero, List.flatMap_nil, List.length_nil, zero_add,
        List.flatMap_cons, List.getD_cons_zero] at hj ⊢
      rw [List.getD_append _ _ _ _ hj]
    | succ m =>
      have hm : m < t.length := by simpa using h
      have hj2 : j < (g (t.getD m 0)).length := by simpa using hj
      have h2 := ih m hm hj2
      simp only [p32pl, List.take_succ_cons, List.flatMap_cons, List.length_append,
        List.getD_cons_succ] at h2 ⊢
      rw [add_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
      exact h2

theorem p32_pl_le (g : ℕ → List ℕ) (l : List ℕ) (n : ℕ) :
    p32pl g l n ≤ (l.flatMap g).length := by
  unfold p32pl
  exact (p32_flatMap_prefix g (List.take_prefix n l)).length_le

def p32cA : ℕ → ℕ
  | 0 => 0
  | n + 1 => p32cA n + (if p32V n = 0 then 1 else 0)

def p32cB : ℕ → ℕ
  | 0 => 0
  | n + 1 => p32cB n + (if p32V n = 1 then 1 else 0)

def p32cD : ℕ → ℕ
  | 0 => 0
  | n + 1 => p32cD n + (if p32V n = 0 then 0 else if p32V n = 1 then 0 else 1)

theorem p32_cnt0 (k k2 : ℕ) (hk : k2 = k + 1) (h : p32V k = 0) :
    p32cA k2 = p32cA k + 1 ∧ p32cB k2 = p32cB k ∧ p32cD k2 = p32cD k := by
  subst hk
  refine ⟨?_, ?_, ?_⟩
  · show p32cA k + (if p32V k = 0 then 1 else 0) = p32cA k + 1
    rw [if_pos h]
  · show p32cB k + (if p32V k = 1 then 1 else 0) = p32cB k
    rw [if_neg (show ¬ (p32V k = 1) by omega), add_zero]
  · show p32cD k + (if p32V k = 0 then 0 else if p32V k = 1 then 0 else 1) = p32cD k
    rw [if_pos h, add_zero]

theorem p32_cnt1 (k k2 : ℕ) (hk : k2 = k + 1) (h : p32V k = 1) :
    p32cA k2 = p32cA k ∧ p32cB k2 = p32cB k + 1 ∧ p32cD k2 = p32cD k := by
  subst hk
  refine ⟨?_, ?_, ?_⟩
  · show p32cA k + (if p32V k = 0 then 1 else 0) = p32cA k
    rw [if_neg (show ¬ (p32V k = 0) by omega), add_zero]
  · show p32cB k + (if p32V k = 1 then 1 else 0) = p32cB k + 1
    rw [if_pos h]
  · show p32cD k + (if p32V k = 0 then 0 else if p32V k = 1 then 0 else 1) = p32cD k
    rw [if_neg (show ¬ (p32V k = 0) by omega), if_pos h, add_zero]

theorem p32_cnt2 (k k2 : ℕ) (hk : k2 = k + 1) (h0 : p32V k ≠ 0) (h1 : p32V k ≠ 1) :
    p32cA k2 = p32cA k ∧ p32cB k2 = p32cB k ∧ p32cD k2 = p32cD k + 1 := by
  subst hk
  refine ⟨?_, ?_, ?_⟩
  · show p32cA k + (if p32V k = 0 then 1 else 0) = p32cA k
    rw [if_neg h0, add_zero]
  · show p32cB k + (if p32V k = 1 then 1 else 0) = p32cB k
    rw [if_neg h1, add_zero]
  · show p32cD k + (if p32V k = 0 then 0 else if p32V k = 1 then 0 else 1) = p32cD k + 1
    rw [if_neg h0, if_neg h1]

theorem p32_sum (n : ℕ) : p32cA n + p32cB n + p32cD n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h0 : p32V n = 0
    · obtain ⟨c1, c2, c3⟩ := p32_cnt0 n (n + 1) rfl h0
      omega
    · by_cases h1 : p32V n = 1
      · obtain ⟨c1, c2, c3⟩ := p32_cnt1 n (n + 1) rfl h1
        omega
      · obtain ⟨c1, c2, c3⟩ := p32_cnt2 n (n + 1) rfl h0 h1
        omega

def p32P (n : ℕ) : ℕ := 2 * p32cA n + 2 * p32cB n + 3 * p32cD n

def p32L (n : ℕ) : ℕ := 2 * p32cA n + p32cB n + 2 * p32cD n

theorem p32_P0 : p32P 0 = 0 := rfl

theorem p32_L0 : p32L 0 = 0 := rfl

theorem p32_P_ge (n : ℕ) : 2 * n ≤ p32P n := by
  have h := p32_sum n
  unfold p32P
  omega

theorem p32_L_ge (n : ℕ) : n ≤ p32L n := by
  have h := p32_sum n
  unfold p32L
  omega

theorem p32_PL_A (n : ℕ) (h : p32V n = 0) :
    p32P (n + 1) = p32P n + 2 ∧ p32L (n + 1) = p32L n + 2 := by
  obtain ⟨c1, c2, c3⟩ := p32_cnt0 n (n + 1) rfl h
  unfold p32P p32L
  constructor <;> omega

theorem p32_PL_B (n : ℕ) (h : p32V n = 1) :
    p32P (n + 1) = p32P n + 2 ∧ p32L (n + 1) = p32L n + 1 := by
  obtain ⟨c1, c2, c3⟩ := p32_cnt1 n (n + 1) rfl h
  unfold p32P p32L
  constructor <;> omega

theorem p32_PL_D (n : ℕ) (h0 : p32V n ≠ 0) (h1 : p32V n ≠ 1) :
    p32P (n + 1) = p32P n + 3 ∧ p32L (n + 1) = p32L n + 2 := by
  obtain ⟨c1, c2, c3⟩ := p32_cnt2 n (n + 1) rfl h0 h1
  unfold p32P p32L
  constructor <;> omega

theorem p32_P_succ (n : ℕ) : p32P (n + 1) = p32P n + (p32tau (p32V n)).length := by
  by_cases h0 : p32V n = 0
  · rw [(p32_PL_A n h0).1, p32_tau_lenA _ h0]
  · by_cases h1 : p32V n = 1
    · rw [(p32_PL_B n h1).1, p32_tau_lenB _ h1]
    · rw [(p32_PL_D n h0 h1).1, p32_tau_lenD _ h0 h1]

theorem p32_L_succ (n : ℕ) : p32L (n + 1) = p32L n + (p32cod (p32V n)).length := by
  by_cases h0 : p32V n = 0
  · rw [(p32_PL_A n h0).2, p32_cod_lenA _ h0]
  · by_cases h1 : p32V n = 1
    · rw [(p32_PL_B n h1).2, p32_cod_lenB _ h1]
    · rw [(p32_PL_D n h0 h1).2, p32_cod_lenD _ h0 h1]

theorem p32_pl_T (n k : ℕ) (h : n ≤ (p32T k).length) : p32pl p32tau (p32T k) n = p32P n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : n < (p32T k).length := h
    rw [p32_pl_succ _ _ _ hn, ih (le_of_lt hn), ← p32_V_eq n k hn, p32_P_succ]

theorem p32_pl_cod (n k : ℕ) (h : n ≤ (p32T k).length) : p32pl p32cod (p32T k) n = p32L n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : n < (p32T k).length := h
    rw [p32_pl_succ _ _ _ hn, ih (le_of_lt hn), ← p32_V_eq n k hn, p32_L_succ]

theorem p32_structV (n j : ℕ) (hj : j < (p32tau (p32V n)).length) :
    p32V (p32P n + j) = (p32tau (p32V n)).getD j 0 := by
  have hn : n < (p32T (n + 1)).length := by
    have h2 := p32_T_len (n + 1)
    omega
  have hW := p32_V_eq n (n + 1) hn
  have e1 := p32_pl_T n (n + 1) (le_of_lt hn)
  have e2 := p32_pl_succ p32tau (p32T (n + 1)) n hn
  have e3 := p32_pl_le p32tau (p32T (n + 1)) (n + 1)
  rw [← p32_T_succ] at e3
  rw [← hW] at e2
  have hlt : p32P n + j < (p32T (n + 1 + 1)).length := by omega
  rw [p32_V_eq _ (n + 1 + 1) hlt, p32_T_succ (n + 1), ← e1, hW]
  exact p32_get_flatMap _ _ _ _ hn (by rw [← hW]; exact hj)

theorem p32_structW (n j : ℕ) (hj : j < (p32cod (p32V n)).length) :
    W (p32L n + j) = (p32cod (p32V n)).getD j 0 := by
  have hn : n < (p32T (n + 1)).length := by
    have h2 := p32_T_len (n + 1)
    omega
  have hW := p32_V_eq n (n + 1) hn
  have e1 := p32_pl_cod n (n + 1) (le_of_lt hn)
  have e2 := p32_pl_succ p32cod (p32T (n + 1)) n hn
  have e3 := p32_pl_le p32cod (p32T (n + 1)) (n + 1)
  rw [← p32_iter_T] at e3
  rw [← hW] at e2
  have hlt : p32L n + j < (iter (n + 1)).length := by omega
  rw [p32_W_eq _ (n + 1) hlt, p32_iter_T (n + 1), ← e1, hW]
  exact p32_get_flatMap _ _ _ _ hn (by rw [← hW]; exact hj)

theorem p32_blkA (n : ℕ) (h : p32V n = 0) :
    p32V (p32P n) = 0 ∧ p32V (p32P n + 1) = 1 := by
  have hl := p32_tau_lenA (p32V n) h
  have t0 := p32_structV n 0 (by omega)
  have t1 := p32_structV n 1 (by omega)
  rw [h] at t0 t1
  exact ⟨t0, t1⟩

theorem p32_cblkA (n : ℕ) (h : p32V n = 0) :
    p32cA (p32P n + 1) = p32cA (p32P n) + 1 ∧
    p32cB (p32P n + 1) = p32cB (p32P n) ∧
    p32cD (p32P n + 1) = p32cD (p32P n) ∧
    p32cA (p32P n + 2) = p32cA (p32P n) + 1 ∧
    p32cB (p32P n + 2) = p32cB (p32P n) + 1 ∧
    p32cD (p32P n + 2) = p32cD (p32P n) := by
  obtain ⟨s0, s1⟩ := p32_blkA n h
  obtain ⟨a1, b1, d1⟩ := p32_cnt0 (p32P n) (p32P n + 1) rfl s0
  obtain ⟨a2, b2, d2⟩ := p32_cnt1 (p32P n + 1) (p32P n + 2) rfl s1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p32_blkB (n : ℕ) (h : p32V n = 1) :
    p32V (p32P n) = 2 ∧ p32V (p32P n + 1) = 1 := by
  have hl := p32_tau_lenB (p32V n) h
  have t0 := p32_structV n 0 (by omega)
  have t1 := p32_structV n 1 (by omega)
  rw [h] at t0 t1
  exact ⟨t0, t1⟩

theorem p32_cblkB (n : ℕ) (h : p32V n = 1) :
    p32cA (p32P n + 1) = p32cA (p32P n) ∧
    p32cB (p32P n + 1) = p32cB (p32P n) ∧
    p32cD (p32P n + 1) = p32cD (p32P n) + 1 ∧
    p32cA (p32P n + 2) = p32cA (p32P n) ∧
    p32cB (p32P n + 2) = p32cB (p32P n) + 1 ∧
    p32cD (p32P n + 2) = p32cD (p32P n) + 1 := by
  obtain ⟨s0, s1⟩ := p32_blkB n h
  obtain ⟨a1, b1, d1⟩ := p32_cnt2 (p32P n) (p32P n + 1) rfl (by omega) (by omega)
  obtain ⟨a2, b2, d2⟩ := p32_cnt1 (p32P n + 1) (p32P n + 2) rfl s1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p32_blkD (n : ℕ) (h0 : p32V n ≠ 0) (h1 : p32V n ≠ 1) :
    p32V (p32P n) = 0 ∧ p32V (p32P n + 1) = 1 ∧ p32V (p32P n + 2) = 1 := by
  have hl := p32_tau_lenD (p32V n) h0 h1
  have t0 := p32_structV n 0 (by omega)
  have t1 := p32_structV n 1 (by omega)
  have t2 := p32_structV n 2 (by omega)
  rw [p32_tau_else _ h0 h1] at t0 t1 t2
  exact ⟨t0, t1, t2⟩

theorem p32_cblkD (n : ℕ) (h0 : p32V n ≠ 0) (h1 : p32V n ≠ 1) :
    p32cA (p32P n + 1) = p32cA (p32P n) + 1 ∧
    p32cB (p32P n + 1) = p32cB (p32P n) ∧
    p32cD (p32P n + 1) = p32cD (p32P n) ∧
    p32cA (p32P n + 2) = p32cA (p32P n) + 1 ∧
    p32cB (p32P n + 2) = p32cB (p32P n) + 1 ∧
    p32cD (p32P n + 2) = p32cD (p32P n) ∧
    p32cA (p32P n + 3) = p32cA (p32P n) + 1 ∧
    p32cB (p32P n + 3) = p32cB (p32P n) + 2 ∧
    p32cD (p32P n + 3) = p32cD (p32P n) := by
  obtain ⟨s0, s1, s2⟩ := p32_blkD n h0 h1
  obtain ⟨a1, b1, d1⟩ := p32_cnt0 (p32P n) (p32P n + 1) rfl s0
  obtain ⟨a2, b2, d2⟩ := p32_cnt1 (p32P n + 1) (p32P n + 2) rfl s1
  obtain ⟨a3, b3, d3⟩ := p32_cnt1 (p32P n + 2) (p32P n + 3) rfl s2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p32_PM (n : ℕ) : p32cA (p32P n) = p32cA n + p32cD n ∧
    p32cB (p32P n) = p32cA n + p32cB n + 2 * p32cD n ∧ p32cD (p32P n) = p32cB n := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    by_cases h0 : p32V n = 0
    · obtain ⟨c1, c2, c3⟩ := p32_cnt0 n (n + 1) rfl h0
      obtain ⟨-, -, -, b1, b2, b3⟩ := p32_cblkA n h0
      rw [(p32_PL_A n h0).1]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · by_cases h1 : p32V n = 1
      · obtain ⟨c1, c2, c3⟩ := p32_cnt1 n (n + 1) rfl h1
        obtain ⟨-, -, -, b1, b2, b3⟩ := p32_cblkB n h1
        rw [(p32_PL_B n h1).1]
        refine ⟨?_, ?_, ?_⟩ <;> omega
      · obtain ⟨c1, c2, c3⟩ := p32_cnt2 n (n + 1) rfl h0 h1
        obtain ⟨-, -, -, -, -, -, b1, b2, b3⟩ := p32_cblkD n h0 h1
        rw [(p32_PL_D n h0 h1).1]
        refine ⟨?_, ?_, ?_⟩ <;> omega

theorem p32_wblkA (n : ℕ) (h : p32V n = 0) : W (p32L n) = 0 ∧ W (p32L n + 1) = 0 := by
  have hl := p32_cod_lenA (p32V n) h
  have t0 := p32_structW n 0 (by omega)
  have t1 := p32_structW n 1 (by omega)
  rw [h] at t0 t1
  exact ⟨t0, t1⟩

theorem p32_wblkB (n : ℕ) (h : p32V n = 1) : W (p32L n) = 1 := by
  have hl := p32_cod_lenB (p32V n) h
  have t0 := p32_structW n 0 (by omega)
  rw [h] at t0
  exact t0

theorem p32_wblkD (n : ℕ) (h0 : p32V n ≠ 0) (h1 : p32V n ≠ 1) :
    W (p32L n) = 0 ∧ W (p32L n + 1) = 1 := by
  have hl := p32_cod_lenD (p32V n) h0 h1
  have t0 := p32_structW n 0 (by omega)
  have t1 := p32_structW n 1 (by omega)
  rw [p32_cod_else _ h0 h1] at t0 t1
  exact ⟨t0, t1⟩

def p32O (p : ℕ) : ℕ := Nat.count (fun i => W i = 1) p

theorem p32_O_pos (p p2 : ℕ) (hp : p2 = p + 1) (h : W p = 1) : p32O p2 = p32O p + 1 := by
  subst hp
  unfold p32O
  rw [Nat.count_succ, if_pos h]

theorem p32_O_neg (p p2 : ℕ) (hp : p2 = p + 1) (h : W p ≠ 1) : p32O p2 = p32O p := by
  subst hp
  unfold p32O
  rw [Nat.count_succ, if_neg h, add_zero]

theorem p32_OL (n : ℕ) : p32O (p32L n) = p32cB n + p32cD n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h0 : p32V n = 0
    · obtain ⟨c1, c2, c3⟩ := p32_cnt0 n (n + 1) rfl h0
      obtain ⟨w0, w1⟩ := p32_wblkA n h0
      have z1 := p32_O_neg (p32L n) (p32L n + 1) rfl (by omega)
      have z2 := p32_O_neg (p32L n + 1) (p32L n + 2) rfl (by omega)
      rw [(p32_PL_A n h0).2]
      omega
    · by_cases h1 : p32V n = 1
      · obtain ⟨c1, c2, c3⟩ := p32_cnt1 n (n + 1) rfl h1
        have w0 := p32_wblkB n h1
        have z1 := p32_O_pos (p32L n) (p32L n + 1) rfl w0
        rw [(p32_PL_B n h1).2]
        omega
      · obtain ⟨c1, c2, c3⟩ := p32_cnt2 n (n + 1) rfl h0 h1
        obtain ⟨w0, w1⟩ := p32_wblkD n h0 h1
        have z1 := p32_O_neg (p32L n) (p32L n + 1) rfl (by omega)
        have z2 := p32_O_pos (p32L n + 1) (p32L n + 2) rfl w1
        rw [(p32_PL_D n h0 h1).2]
        omega

theorem p32_loc (j : ℕ) : ∃ n i, j = p32L n + i ∧ i < (p32cod (p32V n)).length := by
  induction j with
  | zero => exact ⟨0, 0, rfl, p32_cod_pos _⟩
  | succ j ih =>
    obtain ⟨n, i, hj, hi⟩ := ih
    by_cases hlt : i + 1 < (p32cod (p32V n)).length
    · exact ⟨n, i + 1, by omega, hlt⟩
    · refine ⟨n + 1, 0, ?_, p32_cod_pos _⟩
      have e := p32_L_succ n
      omega

theorem p32_W_LP1 (n : ℕ) : W (p32L (p32P n + 1)) = 1 := by
  by_cases h0 : p32V n = 0
  · exact p32_wblkB (p32P n + 1) (p32_blkA n h0).2
  · by_cases h1 : p32V n = 1
    · exact p32_wblkB (p32P n + 1) (p32_blkB n h1).2
    · exact p32_wblkB (p32P n + 1) (p32_blkD n h0 h1).2.1

theorem p32_inf : (Set.ofPred (fun i => W i = 1)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨b, hb⟩
  have h1 := p32_W_LP1 (b + 1)
  have h2 : p32L (p32P (b + 1) + 1) ≤ b :=
    hb (show W (p32L (p32P (b + 1) + 1)) = 1 from h1)
  have h3 := p32_L_ge (p32P (b + 1) + 1)
  have h4 := p32_P_ge (b + 1)
  omega

theorem p32_a_spec (k : ℕ) : ∃ j, a (k + 1) = j + 1 ∧ W j = 1 ∧ p32O j = k := by
  have ha : a (k + 1) = Nat.nth (fun i => W i = 1) k + 1 := by
    unfold a
    rw [Nat.add_sub_cancel]
  exact ⟨Nat.nth (fun i => W i = 1) k, ha, Nat.nth_mem_of_infinite p32_inf k,
    Nat.count_nth_of_infinite p32_inf k⟩

theorem p32_a2 : a 2 = 5 := by
  have hc : Nat.count (fun i => W i = 1) 4 = 1 := by decide
  have hp : W 4 = 1 := by decide
  have h := Nat.nth_count (p := fun i => W i = 1) hp
  rw [hc] at h
  have e : a 2 = Nat.nth (fun i => W i = 1) 1 + 1 := rfl
  omega

def p32G2 (m a b d : ℝ) : ℝ := ((1) + (-2) * m) * a + ((1) + (-2) * m + (1) * m ^ 2) * b + ((1) +
    (-3) * m + (1) * m ^ 2) * d

def p32G3 (m a b d : ℝ) : ℝ := ((1) + (4) * m + (-2) * m ^ 2) * a + ((3) + (1) * m +
    (-1) * m ^ 2) * b + ((3) + (3) * m + (-2) * m ^ 2) * d

theorem p32_key2 (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (a b d x y z A B D : ℕ)
    (hA : A = a + d + x) (hB : B = a + b + 2 * d + y) (hD : D = b + z) :
    p32G2 m (A : ℝ) (B : ℝ) (D : ℝ) =
      ((-2) * m + (1) * m ^ 2) * p32G2 m (a : ℝ) (b : ℝ) (d : ℝ) + p32G2 m (x : ℝ) (y : ℝ)
          (z : ℝ) := by
  subst hA hB hD
  unfold p32G2
  push_cast
  linear_combination (((2)) * (a : ℝ) + ((2) + (-1) * m) * (b : ℝ) + ((3) + (-1) * m) *
      (d : ℝ)) * hm

theorem p32_key3 (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (a b d x y z A B D : ℕ)
    (hA : A = a + d + x) (hB : B = a + b + 2 * d + y) (hD : D = b + z) :
    p32G3 m (A : ℝ) (B : ℝ) (D : ℝ) =
      ((2) + (1) * m + (-1) * m ^ 2) * p32G3 m (a : ℝ) (b : ℝ) (d : ℝ) + p32G3 m (x : ℝ) (y : ℝ)
          (z : ℝ) := by
  subst hA hB hD
  unfold p32G3
  push_cast
  linear_combination (((2) + (-2) * m) * (a : ℝ) + ((-1) * m) * (b : ℝ) + ((1) + (-2) * m) *
      (d : ℝ)) * hm

theorem p32_fid (m a b d : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) :
    p32G2 m a b d - p32G3 m a b d = ((-2) + (-3) * m + (2) * m ^ 2) * ((2 * a + b + 2 * d) - m *
        (2 * a + d)) := by
  unfold p32G2 p32G3
  linear_combination (((4)) * a + (0) * b + ((2)) * d) * hm

theorem p32_lam (m : ℝ) (h1 : (22469 / 10000 : ℝ) ≤ m) (h2 : m ≤ (2247 / 1000 : ℝ)) :
    (27737 / 50000 : ℝ) ≤ (-2) * m + (1) * m ^ 2 ∧ (-2) * m + (1) * m ^ 2 ≤ (27751 / 50000 : ℝ) ∧
    (-40101 / 50000 : ℝ) ≤ (2) + (1) * m + (-1) * m ^ 2 ∧ (2) + (1) * m + (-1) * m ^ 2 ≤
        (-20041 / 25000 : ℝ) ∧
    (3391 / 2500 : ℝ) ≤ (-2) + (-3) * m + (2) * m ^ 2 ∧ (-2) + (-3) * m + (2) * m ^ 2 ≤
        (135703 / 100000 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [mul_nonneg (sub_nonneg.mpr h1)
      (sub_nonneg.mpr h1), mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

theorem p32_cb_e (m : ℝ) :
    (-1 / 100000 : ℝ) ≤ p32G2 m ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ∧ p32G2 m ((0 : ℕ) : ℝ)
        ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ≤ (1 / 100000 : ℝ) ∧
    (-1 / 100000 : ℝ) ≤ p32G3 m ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ∧ p32G3 m ((0 : ℕ) : ℝ)
        ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ≤ (1 / 100000 : ℝ) := by
  unfold p32G2 p32G3
  norm_num

theorem p32_cb_A (m : ℝ) (h1 : (22469 / 10000 : ℝ) ≤ m) (h2 : m ≤ (2247 / 1000 : ℝ)) :
    (-349401 / 100000 : ℝ) ≤ p32G2 m ((1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ∧ p32G2 m
        ((1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ≤ (-349379 / 100000 : ℝ) ∧
    (-11003 / 100000 : ℝ) ≤ p32G3 m ((1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ∧ p32G3 m
        ((1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ≤ (-219 / 2000 : ℝ) := by
  unfold p32G2 p32G3
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h1),
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

theorem p32_cb_D (m : ℝ) (h1 : (22469 / 10000 : ℝ) ≤ m) (h2 : m ≤ (2247 / 1000 : ℝ)) :
    (-2163 / 3125 : ℝ) ≤ p32G2 m ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ((1 : ℕ) : ℝ) ∧ p32G2 m ((0 : ℕ) : ℝ)
        ((0 : ℕ) : ℝ) ((1 : ℕ) : ℝ) ≤ (-34599 / 50000 : ℝ) ∧
    (-35703 / 100000 : ℝ) ≤ p32G3 m ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ((1 : ℕ) : ℝ) ∧ p32G3 m
        ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ((1 : ℕ) : ℝ) ≤ (-891 / 2500 : ℝ) := by
  unfold p32G2 p32G3
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h1),
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

theorem p32_cb_AB (m : ℝ) (h1 : (22469 / 10000 : ℝ) ≤ m) (h2 : m ≤ (2247 / 1000 : ℝ)) :
    (-96953 / 50000 : ℝ) ≤ p32G2 m ((1 : ℕ) : ℝ) ((1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ∧ p32G2 m
        ((1 : ℕ) : ℝ) ((1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ≤ (-96949 / 50000 : ℝ) ∧
    (2199 / 25000 : ℝ) ≤ p32G3 m ((1 : ℕ) : ℝ) ((1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ∧ p32G3 m ((1 : ℕ) : ℝ)
        ((1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ≤ (2221 / 25000 : ℝ) := by
  unfold p32G2 p32G3
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h1),
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

def p32RA (x y : ℝ) : Prop := (-313 / 200 : ℝ) ≤ x ∧ x ≤ (1 / 100 : ℝ) ∧
    (-367 / 1000 : ℝ) ≤ y ∧ y ≤ (297 / 1000 : ℝ)

def p32RB (x y : ℝ) : Prop := (-5059 / 1000 : ℝ) ≤ x ∧ x ≤ (-193 / 125 : ℝ) ∧
    (-113 / 200 : ℝ) ≤ y ∧ y ≤ (257 / 1000 : ℝ)

def p32RD (x y : ℝ) : Prop := (-703 / 250 : ℝ) ≤ x ∧ x ≤ (-213 / 250 : ℝ) ∧
    (-209 / 1000 : ℝ) ≤ y ∧ y ≤ (57 / 125 : ℝ)

theorem p32_tr_A0 (L2 L3 c2 c3 x y : ℝ) (hL2a : (27737 / 50000 : ℝ) ≤ L2)
    (hL2b : L2 ≤ (27751 / 50000 : ℝ))
    (hL3a : (-40101 / 50000 : ℝ) ≤ L3) (hL3b : L3 ≤ (-20041 / 25000 : ℝ))
        (hc2a : (-1 / 100000 : ℝ) ≤ c2) (hc2b : c2 ≤ (1 / 100000 : ℝ))
    (hc3a : (-1 / 100000 : ℝ) ≤ c3) (hc3b : c3 ≤ (1 / 100000 : ℝ)) (hR : p32RA x y) :
    p32RA (L2 * x + c2) (L3 * y + c3) := by
  unfold p32RA at hR ⊢
  obtain ⟨b1, b2, b3, b4⟩ := hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [mul_nonneg (sub_nonneg.mpr hL2a) (sub_nonneg.mpr b1),
      mul_nonneg (sub_nonneg.mpr hL2b) (sub_nonneg.mpr b2)]
  · linarith [mul_nonneg (sub_nonneg.mpr hL2a) (sub_nonneg.mpr b2),
      mul_nonneg (sub_nonneg.mpr hL2b) (sub_nonneg.mpr b1)]
  · linarith [mul_nonneg (sub_nonneg.mpr hL3a) (sub_nonneg.mpr b3),
      mul_nonneg (sub_nonneg.mpr hL3b) (sub_nonneg.mpr b4)]
  · linarith [mul_nonneg (sub_nonneg.mpr hL3a) (sub_nonneg.mpr b4),
      mul_nonneg (sub_nonneg.mpr hL3b) (sub_nonneg.mpr b3)]

theorem p32_tr_A1 (L2 L3 c2 c3 x y : ℝ) (hL2a : (27737 / 50000 : ℝ) ≤ L2)
    (hL2b : L2 ≤ (27751 / 50000 : ℝ))
    (hL3a : (-40101 / 50000 : ℝ) ≤ L3) (hL3b : L3 ≤ (-20041 / 25000 : ℝ))
        (hc2a : (-349401 / 100000 : ℝ) ≤ c2) (hc2b : c2 ≤ (-349379 / 100000 : ℝ))
    (hc3a : (-11003 / 100000 : ℝ) ≤ c3) (hc3b : c3 ≤ (-219 / 2000 : ℝ)) (hR : p32RA x y) :
    p32RB (L2 * x + c2) (L3 * y + c3) := by
  unfold p32RA at hR
  unfold p32RB
  obtain ⟨b1, b2, b3, b4⟩ := hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [mul_nonneg (sub_nonneg.mpr hL2a) (sub_nonneg.mpr b1),
      mul_nonneg (sub_nonneg.mpr hL2b) (sub_nonneg.mpr b2)]
  · linarith [mul_nonneg (sub_nonneg.mpr hL2a) (sub_nonneg.mpr b2),
      mul_nonneg (sub_nonneg.mpr hL2b) (sub_nonneg.mpr b1)]
  · linarith [mul_nonneg (sub_nonneg.mpr hL3a) (sub_nonneg.mpr b3),
      mul_nonneg (sub_nonneg.mpr hL3b) (sub_nonneg.mpr b4)]
  · linarith [mul_nonneg (sub_nonneg.mpr hL3a) (sub_nonneg.mpr b4),
      mul_nonneg (sub_nonneg.mpr hL3b) (sub_nonneg.mpr b3)]

theorem p32_tr_B0 (L2 L3 c2 c3 x y : ℝ) (hL2a : (27737 / 50000 : ℝ) ≤ L2)
    (hL2b : L2 ≤ (27751 / 50000 : ℝ))
    (hL3a : (-40101 / 50000 : ℝ) ≤ L3) (hL3b : L3 ≤ (-20041 / 25000 : ℝ))
        (hc2a : (-1 / 100000 : ℝ) ≤ c2) (hc2b : c2 ≤ (1 / 100000 : ℝ))
    (hc3a : (-1 / 100000 : ℝ) ≤ c3) (hc3b : c3 ≤ (1 / 100000 : ℝ)) (hR : p32RB x y) :
    p32RD (L2 * x + c2) (L3 * y + c3) := by
  unfold p32RB at hR
  unfold p32RD
  obtain ⟨b1, b2, b3, b4⟩ := hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [mul_nonneg (sub_nonneg.mpr hL2a) (sub_nonneg.mpr b1),
      mul_nonneg (sub_nonneg.mpr hL2b) (sub_nonneg.mpr b2)]
  · linarith [mul_nonneg (sub_nonneg.mpr hL2a) (sub_nonneg.mpr b2),
      mul_nonneg (sub_nonneg.mpr hL2b) (sub_nonneg.mpr b1)]
  · linarith [mul_nonneg (sub_nonneg.mpr hL3a) (sub_nonneg.mpr b3),
      mul_nonneg (sub_nonneg.mpr hL3b) (sub_nonneg.mpr b4)]
  · linarith [mul_nonneg (sub_nonneg.mpr hL3a) (sub_nonneg.mpr b4),
      mul_nonneg (sub_nonneg.mpr hL3b) (sub_nonneg.mpr b3)]

theorem p32_tr_B1 (L2 L3 c2 c3 x y : ℝ) (hL2a : (27737 / 50000 : ℝ) ≤ L2)
    (hL2b : L2 ≤ (27751 / 50000 : ℝ))
    (hL3a : (-40101 / 50000 : ℝ) ≤ L3) (hL3b : L3 ≤ (-20041 / 25000 : ℝ))
        (hc2a : (-2163 / 3125 : ℝ) ≤ c2) (hc2b : c2 ≤ (-34599 / 50000 : ℝ))
    (hc3a : (-35703 / 100000 : ℝ) ≤ c3) (hc3b : c3 ≤ (-891 / 2500 : ℝ)) (hR : p32RB x y) :
    p32RB (L2 * x + c2) (L3 * y + c3) := by
  unfold p32RB at hR ⊢
  obtain ⟨b1, b2, b3, b4⟩ := hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [mul_nonneg (sub_nonneg.mpr hL2a) (sub_nonneg.mpr b1),
      mul_nonneg (sub_nonneg.mpr hL2b) (sub_nonneg.mpr b2)]
  · linarith [mul_nonneg (sub_nonneg.mpr hL2a) (sub_nonneg.mpr b2),
      mul_nonneg (sub_nonneg.mpr hL2b) (sub_nonneg.mpr b1)]
  · linarith [mul_nonneg (sub_nonneg.mpr hL3a) (sub_nonneg.mpr b3),
      mul_nonneg (sub_nonneg.mpr hL3b) (sub_nonneg.mpr b4)]
  · linarith [mul_nonneg (sub_nonneg.mpr hL3a) (sub_nonneg.mpr b4),
      mul_nonneg (sub_nonneg.mpr hL3b) (sub_nonneg.mpr b3)]

theorem p32_tr_D0 (L2 L3 c2 c3 x y : ℝ) (hL2a : (27737 / 50000 : ℝ) ≤ L2)
    (hL2b : L2 ≤ (27751 / 50000 : ℝ))
    (hL3a : (-40101 / 50000 : ℝ) ≤ L3) (hL3b : L3 ≤ (-20041 / 25000 : ℝ))
        (hc2a : (-1 / 100000 : ℝ) ≤ c2) (hc2b : c2 ≤ (1 / 100000 : ℝ))
    (hc3a : (-1 / 100000 : ℝ) ≤ c3) (hc3b : c3 ≤ (1 / 100000 : ℝ)) (hR : p32RD x y) :
    p32RA (L2 * x + c2) (L3 * y + c3) := by
  unfold p32RD at hR
  unfold p32RA
  obtain ⟨b1, b2, b3, b4⟩ := hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [mul_nonneg (sub_nonneg.mpr hL2a) (sub_nonneg.mpr b1),
      mul_nonneg (sub_nonneg.mpr hL2b) (sub_nonneg.mpr b2)]
  · linarith [mul_nonneg (sub_nonneg.mpr hL2a) (sub_nonneg.mpr b2),
      mul_nonneg (sub_nonneg.mpr hL2b) (sub_nonneg.mpr b1)]
  · linarith [mul_nonneg (sub_nonneg.mpr hL3a) (sub_nonneg.mpr b3),
      mul_nonneg (sub_nonneg.mpr hL3b) (sub_nonneg.mpr b4)]
  · linarith [mul_nonneg (sub_nonneg.mpr hL3a) (sub_nonneg.mpr b4),
      mul_nonneg (sub_nonneg.mpr hL3b) (sub_nonneg.mpr b3)]

theorem p32_tr_D1 (L2 L3 c2 c3 x y : ℝ) (hL2a : (27737 / 50000 : ℝ) ≤ L2)
    (hL2b : L2 ≤ (27751 / 50000 : ℝ))
    (hL3a : (-40101 / 50000 : ℝ) ≤ L3) (hL3b : L3 ≤ (-20041 / 25000 : ℝ))
        (hc2a : (-349401 / 100000 : ℝ) ≤ c2) (hc2b : c2 ≤ (-349379 / 100000 : ℝ))
    (hc3a : (-11003 / 100000 : ℝ) ≤ c3) (hc3b : c3 ≤ (-219 / 2000 : ℝ)) (hR : p32RD x y) :
    p32RB (L2 * x + c2) (L3 * y + c3) := by
  unfold p32RD at hR
  unfold p32RB
  obtain ⟨b1, b2, b3, b4⟩ := hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [mul_nonneg (sub_nonneg.mpr hL2a) (sub_nonneg.mpr b1),
      mul_nonneg (sub_nonneg.mpr hL2b) (sub_nonneg.mpr b2)]
  · linarith [mul_nonneg (sub_nonneg.mpr hL2a) (sub_nonneg.mpr b2),
      mul_nonneg (sub_nonneg.mpr hL2b) (sub_nonneg.mpr b1)]
  · linarith [mul_nonneg (sub_nonneg.mpr hL3a) (sub_nonneg.mpr b3),
      mul_nonneg (sub_nonneg.mpr hL3b) (sub_nonneg.mpr b4)]
  · linarith [mul_nonneg (sub_nonneg.mpr hL3a) (sub_nonneg.mpr b4),
      mul_nonneg (sub_nonneg.mpr hL3b) (sub_nonneg.mpr b3)]

theorem p32_tr_D2 (L2 L3 c2 c3 x y : ℝ) (hL2a : (27737 / 50000 : ℝ) ≤ L2)
    (hL2b : L2 ≤ (27751 / 50000 : ℝ))
    (hL3a : (-40101 / 50000 : ℝ) ≤ L3) (hL3b : L3 ≤ (-20041 / 25000 : ℝ))
        (hc2a : (-96953 / 50000 : ℝ) ≤ c2) (hc2b : c2 ≤ (-96949 / 50000 : ℝ))
    (hc3a : (2199 / 25000 : ℝ) ≤ c3) (hc3b : c3 ≤ (2221 / 25000 : ℝ)) (hR : p32RD x y) :
    p32RB (L2 * x + c2) (L3 * y + c3) := by
  unfold p32RD at hR
  unfold p32RB
  obtain ⟨b1, b2, b3, b4⟩ := hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [mul_nonneg (sub_nonneg.mpr hL2a) (sub_nonneg.mpr b1),
      mul_nonneg (sub_nonneg.mpr hL2b) (sub_nonneg.mpr b2)]
  · linarith [mul_nonneg (sub_nonneg.mpr hL2a) (sub_nonneg.mpr b2),
      mul_nonneg (sub_nonneg.mpr hL2b) (sub_nonneg.mpr b1)]
  · linarith [mul_nonneg (sub_nonneg.mpr hL3a) (sub_nonneg.mpr b3),
      mul_nonneg (sub_nonneg.mpr hL3b) (sub_nonneg.mpr b4)]
  · linarith [mul_nonneg (sub_nonneg.mpr hL3a) (sub_nonneg.mpr b4),
      mul_nonneg (sub_nonneg.mpr hL3b) (sub_nonneg.mpr b3)]

def p32B (m : ℝ) (q : ℕ) : Prop :=
  (p32V q = 0 → p32RA (p32G2 m (p32cA (q)) (p32cB (q)) (p32cD (q))) (p32G3 m (p32cA (q)) (p32cB
      (q)) (p32cD (q)))) ∧
  (p32V q = 1 → p32RB (p32G2 m (p32cA (q)) (p32cB (q)) (p32cD (q))) (p32G3 m (p32cA (q)) (p32cB
      (q)) (p32cD (q)))) ∧
  (p32V q ≠ 0 → p32V q ≠ 1 → p32RD (p32G2 m (p32cA (q)) (p32cB (q)) (p32cD (q))) (p32G3 m (p32cA
      (q)) (p32cB (q)) (p32cD (q))))

theorem p32_B_ofA (m : ℝ) (q : ℕ) (hV : p32V q = 0)
    (h : p32RA (p32G2 m (p32cA (q)) (p32cB (q)) (p32cD (q))) (p32G3 m (p32cA (q)) (p32cB (q))
        (p32cD (q)))) : p32B m q :=
  ⟨fun _ => h, fun h1 => absurd hV (by omega), fun h0 _ => absurd hV h0⟩

theorem p32_B_ofB (m : ℝ) (q : ℕ) (hV : p32V q = 1)
    (h : p32RB (p32G2 m (p32cA (q)) (p32cB (q)) (p32cD (q))) (p32G3 m (p32cA (q)) (p32cB (q))
        (p32cD (q)))) : p32B m q :=
  ⟨fun h0 => absurd hV (by omega), fun _ => h, fun _ h1 => absurd hV h1⟩

theorem p32_B_ofD (m : ℝ) (q : ℕ) (hV : p32V q = 2)
    (h : p32RD (p32G2 m (p32cA (q)) (p32cB (q)) (p32cD (q))) (p32G3 m (p32cA (q)) (p32cB (q))
        (p32cD (q)))) : p32B m q :=
  ⟨fun h0 => absurd hV (by omega), fun h1 => absurd hV (by omega), fun _ _ => h⟩

theorem p32_B_stepA0 (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (h1 : (22469 / 10000 : ℝ) ≤ m)
    (h2 : m ≤ (2247 / 1000 : ℝ)) (n : ℕ)
    (hB : p32B m n) (hV : p32V n = 0) : p32B m (p32P n) := by
  obtain ⟨s0, s1⟩ := p32_blkA n hV
  obtain ⟨i1, i2, i3⟩ := p32_PM n
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := p32_cblkA n hV
  have hR := hB.1 hV
  obtain ⟨l2a, l2b, l3a, l3b, -, -⟩ := p32_lam m h1 h2
  obtain ⟨k1, k2, k3, k4⟩ := p32_cb_e m
  refine p32_B_ofA m _ s0 ?_
  have g2 := p32_key2 m hm (p32cA n) (p32cB n) (p32cD n) 0 0 0 (p32cA (p32P n)) (p32cB (p32P n))
    (p32cD (p32P n)) (by omega) (by omega) (by omega)
  have g3 := p32_key3 m hm (p32cA n) (p32cB n) (p32cD n) 0 0 0 (p32cA (p32P n)) (p32cB (p32P n))
    (p32cD (p32P n)) (by omega) (by omega) (by omega)
  rw [g2, g3]
  exact p32_tr_A0 _ _ _ _ _ _ l2a l2b l3a l3b k1 k2 k3 k4 hR

theorem p32_B_stepA1 (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (h1 : (22469 / 10000 : ℝ) ≤ m)
    (h2 : m ≤ (2247 / 1000 : ℝ)) (n : ℕ)
    (hB : p32B m n) (hV : p32V n = 0) : p32B m (p32P n + 1) := by
  obtain ⟨s0, s1⟩ := p32_blkA n hV
  obtain ⟨i1, i2, i3⟩ := p32_PM n
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := p32_cblkA n hV
  have hR := hB.1 hV
  obtain ⟨l2a, l2b, l3a, l3b, -, -⟩ := p32_lam m h1 h2
  obtain ⟨k1, k2, k3, k4⟩ := p32_cb_A m h1 h2
  refine p32_B_ofB m _ s1 ?_
  have g2 := p32_key2 m hm (p32cA n) (p32cB n) (p32cD n) 1 0 0 (p32cA (p32P n + 1)) (p32cB
      (p32P n + 1))
    (p32cD (p32P n + 1)) (by omega) (by omega) (by omega)
  have g3 := p32_key3 m hm (p32cA n) (p32cB n) (p32cD n) 1 0 0 (p32cA (p32P n + 1)) (p32cB
      (p32P n + 1))
    (p32cD (p32P n + 1)) (by omega) (by omega) (by omega)
  rw [g2, g3]
  exact p32_tr_A1 _ _ _ _ _ _ l2a l2b l3a l3b k1 k2 k3 k4 hR

theorem p32_B_stepB0 (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (h1 : (22469 / 10000 : ℝ) ≤ m)
    (h2 : m ≤ (2247 / 1000 : ℝ)) (n : ℕ)
    (hB : p32B m n) (hV : p32V n = 1) : p32B m (p32P n) := by
  obtain ⟨s0, s1⟩ := p32_blkB n hV
  obtain ⟨i1, i2, i3⟩ := p32_PM n
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := p32_cblkB n hV
  have hR := hB.2.1 hV
  obtain ⟨l2a, l2b, l3a, l3b, -, -⟩ := p32_lam m h1 h2
  obtain ⟨k1, k2, k3, k4⟩ := p32_cb_e m
  refine p32_B_ofD m _ s0 ?_
  have g2 := p32_key2 m hm (p32cA n) (p32cB n) (p32cD n) 0 0 0 (p32cA (p32P n)) (p32cB (p32P n))
    (p32cD (p32P n)) (by omega) (by omega) (by omega)
  have g3 := p32_key3 m hm (p32cA n) (p32cB n) (p32cD n) 0 0 0 (p32cA (p32P n)) (p32cB (p32P n))
    (p32cD (p32P n)) (by omega) (by omega) (by omega)
  rw [g2, g3]
  exact p32_tr_B0 _ _ _ _ _ _ l2a l2b l3a l3b k1 k2 k3 k4 hR

theorem p32_B_stepB1 (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (h1 : (22469 / 10000 : ℝ) ≤ m)
    (h2 : m ≤ (2247 / 1000 : ℝ)) (n : ℕ)
    (hB : p32B m n) (hV : p32V n = 1) : p32B m (p32P n + 1) := by
  obtain ⟨s0, s1⟩ := p32_blkB n hV
  obtain ⟨i1, i2, i3⟩ := p32_PM n
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := p32_cblkB n hV
  have hR := hB.2.1 hV
  obtain ⟨l2a, l2b, l3a, l3b, -, -⟩ := p32_lam m h1 h2
  obtain ⟨k1, k2, k3, k4⟩ := p32_cb_D m h1 h2
  refine p32_B_ofB m _ s1 ?_
  have g2 := p32_key2 m hm (p32cA n) (p32cB n) (p32cD n) 0 0 1 (p32cA (p32P n + 1)) (p32cB
      (p32P n + 1))
    (p32cD (p32P n + 1)) (by omega) (by omega) (by omega)
  have g3 := p32_key3 m hm (p32cA n) (p32cB n) (p32cD n) 0 0 1 (p32cA (p32P n + 1)) (p32cB
      (p32P n + 1))
    (p32cD (p32P n + 1)) (by omega) (by omega) (by omega)
  rw [g2, g3]
  exact p32_tr_B1 _ _ _ _ _ _ l2a l2b l3a l3b k1 k2 k3 k4 hR

theorem p32_B_stepD0 (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (h1 : (22469 / 10000 : ℝ) ≤ m)
    (h2 : m ≤ (2247 / 1000 : ℝ)) (n : ℕ)
    (hB : p32B m n) (hV0 : p32V n ≠ 0) (hV1 : p32V n ≠ 1) : p32B m (p32P n) := by
  obtain ⟨s0, s1, s2⟩ := p32_blkD n hV0 hV1
  obtain ⟨i1, i2, i3⟩ := p32_PM n
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := p32_cblkD n hV0 hV1
  have hR := hB.2.2 hV0 hV1
  obtain ⟨l2a, l2b, l3a, l3b, -, -⟩ := p32_lam m h1 h2
  obtain ⟨k1, k2, k3, k4⟩ := p32_cb_e m
  refine p32_B_ofA m _ s0 ?_
  have g2 := p32_key2 m hm (p32cA n) (p32cB n) (p32cD n) 0 0 0 (p32cA (p32P n)) (p32cB (p32P n))
    (p32cD (p32P n)) (by omega) (by omega) (by omega)
  have g3 := p32_key3 m hm (p32cA n) (p32cB n) (p32cD n) 0 0 0 (p32cA (p32P n)) (p32cB (p32P n))
    (p32cD (p32P n)) (by omega) (by omega) (by omega)
  rw [g2, g3]
  exact p32_tr_D0 _ _ _ _ _ _ l2a l2b l3a l3b k1 k2 k3 k4 hR

theorem p32_B_stepD1 (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (h1 : (22469 / 10000 : ℝ) ≤ m)
    (h2 : m ≤ (2247 / 1000 : ℝ)) (n : ℕ)
    (hB : p32B m n) (hV0 : p32V n ≠ 0) (hV1 : p32V n ≠ 1) : p32B m (p32P n + 1) := by
  obtain ⟨s0, s1, s2⟩ := p32_blkD n hV0 hV1
  obtain ⟨i1, i2, i3⟩ := p32_PM n
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := p32_cblkD n hV0 hV1
  have hR := hB.2.2 hV0 hV1
  obtain ⟨l2a, l2b, l3a, l3b, -, -⟩ := p32_lam m h1 h2
  obtain ⟨k1, k2, k3, k4⟩ := p32_cb_A m h1 h2
  refine p32_B_ofB m _ s1 ?_
  have g2 := p32_key2 m hm (p32cA n) (p32cB n) (p32cD n) 1 0 0 (p32cA (p32P n + 1)) (p32cB
      (p32P n + 1))
    (p32cD (p32P n + 1)) (by omega) (by omega) (by omega)
  have g3 := p32_key3 m hm (p32cA n) (p32cB n) (p32cD n) 1 0 0 (p32cA (p32P n + 1)) (p32cB
      (p32P n + 1))
    (p32cD (p32P n + 1)) (by omega) (by omega) (by omega)
  rw [g2, g3]
  exact p32_tr_D1 _ _ _ _ _ _ l2a l2b l3a l3b k1 k2 k3 k4 hR

theorem p32_B_stepD2 (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (h1 : (22469 / 10000 : ℝ) ≤ m)
    (h2 : m ≤ (2247 / 1000 : ℝ)) (n : ℕ)
    (hB : p32B m n) (hV0 : p32V n ≠ 0) (hV1 : p32V n ≠ 1) : p32B m (p32P n + 2) := by
  obtain ⟨s0, s1, s2⟩ := p32_blkD n hV0 hV1
  obtain ⟨i1, i2, i3⟩ := p32_PM n
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := p32_cblkD n hV0 hV1
  have hR := hB.2.2 hV0 hV1
  obtain ⟨l2a, l2b, l3a, l3b, -, -⟩ := p32_lam m h1 h2
  obtain ⟨k1, k2, k3, k4⟩ := p32_cb_AB m h1 h2
  refine p32_B_ofB m _ s2 ?_
  have g2 := p32_key2 m hm (p32cA n) (p32cB n) (p32cD n) 1 1 0 (p32cA (p32P n + 2)) (p32cB
      (p32P n + 2))
    (p32cD (p32P n + 2)) (by omega) (by omega) (by omega)
  have g3 := p32_key3 m hm (p32cA n) (p32cB n) (p32cD n) 1 1 0 (p32cA (p32P n + 2)) (p32cB
      (p32P n + 2))
    (p32cD (p32P n + 2)) (by omega) (by omega) (by omega)
  rw [g2, g3]
  exact p32_tr_D2 _ _ _ _ _ _ l2a l2b l3a l3b k1 k2 k3 k4 hR

theorem p32_V0 : p32V 0 = 0 := by decide

theorem p32_B0 (m : ℝ) : p32B m 0 := by
  refine p32_B_ofA m 0 p32_V0 ?_
  have ea : p32cA 0 = 0 := rfl
  have eb : p32cB 0 = 0 := rfl
  have ed : p32cD 0 = 0 := rfl
  rw [ea, eb, ed]
  unfold p32RA p32G2 p32G3
  norm_num

theorem p32_inv (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (hm1 : (22469 / 10000 : ℝ) ≤ m)
    (hm2 : m ≤ (2247 / 1000 : ℝ)) (n : ℕ) :
    ∀ q, q < p32P n → p32B m q := by
  induction n with
  | zero =>
    intro q hq
    have e := p32_P0
    omega
  | succ n ih =>
    have hB : p32B m n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        exact p32_B0 m
      · have h3 := p32_P_ge n
        exact ih n (by omega)
    intro q hq
    rcases Nat.lt_or_ge q (p32P n) with h | h
    · exact ih q h
    · by_cases h0 : p32V n = 0
      · have e := (p32_PL_A n h0).1
        have h3 : q = p32P n ∨ q = p32P n + 1 := by omega
        rcases h3 with rfl | rfl
        · exact p32_B_stepA0 m hm hm1 hm2 n hB h0
        · exact p32_B_stepA1 m hm hm1 hm2 n hB h0
      · by_cases h1 : p32V n = 1
        · have e := (p32_PL_B n h1).1
          have h3 : q = p32P n ∨ q = p32P n + 1 := by omega
          rcases h3 with rfl | rfl
          · exact p32_B_stepB0 m hm hm1 hm2 n hB h1
          · exact p32_B_stepB1 m hm hm1 hm2 n hB h1
        · have e := (p32_PL_D n h0 h1).1
          have h3 : q = p32P n ∨ q = p32P n + 1 ∨ q = p32P n + 2 := by omega
          rcases h3 with rfl | rfl | rfl
          · exact p32_B_stepD0 m hm hm1 hm2 n hB h0 h1
          · exact p32_B_stepD1 m hm hm1 hm2 n hB h0 h1
          · exact p32_B_stepD2 m hm hm1 hm2 n hB h0 h1

theorem p32_B_all (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (h1 : (22469 / 10000 : ℝ) ≤ m)
    (h2 : m ≤ (2247 / 1000 : ℝ)) (q : ℕ) : p32B m q := by
  have h3 := p32_P_ge (q + 1)
  exact p32_inv m hm h1 h2 (q + 1) q (by omega)

theorem p32_fbB (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (h1 : (22469 / 10000 : ℝ) ≤ m)
    (h2 : m ≤ (2247 / 1000 : ℝ)) (a b d : ℝ)
    (hR : p32RB (p32G2 m a b d) (p32G3 m a b d)) :
    (-98 / 25 : ℝ) ≤ (2 * a + b + 2 * d) - m * (2 * a + d) ∧
      (2 * a + b + 2 * d) - m * (2 * a + d) ≤ (-18 / 25 : ℝ) := by
  have e := p32_fid m a b d hm
  obtain ⟨-, -, -, -, d1, d2⟩ := p32_lam m h1 h2
  unfold p32RB at hR
  obtain ⟨b1, b2, b3, b4⟩ := hR
  have hd : (0 : ℝ) < (-2) + (-3) * m + (2) * m ^ 2 := by linarith
  constructor
  · by_contra hc
    have h3 := mul_lt_mul_of_pos_left (not_le.mp hc) hd
    linarith
  · by_contra hc
    have h3 := mul_lt_mul_of_pos_left (not_le.mp hc) hd
    linarith

theorem p32_fbD (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (h1 : (22469 / 10000 : ℝ) ≤ m)
    (h2 : m ≤ (2247 / 1000 : ℝ)) (a b d : ℝ)
    (hR : p32RD (p32G2 m a b d) (p32G3 m a b d)) :
    (-5 / 2 : ℝ) ≤ (2 * a + b + 2 * d) - m * (2 * a + d) ∧
      (2 * a + b + 2 * d) - m * (2 * a + d) ≤ (-47 / 100 : ℝ) := by
  have e := p32_fid m a b d hm
  obtain ⟨-, -, -, -, d1, d2⟩ := p32_lam m h1 h2
  unfold p32RD at hR
  obtain ⟨b1, b2, b3, b4⟩ := hR
  have hd : (0 : ℝ) < (-2) + (-3) * m + (2) * m ^ 2 := by linarith
  constructor
  · by_contra hc
    have h3 := mul_lt_mul_of_pos_left (not_le.mp hc) hd
    linarith
  · by_contra hc
    have h3 := mul_lt_mul_of_pos_left (not_le.mp hc) hd
    linarith

theorem p32_bound (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (h1 : (22469 / 10000 : ℝ) ≤ m)
    (h2 : m ≤ (2247 / 1000 : ℝ)) (k : ℕ) :
    -(1 / 2 : ℝ) ≤ (m - 1) * (a (k + 1) : ℝ) - m * ((k : ℝ) + 1) ∧
      (m - 1) * (a (k + 1) : ℝ) - m * ((k : ℝ) + 1) ≤ 3 := by
  obtain ⟨j, hj, hW, hZ⟩ := p32_a_spec k
  obtain ⟨n, i, hji, hi⟩ := p32_loc j
  have hB := p32_B_all m hm h1 h2 n
  have hZL := p32_OL n
  have hL : ((p32L n : ℕ) : ℝ) = 2 * (p32cA n : ℝ) + (p32cB n : ℝ) + 2 * (p32cD n : ℝ) := by
    unfold p32L
    push_cast
    ring
  rw [hj]
  by_cases h0 : p32V n = 0
  · obtain ⟨w0, w1⟩ := p32_wblkA n h0
    have e := p32_cod_lenA _ h0
    have hi2 : i = 0 ∨ i = 1 := by omega
    rcases hi2 with rfl | rfl
    · have hj0 : j = p32L n := by omega
      subst hj0
      exact absurd hW (by omega)
    · have hj0 : j = p32L n + 1 := by omega
      subst hj0
      exact absurd hW (by omega)
  · by_cases h1' : p32V n = 1
    · have w0 := p32_wblkB n h1'
      have hf := p32_fbB m hm h1 h2 _ _ _ (hB.2.1 h1')
      have e := p32_cod_lenB _ h1'
      have hj0 : j = p32L n := by omega
      subst hj0
      have hk : k = p32cB n + p32cD n := by omega
      subst hk
      push_cast
      rw [hL]
      constructor <;> linarith [hf.1, hf.2]
    · obtain ⟨w0, w1⟩ := p32_wblkD n h0 h1'
      have hf := p32_fbD m hm h1 h2 _ _ _ (hB.2.2 h0 h1')
      have e := p32_cod_lenD _ h0 h1'
      have hi2 : i = 0 ∨ i = 1 := by omega
      rcases hi2 with rfl | rfl
      · have hj0 : j = p32L n := by omega
        subst hj0
        exact absurd hW (by omega)
      · have hj0 : j = p32L n + 1 := by omega
        subst hj0
        have z1 := p32_O_neg (p32L n) (p32L n + 1) rfl (by omega)
        have hk : k = p32cB n + p32cD n := by omega
        subst hk
        push_cast
        rw [hL]
        constructor <;> linarith [hf.1, hf.2]

theorem p32_root : ∃ m : ℝ, (22469 / 10000 : ℝ) ≤ m ∧ m ≤
    (2247 / 1000 : ℝ) ∧ m ^ 3 - 2 * m ^ 2 - m + 1 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 3 - 2 * x ^ 2 - x + 1)
      (Set.Icc (22469 / 10000 : ℝ) (2247 / 1000 : ℝ)) := by fun_prop
  have h := intermediate_value_Icc (show (22469 / 10000 : ℝ) ≤ (2247 / 1000 : ℝ) by norm_num) hc
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 - 2 * x ^ 2 - x + 1) (22469 / 10000 : ℝ))
      ((fun x : ℝ => x ^ 3 - 2 * x ^ 2 - x + 1) (2247 / 1000 : ℝ)) :=
    Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨m, hmI, hmv⟩ := h h0
  exact ⟨m, hmI.1, hmI.2, hmv⟩

theorem p32_quot (m A N : ℝ) (hN : 0 < N) (hs : (12469 / 10000 : ℝ) ≤ m - 1)
    (h1 : -(1 / 2 : ℝ) ≤ (m - 1) * A - m * N) (h2 : (m - 1) * A - m * N ≤ 3) :
    -(3 / N) ≤ A / N - m / (m - 1) ∧ A / N - m / (m - 1) ≤ 3 / N := by
  have hs0 : (0 : ℝ) < m - 1 := by linarith
  have e := div_sub_div A m hN.ne' hs0.ne'
  have hp : (0 : ℝ) < N * (m - 1) := mul_pos hN hs0
  have q1 := mul_nonneg hN.le (sub_nonneg.mpr hs)
  rw [e, ← neg_div]
  constructor
  · rw [div_le_div_iff₀ hN hp]
    linarith [mul_nonneg hN.le (sub_nonneg.mpr h1), q1]
  · rw [div_le_div_iff₀ hp hN]
    linarith [mul_nonneg hN.le (sub_nonneg.mpr h2), q1]

theorem p32_quot2 (m A N : ℝ) (hN : 3 ≤ N) (hs : (12469 / 10000 : ℝ) ≤ m - 1)
    (h1 : -(1 / 2 : ℝ) ≤ (m - 1) * A - m * N) (h2 : (m - 1) * A - m * N ≤ 3) :
    -2 < A / N - m / (m - 1) ∧ A / N - m / (m - 1) < 1 := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hs0 : (0 : ℝ) < m - 1 := by linarith
  have e := div_sub_div A m hN0.ne' hs0.ne'
  have hp : (0 : ℝ) < N * (m - 1) := mul_pos hN0 hs0
  have q1 := mul_nonneg (sub_nonneg.mpr hN) (sub_nonneg.mpr hs)
  rw [e]
  constructor
  · rw [lt_div_iff₀ hp]
    linarith
  · rw [div_lt_one hp]
    linarith

theorem p32_all (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (h1 : (22469 / 10000 : ℝ) ≤ m)
    (h2 : m ≤ (2247 / 1000 : ℝ)) (n : ℕ) (hn : 1 ≤ n) :
    -(1 / 2 : ℝ) ≤ (m - 1) * (a n : ℝ) - m * (n : ℝ) ∧
      (m - 1) * (a n : ℝ) - m * (n : ℝ) ≤ 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hb := p32_bound m hm h1 h2 k
  push_cast
  constructor <;> linarith [hb.1, hb.2]

end A286061Corrected

open OMA.S_oeis_a286061 A286061Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a286061.main := by
  obtain ⟨m, hm1, hm2, hm⟩ := p32_root
  have hs : (12469 / 10000 : ℝ) ≤ m - 1 := by linarith
  have hs0 : (0 : ℝ) < m - 1 := by linarith
  have hw1 : (9 / 5 : ℝ) ≤ m / (m - 1) := by
    rw [le_div_iff₀ hs0]
    linarith
  have hw2 : m / (m - 1) < (181 / 100 : ℝ) := by
    rw [div_lt_iff₀ hs0]
    linarith
  have hq : ∀ n : ℕ, 1 ≤ n → -(3 / (n : ℝ)) ≤ (a n : ℝ) / n - m / (m - 1) ∧
      (a n : ℝ) / n - m / (m - 1) ≤ 3 / (n : ℝ) := by
    intro n hn
    have hb := p32_all m hm hm1 hm2 n hn
    exact p32_quot m _ _ (Nat.cast_pos.mpr (by omega)) hs hb.1 hb.2
  refine ⟨m / (m - 1), ⟨by norm_num; linarith, by norm_num; linarith⟩, ?_, ?_⟩
  · have hlow : Filter.Tendsto (fun n : ℕ => m / (m - 1) - 3 / (n : ℝ)) Filter.atTop
        (nhds (m / (m - 1) - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat 3)
    have hup : Filter.Tendsto (fun n : ℕ => m / (m - 1) + 3 / (n : ℝ)) Filter.atTop
        (nhds (m / (m - 1) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 3)
    rw [sub_zero] at hlow
    rw [add_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      show m / (m - 1) - 3 / (n : ℝ) ≤ (a n : ℝ) / n
      linarith [(hq n hn).1]
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      show (a n : ℝ) / n ≤ m / (m - 1) + 3 / (n : ℝ)
      linarith [(hq n hn).2]
  · intro n hn
    rcases Nat.lt_or_ge n 3 with h3 | h3
    · have h2 : n = 2 := by omega
      subst h2
      rw [p32_a2]
      push_cast
      constructor <;> linarith
    · have hb := p32_all m hm hm1 hm2 n (by omega)
      exact p32_quot2 m _ _ (by exact_mod_cast h3) hs hb.1 hb.2

