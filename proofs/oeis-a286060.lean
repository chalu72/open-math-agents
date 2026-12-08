import OMAStatements.S_oeis_a286060

import Mathlib

/-!
# OEIS A286060: a(n)/n -> m = 2.2469..., and -1 < a(n)/n - m < 2 for n >= 3

The word is the coding A = 00, B = 1, D = 01 of the fixed point of A -> AB, B -> DB, D -> ABB (cubic Pisot);
a rectangle invariant for two contracted functionals gives -3.9 <= a(n) - m n <= 0.
-/

namespace A286060Corrected
open OMA.S_oeis_a286060

def p31tau : ℕ → List ℕ
  | 0 => [0, 1]
  | 1 => [2, 1]
  | _ => [0, 1, 1]

def p31cod : ℕ → List ℕ
  | 0 => [0, 0]
  | 1 => [1]
  | _ => [0, 1]

theorem p31_tau_else (x : ℕ) (h0 : x ≠ 0) (h1 : x ≠ 1) : p31tau x = [0, 1, 1] := by
  rcases x with _ | _ | x
  · exact absurd rfl h0
  · exact absurd rfl h1
  · rfl

theorem p31_cod_else (x : ℕ) (h0 : x ≠ 0) (h1 : x ≠ 1) : p31cod x = [0, 1] := by
  rcases x with _ | _ | x
  · exact absurd rfl h0
  · exact absurd rfl h1
  · rfl

theorem p31_tau_lenA (x : ℕ) (h : x = 0) : (p31tau x).length = 2 := by
  subst h
  rfl

theorem p31_tau_lenB (x : ℕ) (h : x = 1) : (p31tau x).length = 2 := by
  subst h
  rfl

theorem p31_tau_lenD (x : ℕ) (h0 : x ≠ 0) (h1 : x ≠ 1) : (p31tau x).length = 3 := by
  rcases x with _ | _ | x
  · exact absurd rfl h0
  · exact absurd rfl h1
  · rfl

theorem p31_cod_lenA (x : ℕ) (h : x = 0) : (p31cod x).length = 2 := by
  subst h
  rfl

theorem p31_cod_lenB (x : ℕ) (h : x = 1) : (p31cod x).length = 1 := by
  subst h
  rfl

theorem p31_cod_lenD (x : ℕ) (h0 : x ≠ 0) (h1 : x ≠ 1) : (p31cod x).length = 2 := by
  rcases x with _ | _ | x
  · exact absurd rfl h0
  · exact absurd rfl h1
  · rfl

theorem p31_tau_ge (x : ℕ) : 2 ≤ (p31tau x).length := by
  by_cases h0 : x = 0
  · have e := p31_tau_lenA x h0
    omega
  · by_cases h1 : x = 1
    · have e := p31_tau_lenB x h1
      omega
    · have e := p31_tau_lenD x h0 h1
      omega

theorem p31_cod_pos (x : ℕ) : 1 ≤ (p31cod x).length := by
  by_cases h0 : x = 0
  · have e := p31_cod_lenA x h0
    omega
  · by_cases h1 : x = 1
    · have e := p31_cod_lenB x h1
      omega
    · have e := p31_cod_lenD x h0 h1
      omega

theorem p31_step_cod (l : List ℕ) :
    step (l.flatMap p31cod) = (l.flatMap p31tau).flatMap p31cod := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, ← ih]
    rcases x with _ | _ | x
    · rfl
    · rfl
    · rfl

def p31T (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap p31tau)^[k] [0]

theorem p31_T_succ (k : ℕ) : p31T (k + 1) = (p31T k).flatMap p31tau := by
  unfold p31T
  rw [Function.iterate_succ_apply']

theorem p31_iter_T (k : ℕ) : iter k = (p31T k).flatMap p31cod := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show step (iter k) = _
    rw [ih, p31_step_cod, ← p31_T_succ]

theorem p31_flatMap_prefix (g : ℕ → List ℕ) {l1 l2 : List ℕ} (h : l1 <+: l2) :
    l1.flatMap g <+: l2.flatMap g := by
  obtain ⟨t, rfl⟩ := h
  rw [List.flatMap_append]
  exact List.prefix_append _ _

theorem p31_T_prefix (k : ℕ) : p31T k <+: p31T (k + 1) := by
  induction k with
  | zero => exact ⟨[1], by decide⟩
  | succ k ih =>
    have h := p31_flatMap_prefix p31tau ih
    rwa [← p31_T_succ, ← p31_T_succ] at h

theorem p31_T_prefix_add (k d : ℕ) : p31T k <+: p31T (k + d) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (p31_T_prefix (k + d))

theorem p31_iter_prefix_add (k d : ℕ) : iter k <+: iter (k + d) := by
  rw [p31_iter_T, p31_iter_T]
  exact p31_flatMap_prefix p31cod (p31_T_prefix_add k d)

theorem p31_tau_len2 (l : List ℕ) : l.length + l.length ≤ (l.flatMap p31tau).length := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have h := p31_tau_ge x
    omega

theorem p31_cod_len1 (l : List ℕ) : l.length ≤ (l.flatMap p31cod).length := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have h := p31_cod_pos x
    omega

theorem p31_T_len (k : ℕ) : k + 1 ≤ (p31T k).length := by
  induction k with
  | zero => simp [p31T]
  | succ k ih =>
    rw [p31_T_succ]
    have h := p31_tau_len2 (p31T k)
    omega

theorem p31_iter_len (k : ℕ) : k + 1 ≤ (iter k).length := by
  rw [p31_iter_T]
  have h := p31_cod_len1 (p31T k)
  have h2 := p31_T_len k
  omega

theorem p31_getD_prefix (i : ℕ) (l1 l2 : List ℕ) (hp : l1 <+: l2) (hi : i < l1.length) :
    l1.getD i 0 = l2.getD i 0 := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.getD_append _ _ _ _ hi]

def p31V (i : ℕ) : ℕ := (p31T (i + 1)).getD i 0

theorem p31_V_eq (i k : ℕ) (h : i < (p31T k).length) : p31V i = (p31T k).getD i 0 := by
  have h1 : i < (p31T (i + 1)).length := by
    have h2 := p31_T_len (i + 1)
    omega
  show (p31T (i + 1)).getD i 0 = _
  rcases le_total (i + 1) k with hk | hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact p31_getD_prefix i _ _ (p31_T_prefix_add _ _) h1
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    rw [hd]
    exact (p31_getD_prefix i _ _ (p31_T_prefix_add _ _) h).symm

theorem p31_W_eq (i k : ℕ) (h : i < (iter k).length) : W i = (iter k).getD i 0 := by
  have h1 : i < (iter (i + 1)).length := by
    have h2 := p31_iter_len (i + 1)
    omega
  show (iter (i + 1)).getD i 0 = _
  rcases le_total (i + 1) k with hk | hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact p31_getD_prefix i _ _ (p31_iter_prefix_add _ _) h1
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    rw [hd]
    exact (p31_getD_prefix i _ _ (p31_iter_prefix_add _ _) h).symm

def p31pl (g : ℕ → List ℕ) (l : List ℕ) (n : ℕ) : ℕ := ((l.take n).flatMap g).length

theorem p31_pl_succ (g : ℕ → List ℕ) (l : List ℕ) (n : ℕ) (h : n < l.length) :
    p31pl g l (n + 1) = p31pl g l n + (g (l.getD n 0)).length := by
  induction l generalizing n with
  | nil => simp at h
  | cons x t ih =>
    cases n with
    | zero => simp [p31pl]
    | succ m =>
      have hm : m < t.length := by simpa using h
      have h2 := ih m hm
      simp only [p31pl, List.take_succ_cons, List.flatMap_cons, List.length_append,
        List.getD_cons_succ] at h2 ⊢
      omega

theorem p31_get_flatMap (g : ℕ → List ℕ) (l : List ℕ) (n j : ℕ) (h : n < l.length)
    (hj : j < (g (l.getD n 0)).length) :
    (l.flatMap g).getD (p31pl g l n + j) 0 = (g (l.getD n 0)).getD j 0 := by
  induction l generalizing n with
  | nil => simp at h
  | cons x t ih =>
    cases n with
    | zero =>
      simp only [p31pl, List.take_zero, List.flatMap_nil, List.length_nil, zero_add,
        List.flatMap_cons, List.getD_cons_zero] at hj ⊢
      rw [List.getD_append _ _ _ _ hj]
    | succ m =>
      have hm : m < t.length := by simpa using h
      have hj2 : j < (g (t.getD m 0)).length := by simpa using hj
      have h2 := ih m hm hj2
      simp only [p31pl, List.take_succ_cons, List.flatMap_cons, List.length_append,
        List.getD_cons_succ] at h2 ⊢
      rw [add_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
      exact h2

theorem p31_pl_le (g : ℕ → List ℕ) (l : List ℕ) (n : ℕ) :
    p31pl g l n ≤ (l.flatMap g).length := by
  unfold p31pl
  exact (p31_flatMap_prefix g (List.take_prefix n l)).length_le

def p31cA : ℕ → ℕ
  | 0 => 0
  | n + 1 => p31cA n + (if p31V n = 0 then 1 else 0)

def p31cB : ℕ → ℕ
  | 0 => 0
  | n + 1 => p31cB n + (if p31V n = 1 then 1 else 0)

def p31cD : ℕ → ℕ
  | 0 => 0
  | n + 1 => p31cD n + (if p31V n = 0 then 0 else if p31V n = 1 then 0 else 1)

theorem p31_cnt0 (k k2 : ℕ) (hk : k2 = k + 1) (h : p31V k = 0) :
    p31cA k2 = p31cA k + 1 ∧ p31cB k2 = p31cB k ∧ p31cD k2 = p31cD k := by
  subst hk
  refine ⟨?_, ?_, ?_⟩
  · show p31cA k + (if p31V k = 0 then 1 else 0) = p31cA k + 1
    rw [if_pos h]
  · show p31cB k + (if p31V k = 1 then 1 else 0) = p31cB k
    rw [if_neg (show ¬ (p31V k = 1) by omega), add_zero]
  · show p31cD k + (if p31V k = 0 then 0 else if p31V k = 1 then 0 else 1) = p31cD k
    rw [if_pos h, add_zero]

theorem p31_cnt1 (k k2 : ℕ) (hk : k2 = k + 1) (h : p31V k = 1) :
    p31cA k2 = p31cA k ∧ p31cB k2 = p31cB k + 1 ∧ p31cD k2 = p31cD k := by
  subst hk
  refine ⟨?_, ?_, ?_⟩
  · show p31cA k + (if p31V k = 0 then 1 else 0) = p31cA k
    rw [if_neg (show ¬ (p31V k = 0) by omega), add_zero]
  · show p31cB k + (if p31V k = 1 then 1 else 0) = p31cB k + 1
    rw [if_pos h]
  · show p31cD k + (if p31V k = 0 then 0 else if p31V k = 1 then 0 else 1) = p31cD k
    rw [if_neg (show ¬ (p31V k = 0) by omega), if_pos h, add_zero]

theorem p31_cnt2 (k k2 : ℕ) (hk : k2 = k + 1) (h0 : p31V k ≠ 0) (h1 : p31V k ≠ 1) :
    p31cA k2 = p31cA k ∧ p31cB k2 = p31cB k ∧ p31cD k2 = p31cD k + 1 := by
  subst hk
  refine ⟨?_, ?_, ?_⟩
  · show p31cA k + (if p31V k = 0 then 1 else 0) = p31cA k
    rw [if_neg h0, add_zero]
  · show p31cB k + (if p31V k = 1 then 1 else 0) = p31cB k
    rw [if_neg h1, add_zero]
  · show p31cD k + (if p31V k = 0 then 0 else if p31V k = 1 then 0 else 1) = p31cD k + 1
    rw [if_neg h0, if_neg h1]

theorem p31_sum (n : ℕ) : p31cA n + p31cB n + p31cD n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h0 : p31V n = 0
    · obtain ⟨c1, c2, c3⟩ := p31_cnt0 n (n + 1) rfl h0
      omega
    · by_cases h1 : p31V n = 1
      · obtain ⟨c1, c2, c3⟩ := p31_cnt1 n (n + 1) rfl h1
        omega
      · obtain ⟨c1, c2, c3⟩ := p31_cnt2 n (n + 1) rfl h0 h1
        omega

def p31P (n : ℕ) : ℕ := 2 * p31cA n + 2 * p31cB n + 3 * p31cD n

def p31L (n : ℕ) : ℕ := 2 * p31cA n + p31cB n + 2 * p31cD n

theorem p31_P0 : p31P 0 = 0 := rfl

theorem p31_L0 : p31L 0 = 0 := rfl

theorem p31_P_ge (n : ℕ) : 2 * n ≤ p31P n := by
  have h := p31_sum n
  unfold p31P
  omega

theorem p31_L_ge (n : ℕ) : n ≤ p31L n := by
  have h := p31_sum n
  unfold p31L
  omega

theorem p31_PL_A (n : ℕ) (h : p31V n = 0) :
    p31P (n + 1) = p31P n + 2 ∧ p31L (n + 1) = p31L n + 2 := by
  obtain ⟨c1, c2, c3⟩ := p31_cnt0 n (n + 1) rfl h
  unfold p31P p31L
  constructor <;> omega

theorem p31_PL_B (n : ℕ) (h : p31V n = 1) :
    p31P (n + 1) = p31P n + 2 ∧ p31L (n + 1) = p31L n + 1 := by
  obtain ⟨c1, c2, c3⟩ := p31_cnt1 n (n + 1) rfl h
  unfold p31P p31L
  constructor <;> omega

theorem p31_PL_D (n : ℕ) (h0 : p31V n ≠ 0) (h1 : p31V n ≠ 1) :
    p31P (n + 1) = p31P n + 3 ∧ p31L (n + 1) = p31L n + 2 := by
  obtain ⟨c1, c2, c3⟩ := p31_cnt2 n (n + 1) rfl h0 h1
  unfold p31P p31L
  constructor <;> omega

theorem p31_P_succ (n : ℕ) : p31P (n + 1) = p31P n + (p31tau (p31V n)).length := by
  by_cases h0 : p31V n = 0
  · rw [(p31_PL_A n h0).1, p31_tau_lenA _ h0]
  · by_cases h1 : p31V n = 1
    · rw [(p31_PL_B n h1).1, p31_tau_lenB _ h1]
    · rw [(p31_PL_D n h0 h1).1, p31_tau_lenD _ h0 h1]

theorem p31_L_succ (n : ℕ) : p31L (n + 1) = p31L n + (p31cod (p31V n)).length := by
  by_cases h0 : p31V n = 0
  · rw [(p31_PL_A n h0).2, p31_cod_lenA _ h0]
  · by_cases h1 : p31V n = 1
    · rw [(p31_PL_B n h1).2, p31_cod_lenB _ h1]
    · rw [(p31_PL_D n h0 h1).2, p31_cod_lenD _ h0 h1]

theorem p31_pl_T (n k : ℕ) (h : n ≤ (p31T k).length) : p31pl p31tau (p31T k) n = p31P n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : n < (p31T k).length := h
    rw [p31_pl_succ _ _ _ hn, ih (le_of_lt hn), ← p31_V_eq n k hn, p31_P_succ]

theorem p31_pl_cod (n k : ℕ) (h : n ≤ (p31T k).length) : p31pl p31cod (p31T k) n = p31L n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : n < (p31T k).length := h
    rw [p31_pl_succ _ _ _ hn, ih (le_of_lt hn), ← p31_V_eq n k hn, p31_L_succ]

theorem p31_structV (n j : ℕ) (hj : j < (p31tau (p31V n)).length) :
    p31V (p31P n + j) = (p31tau (p31V n)).getD j 0 := by
  have hn : n < (p31T (n + 1)).length := by
    have h2 := p31_T_len (n + 1)
    omega
  have hW := p31_V_eq n (n + 1) hn
  have e1 := p31_pl_T n (n + 1) (le_of_lt hn)
  have e2 := p31_pl_succ p31tau (p31T (n + 1)) n hn
  have e3 := p31_pl_le p31tau (p31T (n + 1)) (n + 1)
  rw [← p31_T_succ] at e3
  rw [← hW] at e2
  have hlt : p31P n + j < (p31T (n + 1 + 1)).length := by omega
  rw [p31_V_eq _ (n + 1 + 1) hlt, p31_T_succ (n + 1), ← e1, hW]
  exact p31_get_flatMap _ _ _ _ hn (by rw [← hW]; exact hj)

theorem p31_structW (n j : ℕ) (hj : j < (p31cod (p31V n)).length) :
    W (p31L n + j) = (p31cod (p31V n)).getD j 0 := by
  have hn : n < (p31T (n + 1)).length := by
    have h2 := p31_T_len (n + 1)
    omega
  have hW := p31_V_eq n (n + 1) hn
  have e1 := p31_pl_cod n (n + 1) (le_of_lt hn)
  have e2 := p31_pl_succ p31cod (p31T (n + 1)) n hn
  have e3 := p31_pl_le p31cod (p31T (n + 1)) (n + 1)
  rw [← p31_iter_T] at e3
  rw [← hW] at e2
  have hlt : p31L n + j < (iter (n + 1)).length := by omega
  rw [p31_W_eq _ (n + 1) hlt, p31_iter_T (n + 1), ← e1, hW]
  exact p31_get_flatMap _ _ _ _ hn (by rw [← hW]; exact hj)

theorem p31_blkA (n : ℕ) (h : p31V n = 0) :
    p31V (p31P n) = 0 ∧ p31V (p31P n + 1) = 1 := by
  have hl := p31_tau_lenA (p31V n) h
  have t0 := p31_structV n 0 (by omega)
  have t1 := p31_structV n 1 (by omega)
  rw [h] at t0 t1
  exact ⟨t0, t1⟩

theorem p31_cblkA (n : ℕ) (h : p31V n = 0) :
    p31cA (p31P n + 1) = p31cA (p31P n) + 1 ∧
    p31cB (p31P n + 1) = p31cB (p31P n) ∧
    p31cD (p31P n + 1) = p31cD (p31P n) ∧
    p31cA (p31P n + 2) = p31cA (p31P n) + 1 ∧
    p31cB (p31P n + 2) = p31cB (p31P n) + 1 ∧
    p31cD (p31P n + 2) = p31cD (p31P n) := by
  obtain ⟨s0, s1⟩ := p31_blkA n h
  obtain ⟨a1, b1, d1⟩ := p31_cnt0 (p31P n) (p31P n + 1) rfl s0
  obtain ⟨a2, b2, d2⟩ := p31_cnt1 (p31P n + 1) (p31P n + 2) rfl s1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p31_blkB (n : ℕ) (h : p31V n = 1) :
    p31V (p31P n) = 2 ∧ p31V (p31P n + 1) = 1 := by
  have hl := p31_tau_lenB (p31V n) h
  have t0 := p31_structV n 0 (by omega)
  have t1 := p31_structV n 1 (by omega)
  rw [h] at t0 t1
  exact ⟨t0, t1⟩

theorem p31_cblkB (n : ℕ) (h : p31V n = 1) :
    p31cA (p31P n + 1) = p31cA (p31P n) ∧
    p31cB (p31P n + 1) = p31cB (p31P n) ∧
    p31cD (p31P n + 1) = p31cD (p31P n) + 1 ∧
    p31cA (p31P n + 2) = p31cA (p31P n) ∧
    p31cB (p31P n + 2) = p31cB (p31P n) + 1 ∧
    p31cD (p31P n + 2) = p31cD (p31P n) + 1 := by
  obtain ⟨s0, s1⟩ := p31_blkB n h
  obtain ⟨a1, b1, d1⟩ := p31_cnt2 (p31P n) (p31P n + 1) rfl (by omega) (by omega)
  obtain ⟨a2, b2, d2⟩ := p31_cnt1 (p31P n + 1) (p31P n + 2) rfl s1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p31_blkD (n : ℕ) (h0 : p31V n ≠ 0) (h1 : p31V n ≠ 1) :
    p31V (p31P n) = 0 ∧ p31V (p31P n + 1) = 1 ∧ p31V (p31P n + 2) = 1 := by
  have hl := p31_tau_lenD (p31V n) h0 h1
  have t0 := p31_structV n 0 (by omega)
  have t1 := p31_structV n 1 (by omega)
  have t2 := p31_structV n 2 (by omega)
  rw [p31_tau_else _ h0 h1] at t0 t1 t2
  exact ⟨t0, t1, t2⟩

theorem p31_cblkD (n : ℕ) (h0 : p31V n ≠ 0) (h1 : p31V n ≠ 1) :
    p31cA (p31P n + 1) = p31cA (p31P n) + 1 ∧
    p31cB (p31P n + 1) = p31cB (p31P n) ∧
    p31cD (p31P n + 1) = p31cD (p31P n) ∧
    p31cA (p31P n + 2) = p31cA (p31P n) + 1 ∧
    p31cB (p31P n + 2) = p31cB (p31P n) + 1 ∧
    p31cD (p31P n + 2) = p31cD (p31P n) ∧
    p31cA (p31P n + 3) = p31cA (p31P n) + 1 ∧
    p31cB (p31P n + 3) = p31cB (p31P n) + 2 ∧
    p31cD (p31P n + 3) = p31cD (p31P n) := by
  obtain ⟨s0, s1, s2⟩ := p31_blkD n h0 h1
  obtain ⟨a1, b1, d1⟩ := p31_cnt0 (p31P n) (p31P n + 1) rfl s0
  obtain ⟨a2, b2, d2⟩ := p31_cnt1 (p31P n + 1) (p31P n + 2) rfl s1
  obtain ⟨a3, b3, d3⟩ := p31_cnt1 (p31P n + 2) (p31P n + 3) rfl s2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem p31_PM (n : ℕ) : p31cA (p31P n) = p31cA n + p31cD n ∧
    p31cB (p31P n) = p31cA n + p31cB n + 2 * p31cD n ∧ p31cD (p31P n) = p31cB n := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    by_cases h0 : p31V n = 0
    · obtain ⟨c1, c2, c3⟩ := p31_cnt0 n (n + 1) rfl h0
      obtain ⟨-, -, -, b1, b2, b3⟩ := p31_cblkA n h0
      rw [(p31_PL_A n h0).1]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · by_cases h1 : p31V n = 1
      · obtain ⟨c1, c2, c3⟩ := p31_cnt1 n (n + 1) rfl h1
        obtain ⟨-, -, -, b1, b2, b3⟩ := p31_cblkB n h1
        rw [(p31_PL_B n h1).1]
        refine ⟨?_, ?_, ?_⟩ <;> omega
      · obtain ⟨c1, c2, c3⟩ := p31_cnt2 n (n + 1) rfl h0 h1
        obtain ⟨-, -, -, -, -, -, b1, b2, b3⟩ := p31_cblkD n h0 h1
        rw [(p31_PL_D n h0 h1).1]
        refine ⟨?_, ?_, ?_⟩ <;> omega

theorem p31_wblkA (n : ℕ) (h : p31V n = 0) : W (p31L n) = 0 ∧ W (p31L n + 1) = 0 := by
  have hl := p31_cod_lenA (p31V n) h
  have t0 := p31_structW n 0 (by omega)
  have t1 := p31_structW n 1 (by omega)
  rw [h] at t0 t1
  exact ⟨t0, t1⟩

theorem p31_wblkB (n : ℕ) (h : p31V n = 1) : W (p31L n) = 1 := by
  have hl := p31_cod_lenB (p31V n) h
  have t0 := p31_structW n 0 (by omega)
  rw [h] at t0
  exact t0

theorem p31_wblkD (n : ℕ) (h0 : p31V n ≠ 0) (h1 : p31V n ≠ 1) :
    W (p31L n) = 0 ∧ W (p31L n + 1) = 1 := by
  have hl := p31_cod_lenD (p31V n) h0 h1
  have t0 := p31_structW n 0 (by omega)
  have t1 := p31_structW n 1 (by omega)
  rw [p31_cod_else _ h0 h1] at t0 t1
  exact ⟨t0, t1⟩

def p31Z (p : ℕ) : ℕ := Nat.count (fun i => W i = 0) p

theorem p31_Z_pos (p p2 : ℕ) (hp : p2 = p + 1) (h : W p = 0) : p31Z p2 = p31Z p + 1 := by
  subst hp
  unfold p31Z
  rw [Nat.count_succ, if_pos h]

theorem p31_Z_neg (p p2 : ℕ) (hp : p2 = p + 1) (h : W p ≠ 0) : p31Z p2 = p31Z p := by
  subst hp
  unfold p31Z
  rw [Nat.count_succ, if_neg h, add_zero]

theorem p31_ZL (n : ℕ) : p31Z (p31L n) = 2 * p31cA n + p31cD n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h0 : p31V n = 0
    · obtain ⟨c1, c2, c3⟩ := p31_cnt0 n (n + 1) rfl h0
      obtain ⟨w0, w1⟩ := p31_wblkA n h0
      have z1 := p31_Z_pos (p31L n) (p31L n + 1) rfl w0
      have z2 := p31_Z_pos (p31L n + 1) (p31L n + 2) rfl w1
      rw [(p31_PL_A n h0).2]
      omega
    · by_cases h1 : p31V n = 1
      · obtain ⟨c1, c2, c3⟩ := p31_cnt1 n (n + 1) rfl h1
        have w0 := p31_wblkB n h1
        have z1 := p31_Z_neg (p31L n) (p31L n + 1) rfl (by omega)
        rw [(p31_PL_B n h1).2]
        omega
      · obtain ⟨c1, c2, c3⟩ := p31_cnt2 n (n + 1) rfl h0 h1
        obtain ⟨w0, w1⟩ := p31_wblkD n h0 h1
        have z1 := p31_Z_pos (p31L n) (p31L n + 1) rfl w0
        have z2 := p31_Z_neg (p31L n + 1) (p31L n + 2) rfl (by omega)
        rw [(p31_PL_D n h0 h1).2]
        omega

theorem p31_loc (j : ℕ) : ∃ n i, j = p31L n + i ∧ i < (p31cod (p31V n)).length := by
  induction j with
  | zero => exact ⟨0, 0, rfl, p31_cod_pos _⟩
  | succ j ih =>
    obtain ⟨n, i, hj, hi⟩ := ih
    by_cases hlt : i + 1 < (p31cod (p31V n)).length
    · exact ⟨n, i + 1, by omega, hlt⟩
    · refine ⟨n + 1, 0, ?_, p31_cod_pos _⟩
      have e := p31_L_succ n
      omega

theorem p31_W_LP (n : ℕ) : W (p31L (p31P n)) = 0 := by
  by_cases h0 : p31V n = 0
  · exact (p31_wblkA (p31P n) (p31_blkA n h0).1).1
  · by_cases h1 : p31V n = 1
    · have s := (p31_blkB n h1).1
      exact (p31_wblkD (p31P n) (by omega) (by omega)).1
    · exact (p31_wblkA (p31P n) (p31_blkD n h0 h1).1).1

theorem p31_inf : (Set.ofPred (fun i => W i = 0)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨b, hb⟩
  have h1 := p31_W_LP (b + 1)
  have h2 : p31L (p31P (b + 1)) ≤ b :=
    hb (show W (p31L (p31P (b + 1))) = 0 from h1)
  have h3 := p31_L_ge (p31P (b + 1))
  have h4 := p31_P_ge (b + 1)
  omega

theorem p31_a_spec (k : ℕ) : ∃ j, a (k + 1) = j + 1 ∧ W j = 0 ∧ p31Z j = k := by
  have ha : a (k + 1) = Nat.nth (fun i => W i = 0) k + 1 := by
    unfold a
    rw [Nat.add_sub_cancel]
  exact ⟨Nat.nth (fun i => W i = 0) k, ha, Nat.nth_mem_of_infinite p31_inf k,
    Nat.count_nth_of_infinite p31_inf k⟩

theorem p31_a3 : 4 ≤ a 3 := by
  obtain ⟨j, hj, hW, hZ⟩ := p31_a_spec 2
  have hle : p31Z j ≤ j := Nat.count_le (fun i => W i = 0)
  have w2 : W 2 = 1 := by decide
  have hj3 : 3 ≤ j := by
    by_contra hc
    have hj2 : j = 2 := by omega
    subst hj2
    omega
  have e : a 3 = j + 1 := hj
  omega

def p31G2 (m a b d : ℝ) : ℝ := ((1) + (-2) * m) * a + ((1) + (-2) * m + (1) * m ^ 2) * b + ((1) +
    (-3) * m + (1) * m ^ 2) * d

def p31G3 (m a b d : ℝ) : ℝ := ((1) + (4) * m + (-2) * m ^ 2) * a + ((3) + (1) * m +
    (-1) * m ^ 2) * b + ((3) + (3) * m + (-2) * m ^ 2) * d

theorem p31_key2 (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (a b d x y z A B D : ℕ)
    (hA : A = a + d + x) (hB : B = a + b + 2 * d + y) (hD : D = b + z) :
    p31G2 m (A : ℝ) (B : ℝ) (D : ℝ) =
      ((-2) * m + (1) * m ^ 2) * p31G2 m (a : ℝ) (b : ℝ) (d : ℝ) + p31G2 m (x : ℝ) (y : ℝ)
          (z : ℝ) := by
  subst hA hB hD
  unfold p31G2
  push_cast
  linear_combination (((2)) * (a : ℝ) + ((2) + (-1) * m) * (b : ℝ) + ((3) + (-1) * m) *
      (d : ℝ)) * hm

theorem p31_key3 (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (a b d x y z A B D : ℕ)
    (hA : A = a + d + x) (hB : B = a + b + 2 * d + y) (hD : D = b + z) :
    p31G3 m (A : ℝ) (B : ℝ) (D : ℝ) =
      ((2) + (1) * m + (-1) * m ^ 2) * p31G3 m (a : ℝ) (b : ℝ) (d : ℝ) + p31G3 m (x : ℝ) (y : ℝ)
          (z : ℝ) := by
  subst hA hB hD
  unfold p31G3
  push_cast
  linear_combination (((2) + (-2) * m) * (a : ℝ) + ((-1) * m) * (b : ℝ) + ((1) + (-2) * m) *
      (d : ℝ)) * hm

theorem p31_fid (m a b d : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) :
    p31G2 m a b d - p31G3 m a b d = ((-2) + (-3) * m + (2) * m ^ 2) * ((2 * a + b + 2 * d) - m *
        (2 * a + d)) := by
  unfold p31G2 p31G3
  linear_combination (((4)) * a + (0) * b + ((2)) * d) * hm

theorem p31_lam (m : ℝ) (h1 : (22469 / 10000 : ℝ) ≤ m) (h2 : m ≤ (2247 / 1000 : ℝ)) :
    (27737 / 50000 : ℝ) ≤ (-2) * m + (1) * m ^ 2 ∧ (-2) * m + (1) * m ^ 2 ≤ (27751 / 50000 : ℝ) ∧
    (-40101 / 50000 : ℝ) ≤ (2) + (1) * m + (-1) * m ^ 2 ∧ (2) + (1) * m + (-1) * m ^ 2 ≤
        (-20041 / 25000 : ℝ) ∧
    (3391 / 2500 : ℝ) ≤ (-2) + (-3) * m + (2) * m ^ 2 ∧ (-2) + (-3) * m + (2) * m ^ 2 ≤
        (135703 / 100000 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [mul_nonneg (sub_nonneg.mpr h1)
      (sub_nonneg.mpr h1), mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

theorem p31_cb_e (m : ℝ) :
    (-1 / 100000 : ℝ) ≤ p31G2 m ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ∧ p31G2 m ((0 : ℕ) : ℝ)
        ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ≤ (1 / 100000 : ℝ) ∧
    (-1 / 100000 : ℝ) ≤ p31G3 m ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ∧ p31G3 m ((0 : ℕ) : ℝ)
        ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ≤ (1 / 100000 : ℝ) := by
  unfold p31G2 p31G3
  norm_num

theorem p31_cb_A (m : ℝ) (h1 : (22469 / 10000 : ℝ) ≤ m) (h2 : m ≤ (2247 / 1000 : ℝ)) :
    (-349401 / 100000 : ℝ) ≤ p31G2 m ((1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ∧ p31G2 m
        ((1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ≤ (-349379 / 100000 : ℝ) ∧
    (-11003 / 100000 : ℝ) ≤ p31G3 m ((1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ∧ p31G3 m
        ((1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ≤ (-219 / 2000 : ℝ) := by
  unfold p31G2 p31G3
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h1),
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

theorem p31_cb_D (m : ℝ) (h1 : (22469 / 10000 : ℝ) ≤ m) (h2 : m ≤ (2247 / 1000 : ℝ)) :
    (-2163 / 3125 : ℝ) ≤ p31G2 m ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ((1 : ℕ) : ℝ) ∧ p31G2 m ((0 : ℕ) : ℝ)
        ((0 : ℕ) : ℝ) ((1 : ℕ) : ℝ) ≤ (-34599 / 50000 : ℝ) ∧
    (-35703 / 100000 : ℝ) ≤ p31G3 m ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ((1 : ℕ) : ℝ) ∧ p31G3 m
        ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ((1 : ℕ) : ℝ) ≤ (-891 / 2500 : ℝ) := by
  unfold p31G2 p31G3
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h1),
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

theorem p31_cb_AB (m : ℝ) (h1 : (22469 / 10000 : ℝ) ≤ m) (h2 : m ≤ (2247 / 1000 : ℝ)) :
    (-96953 / 50000 : ℝ) ≤ p31G2 m ((1 : ℕ) : ℝ) ((1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ∧ p31G2 m
        ((1 : ℕ) : ℝ) ((1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ≤ (-96949 / 50000 : ℝ) ∧
    (2199 / 25000 : ℝ) ≤ p31G3 m ((1 : ℕ) : ℝ) ((1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ∧ p31G3 m ((1 : ℕ) : ℝ)
        ((1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ≤ (2221 / 25000 : ℝ) := by
  unfold p31G2 p31G3
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h1),
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

def p31RA (x y : ℝ) : Prop := (-313 / 200 : ℝ) ≤ x ∧ x ≤ (1 / 100 : ℝ) ∧
    (-367 / 1000 : ℝ) ≤ y ∧ y ≤ (297 / 1000 : ℝ)

def p31RB (x y : ℝ) : Prop := (-5059 / 1000 : ℝ) ≤ x ∧ x ≤ (-193 / 125 : ℝ) ∧
    (-113 / 200 : ℝ) ≤ y ∧ y ≤ (257 / 1000 : ℝ)

def p31RD (x y : ℝ) : Prop := (-703 / 250 : ℝ) ≤ x ∧ x ≤ (-213 / 250 : ℝ) ∧
    (-209 / 1000 : ℝ) ≤ y ∧ y ≤ (57 / 125 : ℝ)

theorem p31_tr_A0 (L2 L3 c2 c3 x y : ℝ) (hL2a : (27737 / 50000 : ℝ) ≤ L2)
    (hL2b : L2 ≤ (27751 / 50000 : ℝ))
    (hL3a : (-40101 / 50000 : ℝ) ≤ L3) (hL3b : L3 ≤ (-20041 / 25000 : ℝ))
        (hc2a : (-1 / 100000 : ℝ) ≤ c2) (hc2b : c2 ≤ (1 / 100000 : ℝ))
    (hc3a : (-1 / 100000 : ℝ) ≤ c3) (hc3b : c3 ≤ (1 / 100000 : ℝ)) (hR : p31RA x y) :
    p31RA (L2 * x + c2) (L3 * y + c3) := by
  unfold p31RA at hR ⊢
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

theorem p31_tr_A1 (L2 L3 c2 c3 x y : ℝ) (hL2a : (27737 / 50000 : ℝ) ≤ L2)
    (hL2b : L2 ≤ (27751 / 50000 : ℝ))
    (hL3a : (-40101 / 50000 : ℝ) ≤ L3) (hL3b : L3 ≤ (-20041 / 25000 : ℝ))
        (hc2a : (-349401 / 100000 : ℝ) ≤ c2) (hc2b : c2 ≤ (-349379 / 100000 : ℝ))
    (hc3a : (-11003 / 100000 : ℝ) ≤ c3) (hc3b : c3 ≤ (-219 / 2000 : ℝ)) (hR : p31RA x y) :
    p31RB (L2 * x + c2) (L3 * y + c3) := by
  unfold p31RA at hR
  unfold p31RB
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

theorem p31_tr_B0 (L2 L3 c2 c3 x y : ℝ) (hL2a : (27737 / 50000 : ℝ) ≤ L2)
    (hL2b : L2 ≤ (27751 / 50000 : ℝ))
    (hL3a : (-40101 / 50000 : ℝ) ≤ L3) (hL3b : L3 ≤ (-20041 / 25000 : ℝ))
        (hc2a : (-1 / 100000 : ℝ) ≤ c2) (hc2b : c2 ≤ (1 / 100000 : ℝ))
    (hc3a : (-1 / 100000 : ℝ) ≤ c3) (hc3b : c3 ≤ (1 / 100000 : ℝ)) (hR : p31RB x y) :
    p31RD (L2 * x + c2) (L3 * y + c3) := by
  unfold p31RB at hR
  unfold p31RD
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

theorem p31_tr_B1 (L2 L3 c2 c3 x y : ℝ) (hL2a : (27737 / 50000 : ℝ) ≤ L2)
    (hL2b : L2 ≤ (27751 / 50000 : ℝ))
    (hL3a : (-40101 / 50000 : ℝ) ≤ L3) (hL3b : L3 ≤ (-20041 / 25000 : ℝ))
        (hc2a : (-2163 / 3125 : ℝ) ≤ c2) (hc2b : c2 ≤ (-34599 / 50000 : ℝ))
    (hc3a : (-35703 / 100000 : ℝ) ≤ c3) (hc3b : c3 ≤ (-891 / 2500 : ℝ)) (hR : p31RB x y) :
    p31RB (L2 * x + c2) (L3 * y + c3) := by
  unfold p31RB at hR ⊢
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

theorem p31_tr_D0 (L2 L3 c2 c3 x y : ℝ) (hL2a : (27737 / 50000 : ℝ) ≤ L2)
    (hL2b : L2 ≤ (27751 / 50000 : ℝ))
    (hL3a : (-40101 / 50000 : ℝ) ≤ L3) (hL3b : L3 ≤ (-20041 / 25000 : ℝ))
        (hc2a : (-1 / 100000 : ℝ) ≤ c2) (hc2b : c2 ≤ (1 / 100000 : ℝ))
    (hc3a : (-1 / 100000 : ℝ) ≤ c3) (hc3b : c3 ≤ (1 / 100000 : ℝ)) (hR : p31RD x y) :
    p31RA (L2 * x + c2) (L3 * y + c3) := by
  unfold p31RD at hR
  unfold p31RA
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

theorem p31_tr_D1 (L2 L3 c2 c3 x y : ℝ) (hL2a : (27737 / 50000 : ℝ) ≤ L2)
    (hL2b : L2 ≤ (27751 / 50000 : ℝ))
    (hL3a : (-40101 / 50000 : ℝ) ≤ L3) (hL3b : L3 ≤ (-20041 / 25000 : ℝ))
        (hc2a : (-349401 / 100000 : ℝ) ≤ c2) (hc2b : c2 ≤ (-349379 / 100000 : ℝ))
    (hc3a : (-11003 / 100000 : ℝ) ≤ c3) (hc3b : c3 ≤ (-219 / 2000 : ℝ)) (hR : p31RD x y) :
    p31RB (L2 * x + c2) (L3 * y + c3) := by
  unfold p31RD at hR
  unfold p31RB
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

theorem p31_tr_D2 (L2 L3 c2 c3 x y : ℝ) (hL2a : (27737 / 50000 : ℝ) ≤ L2)
    (hL2b : L2 ≤ (27751 / 50000 : ℝ))
    (hL3a : (-40101 / 50000 : ℝ) ≤ L3) (hL3b : L3 ≤ (-20041 / 25000 : ℝ))
        (hc2a : (-96953 / 50000 : ℝ) ≤ c2) (hc2b : c2 ≤ (-96949 / 50000 : ℝ))
    (hc3a : (2199 / 25000 : ℝ) ≤ c3) (hc3b : c3 ≤ (2221 / 25000 : ℝ)) (hR : p31RD x y) :
    p31RB (L2 * x + c2) (L3 * y + c3) := by
  unfold p31RD at hR
  unfold p31RB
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

def p31B (m : ℝ) (q : ℕ) : Prop :=
  (p31V q = 0 → p31RA (p31G2 m (p31cA (q)) (p31cB (q)) (p31cD (q))) (p31G3 m (p31cA (q)) (p31cB
      (q)) (p31cD (q)))) ∧
  (p31V q = 1 → p31RB (p31G2 m (p31cA (q)) (p31cB (q)) (p31cD (q))) (p31G3 m (p31cA (q)) (p31cB
      (q)) (p31cD (q)))) ∧
  (p31V q ≠ 0 → p31V q ≠ 1 → p31RD (p31G2 m (p31cA (q)) (p31cB (q)) (p31cD (q))) (p31G3 m (p31cA
      (q)) (p31cB (q)) (p31cD (q))))

theorem p31_B_ofA (m : ℝ) (q : ℕ) (hV : p31V q = 0)
    (h : p31RA (p31G2 m (p31cA (q)) (p31cB (q)) (p31cD (q))) (p31G3 m (p31cA (q)) (p31cB (q))
        (p31cD (q)))) : p31B m q :=
  ⟨fun _ => h, fun h1 => absurd hV (by omega), fun h0 _ => absurd hV h0⟩

theorem p31_B_ofB (m : ℝ) (q : ℕ) (hV : p31V q = 1)
    (h : p31RB (p31G2 m (p31cA (q)) (p31cB (q)) (p31cD (q))) (p31G3 m (p31cA (q)) (p31cB (q))
        (p31cD (q)))) : p31B m q :=
  ⟨fun h0 => absurd hV (by omega), fun _ => h, fun _ h1 => absurd hV h1⟩

theorem p31_B_ofD (m : ℝ) (q : ℕ) (hV : p31V q = 2)
    (h : p31RD (p31G2 m (p31cA (q)) (p31cB (q)) (p31cD (q))) (p31G3 m (p31cA (q)) (p31cB (q))
        (p31cD (q)))) : p31B m q :=
  ⟨fun h0 => absurd hV (by omega), fun h1 => absurd hV (by omega), fun _ _ => h⟩

theorem p31_B_stepA0 (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (h1 : (22469 / 10000 : ℝ) ≤ m)
    (h2 : m ≤ (2247 / 1000 : ℝ)) (n : ℕ)
    (hB : p31B m n) (hV : p31V n = 0) : p31B m (p31P n) := by
  obtain ⟨s0, s1⟩ := p31_blkA n hV
  obtain ⟨i1, i2, i3⟩ := p31_PM n
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := p31_cblkA n hV
  have hR := hB.1 hV
  obtain ⟨l2a, l2b, l3a, l3b, -, -⟩ := p31_lam m h1 h2
  obtain ⟨k1, k2, k3, k4⟩ := p31_cb_e m
  refine p31_B_ofA m _ s0 ?_
  have g2 := p31_key2 m hm (p31cA n) (p31cB n) (p31cD n) 0 0 0 (p31cA (p31P n)) (p31cB (p31P n))
    (p31cD (p31P n)) (by omega) (by omega) (by omega)
  have g3 := p31_key3 m hm (p31cA n) (p31cB n) (p31cD n) 0 0 0 (p31cA (p31P n)) (p31cB (p31P n))
    (p31cD (p31P n)) (by omega) (by omega) (by omega)
  rw [g2, g3]
  exact p31_tr_A0 _ _ _ _ _ _ l2a l2b l3a l3b k1 k2 k3 k4 hR

theorem p31_B_stepA1 (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (h1 : (22469 / 10000 : ℝ) ≤ m)
    (h2 : m ≤ (2247 / 1000 : ℝ)) (n : ℕ)
    (hB : p31B m n) (hV : p31V n = 0) : p31B m (p31P n + 1) := by
  obtain ⟨s0, s1⟩ := p31_blkA n hV
  obtain ⟨i1, i2, i3⟩ := p31_PM n
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := p31_cblkA n hV
  have hR := hB.1 hV
  obtain ⟨l2a, l2b, l3a, l3b, -, -⟩ := p31_lam m h1 h2
  obtain ⟨k1, k2, k3, k4⟩ := p31_cb_A m h1 h2
  refine p31_B_ofB m _ s1 ?_
  have g2 := p31_key2 m hm (p31cA n) (p31cB n) (p31cD n) 1 0 0 (p31cA (p31P n + 1)) (p31cB
      (p31P n + 1))
    (p31cD (p31P n + 1)) (by omega) (by omega) (by omega)
  have g3 := p31_key3 m hm (p31cA n) (p31cB n) (p31cD n) 1 0 0 (p31cA (p31P n + 1)) (p31cB
      (p31P n + 1))
    (p31cD (p31P n + 1)) (by omega) (by omega) (by omega)
  rw [g2, g3]
  exact p31_tr_A1 _ _ _ _ _ _ l2a l2b l3a l3b k1 k2 k3 k4 hR

theorem p31_B_stepB0 (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (h1 : (22469 / 10000 : ℝ) ≤ m)
    (h2 : m ≤ (2247 / 1000 : ℝ)) (n : ℕ)
    (hB : p31B m n) (hV : p31V n = 1) : p31B m (p31P n) := by
  obtain ⟨s0, s1⟩ := p31_blkB n hV
  obtain ⟨i1, i2, i3⟩ := p31_PM n
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := p31_cblkB n hV
  have hR := hB.2.1 hV
  obtain ⟨l2a, l2b, l3a, l3b, -, -⟩ := p31_lam m h1 h2
  obtain ⟨k1, k2, k3, k4⟩ := p31_cb_e m
  refine p31_B_ofD m _ s0 ?_
  have g2 := p31_key2 m hm (p31cA n) (p31cB n) (p31cD n) 0 0 0 (p31cA (p31P n)) (p31cB (p31P n))
    (p31cD (p31P n)) (by omega) (by omega) (by omega)
  have g3 := p31_key3 m hm (p31cA n) (p31cB n) (p31cD n) 0 0 0 (p31cA (p31P n)) (p31cB (p31P n))
    (p31cD (p31P n)) (by omega) (by omega) (by omega)
  rw [g2, g3]
  exact p31_tr_B0 _ _ _ _ _ _ l2a l2b l3a l3b k1 k2 k3 k4 hR

theorem p31_B_stepB1 (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (h1 : (22469 / 10000 : ℝ) ≤ m)
    (h2 : m ≤ (2247 / 1000 : ℝ)) (n : ℕ)
    (hB : p31B m n) (hV : p31V n = 1) : p31B m (p31P n + 1) := by
  obtain ⟨s0, s1⟩ := p31_blkB n hV
  obtain ⟨i1, i2, i3⟩ := p31_PM n
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := p31_cblkB n hV
  have hR := hB.2.1 hV
  obtain ⟨l2a, l2b, l3a, l3b, -, -⟩ := p31_lam m h1 h2
  obtain ⟨k1, k2, k3, k4⟩ := p31_cb_D m h1 h2
  refine p31_B_ofB m _ s1 ?_
  have g2 := p31_key2 m hm (p31cA n) (p31cB n) (p31cD n) 0 0 1 (p31cA (p31P n + 1)) (p31cB
      (p31P n + 1))
    (p31cD (p31P n + 1)) (by omega) (by omega) (by omega)
  have g3 := p31_key3 m hm (p31cA n) (p31cB n) (p31cD n) 0 0 1 (p31cA (p31P n + 1)) (p31cB
      (p31P n + 1))
    (p31cD (p31P n + 1)) (by omega) (by omega) (by omega)
  rw [g2, g3]
  exact p31_tr_B1 _ _ _ _ _ _ l2a l2b l3a l3b k1 k2 k3 k4 hR

theorem p31_B_stepD0 (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (h1 : (22469 / 10000 : ℝ) ≤ m)
    (h2 : m ≤ (2247 / 1000 : ℝ)) (n : ℕ)
    (hB : p31B m n) (hV0 : p31V n ≠ 0) (hV1 : p31V n ≠ 1) : p31B m (p31P n) := by
  obtain ⟨s0, s1, s2⟩ := p31_blkD n hV0 hV1
  obtain ⟨i1, i2, i3⟩ := p31_PM n
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := p31_cblkD n hV0 hV1
  have hR := hB.2.2 hV0 hV1
  obtain ⟨l2a, l2b, l3a, l3b, -, -⟩ := p31_lam m h1 h2
  obtain ⟨k1, k2, k3, k4⟩ := p31_cb_e m
  refine p31_B_ofA m _ s0 ?_
  have g2 := p31_key2 m hm (p31cA n) (p31cB n) (p31cD n) 0 0 0 (p31cA (p31P n)) (p31cB (p31P n))
    (p31cD (p31P n)) (by omega) (by omega) (by omega)
  have g3 := p31_key3 m hm (p31cA n) (p31cB n) (p31cD n) 0 0 0 (p31cA (p31P n)) (p31cB (p31P n))
    (p31cD (p31P n)) (by omega) (by omega) (by omega)
  rw [g2, g3]
  exact p31_tr_D0 _ _ _ _ _ _ l2a l2b l3a l3b k1 k2 k3 k4 hR

theorem p31_B_stepD1 (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (h1 : (22469 / 10000 : ℝ) ≤ m)
    (h2 : m ≤ (2247 / 1000 : ℝ)) (n : ℕ)
    (hB : p31B m n) (hV0 : p31V n ≠ 0) (hV1 : p31V n ≠ 1) : p31B m (p31P n + 1) := by
  obtain ⟨s0, s1, s2⟩ := p31_blkD n hV0 hV1
  obtain ⟨i1, i2, i3⟩ := p31_PM n
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := p31_cblkD n hV0 hV1
  have hR := hB.2.2 hV0 hV1
  obtain ⟨l2a, l2b, l3a, l3b, -, -⟩ := p31_lam m h1 h2
  obtain ⟨k1, k2, k3, k4⟩ := p31_cb_A m h1 h2
  refine p31_B_ofB m _ s1 ?_
  have g2 := p31_key2 m hm (p31cA n) (p31cB n) (p31cD n) 1 0 0 (p31cA (p31P n + 1)) (p31cB
      (p31P n + 1))
    (p31cD (p31P n + 1)) (by omega) (by omega) (by omega)
  have g3 := p31_key3 m hm (p31cA n) (p31cB n) (p31cD n) 1 0 0 (p31cA (p31P n + 1)) (p31cB
      (p31P n + 1))
    (p31cD (p31P n + 1)) (by omega) (by omega) (by omega)
  rw [g2, g3]
  exact p31_tr_D1 _ _ _ _ _ _ l2a l2b l3a l3b k1 k2 k3 k4 hR

theorem p31_B_stepD2 (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (h1 : (22469 / 10000 : ℝ) ≤ m)
    (h2 : m ≤ (2247 / 1000 : ℝ)) (n : ℕ)
    (hB : p31B m n) (hV0 : p31V n ≠ 0) (hV1 : p31V n ≠ 1) : p31B m (p31P n + 2) := by
  obtain ⟨s0, s1, s2⟩ := p31_blkD n hV0 hV1
  obtain ⟨i1, i2, i3⟩ := p31_PM n
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := p31_cblkD n hV0 hV1
  have hR := hB.2.2 hV0 hV1
  obtain ⟨l2a, l2b, l3a, l3b, -, -⟩ := p31_lam m h1 h2
  obtain ⟨k1, k2, k3, k4⟩ := p31_cb_AB m h1 h2
  refine p31_B_ofB m _ s2 ?_
  have g2 := p31_key2 m hm (p31cA n) (p31cB n) (p31cD n) 1 1 0 (p31cA (p31P n + 2)) (p31cB
      (p31P n + 2))
    (p31cD (p31P n + 2)) (by omega) (by omega) (by omega)
  have g3 := p31_key3 m hm (p31cA n) (p31cB n) (p31cD n) 1 1 0 (p31cA (p31P n + 2)) (p31cB
      (p31P n + 2))
    (p31cD (p31P n + 2)) (by omega) (by omega) (by omega)
  rw [g2, g3]
  exact p31_tr_D2 _ _ _ _ _ _ l2a l2b l3a l3b k1 k2 k3 k4 hR

theorem p31_V0 : p31V 0 = 0 := by decide

theorem p31_B0 (m : ℝ) : p31B m 0 := by
  refine p31_B_ofA m 0 p31_V0 ?_
  have ea : p31cA 0 = 0 := rfl
  have eb : p31cB 0 = 0 := rfl
  have ed : p31cD 0 = 0 := rfl
  rw [ea, eb, ed]
  unfold p31RA p31G2 p31G3
  norm_num

theorem p31_inv (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (hm1 : (22469 / 10000 : ℝ) ≤ m)
    (hm2 : m ≤ (2247 / 1000 : ℝ)) (n : ℕ) :
    ∀ q, q < p31P n → p31B m q := by
  induction n with
  | zero =>
    intro q hq
    have e := p31_P0
    omega
  | succ n ih =>
    have hB : p31B m n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        exact p31_B0 m
      · have h3 := p31_P_ge n
        exact ih n (by omega)
    intro q hq
    rcases Nat.lt_or_ge q (p31P n) with h | h
    · exact ih q h
    · by_cases h0 : p31V n = 0
      · have e := (p31_PL_A n h0).1
        have h3 : q = p31P n ∨ q = p31P n + 1 := by omega
        rcases h3 with rfl | rfl
        · exact p31_B_stepA0 m hm hm1 hm2 n hB h0
        · exact p31_B_stepA1 m hm hm1 hm2 n hB h0
      · by_cases h1 : p31V n = 1
        · have e := (p31_PL_B n h1).1
          have h3 : q = p31P n ∨ q = p31P n + 1 := by omega
          rcases h3 with rfl | rfl
          · exact p31_B_stepB0 m hm hm1 hm2 n hB h1
          · exact p31_B_stepB1 m hm hm1 hm2 n hB h1
        · have e := (p31_PL_D n h0 h1).1
          have h3 : q = p31P n ∨ q = p31P n + 1 ∨ q = p31P n + 2 := by omega
          rcases h3 with rfl | rfl | rfl
          · exact p31_B_stepD0 m hm hm1 hm2 n hB h0 h1
          · exact p31_B_stepD1 m hm hm1 hm2 n hB h0 h1
          · exact p31_B_stepD2 m hm hm1 hm2 n hB h0 h1

theorem p31_B_all (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (h1 : (22469 / 10000 : ℝ) ≤ m)
    (h2 : m ≤ (2247 / 1000 : ℝ)) (q : ℕ) : p31B m q := by
  have h3 := p31_P_ge (q + 1)
  exact p31_inv m hm h1 h2 (q + 1) q (by omega)

theorem p31_fbA (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (h1 : (22469 / 10000 : ℝ) ≤ m)
    (h2 : m ≤ (2247 / 1000 : ℝ)) (a b d : ℝ)
    (hR : p31RA (p31G2 m a b d) (p31G3 m a b d)) :
    (-69 / 50 : ℝ) ≤ (2 * a + b + 2 * d) - m * (2 * a + d) ∧
      (2 * a + b + 2 * d) - m * (2 * a + d) ≤ (1 : ℝ) := by
  have e := p31_fid m a b d hm
  obtain ⟨-, -, -, -, d1, d2⟩ := p31_lam m h1 h2
  unfold p31RA at hR
  obtain ⟨b1, b2, b3, b4⟩ := hR
  have hd : (0 : ℝ) < (-2) + (-3) * m + (2) * m ^ 2 := by linarith
  constructor
  · by_contra hc
    have h3 := mul_lt_mul_of_pos_left (not_le.mp hc) hd
    linarith
  · by_contra hc
    have h3 := mul_lt_mul_of_pos_left (not_le.mp hc) hd
    linarith

theorem p31_fbD (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (h1 : (22469 / 10000 : ℝ) ≤ m)
    (h2 : m ≤ (2247 / 1000 : ℝ)) (a b d : ℝ)
    (hR : p31RD (p31G2 m a b d) (p31G3 m a b d)) :
    (-5 / 2 : ℝ) ≤ (2 * a + b + 2 * d) - m * (2 * a + d) ∧
      (2 * a + b + 2 * d) - m * (2 * a + d) ≤ (1 : ℝ) := by
  have e := p31_fid m a b d hm
  obtain ⟨-, -, -, -, d1, d2⟩ := p31_lam m h1 h2
  unfold p31RD at hR
  obtain ⟨b1, b2, b3, b4⟩ := hR
  have hd : (0 : ℝ) < (-2) + (-3) * m + (2) * m ^ 2 := by linarith
  constructor
  · by_contra hc
    have h3 := mul_lt_mul_of_pos_left (not_le.mp hc) hd
    linarith
  · by_contra hc
    have h3 := mul_lt_mul_of_pos_left (not_le.mp hc) hd
    linarith

theorem p31_bound (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (h1 : (22469 / 10000 : ℝ) ≤ m)
    (h2 : m ≤ (2247 / 1000 : ℝ)) (k : ℕ) :
    -(39 / 10 : ℝ) ≤ (a (k + 1) : ℝ) - m * ((k : ℝ) + 1) ∧
      (a (k + 1) : ℝ) - m * ((k : ℝ) + 1) ≤ 0 := by
  obtain ⟨j, hj, hW, hZ⟩ := p31_a_spec k
  obtain ⟨n, i, hji, hi⟩ := p31_loc j
  have hB := p31_B_all m hm h1 h2 n
  have hZL := p31_ZL n
  have hL : ((p31L n : ℕ) : ℝ) = 2 * (p31cA n : ℝ) + (p31cB n : ℝ) + 2 * (p31cD n : ℝ) := by
    unfold p31L
    push_cast
    ring
  rw [hj]
  by_cases h0 : p31V n = 0
  · obtain ⟨w0, w1⟩ := p31_wblkA n h0
    have hf := p31_fbA m hm h1 h2 _ _ _ (hB.1 h0)
    have e := p31_cod_lenA _ h0
    have hi2 : i = 0 ∨ i = 1 := by omega
    rcases hi2 with rfl | rfl
    · have hj0 : j = p31L n := by omega
      subst hj0
      have hk : k = 2 * p31cA n + p31cD n := by omega
      subst hk
      push_cast
      constructor <;> linarith [hf.1, hf.2]
    · have hj0 : j = p31L n + 1 := by omega
      subst hj0
      have z1 := p31_Z_pos (p31L n) (p31L n + 1) rfl w0
      have hk : k = 2 * p31cA n + p31cD n + 1 := by omega
      subst hk
      push_cast
      constructor <;> linarith [hf.1, hf.2]
  · by_cases h1' : p31V n = 1
    · have w0 := p31_wblkB n h1'
      have e := p31_cod_lenB _ h1'
      have hj0 : j = p31L n := by omega
      subst hj0
      exact absurd hW (by omega)
    · obtain ⟨w0, w1⟩ := p31_wblkD n h0 h1'
      have hf := p31_fbD m hm h1 h2 _ _ _ (hB.2.2 h0 h1')
      have e := p31_cod_lenD _ h0 h1'
      have hi2 : i = 0 ∨ i = 1 := by omega
      rcases hi2 with rfl | rfl
      · have hj0 : j = p31L n := by omega
        subst hj0
        have hk : k = 2 * p31cA n + p31cD n := by omega
        subst hk
        push_cast
        constructor <;> linarith [hf.1, hf.2]
      · have hj0 : j = p31L n + 1 := by omega
        subst hj0
        exact absurd hW (by omega)

theorem p31_root : ∃ m : ℝ, (22469 / 10000 : ℝ) ≤ m ∧ m ≤
    (2247 / 1000 : ℝ) ∧ m ^ 3 - 2 * m ^ 2 - m + 1 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 3 - 2 * x ^ 2 - x + 1)
      (Set.Icc (22469 / 10000 : ℝ) (2247 / 1000 : ℝ)) := by fun_prop
  have h := intermediate_value_Icc (show (22469 / 10000 : ℝ) ≤ (2247 / 1000 : ℝ) by norm_num) hc
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 - 2 * x ^ 2 - x + 1) (22469 / 10000 : ℝ))
      ((fun x : ℝ => x ^ 3 - 2 * x ^ 2 - x + 1) (2247 / 1000 : ℝ)) :=
    Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨m, hmI, hmv⟩ := h h0
  exact ⟨m, hmI.1, hmI.2, hmv⟩

theorem p31_quot (m A N : ℝ) (hN : 0 < N) (h1 : -(39 / 10 : ℝ) ≤ A - m * N)
    (h2 : A - m * N ≤ 0) : -(4 / N) ≤ A / N - m ∧ A / N - m ≤ 0 := by
  have hN2 : N ≠ 0 := hN.ne'
  have e : A / N - m = (A - m * N) / N := by
    rw [sub_div, mul_div_assoc, div_self hN2, mul_one]
  rw [e, ← neg_div]
  exact ⟨div_le_div_of_nonneg_right (by linarith) hN.le,
    div_nonpos_of_nonpos_of_nonneg h2 hN.le⟩

theorem p31_quot2 (m A N : ℝ) (hN : 0 < N) (h : -N < A - m * N) : -1 < A / N - m := by
  have hN2 : N ≠ 0 := hN.ne'
  have e : A / N - m = (A - m * N) / N := by
    rw [sub_div, mul_div_assoc, div_self hN2, mul_one]
  rw [e, lt_div_iff₀ hN]
  linarith

theorem p31_all (m : ℝ) (hm : m ^ 3 - 2 * m ^ 2 - m + 1 = 0) (h1 : (22469 / 10000 : ℝ) ≤ m)
    (h2 : m ≤ (2247 / 1000 : ℝ)) (n : ℕ) (hn : 1 ≤ n) :
    -(39 / 10 : ℝ) ≤ (a n : ℝ) - m * (n : ℝ) ∧ (a n : ℝ) - m * (n : ℝ) ≤ 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hb := p31_bound m hm h1 h2 k
  push_cast
  constructor <;> linarith [hb.1, hb.2]

end A286060Corrected

open OMA.S_oeis_a286060 A286060Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a286060.main := by
  obtain ⟨m, hm1, hm2, hm⟩ := p31_root
  have hq : ∀ n : ℕ, 1 ≤ n → -(4 / (n : ℝ)) ≤ (a n : ℝ) / n - m ∧ (a n : ℝ) / n - m ≤ 0 := by
    intro n hn
    have hb := p31_all m hm hm1 hm2 n hn
    exact p31_quot m _ _ (Nat.cast_pos.mpr (by omega)) hb.1 hb.2
  refine ⟨m, ⟨by norm_num; linarith, by norm_num; linarith⟩, ?_, ?_⟩
  · have hlow : Filter.Tendsto (fun n : ℕ => m - 4 / (n : ℝ)) Filter.atTop (nhds (m - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat 4)
    rw [sub_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      show m - 4 / (n : ℝ) ≤ (a n : ℝ) / n
      linarith [(hq n hn).1]
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      show (a n : ℝ) / n ≤ m
      linarith [(hq n hn).2]
  · intro n hn
    have hb := p31_all m hm hm1 hm2 n (by omega)
    have hN : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨p31_quot2 m _ _ hN ?_, by linarith [(hq n (by omega)).2]⟩
    rcases Nat.lt_or_ge n 4 with h4 | h4
    · have h3 : n = 3 := by omega
      subst h3
      have h4r : (4 : ℝ) ≤ (a 3 : ℝ) := by exact_mod_cast p31_a3
      push_cast
      linarith
    · have h4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4
      linarith [hb.1]

