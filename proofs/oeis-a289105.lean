import OMAStatements.S_oeis_a289105

import Mathlib

/-!
# OEIS A289105: a(n)/n -> phi, and 1 < a(n)/n < phi for n >= 3

Same block description as for A289106; phi n - a(n) is the discrepancy length - (1 + phi) ones of a prefix ending in 0,
divided by phi, and lies in (0, 9].
-/

namespace A289105Corrected
open OMA.S_oeis_a289105

def p34mu : ℕ → List ℕ
  | 0 => [4, 1, 3]
  | 1 => [4, 2]
  | 2 => [4, 3]
  | 3 => [5]
  | 4 => [0]
  | _ => [1]

def p34dec : ℕ → List ℕ
  | 0 => [0, 0, 0, 0, 1, 1]
  | 1 => [0, 0, 0, 1]
  | 2 => [0, 0, 1, 1]
  | 3 => [0, 1]
  | 4 => [0, 0, 1]
  | _ => [0, 1, 1]

def p34dp : ℕ → List ℕ
  | 0 => [0, 0, 0, 0, 1]
  | 1 => [0, 0, 0, 1]
  | 2 => [0, 0, 1]
  | 3 => [0, 1]
  | 4 => [1, 0, 0, 1]
  | _ => [1, 0, 1]

def p34so : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | _ => 1

def p34eo : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | _ => 1

def p34ok : ℕ → List ℕ → Prop
  | _, [] => True
  | c, x :: t => p34so x = c ∧ p34ok (p34eo x) t

def p34end : ℕ → List ℕ → ℕ
  | c, [] => c
  | _, x :: t => p34end (p34eo x) t

theorem p34ok_cons (c x : ℕ) (t : List ℕ) :
    p34ok c (x :: t) ↔ p34so x = c ∧ p34ok (p34eo x) t := Iff.rfl

theorem p34_step_F (x : ℕ) (l : List ℕ) (h : p34eo x = 1 → ∃ l', l = 1 :: l') :
    step (p34dp x ++ l) = (p34mu x).flatMap p34dec ++ step l := by
  rcases x with _ | _ | _ | _ | _ | x
  · obtain ⟨l', rfl⟩ := h rfl
    rfl
  · rfl
  · obtain ⟨l', rfl⟩ := h rfl
    rfl
  · rfl
  · rfl
  · obtain ⟨l', rfl⟩ := h rfl
    rfl

theorem p34_dp_so (y : ℕ) (h : p34so y = 1) : ∃ d, p34dp y = 1 :: d := by
  rcases y with _ | _ | _ | _ | _ | y
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem p34_hd (t l : List ℕ) (hok : p34ok 1 t) (hl : p34end 1 t = 1 → ∃ l', l = 1 :: l') :
    ∃ l', t.flatMap p34dp ++ l = 1 :: l' := by
  cases t with
  | nil => exact hl rfl
  | cons y t' =>
    obtain ⟨hy, _⟩ := (p34ok_cons 1 y t').mp hok
    obtain ⟨d, hd⟩ := p34_dp_so y hy
    refine ⟨d ++ (t'.flatMap p34dp ++ l), ?_⟩
    simp only [List.flatMap_cons, hd, List.cons_append, List.append_assoc]

theorem p34_step_list (Y : List ℕ) : ∀ (c : ℕ) (l : List ℕ), p34ok c Y →
    (p34end c Y = 1 → ∃ l', l = 1 :: l') →
    step (Y.flatMap p34dp ++ l) = (Y.flatMap p34mu).flatMap p34dec ++ step l := by
  induction Y with
  | nil =>
    intro c l _ _
    rfl
  | cons x t ih =>
    intro c l hok hl
    obtain ⟨hx, ht⟩ := (p34ok_cons c x t).mp hok
    have hl2 : p34end (p34eo x) t = 1 → ∃ l', l = 1 :: l' := hl
    have h1 : p34eo x = 1 → ∃ l', t.flatMap p34dp ++ l = 1 :: l' := by
      intro he
      rw [he] at ht hl2
      exact p34_hd t l ht hl2
    rw [List.flatMap_cons, List.append_assoc, p34_step_F x _ h1, ih (p34eo x) l ht hl2,
      List.flatMap_cons, List.flatMap_append, List.append_assoc]

theorem p34_dec_dp1 (x : ℕ) :
    List.replicate (p34so x) 1 ++ p34dec x = p34dp x ++ List.replicate (p34eo x) 1 := by
  rcases x with _ | _ | _ | _ | _ | x <;> rfl

theorem p34_dec_dp (Y : List ℕ) : ∀ (c : ℕ) (r : List ℕ), p34ok c Y →
    List.replicate c 1 ++ (Y.flatMap p34dec ++ r) =
      Y.flatMap p34dp ++ (List.replicate (p34end c Y) 1 ++ r) := by
  induction Y with
  | nil =>
    intro c r _
    rfl
  | cons x t ih =>
    intro c r hok
    obtain ⟨hx, ht⟩ := (p34ok_cons c x t).mp hok
    subst hx
    have h1 := ih (p34eo x) r ht
    show List.replicate (p34so x) 1 ++ ((x :: t).flatMap p34dec ++ r) =
      (x :: t).flatMap p34dp ++ (List.replicate (p34end (p34eo x) t) 1 ++ r)
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc,
      ← List.append_assoc (List.replicate (p34so x) 1), p34_dec_dp1, List.append_assoc, h1]

theorem p34_ok_append (Y1 : List ℕ) : ∀ (c : ℕ) (Y2 : List ℕ), p34ok c Y1 →
    p34ok (p34end c Y1) Y2 →
    p34ok c (Y1 ++ Y2) ∧ p34end c (Y1 ++ Y2) = p34end (p34end c Y1) Y2 := by
  induction Y1 with
  | nil =>
    intro c Y2 _ h2
    exact ⟨h2, rfl⟩
  | cons x t ih =>
    intro c Y2 h1 h2
    obtain ⟨hx, ht⟩ := (p34ok_cons c x t).mp h1
    obtain ⟨i1, i2⟩ := ih (p34eo x) Y2 ht h2
    exact ⟨(p34ok_cons c x (t ++ Y2)).mpr ⟨hx, i1⟩, i2⟩

theorem p34_mu_ok1 (x : ℕ) : p34ok (1 - p34so x) (p34mu x) ∧
    p34end (1 - p34so x) (p34mu x) = 1 - p34eo x := by
  rcases x with _ | _ | _ | _ | _ | x
  · exact ⟨⟨rfl, rfl, rfl, True.intro⟩, rfl⟩
  · exact ⟨⟨rfl, rfl, True.intro⟩, rfl⟩
  · exact ⟨⟨rfl, rfl, True.intro⟩, rfl⟩
  · exact ⟨⟨rfl, True.intro⟩, rfl⟩
  · exact ⟨⟨rfl, True.intro⟩, rfl⟩
  · exact ⟨⟨rfl, True.intro⟩, rfl⟩

theorem p34_mu_ok (Y : List ℕ) : ∀ c, p34ok c Y →
    p34ok (1 - c) (Y.flatMap p34mu) ∧
      p34end (1 - c) (Y.flatMap p34mu) = 1 - p34end c Y := by
  induction Y with
  | nil =>
    intro c _
    exact ⟨True.intro, rfl⟩
  | cons x t ih =>
    intro c h
    obtain ⟨hx, ht⟩ := (p34ok_cons c x t).mp h
    subst hx
    obtain ⟨m1, m2⟩ := p34_mu_ok1 x
    obtain ⟨i1, i2⟩ := ih (p34eo x) ht
    rw [← m2] at i1 i2
    obtain ⟨a1, a2⟩ := p34_ok_append (p34mu x) (1 - p34so x) (t.flatMap p34mu) m1 i1
    rw [List.flatMap_cons]
    exact ⟨a1, a2.trans i2⟩

def p34Y : ℕ → List ℕ
  | 0 => []
  | k + 1 => 1 :: 2 :: (p34Y k).flatMap p34mu

theorem p34_Y_ok (k : ℕ) : p34ok 0 (p34Y k) := by
  induction k with
  | zero => exact True.intro
  | succ k ih =>
    have h := (p34_mu_ok (p34Y k) 0 ih).1
    exact (p34ok_cons 0 1 _).mpr ⟨rfl, (p34ok_cons _ 2 _).mpr ⟨rfl, h⟩⟩

def p34S : List ℕ := [0, 0, 1, 0, 0, 0, 0, 0, 0, 1]

theorem p34_step_S (l : List ℕ) :
    step (p34S ++ l) = p34S ++ (p34dec 1 ++ (p34dec 2 ++ step l)) := rfl

theorem p34_iter (k : ℕ) : ∃ t, iter (k + 4) = p34S ++ ((p34Y (k + 1)).flatMap p34dp ++ t) ∧
    (p34end 0 (p34Y (k + 1)) = 1 → ∃ l', t = 1 :: l') := by
  induction k with
  | zero => exact ⟨[1, 0, 0, 1, 0], rfl, fun _ => ⟨_, rfl⟩⟩
  | succ k ih =>
    obtain ⟨t, ht, hc⟩ := ih
    have hok := p34_Y_ok (k + 1)
    have hok2 := p34_Y_ok (k + 1 + 1)
    refine ⟨List.replicate (p34end 0 (p34Y (k + 1 + 1))) 1 ++ step t, ?_, ?_⟩
    · have e1 : iter (k + 1 + 4) = step (iter (k + 4)) := rfl
      have e2 := p34_dec_dp (p34Y (k + 1 + 1)) 0 (step t) hok2
      have eY : p34Y (k + 1 + 1) = 1 :: 2 :: (p34Y (k + 1)).flatMap p34mu := rfl
      rw [e1, ht, p34_step_S, p34_step_list _ 0 t hok hc, ← e2, eY, List.flatMap_cons,
        List.flatMap_cons]
      simp only [List.replicate_zero, List.nil_append, List.append_assoc]
    · intro h
      rw [h]
      exact ⟨_, rfl⟩

theorem p34_mu_len (x : ℕ) : 1 ≤ (p34mu x).length := by
  rcases x with _ | _ | _ | _ | _ | x
  · exact (by decide : 1 ≤ 3)
  · exact (by decide : 1 ≤ 2)
  · exact (by decide : 1 ≤ 2)
  · exact (by decide : 1 ≤ 1)
  · exact (by decide : 1 ≤ 1)
  · exact (by decide : 1 ≤ 1)

theorem p34_dp_len (x : ℕ) : 1 ≤ (p34dp x).length := by
  rcases x with _ | _ | _ | _ | _ | x
  · exact (by decide : 1 ≤ 5)
  · exact (by decide : 1 ≤ 4)
  · exact (by decide : 1 ≤ 3)
  · exact (by decide : 1 ≤ 2)
  · exact (by decide : 1 ≤ 4)
  · exact (by decide : 1 ≤ 3)

theorem p34_flatMap_len (f : ℕ → List ℕ) (hf : ∀ x, 1 ≤ (f x).length) (l : List ℕ) :
    l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x t ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := hf x
    omega

theorem p34_flatMap_prefix (f : ℕ → List ℕ) {l1 l2 : List ℕ} (h : l1 <+: l2) :
    l1.flatMap f <+: l2.flatMap f := by
  obtain ⟨t, rfl⟩ := h
  rw [List.flatMap_append]
  exact List.prefix_append _ _

theorem p34_Y_len (k : ℕ) : k ≤ (p34Y k).length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h := p34_flatMap_len p34mu p34_mu_len (p34Y k)
    show k + 1 ≤ (1 :: 2 :: (p34Y k).flatMap p34mu).length
    rw [List.length_cons, List.length_cons]
    omega

theorem p34_Y_prefix (k : ℕ) : p34Y k <+: p34Y (k + 1) := by
  induction k with
  | zero => exact List.nil_prefix
  | succ k ih =>
    obtain ⟨t, ht⟩ := p34_flatMap_prefix p34mu ih
    refine ⟨t, ?_⟩
    show 1 :: 2 :: ((p34Y k).flatMap p34mu ++ t) = 1 :: 2 :: (p34Y (k + 1)).flatMap p34mu
    rw [ht]

theorem p34_Y_prefix_add (k d : ℕ) : p34Y k <+: p34Y (k + d) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (p34_Y_prefix (k + d))

def p34L (k : ℕ) : List ℕ := p34S ++ (p34Y k).flatMap p34dp

theorem p34_L_prefix_add (k d : ℕ) : p34L k <+: p34L (k + d) := by
  obtain ⟨t, ht⟩ := p34_flatMap_prefix p34dp (p34_Y_prefix_add k d)
  refine ⟨t, ?_⟩
  unfold p34L
  rw [List.append_assoc, ht]

theorem p34_getD_prefix (i : ℕ) (l1 l2 : List ℕ) (hp : l1 <+: l2) (hi : i < l1.length) :
    l1.getD i 0 = l2.getD i 0 := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.getD_append _ _ _ _ hi]

theorem p34_S_len : p34S.length = 10 := rfl

theorem p34_W_eq (i k : ℕ) (h : i < (p34L k).length) : W i = (p34L k).getD i 0 := by
  rcases Nat.lt_or_ge i 3 with h3 | h3
  · have hk : (p34L k).getD i 0 = p34S.getD i 0 := by
      unfold p34L
      rw [List.getD_append _ _ _ _ (by rw [p34_S_len]; omega)]
    rw [hk]
    interval_cases i
    · rfl
    · rfl
    · rfl
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
    obtain ⟨t, ht, _⟩ := p34_iter j
    have hlen : j + 3 < (p34L (j + 1)).length := by
      have h1 := p34_Y_len (j + 1)
      have h2 := p34_flatMap_len p34dp p34_dp_len (p34Y (j + 1))
      unfold p34L
      rw [List.length_append, p34_S_len]
      omega
    have hW : W (j + 3) = (p34L (j + 1)).getD (j + 3) 0 := by
      have e : iter (j + 3 + 1) = p34L (j + 1) ++ t := by
        unfold p34L
        rw [List.append_assoc]
        exact ht
      show (iter (j + 3 + 1)).getD (j + 3) 0 = _
      rw [e, List.getD_append _ _ _ _ hlen]
    rw [hW]
    rcases le_total (j + 1) k with hk | hk
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact p34_getD_prefix _ _ _ (p34_L_prefix_add _ _) hlen
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      rw [hd] at hlen ⊢
      exact (p34_getD_prefix _ _ _ (p34_L_prefix_add _ _) h).symm

def p34X (n : ℕ) : ℕ := (p34Y (n + 1)).getD n 0

theorem p34_X_eq (n k : ℕ) (h : n < (p34Y k).length) : p34X n = (p34Y k).getD n 0 := by
  have h1 : n < (p34Y (n + 1)).length := by
    have h2 := p34_Y_len (n + 1)
    omega
  unfold p34X
  rcases le_total (n + 1) k with hk | hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact p34_getD_prefix n _ _ (p34_Y_prefix_add _ _) h1
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    rw [hd]
    exact (p34_getD_prefix n _ _ (p34_Y_prefix_add _ _) h).symm

def p34pl (f : ℕ → List ℕ) (l : List ℕ) (n : ℕ) : ℕ := ((l.take n).flatMap f).length

theorem p34_pl_succ (f : ℕ → List ℕ) (l : List ℕ) (n : ℕ) (h : n < l.length) :
    p34pl f l (n + 1) = p34pl f l n + (f (l.getD n 0)).length := by
  induction l generalizing n with
  | nil => simp at h
  | cons x t ih =>
    cases n with
    | zero => simp [p34pl]
    | succ m =>
      have hm : m < t.length := by simpa using h
      have h2 := ih m hm
      simp only [p34pl, List.take_succ_cons, List.flatMap_cons, List.length_append,
        List.getD_cons_succ] at h2 ⊢
      omega

theorem p34_get_flatMap (f : ℕ → List ℕ) (l : List ℕ) (n j : ℕ) (h : n < l.length)
    (hj : j < (f (l.getD n 0)).length) :
    (l.flatMap f).getD (p34pl f l n + j) 0 = (f (l.getD n 0)).getD j 0 := by
  induction l generalizing n with
  | nil => simp at h
  | cons x t ih =>
    cases n with
    | zero =>
      simp only [p34pl, List.take_zero, List.flatMap_nil, List.length_nil, zero_add,
        List.flatMap_cons, List.getD_cons_zero] at hj ⊢
      rw [List.getD_append _ _ _ _ hj]
    | succ m =>
      have hm : m < t.length := by simpa using h
      have hj2 : j < (f (t.getD m 0)).length := by simpa using hj
      have h2 := ih m hm hj2
      simp only [p34pl, List.take_succ_cons, List.flatMap_cons, List.length_append,
        List.getD_cons_succ] at h2 ⊢
      rw [add_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
      exact h2

theorem p34_pl_le (f : ℕ → List ℕ) (l : List ℕ) (n : ℕ) :
    p34pl f l n ≤ (l.flatMap f).length := by
  unfold p34pl
  exact (p34_flatMap_prefix f (List.take_prefix n l)).length_le

def p34N : ℕ → ℕ
  | 0 => 2
  | n + 1 => p34N n + (p34mu (p34X n)).length

def p34len : ℕ → ℕ
  | 0 => 0
  | m + 1 => p34len m + (p34dp (p34X m)).length

theorem p34_pl_N (n k : ℕ) (h : n ≤ (p34Y k).length) :
    p34pl p34mu (p34Y k) n + 2 = p34N n := by
  induction n with
  | zero => simp [p34pl, p34N]
  | succ n ih =>
    have hn : n < (p34Y k).length := h
    have h2 := ih (le_of_lt hn)
    rw [p34_pl_succ _ _ _ hn, ← p34_X_eq n k hn]
    show _ = p34N n + (p34mu (p34X n)).length
    omega

theorem p34_pl_len (m k : ℕ) (h : m ≤ (p34Y k).length) :
    p34pl p34dp (p34Y k) m = p34len m := by
  induction m with
  | zero => simp [p34pl, p34len]
  | succ m ih =>
    have hm : m < (p34Y k).length := h
    have h2 := ih (le_of_lt hm)
    rw [p34_pl_succ _ _ _ hm, ← p34_X_eq m k hm]
    show _ = p34len m + (p34dp (p34X m)).length
    omega

theorem p34_X_struct (n j : ℕ) (hj : j < (p34mu (p34X n)).length) :
    p34X (p34N n + j) = (p34mu (p34X n)).getD j 0 := by
  have hn : n < (p34Y (n + 1)).length := by
    have h2 := p34_Y_len (n + 1)
    omega
  have hX := p34_X_eq n (n + 1) hn
  have e1 := p34_pl_N n (n + 1) (le_of_lt hn)
  have e2 := p34_pl_succ p34mu (p34Y (n + 1)) n hn
  have e3 := p34_pl_le p34mu (p34Y (n + 1)) (n + 1)
  rw [← hX] at e2
  have eY : p34Y (n + 1 + 1) = 1 :: 2 :: (p34Y (n + 1)).flatMap p34mu := rfl
  have hlt : p34N n + j < (p34Y (n + 1 + 1)).length := by
    rw [eY, List.length_cons, List.length_cons]
    omega
  have e4 : p34N n + j = (p34pl p34mu (p34Y (n + 1)) n + j) + 1 + 1 := by omega
  rw [p34_X_eq _ (n + 1 + 1) hlt, eY, e4, List.getD_cons_succ, List.getD_cons_succ, hX]
  exact p34_get_flatMap _ _ _ _ hn (by rw [← hX]; exact hj)

theorem p34_W_blk (m j : ℕ) (hj : j < (p34dp (p34X m)).length) :
    W (10 + p34len m + j) = (p34dp (p34X m)).getD j 0 := by
  have hm : m < (p34Y (m + 1)).length := by
    have h2 := p34_Y_len (m + 1)
    omega
  have hX := p34_X_eq m (m + 1) hm
  have e1 := p34_pl_len m (m + 1) (le_of_lt hm)
  have e2 := p34_pl_succ p34dp (p34Y (m + 1)) m hm
  have e3 := p34_pl_le p34dp (p34Y (m + 1)) (m + 1)
  rw [← hX] at e2
  have hlt : 10 + p34len m + j < (p34L (m + 1)).length := by
    unfold p34L
    rw [List.length_append, p34_S_len]
    omega
  have e4 : 10 + p34len m + j - 10 = p34pl p34dp (p34Y (m + 1)) m + j := by omega
  rw [p34_W_eq _ (m + 1) hlt]
  unfold p34L
  rw [List.getD_append_right _ _ _ _ (by rw [p34_S_len]; omega), p34_S_len, e4, hX]
  exact p34_get_flatMap _ _ _ _ hm (by rw [← hX]; exact hj)

theorem p34_W_S (i : ℕ) (h : i < 10) : W i = p34S.getD i 0 := by
  have e : (p34L 1).length = 17 := rfl
  rw [p34_W_eq i 1 (by rw [e]; omega)]
  unfold p34L
  rw [List.getD_append _ _ _ _ (by rw [p34_S_len]; exact h)]

def p34sum (w : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => p34sum w m + w (p34X m)

theorem p34_sum_1 (w : ℕ → ℤ) (q : ℕ) : p34sum w (q + 1) = p34sum w q + w (p34X q) := rfl

theorem p34_sum_2 (w : ℕ → ℤ) (q : ℕ) :
    p34sum w (q + 2) = p34sum w q + w (p34X q) + w (p34X (q + 1)) := rfl

theorem p34_sum_add (w : ℕ → ℤ) (l : List ℕ) : ∀ q : ℕ,
    (∀ j, j < l.length → p34X (q + j) = l.getD j 0) →
    p34sum w (q + l.length) = p34sum w q + (l.map w).sum := by
  induction l with
  | nil =>
    intro q _
    simp
  | cons x t ih =>
    intro q h
    have h0 : p34X q = x := h 0 (Nat.succ_pos _)
    have ht : ∀ j, j < t.length → p34X (q + 1 + j) = t.getD j 0 := by
      intro j hj
      have h2 := h (j + 1) (Nat.succ_lt_succ hj)
      rw [List.getD_cons_succ] at h2
      rw [← h2]
      congr 1
      omega
    have e : q + (x :: t).length = q + 1 + t.length := by
      rw [List.length_cons]
      omega
    rw [e, ih (q + 1) ht, List.map_cons, List.sum_cons, p34_sum_1, h0]
    ring

theorem p34_X0 : p34X 0 = 1 := rfl

theorem p34_X1 : p34X 1 = 2 := rfl

theorem p34_sum_N (w w' : ℕ → ℤ) (hw : ∀ x, ((p34mu x).map w).sum = w' x) (n : ℕ) :
    p34sum w (p34N n) = w 1 + w 2 + p34sum w' n := by
  induction n with
  | zero =>
    show p34sum w 2 = w 1 + w 2 + 0
    rw [p34_sum_2, p34_X0, p34_X1]
    show 0 + w 1 + w 2 = w 1 + w 2 + 0
    ring
  | succ n ih =>
    have e : p34N (n + 1) = p34N n + (p34mu (p34X n)).length := rfl
    rw [e, p34_sum_add w _ _ (fun j hj => p34_X_struct n j hj), ih, hw, p34_sum_1]
    ring

def p34h1 : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | 2 => 2
  | 3 => 1
  | 4 => -1
  | _ => 0

def p34h2 : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => 0
  | 3 => 0
  | 4 => 2
  | _ => 1

def p34r : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | 3 => 1
  | 4 => -2
  | _ => 0

def p34q : ℕ → ℤ
  | 0 => -1
  | 1 => 0
  | 2 => -1
  | 3 => 0
  | 4 => 1
  | _ => 0

theorem p34_sum_addw (w1 w2 : ℕ → ℤ) (n : ℕ) :
    p34sum (fun x => w1 x + w2 x) n = p34sum w1 n + p34sum w2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [p34_sum_1, p34_sum_1, p34_sum_1, ih]
    ring

theorem p34_sum_negw (w1 : ℕ → ℤ) (n : ℕ) :
    p34sum (fun x => -w1 x) n = -p34sum w1 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [p34_sum_1, p34_sum_1, ih]
    ring

theorem p34_H1_N (n : ℕ) : p34sum p34h1 (p34N n) = 3 + p34sum p34h2 n := by
  rw [p34_sum_N p34h1 p34h2 (by intro x; rcases x with _ | _ | _ | _ | _ | x <;> rfl)]
  rfl

theorem p34_H2_N (n : ℕ) :
    p34sum p34h2 (p34N n) = 1 + (p34sum p34h1 n + p34sum p34h2 n) := by
  rw [p34_sum_N p34h2 (fun x => p34h1 x + p34h2 x)
    (by intro x; rcases x with _ | _ | _ | _ | _ | x <;> rfl), p34_sum_addw]
  rfl

theorem p34_R_N (n : ℕ) : p34sum p34r (p34N n) = 2 + p34sum p34q n := by
  rw [p34_sum_N p34r p34q (by intro x; rcases x with _ | _ | _ | _ | _ | x <;> rfl)]
  rfl

theorem p34_Q_N (n : ℕ) : p34sum p34q (p34N n) = -1 + -p34sum p34q n := by
  rw [p34_sum_N p34q (fun x => -p34q x)
    (by intro x; rcases x with _ | _ | _ | _ | _ | x <;> rfl), p34_sum_negw]
  rfl


def p34c1 : List ℕ → ℕ
  | [] => 0
  | x :: t => (if x = 1 then 1 else 0) + p34c1 t

def p34one : ℕ → ℕ
  | 0 => 0
  | m + 1 => p34one m + p34c1 (p34dp (p34X m))

theorem p34_len_w (x : ℕ) :
    ((p34dp x).length : ℤ) = p34h1 x + 3 * p34h2 x + p34r x + p34q x := by
  rcases x with _ | _ | _ | _ | _ | x <;> rfl

theorem p34_one_w (x : ℕ) :
    (p34c1 (p34dp x) : ℤ) = -p34h1 x + 2 * p34h2 x + 2 * p34r x + p34q x := by
  rcases x with _ | _ | _ | _ | _ | x <;> rfl

theorem p34_len_sum (m : ℕ) : (p34len m : ℤ) =
    p34sum p34h1 m + 3 * p34sum p34h2 m + p34sum p34r m + p34sum p34q m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show ((p34len m + (p34dp (p34X m)).length : ℕ) : ℤ) = _
    rw [Nat.cast_add, ih, p34_len_w, p34_sum_1, p34_sum_1, p34_sum_1, p34_sum_1]
    ring

theorem p34_one_sum (m : ℕ) : (p34one m : ℤ) =
    -p34sum p34h1 m + 2 * p34sum p34h2 m + 2 * p34sum p34r m + p34sum p34q m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show ((p34one m + p34c1 (p34dp (p34X m)) : ℕ) : ℤ) = _
    rw [Nat.cast_add, ih, p34_one_w, p34_sum_1, p34_sum_1, p34_sum_1, p34_sum_1]
    ring

theorem p34_s_sq : Real.sqrt 5 * Real.sqrt 5 = 5 :=
  Real.mul_self_sqrt (by norm_num)

theorem p34_s_ge : 2236 / 1000 ≤ Real.sqrt 5 := by
  by_contra h
  have h2 : Real.sqrt 5 ≤ 2236 / 1000 := (not_le.mp h).le
  linarith [p34_s_sq, mul_nonneg (Real.sqrt_nonneg 5) (sub_nonneg.mpr h2)]

theorem p34_s_le : Real.sqrt 5 ≤ 2237 / 1000 := by
  nlinarith [Real.sqrt_nonneg 5, p34_s_sq, mul_self_nonneg (Real.sqrt 5 - 2237 / 1000)]

def p34J (s : ℝ) (x : ℕ) (r q : ℤ) (h : ℝ) : Prop :=
  match x with
  | 0 => r = 1 ∧ q = 0 ∧ (s - 1) / 2 ≤ h ∧ h ≤ 2 * s - 3
  | 1 => (r = 0 ∧ q = 0 ∧ s - 3 ≤ h ∧ h ≤ 0) ∨
      (r = 1 ∧ q = 0 ∧ 3 - s ≤ h ∧ h ≤ (5 * s - 9) / 2)
  | 2 => r = 0 ∧ q = 0 ∧ 2 * s - 5 ≤ h ∧ h ≤ (s - 1) / 2
  | 3 => r = 0 ∧ q = 0 ∧ (s - 3) / 2 ≤ h ∧ h ≤ 2 * s - 4
  | 4 => r = 2 ∧ q = -1 ∧ 2 * s - 3 ≤ h ∧ h ≤ (3 * s - 1) / 2
  | _ => r = 2 ∧ q = -1 ∧ (5 * s - 7) / 2 ≤ h ∧ h ≤ (3 + s) / 2

def p34Inv (m : ℕ) : Prop :=
  p34J (Real.sqrt 5) (p34X m) (p34sum p34r m) (p34sum p34q m)
    ((p34sum p34h1 m : ℝ) + (1 - Real.sqrt 5) / 2 * (p34sum p34h2 m : ℝ))

theorem p34_inv0 : p34Inv 0 := by
  have h1 := p34_s_ge
  have h2 := p34_s_le
  have e1 : p34sum p34h1 0 = 0 := rfl
  have e2 : p34sum p34h2 0 = 0 := rfl
  unfold p34Inv
  rw [p34_X0, e1, e2]
  refine Or.inl ⟨rfl, rfl, ?_, ?_⟩
  · push_cast
    linarith
  · push_cast
    linarith

theorem p34_inv1 : p34Inv 1 := by
  have h1 := p34_s_ge
  have h2 := p34_s_le
  have e1 : p34sum p34h1 1 = 1 := rfl
  have e2 : p34sum p34h2 1 = 1 := rfl
  unfold p34Inv
  rw [p34_X1, e1, e2]
  show _ ∧ _ ∧ _ ∧ _
  refine ⟨rfl, rfl, ?_, ?_⟩
  · push_cast
    linarith
  · push_cast
    linarith


theorem p34_T_0_0_0 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s)
    (r q a b r' q' a' b' : ℤ) (hr : r' = 2 + q) (hq : q' = -1 + -q)
    (ha : a' = 3 + b) (hb : b' = 1 + (a + b))
    (hJ : r = 1 ∧ q = 0 ∧ (s - 1) / 2 ≤ (a : ℝ) + (1 - s) / 2 * (b : ℝ) ∧ (a : ℝ) + (1 - s) / 2 * (b : ℝ) ≤ 2 * s - 3) :
    r' = 2 ∧ q' = -1 ∧ 2 * s - 3 ≤ (a' : ℝ) + (1 - s) / 2 * (b' : ℝ) ∧ (a' : ℝ) + (1 - s) / 2 * (b' : ℝ) ≤ (3 * s - 1) / 2 := by
  obtain ⟨e1, e2, e3, e4⟩ := hJ
  subst hr hq ha hb
  have q1 : 0 ≤ ((a : ℝ) + (1 - s) / 2 * (b : ℝ) - ((s - 1) / 2)) * (s - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ (2 * s - 3 - ((a : ℝ) + (1 - s) / 2 * (b : ℝ))) * (s - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hbb : s * s * (b : ℝ) = 5 * (b : ℝ) := by rw [hs]
  push_cast
  refine ⟨by omega, by omega, ?_, ?_⟩
  · linarith [q1, q2, hs, hbb, h1]
  · linarith [q1, q2, hs, hbb, h1]

theorem p34_T_0_0_1 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s)
    (r q a b r' q' a' b' : ℤ) (hr : r' = 2 + q + (-2)) (hq : q' = -1 + -q + 1)
    (ha : a' = 3 + b + (-1)) (hb : b' = 1 + (a + b) + 2)
    (hJ : r = 1 ∧ q = 0 ∧ (s - 1) / 2 ≤ (a : ℝ) + (1 - s) / 2 * (b : ℝ) ∧ (a : ℝ) + (1 - s) / 2 * (b : ℝ) ≤ 2 * s - 3) :
    r' = 0 ∧ q' = 0 ∧ s - 3 ≤ (a' : ℝ) + (1 - s) / 2 * (b' : ℝ) ∧ (a' : ℝ) + (1 - s) / 2 * (b' : ℝ) ≤ 0 := by
  obtain ⟨e1, e2, e3, e4⟩ := hJ
  subst hr hq ha hb
  have q1 : 0 ≤ ((a : ℝ) + (1 - s) / 2 * (b : ℝ) - ((s - 1) / 2)) * (s - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ (2 * s - 3 - ((a : ℝ) + (1 - s) / 2 * (b : ℝ))) * (s - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hbb : s * s * (b : ℝ) = 5 * (b : ℝ) := by rw [hs]
  push_cast
  refine ⟨by omega, by omega, ?_, ?_⟩
  · linarith [q1, q2, hs, hbb, h1]
  · linarith [q1, q2, hs, hbb, h1]

theorem p34_T_0_0_2 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s)
    (r q a b r' q' a' b' : ℤ) (hr : r' = 2 + q + (-2) + 0) (hq : q' = -1 + -q + 1 + 0)
    (ha : a' = 3 + b + (-1) + 1) (hb : b' = 1 + (a + b) + 2 + 1)
    (hJ : r = 1 ∧ q = 0 ∧ (s - 1) / 2 ≤ (a : ℝ) + (1 - s) / 2 * (b : ℝ) ∧ (a : ℝ) + (1 - s) / 2 * (b : ℝ) ≤ 2 * s - 3) :
    r' = 0 ∧ q' = 0 ∧ (s - 3) / 2 ≤ (a' : ℝ) + (1 - s) / 2 * (b' : ℝ) ∧ (a' : ℝ) + (1 - s) / 2 * (b' : ℝ) ≤ 2 * s - 4 := by
  obtain ⟨e1, e2, e3, e4⟩ := hJ
  subst hr hq ha hb
  have q1 : 0 ≤ ((a : ℝ) + (1 - s) / 2 * (b : ℝ) - ((s - 1) / 2)) * (s - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ (2 * s - 3 - ((a : ℝ) + (1 - s) / 2 * (b : ℝ))) * (s - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hbb : s * s * (b : ℝ) = 5 * (b : ℝ) := by rw [hs]
  push_cast
  refine ⟨by omega, by omega, ?_, ?_⟩
  · linarith [q1, q2, hs, hbb, h1]
  · linarith [q1, q2, hs, hbb, h1]

theorem p34_T_1_0_0 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s) (h2 : s ≤ 2237 / 1000)
    (r q a b r' q' a' b' : ℤ) (hr : r' = 2 + q) (hq : q' = -1 + -q)
    (ha : a' = 3 + b) (hb : b' = 1 + (a + b))
    (hJ : r = 0 ∧ q = 0 ∧ s - 3 ≤ (a : ℝ) + (1 - s) / 2 * (b : ℝ) ∧ (a : ℝ) + (1 - s) / 2 * (b : ℝ) ≤ 0) :
    r' = 2 ∧ q' = -1 ∧ 2 * s - 3 ≤ (a' : ℝ) + (1 - s) / 2 * (b' : ℝ) ∧ (a' : ℝ) + (1 - s) / 2 * (b' : ℝ) ≤ (3 * s - 1) / 2 := by
  obtain ⟨e1, e2, e3, e4⟩ := hJ
  subst hr hq ha hb
  have q1 : 0 ≤ ((a : ℝ) + (1 - s) / 2 * (b : ℝ) - (s - 3)) * (s - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ (0 - ((a : ℝ) + (1 - s) / 2 * (b : ℝ))) * (s - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hbb : s * s * (b : ℝ) = 5 * (b : ℝ) := by rw [hs]
  push_cast
  refine ⟨by omega, by omega, ?_, ?_⟩
  · linarith [q1, q2, hs, hbb, h1, h2]
  · linarith [q1, q2, hs, hbb, h1, h2]

theorem p34_T_1_1_0 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s)
    (r q a b r' q' a' b' : ℤ) (hr : r' = 2 + q) (hq : q' = -1 + -q)
    (ha : a' = 3 + b) (hb : b' = 1 + (a + b))
    (hJ : r = 1 ∧ q = 0 ∧ 3 - s ≤ (a : ℝ) + (1 - s) / 2 * (b : ℝ) ∧ (a : ℝ) + (1 - s) / 2 * (b : ℝ) ≤ (5 * s - 9) / 2) :
    r' = 2 ∧ q' = -1 ∧ 2 * s - 3 ≤ (a' : ℝ) + (1 - s) / 2 * (b' : ℝ) ∧ (a' : ℝ) + (1 - s) / 2 * (b' : ℝ) ≤ (3 * s - 1) / 2 := by
  obtain ⟨e1, e2, e3, e4⟩ := hJ
  subst hr hq ha hb
  have q1 : 0 ≤ ((a : ℝ) + (1 - s) / 2 * (b : ℝ) - (3 - s)) * (s - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ ((5 * s - 9) / 2 - ((a : ℝ) + (1 - s) / 2 * (b : ℝ))) * (s - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hbb : s * s * (b : ℝ) = 5 * (b : ℝ) := by rw [hs]
  push_cast
  refine ⟨by omega, by omega, ?_, ?_⟩
  · linarith [q1, q2, hs, hbb, h1]
  · linarith [q1, q2, hs, hbb, h1]

theorem p34_T_1_0_1 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s) (h2 : s ≤ 2237 / 1000)
    (r q a b r' q' a' b' : ℤ) (hr : r' = 2 + q + (-2)) (hq : q' = -1 + -q + 1)
    (ha : a' = 3 + b + (-1)) (hb : b' = 1 + (a + b) + 2)
    (hJ : r = 0 ∧ q = 0 ∧ s - 3 ≤ (a : ℝ) + (1 - s) / 2 * (b : ℝ) ∧ (a : ℝ) + (1 - s) / 2 * (b : ℝ) ≤ 0) :
    r' = 0 ∧ q' = 0 ∧ 2 * s - 5 ≤ (a' : ℝ) + (1 - s) / 2 * (b' : ℝ) ∧ (a' : ℝ) + (1 - s) / 2 * (b' : ℝ) ≤ (s - 1) / 2 := by
  obtain ⟨e1, e2, e3, e4⟩ := hJ
  subst hr hq ha hb
  have q1 : 0 ≤ ((a : ℝ) + (1 - s) / 2 * (b : ℝ) - (s - 3)) * (s - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ (0 - ((a : ℝ) + (1 - s) / 2 * (b : ℝ))) * (s - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hbb : s * s * (b : ℝ) = 5 * (b : ℝ) := by rw [hs]
  push_cast
  refine ⟨by omega, by omega, ?_, ?_⟩
  · linarith [q1, q2, hs, hbb, h1, h2]
  · linarith [q1, q2, hs, hbb, h1, h2]

theorem p34_T_1_1_1 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s)
    (r q a b r' q' a' b' : ℤ) (hr : r' = 2 + q + (-2)) (hq : q' = -1 + -q + 1)
    (ha : a' = 3 + b + (-1)) (hb : b' = 1 + (a + b) + 2)
    (hJ : r = 1 ∧ q = 0 ∧ 3 - s ≤ (a : ℝ) + (1 - s) / 2 * (b : ℝ) ∧ (a : ℝ) + (1 - s) / 2 * (b : ℝ) ≤ (5 * s - 9) / 2) :
    r' = 0 ∧ q' = 0 ∧ 2 * s - 5 ≤ (a' : ℝ) + (1 - s) / 2 * (b' : ℝ) ∧ (a' : ℝ) + (1 - s) / 2 * (b' : ℝ) ≤ (s - 1) / 2 := by
  obtain ⟨e1, e2, e3, e4⟩ := hJ
  subst hr hq ha hb
  have q1 : 0 ≤ ((a : ℝ) + (1 - s) / 2 * (b : ℝ) - (3 - s)) * (s - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ ((5 * s - 9) / 2 - ((a : ℝ) + (1 - s) / 2 * (b : ℝ))) * (s - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hbb : s * s * (b : ℝ) = 5 * (b : ℝ) := by rw [hs]
  push_cast
  refine ⟨by omega, by omega, ?_, ?_⟩
  · linarith [q1, q2, hs, hbb, h1]
  · linarith [q1, q2, hs, hbb, h1]

theorem p34_T_2_0_0 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s) (h2 : s ≤ 2237 / 1000)
    (r q a b r' q' a' b' : ℤ) (hr : r' = 2 + q) (hq : q' = -1 + -q)
    (ha : a' = 3 + b) (hb : b' = 1 + (a + b))
    (hJ : r = 0 ∧ q = 0 ∧ 2 * s - 5 ≤ (a : ℝ) + (1 - s) / 2 * (b : ℝ) ∧ (a : ℝ) + (1 - s) / 2 * (b : ℝ) ≤ (s - 1) / 2) :
    r' = 2 ∧ q' = -1 ∧ 2 * s - 3 ≤ (a' : ℝ) + (1 - s) / 2 * (b' : ℝ) ∧ (a' : ℝ) + (1 - s) / 2 * (b' : ℝ) ≤ (3 * s - 1) / 2 := by
  obtain ⟨e1, e2, e3, e4⟩ := hJ
  subst hr hq ha hb
  have q1 : 0 ≤ ((a : ℝ) + (1 - s) / 2 * (b : ℝ) - (2 * s - 5)) * (s - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ ((s - 1) / 2 - ((a : ℝ) + (1 - s) / 2 * (b : ℝ))) * (s - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hbb : s * s * (b : ℝ) = 5 * (b : ℝ) := by rw [hs]
  push_cast
  refine ⟨by omega, by omega, ?_, ?_⟩
  · linarith [q1, q2, hs, hbb, h1, h2]
  · linarith [q1, q2, hs, hbb, h1, h2]

theorem p34_T_2_0_1 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s) (h2 : s ≤ 2237 / 1000)
    (r q a b r' q' a' b' : ℤ) (hr : r' = 2 + q + (-2)) (hq : q' = -1 + -q + 1)
    (ha : a' = 3 + b + (-1)) (hb : b' = 1 + (a + b) + 2)
    (hJ : r = 0 ∧ q = 0 ∧ 2 * s - 5 ≤ (a : ℝ) + (1 - s) / 2 * (b : ℝ) ∧ (a : ℝ) + (1 - s) / 2 * (b : ℝ) ≤ (s - 1) / 2) :
    r' = 0 ∧ q' = 0 ∧ (s - 3) / 2 ≤ (a' : ℝ) + (1 - s) / 2 * (b' : ℝ) ∧ (a' : ℝ) + (1 - s) / 2 * (b' : ℝ) ≤ 2 * s - 4 := by
  obtain ⟨e1, e2, e3, e4⟩ := hJ
  subst hr hq ha hb
  have q1 : 0 ≤ ((a : ℝ) + (1 - s) / 2 * (b : ℝ) - (2 * s - 5)) * (s - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ ((s - 1) / 2 - ((a : ℝ) + (1 - s) / 2 * (b : ℝ))) * (s - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hbb : s * s * (b : ℝ) = 5 * (b : ℝ) := by rw [hs]
  push_cast
  refine ⟨by omega, by omega, ?_, ?_⟩
  · linarith [q1, q2, hs, hbb, h1, h2]
  · linarith [q1, q2, hs, hbb, h1, h2]

theorem p34_T_3_0_0 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s)
    (r q a b r' q' a' b' : ℤ) (hr : r' = 2 + q) (hq : q' = -1 + -q)
    (ha : a' = 3 + b) (hb : b' = 1 + (a + b))
    (hJ : r = 0 ∧ q = 0 ∧ (s - 3) / 2 ≤ (a : ℝ) + (1 - s) / 2 * (b : ℝ) ∧ (a : ℝ) + (1 - s) / 2 * (b : ℝ) ≤ 2 * s - 4) :
    r' = 2 ∧ q' = -1 ∧ (5 * s - 7) / 2 ≤ (a' : ℝ) + (1 - s) / 2 * (b' : ℝ) ∧ (a' : ℝ) + (1 - s) / 2 * (b' : ℝ) ≤ (3 + s) / 2 := by
  obtain ⟨e1, e2, e3, e4⟩ := hJ
  subst hr hq ha hb
  have q1 : 0 ≤ ((a : ℝ) + (1 - s) / 2 * (b : ℝ) - ((s - 3) / 2)) * (s - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ (2 * s - 4 - ((a : ℝ) + (1 - s) / 2 * (b : ℝ))) * (s - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hbb : s * s * (b : ℝ) = 5 * (b : ℝ) := by rw [hs]
  push_cast
  refine ⟨by omega, by omega, ?_, ?_⟩
  · linarith [q1, q2, hs, hbb, h1]
  · linarith [q1, q2, hs, hbb, h1]

theorem p34_T_4_0_0 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s)
    (r q a b r' q' a' b' : ℤ) (hr : r' = 2 + q) (hq : q' = -1 + -q)
    (ha : a' = 3 + b) (hb : b' = 1 + (a + b))
    (hJ : r = 2 ∧ q = -1 ∧ 2 * s - 3 ≤ (a : ℝ) + (1 - s) / 2 * (b : ℝ) ∧ (a : ℝ) + (1 - s) / 2 * (b : ℝ) ≤ (3 * s - 1) / 2) :
    r' = 1 ∧ q' = 0 ∧ (s - 1) / 2 ≤ (a' : ℝ) + (1 - s) / 2 * (b' : ℝ) ∧ (a' : ℝ) + (1 - s) / 2 * (b' : ℝ) ≤ 2 * s - 3 := by
  obtain ⟨e1, e2, e3, e4⟩ := hJ
  subst hr hq ha hb
  have q1 : 0 ≤ ((a : ℝ) + (1 - s) / 2 * (b : ℝ) - (2 * s - 3)) * (s - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ ((3 * s - 1) / 2 - ((a : ℝ) + (1 - s) / 2 * (b : ℝ))) * (s - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hbb : s * s * (b : ℝ) = 5 * (b : ℝ) := by rw [hs]
  push_cast
  refine ⟨by omega, by omega, ?_, ?_⟩
  · linarith [q1, q2, hs, hbb, h1]
  · linarith [q1, q2, hs, hbb, h1]

theorem p34_T_5_0_0 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s)
    (r q a b r' q' a' b' : ℤ) (hr : r' = 2 + q) (hq : q' = -1 + -q)
    (ha : a' = 3 + b) (hb : b' = 1 + (a + b))
    (hJ : r = 2 ∧ q = -1 ∧ (5 * s - 7) / 2 ≤ (a : ℝ) + (1 - s) / 2 * (b : ℝ) ∧ (a : ℝ) + (1 - s) / 2 * (b : ℝ) ≤ (3 + s) / 2) :
    r' = 1 ∧ q' = 0 ∧ 3 - s ≤ (a' : ℝ) + (1 - s) / 2 * (b' : ℝ) ∧ (a' : ℝ) + (1 - s) / 2 * (b' : ℝ) ≤ (5 * s - 9) / 2 := by
  obtain ⟨e1, e2, e3, e4⟩ := hJ
  subst hr hq ha hb
  have q1 : 0 ≤ ((a : ℝ) + (1 - s) / 2 * (b : ℝ) - ((5 * s - 7) / 2)) * (s - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ ((3 + s) / 2 - ((a : ℝ) + (1 - s) / 2 * (b : ℝ))) * (s - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hbb : s * s * (b : ℝ) = 5 * (b : ℝ) := by rw [hs]
  push_cast
  refine ⟨by omega, by omega, ?_, ?_⟩
  · linarith [q1, q2, hs, hbb, h1]
  · linarith [q1, q2, hs, hbb, h1]

theorem p34_G_0_0 (n : ℕ) (hx : p34X n = 0) (hI : p34Inv n) :
    p34Inv (p34N n) := by
  have s0 : p34X (p34N n) = 4 := by
    have h := p34_X_struct n 0 (by rw [hx]; exact (by decide : 0 < 3))
    rw [hx] at h
    exact h
  have er : p34sum p34r (p34N n) = 2 + p34sum p34q n := p34_R_N n
  have eq : p34sum p34q (p34N n) = -1 + -p34sum p34q n := p34_Q_N n
  have ea : p34sum p34h1 (p34N n) = 3 + p34sum p34h2 n := p34_H1_N n
  have eb : p34sum p34h2 (p34N n) = 1 + (p34sum p34h1 n + p34sum p34h2 n) := p34_H2_N n
  unfold p34Inv at hI ⊢
  rw [hx] at hI
  rw [s0]
  exact p34_T_0_0_0 _ p34_s_sq p34_s_ge _ _ _ _ _ _ _ _ er eq ea eb hI

theorem p34_G_0_1 (n : ℕ) (hx : p34X n = 0) (hI : p34Inv n) :
    p34Inv (p34N n + 1) := by
  have s0 : p34X (p34N n) = 4 := by
    have h := p34_X_struct n 0 (by rw [hx]; exact (by decide : 0 < 3))
    rw [hx] at h
    exact h
  have s1 : p34X (p34N n + 1) = 1 := by
    have h := p34_X_struct n 1 (by rw [hx]; exact (by decide : 1 < 3))
    rw [hx] at h
    exact h
  have er : p34sum p34r (p34N n + 1) = 2 + p34sum p34q n + (-2) := by
    rw [p34_sum_1, s0, p34_R_N]
    rfl
  have eq : p34sum p34q (p34N n + 1) = -1 + -p34sum p34q n + 1 := by
    rw [p34_sum_1, s0, p34_Q_N]
    rfl
  have ea : p34sum p34h1 (p34N n + 1) = 3 + p34sum p34h2 n + (-1) := by
    rw [p34_sum_1, s0, p34_H1_N]
    rfl
  have eb : p34sum p34h2 (p34N n + 1) = 1 + (p34sum p34h1 n + p34sum p34h2 n) + 2 := by
    rw [p34_sum_1, s0, p34_H2_N]
    rfl
  unfold p34Inv at hI ⊢
  rw [hx] at hI
  rw [s1]
  exact Or.inl (p34_T_0_0_1 _ p34_s_sq p34_s_ge _ _ _ _ _ _ _ _ er eq ea eb hI)

theorem p34_G_0_2 (n : ℕ) (hx : p34X n = 0) (hI : p34Inv n) :
    p34Inv (p34N n + 2) := by
  have s0 : p34X (p34N n) = 4 := by
    have h := p34_X_struct n 0 (by rw [hx]; exact (by decide : 0 < 3))
    rw [hx] at h
    exact h
  have s1 : p34X (p34N n + 1) = 1 := by
    have h := p34_X_struct n 1 (by rw [hx]; exact (by decide : 1 < 3))
    rw [hx] at h
    exact h
  have s2 : p34X (p34N n + 2) = 3 := by
    have h := p34_X_struct n 2 (by rw [hx]; exact (by decide : 2 < 3))
    rw [hx] at h
    exact h
  have er : p34sum p34r (p34N n + 2) = 2 + p34sum p34q n + (-2) + 0 := by
    rw [p34_sum_2, s0, s1, p34_R_N]
    rfl
  have eq : p34sum p34q (p34N n + 2) = -1 + -p34sum p34q n + 1 + 0 := by
    rw [p34_sum_2, s0, s1, p34_Q_N]
    rfl
  have ea : p34sum p34h1 (p34N n + 2) = 3 + p34sum p34h2 n + (-1) + 1 := by
    rw [p34_sum_2, s0, s1, p34_H1_N]
    rfl
  have eb : p34sum p34h2 (p34N n + 2) = 1 + (p34sum p34h1 n + p34sum p34h2 n) + 2 + 1 := by
    rw [p34_sum_2, s0, s1, p34_H2_N]
    rfl
  unfold p34Inv at hI ⊢
  rw [hx] at hI
  rw [s2]
  exact p34_T_0_0_2 _ p34_s_sq p34_s_ge _ _ _ _ _ _ _ _ er eq ea eb hI

theorem p34_G_1_0 (n : ℕ) (hx : p34X n = 1) (hI : p34Inv n) :
    p34Inv (p34N n) := by
  have s0 : p34X (p34N n) = 4 := by
    have h := p34_X_struct n 0 (by rw [hx]; exact (by decide : 0 < 2))
    rw [hx] at h
    exact h
  have er : p34sum p34r (p34N n) = 2 + p34sum p34q n := p34_R_N n
  have eq : p34sum p34q (p34N n) = -1 + -p34sum p34q n := p34_Q_N n
  have ea : p34sum p34h1 (p34N n) = 3 + p34sum p34h2 n := p34_H1_N n
  have eb : p34sum p34h2 (p34N n) = 1 + (p34sum p34h1 n + p34sum p34h2 n) := p34_H2_N n
  unfold p34Inv at hI ⊢
  rw [hx] at hI
  rw [s0]
  have hI2 : (_ ∧ _ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _ ∧ _) := hI
  rcases hI2 with h0 | h0
  · exact p34_T_1_0_0 _ p34_s_sq p34_s_ge p34_s_le _ _ _ _ _ _ _ _ er eq ea eb h0
  · exact p34_T_1_1_0 _ p34_s_sq p34_s_ge _ _ _ _ _ _ _ _ er eq ea eb h0

theorem p34_G_1_1 (n : ℕ) (hx : p34X n = 1) (hI : p34Inv n) :
    p34Inv (p34N n + 1) := by
  have s0 : p34X (p34N n) = 4 := by
    have h := p34_X_struct n 0 (by rw [hx]; exact (by decide : 0 < 2))
    rw [hx] at h
    exact h
  have s1 : p34X (p34N n + 1) = 2 := by
    have h := p34_X_struct n 1 (by rw [hx]; exact (by decide : 1 < 2))
    rw [hx] at h
    exact h
  have er : p34sum p34r (p34N n + 1) = 2 + p34sum p34q n + (-2) := by
    rw [p34_sum_1, s0, p34_R_N]
    rfl
  have eq : p34sum p34q (p34N n + 1) = -1 + -p34sum p34q n + 1 := by
    rw [p34_sum_1, s0, p34_Q_N]
    rfl
  have ea : p34sum p34h1 (p34N n + 1) = 3 + p34sum p34h2 n + (-1) := by
    rw [p34_sum_1, s0, p34_H1_N]
    rfl
  have eb : p34sum p34h2 (p34N n + 1) = 1 + (p34sum p34h1 n + p34sum p34h2 n) + 2 := by
    rw [p34_sum_1, s0, p34_H2_N]
    rfl
  unfold p34Inv at hI ⊢
  rw [hx] at hI
  rw [s1]
  have hI2 : (_ ∧ _ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _ ∧ _) := hI
  rcases hI2 with h0 | h0
  · exact p34_T_1_0_1 _ p34_s_sq p34_s_ge p34_s_le _ _ _ _ _ _ _ _ er eq ea eb h0
  · exact p34_T_1_1_1 _ p34_s_sq p34_s_ge _ _ _ _ _ _ _ _ er eq ea eb h0

theorem p34_G_2_0 (n : ℕ) (hx : p34X n = 2) (hI : p34Inv n) :
    p34Inv (p34N n) := by
  have s0 : p34X (p34N n) = 4 := by
    have h := p34_X_struct n 0 (by rw [hx]; exact (by decide : 0 < 2))
    rw [hx] at h
    exact h
  have er : p34sum p34r (p34N n) = 2 + p34sum p34q n := p34_R_N n
  have eq : p34sum p34q (p34N n) = -1 + -p34sum p34q n := p34_Q_N n
  have ea : p34sum p34h1 (p34N n) = 3 + p34sum p34h2 n := p34_H1_N n
  have eb : p34sum p34h2 (p34N n) = 1 + (p34sum p34h1 n + p34sum p34h2 n) := p34_H2_N n
  unfold p34Inv at hI ⊢
  rw [hx] at hI
  rw [s0]
  exact p34_T_2_0_0 _ p34_s_sq p34_s_ge p34_s_le _ _ _ _ _ _ _ _ er eq ea eb hI

theorem p34_G_2_1 (n : ℕ) (hx : p34X n = 2) (hI : p34Inv n) :
    p34Inv (p34N n + 1) := by
  have s0 : p34X (p34N n) = 4 := by
    have h := p34_X_struct n 0 (by rw [hx]; exact (by decide : 0 < 2))
    rw [hx] at h
    exact h
  have s1 : p34X (p34N n + 1) = 3 := by
    have h := p34_X_struct n 1 (by rw [hx]; exact (by decide : 1 < 2))
    rw [hx] at h
    exact h
  have er : p34sum p34r (p34N n + 1) = 2 + p34sum p34q n + (-2) := by
    rw [p34_sum_1, s0, p34_R_N]
    rfl
  have eq : p34sum p34q (p34N n + 1) = -1 + -p34sum p34q n + 1 := by
    rw [p34_sum_1, s0, p34_Q_N]
    rfl
  have ea : p34sum p34h1 (p34N n + 1) = 3 + p34sum p34h2 n + (-1) := by
    rw [p34_sum_1, s0, p34_H1_N]
    rfl
  have eb : p34sum p34h2 (p34N n + 1) = 1 + (p34sum p34h1 n + p34sum p34h2 n) + 2 := by
    rw [p34_sum_1, s0, p34_H2_N]
    rfl
  unfold p34Inv at hI ⊢
  rw [hx] at hI
  rw [s1]
  exact p34_T_2_0_1 _ p34_s_sq p34_s_ge p34_s_le _ _ _ _ _ _ _ _ er eq ea eb hI

theorem p34_G_3_0 (n : ℕ) (hx : p34X n = 3) (hI : p34Inv n) :
    p34Inv (p34N n) := by
  have s0 : p34X (p34N n) = 5 := by
    have h := p34_X_struct n 0 (by rw [hx]; exact (by decide : 0 < 1))
    rw [hx] at h
    exact h
  have er : p34sum p34r (p34N n) = 2 + p34sum p34q n := p34_R_N n
  have eq : p34sum p34q (p34N n) = -1 + -p34sum p34q n := p34_Q_N n
  have ea : p34sum p34h1 (p34N n) = 3 + p34sum p34h2 n := p34_H1_N n
  have eb : p34sum p34h2 (p34N n) = 1 + (p34sum p34h1 n + p34sum p34h2 n) := p34_H2_N n
  unfold p34Inv at hI ⊢
  rw [hx] at hI
  rw [s0]
  exact p34_T_3_0_0 _ p34_s_sq p34_s_ge _ _ _ _ _ _ _ _ er eq ea eb hI

theorem p34_G_4_0 (n : ℕ) (hx : p34X n = 4) (hI : p34Inv n) :
    p34Inv (p34N n) := by
  have s0 : p34X (p34N n) = 0 := by
    have h := p34_X_struct n 0 (by rw [hx]; exact (by decide : 0 < 1))
    rw [hx] at h
    exact h
  have er : p34sum p34r (p34N n) = 2 + p34sum p34q n := p34_R_N n
  have eq : p34sum p34q (p34N n) = -1 + -p34sum p34q n := p34_Q_N n
  have ea : p34sum p34h1 (p34N n) = 3 + p34sum p34h2 n := p34_H1_N n
  have eb : p34sum p34h2 (p34N n) = 1 + (p34sum p34h1 n + p34sum p34h2 n) := p34_H2_N n
  unfold p34Inv at hI ⊢
  rw [hx] at hI
  rw [s0]
  exact p34_T_4_0_0 _ p34_s_sq p34_s_ge _ _ _ _ _ _ _ _ er eq ea eb hI

theorem p34_G_5_0 (n x : ℕ) (hx : p34X n = x + 5) (hI : p34Inv n) :
    p34Inv (p34N n) := by
  have s0 : p34X (p34N n) = 1 := by
    have h := p34_X_struct n 0 (by rw [hx]; exact (by decide : 0 < 1))
    rw [hx] at h
    exact h
  have er : p34sum p34r (p34N n) = 2 + p34sum p34q n := p34_R_N n
  have eq : p34sum p34q (p34N n) = -1 + -p34sum p34q n := p34_Q_N n
  have ea : p34sum p34h1 (p34N n) = 3 + p34sum p34h2 n := p34_H1_N n
  have eb : p34sum p34h2 (p34N n) = 1 + (p34sum p34h1 n + p34sum p34h2 n) := p34_H2_N n
  unfold p34Inv at hI ⊢
  rw [hx] at hI
  rw [s0]
  exact Or.inr (p34_T_5_0_0 _ p34_s_sq p34_s_ge _ _ _ _ _ _ _ _ er eq ea eb hI)

theorem p34_inv_step (n : ℕ) (hI : p34Inv n) :
    ∀ j, j < (p34mu (p34X n)).length → p34Inv (p34N n + j) := by
  intro j hj
  obtain ⟨x, hx⟩ : ∃ x, p34X n = x := ⟨_, rfl⟩
  rw [hx] at hj
  rcases x with _ | _ | _ | _ | _ | x
  · have hj2 : j < 3 := hj
    interval_cases j
    · exact p34_G_0_0 n hx hI
    · exact p34_G_0_1 n hx hI
    · exact p34_G_0_2 n hx hI
  · have hj2 : j < 2 := hj
    interval_cases j
    · exact p34_G_1_0 n hx hI
    · exact p34_G_1_1 n hx hI
  · have hj2 : j < 2 := hj
    interval_cases j
    · exact p34_G_2_0 n hx hI
    · exact p34_G_2_1 n hx hI
  · have hj2 : j < 1 := hj
    interval_cases j
    · exact p34_G_3_0 n hx hI
  · have hj2 : j < 1 := hj
    interval_cases j
    · exact p34_G_4_0 n hx hI
  · have hj2 : j < 1 := hj
    interval_cases j
    · exact p34_G_5_0 n x hx hI

theorem p34_B_A (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s) (h2 : s ≤ 2237 / 1000)
    (r q : ℤ) (H1 H2 F : ℝ)
    (hF : F = 10 + (H1 + 3 * H2 + (r : ℝ) + (q : ℝ)) -
      (3 + s) / 2 * (2 + (-H1 + 2 * H2 + 2 * (r : ℝ) + (q : ℝ))))
    (hJ : r = 1 ∧ q = 0 ∧ (s - 1) / 2 ≤ H1 + (1 - s) / 2 * H2 ∧ H1 + (1 - s) / 2 * H2 ≤ 2 * s - 3) :
    2 ≤ F ∧ F ≤ 6 + s := by
  obtain ⟨e1, e2, e3, e4⟩ := hJ
  subst e1 e2 hF
  have q1 : 0 ≤ (H1 + (1 - s) / 2 * H2 - ((s - 1) / 2)) * (5 + s) :=
    mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ (2 * s - 3 - (H1 + (1 - s) / 2 * H2)) * (5 + s) :=
    mul_nonneg (by linarith) (by linarith)
  have hbb : s * s * H2 = 5 * H2 := by rw [hs]
  push_cast
  refine ⟨?_, ?_⟩ <;> linarith [q1, q2, hs, hbb, h1, h2]

theorem p34_B_B0 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s)
    (r q : ℤ) (H1 H2 F : ℝ)
    (hF : F = 10 + (H1 + 3 * H2 + (r : ℝ) + (q : ℝ)) -
      (3 + s) / 2 * (2 + (-H1 + 2 * H2 + 2 * (r : ℝ) + (q : ℝ))))
    (hJ : r = 0 ∧ q = 0 ∧ s - 3 ≤ H1 + (1 - s) / 2 * H2 ∧ H1 + (1 - s) / 2 * H2 ≤ 0) :
    2 ≤ F ∧ F ≤ 6 + s := by
  obtain ⟨e1, e2, e3, e4⟩ := hJ
  subst e1 e2 hF
  have q1 : 0 ≤ (H1 + (1 - s) / 2 * H2 - (s - 3)) * (5 + s) :=
    mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ (0 - (H1 + (1 - s) / 2 * H2)) * (5 + s) :=
    mul_nonneg (by linarith) (by linarith)
  have hbb : s * s * H2 = 5 * H2 := by rw [hs]
  push_cast
  refine ⟨?_, ?_⟩ <;> linarith [q1, q2, hs, hbb, h1]

theorem p34_B_B1 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s) (h2 : s ≤ 2237 / 1000)
    (r q : ℤ) (H1 H2 F : ℝ)
    (hF : F = 10 + (H1 + 3 * H2 + (r : ℝ) + (q : ℝ)) -
      (3 + s) / 2 * (2 + (-H1 + 2 * H2 + 2 * (r : ℝ) + (q : ℝ))))
    (hJ : r = 1 ∧ q = 0 ∧ 3 - s ≤ H1 + (1 - s) / 2 * H2 ∧ H1 + (1 - s) / 2 * H2 ≤ (5 * s - 9) / 2) :
    2 ≤ F ∧ F ≤ 6 + s := by
  obtain ⟨e1, e2, e3, e4⟩ := hJ
  subst e1 e2 hF
  have q1 : 0 ≤ (H1 + (1 - s) / 2 * H2 - (3 - s)) * (5 + s) :=
    mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ ((5 * s - 9) / 2 - (H1 + (1 - s) / 2 * H2)) * (5 + s) :=
    mul_nonneg (by linarith) (by linarith)
  have hbb : s * s * H2 = 5 * H2 := by rw [hs]
  push_cast
  refine ⟨?_, ?_⟩ <;> linarith [q1, q2, hs, hbb, h1, h2]

theorem p34_B_C (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s)
    (r q : ℤ) (H1 H2 F : ℝ)
    (hF : F = 10 + (H1 + 3 * H2 + (r : ℝ) + (q : ℝ)) -
      (3 + s) / 2 * (2 + (-H1 + 2 * H2 + 2 * (r : ℝ) + (q : ℝ))))
    (hJ : r = 0 ∧ q = 0 ∧ 2 * s - 5 ≤ H1 + (1 - s) / 2 * H2 ∧ H1 + (1 - s) / 2 * H2 ≤ (s - 1) / 2) :
    2 ≤ F ∧ F ≤ 6 + s := by
  obtain ⟨e1, e2, e3, e4⟩ := hJ
  subst e1 e2 hF
  have q1 : 0 ≤ (H1 + (1 - s) / 2 * H2 - (2 * s - 5)) * (5 + s) :=
    mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ ((s - 1) / 2 - (H1 + (1 - s) / 2 * H2)) * (5 + s) :=
    mul_nonneg (by linarith) (by linarith)
  have hbb : s * s * H2 = 5 * H2 := by rw [hs]
  push_cast
  refine ⟨?_, ?_⟩ <;> linarith [q1, q2, hs, hbb, h1]

theorem p34_B_D (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s) (h2 : s ≤ 2237 / 1000)
    (r q : ℤ) (H1 H2 F : ℝ)
    (hF : F = 10 + (H1 + 3 * H2 + (r : ℝ) + (q : ℝ)) -
      (3 + s) / 2 * (2 + (-H1 + 2 * H2 + 2 * (r : ℝ) + (q : ℝ))))
    (hJ : r = 0 ∧ q = 0 ∧ (s - 3) / 2 ≤ H1 + (1 - s) / 2 * H2 ∧ H1 + (1 - s) / 2 * H2 ≤ 2 * s - 4) :
    2 ≤ F ∧ F ≤ 6 + s := by
  obtain ⟨e1, e2, e3, e4⟩ := hJ
  subst e1 e2 hF
  have q1 : 0 ≤ (H1 + (1 - s) / 2 * H2 - ((s - 3) / 2)) * (5 + s) :=
    mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ (2 * s - 4 - (H1 + (1 - s) / 2 * H2)) * (5 + s) :=
    mul_nonneg (by linarith) (by linarith)
  have hbb : s * s * H2 = 5 * H2 := by rw [hs]
  push_cast
  refine ⟨?_, ?_⟩ <;> linarith [q1, q2, hs, hbb, h1, h2]

theorem p34_B_E (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s)
    (r q : ℤ) (H1 H2 F : ℝ)
    (hF : F = 10 + (H1 + 3 * H2 + (r : ℝ) + (q : ℝ)) -
      (3 + s) / 2 * (2 + (-H1 + 2 * H2 + 2 * (r : ℝ) + (q : ℝ))))
    (hJ : r = 2 ∧ q = -1 ∧ 2 * s - 3 ≤ H1 + (1 - s) / 2 * H2 ∧ H1 + (1 - s) / 2 * H2 ≤ (3 * s - 1) / 2) :
    2 ≤ F ∧ F ≤ 6 + s ∧ 1 + s ≤ F := by
  obtain ⟨e1, e2, e3, e4⟩ := hJ
  subst e1 e2 hF
  have q1 : 0 ≤ (H1 + (1 - s) / 2 * H2 - (2 * s - 3)) * (5 + s) :=
    mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ ((3 * s - 1) / 2 - (H1 + (1 - s) / 2 * H2)) * (5 + s) :=
    mul_nonneg (by linarith) (by linarith)
  have hbb : s * s * H2 = 5 * H2 := by rw [hs]
  push_cast
  refine ⟨?_, ?_, ?_⟩ <;> linarith [q1, q2, hs, hbb, h1]

theorem p34_B_G (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s)
    (r q : ℤ) (H1 H2 F : ℝ)
    (hF : F = 10 + (H1 + 3 * H2 + (r : ℝ) + (q : ℝ)) -
      (3 + s) / 2 * (2 + (-H1 + 2 * H2 + 2 * (r : ℝ) + (q : ℝ))))
    (hJ : r = 2 ∧ q = -1 ∧ (5 * s - 7) / 2 ≤ H1 + (1 - s) / 2 * H2 ∧ H1 + (1 - s) / 2 * H2 ≤ (3 + s) / 2) :
    2 ≤ F ∧ F ≤ 6 + s ∧ 1 + s ≤ F := by
  obtain ⟨e1, e2, e3, e4⟩ := hJ
  subst e1 e2 hF
  have q1 : 0 ≤ (H1 + (1 - s) / 2 * H2 - ((5 * s - 7) / 2)) * (5 + s) :=
    mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ ((3 + s) / 2 - (H1 + (1 - s) / 2 * H2)) * (5 + s) :=
    mul_nonneg (by linarith) (by linarith)
  have hbb : s * s * H2 = 5 * H2 := by rw [hs]
  push_cast
  refine ⟨?_, ?_, ?_⟩ <;> linarith [q1, q2, hs, hbb, h1]

theorem p34_N_gt (n : ℕ) : n + 2 ≤ p34N n := by
  induction n with
  | zero => exact Nat.le_refl 2
  | succ n ih =>
    have h := p34_mu_len (p34X n)
    show n + 1 + 2 ≤ p34N n + (p34mu (p34X n)).length
    omega

theorem p34_inv_lt (n : ℕ) : ∀ m, m < p34N n → p34Inv m := by
  induction n with
  | zero =>
    intro m hm
    have hm2 : m < 2 := hm
    interval_cases m
    · exact p34_inv0
    · exact p34_inv1
  | succ n ih =>
    intro m hm
    have hg := p34_N_gt n
    have hI := ih n (by omega)
    rcases Nat.lt_or_ge m (p34N n) with h | h
    · exact ih m h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      have e : p34N (n + 1) = p34N n + (p34mu (p34X n)).length := rfl
      exact p34_inv_step n hI j (by omega)

theorem p34_inv (m : ℕ) : p34Inv m := by
  have hg := p34_N_gt m
  exact p34_inv_lt m m (by omega)

theorem p34_bnd (m : ℕ) :
    2 ≤ (10 + (p34len m : ℝ)) - (3 + Real.sqrt 5) / 2 * (2 + (p34one m : ℝ)) ∧
    (10 + (p34len m : ℝ)) - (3 + Real.sqrt 5) / 2 * (2 + (p34one m : ℝ)) ≤ 6 + Real.sqrt 5 ∧
    (p34so (p34X m) = 1 →
      1 + Real.sqrt 5 ≤ (10 + (p34len m : ℝ)) - (3 + Real.sqrt 5) / 2 * (2 + (p34one m : ℝ))) := by
  have hl : (p34len m : ℝ) = (p34sum p34h1 m : ℝ) + 3 * (p34sum p34h2 m : ℝ) +
      (p34sum p34r m : ℝ) + (p34sum p34q m : ℝ) := by
    exact_mod_cast p34_len_sum m
  have ho : (p34one m : ℝ) = -(p34sum p34h1 m : ℝ) + 2 * (p34sum p34h2 m : ℝ) +
      2 * (p34sum p34r m : ℝ) + (p34sum p34q m : ℝ) := by
    exact_mod_cast p34_one_sum m
  have hF : (10 + (p34len m : ℝ)) - (3 + Real.sqrt 5) / 2 * (2 + (p34one m : ℝ)) =
      10 + ((p34sum p34h1 m : ℝ) + 3 * (p34sum p34h2 m : ℝ) + (p34sum p34r m : ℝ) +
        (p34sum p34q m : ℝ)) - (3 + Real.sqrt 5) / 2 * (2 + (-(p34sum p34h1 m : ℝ) +
        2 * (p34sum p34h2 m : ℝ) + 2 * (p34sum p34r m : ℝ) + (p34sum p34q m : ℝ))) := by
    rw [hl, ho]
  have hI := p34_inv m
  unfold p34Inv at hI
  obtain ⟨x, hx⟩ : ∃ x, p34X m = x := ⟨_, rfl⟩
  rw [hx] at hI ⊢
  rcases x with _ | _ | _ | _ | _ | x
  · obtain ⟨b1, b2⟩ := p34_B_A _ p34_s_sq p34_s_ge p34_s_le _ _ _ _ _ hF hI
    exact ⟨b1, b2, fun h => absurd h (by decide)⟩
  · have hI2 : (_ ∧ _ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _ ∧ _) := hI
    rcases hI2 with h0 | h0
    · obtain ⟨b1, b2⟩ := p34_B_B0 _ p34_s_sq p34_s_ge _ _ _ _ _ hF h0
      exact ⟨b1, b2, fun h => absurd h (by decide)⟩
    · obtain ⟨b1, b2⟩ := p34_B_B1 _ p34_s_sq p34_s_ge p34_s_le _ _ _ _ _ hF h0
      exact ⟨b1, b2, fun h => absurd h (by decide)⟩
  · obtain ⟨b1, b2⟩ := p34_B_C _ p34_s_sq p34_s_ge _ _ _ _ _ hF hI
    exact ⟨b1, b2, fun h => absurd h (by decide)⟩
  · obtain ⟨b1, b2⟩ := p34_B_D _ p34_s_sq p34_s_ge p34_s_le _ _ _ _ _ hF hI
    exact ⟨b1, b2, fun h => absurd h (by decide)⟩
  · obtain ⟨b1, b2, b3⟩ := p34_B_E _ p34_s_sq p34_s_ge _ _ _ _ _ hF hI
    exact ⟨b1, b2, fun _ => b3⟩
  · obtain ⟨b1, b2, b3⟩ := p34_B_G _ p34_s_sq p34_s_ge _ _ _ _ _ hF hI
    exact ⟨b1, b2, fun _ => b3⟩


def p34Z (q : ℕ) : ℕ := Nat.count (fun i => W i = 0) q

def p34c0 : List ℕ → ℕ
  | [] => 0
  | x :: t => (if x = 0 then 1 else 0) + p34c0 t

theorem p34_Z_succ (q : ℕ) : p34Z (q + 1) = p34Z q + if W q = 0 then 1 else 0 := by
  unfold p34Z
  rw [Nat.count_succ]

theorem p34_Z_pos (q q2 : ℕ) (hq : q2 = q + 1) (h : W q = 0) : p34Z q2 = p34Z q + 1 := by
  subst hq
  rw [p34_Z_succ, if_pos h]

theorem p34_Z_neg (q q2 : ℕ) (hq : q2 = q + 1) (h : W q = 1) : p34Z q2 = p34Z q := by
  subst hq
  rw [p34_Z_succ, if_neg (by rw [h]; decide), Nat.add_zero]

theorem p34_Z_add (l : List ℕ) : ∀ q : ℕ, (∀ j, j < l.length → W (q + j) = l.getD j 0) →
    p34Z (q + l.length) = p34Z q + p34c0 l := by
  induction l with
  | nil =>
    intro q _
    rfl
  | cons x t ih =>
    intro q h
    have h0 : W q = x := h 0 (Nat.succ_pos _)
    have ht : ∀ j, j < t.length → W (q + 1 + j) = t.getD j 0 := by
      intro j hj
      have h2 := h (j + 1) (Nat.succ_lt_succ hj)
      rw [List.getD_cons_succ] at h2
      rw [← h2]
      congr 1
      omega
    have e : q + (x :: t).length = q + 1 + t.length := by
      rw [List.length_cons]
      omega
    rw [e, ih (q + 1) ht, p34_Z_succ, h0]
    exact Nat.add_assoc _ _ _

def p34zer : ℕ → ℕ
  | 0 => 0
  | m + 1 => p34zer m + p34c0 (p34dp (p34X m))

theorem p34_Z_blk (m : ℕ) : p34Z (10 + p34len m) = 8 + p34zer m := by
  induction m with
  | zero =>
    have h := p34_Z_add p34S 0 (by
      intro j hj
      rw [Nat.zero_add]
      exact p34_W_S j hj)
    have c0 : p34Z 0 = 0 := Nat.count_zero _
    rw [c0] at h
    exact h
  | succ m ih =>
    have h := p34_Z_add (p34dp (p34X m)) (10 + p34len m) (fun j hj => p34_W_blk m j hj)
    rw [ih] at h
    show p34Z (10 + (p34len m + (p34dp (p34X m)).length)) =
      8 + (p34zer m + p34c0 (p34dp (p34X m)))
    rw [← Nat.add_assoc, h, Nat.add_assoc]

theorem p34_c01 (x : ℕ) : p34c0 (p34dp x) + p34c1 (p34dp x) = (p34dp x).length := by
  rcases x with _ | _ | _ | _ | _ | x <;> rfl

theorem p34_len_zer (m : ℕ) : p34len m = p34zer m + p34one m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h := p34_c01 (p34X m)
    show p34len m + (p34dp (p34X m)).length =
      (p34zer m + p34c0 (p34dp (p34X m))) + (p34one m + p34c1 (p34dp (p34X m)))
    omega

theorem p34_dp_zero (x : ℕ) : ∃ j, j < (p34dp x).length ∧ (p34dp x).getD j 0 = 0 := by
  rcases x with _ | _ | _ | _ | _ | x
  · exact ⟨0, (by decide : 0 < 5), rfl⟩
  · exact ⟨0, (by decide : 0 < 4), rfl⟩
  · exact ⟨0, (by decide : 0 < 3), rfl⟩
  · exact ⟨0, (by decide : 0 < 2), rfl⟩
  · exact ⟨1, (by decide : 1 < 4), rfl⟩
  · exact ⟨1, (by decide : 1 < 3), rfl⟩

theorem p34_len_ge (m : ℕ) : m ≤ p34len m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have h := p34_dp_len (p34X m)
    show m + 1 ≤ p34len m + (p34dp (p34X m)).length
    omega

theorem p34_inf : (Set.ofPred (fun i => W i = 0)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨b, hb⟩
  obtain ⟨j, hj, h0⟩ := p34_dp_zero (p34X (b + 1))
  have hW := p34_W_blk (b + 1) j hj
  rw [h0] at hW
  have h2 : 10 + p34len (b + 1) + j ≤ b :=
    hb (show W (10 + p34len (b + 1) + j) = 0 from hW)
  have h3 := p34_len_ge (b + 1)
  omega

theorem p34_a_spec (k : ℕ) : ∃ p, a (k + 1) = p + 1 ∧ W p = 0 ∧ p34Z p = k := by
  have ha : a (k + 1) = Nat.nth (fun i => W i = 0) k + 1 := by
    unfold a
    rw [Nat.add_sub_cancel]
  exact ⟨_, ha, Nat.nth_mem_of_infinite p34_inf k, Nat.count_nth_of_infinite p34_inf k⟩

theorem p34_loc (m : ℕ) : ∀ p, 10 ≤ p → p < 10 + p34len m →
    ∃ m2 j, j < (p34dp (p34X m2)).length ∧ p = 10 + p34len m2 + j := by
  induction m with
  | zero =>
    intro p h1 h2
    have e0 : p34len 0 = 0 := rfl
    omega
  | succ m ih =>
    intro p h1 h2
    rcases Nat.lt_or_ge p (10 + p34len m) with h | h
    · exact ih p h1 h
    · have e : p34len (m + 1) = p34len m + (p34dp (p34X m)).length := rfl
      exact ⟨m, p - (10 + p34len m), by omega, by omega⟩

def p34Bd (p : ℕ) : Prop :=
  0 < (1 + Real.sqrt 5) / 2 * ((p34Z p : ℝ) + 1) - ((p : ℝ) + 1) ∧
    (1 + Real.sqrt 5) / 2 * ((p34Z p : ℝ) + 1) - ((p : ℝ) + 1) ≤ 9 ∧ p34Z p + 1 ≤ p

theorem p34_blk_0 (m : ℕ) (hx : p34X m = 0) :
    ∀ j, j < 5 → W (10 + p34len m + j) = 0 → p34Bd (10 + p34len m + j) := by
  have h1 := p34_s_ge
  have h2 := p34_s_le
  have hs := p34_s_sq
  obtain ⟨b1, b2, b3⟩ := p34_bnd m
  have hz := p34_Z_blk m
  have hln := p34_len_zer m
  have hzr : (p34zer m : ℝ) = (p34len m : ℝ) - (p34one m : ℝ) := by
    have h3 : (p34len m : ℝ) = (p34zer m : ℝ) + (p34one m : ℝ) := by exact_mod_cast hln
    linarith
  have q1 := mul_nonneg (sub_nonneg.mpr b1) (by linarith : (0 : ℝ) ≤ Real.sqrt 5 - 1)
  have q2 := mul_nonneg (sub_nonneg.mpr b2) (by linarith : (0 : ℝ) ≤ Real.sqrt 5 - 1)
  have hso : Real.sqrt 5 * Real.sqrt 5 * (p34one m : ℝ) = 5 * (p34one m : ℝ) := by rw [hs]
  have w0 : W (10 + p34len m) = 0 := by
    have h := p34_W_blk m 0 (by rw [hx]; exact (by decide : 0 < 5))
    rw [hx] at h
    exact h
  have w1 : W (10 + p34len m + 1) = 0 := by
    have h := p34_W_blk m 1 (by rw [hx]; exact (by decide : 1 < 5))
    rw [hx] at h
    exact h
  have w2 : W (10 + p34len m + 2) = 0 := by
    have h := p34_W_blk m 2 (by rw [hx]; exact (by decide : 2 < 5))
    rw [hx] at h
    exact h
  have w3 : W (10 + p34len m + 3) = 0 := by
    have h := p34_W_blk m 3 (by rw [hx]; exact (by decide : 3 < 5))
    rw [hx] at h
    exact h
  have w4 : W (10 + p34len m + 4) = 1 := by
    have h := p34_W_blk m 4 (by rw [hx]; exact (by decide : 4 < 5))
    rw [hx] at h
    exact h
  have z1 : p34Z (10 + p34len m + 1) = 8 + p34zer m + 1 := by
    have h := p34_Z_pos (10 + p34len m) (10 + p34len m + 1) rfl w0
    omega
  have z2 : p34Z (10 + p34len m + 2) = 8 + p34zer m + 2 := by
    have h := p34_Z_pos (10 + p34len m + 1) (10 + p34len m + 2) rfl w1
    omega
  have z3 : p34Z (10 + p34len m + 3) = 8 + p34zer m + 3 := by
    have h := p34_Z_pos (10 + p34len m + 2) (10 + p34len m + 3) rfl w2
    omega
  have z4 : p34Z (10 + p34len m + 4) = 8 + p34zer m + 4 := by
    have h := p34_Z_pos (10 + p34len m + 3) (10 + p34len m + 4) rfl w3
    omega
  intro j hj hW
  interval_cases j
  · show p34Bd (10 + p34len m)
    unfold p34Bd
    rw [hz]
    push_cast
    rw [hzr]
    refine ⟨?_, ?_, by omega⟩
    · linarith [q1, q2, hs, hso]
    · linarith [q1, q2, hs, hso]
  · unfold p34Bd
    rw [z1]
    push_cast
    rw [hzr]
    refine ⟨?_, ?_, by omega⟩
    · linarith [q1, q2, hs, hso]
    · linarith [q1, q2, hs, hso]
  · unfold p34Bd
    rw [z2]
    push_cast
    rw [hzr]
    refine ⟨?_, ?_, by omega⟩
    · linarith [q1, q2, hs, hso]
    · linarith [q1, q2, hs, hso]
  · unfold p34Bd
    rw [z3]
    push_cast
    rw [hzr]
    refine ⟨?_, ?_, by omega⟩
    · linarith [q1, q2, hs, hso]
    · linarith [q1, q2, hs, hso]
  · rw [w4] at hW
    exact absurd hW (by decide)

theorem p34_blk_1 (m : ℕ) (hx : p34X m = 1) :
    ∀ j, j < 4 → W (10 + p34len m + j) = 0 → p34Bd (10 + p34len m + j) := by
  have h1 := p34_s_ge
  have h2 := p34_s_le
  have hs := p34_s_sq
  obtain ⟨b1, b2, b3⟩ := p34_bnd m
  have hz := p34_Z_blk m
  have hln := p34_len_zer m
  have hzr : (p34zer m : ℝ) = (p34len m : ℝ) - (p34one m : ℝ) := by
    have h3 : (p34len m : ℝ) = (p34zer m : ℝ) + (p34one m : ℝ) := by exact_mod_cast hln
    linarith
  have q1 := mul_nonneg (sub_nonneg.mpr b1) (by linarith : (0 : ℝ) ≤ Real.sqrt 5 - 1)
  have q2 := mul_nonneg (sub_nonneg.mpr b2) (by linarith : (0 : ℝ) ≤ Real.sqrt 5 - 1)
  have hso : Real.sqrt 5 * Real.sqrt 5 * (p34one m : ℝ) = 5 * (p34one m : ℝ) := by rw [hs]
  have w0 : W (10 + p34len m) = 0 := by
    have h := p34_W_blk m 0 (by rw [hx]; exact (by decide : 0 < 4))
    rw [hx] at h
    exact h
  have w1 : W (10 + p34len m + 1) = 0 := by
    have h := p34_W_blk m 1 (by rw [hx]; exact (by decide : 1 < 4))
    rw [hx] at h
    exact h
  have w2 : W (10 + p34len m + 2) = 0 := by
    have h := p34_W_blk m 2 (by rw [hx]; exact (by decide : 2 < 4))
    rw [hx] at h
    exact h
  have w3 : W (10 + p34len m + 3) = 1 := by
    have h := p34_W_blk m 3 (by rw [hx]; exact (by decide : 3 < 4))
    rw [hx] at h
    exact h
  have z1 : p34Z (10 + p34len m + 1) = 8 + p34zer m + 1 := by
    have h := p34_Z_pos (10 + p34len m) (10 + p34len m + 1) rfl w0
    omega
  have z2 : p34Z (10 + p34len m + 2) = 8 + p34zer m + 2 := by
    have h := p34_Z_pos (10 + p34len m + 1) (10 + p34len m + 2) rfl w1
    omega
  have z3 : p34Z (10 + p34len m + 3) = 8 + p34zer m + 3 := by
    have h := p34_Z_pos (10 + p34len m + 2) (10 + p34len m + 3) rfl w2
    omega
  intro j hj hW
  interval_cases j
  · show p34Bd (10 + p34len m)
    unfold p34Bd
    rw [hz]
    push_cast
    rw [hzr]
    refine ⟨?_, ?_, by omega⟩
    · linarith [q1, q2, hs, hso]
    · linarith [q1, q2, hs, hso]
  · unfold p34Bd
    rw [z1]
    push_cast
    rw [hzr]
    refine ⟨?_, ?_, by omega⟩
    · linarith [q1, q2, hs, hso]
    · linarith [q1, q2, hs, hso]
  · unfold p34Bd
    rw [z2]
    push_cast
    rw [hzr]
    refine ⟨?_, ?_, by omega⟩
    · linarith [q1, q2, hs, hso]
    · linarith [q1, q2, hs, hso]
  · rw [w3] at hW
    exact absurd hW (by decide)

theorem p34_blk_2 (m : ℕ) (hx : p34X m = 2) :
    ∀ j, j < 3 → W (10 + p34len m + j) = 0 → p34Bd (10 + p34len m + j) := by
  have h1 := p34_s_ge
  have h2 := p34_s_le
  have hs := p34_s_sq
  obtain ⟨b1, b2, b3⟩ := p34_bnd m
  have hz := p34_Z_blk m
  have hln := p34_len_zer m
  have hzr : (p34zer m : ℝ) = (p34len m : ℝ) - (p34one m : ℝ) := by
    have h3 : (p34len m : ℝ) = (p34zer m : ℝ) + (p34one m : ℝ) := by exact_mod_cast hln
    linarith
  have q1 := mul_nonneg (sub_nonneg.mpr b1) (by linarith : (0 : ℝ) ≤ Real.sqrt 5 - 1)
  have q2 := mul_nonneg (sub_nonneg.mpr b2) (by linarith : (0 : ℝ) ≤ Real.sqrt 5 - 1)
  have hso : Real.sqrt 5 * Real.sqrt 5 * (p34one m : ℝ) = 5 * (p34one m : ℝ) := by rw [hs]
  have w0 : W (10 + p34len m) = 0 := by
    have h := p34_W_blk m 0 (by rw [hx]; exact (by decide : 0 < 3))
    rw [hx] at h
    exact h
  have w1 : W (10 + p34len m + 1) = 0 := by
    have h := p34_W_blk m 1 (by rw [hx]; exact (by decide : 1 < 3))
    rw [hx] at h
    exact h
  have w2 : W (10 + p34len m + 2) = 1 := by
    have h := p34_W_blk m 2 (by rw [hx]; exact (by decide : 2 < 3))
    rw [hx] at h
    exact h
  have z1 : p34Z (10 + p34len m + 1) = 8 + p34zer m + 1 := by
    have h := p34_Z_pos (10 + p34len m) (10 + p34len m + 1) rfl w0
    omega
  have z2 : p34Z (10 + p34len m + 2) = 8 + p34zer m + 2 := by
    have h := p34_Z_pos (10 + p34len m + 1) (10 + p34len m + 2) rfl w1
    omega
  intro j hj hW
  interval_cases j
  · show p34Bd (10 + p34len m)
    unfold p34Bd
    rw [hz]
    push_cast
    rw [hzr]
    refine ⟨?_, ?_, by omega⟩
    · linarith [q1, q2, hs, hso]
    · linarith [q1, q2, hs, hso]
  · unfold p34Bd
    rw [z1]
    push_cast
    rw [hzr]
    refine ⟨?_, ?_, by omega⟩
    · linarith [q1, q2, hs, hso]
    · linarith [q1, q2, hs, hso]
  · rw [w2] at hW
    exact absurd hW (by decide)

theorem p34_blk_3 (m : ℕ) (hx : p34X m = 3) :
    ∀ j, j < 2 → W (10 + p34len m + j) = 0 → p34Bd (10 + p34len m + j) := by
  have h1 := p34_s_ge
  have h2 := p34_s_le
  have hs := p34_s_sq
  obtain ⟨b1, b2, b3⟩ := p34_bnd m
  have hz := p34_Z_blk m
  have hln := p34_len_zer m
  have hzr : (p34zer m : ℝ) = (p34len m : ℝ) - (p34one m : ℝ) := by
    have h3 : (p34len m : ℝ) = (p34zer m : ℝ) + (p34one m : ℝ) := by exact_mod_cast hln
    linarith
  have q1 := mul_nonneg (sub_nonneg.mpr b1) (by linarith : (0 : ℝ) ≤ Real.sqrt 5 - 1)
  have q2 := mul_nonneg (sub_nonneg.mpr b2) (by linarith : (0 : ℝ) ≤ Real.sqrt 5 - 1)
  have hso : Real.sqrt 5 * Real.sqrt 5 * (p34one m : ℝ) = 5 * (p34one m : ℝ) := by rw [hs]
  have w0 : W (10 + p34len m) = 0 := by
    have h := p34_W_blk m 0 (by rw [hx]; exact (by decide : 0 < 2))
    rw [hx] at h
    exact h
  have w1 : W (10 + p34len m + 1) = 1 := by
    have h := p34_W_blk m 1 (by rw [hx]; exact (by decide : 1 < 2))
    rw [hx] at h
    exact h
  have z1 : p34Z (10 + p34len m + 1) = 8 + p34zer m + 1 := by
    have h := p34_Z_pos (10 + p34len m) (10 + p34len m + 1) rfl w0
    omega
  intro j hj hW
  interval_cases j
  · show p34Bd (10 + p34len m)
    unfold p34Bd
    rw [hz]
    push_cast
    rw [hzr]
    refine ⟨?_, ?_, by omega⟩
    · linarith [q1, q2, hs, hso]
    · linarith [q1, q2, hs, hso]
  · rw [w1] at hW
    exact absurd hW (by decide)

theorem p34_blk_4 (m : ℕ) (hx : p34X m = 4) :
    ∀ j, j < 4 → W (10 + p34len m + j) = 0 → p34Bd (10 + p34len m + j) := by
  have h1 := p34_s_ge
  have h2 := p34_s_le
  have hs := p34_s_sq
  obtain ⟨b1, b2, b3⟩ := p34_bnd m
  have b4 := b3 (by rw [hx]; rfl)
  have hz := p34_Z_blk m
  have hln := p34_len_zer m
  have hzr : (p34zer m : ℝ) = (p34len m : ℝ) - (p34one m : ℝ) := by
    have h3 : (p34len m : ℝ) = (p34zer m : ℝ) + (p34one m : ℝ) := by exact_mod_cast hln
    linarith
  have q1 := mul_nonneg (sub_nonneg.mpr b4) (by linarith : (0 : ℝ) ≤ Real.sqrt 5 - 1)
  have q2 := mul_nonneg (sub_nonneg.mpr b2) (by linarith : (0 : ℝ) ≤ Real.sqrt 5 - 1)
  have hso : Real.sqrt 5 * Real.sqrt 5 * (p34one m : ℝ) = 5 * (p34one m : ℝ) := by rw [hs]
  have w0 : W (10 + p34len m) = 1 := by
    have h := p34_W_blk m 0 (by rw [hx]; exact (by decide : 0 < 4))
    rw [hx] at h
    exact h
  have w1 : W (10 + p34len m + 1) = 0 := by
    have h := p34_W_blk m 1 (by rw [hx]; exact (by decide : 1 < 4))
    rw [hx] at h
    exact h
  have w2 : W (10 + p34len m + 2) = 0 := by
    have h := p34_W_blk m 2 (by rw [hx]; exact (by decide : 2 < 4))
    rw [hx] at h
    exact h
  have w3 : W (10 + p34len m + 3) = 1 := by
    have h := p34_W_blk m 3 (by rw [hx]; exact (by decide : 3 < 4))
    rw [hx] at h
    exact h
  have z1 : p34Z (10 + p34len m + 1) = 8 + p34zer m + 0 := by
    have h := p34_Z_neg (10 + p34len m) (10 + p34len m + 1) rfl w0
    omega
  have z2 : p34Z (10 + p34len m + 2) = 8 + p34zer m + 1 := by
    have h := p34_Z_pos (10 + p34len m + 1) (10 + p34len m + 2) rfl w1
    omega
  have z3 : p34Z (10 + p34len m + 3) = 8 + p34zer m + 2 := by
    have h := p34_Z_pos (10 + p34len m + 2) (10 + p34len m + 3) rfl w2
    omega
  intro j hj hW
  interval_cases j
  · have hW2 : W (10 + p34len m) = 0 := hW
    rw [w0] at hW2
    exact absurd hW2 (by decide)
  · unfold p34Bd
    rw [z1]
    push_cast
    rw [hzr]
    refine ⟨?_, ?_, by omega⟩
    · linarith [q1, q2, hs, hso]
    · linarith [q1, q2, hs, hso]
  · unfold p34Bd
    rw [z2]
    push_cast
    rw [hzr]
    refine ⟨?_, ?_, by omega⟩
    · linarith [q1, q2, hs, hso]
    · linarith [q1, q2, hs, hso]
  · rw [w3] at hW
    exact absurd hW (by decide)

theorem p34_blk_5 (m x : ℕ) (hx : p34X m = x + 5) :
    ∀ j, j < 3 → W (10 + p34len m + j) = 0 → p34Bd (10 + p34len m + j) := by
  have h1 := p34_s_ge
  have h2 := p34_s_le
  have hs := p34_s_sq
  obtain ⟨b1, b2, b3⟩ := p34_bnd m
  have b4 := b3 (by rw [hx]; rfl)
  have hz := p34_Z_blk m
  have hln := p34_len_zer m
  have hzr : (p34zer m : ℝ) = (p34len m : ℝ) - (p34one m : ℝ) := by
    have h3 : (p34len m : ℝ) = (p34zer m : ℝ) + (p34one m : ℝ) := by exact_mod_cast hln
    linarith
  have q1 := mul_nonneg (sub_nonneg.mpr b4) (by linarith : (0 : ℝ) ≤ Real.sqrt 5 - 1)
  have q2 := mul_nonneg (sub_nonneg.mpr b2) (by linarith : (0 : ℝ) ≤ Real.sqrt 5 - 1)
  have hso : Real.sqrt 5 * Real.sqrt 5 * (p34one m : ℝ) = 5 * (p34one m : ℝ) := by rw [hs]
  have w0 : W (10 + p34len m) = 1 := by
    have h := p34_W_blk m 0 (by rw [hx]; exact (by decide : 0 < 3))
    rw [hx] at h
    exact h
  have w1 : W (10 + p34len m + 1) = 0 := by
    have h := p34_W_blk m 1 (by rw [hx]; exact (by decide : 1 < 3))
    rw [hx] at h
    exact h
  have w2 : W (10 + p34len m + 2) = 1 := by
    have h := p34_W_blk m 2 (by rw [hx]; exact (by decide : 2 < 3))
    rw [hx] at h
    exact h
  have z1 : p34Z (10 + p34len m + 1) = 8 + p34zer m + 0 := by
    have h := p34_Z_neg (10 + p34len m) (10 + p34len m + 1) rfl w0
    omega
  have z2 : p34Z (10 + p34len m + 2) = 8 + p34zer m + 1 := by
    have h := p34_Z_pos (10 + p34len m + 1) (10 + p34len m + 2) rfl w1
    omega
  intro j hj hW
  interval_cases j
  · have hW2 : W (10 + p34len m) = 0 := hW
    rw [w0] at hW2
    exact absurd hW2 (by decide)
  · unfold p34Bd
    rw [z1]
    push_cast
    rw [hzr]
    refine ⟨?_, ?_, by omega⟩
    · linarith [q1, q2, hs, hso]
    · linarith [q1, q2, hs, hso]
  · rw [w2] at hW
    exact absurd hW (by decide)

theorem p34_blk (m j : ℕ) (hj : j < (p34dp (p34X m)).length)
    (hW : W (10 + p34len m + j) = 0) : p34Bd (10 + p34len m + j) := by
  obtain ⟨x, hx⟩ : ∃ x, p34X m = x := ⟨_, rfl⟩
  rw [hx] at hj
  rcases x with _ | _ | _ | _ | _ | x
  · exact p34_blk_0 m hx j hj hW
  · exact p34_blk_1 m hx j hj hW
  · exact p34_blk_2 m hx j hj hW
  · exact p34_blk_3 m hx j hj hW
  · exact p34_blk_4 m hx j hj hW
  · exact p34_blk_5 m x hx j hj hW

theorem p34_S_bd (p : ℕ) (hp : p < 10) (hW : W p = 0) (h2 : 2 ≤ p34Z p) : p34Bd p := by
  have h1 := p34_s_ge
  have h3 := p34_s_le
  have w0 : W 0 = 0 := p34_W_S 0 (by decide)
  have w1 : W 1 = 0 := p34_W_S 1 (by decide)
  have w2 : W 2 = 1 := p34_W_S 2 (by decide)
  have w3 : W 3 = 0 := p34_W_S 3 (by decide)
  have w4 : W 4 = 0 := p34_W_S 4 (by decide)
  have w5 : W 5 = 0 := p34_W_S 5 (by decide)
  have w6 : W 6 = 0 := p34_W_S 6 (by decide)
  have w7 : W 7 = 0 := p34_W_S 7 (by decide)
  have w8 : W 8 = 0 := p34_W_S 8 (by decide)
  have w9 : W 9 = 1 := p34_W_S 9 (by decide)
  have z0 : p34Z 0 = 0 := Nat.count_zero _
  have z1 : p34Z 1 = 1 := by
    have h := p34_Z_pos 0 1 rfl w0
    omega
  have z2 : p34Z 2 = 2 := by
    have h := p34_Z_pos 1 2 rfl w1
    omega
  have z3 : p34Z 3 = 2 := by
    have h := p34_Z_neg 2 3 rfl w2
    omega
  have z4 : p34Z 4 = 3 := by
    have h := p34_Z_pos 3 4 rfl w3
    omega
  have z5 : p34Z 5 = 4 := by
    have h := p34_Z_pos 4 5 rfl w4
    omega
  have z6 : p34Z 6 = 5 := by
    have h := p34_Z_pos 5 6 rfl w5
    omega
  have z7 : p34Z 7 = 6 := by
    have h := p34_Z_pos 6 7 rfl w6
    omega
  have z8 : p34Z 8 = 7 := by
    have h := p34_Z_pos 7 8 rfl w7
    omega
  have z9 : p34Z 9 = 8 := by
    have h := p34_Z_pos 8 9 rfl w8
    omega
  interval_cases p
  · rw [z0] at h2
    omega
  · rw [z1] at h2
    omega
  · rw [w2] at hW
    exact absurd hW (by decide)
  · unfold p34Bd
    rw [z3]
    refine ⟨?_, ?_, by decide⟩
    · push_cast
      linarith
    · push_cast
      linarith
  · unfold p34Bd
    rw [z4]
    refine ⟨?_, ?_, by decide⟩
    · push_cast
      linarith
    · push_cast
      linarith
  · unfold p34Bd
    rw [z5]
    refine ⟨?_, ?_, by decide⟩
    · push_cast
      linarith
    · push_cast
      linarith
  · unfold p34Bd
    rw [z6]
    refine ⟨?_, ?_, by decide⟩
    · push_cast
      linarith
    · push_cast
      linarith
  · unfold p34Bd
    rw [z7]
    refine ⟨?_, ?_, by decide⟩
    · push_cast
      linarith
    · push_cast
      linarith
  · unfold p34Bd
    rw [z8]
    refine ⟨?_, ?_, by decide⟩
    · push_cast
      linarith
    · push_cast
      linarith
  · rw [w9] at hW
    exact absurd hW (by decide)

theorem p34_all (p : ℕ) (hW : W p = 0) (h2 : 2 ≤ p34Z p) : p34Bd p := by
  rcases Nat.lt_or_ge p 10 with h | h
  · exact p34_S_bd p h hW h2
  · have hl := p34_len_ge p
    obtain ⟨m, j, hj, rfl⟩ := p34_loc p p h (by omega)
    exact p34_blk m j hj hW

theorem p34_key (n : ℕ) (hn : 3 ≤ n) :
    (n : ℝ) + 1 ≤ (a n : ℝ) ∧ (a n : ℝ) < (1 + Real.sqrt 5) / 2 * (n : ℝ) ∧
      (1 + Real.sqrt 5) / 2 * (n : ℝ) - 9 ≤ (a n : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p, hp, hW, hZ⟩ := p34_a_spec k
  obtain ⟨c1, c2, c3⟩ := p34_all p hW (by omega)
  rw [hZ] at c1 c2 c3
  have c4 : (k : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast c3
  rw [hp]
  push_cast
  exact ⟨by linarith, by linarith, by linarith⟩

end A289105Corrected

open OMA.S_oeis_a289105 A289105Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a289105.main := by
  constructor
  · have hg : Filter.Tendsto (fun n : ℕ => (1 + Real.sqrt 5) / 2 - 9 / (n : ℝ)) Filter.atTop
        (nhds ((1 + Real.sqrt 5) / 2)) := by
      have h3 := (tendsto_const_nhds (x := (1 + Real.sqrt 5) / 2)).sub
        (tendsto_const_div_atTop_nhds_zero_nat (9 : ℝ))
      rwa [sub_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
      obtain ⟨d1, d2, d3⟩ := p34_key n hn
      have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have e : ((1 + Real.sqrt 5) / 2 - 9 / (n : ℝ)) * (n : ℝ) =
          (1 + Real.sqrt 5) / 2 * (n : ℝ) - 9 := by
        field_simp
      rw [le_div_iff₀ hpos, e]
      exact d3
    · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
      obtain ⟨d1, d2, d3⟩ := p34_key n hn
      have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      rw [div_le_iff₀ hpos]
      linarith
  · intro n hn
    obtain ⟨d1, d2, d3⟩ := p34_key n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [lt_div_iff₀ hpos, div_lt_iff₀ hpos]
    exact ⟨by linarith, d2⟩

