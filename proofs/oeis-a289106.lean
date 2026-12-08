import OMAStatements.S_oeis_a289106

import Mathlib

/-!
# OEIS A289106: a(n)/n -> 1 + phi, and 1 + phi < a(n)/n < 4 for n >= 5

After ten letters the word is a concatenation of six blocks whose sequence X satisfies X = BC mu(X) for a morphism mu;
a contraction invariant gives phi <= a(n) - (1 + phi) n <= 6 + sqrt 5 for n >= 3.
-/

namespace A289106Corrected
open OMA.S_oeis_a289106

def p30mu : ℕ → List ℕ
  | 0 => [4, 1, 3]
  | 1 => [4, 2]
  | 2 => [4, 3]
  | 3 => [5]
  | 4 => [0]
  | _ => [1]

def p30dec : ℕ → List ℕ
  | 0 => [0, 0, 0, 0, 1, 1]
  | 1 => [0, 0, 0, 1]
  | 2 => [0, 0, 1, 1]
  | 3 => [0, 1]
  | 4 => [0, 0, 1]
  | _ => [0, 1, 1]

def p30dp : ℕ → List ℕ
  | 0 => [0, 0, 0, 0, 1]
  | 1 => [0, 0, 0, 1]
  | 2 => [0, 0, 1]
  | 3 => [0, 1]
  | 4 => [1, 0, 0, 1]
  | _ => [1, 0, 1]

def p30so : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | _ => 1

def p30eo : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | _ => 1

def p30ok : ℕ → List ℕ → Prop
  | _, [] => True
  | c, x :: t => p30so x = c ∧ p30ok (p30eo x) t

def p30end : ℕ → List ℕ → ℕ
  | c, [] => c
  | _, x :: t => p30end (p30eo x) t

theorem p30ok_cons (c x : ℕ) (t : List ℕ) :
    p30ok c (x :: t) ↔ p30so x = c ∧ p30ok (p30eo x) t := Iff.rfl

theorem p30_step_F (x : ℕ) (l : List ℕ) (h : p30eo x = 1 → ∃ l', l = 1 :: l') :
    step (p30dp x ++ l) = (p30mu x).flatMap p30dec ++ step l := by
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

theorem p30_dp_so (y : ℕ) (h : p30so y = 1) : ∃ d, p30dp y = 1 :: d := by
  rcases y with _ | _ | _ | _ | _ | y
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem p30_hd (t l : List ℕ) (hok : p30ok 1 t) (hl : p30end 1 t = 1 → ∃ l', l = 1 :: l') :
    ∃ l', t.flatMap p30dp ++ l = 1 :: l' := by
  cases t with
  | nil => exact hl rfl
  | cons y t' =>
    obtain ⟨hy, _⟩ := (p30ok_cons 1 y t').mp hok
    obtain ⟨d, hd⟩ := p30_dp_so y hy
    refine ⟨d ++ (t'.flatMap p30dp ++ l), ?_⟩
    simp only [List.flatMap_cons, hd, List.cons_append, List.append_assoc]

theorem p30_step_list (Y : List ℕ) : ∀ (c : ℕ) (l : List ℕ), p30ok c Y →
    (p30end c Y = 1 → ∃ l', l = 1 :: l') →
    step (Y.flatMap p30dp ++ l) = (Y.flatMap p30mu).flatMap p30dec ++ step l := by
  induction Y with
  | nil =>
    intro c l _ _
    rfl
  | cons x t ih =>
    intro c l hok hl
    obtain ⟨hx, ht⟩ := (p30ok_cons c x t).mp hok
    have hl2 : p30end (p30eo x) t = 1 → ∃ l', l = 1 :: l' := hl
    have h1 : p30eo x = 1 → ∃ l', t.flatMap p30dp ++ l = 1 :: l' := by
      intro he
      rw [he] at ht hl2
      exact p30_hd t l ht hl2
    rw [List.flatMap_cons, List.append_assoc, p30_step_F x _ h1, ih (p30eo x) l ht hl2,
      List.flatMap_cons, List.flatMap_append, List.append_assoc]

theorem p30_dec_dp1 (x : ℕ) :
    List.replicate (p30so x) 1 ++ p30dec x = p30dp x ++ List.replicate (p30eo x) 1 := by
  rcases x with _ | _ | _ | _ | _ | x <;> rfl

theorem p30_dec_dp (Y : List ℕ) : ∀ (c : ℕ) (r : List ℕ), p30ok c Y →
    List.replicate c 1 ++ (Y.flatMap p30dec ++ r) =
      Y.flatMap p30dp ++ (List.replicate (p30end c Y) 1 ++ r) := by
  induction Y with
  | nil =>
    intro c r _
    rfl
  | cons x t ih =>
    intro c r hok
    obtain ⟨hx, ht⟩ := (p30ok_cons c x t).mp hok
    subst hx
    have h1 := ih (p30eo x) r ht
    show List.replicate (p30so x) 1 ++ ((x :: t).flatMap p30dec ++ r) =
      (x :: t).flatMap p30dp ++ (List.replicate (p30end (p30eo x) t) 1 ++ r)
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc,
      ← List.append_assoc (List.replicate (p30so x) 1), p30_dec_dp1, List.append_assoc, h1]

theorem p30_ok_append (Y1 : List ℕ) : ∀ (c : ℕ) (Y2 : List ℕ), p30ok c Y1 →
    p30ok (p30end c Y1) Y2 →
    p30ok c (Y1 ++ Y2) ∧ p30end c (Y1 ++ Y2) = p30end (p30end c Y1) Y2 := by
  induction Y1 with
  | nil =>
    intro c Y2 _ h2
    exact ⟨h2, rfl⟩
  | cons x t ih =>
    intro c Y2 h1 h2
    obtain ⟨hx, ht⟩ := (p30ok_cons c x t).mp h1
    obtain ⟨i1, i2⟩ := ih (p30eo x) Y2 ht h2
    exact ⟨(p30ok_cons c x (t ++ Y2)).mpr ⟨hx, i1⟩, i2⟩

theorem p30_mu_ok1 (x : ℕ) : p30ok (1 - p30so x) (p30mu x) ∧
    p30end (1 - p30so x) (p30mu x) = 1 - p30eo x := by
  rcases x with _ | _ | _ | _ | _ | x
  · exact ⟨⟨rfl, rfl, rfl, True.intro⟩, rfl⟩
  · exact ⟨⟨rfl, rfl, True.intro⟩, rfl⟩
  · exact ⟨⟨rfl, rfl, True.intro⟩, rfl⟩
  · exact ⟨⟨rfl, True.intro⟩, rfl⟩
  · exact ⟨⟨rfl, True.intro⟩, rfl⟩
  · exact ⟨⟨rfl, True.intro⟩, rfl⟩

theorem p30_mu_ok (Y : List ℕ) : ∀ c, p30ok c Y →
    p30ok (1 - c) (Y.flatMap p30mu) ∧
      p30end (1 - c) (Y.flatMap p30mu) = 1 - p30end c Y := by
  induction Y with
  | nil =>
    intro c _
    exact ⟨True.intro, rfl⟩
  | cons x t ih =>
    intro c h
    obtain ⟨hx, ht⟩ := (p30ok_cons c x t).mp h
    subst hx
    obtain ⟨m1, m2⟩ := p30_mu_ok1 x
    obtain ⟨i1, i2⟩ := ih (p30eo x) ht
    rw [← m2] at i1 i2
    obtain ⟨a1, a2⟩ := p30_ok_append (p30mu x) (1 - p30so x) (t.flatMap p30mu) m1 i1
    rw [List.flatMap_cons]
    exact ⟨a1, a2.trans i2⟩

def p30Y : ℕ → List ℕ
  | 0 => []
  | k + 1 => 1 :: 2 :: (p30Y k).flatMap p30mu

theorem p30_Y_ok (k : ℕ) : p30ok 0 (p30Y k) := by
  induction k with
  | zero => exact True.intro
  | succ k ih =>
    have h := (p30_mu_ok (p30Y k) 0 ih).1
    exact (p30ok_cons 0 1 _).mpr ⟨rfl, (p30ok_cons _ 2 _).mpr ⟨rfl, h⟩⟩

def p30S : List ℕ := [0, 0, 1, 0, 0, 0, 0, 0, 0, 1]

theorem p30_step_S (l : List ℕ) :
    step (p30S ++ l) = p30S ++ (p30dec 1 ++ (p30dec 2 ++ step l)) := rfl

theorem p30_iter (k : ℕ) : ∃ t, iter (k + 4) = p30S ++ ((p30Y (k + 1)).flatMap p30dp ++ t) ∧
    (p30end 0 (p30Y (k + 1)) = 1 → ∃ l', t = 1 :: l') := by
  induction k with
  | zero => exact ⟨[1, 0, 0, 1, 0], rfl, fun _ => ⟨_, rfl⟩⟩
  | succ k ih =>
    obtain ⟨t, ht, hc⟩ := ih
    have hok := p30_Y_ok (k + 1)
    have hok2 := p30_Y_ok (k + 1 + 1)
    refine ⟨List.replicate (p30end 0 (p30Y (k + 1 + 1))) 1 ++ step t, ?_, ?_⟩
    · have e1 : iter (k + 1 + 4) = step (iter (k + 4)) := rfl
      have e2 := p30_dec_dp (p30Y (k + 1 + 1)) 0 (step t) hok2
      have eY : p30Y (k + 1 + 1) = 1 :: 2 :: (p30Y (k + 1)).flatMap p30mu := rfl
      rw [e1, ht, p30_step_S, p30_step_list _ 0 t hok hc, ← e2, eY, List.flatMap_cons,
        List.flatMap_cons]
      simp only [List.replicate_zero, List.nil_append, List.append_assoc]
    · intro h
      rw [h]
      exact ⟨_, rfl⟩

theorem p30_mu_len (x : ℕ) : 1 ≤ (p30mu x).length := by
  rcases x with _ | _ | _ | _ | _ | x
  · exact (by decide : 1 ≤ 3)
  · exact (by decide : 1 ≤ 2)
  · exact (by decide : 1 ≤ 2)
  · exact (by decide : 1 ≤ 1)
  · exact (by decide : 1 ≤ 1)
  · exact (by decide : 1 ≤ 1)

theorem p30_dp_len (x : ℕ) : 1 ≤ (p30dp x).length := by
  rcases x with _ | _ | _ | _ | _ | x
  · exact (by decide : 1 ≤ 5)
  · exact (by decide : 1 ≤ 4)
  · exact (by decide : 1 ≤ 3)
  · exact (by decide : 1 ≤ 2)
  · exact (by decide : 1 ≤ 4)
  · exact (by decide : 1 ≤ 3)

theorem p30_flatMap_len (f : ℕ → List ℕ) (hf : ∀ x, 1 ≤ (f x).length) (l : List ℕ) :
    l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x t ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := hf x
    omega

theorem p30_flatMap_prefix (f : ℕ → List ℕ) {l1 l2 : List ℕ} (h : l1 <+: l2) :
    l1.flatMap f <+: l2.flatMap f := by
  obtain ⟨t, rfl⟩ := h
  rw [List.flatMap_append]
  exact List.prefix_append _ _

theorem p30_Y_len (k : ℕ) : k ≤ (p30Y k).length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h := p30_flatMap_len p30mu p30_mu_len (p30Y k)
    show k + 1 ≤ (1 :: 2 :: (p30Y k).flatMap p30mu).length
    rw [List.length_cons, List.length_cons]
    omega

theorem p30_Y_prefix (k : ℕ) : p30Y k <+: p30Y (k + 1) := by
  induction k with
  | zero => exact List.nil_prefix
  | succ k ih =>
    obtain ⟨t, ht⟩ := p30_flatMap_prefix p30mu ih
    refine ⟨t, ?_⟩
    show 1 :: 2 :: ((p30Y k).flatMap p30mu ++ t) = 1 :: 2 :: (p30Y (k + 1)).flatMap p30mu
    rw [ht]

theorem p30_Y_prefix_add (k d : ℕ) : p30Y k <+: p30Y (k + d) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (p30_Y_prefix (k + d))

def p30L (k : ℕ) : List ℕ := p30S ++ (p30Y k).flatMap p30dp

theorem p30_L_prefix_add (k d : ℕ) : p30L k <+: p30L (k + d) := by
  obtain ⟨t, ht⟩ := p30_flatMap_prefix p30dp (p30_Y_prefix_add k d)
  refine ⟨t, ?_⟩
  unfold p30L
  rw [List.append_assoc, ht]

theorem p30_getD_prefix (i : ℕ) (l1 l2 : List ℕ) (hp : l1 <+: l2) (hi : i < l1.length) :
    l1.getD i 0 = l2.getD i 0 := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.getD_append _ _ _ _ hi]

theorem p30_S_len : p30S.length = 10 := rfl

theorem p30_W_eq (i k : ℕ) (h : i < (p30L k).length) : W i = (p30L k).getD i 0 := by
  rcases Nat.lt_or_ge i 3 with h3 | h3
  · have hk : (p30L k).getD i 0 = p30S.getD i 0 := by
      unfold p30L
      rw [List.getD_append _ _ _ _ (by rw [p30_S_len]; omega)]
    rw [hk]
    interval_cases i
    · rfl
    · rfl
    · rfl
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
    obtain ⟨t, ht, _⟩ := p30_iter j
    have hlen : j + 3 < (p30L (j + 1)).length := by
      have h1 := p30_Y_len (j + 1)
      have h2 := p30_flatMap_len p30dp p30_dp_len (p30Y (j + 1))
      unfold p30L
      rw [List.length_append, p30_S_len]
      omega
    have hW : W (j + 3) = (p30L (j + 1)).getD (j + 3) 0 := by
      have e : iter (j + 3 + 1) = p30L (j + 1) ++ t := by
        unfold p30L
        rw [List.append_assoc]
        exact ht
      show (iter (j + 3 + 1)).getD (j + 3) 0 = _
      rw [e, List.getD_append _ _ _ _ hlen]
    rw [hW]
    rcases le_total (j + 1) k with hk | hk
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact p30_getD_prefix _ _ _ (p30_L_prefix_add _ _) hlen
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      rw [hd] at hlen ⊢
      exact (p30_getD_prefix _ _ _ (p30_L_prefix_add _ _) h).symm

def p30X (n : ℕ) : ℕ := (p30Y (n + 1)).getD n 0

theorem p30_X_eq (n k : ℕ) (h : n < (p30Y k).length) : p30X n = (p30Y k).getD n 0 := by
  have h1 : n < (p30Y (n + 1)).length := by
    have h2 := p30_Y_len (n + 1)
    omega
  unfold p30X
  rcases le_total (n + 1) k with hk | hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact p30_getD_prefix n _ _ (p30_Y_prefix_add _ _) h1
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    rw [hd]
    exact (p30_getD_prefix n _ _ (p30_Y_prefix_add _ _) h).symm

def p30pl (f : ℕ → List ℕ) (l : List ℕ) (n : ℕ) : ℕ := ((l.take n).flatMap f).length

theorem p30_pl_succ (f : ℕ → List ℕ) (l : List ℕ) (n : ℕ) (h : n < l.length) :
    p30pl f l (n + 1) = p30pl f l n + (f (l.getD n 0)).length := by
  induction l generalizing n with
  | nil => simp at h
  | cons x t ih =>
    cases n with
    | zero => simp [p30pl]
    | succ m =>
      have hm : m < t.length := by simpa using h
      have h2 := ih m hm
      simp only [p30pl, List.take_succ_cons, List.flatMap_cons, List.length_append,
        List.getD_cons_succ] at h2 ⊢
      omega

theorem p30_get_flatMap (f : ℕ → List ℕ) (l : List ℕ) (n j : ℕ) (h : n < l.length)
    (hj : j < (f (l.getD n 0)).length) :
    (l.flatMap f).getD (p30pl f l n + j) 0 = (f (l.getD n 0)).getD j 0 := by
  induction l generalizing n with
  | nil => simp at h
  | cons x t ih =>
    cases n with
    | zero =>
      simp only [p30pl, List.take_zero, List.flatMap_nil, List.length_nil, zero_add,
        List.flatMap_cons, List.getD_cons_zero] at hj ⊢
      rw [List.getD_append _ _ _ _ hj]
    | succ m =>
      have hm : m < t.length := by simpa using h
      have hj2 : j < (f (t.getD m 0)).length := by simpa using hj
      have h2 := ih m hm hj2
      simp only [p30pl, List.take_succ_cons, List.flatMap_cons, List.length_append,
        List.getD_cons_succ] at h2 ⊢
      rw [add_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
      exact h2

theorem p30_pl_le (f : ℕ → List ℕ) (l : List ℕ) (n : ℕ) :
    p30pl f l n ≤ (l.flatMap f).length := by
  unfold p30pl
  exact (p30_flatMap_prefix f (List.take_prefix n l)).length_le

def p30N : ℕ → ℕ
  | 0 => 2
  | n + 1 => p30N n + (p30mu (p30X n)).length

def p30len : ℕ → ℕ
  | 0 => 0
  | m + 1 => p30len m + (p30dp (p30X m)).length

theorem p30_pl_N (n k : ℕ) (h : n ≤ (p30Y k).length) :
    p30pl p30mu (p30Y k) n + 2 = p30N n := by
  induction n with
  | zero => simp [p30pl, p30N]
  | succ n ih =>
    have hn : n < (p30Y k).length := h
    have h2 := ih (le_of_lt hn)
    rw [p30_pl_succ _ _ _ hn, ← p30_X_eq n k hn]
    show _ = p30N n + (p30mu (p30X n)).length
    omega

theorem p30_pl_len (m k : ℕ) (h : m ≤ (p30Y k).length) :
    p30pl p30dp (p30Y k) m = p30len m := by
  induction m with
  | zero => simp [p30pl, p30len]
  | succ m ih =>
    have hm : m < (p30Y k).length := h
    have h2 := ih (le_of_lt hm)
    rw [p30_pl_succ _ _ _ hm, ← p30_X_eq m k hm]
    show _ = p30len m + (p30dp (p30X m)).length
    omega

theorem p30_X_struct (n j : ℕ) (hj : j < (p30mu (p30X n)).length) :
    p30X (p30N n + j) = (p30mu (p30X n)).getD j 0 := by
  have hn : n < (p30Y (n + 1)).length := by
    have h2 := p30_Y_len (n + 1)
    omega
  have hX := p30_X_eq n (n + 1) hn
  have e1 := p30_pl_N n (n + 1) (le_of_lt hn)
  have e2 := p30_pl_succ p30mu (p30Y (n + 1)) n hn
  have e3 := p30_pl_le p30mu (p30Y (n + 1)) (n + 1)
  rw [← hX] at e2
  have eY : p30Y (n + 1 + 1) = 1 :: 2 :: (p30Y (n + 1)).flatMap p30mu := rfl
  have hlt : p30N n + j < (p30Y (n + 1 + 1)).length := by
    rw [eY, List.length_cons, List.length_cons]
    omega
  have e4 : p30N n + j = (p30pl p30mu (p30Y (n + 1)) n + j) + 1 + 1 := by omega
  rw [p30_X_eq _ (n + 1 + 1) hlt, eY, e4, List.getD_cons_succ, List.getD_cons_succ, hX]
  exact p30_get_flatMap _ _ _ _ hn (by rw [← hX]; exact hj)

theorem p30_W_blk (m j : ℕ) (hj : j < (p30dp (p30X m)).length) :
    W (10 + p30len m + j) = (p30dp (p30X m)).getD j 0 := by
  have hm : m < (p30Y (m + 1)).length := by
    have h2 := p30_Y_len (m + 1)
    omega
  have hX := p30_X_eq m (m + 1) hm
  have e1 := p30_pl_len m (m + 1) (le_of_lt hm)
  have e2 := p30_pl_succ p30dp (p30Y (m + 1)) m hm
  have e3 := p30_pl_le p30dp (p30Y (m + 1)) (m + 1)
  rw [← hX] at e2
  have hlt : 10 + p30len m + j < (p30L (m + 1)).length := by
    unfold p30L
    rw [List.length_append, p30_S_len]
    omega
  have e4 : 10 + p30len m + j - 10 = p30pl p30dp (p30Y (m + 1)) m + j := by omega
  rw [p30_W_eq _ (m + 1) hlt]
  unfold p30L
  rw [List.getD_append_right _ _ _ _ (by rw [p30_S_len]; omega), p30_S_len, e4, hX]
  exact p30_get_flatMap _ _ _ _ hm (by rw [← hX]; exact hj)

theorem p30_W_S (i : ℕ) (h : i < 10) : W i = p30S.getD i 0 := by
  have e : (p30L 1).length = 17 := rfl
  rw [p30_W_eq i 1 (by rw [e]; omega)]
  unfold p30L
  rw [List.getD_append _ _ _ _ (by rw [p30_S_len]; exact h)]

def p30sum (w : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => p30sum w m + w (p30X m)

theorem p30_sum_1 (w : ℕ → ℤ) (q : ℕ) : p30sum w (q + 1) = p30sum w q + w (p30X q) := rfl

theorem p30_sum_2 (w : ℕ → ℤ) (q : ℕ) :
    p30sum w (q + 2) = p30sum w q + w (p30X q) + w (p30X (q + 1)) := rfl

theorem p30_sum_add (w : ℕ → ℤ) (l : List ℕ) : ∀ q : ℕ,
    (∀ j, j < l.length → p30X (q + j) = l.getD j 0) →
    p30sum w (q + l.length) = p30sum w q + (l.map w).sum := by
  induction l with
  | nil =>
    intro q _
    simp
  | cons x t ih =>
    intro q h
    have h0 : p30X q = x := h 0 (Nat.succ_pos _)
    have ht : ∀ j, j < t.length → p30X (q + 1 + j) = t.getD j 0 := by
      intro j hj
      have h2 := h (j + 1) (Nat.succ_lt_succ hj)
      rw [List.getD_cons_succ] at h2
      rw [← h2]
      congr 1
      omega
    have e : q + (x :: t).length = q + 1 + t.length := by
      rw [List.length_cons]
      omega
    rw [e, ih (q + 1) ht, List.map_cons, List.sum_cons, p30_sum_1, h0]
    ring

theorem p30_X0 : p30X 0 = 1 := rfl

theorem p30_X1 : p30X 1 = 2 := rfl

theorem p30_sum_N (w w' : ℕ → ℤ) (hw : ∀ x, ((p30mu x).map w).sum = w' x) (n : ℕ) :
    p30sum w (p30N n) = w 1 + w 2 + p30sum w' n := by
  induction n with
  | zero =>
    show p30sum w 2 = w 1 + w 2 + 0
    rw [p30_sum_2, p30_X0, p30_X1]
    show 0 + w 1 + w 2 = w 1 + w 2 + 0
    ring
  | succ n ih =>
    have e : p30N (n + 1) = p30N n + (p30mu (p30X n)).length := rfl
    rw [e, p30_sum_add w _ _ (fun j hj => p30_X_struct n j hj), ih, hw, p30_sum_1]
    ring

def p30h1 : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | 2 => 2
  | 3 => 1
  | 4 => -1
  | _ => 0

def p30h2 : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => 0
  | 3 => 0
  | 4 => 2
  | _ => 1

def p30r : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | 3 => 1
  | 4 => -2
  | _ => 0

def p30q : ℕ → ℤ
  | 0 => -1
  | 1 => 0
  | 2 => -1
  | 3 => 0
  | 4 => 1
  | _ => 0

theorem p30_sum_addw (w1 w2 : ℕ → ℤ) (n : ℕ) :
    p30sum (fun x => w1 x + w2 x) n = p30sum w1 n + p30sum w2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [p30_sum_1, p30_sum_1, p30_sum_1, ih]
    ring

theorem p30_sum_negw (w1 : ℕ → ℤ) (n : ℕ) :
    p30sum (fun x => -w1 x) n = -p30sum w1 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [p30_sum_1, p30_sum_1, ih]
    ring

theorem p30_H1_N (n : ℕ) : p30sum p30h1 (p30N n) = 3 + p30sum p30h2 n := by
  rw [p30_sum_N p30h1 p30h2 (by intro x; rcases x with _ | _ | _ | _ | _ | x <;> rfl)]
  rfl

theorem p30_H2_N (n : ℕ) :
    p30sum p30h2 (p30N n) = 1 + (p30sum p30h1 n + p30sum p30h2 n) := by
  rw [p30_sum_N p30h2 (fun x => p30h1 x + p30h2 x)
    (by intro x; rcases x with _ | _ | _ | _ | _ | x <;> rfl), p30_sum_addw]
  rfl

theorem p30_R_N (n : ℕ) : p30sum p30r (p30N n) = 2 + p30sum p30q n := by
  rw [p30_sum_N p30r p30q (by intro x; rcases x with _ | _ | _ | _ | _ | x <;> rfl)]
  rfl

theorem p30_Q_N (n : ℕ) : p30sum p30q (p30N n) = -1 + -p30sum p30q n := by
  rw [p30_sum_N p30q (fun x => -p30q x)
    (by intro x; rcases x with _ | _ | _ | _ | _ | x <;> rfl), p30_sum_negw]
  rfl

def p30C (q : ℕ) : ℕ := Nat.count (fun i => W i = 1) q

def p30c1 : List ℕ → ℕ
  | [] => 0
  | x :: t => (if x = 1 then 1 else 0) + p30c1 t

theorem p30_C_succ (q : ℕ) : p30C (q + 1) = p30C q + if W q = 1 then 1 else 0 := by
  unfold p30C
  rw [Nat.count_succ]

theorem p30_C_add (l : List ℕ) : ∀ q : ℕ, (∀ j, j < l.length → W (q + j) = l.getD j 0) →
    p30C (q + l.length) = p30C q + p30c1 l := by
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
    rw [e, ih (q + 1) ht, p30_C_succ, h0]
    exact Nat.add_assoc _ _ _

def p30one : ℕ → ℕ
  | 0 => 0
  | m + 1 => p30one m + p30c1 (p30dp (p30X m))

theorem p30_C_blk (m : ℕ) : p30C (10 + p30len m) = 2 + p30one m := by
  induction m with
  | zero =>
    have h := p30_C_add p30S 0 (by
      intro j hj
      rw [Nat.zero_add]
      exact p30_W_S j hj)
    have c0 : p30C 0 = 0 := Nat.count_zero _
    rw [c0] at h
    exact h
  | succ m ih =>
    have h := p30_C_add (p30dp (p30X m)) (10 + p30len m) (fun j hj => p30_W_blk m j hj)
    rw [ih] at h
    show p30C (10 + (p30len m + (p30dp (p30X m)).length)) =
      2 + (p30one m + p30c1 (p30dp (p30X m)))
    rw [← Nat.add_assoc, h, Nat.add_assoc]

theorem p30_a_of (p : ℕ) (h : W p = 1) : a (p30C p + 1) = p + 1 := by
  unfold a p30C
  rw [Nat.add_sub_cancel, Nat.nth_count (p := fun i => W i = 1) h]

theorem p30_dp_last (x : ℕ) : ∃ L, (p30dp x).length = L + 1 ∧ (p30dp x).getD L 0 = 1 := by
  rcases x with _ | _ | _ | _ | _ | x
  · exact ⟨4, rfl, rfl⟩
  · exact ⟨3, rfl, rfl⟩
  · exact ⟨2, rfl, rfl⟩
  · exact ⟨1, rfl, rfl⟩
  · exact ⟨3, rfl, rfl⟩
  · exact ⟨2, rfl, rfl⟩

theorem p30_a_last (m : ℕ) : a (2 + p30one (m + 1)) = 10 + p30len (m + 1) := by
  obtain ⟨L, hL, h1⟩ := p30_dp_last (p30X m)
  have hW := p30_W_blk m L (by omega)
  rw [h1] at hW
  have hC := p30_C_blk (m + 1)
  have e : 10 + p30len (m + 1) = (10 + p30len m + L) + 1 := by
    show 10 + (p30len m + (p30dp (p30X m)).length) = _
    omega
  rw [e, p30_C_succ, if_pos hW] at hC
  have ha := p30_a_of _ hW
  rw [e, ← ha, hC]

theorem p30_a_first (m : ℕ) (h : p30so (p30X m) = 1) :
    a (3 + p30one m) = 11 + p30len m := by
  obtain ⟨d, hd⟩ := p30_dp_so _ h
  have hW := p30_W_blk m 0 (by rw [hd]; exact Nat.succ_pos _)
  rw [hd] at hW
  have hW1 : W (10 + p30len m) = 1 := hW
  have ha := p30_a_of _ hW1
  rw [p30_C_blk] at ha
  have e1 : 3 + p30one m = 2 + p30one m + 1 := by omega
  rw [e1, ha]
  omega

theorem p30_c1_dp (x : ℕ) : p30c1 (p30dp x) = 1 + p30so x := by
  rcases x with _ | _ | _ | _ | _ | x <;> rfl

theorem p30_so_01 (x : ℕ) : p30so x = 0 ∨ p30so x = 1 := by
  rcases x with _ | _ | _ | _ | _ | x
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl

theorem p30_surj (n : ℕ) (hn : 3 ≤ n) :
    ∃ m, n = 2 + p30one (m + 1) ∨ (p30so (p30X m) = 1 ∧ n = 3 + p30one m) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, Or.inl rfl⟩
  | succ n hn ih =>
    obtain ⟨m, h | ⟨hs, h⟩⟩ := ih
    · rcases p30_so_01 (p30X (m + 1)) with h0 | h1
      · refine ⟨m + 1, Or.inl ?_⟩
        show n + 1 = 2 + (p30one (m + 1) + p30c1 (p30dp (p30X (m + 1))))
        rw [p30_c1_dp, h0]
        omega
      · exact ⟨m + 1, Or.inr ⟨h1, by omega⟩⟩
    · refine ⟨m, Or.inl ?_⟩
      show n + 1 = 2 + (p30one m + p30c1 (p30dp (p30X m)))
      rw [p30_c1_dp, hs]
      omega

theorem p30_len_w (x : ℕ) :
    ((p30dp x).length : ℤ) = p30h1 x + 3 * p30h2 x + p30r x + p30q x := by
  rcases x with _ | _ | _ | _ | _ | x <;> rfl

theorem p30_one_w (x : ℕ) :
    (p30c1 (p30dp x) : ℤ) = -p30h1 x + 2 * p30h2 x + 2 * p30r x + p30q x := by
  rcases x with _ | _ | _ | _ | _ | x <;> rfl

theorem p30_len_sum (m : ℕ) : (p30len m : ℤ) =
    p30sum p30h1 m + 3 * p30sum p30h2 m + p30sum p30r m + p30sum p30q m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show ((p30len m + (p30dp (p30X m)).length : ℕ) : ℤ) = _
    rw [Nat.cast_add, ih, p30_len_w, p30_sum_1, p30_sum_1, p30_sum_1, p30_sum_1]
    ring

theorem p30_one_sum (m : ℕ) : (p30one m : ℤ) =
    -p30sum p30h1 m + 2 * p30sum p30h2 m + 2 * p30sum p30r m + p30sum p30q m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show ((p30one m + p30c1 (p30dp (p30X m)) : ℕ) : ℤ) = _
    rw [Nat.cast_add, ih, p30_one_w, p30_sum_1, p30_sum_1, p30_sum_1, p30_sum_1]
    ring

theorem p30_s_sq : Real.sqrt 5 * Real.sqrt 5 = 5 :=
  Real.mul_self_sqrt (by norm_num)

theorem p30_s_ge : 2236 / 1000 ≤ Real.sqrt 5 := by
  by_contra h
  have h2 : Real.sqrt 5 ≤ 2236 / 1000 := (not_le.mp h).le
  linarith [p30_s_sq, mul_nonneg (Real.sqrt_nonneg 5) (sub_nonneg.mpr h2)]

theorem p30_s_le : Real.sqrt 5 ≤ 2237 / 1000 := by
  nlinarith [Real.sqrt_nonneg 5, p30_s_sq, mul_self_nonneg (Real.sqrt 5 - 2237 / 1000)]

def p30J (s : ℝ) (x : ℕ) (r q : ℤ) (h : ℝ) : Prop :=
  match x with
  | 0 => r = 1 ∧ q = 0 ∧ (s - 1) / 2 ≤ h ∧ h ≤ 2 * s - 3
  | 1 => (r = 0 ∧ q = 0 ∧ s - 3 ≤ h ∧ h ≤ 0) ∨
      (r = 1 ∧ q = 0 ∧ 3 - s ≤ h ∧ h ≤ (5 * s - 9) / 2)
  | 2 => r = 0 ∧ q = 0 ∧ 2 * s - 5 ≤ h ∧ h ≤ (s - 1) / 2
  | 3 => r = 0 ∧ q = 0 ∧ (s - 3) / 2 ≤ h ∧ h ≤ 2 * s - 4
  | 4 => r = 2 ∧ q = -1 ∧ 2 * s - 3 ≤ h ∧ h ≤ (3 * s - 1) / 2
  | _ => r = 2 ∧ q = -1 ∧ (5 * s - 7) / 2 ≤ h ∧ h ≤ (3 + s) / 2

def p30Inv (m : ℕ) : Prop :=
  p30J (Real.sqrt 5) (p30X m) (p30sum p30r m) (p30sum p30q m)
    ((p30sum p30h1 m : ℝ) + (1 - Real.sqrt 5) / 2 * (p30sum p30h2 m : ℝ))

theorem p30_inv0 : p30Inv 0 := by
  have h1 := p30_s_ge
  have h2 := p30_s_le
  have e1 : p30sum p30h1 0 = 0 := rfl
  have e2 : p30sum p30h2 0 = 0 := rfl
  unfold p30Inv
  rw [p30_X0, e1, e2]
  refine Or.inl ⟨rfl, rfl, ?_, ?_⟩
  · push_cast
    linarith
  · push_cast
    linarith

theorem p30_inv1 : p30Inv 1 := by
  have h1 := p30_s_ge
  have h2 := p30_s_le
  have e1 : p30sum p30h1 1 = 1 := rfl
  have e2 : p30sum p30h2 1 = 1 := rfl
  unfold p30Inv
  rw [p30_X1, e1, e2]
  show _ ∧ _ ∧ _ ∧ _
  refine ⟨rfl, rfl, ?_, ?_⟩
  · push_cast
    linarith
  · push_cast
    linarith

theorem p30_T_0_0_0 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s)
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

theorem p30_T_0_0_1 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s)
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

theorem p30_T_0_0_2 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s)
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

theorem p30_T_1_0_0 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s) (h2 : s ≤ 2237 / 1000)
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

theorem p30_T_1_1_0 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s)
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

theorem p30_T_1_0_1 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s) (h2 : s ≤ 2237 / 1000)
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

theorem p30_T_1_1_1 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s)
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

theorem p30_T_2_0_0 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s) (h2 : s ≤ 2237 / 1000)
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

theorem p30_T_2_0_1 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s) (h2 : s ≤ 2237 / 1000)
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

theorem p30_T_3_0_0 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s)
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

theorem p30_T_4_0_0 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s)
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

theorem p30_T_5_0_0 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s)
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

theorem p30_G_0_0 (n : ℕ) (hx : p30X n = 0) (hI : p30Inv n) :
    p30Inv (p30N n) := by
  have s0 : p30X (p30N n) = 4 := by
    have h := p30_X_struct n 0 (by rw [hx]; exact (by decide : 0 < 3))
    rw [hx] at h
    exact h
  have er : p30sum p30r (p30N n) = 2 + p30sum p30q n := p30_R_N n
  have eq : p30sum p30q (p30N n) = -1 + -p30sum p30q n := p30_Q_N n
  have ea : p30sum p30h1 (p30N n) = 3 + p30sum p30h2 n := p30_H1_N n
  have eb : p30sum p30h2 (p30N n) = 1 + (p30sum p30h1 n + p30sum p30h2 n) := p30_H2_N n
  unfold p30Inv at hI ⊢
  rw [hx] at hI
  rw [s0]
  exact p30_T_0_0_0 _ p30_s_sq p30_s_ge _ _ _ _ _ _ _ _ er eq ea eb hI

theorem p30_G_0_1 (n : ℕ) (hx : p30X n = 0) (hI : p30Inv n) :
    p30Inv (p30N n + 1) := by
  have s0 : p30X (p30N n) = 4 := by
    have h := p30_X_struct n 0 (by rw [hx]; exact (by decide : 0 < 3))
    rw [hx] at h
    exact h
  have s1 : p30X (p30N n + 1) = 1 := by
    have h := p30_X_struct n 1 (by rw [hx]; exact (by decide : 1 < 3))
    rw [hx] at h
    exact h
  have er : p30sum p30r (p30N n + 1) = 2 + p30sum p30q n + (-2) := by
    rw [p30_sum_1, s0, p30_R_N]
    rfl
  have eq : p30sum p30q (p30N n + 1) = -1 + -p30sum p30q n + 1 := by
    rw [p30_sum_1, s0, p30_Q_N]
    rfl
  have ea : p30sum p30h1 (p30N n + 1) = 3 + p30sum p30h2 n + (-1) := by
    rw [p30_sum_1, s0, p30_H1_N]
    rfl
  have eb : p30sum p30h2 (p30N n + 1) = 1 + (p30sum p30h1 n + p30sum p30h2 n) + 2 := by
    rw [p30_sum_1, s0, p30_H2_N]
    rfl
  unfold p30Inv at hI ⊢
  rw [hx] at hI
  rw [s1]
  exact Or.inl (p30_T_0_0_1 _ p30_s_sq p30_s_ge _ _ _ _ _ _ _ _ er eq ea eb hI)

theorem p30_G_0_2 (n : ℕ) (hx : p30X n = 0) (hI : p30Inv n) :
    p30Inv (p30N n + 2) := by
  have s0 : p30X (p30N n) = 4 := by
    have h := p30_X_struct n 0 (by rw [hx]; exact (by decide : 0 < 3))
    rw [hx] at h
    exact h
  have s1 : p30X (p30N n + 1) = 1 := by
    have h := p30_X_struct n 1 (by rw [hx]; exact (by decide : 1 < 3))
    rw [hx] at h
    exact h
  have s2 : p30X (p30N n + 2) = 3 := by
    have h := p30_X_struct n 2 (by rw [hx]; exact (by decide : 2 < 3))
    rw [hx] at h
    exact h
  have er : p30sum p30r (p30N n + 2) = 2 + p30sum p30q n + (-2) + 0 := by
    rw [p30_sum_2, s0, s1, p30_R_N]
    rfl
  have eq : p30sum p30q (p30N n + 2) = -1 + -p30sum p30q n + 1 + 0 := by
    rw [p30_sum_2, s0, s1, p30_Q_N]
    rfl
  have ea : p30sum p30h1 (p30N n + 2) = 3 + p30sum p30h2 n + (-1) + 1 := by
    rw [p30_sum_2, s0, s1, p30_H1_N]
    rfl
  have eb : p30sum p30h2 (p30N n + 2) = 1 + (p30sum p30h1 n + p30sum p30h2 n) + 2 + 1 := by
    rw [p30_sum_2, s0, s1, p30_H2_N]
    rfl
  unfold p30Inv at hI ⊢
  rw [hx] at hI
  rw [s2]
  exact p30_T_0_0_2 _ p30_s_sq p30_s_ge _ _ _ _ _ _ _ _ er eq ea eb hI

theorem p30_G_1_0 (n : ℕ) (hx : p30X n = 1) (hI : p30Inv n) :
    p30Inv (p30N n) := by
  have s0 : p30X (p30N n) = 4 := by
    have h := p30_X_struct n 0 (by rw [hx]; exact (by decide : 0 < 2))
    rw [hx] at h
    exact h
  have er : p30sum p30r (p30N n) = 2 + p30sum p30q n := p30_R_N n
  have eq : p30sum p30q (p30N n) = -1 + -p30sum p30q n := p30_Q_N n
  have ea : p30sum p30h1 (p30N n) = 3 + p30sum p30h2 n := p30_H1_N n
  have eb : p30sum p30h2 (p30N n) = 1 + (p30sum p30h1 n + p30sum p30h2 n) := p30_H2_N n
  unfold p30Inv at hI ⊢
  rw [hx] at hI
  rw [s0]
  have hI2 : (_ ∧ _ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _ ∧ _) := hI
  rcases hI2 with h0 | h0
  · exact p30_T_1_0_0 _ p30_s_sq p30_s_ge p30_s_le _ _ _ _ _ _ _ _ er eq ea eb h0
  · exact p30_T_1_1_0 _ p30_s_sq p30_s_ge _ _ _ _ _ _ _ _ er eq ea eb h0

theorem p30_G_1_1 (n : ℕ) (hx : p30X n = 1) (hI : p30Inv n) :
    p30Inv (p30N n + 1) := by
  have s0 : p30X (p30N n) = 4 := by
    have h := p30_X_struct n 0 (by rw [hx]; exact (by decide : 0 < 2))
    rw [hx] at h
    exact h
  have s1 : p30X (p30N n + 1) = 2 := by
    have h := p30_X_struct n 1 (by rw [hx]; exact (by decide : 1 < 2))
    rw [hx] at h
    exact h
  have er : p30sum p30r (p30N n + 1) = 2 + p30sum p30q n + (-2) := by
    rw [p30_sum_1, s0, p30_R_N]
    rfl
  have eq : p30sum p30q (p30N n + 1) = -1 + -p30sum p30q n + 1 := by
    rw [p30_sum_1, s0, p30_Q_N]
    rfl
  have ea : p30sum p30h1 (p30N n + 1) = 3 + p30sum p30h2 n + (-1) := by
    rw [p30_sum_1, s0, p30_H1_N]
    rfl
  have eb : p30sum p30h2 (p30N n + 1) = 1 + (p30sum p30h1 n + p30sum p30h2 n) + 2 := by
    rw [p30_sum_1, s0, p30_H2_N]
    rfl
  unfold p30Inv at hI ⊢
  rw [hx] at hI
  rw [s1]
  have hI2 : (_ ∧ _ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _ ∧ _) := hI
  rcases hI2 with h0 | h0
  · exact p30_T_1_0_1 _ p30_s_sq p30_s_ge p30_s_le _ _ _ _ _ _ _ _ er eq ea eb h0
  · exact p30_T_1_1_1 _ p30_s_sq p30_s_ge _ _ _ _ _ _ _ _ er eq ea eb h0

theorem p30_G_2_0 (n : ℕ) (hx : p30X n = 2) (hI : p30Inv n) :
    p30Inv (p30N n) := by
  have s0 : p30X (p30N n) = 4 := by
    have h := p30_X_struct n 0 (by rw [hx]; exact (by decide : 0 < 2))
    rw [hx] at h
    exact h
  have er : p30sum p30r (p30N n) = 2 + p30sum p30q n := p30_R_N n
  have eq : p30sum p30q (p30N n) = -1 + -p30sum p30q n := p30_Q_N n
  have ea : p30sum p30h1 (p30N n) = 3 + p30sum p30h2 n := p30_H1_N n
  have eb : p30sum p30h2 (p30N n) = 1 + (p30sum p30h1 n + p30sum p30h2 n) := p30_H2_N n
  unfold p30Inv at hI ⊢
  rw [hx] at hI
  rw [s0]
  exact p30_T_2_0_0 _ p30_s_sq p30_s_ge p30_s_le _ _ _ _ _ _ _ _ er eq ea eb hI

theorem p30_G_2_1 (n : ℕ) (hx : p30X n = 2) (hI : p30Inv n) :
    p30Inv (p30N n + 1) := by
  have s0 : p30X (p30N n) = 4 := by
    have h := p30_X_struct n 0 (by rw [hx]; exact (by decide : 0 < 2))
    rw [hx] at h
    exact h
  have s1 : p30X (p30N n + 1) = 3 := by
    have h := p30_X_struct n 1 (by rw [hx]; exact (by decide : 1 < 2))
    rw [hx] at h
    exact h
  have er : p30sum p30r (p30N n + 1) = 2 + p30sum p30q n + (-2) := by
    rw [p30_sum_1, s0, p30_R_N]
    rfl
  have eq : p30sum p30q (p30N n + 1) = -1 + -p30sum p30q n + 1 := by
    rw [p30_sum_1, s0, p30_Q_N]
    rfl
  have ea : p30sum p30h1 (p30N n + 1) = 3 + p30sum p30h2 n + (-1) := by
    rw [p30_sum_1, s0, p30_H1_N]
    rfl
  have eb : p30sum p30h2 (p30N n + 1) = 1 + (p30sum p30h1 n + p30sum p30h2 n) + 2 := by
    rw [p30_sum_1, s0, p30_H2_N]
    rfl
  unfold p30Inv at hI ⊢
  rw [hx] at hI
  rw [s1]
  exact p30_T_2_0_1 _ p30_s_sq p30_s_ge p30_s_le _ _ _ _ _ _ _ _ er eq ea eb hI

theorem p30_G_3_0 (n : ℕ) (hx : p30X n = 3) (hI : p30Inv n) :
    p30Inv (p30N n) := by
  have s0 : p30X (p30N n) = 5 := by
    have h := p30_X_struct n 0 (by rw [hx]; exact (by decide : 0 < 1))
    rw [hx] at h
    exact h
  have er : p30sum p30r (p30N n) = 2 + p30sum p30q n := p30_R_N n
  have eq : p30sum p30q (p30N n) = -1 + -p30sum p30q n := p30_Q_N n
  have ea : p30sum p30h1 (p30N n) = 3 + p30sum p30h2 n := p30_H1_N n
  have eb : p30sum p30h2 (p30N n) = 1 + (p30sum p30h1 n + p30sum p30h2 n) := p30_H2_N n
  unfold p30Inv at hI ⊢
  rw [hx] at hI
  rw [s0]
  exact p30_T_3_0_0 _ p30_s_sq p30_s_ge _ _ _ _ _ _ _ _ er eq ea eb hI

theorem p30_G_4_0 (n : ℕ) (hx : p30X n = 4) (hI : p30Inv n) :
    p30Inv (p30N n) := by
  have s0 : p30X (p30N n) = 0 := by
    have h := p30_X_struct n 0 (by rw [hx]; exact (by decide : 0 < 1))
    rw [hx] at h
    exact h
  have er : p30sum p30r (p30N n) = 2 + p30sum p30q n := p30_R_N n
  have eq : p30sum p30q (p30N n) = -1 + -p30sum p30q n := p30_Q_N n
  have ea : p30sum p30h1 (p30N n) = 3 + p30sum p30h2 n := p30_H1_N n
  have eb : p30sum p30h2 (p30N n) = 1 + (p30sum p30h1 n + p30sum p30h2 n) := p30_H2_N n
  unfold p30Inv at hI ⊢
  rw [hx] at hI
  rw [s0]
  exact p30_T_4_0_0 _ p30_s_sq p30_s_ge _ _ _ _ _ _ _ _ er eq ea eb hI

theorem p30_G_5_0 (n x : ℕ) (hx : p30X n = x + 5) (hI : p30Inv n) :
    p30Inv (p30N n) := by
  have s0 : p30X (p30N n) = 1 := by
    have h := p30_X_struct n 0 (by rw [hx]; exact (by decide : 0 < 1))
    rw [hx] at h
    exact h
  have er : p30sum p30r (p30N n) = 2 + p30sum p30q n := p30_R_N n
  have eq : p30sum p30q (p30N n) = -1 + -p30sum p30q n := p30_Q_N n
  have ea : p30sum p30h1 (p30N n) = 3 + p30sum p30h2 n := p30_H1_N n
  have eb : p30sum p30h2 (p30N n) = 1 + (p30sum p30h1 n + p30sum p30h2 n) := p30_H2_N n
  unfold p30Inv at hI ⊢
  rw [hx] at hI
  rw [s0]
  exact Or.inr (p30_T_5_0_0 _ p30_s_sq p30_s_ge _ _ _ _ _ _ _ _ er eq ea eb hI)

theorem p30_inv_step (n : ℕ) (hI : p30Inv n) :
    ∀ j, j < (p30mu (p30X n)).length → p30Inv (p30N n + j) := by
  intro j hj
  obtain ⟨x, hx⟩ : ∃ x, p30X n = x := ⟨_, rfl⟩
  rw [hx] at hj
  rcases x with _ | _ | _ | _ | _ | x
  · have hj2 : j < 3 := hj
    interval_cases j
    · exact p30_G_0_0 n hx hI
    · exact p30_G_0_1 n hx hI
    · exact p30_G_0_2 n hx hI
  · have hj2 : j < 2 := hj
    interval_cases j
    · exact p30_G_1_0 n hx hI
    · exact p30_G_1_1 n hx hI
  · have hj2 : j < 2 := hj
    interval_cases j
    · exact p30_G_2_0 n hx hI
    · exact p30_G_2_1 n hx hI
  · have hj2 : j < 1 := hj
    interval_cases j
    · exact p30_G_3_0 n hx hI
  · have hj2 : j < 1 := hj
    interval_cases j
    · exact p30_G_4_0 n hx hI
  · have hj2 : j < 1 := hj
    interval_cases j
    · exact p30_G_5_0 n x hx hI

theorem p30_B_A (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s) (h2 : s ≤ 2237 / 1000)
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

theorem p30_B_B0 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s)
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

theorem p30_B_B1 (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s) (h2 : s ≤ 2237 / 1000)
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

theorem p30_B_C (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s)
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

theorem p30_B_D (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s) (h2 : s ≤ 2237 / 1000)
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

theorem p30_B_E (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s)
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

theorem p30_B_G (s : ℝ) (hs : s * s = 5) (h1 : 2236 / 1000 ≤ s)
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

theorem p30_N_gt (n : ℕ) : n + 2 ≤ p30N n := by
  induction n with
  | zero => exact Nat.le_refl 2
  | succ n ih =>
    have h := p30_mu_len (p30X n)
    show n + 1 + 2 ≤ p30N n + (p30mu (p30X n)).length
    omega

theorem p30_inv_lt (n : ℕ) : ∀ m, m < p30N n → p30Inv m := by
  induction n with
  | zero =>
    intro m hm
    have hm2 : m < 2 := hm
    interval_cases m
    · exact p30_inv0
    · exact p30_inv1
  | succ n ih =>
    intro m hm
    have hg := p30_N_gt n
    have hI := ih n (by omega)
    rcases Nat.lt_or_ge m (p30N n) with h | h
    · exact ih m h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      have e : p30N (n + 1) = p30N n + (p30mu (p30X n)).length := rfl
      exact p30_inv_step n hI j (by omega)

theorem p30_inv (m : ℕ) : p30Inv m := by
  have hg := p30_N_gt m
  exact p30_inv_lt m m (by omega)

theorem p30_bnd (m : ℕ) :
    2 ≤ (10 + (p30len m : ℝ)) - (3 + Real.sqrt 5) / 2 * (2 + (p30one m : ℝ)) ∧
    (10 + (p30len m : ℝ)) - (3 + Real.sqrt 5) / 2 * (2 + (p30one m : ℝ)) ≤ 6 + Real.sqrt 5 ∧
    (p30so (p30X m) = 1 →
      1 + Real.sqrt 5 ≤ (10 + (p30len m : ℝ)) - (3 + Real.sqrt 5) / 2 * (2 + (p30one m : ℝ))) := by
  have hl : (p30len m : ℝ) = (p30sum p30h1 m : ℝ) + 3 * (p30sum p30h2 m : ℝ) +
      (p30sum p30r m : ℝ) + (p30sum p30q m : ℝ) := by
    exact_mod_cast p30_len_sum m
  have ho : (p30one m : ℝ) = -(p30sum p30h1 m : ℝ) + 2 * (p30sum p30h2 m : ℝ) +
      2 * (p30sum p30r m : ℝ) + (p30sum p30q m : ℝ) := by
    exact_mod_cast p30_one_sum m
  have hF : (10 + (p30len m : ℝ)) - (3 + Real.sqrt 5) / 2 * (2 + (p30one m : ℝ)) =
      10 + ((p30sum p30h1 m : ℝ) + 3 * (p30sum p30h2 m : ℝ) + (p30sum p30r m : ℝ) +
        (p30sum p30q m : ℝ)) - (3 + Real.sqrt 5) / 2 * (2 + (-(p30sum p30h1 m : ℝ) +
        2 * (p30sum p30h2 m : ℝ) + 2 * (p30sum p30r m : ℝ) + (p30sum p30q m : ℝ))) := by
    rw [hl, ho]
  have hI := p30_inv m
  unfold p30Inv at hI
  obtain ⟨x, hx⟩ : ∃ x, p30X m = x := ⟨_, rfl⟩
  rw [hx] at hI ⊢
  rcases x with _ | _ | _ | _ | _ | x
  · obtain ⟨b1, b2⟩ := p30_B_A _ p30_s_sq p30_s_ge p30_s_le _ _ _ _ _ hF hI
    exact ⟨b1, b2, fun h => absurd h (by decide)⟩
  · have hI2 : (_ ∧ _ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _ ∧ _) := hI
    rcases hI2 with h0 | h0
    · obtain ⟨b1, b2⟩ := p30_B_B0 _ p30_s_sq p30_s_ge _ _ _ _ _ hF h0
      exact ⟨b1, b2, fun h => absurd h (by decide)⟩
    · obtain ⟨b1, b2⟩ := p30_B_B1 _ p30_s_sq p30_s_ge p30_s_le _ _ _ _ _ hF h0
      exact ⟨b1, b2, fun h => absurd h (by decide)⟩
  · obtain ⟨b1, b2⟩ := p30_B_C _ p30_s_sq p30_s_ge _ _ _ _ _ hF hI
    exact ⟨b1, b2, fun h => absurd h (by decide)⟩
  · obtain ⟨b1, b2⟩ := p30_B_D _ p30_s_sq p30_s_ge p30_s_le _ _ _ _ _ hF hI
    exact ⟨b1, b2, fun h => absurd h (by decide)⟩
  · obtain ⟨b1, b2, b3⟩ := p30_B_E _ p30_s_sq p30_s_ge _ _ _ _ _ hF hI
    exact ⟨b1, b2, fun _ => b3⟩
  · obtain ⟨b1, b2, b3⟩ := p30_B_G _ p30_s_sq p30_s_ge _ _ _ _ _ hF hI
    exact ⟨b1, b2, fun _ => b3⟩

theorem p30_D (n : ℕ) (hn : 3 ≤ n) :
    (3 + Real.sqrt 5) / 2 * (n : ℝ) + (1 + Real.sqrt 5) / 2 ≤ (a n : ℝ) ∧
    (a n : ℝ) ≤ (3 + Real.sqrt 5) / 2 * (n : ℝ) + 6 + Real.sqrt 5 := by
  have h1 := p30_s_ge
  have h2 := p30_s_le
  obtain ⟨m, h | ⟨hs, h⟩⟩ := p30_surj n hn
  · have ha := p30_a_last m
    obtain ⟨b1, b2, _⟩ := p30_bnd (m + 1)
    rw [h, ha]
    push_cast
    constructor <;> linarith
  · have ha := p30_a_first m hs
    obtain ⟨_, b2, b3⟩ := p30_bnd m
    have b4 := b3 hs
    rw [h, ha]
    push_cast
    constructor <;> linarith

end A289106Corrected

open OMA.S_oeis_a289106 A289106Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a289106.main := by
  have h1 := p30_s_ge
  have h2 := p30_s_le
  constructor
  · have hh : Filter.Tendsto (fun n : ℕ => (3 + Real.sqrt 5) / 2 + 9 / (n : ℝ)) Filter.atTop
        (nhds ((3 + Real.sqrt 5) / 2)) := by
      have h3 := (tendsto_const_nhds (x := (3 + Real.sqrt 5) / 2)).add
        (tendsto_const_div_atTop_nhds_zero_nat (9 : ℝ))
      rwa [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
      obtain ⟨d1, d2⟩ := p30_D n hn
      have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      rw [le_div_iff₀ hpos]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
      obtain ⟨d1, d2⟩ := p30_D n hn
      have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have e : ((3 + Real.sqrt 5) / 2 + 9 / (n : ℝ)) * (n : ℝ) =
          (3 + Real.sqrt 5) / 2 * (n : ℝ) + 9 := by
        field_simp
      rw [div_le_iff₀ hpos, e]
      linarith
  · intro n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [lt_div_iff₀ hpos, div_lt_iff₀ hpos]
    rcases Nat.eq_or_lt_of_le hn with h5 | h6
    · subst h5
      have ha : a 5 = 18 := p30_a_first 2 rfl
      rw [ha]
      push_cast
      constructor <;> linarith
    · obtain ⟨d1, d2⟩ := p30_D n (by omega)
      have h6r : (6 : ℝ) ≤ n := by exact_mod_cast h6
      have hm := mul_nonneg (sub_nonneg.mpr h6r) (by linarith : (0 : ℝ) ≤ 5 - Real.sqrt 5)
      constructor
      · linarith
      · linarith

