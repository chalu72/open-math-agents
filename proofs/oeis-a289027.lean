import OMAStatements.S_oeis_a289027

import Mathlib

/-!
# OEIS A289027: a(n)/n -> 2 + sqrt 2, and -1 < 2 + sqrt 2 - a(n)/n < -1 + sqrt 2 for n >= 2

g(u) = sqrt 2 * (zeros of u) - (length of u) is multiplied by 1 - sqrt 2/2 on each pair image; the interval
[2 - 2 sqrt 2, 4 - 2 sqrt 2] is stable, so (2 + sqrt 2) n - 2 <= a(n) <= (2 + sqrt 2) n + 2 sqrt 2.
-/

namespace A289027Corrected
open OMA.S_oeis_a289027

def p39v : List ℕ → Prop
  | [] => True
  | [x] => x ≤ 1
  | x :: y :: l => x + y ≤ 1 ∧ p39v (y :: l)

def p39e : List ℕ → Prop
  | [] => True
  | [_] => False
  | x :: y :: l => x + y ≤ 1 ∧ p39e l

def p39ev : List ℕ → List ℕ
  | x :: y :: l => x :: y :: p39ev l
  | _ => []

theorem p39_ind (P : List ℕ → Prop) (h0 : P []) (h1 : ∀ x, P [x])
    (h2 : ∀ x y l, P l → P (x :: y :: l)) : ∀ l, P l := by
  have h : ∀ l, P l ∧ ∀ x, P (x :: l) := by
    intro l
    induction l with
    | nil => exact ⟨h0, h1⟩
    | cons y t ih => exact ⟨ih.2 y, fun x => h2 x y t ih.1⟩
  exact fun l => (h l).1

theorem p39_s00 (l : List ℕ) : step (0 :: 0 :: l) = 0 :: 0 :: 1 :: 0 :: step l := rfl

theorem p39_s01 (l : List ℕ) : step (0 :: 1 :: l) = 0 :: 1 :: 0 :: step l := rfl

theorem p39_s10 (l : List ℕ) : step (1 :: 0 :: l) = 0 :: 0 :: 1 :: step l := rfl

theorem p39_v_tail (x : ℕ) (l : List ℕ) (h : p39v (x :: l)) : p39v l := by
  cases l with
  | nil => exact True.intro
  | cons y t =>
    have h' : x + y ≤ 1 ∧ p39v (y :: t) := h
    exact h'.2

theorem p39_v_hd (x : ℕ) (l : List ℕ) (h : p39v (x :: l)) : x ≤ 1 := by
  cases l with
  | nil => exact h
  | cons y t =>
    have h' : x + y ≤ 1 ∧ p39v (y :: t) := h
    omega

theorem p39_pair (x y : ℕ) (l : List ℕ) (h : p39e (x :: y :: l)) :
    ((x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) ∧ p39e l := by
  have h' : x + y ≤ 1 ∧ p39e l := h
  exact ⟨by omega, h'.2⟩

theorem p39_v_cons0 (t : List ℕ) (h : p39v t) : p39v (0 :: t) := by
  cases t with
  | nil =>
    show (0 : ℕ) ≤ 1
    omega
  | cons y t =>
    have hy := p39_v_hd y t h
    show 0 + y ≤ 1 ∧ p39v (y :: t)
    exact ⟨by omega, h⟩

theorem p39_v_10 (t : List ℕ) (h : p39v t) : p39v (1 :: 0 :: t) := by
  show 1 + 0 ≤ 1 ∧ p39v (0 :: t)
  exact ⟨by omega, p39_v_cons0 t h⟩

theorem p39_v_step1 : ∀ l : List ℕ, p39e l → p39v (1 :: step l) := by
  refine p39_ind _ ?_ ?_ ?_
  · intro _
    show (1 : ℕ) ≤ 1
    omega
  · intro x h
    exact False.elim h
  · intro x y l ih h
    obtain ⟨hc, hl⟩ := p39_pair x y l h
    have ih' := ih hl
    have it := p39_v_tail 1 _ ih'
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [p39_s00]
      exact p39_v_10 _ (p39_v_cons0 _ (p39_v_10 _ it))
    · rw [p39_s01]
      exact p39_v_10 _ (p39_v_10 _ it)
    · rw [p39_s10]
      exact p39_v_10 _ (p39_v_cons0 _ ih')

theorem p39_e_ev : ∀ l : List ℕ, p39v l → p39e (p39ev l) := by
  refine p39_ind _ ?_ ?_ ?_
  · intro _
    exact True.intro
  · intro x _
    exact True.intro
  · intro x y l ih h
    have h' : x + y ≤ 1 ∧ p39v (y :: l) := h
    show x + y ≤ 1 ∧ p39e (p39ev l)
    exact ⟨h'.1, ih (p39_v_tail y l h'.2)⟩

theorem p39_ev_pre : ∀ l : List ℕ, p39ev l <+: l := by
  refine p39_ind _ ?_ ?_ ?_
  · exact List.prefix_refl _
  · intro x
    show ([] : List ℕ) <+: [x]
    exact List.nil_prefix
  · intro x y l ih
    obtain ⟨u, hu⟩ := ih
    refine ⟨u, ?_⟩
    show x :: y :: (p39ev l ++ u) = x :: y :: l
    rw [hu]

theorem p39_ev_mono : ∀ l1 : List ℕ, ∀ l2 : List ℕ, l1 <+: l2 → p39ev l1 <+: p39ev l2 := by
  refine p39_ind _ ?_ ?_ ?_
  · intro l2 _
    show ([] : List ℕ) <+: p39ev l2
    exact List.nil_prefix
  · intro x l2 _
    show ([] : List ℕ) <+: p39ev l2
    exact List.nil_prefix
  · intro x y l ih l2 hp
    obtain ⟨t, rfl⟩ := hp
    obtain ⟨u, hu⟩ := ih (l ++ t) (List.prefix_append _ _)
    refine ⟨u, ?_⟩
    show x :: y :: (p39ev l ++ u) = x :: y :: p39ev (l ++ t)
    rw [hu]

theorem p39_ev_len : ∀ l : List ℕ, l.length ≤ (p39ev l).length + 1 := by
  refine p39_ind _ ?_ ?_ ?_
  · exact Nat.zero_le _
  · intro x
    exact Nat.le_refl 1
  · intro x y l ih
    show (x :: y :: l).length ≤ (x :: y :: p39ev l).length + 1
    simp only [List.length_cons]
    omega

theorem p39_step_app : ∀ u : List ℕ, p39e u → ∀ t : List ℕ, step (u ++ t) = step u ++ step t := by
  refine p39_ind _ ?_ ?_ ?_
  · intro _ t
    rfl
  · intro x h
    exact False.elim h
  · intro x y l ih h t
    obtain ⟨hc, hl⟩ := p39_pair x y l h
    have e := ih hl t
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · show step (0 :: 0 :: (l ++ t)) = step (0 :: 0 :: l) ++ step t
      rw [p39_s00, p39_s00, e]
      rfl
    · show step (0 :: 1 :: (l ++ t)) = step (0 :: 1 :: l) ++ step t
      rw [p39_s01, p39_s01, e]
      rfl
    · show step (1 :: 0 :: (l ++ t)) = step (1 :: 0 :: l) ++ step t
      rw [p39_s10, p39_s10, e]
      rfl

theorem p39_step_len : ∀ u : List ℕ, p39e u → 3 * u.length ≤ 2 * (step u).length := by
  refine p39_ind _ ?_ ?_ ?_
  · intro _
    exact Nat.le_refl 0
  · intro x h
    exact False.elim h
  · intro x y l ih h
    obtain ⟨hc, hl⟩ := p39_pair x y l h
    have ih' := ih hl
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [p39_s00]
      simp only [List.length_cons]
      omega
    · rw [p39_s01]
      simp only [List.length_cons]
      omega
    · rw [p39_s10]
      simp only [List.length_cons]
      omega

def p39c : ℕ → List ℕ
  | 0 => [0, 0, 1, 0]
  | k + 1 => p39ev (step (p39c k))

theorem p39_c_e (k : ℕ) : p39e (p39c k) := by
  induction k with
  | zero =>
    show 0 + 0 ≤ 1 ∧ (1 + 0 ≤ 1 ∧ True)
    exact ⟨by omega, by omega, True.intro⟩
  | succ k ih => exact p39_e_ev _ (p39_v_tail 1 _ (p39_v_step1 _ ih))

theorem p39_c_len (k : ℕ) : k + 4 ≤ (p39c k).length := by
  induction k with
  | zero => exact Nat.le_refl 4
  | succ k ih =>
    have h1 := p39_step_len _ (p39_c_e k)
    have h2 := p39_ev_len (step (p39c k))
    show k + 1 + 4 ≤ (p39ev (step (p39c k))).length
    omega

theorem p39_c_pre (k : ℕ) : p39c k <+: p39c (k + 1) := by
  induction k with
  | zero => exact ⟨[0, 0], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    show p39ev (step (p39c k)) <+: p39ev (step (p39c (k + 1)))
    apply p39_ev_mono
    rw [← ht, p39_step_app _ (p39_c_e k)]
    exact List.prefix_append _ _

theorem p39_c_pre_add (k d : ℕ) : p39c k <+: p39c (k + d) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (p39_c_pre (k + d))

theorem p39_c_iter (k : ℕ) : p39c k <+: iter (k + 1) := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    have h1 : step (p39c k) <+: iter (k + 1 + 1) := by
      show step (p39c k) <+: step (iter (k + 1))
      rw [← ht, p39_step_app _ (p39_c_e k)]
      exact List.prefix_append _ _
    exact (p39_ev_pre _).trans h1

theorem p39_getD_prefix (i : ℕ) (l1 l2 : List ℕ) (hp : l1 <+: l2) (hi : i < l1.length) :
    l1.getD i 0 = l2.getD i 0 := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.getD_append _ _ _ _ hi]

theorem p39_stab (i k : ℕ) (hk : i + 1 ≤ k) : (iter k).getD i 0 = (p39c i).getD i 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hp : p39c i <+: iter (i + d + 1) := (p39_c_pre_add i d).trans (p39_c_iter (i + d))
  have e : i + 1 + d = i + d + 1 := by omega
  have hl := p39_c_len i
  rw [e]
  exact (p39_getD_prefix i _ _ hp (by omega)).symm

theorem p39_W_c (i : ℕ) : W i = (p39c i).getD i 0 := by
  have h : ∃ v K : ℕ, ∀ k : ℕ, K ≤ k → (iter k).getD i 0 = v :=
    ⟨_, i + 1, fun k hk => p39_stab i k hk⟩
  have e : W i = Classical.choose h := by
    unfold W
    exact dif_pos h
  rw [e]
  obtain ⟨K, hK⟩ := Classical.choose_spec h
  have h2 := hK (max K (i + 1)) (le_max_left _ _)
  rw [p39_stab i _ (le_max_right _ _)] at h2
  exact h2.symm

theorem p39_W_eq (i k : ℕ) (h : i < (p39c k).length) : W i = (p39c k).getD i 0 := by
  rw [p39_W_c]
  have hl := p39_c_len i
  have hlen : i < (p39c i).length := by omega
  rcases le_total i k with hk | hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact p39_getD_prefix _ _ _ (p39_c_pre_add _ _) hlen
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have hp := p39_c_pre_add k d
    rw [← hd] at hp
    exact (p39_getD_prefix _ _ _ hp h).symm

noncomputable def p39C (q : ℕ) : ℕ := Nat.count (fun i => W i = 1) q

def p39z : List ℕ → ℕ
  | [] => 0
  | x :: t => (if x = 1 then 1 else 0) + p39z t

theorem p39_C_succ (q : ℕ) : p39C (q + 1) = p39C q + if W q = 1 then 1 else 0 := by
  unfold p39C
  rw [Nat.count_succ]

theorem p39_C_add (l : List ℕ) : ∀ q : ℕ, (∀ j, j < l.length → W (q + j) = l.getD j 0) →
    p39C (q + l.length) = p39C q + p39z l := by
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
    rw [e, ih (q + 1) ht, p39_C_succ, h0]
    exact Nat.add_assoc _ _ _

theorem p39_C_take (m k : ℕ) (h : m ≤ (p39c k).length) :
    p39C m = p39z ((p39c k).take m) := by
  have hl : ((p39c k).take m).length = m := by
    rw [List.length_take]
    omega
  have h1 := p39_C_add ((p39c k).take m) 0 (by
    intro j hj
    rw [Nat.zero_add, p39_getD_prefix j _ _ (List.take_prefix m (p39c k)) hj]
    exact p39_W_eq j k (by omega))
  have c0 : p39C 0 = 0 := Nat.count_zero _
  rw [hl, Nat.zero_add, c0, Nat.zero_add] at h1
  exact h1

theorem p39_a_of (p : ℕ) (h : W p = 1) : a (p39C p + 1) = p + 1 := by
  unfold a p39C
  rw [Nat.add_sub_cancel, Nat.nth_count (p := fun i => W i = 1) h]

noncomputable def p39g (s : ℝ) (l : List ℕ) : ℝ :=
  (s - 1) * (l.length : ℝ) - s * (p39z l : ℝ)

theorem p39g_nil (s : ℝ) : p39g s [] = 0 := by
  show (s - 1) * ((0 : ℕ) : ℝ) - s * ((0 : ℕ) : ℝ) = 0
  push_cast
  ring

theorem p39g_0 (s : ℝ) (l : List ℕ) : p39g s (0 :: l) = (s - 1) + p39g s l := by
  show (s - 1) * ((l.length + 1 : ℕ) : ℝ) -
      s * (((if (0 : ℕ) = 1 then 1 else 0) + p39z l : ℕ) : ℝ) =
    (s - 1) + ((s - 1) * (l.length : ℝ) - s * (p39z l : ℝ))
  rw [if_neg (by omega)]
  push_cast
  ring

theorem p39g_1 (s : ℝ) (l : List ℕ) : p39g s (1 :: l) = -1 + p39g s l := by
  show (s - 1) * ((l.length + 1 : ℕ) : ℝ) -
      s * (((if (1 : ℕ) = 1 then 1 else 0) + p39z l : ℕ) : ℝ) =
    -1 + ((s - 1) * (l.length : ℝ) - s * (p39z l : ℝ))
  rw [if_pos rfl]
  push_cast
  ring

theorem p39_cB (s A B : ℝ) (hs : s * s = 2) (h2 : s ≤ 3 / 2) (hB : B = (1 - s / 2) * A)
    (hlo : 2 - 2 * s ≤ A) (hhi : A ≤ 4 - 2 * s) : 4 - 3 * s ≤ B ∧ B ≤ 6 - 4 * s := by
  have m1 := mul_nonneg (by linarith : (0 : ℝ) ≤ A - (2 - 2 * s))
    (by linarith : (0 : ℝ) ≤ 1 - s / 2)
  have m2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 4 - 2 * s - A)
    (by linarith : (0 : ℝ) ≤ 1 - s / 2)
  subst hB
  constructor
  · nlinarith [m1, m2, hs]
  · nlinarith [m1, m2, hs]

theorem p39_list_nil (s : ℝ) (hs : s * s = 2) (h1 : 7 / 5 ≤ s) (h2 : s ≤ 3 / 2) (A B : ℝ)
    (hB : B = (1 - s / 2) * A)
    (hyp : ∀ n, 2 - 2 * s ≤ A + p39g s (([] : List ℕ).take n) ∧
      A + p39g s (([] : List ℕ).take n) ≤ 4 - 2 * s) (n : ℕ) :
    2 - 2 * s ≤ B + p39g s ((step []).take n) ∧ B + p39g s ((step []).take n) ≤ 4 - 2 * s := by
  have h0 := hyp 0
  rw [List.take_zero, p39g_nil, add_zero] at h0
  obtain ⟨b1, b2⟩ := p39_cB s A B hs h2 hB h0.1 h0.2
  have e : (step ([] : List ℕ)).take n = [] := List.take_nil
  rw [e, p39g_nil, add_zero]
  constructor <;> linarith

theorem p39_list_00 (s : ℝ) (hs : s * s = 2) (h1 : 7 / 5 ≤ s) (h2 : s ≤ 3 / 2) (l : List ℕ)
    (A B : ℝ) (hB : B = (1 - s / 2) * A)
    (ih : ∀ A B : ℝ, B = (1 - s / 2) * A →
      (∀ n, 2 - 2 * s ≤ A + p39g s (l.take n) ∧ A + p39g s (l.take n) ≤ 4 - 2 * s) →
      ∀ n, 2 - 2 * s ≤ B + p39g s ((step l).take n) ∧
        B + p39g s ((step l).take n) ≤ 4 - 2 * s)
    (hyp : ∀ n, 2 - 2 * s ≤ A + p39g s ((0 :: 0 :: l).take n) ∧
      A + p39g s ((0 :: 0 :: l).take n) ≤ 4 - 2 * s) (n : ℕ) :
    2 - 2 * s ≤ B + p39g s ((step (0 :: 0 :: l)).take n) ∧
      B + p39g s ((step (0 :: 0 :: l)).take n) ≤ 4 - 2 * s := by
  have h0 := hyp 0
  rw [List.take_zero, p39g_nil, add_zero] at h0
  obtain ⟨b1, b2⟩ := p39_cB s A B hs h2 hB h0.1 h0.2
  have ih' := ih (A + (2 * s - 2)) (B + (3 * s - 4)) (by rw [hB]; linear_combination 1 * hs)
    (fun n => by
      have h := hyp (n + 1 + 1)
      rw [List.take_succ_cons, List.take_succ_cons, p39g_0, p39g_0] at h
      constructor <;> linarith [h.1, h.2])
  rw [p39_s00]
  rcases n with _ | _ | _ | _ | n
  · rw [List.take_zero, p39g_nil]
    constructor <;> linarith
  · simp only [List.take_succ_cons, List.take_zero, p39g_0, p39g_nil]
    constructor <;> linarith
  · simp only [List.take_succ_cons, List.take_zero, p39g_0, p39g_nil]
    constructor <;> linarith
  · simp only [List.take_succ_cons, List.take_zero, p39g_0, p39g_1, p39g_nil]
    constructor <;> linarith
  · have h := ih' n
    simp only [List.take_succ_cons, p39g_0, p39g_1]
    constructor <;> linarith [h.1, h.2]

theorem p39_list_01 (s : ℝ) (hs : s * s = 2) (h1 : 7 / 5 ≤ s) (h2 : s ≤ 3 / 2) (l : List ℕ)
    (A B : ℝ) (hB : B = (1 - s / 2) * A)
    (ih : ∀ A B : ℝ, B = (1 - s / 2) * A →
      (∀ n, 2 - 2 * s ≤ A + p39g s (l.take n) ∧ A + p39g s (l.take n) ≤ 4 - 2 * s) →
      ∀ n, 2 - 2 * s ≤ B + p39g s ((step l).take n) ∧
        B + p39g s ((step l).take n) ≤ 4 - 2 * s)
    (hyp : ∀ n, 2 - 2 * s ≤ A + p39g s ((0 :: 1 :: l).take n) ∧
      A + p39g s ((0 :: 1 :: l).take n) ≤ 4 - 2 * s) (n : ℕ) :
    2 - 2 * s ≤ B + p39g s ((step (0 :: 1 :: l)).take n) ∧
      B + p39g s ((step (0 :: 1 :: l)).take n) ≤ 4 - 2 * s := by
  have h0 := hyp 0
  rw [List.take_zero, p39g_nil, add_zero] at h0
  obtain ⟨b1, b2⟩ := p39_cB s A B hs h2 hB h0.1 h0.2
  have ih' := ih (A + (s - 2)) (B + (2 * s - 3)) (by rw [hB]; linear_combination (1 / 2) * hs)
    (fun n => by
      have h := hyp (n + 1 + 1)
      rw [List.take_succ_cons, List.take_succ_cons, p39g_0, p39g_1] at h
      constructor <;> linarith [h.1, h.2])
  rw [p39_s01]
  rcases n with _ | _ | _ | n
  · rw [List.take_zero, p39g_nil]
    constructor <;> linarith
  · simp only [List.take_succ_cons, List.take_zero, p39g_0, p39g_nil]
    constructor <;> linarith
  · simp only [List.take_succ_cons, List.take_zero, p39g_0, p39g_1, p39g_nil]
    constructor <;> linarith
  · have h := ih' n
    simp only [List.take_succ_cons, p39g_0, p39g_1]
    constructor <;> linarith [h.1, h.2]

theorem p39_list_10 (s : ℝ) (hs : s * s = 2) (h1 : 7 / 5 ≤ s) (h2 : s ≤ 3 / 2) (l : List ℕ)
    (A B : ℝ) (hB : B = (1 - s / 2) * A)
    (ih : ∀ A B : ℝ, B = (1 - s / 2) * A →
      (∀ n, 2 - 2 * s ≤ A + p39g s (l.take n) ∧ A + p39g s (l.take n) ≤ 4 - 2 * s) →
      ∀ n, 2 - 2 * s ≤ B + p39g s ((step l).take n) ∧
        B + p39g s ((step l).take n) ≤ 4 - 2 * s)
    (hyp : ∀ n, 2 - 2 * s ≤ A + p39g s ((1 :: 0 :: l).take n) ∧
      A + p39g s ((1 :: 0 :: l).take n) ≤ 4 - 2 * s) (n : ℕ) :
    2 - 2 * s ≤ B + p39g s ((step (1 :: 0 :: l)).take n) ∧
      B + p39g s ((step (1 :: 0 :: l)).take n) ≤ 4 - 2 * s := by
  have h0 := hyp 0
  rw [List.take_zero, p39g_nil, add_zero] at h0
  obtain ⟨b1, b2⟩ := p39_cB s A B hs h2 hB h0.1 h0.2
  have ih' := ih (A + (s - 2)) (B + (2 * s - 3)) (by rw [hB]; linear_combination (1 / 2) * hs)
    (fun n => by
      have h := hyp (n + 1 + 1)
      rw [List.take_succ_cons, List.take_succ_cons, p39g_1, p39g_0] at h
      constructor <;> linarith [h.1, h.2])
  rw [p39_s10]
  rcases n with _ | _ | _ | n
  · rw [List.take_zero, p39g_nil]
    constructor <;> linarith
  · simp only [List.take_succ_cons, List.take_zero, p39g_0, p39g_nil]
    constructor <;> linarith
  · simp only [List.take_succ_cons, List.take_zero, p39g_0, p39g_nil]
    constructor <;> linarith
  · have h := ih' n
    simp only [List.take_succ_cons, p39g_0, p39g_1]
    constructor <;> linarith [h.1, h.2]


theorem p39_list (s : ℝ) (hs : s * s = 2) (h1 : 7 / 5 ≤ s) (h2 : s ≤ 3 / 2) :
    ∀ l : List ℕ, p39e l → ∀ A B : ℝ, B = (1 - s / 2) * A →
    (∀ n, 2 - 2 * s ≤ A + p39g s (l.take n) ∧ A + p39g s (l.take n) ≤ 4 - 2 * s) →
    ∀ n, 2 - 2 * s ≤ B + p39g s ((step l).take n) ∧
      B + p39g s ((step l).take n) ≤ 4 - 2 * s := by
  refine p39_ind _ ?_ ?_ ?_
  · intro _ A B hB hyp n
    exact p39_list_nil s hs h1 h2 A B hB hyp n
  · intro x hv
    exact False.elim hv
  · intro x y l ih hv A B hB hyp n
    obtain ⟨hc, hl⟩ := p39_pair x y l hv
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact p39_list_00 s hs h1 h2 l A B hB (ih hl) hyp n
    · exact p39_list_01 s hs h1 h2 l A B hB (ih hl) hyp n
    · exact p39_list_10 s hs h1 h2 l A B hB (ih hl) hyp n

theorem p39_c_inv (s : ℝ) (hs : s * s = 2) (h1 : 7 / 5 ≤ s) (h2 : s ≤ 3 / 2) (k : ℕ) :
    ∀ n, 2 - 2 * s ≤ p39g s ((p39c k).take n) ∧ p39g s ((p39c k).take n) ≤ 4 - 2 * s := by
  induction k with
  | zero =>
    intro n
    show 2 - 2 * s ≤ p39g s (([0, 0, 1, 0] : List ℕ).take n) ∧
      p39g s (([0, 0, 1, 0] : List ℕ).take n) ≤ 4 - 2 * s
    rcases n with _ | _ | _ | _ | n
    · rw [List.take_zero, p39g_nil]
      constructor <;> linarith
    · simp only [List.take_succ_cons, List.take_zero, p39g_0, p39g_nil]
      constructor <;> linarith
    · simp only [List.take_succ_cons, List.take_zero, p39g_0, p39g_nil]
      constructor <;> linarith
    · simp only [List.take_succ_cons, List.take_zero, p39g_0, p39g_1, p39g_nil]
      constructor <;> linarith
    · simp only [List.take_succ_cons, List.take_nil, p39g_0, p39g_1, p39g_nil]
      constructor <;> linarith
  | succ k ih =>
    intro n
    have h := p39_list s hs h1 h2 (p39c k) (p39_c_e k) 0 0 (by ring)
      (fun n => by
        rw [zero_add]
        exact ih n)
    have hp : (p39c (k + 1)).take n <+: step (p39c k) :=
      (List.take_prefix _ _).trans (p39_ev_pre _)
    have e := List.prefix_iff_eq_take.mp hp
    have h' := h ((List.take n (p39c (k + 1))).length)
    rw [zero_add, ← e] at h'
    exact h'

theorem p39_s_sq : Real.sqrt 2 * Real.sqrt 2 = 2 :=
  Real.mul_self_sqrt (by norm_num)

theorem p39_s_ge : 141 / 100 ≤ Real.sqrt 2 := by
  by_contra h
  have h2 : Real.sqrt 2 ≤ 141 / 100 := (not_le.mp h).le
  linarith [p39_s_sq, mul_nonneg (Real.sqrt_nonneg 2) (sub_nonneg.mpr h2)]

theorem p39_s_le : Real.sqrt 2 ≤ 142 / 100 := by
  nlinarith [Real.sqrt_nonneg 2, p39_s_sq, mul_self_nonneg (Real.sqrt 2 - 142 / 100)]

theorem p39_bnd (m : ℕ) :
    2 - 2 * Real.sqrt 2 ≤ (Real.sqrt 2 - 1) * (m : ℝ) - Real.sqrt 2 * (p39C m : ℝ) ∧
    (Real.sqrt 2 - 1) * (m : ℝ) - Real.sqrt 2 * (p39C m : ℝ) ≤ 4 - 2 * Real.sqrt 2 := by
  have hl := p39_c_len m
  have hle : m ≤ (p39c m).length := by omega
  have h := p39_c_inv (Real.sqrt 2) p39_s_sq (by linarith [p39_s_ge])
    (by linarith [p39_s_le]) m m
  unfold p39g at h
  rw [← p39_C_take m m hle, List.length_take, Nat.min_eq_left hle] at h
  exact h

theorem p39_surj (n : ℕ) (hn : 1 ≤ n) : ∃ p, W p = 1 ∧ p39C p + 1 = n := by
  have hex : ∃ m, n ≤ p39C m := by
    refine ⟨4 * n + 4, ?_⟩
    obtain ⟨_, b2⟩ := p39_bnd (4 * n + 4)
    by_contra hc
    have hc2 : p39C (4 * n + 4) + 1 ≤ n := by omega
    have hc' : (p39C (4 * n + 4) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hc2
    have hm1 := mul_nonneg (Nat.cast_nonneg (p39C (4 * n + 4)) : (0 : ℝ) ≤ _)
      (by linarith [p39_s_ge] : (0 : ℝ) ≤ 3 * Real.sqrt 2 - 4)
    have hm2 := mul_nonneg (sub_nonneg.mpr hc')
      (by linarith [p39_s_ge] : (0 : ℝ) ≤ Real.sqrt 2 - 1)
    push_cast at b2
    nlinarith [p39_s_le, p39_s_ge, hm1, hm2, b2, hc']
  have hm := Nat.find_spec hex
  have c0 : p39C 0 = 0 := Nat.count_zero _
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, c0] at hm
    omega
  obtain ⟨p, hp⟩ : ∃ p, Nat.find hex = p + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hlt : ¬ n ≤ p39C p := Nat.find_min hex (by omega : p < Nat.find hex)
  rw [hp] at hm
  have hsucc := p39_C_succ p
  by_cases hw : W p = 1
  · rw [if_pos hw] at hsucc
    exact ⟨p, hw, by omega⟩
  · rw [if_neg hw] at hsucc
    omega

theorem p39_a (n : ℕ) (hn : 1 ≤ n) :
    2 - 2 * Real.sqrt 2 ≤ (Real.sqrt 2 - 1) * (a n : ℝ) - Real.sqrt 2 * (n : ℝ) ∧
    (Real.sqrt 2 - 1) * (a n : ℝ) - Real.sqrt 2 * (n : ℝ) ≤ 4 - 2 * Real.sqrt 2 := by
  obtain ⟨p, hw, hc⟩ := p39_surj n hn
  have ha : a n = p + 1 := by
    rw [← hc]
    exact p39_a_of p hw
  have hb := p39_bnd (p + 1)
  have hsucc := p39_C_succ p
  rw [if_pos hw, hc] at hsucc
  rw [hsucc] at hb
  rw [ha]
  exact hb

theorem p39_a2 (n : ℕ) (hn : 1 ≤ n) :
    (2 + Real.sqrt 2) * (n : ℝ) - 2 ≤ (a n : ℝ) ∧
    (a n : ℝ) ≤ (2 + Real.sqrt 2) * (n : ℝ) + 2 * Real.sqrt 2 := by
  obtain ⟨d1, d2⟩ := p39_a n hn
  have hs := p39_s_sq
  have h1 := p39_s_ge
  have e1 : (a n : ℝ) - (2 + Real.sqrt 2) * (n : ℝ) + 2 = (Real.sqrt 2 + 1) *
      ((Real.sqrt 2 - 1) * (a n : ℝ) - Real.sqrt 2 * (n : ℝ) - (2 - 2 * Real.sqrt 2)) := by
    linear_combination (-((a n : ℝ) - (n : ℝ) + 2)) * hs
  have e2 : (2 + Real.sqrt 2) * (n : ℝ) + 2 * Real.sqrt 2 - (a n : ℝ) = (Real.sqrt 2 + 1) *
      (4 - 2 * Real.sqrt 2 - ((Real.sqrt 2 - 1) * (a n : ℝ) - Real.sqrt 2 * (n : ℝ))) := by
    linear_combination ((a n : ℝ) - (n : ℝ) + 2) * hs
  have p1 := mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 2 + 1)
    (by linarith : (0 : ℝ) ≤
      (Real.sqrt 2 - 1) * (a n : ℝ) - Real.sqrt 2 * (n : ℝ) - (2 - 2 * Real.sqrt 2))
  have p2 := mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 2 + 1)
    (by linarith : (0 : ℝ) ≤
      4 - 2 * Real.sqrt 2 - ((Real.sqrt 2 - 1) * (a n : ℝ) - Real.sqrt 2 * (n : ℝ)))
  rw [← e1] at p1
  rw [← e2] at p2
  constructor <;> linarith

theorem p39_c3 : p39c 3 = [0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1] := rfl

theorem p39_W_small (p v : ℕ) (hp : p < 16)
    (hv : ([0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1] : List ℕ).getD p 0 = v) : W p = v := by
  have h := p39_W_eq p 3 (by rw [p39_c3]; exact hp)
  rw [p39_c3] at h
  rw [h]
  exact hv

theorem p39_C_small (m c : ℕ) (hm : m ≤ 16)
    (hc : p39z (([0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1] : List ℕ).take m) = c) :
    p39C m = c := by
  have h := p39_C_take m 3 (by rw [p39_c3]; exact hm)
  rw [p39_c3] at h
  rw [h]
  exact hc

theorem p39_a_2 : a 2 = 7 := by
  have h := p39_a_of 6 (p39_W_small 6 1 (by omega) rfl)
  rw [p39_C_small 6 1 (by omega) rfl] at h
  exact h

theorem p39_a_3 : a 3 = 10 := by
  have h := p39_a_of 9 (p39_W_small 9 1 (by omega) rfl)
  rw [p39_C_small 9 2 (by omega) rfl] at h
  exact h

theorem p39_a_4 : a 4 = 14 := by
  have h := p39_a_of 13 (p39_W_small 13 1 (by omega) rfl)
  rw [p39_C_small 13 3 (by omega) rfl] at h
  exact h

end A289027Corrected

open OMA.S_oeis_a289027 A289027Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a289027.main := by
  have h1 := p39_s_ge
  have h2 := p39_s_le
  constructor
  · have hlo : Filter.Tendsto (fun n : ℕ => (2 + Real.sqrt 2) - 3 / (n : ℝ)) Filter.atTop
        (nhds (2 + Real.sqrt 2)) := by
      have h3 := (tendsto_const_nhds (x := 2 + Real.sqrt 2)).sub
        (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ))
      rwa [sub_zero] at h3
    have hhi : Filter.Tendsto (fun n : ℕ => (2 + Real.sqrt 2) + 3 / (n : ℝ)) Filter.atTop
        (nhds (2 + Real.sqrt 2)) := by
      have h3 := (tendsto_const_nhds (x := 2 + Real.sqrt 2)).add
        (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ))
      rwa [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      obtain ⟨d1, d2⟩ := p39_a2 n hn
      have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have e : ((2 + Real.sqrt 2) - 3 / (n : ℝ)) * (n : ℝ) =
          (2 + Real.sqrt 2) * (n : ℝ) - 3 := by
        field_simp
      rw [le_div_iff₀ hpos, e]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      obtain ⟨d1, d2⟩ := p39_a2 n hn
      have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have e : ((2 + Real.sqrt 2) + 3 / (n : ℝ)) * (n : ℝ) =
          (2 + Real.sqrt 2) * (n : ℝ) + 3 := by
        field_simp
      rw [div_le_iff₀ hpos, e]
      linarith
  · intro n hn
    rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n) with rfl | rfl | rfl | h5
    · rw [p39_a_2]
      push_cast
      constructor <;> linarith
    · rw [p39_a_3]
      push_cast
      constructor <;> linarith
    · rw [p39_a_4]
      push_cast
      constructor <;> linarith
    · have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      obtain ⟨d1, d2⟩ := p39_a2 n (by omega)
      have h3 : (5 : ℝ) ≤ n := by exact_mod_cast h5
      have hm := mul_nonneg (sub_nonneg.mpr h3)
        (by linarith : (0 : ℝ) ≤ Real.sqrt 2 - 141 / 100)
      have u1 : (a n : ℝ) / n < 3 + Real.sqrt 2 := by
        rw [div_lt_iff₀ hpos]
        linarith
      have u2 : 3 < (a n : ℝ) / n := by
        rw [lt_div_iff₀ hpos]
        linarith
      constructor
      · linarith
      · linarith

