import OMAStatements.S_oeis_a289036

import Mathlib

/-!
# OEIS A289036: a(n)/n -> sqrt 2, and -1 < sqrt 2 - a(n)/n < -1 + sqrt 2 for n >= 3

g(u) = sqrt 2 * (zeros of u) - (length of u) is multiplied by 1 - sqrt 2/2 on each pair image; the interval
[-sqrt 2, 4 - 2 sqrt 2] is stable, so -sqrt 2 <= sqrt 2 * n - a(n) <= 4 - 2 sqrt 2.
-/

namespace A289036Corrected
open OMA.S_oeis_a289036

def p35v : List ℕ → Prop
  | [] => True
  | [x] => x = 0
  | x :: y :: l => x + y ≤ 1 ∧ p35v (y :: l)

theorem p35_ind (P : List ℕ → Prop) (h0 : P []) (h1 : ∀ x, P [x])
    (h2 : ∀ x y l, P l → P (x :: y :: l)) : ∀ l, P l := by
  have h : ∀ l, P l ∧ ∀ x, P (x :: l) := by
    intro l
    induction l with
    | nil => exact ⟨h0, h1⟩
    | cons y t ih => exact ⟨ih.2 y, fun x => h2 x y t ih.1⟩
  exact fun l => (h l).1

theorem p35_s00 (l : List ℕ) : step (0 :: 0 :: l) = 0 :: 0 :: 1 :: 0 :: step l := rfl

theorem p35_s01 (l : List ℕ) : step (0 :: 1 :: l) = 0 :: 1 :: 0 :: step l := rfl

theorem p35_s10 (l : List ℕ) : step (1 :: 0 :: l) = 0 :: 1 :: 0 :: step l := rfl

theorem p35_v_tail (x : ℕ) (l : List ℕ) (h : p35v (x :: l)) : p35v l := by
  cases l with
  | nil => exact True.intro
  | cons y t =>
    have h' : x + y ≤ 1 ∧ p35v (y :: t) := h
    exact h'.2

theorem p35_v_hd (x : ℕ) (l : List ℕ) (h : p35v (x :: l)) : x ≤ 1 := by
  cases l with
  | nil =>
    have h' : x = 0 := h
    omega
  | cons y t =>
    have h' : x + y ≤ 1 ∧ p35v (y :: t) := h
    omega

theorem p35_pair (x y : ℕ) (l : List ℕ) (h : p35v (x :: y :: l)) :
    ((x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) ∧ p35v l := by
  have h' : x + y ≤ 1 ∧ p35v (y :: l) := h
  exact ⟨by omega, p35_v_tail y l h'.2⟩

theorem p35_step_hd (t : List ℕ) (h : p35v (0 :: t)) :
    ∃ t', step (0 :: t) = 0 :: t' := by
  cases t with
  | nil => exact ⟨[], rfl⟩
  | cons y t =>
    obtain ⟨hc, _⟩ := p35_pair 0 y t h
    rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · omega

theorem p35_v_cons0 (t : List ℕ) (h : p35v t) : p35v (0 :: t) := by
  cases t with
  | nil =>
    show (0 : ℕ) = 0
    rfl
  | cons y t =>
    have hy := p35_v_hd y t h
    show 0 + y ≤ 1 ∧ p35v (y :: t)
    exact ⟨by omega, h⟩

theorem p35_v_10 (t : List ℕ) (h : p35v t) : p35v (1 :: 0 :: t) := by
  show 1 + 0 ≤ 1 ∧ p35v (0 :: t)
  exact ⟨by omega, p35_v_cons0 t h⟩

theorem p35_v_step : ∀ l : List ℕ, p35v l → p35v (step l) := by
  refine p35_ind _ ?_ ?_ ?_
  · intro _
    exact True.intro
  · intro x h
    have hx : x = 0 := h
    subst hx
    exact h
  · intro x y l ih h
    obtain ⟨hc, hl⟩ := p35_pair x y l h
    have ih' := ih hl
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [p35_s00]
      exact p35_v_cons0 _ (p35_v_cons0 _ (p35_v_10 _ ih'))
    · rw [p35_s01]
      exact p35_v_cons0 _ (p35_v_10 _ ih')
    · rw [p35_s10]
      exact p35_v_cons0 _ (p35_v_10 _ ih')

theorem p35_len : ∀ l : List ℕ, p35v l → l.length ≤ (step l).length := by
  refine p35_ind _ ?_ ?_ ?_
  · intro _
    exact Nat.le_refl _
  · intro x h
    have hx : x = 0 := h
    subst hx
    exact Nat.le_refl _
  · intro x y l ih h
    obtain ⟨hc, hl⟩ := p35_pair x y l h
    have ih' := ih hl
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [p35_s00]
      simp only [List.length_cons]
      omega
    · rw [p35_s01]
      simp only [List.length_cons]
      omega
    · rw [p35_s10]
      simp only [List.length_cons]
      omega

theorem p35_len2 (x y : ℕ) (l : List ℕ) (h : p35v (x :: y :: l)) :
    (x :: y :: l).length + 1 ≤ (step (x :: y :: l)).length := by
  obtain ⟨hc, hl⟩ := p35_pair x y l h
  have h3 := p35_len l hl
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [p35_s00]
    simp only [List.length_cons]
    omega
  · rw [p35_s01]
    simp only [List.length_cons]
    omega
  · rw [p35_s10]
    simp only [List.length_cons]
    omega

theorem p35_iter_v (k : ℕ) : p35v (iter k) := by
  induction k with
  | zero =>
    show 0 + 0 ≤ 1 ∧ (0 : ℕ) = 0
    exact ⟨by omega, rfl⟩
  | succ k ih => exact p35_v_step _ ih

theorem p35_iter_len (k : ℕ) : k + 2 ≤ (iter k).length := by
  induction k with
  | zero => exact Nat.le_refl 2
  | succ k ih =>
    have hv := p35_iter_v k
    show k + 1 + 2 ≤ (step (iter k)).length
    rcases hi : iter k with _ | ⟨x, _ | ⟨y, l⟩⟩
    · rw [hi] at ih
      simp only [List.length_nil] at ih
      omega
    · rw [hi] at ih
      simp only [List.length_cons, List.length_nil] at ih
      omega
    · rw [hi] at ih hv
      have h3 := p35_len2 x y l hv
      omega

theorem p35_pre : ∀ l1 : List ℕ, p35v l1 → ∀ l2 : List ℕ, p35v l2 → l1 <+: l2 →
    step l1 <+: step l2 := by
  refine p35_ind _ ?_ ?_ ?_
  · intro _ l2 _ _
    exact List.nil_prefix
  · intro x h1 l2 h2 hp
    obtain ⟨t, rfl⟩ := hp
    have hx : x = 0 := h1
    subst hx
    have h2' : p35v (0 :: t) := h2
    obtain ⟨t', ht'⟩ := p35_step_hd t h2'
    show step [0] <+: step (0 :: t)
    rw [ht']
    exact ⟨t', rfl⟩
  · intro x y l ih h1 l2 h2 hp
    obtain ⟨t, rfl⟩ := hp
    have h2' : p35v (x :: y :: (l ++ t)) := h2
    obtain ⟨hc, hl⟩ := p35_pair x y l h1
    obtain ⟨_, hl2⟩ := p35_pair x y (l ++ t) h2'
    obtain ⟨u, hu⟩ := ih hl (l ++ t) hl2 (List.prefix_append _ _)
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨u, ?_⟩
      show 0 :: 0 :: 1 :: 0 :: (step l ++ u) = 0 :: 0 :: 1 :: 0 :: step (l ++ t)
      rw [hu]
    · refine ⟨u, ?_⟩
      show 0 :: 1 :: 0 :: (step l ++ u) = 0 :: 1 :: 0 :: step (l ++ t)
      rw [hu]
    · refine ⟨u, ?_⟩
      show 0 :: 1 :: 0 :: (step l ++ u) = 0 :: 1 :: 0 :: step (l ++ t)
      rw [hu]

theorem p35_iter_pre (k : ℕ) : iter k <+: iter (k + 1) := by
  induction k with
  | zero => exact ⟨[1, 0], rfl⟩
  | succ k ih => exact p35_pre _ (p35_iter_v k) _ (p35_iter_v (k + 1)) ih

theorem p35_iter_pre_add (k d : ℕ) : iter k <+: iter (k + d) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (p35_iter_pre (k + d))

theorem p35_getD_prefix (i : ℕ) (l1 l2 : List ℕ) (hp : l1 <+: l2) (hi : i < l1.length) :
    l1.getD i 0 = l2.getD i 0 := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.getD_append _ _ _ _ hi]

theorem p35_W_eq (i k : ℕ) (h : i < (iter k).length) : W i = (iter k).getD i 0 := by
  have hlen : i < (iter (i + 1)).length := by
    have h3 := p35_iter_len (i + 1)
    omega
  show (iter (i + 1)).getD i 0 = _
  rcases le_total (i + 1) k with hk | hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact p35_getD_prefix _ _ _ (p35_iter_pre_add _ _) hlen
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    rw [hd]
    exact (p35_getD_prefix _ _ _ (p35_iter_pre_add _ _) h).symm

def p35C (q : ℕ) : ℕ := Nat.count (fun i => W i = 0) q

def p35z : List ℕ → ℕ
  | [] => 0
  | x :: t => (if x = 0 then 1 else 0) + p35z t

theorem p35_C_succ (q : ℕ) : p35C (q + 1) = p35C q + if W q = 0 then 1 else 0 := by
  unfold p35C
  rw [Nat.count_succ]

theorem p35_C_add (l : List ℕ) : ∀ q : ℕ, (∀ j, j < l.length → W (q + j) = l.getD j 0) →
    p35C (q + l.length) = p35C q + p35z l := by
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
    rw [e, ih (q + 1) ht, p35_C_succ, h0]
    exact Nat.add_assoc _ _ _

theorem p35_C_take (m k : ℕ) (h : m ≤ (iter k).length) :
    p35C m = p35z ((iter k).take m) := by
  have hl : ((iter k).take m).length = m := by
    rw [List.length_take]
    omega
  have h1 := p35_C_add ((iter k).take m) 0 (by
    intro j hj
    rw [Nat.zero_add, p35_getD_prefix j _ _ (List.take_prefix m (iter k)) hj]
    exact p35_W_eq j k (by omega))
  have c0 : p35C 0 = 0 := Nat.count_zero _
  rw [hl, Nat.zero_add, c0, Nat.zero_add] at h1
  exact h1

theorem p35_a_of (p : ℕ) (h : W p = 0) : a (p35C p + 1) = p + 1 := by
  unfold a p35C
  rw [Nat.add_sub_cancel, Nat.nth_count (p := fun i => W i = 0) h]

noncomputable def p35g (s : ℝ) (l : List ℕ) : ℝ := s * (p35z l : ℝ) - (l.length : ℝ)

theorem p35g_nil (s : ℝ) : p35g s [] = 0 := by
  show s * ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 0
  push_cast
  ring

theorem p35g_0 (s : ℝ) (l : List ℕ) : p35g s (0 :: l) = (s - 1) + p35g s l := by
  show s * (((if (0 : ℕ) = 0 then 1 else 0) + p35z l : ℕ) : ℝ) - ((l.length + 1 : ℕ) : ℝ) =
    (s - 1) + (s * (p35z l : ℝ) - (l.length : ℝ))
  rw [if_pos rfl]
  push_cast
  ring

theorem p35g_1 (s : ℝ) (l : List ℕ) : p35g s (1 :: l) = -1 + p35g s l := by
  show s * (((if (1 : ℕ) = 0 then 1 else 0) + p35z l : ℕ) : ℝ) - ((l.length + 1 : ℕ) : ℝ) =
    -1 + (s * (p35z l : ℝ) - (l.length : ℝ))
  rw [if_neg (by omega)]
  push_cast
  ring

theorem p35_cB (s A B : ℝ) (hs : s * s = 2) (h2 : s ≤ 3 / 2) (hB : B = (1 - s / 2) * A)
    (hlo : -s ≤ A) (hhi : A ≤ 4 - 2 * s) : 1 - s ≤ B ∧ B ≤ 6 - 4 * s := by
  have m1 := mul_nonneg (by linarith : (0 : ℝ) ≤ A + s) (by linarith : (0 : ℝ) ≤ 1 - s / 2)
  have m2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 4 - 2 * s - A)
    (by linarith : (0 : ℝ) ≤ 1 - s / 2)
  subst hB
  constructor
  · nlinarith [m1, m2, hs]
  · nlinarith [m1, m2, hs]

theorem p35_list_nil (s : ℝ) (hs : s * s = 2) (h1 : 1 ≤ s) (h2 : s ≤ 3 / 2) (A B : ℝ)
    (hB : B = (1 - s / 2) * A)
    (hyp : ∀ n, -s ≤ A + p35g s (([] : List ℕ).take n) ∧
      A + p35g s (([] : List ℕ).take n) ≤ 4 - 2 * s) (n : ℕ) :
    -s ≤ B + p35g s ((step []).take n) ∧ B + p35g s ((step []).take n) ≤ 4 - 2 * s := by
  have h0 := hyp 0
  rw [List.take_zero, p35g_nil, add_zero] at h0
  obtain ⟨b1, b2⟩ := p35_cB s A B hs h2 hB h0.1 h0.2
  have e : (step ([] : List ℕ)).take n = [] := List.take_nil
  rw [e, p35g_nil, add_zero]
  constructor <;> linarith

theorem p35_list_one (s : ℝ) (hs : s * s = 2) (h1 : 1 ≤ s) (h2 : s ≤ 3 / 2) (x : ℕ) (A B : ℝ)
    (hx : x = 0) (hB : B = (1 - s / 2) * A)
    (hyp : ∀ n, -s ≤ A + p35g s (([x] : List ℕ).take n) ∧
      A + p35g s (([x] : List ℕ).take n) ≤ 4 - 2 * s) (n : ℕ) :
    -s ≤ B + p35g s ((step [x]).take n) ∧ B + p35g s ((step [x]).take n) ≤ 4 - 2 * s := by
  subst hx
  have h0 := hyp 0
  rw [List.take_zero, p35g_nil, add_zero] at h0
  obtain ⟨b1, b2⟩ := p35_cB s A B hs h2 hB h0.1 h0.2
  show -s ≤ B + p35g s (([0] : List ℕ).take n) ∧
    B + p35g s (([0] : List ℕ).take n) ≤ 4 - 2 * s
  rcases n with _ | n
  · rw [List.take_zero, p35g_nil]
    constructor <;> linarith
  · rw [List.take_succ_cons, List.take_nil, p35g_0, p35g_nil]
    constructor <;> linarith

theorem p35_list_00 (s : ℝ) (hs : s * s = 2) (h1 : 1 ≤ s) (h2 : s ≤ 3 / 2) (l : List ℕ)
    (A B : ℝ) (hB : B = (1 - s / 2) * A)
    (ih : ∀ A B : ℝ, B = (1 - s / 2) * A →
      (∀ n, -s ≤ A + p35g s (l.take n) ∧ A + p35g s (l.take n) ≤ 4 - 2 * s) →
      ∀ n, -s ≤ B + p35g s ((step l).take n) ∧ B + p35g s ((step l).take n) ≤ 4 - 2 * s)
    (hyp : ∀ n, -s ≤ A + p35g s ((0 :: 0 :: l).take n) ∧
      A + p35g s ((0 :: 0 :: l).take n) ≤ 4 - 2 * s) (n : ℕ) :
    -s ≤ B + p35g s ((step (0 :: 0 :: l)).take n) ∧
      B + p35g s ((step (0 :: 0 :: l)).take n) ≤ 4 - 2 * s := by
  have h0 := hyp 0
  rw [List.take_zero, p35g_nil, add_zero] at h0
  obtain ⟨b1, b2⟩ := p35_cB s A B hs h2 hB h0.1 h0.2
  have ih' := ih (A + (2 * s - 2)) (B + (3 * s - 4)) (by rw [hB]; linear_combination hs)
    (fun n => by
      have h := hyp (n + 1 + 1)
      rw [List.take_succ_cons, List.take_succ_cons, p35g_0, p35g_0] at h
      constructor <;> linarith [h.1, h.2])
  rw [p35_s00]
  rcases n with _ | _ | _ | _ | n
  · rw [List.take_zero, p35g_nil]
    constructor <;> linarith
  · simp only [List.take_succ_cons, List.take_zero, p35g_0, p35g_nil]
    constructor <;> linarith
  · simp only [List.take_succ_cons, List.take_zero, p35g_0, p35g_nil]
    constructor <;> linarith
  · simp only [List.take_succ_cons, List.take_zero, p35g_0, p35g_1, p35g_nil]
    constructor <;> linarith
  · have h := ih' n
    simp only [List.take_succ_cons, p35g_0, p35g_1]
    constructor <;> linarith [h.1, h.2]

theorem p35_list_01 (s : ℝ) (hs : s * s = 2) (h1 : 1 ≤ s) (h2 : s ≤ 3 / 2) (l : List ℕ)
    (A B : ℝ) (hB : B = (1 - s / 2) * A)
    (ih : ∀ A B : ℝ, B = (1 - s / 2) * A →
      (∀ n, -s ≤ A + p35g s (l.take n) ∧ A + p35g s (l.take n) ≤ 4 - 2 * s) →
      ∀ n, -s ≤ B + p35g s ((step l).take n) ∧ B + p35g s ((step l).take n) ≤ 4 - 2 * s)
    (hyp : ∀ n, -s ≤ A + p35g s ((0 :: 1 :: l).take n) ∧
      A + p35g s ((0 :: 1 :: l).take n) ≤ 4 - 2 * s) (n : ℕ) :
    -s ≤ B + p35g s ((step (0 :: 1 :: l)).take n) ∧
      B + p35g s ((step (0 :: 1 :: l)).take n) ≤ 4 - 2 * s := by
  have h0 := hyp 0
  rw [List.take_zero, p35g_nil, add_zero] at h0
  obtain ⟨b1, b2⟩ := p35_cB s A B hs h2 hB h0.1 h0.2
  have ih' := ih (A + (s - 2)) (B + (2 * s - 3)) (by rw [hB]; linear_combination (1 / 2) * hs)
    (fun n => by
      have h := hyp (n + 1 + 1)
      rw [List.take_succ_cons, List.take_succ_cons, p35g_0, p35g_1] at h
      constructor <;> linarith [h.1, h.2])
  rw [p35_s01]
  rcases n with _ | _ | _ | n
  · rw [List.take_zero, p35g_nil]
    constructor <;> linarith
  · simp only [List.take_succ_cons, List.take_zero, p35g_0, p35g_nil]
    constructor <;> linarith
  · simp only [List.take_succ_cons, List.take_zero, p35g_0, p35g_1, p35g_nil]
    constructor <;> linarith
  · have h := ih' n
    simp only [List.take_succ_cons, p35g_0, p35g_1]
    constructor <;> linarith [h.1, h.2]

theorem p35_list_10 (s : ℝ) (hs : s * s = 2) (h1 : 1 ≤ s) (h2 : s ≤ 3 / 2) (l : List ℕ)
    (A B : ℝ) (hB : B = (1 - s / 2) * A)
    (ih : ∀ A B : ℝ, B = (1 - s / 2) * A →
      (∀ n, -s ≤ A + p35g s (l.take n) ∧ A + p35g s (l.take n) ≤ 4 - 2 * s) →
      ∀ n, -s ≤ B + p35g s ((step l).take n) ∧ B + p35g s ((step l).take n) ≤ 4 - 2 * s)
    (hyp : ∀ n, -s ≤ A + p35g s ((1 :: 0 :: l).take n) ∧
      A + p35g s ((1 :: 0 :: l).take n) ≤ 4 - 2 * s) (n : ℕ) :
    -s ≤ B + p35g s ((step (1 :: 0 :: l)).take n) ∧
      B + p35g s ((step (1 :: 0 :: l)).take n) ≤ 4 - 2 * s := by
  have h0 := hyp 0
  rw [List.take_zero, p35g_nil, add_zero] at h0
  obtain ⟨b1, b2⟩ := p35_cB s A B hs h2 hB h0.1 h0.2
  have ih' := ih (A + (s - 2)) (B + (2 * s - 3)) (by rw [hB]; linear_combination (1 / 2) * hs)
    (fun n => by
      have h := hyp (n + 1 + 1)
      rw [List.take_succ_cons, List.take_succ_cons, p35g_1, p35g_0] at h
      constructor <;> linarith [h.1, h.2])
  rw [p35_s10]
  rcases n with _ | _ | _ | n
  · rw [List.take_zero, p35g_nil]
    constructor <;> linarith
  · simp only [List.take_succ_cons, List.take_zero, p35g_0, p35g_nil]
    constructor <;> linarith
  · simp only [List.take_succ_cons, List.take_zero, p35g_0, p35g_1, p35g_nil]
    constructor <;> linarith
  · have h := ih' n
    simp only [List.take_succ_cons, p35g_0, p35g_1]
    constructor <;> linarith [h.1, h.2]

theorem p35_list (s : ℝ) (hs : s * s = 2) (h1 : 1 ≤ s) (h2 : s ≤ 3 / 2) :
    ∀ l : List ℕ, p35v l → ∀ A B : ℝ, B = (1 - s / 2) * A →
    (∀ n, -s ≤ A + p35g s (l.take n) ∧ A + p35g s (l.take n) ≤ 4 - 2 * s) →
    ∀ n, -s ≤ B + p35g s ((step l).take n) ∧ B + p35g s ((step l).take n) ≤ 4 - 2 * s := by
  refine p35_ind _ ?_ ?_ ?_
  · intro _ A B hB hyp n
    exact p35_list_nil s hs h1 h2 A B hB hyp n
  · intro x hv A B hB hyp n
    exact p35_list_one s hs h1 h2 x A B hv hB hyp n
  · intro x y l ih hv A B hB hyp n
    obtain ⟨hc, hl⟩ := p35_pair x y l hv
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact p35_list_00 s hs h1 h2 l A B hB (ih hl) hyp n
    · exact p35_list_01 s hs h1 h2 l A B hB (ih hl) hyp n
    · exact p35_list_10 s hs h1 h2 l A B hB (ih hl) hyp n

theorem p35_iter_inv (s : ℝ) (hs : s * s = 2) (h1 : 1 ≤ s) (h2 : s ≤ 3 / 2) (k : ℕ) :
    ∀ n, -s ≤ p35g s ((iter k).take n) ∧ p35g s ((iter k).take n) ≤ 4 - 2 * s := by
  induction k with
  | zero =>
    intro n
    show -s ≤ p35g s (([0, 0] : List ℕ).take n) ∧ p35g s (([0, 0] : List ℕ).take n) ≤ 4 - 2 * s
    rcases n with _ | _ | n
    · rw [List.take_zero, p35g_nil]
      constructor <;> linarith
    · simp only [List.take_succ_cons, List.take_zero, p35g_0, p35g_nil]
      constructor <;> linarith
    · simp only [List.take_succ_cons, List.take_nil, p35g_0, p35g_nil]
      constructor <;> linarith
  | succ k ih =>
    intro n
    have h := p35_list s hs h1 h2 (iter k) (p35_iter_v k) 0 0 (by ring)
      (fun n => by
        rw [zero_add]
        exact ih n) n
    rw [zero_add] at h
    exact h

theorem p35_s_sq : Real.sqrt 2 * Real.sqrt 2 = 2 :=
  Real.mul_self_sqrt (by norm_num)

theorem p35_s_ge : 141 / 100 ≤ Real.sqrt 2 := by
  by_contra h
  have h2 : Real.sqrt 2 ≤ 141 / 100 := (not_le.mp h).le
  linarith [p35_s_sq, mul_nonneg (Real.sqrt_nonneg 2) (sub_nonneg.mpr h2)]

theorem p35_s_le : Real.sqrt 2 ≤ 142 / 100 := by
  nlinarith [Real.sqrt_nonneg 2, p35_s_sq, mul_self_nonneg (Real.sqrt 2 - 142 / 100)]

theorem p35_bnd (m : ℕ) :
    -Real.sqrt 2 ≤ Real.sqrt 2 * (p35C m : ℝ) - (m : ℝ) ∧
    Real.sqrt 2 * (p35C m : ℝ) - (m : ℝ) ≤ 4 - 2 * Real.sqrt 2 := by
  have hle : m ≤ (iter m).length := by
    have h3 := p35_iter_len m
    omega
  have h := p35_iter_inv (Real.sqrt 2) p35_s_sq (by linarith [p35_s_ge])
    (by linarith [p35_s_le]) m m
  unfold p35g at h
  rw [← p35_C_take m m hle, List.length_take, Nat.min_eq_left hle] at h
  exact h

theorem p35_surj (n : ℕ) (hn : 1 ≤ n) : ∃ p, W p = 0 ∧ p35C p + 1 = n := by
  have hex : ∃ m, n ≤ p35C m := by
    refine ⟨2 * n + 2, ?_⟩
    obtain ⟨b1, _⟩ := p35_bnd (2 * n + 2)
    by_contra hc
    have hc2 : p35C (2 * n + 2) + 1 ≤ n := by omega
    have hc' : (p35C (2 * n + 2) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hc2
    have hm := mul_nonneg (Nat.cast_nonneg (p35C (2 * n + 2)) : (0 : ℝ) ≤ _)
      (by linarith [p35_s_le] : (0 : ℝ) ≤ 3 / 2 - Real.sqrt 2)
    push_cast at b1
    nlinarith [p35_s_le, p35_s_ge, hm, b1, hc']
  have hm := Nat.find_spec hex
  have c0 : p35C 0 = 0 := Nat.count_zero _
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, c0] at hm
    omega
  obtain ⟨p, hp⟩ : ∃ p, Nat.find hex = p + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hlt : ¬ n ≤ p35C p := Nat.find_min hex (by omega : p < Nat.find hex)
  rw [hp] at hm
  have hsucc := p35_C_succ p
  by_cases hw : W p = 0
  · rw [if_pos hw] at hsucc
    exact ⟨p, hw, by omega⟩
  · rw [if_neg hw] at hsucc
    omega

theorem p35_a (n : ℕ) (hn : 1 ≤ n) :
    -Real.sqrt 2 ≤ Real.sqrt 2 * (n : ℝ) - (a n : ℝ) ∧
    Real.sqrt 2 * (n : ℝ) - (a n : ℝ) ≤ 4 - 2 * Real.sqrt 2 := by
  obtain ⟨p, hw, hc⟩ := p35_surj n hn
  have ha : a n = p + 1 := by
    rw [← hc]
    exact p35_a_of p hw
  have hb := p35_bnd (p + 1)
  have hsucc := p35_C_succ p
  rw [if_pos hw, hc] at hsucc
  rw [hsucc] at hb
  rw [ha]
  exact hb

end A289036Corrected

open OMA.S_oeis_a289036 A289036Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a289036.main := by
  have h1 := p35_s_ge
  have h2 := p35_s_le
  constructor
  · have hlo : Filter.Tendsto (fun n : ℕ => Real.sqrt 2 - 2 / (n : ℝ)) Filter.atTop
        (nhds (Real.sqrt 2)) := by
      have h3 := (tendsto_const_nhds (x := Real.sqrt 2)).sub
        (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
      rwa [sub_zero] at h3
    have hhi : Filter.Tendsto (fun n : ℕ => Real.sqrt 2 + 2 / (n : ℝ)) Filter.atTop
        (nhds (Real.sqrt 2)) := by
      have h3 := (tendsto_const_nhds (x := Real.sqrt 2)).add
        (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
      rwa [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      obtain ⟨d1, d2⟩ := p35_a n hn
      have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have e : (Real.sqrt 2 - 2 / (n : ℝ)) * (n : ℝ) = Real.sqrt 2 * (n : ℝ) - 2 := by
        field_simp
      rw [le_div_iff₀ hpos, e]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      obtain ⟨d1, d2⟩ := p35_a n hn
      have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have e : (Real.sqrt 2 + 2 / (n : ℝ)) * (n : ℝ) = Real.sqrt 2 * (n : ℝ) + 2 := by
        field_simp
      rw [div_le_iff₀ hpos, e]
      linarith
  · intro n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    obtain ⟨d1, d2⟩ := p35_a n (by omega)
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hm := mul_nonneg (sub_nonneg.mpr h3) (by linarith : (0 : ℝ) ≤ Real.sqrt 2 - 1)
    have u1 : (a n : ℝ) / n < Real.sqrt 2 + 1 := by
      rw [div_lt_iff₀ hpos]
      linarith
    have u2 : 1 < (a n : ℝ) / n := by
      rw [lt_div_iff₀ hpos]
      linarith
    constructor
    · linarith
    · linarith

