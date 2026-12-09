import OMAStatements.S_oeis_a288225

import Mathlib

/-!
# OEIS A288225: a(n)/n -> m = 2 + phi, and -1 < m - a(n)/n < 1 for n >= 3

Blocks A = 00, B = 10, C = 010 with the morphism A -> BA, B -> C, C -> AB; h = #A - phi #B + #C is multiplied by
(1 - sqrt 5)/2 on images, which gives m n - 7/2 <= a(n) <= m n + 5/2 with m = (5 + sqrt 5)/2.
-/

namespace A288225Corrected
open OMA.S_oeis_a288225

inductive p43I (s : ℝ) : ℝ → List ℕ → Prop
  | tE (H : ℝ) : (1 - s) / 2 ≤ H → H ≤ 1 → p43I s H []
  | tA (H : ℝ) (l : List ℕ) : -2 ≤ H → H ≤ (s - 1) / 2 → p43I s (H + 1) l →
      p43I s H (0 :: 0 :: l)
  | tB (H : ℝ) (l : List ℕ) : (s - 3) / 2 ≤ H → H ≤ (1 + s) / 2 →
      p43I s (H - (1 + s) / 2) l → p43I s H (1 :: 0 :: l)
  | tC (H : ℝ) (l : List ℕ) : -1 ≤ H → H ≤ s - 2 → p43I s (H + 1) l →
      p43I s H (0 :: 1 :: 0 :: l)

theorem p43_sA (l : List ℕ) : step (0 :: 0 :: l) = 1 :: 0 :: 0 :: 0 :: step l := rfl

theorem p43_sB (l : List ℕ) : step (1 :: 0 :: l) = 0 :: 1 :: 0 :: step l := rfl

theorem p43_sC (l : List ℕ) : step (0 :: 1 :: 0 :: l) = 0 :: 0 :: 1 :: 0 :: step l := rfl

theorem p43_sE : step ([] : List ℕ) = [] := rfl

theorem p43_mul (s H lo hi : ℝ) (h1 : 1 ≤ s) (hlo : lo ≤ H) (hhi : H ≤ hi) :
    (1 - s) / 2 * hi ≤ (1 - s) / 2 * H ∧ (1 - s) / 2 * H ≤ (1 - s) / 2 * lo := by
  have hn : (1 - s) / 2 ≤ 0 := by linarith
  exact ⟨mul_le_mul_of_nonpos_left hhi hn, mul_le_mul_of_nonpos_left hlo hn⟩

theorem p43_cl (s : ℝ) (hs : s * s = 5) (h1 : 2 ≤ s) (h2 : s ≤ 3) (H : ℝ) (l : List ℕ)
    (h : p43I s H l) : p43I s ((1 - s) / 2 * H) (step l) := by
  induction h with
  | tE H hlo hhi =>
    obtain ⟨u1, u2⟩ := p43_mul s H _ _ (by linarith) hlo hhi
    rw [p43_sE]
    exact p43I.tE _ (by linarith) (by linarith)
  | tA H l hlo hhi _ ih =>
    obtain ⟨u1, u2⟩ := p43_mul s H _ _ (by linarith) hlo hhi
    rw [p43_sA]
    have e : (1 - s) / 2 * H - (1 + s) / 2 + 1 = (1 - s) / 2 * (H + 1) := by ring
    refine p43I.tB _ _ (by linarith) (by linarith) (p43I.tA _ _ (by linarith) (by linarith) ?_)
    rw [e]
    exact ih
  | tB H l hlo hhi _ ih =>
    obtain ⟨u1, u2⟩ := p43_mul s H _ _ (by linarith) hlo hhi
    rw [p43_sB]
    have e : (1 - s) / 2 * H + 1 = (1 - s) / 2 * (H - (1 + s) / 2) := by
      linear_combination (-1 / 4) * hs
    refine p43I.tC _ _ (by linarith) (by linarith) ?_
    rw [e]
    exact ih
  | tC H l hlo hhi _ ih =>
    obtain ⟨u1, u2⟩ := p43_mul s H _ _ (by linarith) hlo hhi
    rw [p43_sC]
    have e : (1 - s) / 2 * H + 1 - (1 + s) / 2 = (1 - s) / 2 * (H + 1) := by ring
    refine p43I.tA _ _ (by linarith) (by linarith) (p43I.tB _ _ (by linarith) (by linarith) ?_)
    rw [e]
    exact ih

theorem p43_step_app (s H : ℝ) (u : List ℕ) (h : p43I s H u) :
    ∀ t : List ℕ, step (u ++ t) = step u ++ step t := by
  induction h with
  | tE H hlo hhi =>
    intro t
    rfl
  | tA H l hlo hhi _ ih =>
    intro t
    show step (0 :: 0 :: (l ++ t)) = step (0 :: 0 :: l) ++ step t
    rw [p43_sA, p43_sA, ih t]
    rfl
  | tB H l hlo hhi _ ih =>
    intro t
    show step (1 :: 0 :: (l ++ t)) = step (1 :: 0 :: l) ++ step t
    rw [p43_sB, p43_sB, ih t]
    rfl
  | tC H l hlo hhi _ ih =>
    intro t
    show step (0 :: 1 :: 0 :: (l ++ t)) = step (0 :: 1 :: 0 :: l) ++ step t
    rw [p43_sC, p43_sC, ih t]
    rfl

theorem p43_step_len (s H : ℝ) (u : List ℕ) (h : p43I s H u) :
    4 * u.length ≤ 3 * (step u).length := by
  induction h with
  | tE H hlo hhi => exact Nat.le_refl 0
  | tA H l hlo hhi _ ih =>
    rw [p43_sA]
    simp only [List.length_cons]
    omega
  | tB H l hlo hhi _ ih =>
    rw [p43_sB]
    simp only [List.length_cons]
    omega
  | tC H l hlo hhi _ ih =>
    rw [p43_sC]
    simp only [List.length_cons]
    omega

theorem p43_s_sq : Real.sqrt 5 * Real.sqrt 5 = 5 :=
  Real.mul_self_sqrt (by norm_num)

theorem p43_s_ge : 223 / 100 ≤ Real.sqrt 5 := by
  by_contra h
  have h2 : Real.sqrt 5 ≤ 223 / 100 := (not_le.mp h).le
  linarith [p43_s_sq, mul_nonneg (Real.sqrt_nonneg 5) (sub_nonneg.mpr h2)]

theorem p43_s_le : Real.sqrt 5 ≤ 2237 / 1000 := by
  nlinarith [Real.sqrt_nonneg 5, p43_s_sq, mul_self_nonneg (Real.sqrt 5 - 2237 / 1000)]

theorem p43_it (k : ℕ) : p43I (Real.sqrt 5) 0 (iter k) := by
  have h1 := p43_s_ge
  have h2 := p43_s_le
  induction k with
  | zero =>
    exact p43I.tA 0 [] (by linarith) (by linarith) (p43I.tE _ (by linarith) (by linarith))
  | succ k ih =>
    have h := p43_cl (Real.sqrt 5) p43_s_sq (by linarith) (by linarith) 0 (iter k) ih
    rw [mul_zero] at h
    exact h

theorem p43_iter_len (k : ℕ) : k + 2 ≤ (iter k).length := by
  induction k with
  | zero => exact Nat.le_refl 2
  | succ k ih =>
    have h := p43_step_len _ _ _ (p43_it k)
    show k + 1 + 2 ≤ (step (iter k)).length
    omega

theorem p43_pre3 (k : ℕ) : iter k <+: iter (k + 3) := by
  induction k with
  | zero => exact ⟨[1, 0, 0, 1, 0, 1, 0, 0, 0], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    show step (iter k) <+: step (iter (k + 3))
    rw [← ht, p43_step_app _ _ _ (p43_it k)]
    exact List.prefix_append _ _

def p43c (k : ℕ) : List ℕ := iter (3 * k + 2)

theorem p43_c_len (k : ℕ) : k + 4 ≤ (p43c k).length := by
  have h := p43_iter_len (3 * k + 2)
  unfold p43c
  omega

theorem p43_c_pre (k : ℕ) : p43c k <+: p43c (k + 1) := by
  have e : 3 * (k + 1) + 2 = 3 * k + 2 + 3 := by omega
  unfold p43c
  rw [e]
  exact p43_pre3 _

theorem p43_c_pre_add (k d : ℕ) : p43c k <+: p43c (k + d) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (p43_c_pre (k + d))

theorem p43_getD_prefix (i : ℕ) (l1 l2 : List ℕ) (hp : l1 <+: l2) (hi : i < l1.length) :
    l1.getD i 0 = l2.getD i 0 := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.getD_append _ _ _ _ hi]

theorem p43_W_c (i : ℕ) : W i = (p43c i).getD i 0 := rfl

theorem p43_W_eq (i k : ℕ) (h : i < (p43c k).length) : W i = (p43c k).getD i 0 := by
  rw [p43_W_c]
  have hl := p43_c_len i
  have hlen : i < (p43c i).length := by omega
  rcases le_total i k with hk | hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact p43_getD_prefix _ _ _ (p43_c_pre_add _ _) hlen
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have hp := p43_c_pre_add k d
    rw [← hd] at hp
    exact (p43_getD_prefix _ _ _ hp h).symm

def p43C (q : ℕ) : ℕ := Nat.count (fun i => W i = 1) q

def p43z : List ℕ → ℕ
  | [] => 0
  | x :: t => (if x = 1 then 1 else 0) + p43z t

theorem p43_C_succ (q : ℕ) : p43C (q + 1) = p43C q + if W q = 1 then 1 else 0 := by
  unfold p43C
  rw [Nat.count_succ]

theorem p43_C_add (l : List ℕ) : ∀ q : ℕ, (∀ j, j < l.length → W (q + j) = l.getD j 0) →
    p43C (q + l.length) = p43C q + p43z l := by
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
    rw [e, ih (q + 1) ht, p43_C_succ, h0]
    exact Nat.add_assoc _ _ _

theorem p43_C_take (m k : ℕ) (h : m ≤ (p43c k).length) :
    p43C m = p43z ((p43c k).take m) := by
  have hl : ((p43c k).take m).length = m := by
    rw [List.length_take]
    omega
  have h1 := p43_C_add ((p43c k).take m) 0 (by
    intro j hj
    rw [Nat.zero_add, p43_getD_prefix j _ _ (List.take_prefix m (p43c k)) hj]
    exact p43_W_eq j k (by omega))
  have c0 : p43C 0 = 0 := Nat.count_zero _
  rw [hl, Nat.zero_add, c0, Nat.zero_add] at h1
  exact h1

theorem p43_a_of (p : ℕ) (h : W p = 1) : a (p43C p + 1) = p + 1 := by
  unfold a p43C
  rw [Nat.add_sub_cancel, Nat.nth_count (p := fun i => W i = 1) h]

noncomputable def p43g (s : ℝ) (l : List ℕ) : ℝ :=
  (5 + s) / 2 * (p43z l : ℝ) - (l.length : ℝ)

theorem p43g_nil (s : ℝ) : p43g s [] = 0 := by
  show (5 + s) / 2 * ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 0
  push_cast
  ring

theorem p43g_0 (s : ℝ) (l : List ℕ) : p43g s (0 :: l) = -1 + p43g s l := by
  show (5 + s) / 2 * (((if (0 : ℕ) = 1 then 1 else 0) + p43z l : ℕ) : ℝ) -
      ((l.length + 1 : ℕ) : ℝ) =
    -1 + ((5 + s) / 2 * (p43z l : ℝ) - (l.length : ℝ))
  rw [if_neg (by omega)]
  push_cast
  ring

theorem p43g_1 (s : ℝ) (l : List ℕ) : p43g s (1 :: l) = (3 + s) / 2 + p43g s l := by
  show (5 + s) / 2 * (((if (1 : ℕ) = 1 then 1 else 0) + p43z l : ℕ) : ℝ) -
      ((l.length + 1 : ℕ) : ℝ) =
    (3 + s) / 2 + ((5 + s) / 2 * (p43z l : ℝ) - (l.length : ℝ))
  rw [if_pos rfl]
  push_cast
  ring

theorem p43_list (s : ℝ) (hs : s * s = 5) (h1 : 11 / 5 ≤ s) (h2 : s ≤ 9 / 4) (H : ℝ)
    (l : List ℕ) (h : p43I s H l) :
    ∀ n : ℕ, -5 / 2 ≤ (s - 3) / 2 * H + p43g s ((step l).take n) ∧
      (s - 3) / 2 * H + p43g s ((step l).take n) ≤ 7 / 2 := by
  induction h with
  | tE H hlo hhi =>
    intro n
    have m1 := mul_nonneg (sub_nonneg.mpr hlo) (by linarith : (0 : ℝ) ≤ 3 - s)
    have m2 := mul_nonneg (sub_nonneg.mpr hhi) (by linarith : (0 : ℝ) ≤ 3 - s)
    have e : (step ([] : List ℕ)).take n = [] := List.take_nil
    rw [e, p43g_nil, add_zero]
    constructor <;> linarith
  | tA H l hlo hhi _ ih =>
    intro n
    have m1 := mul_nonneg (sub_nonneg.mpr hlo) (by linarith : (0 : ℝ) ≤ 3 - s)
    have m2 := mul_nonneg (sub_nonneg.mpr hhi) (by linarith : (0 : ℝ) ≤ 3 - s)
    rw [p43_sA]
    rcases n with _ | _ | _ | _ | n
    · rw [List.take_zero, p43g_nil]
      constructor <;> linarith
    · simp only [List.take_succ_cons, List.take_zero, p43g_1, p43g_nil]
      constructor <;> linarith
    · simp only [List.take_succ_cons, List.take_zero, p43g_0, p43g_1, p43g_nil]
      constructor <;> linarith
    · simp only [List.take_succ_cons, List.take_zero, p43g_0, p43g_1, p43g_nil]
      constructor <;> linarith
    · have hn := ih n
      simp only [List.take_succ_cons, p43g_0, p43g_1]
      constructor <;> linarith [hn.1, hn.2]
  | tB H l hlo hhi _ ih =>
    intro n
    have m1 := mul_nonneg (sub_nonneg.mpr hlo) (by linarith : (0 : ℝ) ≤ 3 - s)
    have m2 := mul_nonneg (sub_nonneg.mpr hhi) (by linarith : (0 : ℝ) ≤ 3 - s)
    rw [p43_sB]
    rcases n with _ | _ | _ | n
    · rw [List.take_zero, p43g_nil]
      constructor <;> linarith
    · simp only [List.take_succ_cons, List.take_zero, p43g_0, p43g_nil]
      constructor <;> linarith
    · simp only [List.take_succ_cons, List.take_zero, p43g_0, p43g_1, p43g_nil]
      constructor <;> linarith
    · have hn := ih n
      simp only [List.take_succ_cons, p43g_0, p43g_1]
      constructor <;> linarith [hn.1, hn.2]
  | tC H l hlo hhi _ ih =>
    intro n
    have m1 := mul_nonneg (sub_nonneg.mpr hlo) (by linarith : (0 : ℝ) ≤ 3 - s)
    have m2 := mul_nonneg (sub_nonneg.mpr hhi) (by linarith : (0 : ℝ) ≤ 3 - s)
    rw [p43_sC]
    rcases n with _ | _ | _ | _ | n
    · rw [List.take_zero, p43g_nil]
      constructor <;> linarith
    · simp only [List.take_succ_cons, List.take_zero, p43g_0, p43g_nil]
      constructor <;> linarith
    · simp only [List.take_succ_cons, List.take_zero, p43g_0, p43g_nil]
      constructor <;> linarith
    · simp only [List.take_succ_cons, List.take_zero, p43g_0, p43g_1, p43g_nil]
      constructor <;> linarith
    · have hn := ih n
      simp only [List.take_succ_cons, p43g_0, p43g_1]
      constructor <;> linarith [hn.1, hn.2]

theorem p43_c_inv (k n : ℕ) :
    -5 / 2 ≤ p43g (Real.sqrt 5) ((p43c k).take n) ∧
      p43g (Real.sqrt 5) ((p43c k).take n) ≤ 7 / 2 := by
  have h := p43_list (Real.sqrt 5) p43_s_sq (by linarith [p43_s_ge]) (by linarith [p43_s_le]) 0
    (iter (3 * k + 1)) (p43_it (3 * k + 1)) n
  rw [mul_zero, zero_add] at h
  exact h

theorem p43_bnd (m : ℕ) :
    -5 / 2 ≤ (5 + Real.sqrt 5) / 2 * (p43C m : ℝ) - (m : ℝ) ∧
    (5 + Real.sqrt 5) / 2 * (p43C m : ℝ) - (m : ℝ) ≤ 7 / 2 := by
  have hl := p43_c_len m
  have hle : m ≤ (p43c m).length := by omega
  have h := p43_c_inv m m
  unfold p43g at h
  rw [← p43_C_take m m hle, List.length_take, Nat.min_eq_left hle] at h
  exact h

theorem p43_surj (n : ℕ) (hn : 1 ≤ n) : ∃ p, W p = 1 ∧ p43C p + 1 = n := by
  have hex : ∃ m, n ≤ p43C m := by
    refine ⟨4 * n + 4, ?_⟩
    obtain ⟨b1, _⟩ := p43_bnd (4 * n + 4)
    by_contra hc
    have hc2 : p43C (4 * n + 4) + 1 ≤ n := by omega
    have hc' : (p43C (4 * n + 4) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hc2
    have hm1 := mul_nonneg (Nat.cast_nonneg (p43C (4 * n + 4)) : (0 : ℝ) ≤ _)
      (by linarith [p43_s_le] : (0 : ℝ) ≤ 9 / 4 - Real.sqrt 5)
    push_cast at b1
    linarith
  have hm := Nat.find_spec hex
  have c0 : p43C 0 = 0 := Nat.count_zero _
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, c0] at hm
    omega
  obtain ⟨p, hp⟩ : ∃ p, Nat.find hex = p + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hlt : ¬ n ≤ p43C p := Nat.find_min hex (by omega : p < Nat.find hex)
  rw [hp] at hm
  have hsucc := p43_C_succ p
  by_cases hw : W p = 1
  · rw [if_pos hw] at hsucc
    exact ⟨p, hw, by omega⟩
  · rw [if_neg hw] at hsucc
    omega

theorem p43_a (n : ℕ) (hn : 1 ≤ n) :
    -5 / 2 ≤ (5 + Real.sqrt 5) / 2 * (n : ℝ) - (a n : ℝ) ∧
    (5 + Real.sqrt 5) / 2 * (n : ℝ) - (a n : ℝ) ≤ 7 / 2 := by
  obtain ⟨p, hw, hc⟩ := p43_surj n hn
  have ha : a n = p + 1 := by
    rw [← hc]
    exact p43_a_of p hw
  have hb := p43_bnd (p + 1)
  have hsucc := p43_C_succ p
  rw [if_pos hw, hc] at hsucc
  rw [hsucc] at hb
  rw [ha]
  exact hb

theorem p43_c1 : p43c 1 = [0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0,
    1, 0, 1, 0, 0, 0] := rfl

theorem p43_W_9 : W 9 = 1 := by
  have h := p43_W_eq 9 1 (by rw [p43_c1]; exact (by omega : 9 < 29))
  rw [p43_c1] at h
  rw [h]
  rfl

theorem p43_C_9 : p43C 9 = 2 := by
  have h := p43_C_take 9 1 (by rw [p43_c1]; exact (by omega : 9 ≤ 29))
  rw [p43_c1] at h
  rw [h]
  rfl

theorem p43_a_3 : a 3 = 10 := by
  have h := p43_a_of 9 p43_W_9
  rw [p43_C_9] at h
  exact h

end A288225Corrected

open OMA.S_oeis_a288225 A288225Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a288225.main := by
  have h1 := p43_s_ge
  have h2 := p43_s_le
  refine ⟨(5 + Real.sqrt 5) / 2, ⟨?_, ?_⟩, ?_, ?_⟩
  · have e : (3.61 : ℝ) = 361 / 100 := by norm_num
    rw [e]
    linarith
  · have e : (3.62 : ℝ) = 362 / 100 := by norm_num
    rw [e]
    linarith
  · have hlo : Filter.Tendsto (fun n : ℕ => (5 + Real.sqrt 5) / 2 - 4 / (n : ℝ)) Filter.atTop
        (nhds ((5 + Real.sqrt 5) / 2)) := by
      have h3 := (tendsto_const_nhds (x := (5 + Real.sqrt 5) / 2)).sub
        (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ))
      rwa [sub_zero] at h3
    have hhi : Filter.Tendsto (fun n : ℕ => (5 + Real.sqrt 5) / 2 + 4 / (n : ℝ)) Filter.atTop
        (nhds ((5 + Real.sqrt 5) / 2)) := by
      have h3 := (tendsto_const_nhds (x := (5 + Real.sqrt 5) / 2)).add
        (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ))
      rwa [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      obtain ⟨d1, d2⟩ := p43_a n hn
      have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have e : ((5 + Real.sqrt 5) / 2 - 4 / (n : ℝ)) * (n : ℝ) =
          (5 + Real.sqrt 5) / 2 * (n : ℝ) - 4 := by
        field_simp
      rw [le_div_iff₀ hpos, e]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      obtain ⟨d1, d2⟩ := p43_a n hn
      have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have e : ((5 + Real.sqrt 5) / 2 + 4 / (n : ℝ)) * (n : ℝ) =
          (5 + Real.sqrt 5) / 2 * (n : ℝ) + 4 := by
        field_simp
      rw [div_le_iff₀ hpos, e]
      linarith
  · intro n hn
    rcases (by omega : n = 3 ∨ 4 ≤ n) with rfl | h4
    · rw [p43_a_3]
      push_cast
      constructor <;> linarith
    · have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      obtain ⟨d1, d2⟩ := p43_a n (by omega)
      have h3 : (4 : ℝ) ≤ n := by exact_mod_cast h4
      have u1 : (a n : ℝ) / n < (5 + Real.sqrt 5) / 2 + 1 := by
        rw [div_lt_iff₀ hpos]
        linarith
      have u2 : (5 + Real.sqrt 5) / 2 - 1 < (a n : ℝ) / n := by
        rw [lt_div_iff₀ hpos]
        linarith
      constructor
      · linarith
      · linarith

