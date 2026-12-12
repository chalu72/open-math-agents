import OMAStatements.S_oeis_a289075

import Mathlib

/-!
# OEIS A289075: a(n)/n -> m = 1.9497..., and -1 < m - a(n)/n < -1 + m for n >= 3

Seven blocks with a substitution; a non-increasing block potential gives the bounds; m = beta^3 - beta with beta the
dominant root of t^4 - t^3 - t^2 + t - 1; a weighted max-norm growing slower than the number of zeros gives the limit.
-/

namespace A289075Corrected
open OMA.S_oeis_a289075 Filter Topology

theorem q6_s00 (l : List ℕ) : step (0 :: 0 :: l) = 0 :: 0 :: 1 :: 0 :: step l := by
  rw [step]

theorem q6_s01 (l : List ℕ) : step (0 :: 1 :: l) = 0 :: 1 :: 1 :: step l := by
  rw [step]

theorem q6_s10 (l : List ℕ) : step (1 :: 0 :: l) = 1 :: 0 :: 0 :: step l := by
  rw [step]

theorem q6_s11 (l : List ℕ) : step (1 :: 1 :: l) = 1 :: step (1 :: l) := by
  rw [step] <;> (intros; simp_all)

theorem q6_one (c : ℕ) : step [c] = [c] := by
  rw [step] <;> (intros; simp_all) <;> rfl

theorem q6_cls (c b : ℕ) (l : List ℕ) : (c = 0 ∧ b = 0) ∨ (c = 0 ∧ b = 1) ∨ (c = 1 ∧ b = 0) ∨
    step (c :: b :: l) = c :: step (b :: l) := by
  rcases c with _ | _ | c <;> rcases b with _ | _ | b
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  all_goals first
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr (by rw [step] <;> (intros; simp_all))))

theorem q6_pc (c : ℕ) {l1 l2 : List ℕ} (h : l1 <+: l2) : c :: l1 <+: c :: l2 := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t, rfl⟩

theorem q6_head (c : ℕ) (v : List ℕ) : [c] <+: step (c :: v) := by
  rcases v with _ | ⟨b, v⟩
  · rw [q6_one]
  · rcases q6_cls c b v with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
    · rw [q6_s00]; exact ⟨_, rfl⟩
    · rw [q6_s01]; exact ⟨_, rfl⟩
    · rw [q6_s10]; exact ⟨_, rfl⟩
    · rw [h]; exact ⟨_, rfl⟩

theorem q6_mono : ∀ (N : ℕ) (w v : List ℕ), w.length ≤ N → step w <+: step (w ++ v) := by
  intro N
  induction N with
  | zero =>
    intro w v hw
    have hw0 : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst hw0
    rw [step]
    exact List.nil_prefix
  | succ N ih =>
    intro w v hw
    rcases w with _ | ⟨c, w⟩
    · rw [step]
      exact List.nil_prefix
    · rcases w with _ | ⟨b, w⟩
      · rw [q6_one]
        exact q6_head c v
      · simp only [List.length_cons] at hw
        simp only [List.cons_append]
        rcases q6_cls c b w with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h1
        · rw [q6_s00, q6_s00]
          exact q6_pc 0 (q6_pc 0 (q6_pc 1 (q6_pc 0 (ih w v (by omega)))))
        · rw [q6_s01, q6_s01]
          exact q6_pc 0 (q6_pc 1 (q6_pc 1 (ih w v (by omega))))
        · rw [q6_s10, q6_s10]
          exact q6_pc 1 (q6_pc 0 (q6_pc 0 (ih w v (by omega))))
        · rcases q6_cls c b (w ++ v) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h2
          · rw [q6_s00, q6_s00]
            exact q6_pc 0 (q6_pc 0 (q6_pc 1 (q6_pc 0 (ih w v (by omega)))))
          · rw [q6_s01, q6_s01]
            exact q6_pc 0 (q6_pc 1 (q6_pc 1 (ih w v (by omega))))
          · rw [q6_s10, q6_s10]
            exact q6_pc 1 (q6_pc 0 (q6_pc 0 (ih w v (by omega))))
          · rw [h1, h2]
            have := ih (b :: w) v (by simp only [List.length_cons]; omega)
            simp only [List.cons_append] at this
            exact q6_pc c this

theorem q6_slen : ∀ (N : ℕ) (w : List ℕ), w.length ≤ N → w.length ≤ (step w).length := by
  intro N
  induction N with
  | zero =>
    intro w hw
    have hw0 : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst hw0
    exact Nat.zero_le _
  | succ N ih =>
    intro w hw
    rcases w with _ | ⟨c, w⟩
    · exact Nat.zero_le _
    · rcases w with _ | ⟨b, w⟩
      · rw [q6_one]
      · simp only [List.length_cons] at hw
        rcases q6_cls c b w with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h1
        · rw [q6_s00]
          have := ih w (by omega)
          simp only [List.length_cons]
          omega
        · rw [q6_s01]
          have := ih w (by omega)
          simp only [List.length_cons]
          omega
        · rw [q6_s10]
          have := ih w (by omega)
          simp only [List.length_cons]
          omega
        · rw [h1]
          have := ih (b :: w) (by simp only [List.length_cons]; omega)
          simp only [List.length_cons] at this ⊢
          omega

theorem q6_it00 : ∀ k : ℕ, ∃ l, iter k = 0 :: 0 :: l ∧ k ≤ l.length := by
  intro k
  induction k with
  | zero => exact ⟨[], rfl, le_refl _⟩
  | succ k ih =>
    obtain ⟨l, hl, hk⟩ := ih
    refine ⟨1 :: 0 :: step l, ?_, ?_⟩
    · show step (iter k) = _
      rw [hl, q6_s00]
    · have := q6_slen l.length l (le_refl _)
      simp only [List.length_cons]
      omega

inductive q6B
  | A
  | B
  | C
  | D
  | E
  | F
  | G

def q6bw : q6B → List ℕ
  | .A => [1]
  | .B => [1, 0, 1]
  | .C => [1, 0, 0, 1]
  | .D => [1, 0, 0, 0, 1]
  | .E => [1, 0, 0, 1, 0, 1]
  | .F => [1, 0, 0, 0, 0, 1, 0, 1]
  | .G => [1, 0, 0, 0, 0, 1, 0, 0, 1]

def q6enc : List q6B → List ℕ
  | [] => []
  | c :: u => q6bw c ++ q6enc u

def q6s1 : q6B → List q6B
  | .A => [.A]
  | .B => [.C]
  | .C => [.D, .A]
  | .D => [.F]
  | .E => [.D, .B, .A]
  | .F => [.G, .B, .A]
  | .G => [.G, .E]

def q6sig : List q6B → List q6B
  | [] => []
  | c :: u => q6s1 c ++ q6sig u

def q6V : ℕ → List q6B
  | 0 => []
  | k + 1 => .A :: .D :: .E :: q6sig (q6V k)

def q6H : List ℕ := [0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1]

theorem q6_enc_app (u v : List q6B) : q6enc (u ++ v) = q6enc u ++ q6enc v := by
  induction u with
  | nil => rfl
  | cons c u ih => simp only [List.cons_append, q6enc, ih, List.append_assoc]

theorem q6_sig_app (u v : List q6B) : q6sig (u ++ v) = q6sig u ++ q6sig v := by
  induction u with
  | nil => rfl
  | cons c u ih => simp only [List.cons_append, q6sig, ih, List.append_assoc]

theorem q6_step_blk (c : q6B) (w : List ℕ) :
    step (q6bw c ++ 1 :: w) = q6enc (q6s1 c) ++ step (1 :: w) := by
  cases c <;> simp only [q6bw, q6s1, q6enc, List.cons_append, List.nil_append, List.append_nil,
    q6_s00, q6_s01, q6_s10, q6_s11]

theorem q6_seed (w : List ℕ) :
    step (q6H ++ 1 :: w) = q6H ++ (q6enc [.A, .D, .E] ++ step (1 :: w)) := by
  simp only [q6H, q6bw, q6enc, List.cons_append, List.nil_append, List.append_nil,
    q6_s00, q6_s01, q6_s10, q6_s11]

theorem q6_enc1 (u : List q6B) : ∃ r, q6enc u ++ [1] = 1 :: r := by
  rcases u with _ | ⟨c, u⟩
  · exact ⟨[], rfl⟩
  · cases c <;> exact ⟨_, rfl⟩

theorem q6_step_enc (u : List q6B) : step (q6enc u ++ [1]) = q6enc (q6sig u) ++ [1] := by
  induction u with
  | nil => exact q6_one 1
  | cons c u ih =>
    obtain ⟨r, hr⟩ := q6_enc1 u
    rw [q6enc, List.append_assoc, hr, q6_step_blk, ← hr, ih, q6sig, q6_enc_app,
      List.append_assoc]

def q6P (k : ℕ) : List ℕ := q6H ++ (q6enc (q6V k) ++ [1])

theorem q6_P_succ (k : ℕ) : step (q6P k) = q6P (k + 1) := by
  obtain ⟨r, hr⟩ := q6_enc1 (q6V k)
  unfold q6P
  rw [hr, q6_seed, ← hr, q6_step_enc]
  have e : q6V (k + 1) = [.A, .D, .E] ++ q6sig (q6V k) := rfl
  rw [e, q6_enc_app, List.append_assoc]

theorem q6_iter_pre (k : ℕ) : iter k <+: q6P k := by
  induction k with
  | zero => exact ⟨[1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    show step (iter k) <+: q6P (k + 1)
    rw [← q6_P_succ]
    have h1 := q6_mono (iter k).length (iter k) t (le_refl _)
    rw [ht] at h1
    exact h1

theorem q6_sig_len (u : List q6B) : u.length ≤ (q6sig u).length := by
  induction u with
  | nil => exact le_refl _
  | cons c u ih =>
    rw [q6sig, List.length_append, List.length_cons]
    cases c <;> simp only [q6s1, List.length_cons, List.length_nil] <;> omega

theorem q6_V_pre (k : ℕ) : ∃ t, q6V (k + 1) = q6V k ++ t ∧ t ≠ [] := by
  induction k with
  | zero => exact ⟨[.A, .D, .E], rfl, by simp⟩
  | succ k ih =>
    obtain ⟨t, ht, hne⟩ := ih
    refine ⟨q6sig t, ?_, ?_⟩
    · show .A :: .D :: .E :: q6sig (q6V (k + 1)) = (.A :: .D :: .E :: q6sig (q6V k)) ++ q6sig t
      rw [ht, q6_sig_app]
      rfl
    · intro h
      have := q6_sig_len t
      rw [h] at this
      simp only [List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at this
      exact hne this

theorem q6_P_pre (k : ℕ) : q6P k <+: q6P (k + 1) := by
  obtain ⟨t, ht, hne⟩ := q6_V_pre k
  obtain ⟨r, hr⟩ := q6_enc1 t
  unfold q6P
  rw [ht, q6_enc_app, List.append_assoc, hr]
  refine ⟨r, ?_⟩
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem q6_P_pre_add (k d : ℕ) : q6P k <+: q6P (k + d) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (q6_P_pre (k + d))

theorem q6_getD_prefix (i : ℕ) (l1 l2 : List ℕ) (hp : l1 <+: l2) (hi : i < l1.length) :
    l1.getD i 0 = l2.getD i 0 := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.getD_append _ _ _ _ hi]

theorem q6_W_P (i k : ℕ) (h : i < (q6P k).length) : W i = (q6P k).getD i 0 := by
  obtain ⟨l, hl, hk⟩ := q6_it00 (i + 1)
  have hlen : i < (iter (i + 1)).length := by rw [hl]; simp only [List.length_cons]; omega
  have h1 : W i = (q6P (i + 1)).getD i 0 :=
    q6_getD_prefix i _ _ (q6_iter_pre (i + 1)) hlen
  have hlen2 : i < (q6P (i + 1)).length :=
    lt_of_lt_of_le hlen (q6_iter_pre (i + 1)).length_le
  rw [h1]
  rcases le_total (i + 1) k with hk | hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact q6_getD_prefix _ _ _ (q6_P_pre_add _ _) hlen2
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have hp := q6_P_pre_add k d
    rw [← hd] at hp
    exact (q6_getD_prefix _ _ _ hp h).symm

theorem q6_W_eq (i k : ℕ) (l : List ℕ) (hl : l <+: q6H ++ q6enc (q6V k)) (h : i < l.length) :
    W i = l.getD i 0 := by
  have hp : l <+: q6P k := by
    unfold q6P
    rw [← List.append_assoc]
    exact hl.trans (List.prefix_append _ _)
  rw [q6_W_P i k (lt_of_lt_of_le h hp.length_le), q6_getD_prefix i _ _ hp h]

def q6C (q : ℕ) : ℕ := Nat.count (fun i => W i = 0) q

def q6zl : List ℕ → ℕ
  | [] => 0
  | c :: t => (if c = 0 then 1 else 0) + q6zl t

theorem q6_C_succ (q : ℕ) : q6C (q + 1) = q6C q + if W q = 0 then 1 else 0 := by
  unfold q6C
  rw [Nat.count_succ]

theorem q6_C_add (l : List ℕ) : ∀ q : ℕ, (∀ j, j < l.length → W (q + j) = l.getD j 0) →
    q6C (q + l.length) = q6C q + q6zl l := by
  induction l with
  | nil =>
    intro q _
    rfl
  | cons c t ih =>
    intro q h
    have h0 : W q = c := h 0 (Nat.succ_pos _)
    have ht : ∀ j, j < t.length → W (q + 1 + j) = t.getD j 0 := by
      intro j hj
      have h2 := h (j + 1) (Nat.succ_lt_succ hj)
      rw [List.getD_cons_succ] at h2
      rw [← h2]
      congr 1
      omega
    have e : q + (c :: t).length = q + 1 + t.length := by
      rw [List.length_cons]
      omega
    rw [e, ih (q + 1) ht, q6_C_succ, h0]
    simp only [q6zl]
    omega

theorem q6_zl_app (u v : List ℕ) : q6zl (u ++ v) = q6zl u + q6zl v := by
  induction u with
  | nil => simp only [List.nil_append, q6zl, Nat.zero_add]
  | cons c u ih => simp only [List.cons_append, q6zl, ih]; omega

theorem q6_C_pre (k : ℕ) (l : List ℕ) (hl : l <+: q6H ++ q6enc (q6V k)) :
    q6C l.length = q6zl l := by
  have h1 := q6_C_add l 0 (by
    intro j hj
    rw [Nat.zero_add]
    exact q6_W_eq j k l hl hj)
  have c0 : q6C 0 = 0 := Nat.count_zero _
  rw [Nat.zero_add, c0, Nat.zero_add] at h1
  exact h1

def q6bl : q6B → ℕ
  | .A => 1
  | .B => 3
  | .C => 4
  | .D => 5
  | .E => 6
  | .F => 8
  | .G => 9

def q6bz : q6B → ℕ
  | .A => 0
  | .B => 1
  | .C => 2
  | .D => 3
  | .E => 3
  | .F => 5
  | .G => 6

def q6L (u : List q6B) : ℕ := (q6enc u).length

def q6Z (u : List q6B) : ℕ := q6zl (q6enc u)

theorem q6_L_cons (c : q6B) (u : List q6B) : q6L (c :: u) = q6bl c + q6L u := by
  unfold q6L
  rw [q6enc, List.length_append]
  cases c <;> rfl

theorem q6_Z_cons (c : q6B) (u : List q6B) : q6Z (c :: u) = q6bz c + q6Z u := by
  unfold q6Z
  rw [q6enc, q6_zl_app]
  cases c <;> rfl

theorem q6_L_app (u v : List q6B) : q6L (u ++ v) = q6L u + q6L v := by
  unfold q6L
  rw [q6_enc_app, List.length_append]

theorem q6_Z_app (u v : List q6B) : q6Z (u ++ v) = q6Z u + q6Z v := by
  unfold q6Z
  rw [q6_enc_app, q6_zl_app]

theorem q6_L_nil : q6L [] = 0 := rfl

theorem q6_Z_nil : q6Z [] = 0 := rfl

theorem q6_ZL (u : List q6B) : q6Z u ≤ q6L u := by
  induction u with
  | nil => exact le_refl _
  | cons c u ih =>
    rw [q6_Z_cons, q6_L_cons]
    cases c <;> simp only [q6bz, q6bl] <;> omega

theorem q6_Z_sig (u : List q6B) : 4 * q6Z u ≤ 3 * q6Z (q6sig u) := by
  induction u with
  | nil => exact le_refl _
  | cons c u ih =>
    rw [q6sig, q6_Z_app, q6_Z_cons]
    cases c <;> simp only [q6s1, q6bz, q6_Z_cons, q6_Z_nil] <;> omega

theorem q6_C_V (k : ℕ) (v : List q6B) (hv : v <+: q6V k) : q6C (19 + q6L v) = 12 + q6Z v := by
  have hp : q6H ++ q6enc v <+: q6H ++ q6enc (q6V k) := by
    obtain ⟨t, ht⟩ := hv
    rw [← ht, q6_enc_app, ← List.append_assoc]
    exact List.prefix_append _ _
  have h := q6_C_pre k _ hp
  rw [List.length_append, q6_zl_app] at h
  exact h

theorem q6_ZV (k : ℕ) : k ≤ q6Z (q6V k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    show k + 1 ≤ q6Z (.A :: .D :: .E :: q6sig (q6V k))
    rw [q6_Z_cons, q6_Z_cons, q6_Z_cons]
    have := q6_Z_sig (q6V k)
    simp only [q6bz]
    omega

theorem q6_inf : (Set.ofPred (fun i => W i = 0)).Infinite := by
  intro hf
  have h := Nat.count_le_card hf (19 + q6L (q6V (hf.toFinset.card)))
  have h2 := q6_C_V (hf.toFinset.card) _ (List.prefix_refl _)
  have h3 := q6_ZV (hf.toFinset.card)
  unfold q6C at h2
  omega

theorem q6_sand (k : ℕ) (v : List q6B) (c : q6B) (hv : v ++ [c] <+: q6V k) (n : ℕ)
    (h1 : 12 + q6Z v < n) (h2 : n ≤ 12 + q6Z (v ++ [c])) :
    20 + q6L v ≤ a n ∧ a n ≤ 19 + q6L (v ++ [c]) := by
  have hv' : v <+: q6V k := (List.prefix_append _ _).trans hv
  have c1 := q6_C_V k v hv'
  have c2 := q6_C_V k _ hv
  unfold q6C at c1 c2
  unfold a
  constructor
  · have := (Nat.count_le_iff_le_nth q6_inf).mp (show Nat.count (fun i => W i = 0) (19 + q6L v) ≤ n - 1
      by omega)
    omega
  · have := Nat.nth_lt_of_lt_count (show n - 1 < Nat.count (fun i => W i = 0) (19 + q6L (v ++ [c]))
      by omega)
    omega

def q6isS (s : List q6B) : Prop :=
  s = [] ∨ s = [.D] ∨ s = [.D, .B] ∨ s = [.G] ∨ s = [.G, .B]

theorem q6_take_s1 (c : q6B) (r : ℕ) (hr : r < (q6s1 c).length) : q6isS ((q6s1 c).take r) := by
  unfold q6isS
  cases c <;> simp only [q6s1, List.length_cons, List.length_nil] at hr <;> interval_cases r <;>
    simp [q6s1]

theorem q6_take_sig : ∀ (u : List q6B) (r : ℕ), ∃ n' s, n' ≤ u.length ∧ q6isS s ∧
    (q6sig u).take r = q6sig (u.take n') ++ s := by
  intro u
  induction u with
  | nil =>
    intro r
    refine ⟨0, [], le_refl _, Or.inl rfl, ?_⟩
    simp only [q6sig, List.take_nil, List.append_nil]
  | cons c u ih =>
    intro r
    rw [q6sig]
    rcases lt_or_ge r (q6s1 c).length with hr | hr
    · refine ⟨0, _, Nat.zero_le _, q6_take_s1 c r hr, ?_⟩
      rw [List.take_append_of_le_length hr.le, List.take_zero, q6sig, List.nil_append]
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
      obtain ⟨n', s, hn', hs, h⟩ := ih r'
      refine ⟨n' + 1, s, by simp only [List.length_cons]; omega, hs, ?_⟩
      rw [List.take_length_add_append, h, List.take_succ_cons, q6sig, List.append_assoc]

theorem q6_dec (k n : ℕ) : (n ≤ 3 ∧ (q6V (k + 1)).take n = [.A, .D, .E].take n) ∨
    ∃ n' s, n' ≤ (q6V k).length ∧ q6isS s ∧
      (q6V (k + 1)).take n = [.A, .D, .E] ++ (q6sig ((q6V k).take n') ++ s) := by
  rcases le_or_gt n 3 with h | h
  · left
    refine ⟨h, ?_⟩
    show (.A :: .D :: .E :: q6sig (q6V k)).take n = _
    interval_cases n <;> rfl
  · right
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
    obtain ⟨n', s, h1, h2, h3⟩ := q6_take_sig (q6V k) r
    refine ⟨n', s, h1, h2, ?_⟩
    show (.A :: .D :: .E :: q6sig (q6V k)).take (r + 3) = _
    rw [List.take_succ_cons, List.take_succ_cons, List.take_succ_cons, h3]
    rfl

def q6ps : q6B → ℤ
  | .A => 2
  | .B => 1
  | .C => -2
  | .D => -5
  | .E => -2
  | .F => -9
  | .G => -12

def q6psi : List q6B → ℤ
  | [] => 0
  | c :: u => q6ps c + q6psi u

theorem q6_psi_app (u v : List q6B) : q6psi (u ++ v) = q6psi u + q6psi v := by
  induction u with
  | nil => simp [q6psi]
  | cons c u ih => simp only [List.cons_append, q6psi, ih]; ring

theorem q6_psi_sig (u : List q6B) : q6psi (q6sig u) ≤ q6psi u := by
  induction u with
  | nil => exact le_refl _
  | cons c u ih =>
    rw [q6sig, q6_psi_app, q6psi]
    cases c <;> simp only [q6s1, q6psi, q6ps] <;> omega

theorem q6_psi_lin (u : List q6B) : 2 * (q6L u : ℤ) - 5 * (q6Z u : ℤ) ≤ q6psi u := by
  induction u with
  | nil => simp [q6psi, q6_L_nil, q6_Z_nil]
  | cons c u ih =>
    rw [q6_L_cons, q6_Z_cons, q6psi]
    push_cast
    cases c <;> simp only [q6bl, q6bz, q6ps] <;> push_cast <;> omega

theorem q6_psi_S (s : List q6B) (hs : q6isS s) : q6psi s ≤ 0 := by
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide

theorem q6_psi_V : ∀ k n, q6psi ((q6V k).take n) ≤ 2 := by
  intro k
  induction k with
  | zero => intro n; simp [q6V, q6psi]
  | succ k ih =>
    intro n
    rcases q6_dec k n with ⟨h, e⟩ | ⟨n', s, _, hs, e⟩
    · rw [e]
      interval_cases n <;> decide
    · rw [e, q6_psi_app, q6_psi_app]
      have h1 := q6_psi_sig ((q6V k).take n')
      have h2 := ih n'
      have h3 := q6_psi_S s hs
      have h4 : q6psi [.A, .D, .E] = -5 := rfl
      omega

theorem q6_split (n : ℕ) (hn : 13 ≤ n) : ∃ v c, v ++ [c] <+: q6V n ∧ 12 + q6Z v < n ∧
    n ≤ 12 + q6Z (v ++ [c]) := by
  have hex : ∃ j, n ≤ 12 + q6Z ((q6V n).take j) :=
    ⟨(q6V n).length, by rw [List.take_length]; have := q6_ZV n; omega⟩
  classical
  set j := Nat.find hex with hj
  have hjs : n ≤ 12 + q6Z ((q6V n).take j) := Nat.find_spec hex
  have hj0 : j ≠ 0 := by
    intro h0
    rw [h0, List.take_zero, q6_Z_nil] at hjs
    omega
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hmin : ¬ n ≤ 12 + q6Z ((q6V n).take i) := Nat.find_min hex (by omega)
  have hlt : i < (q6V n).length := by
    by_contra hge'
    have hge := not_lt.mp hge'
    apply hmin
    rw [List.take_of_length_le hge]
    rw [hi, List.take_of_length_le (by omega)] at hjs
    exact hjs
  refine ⟨(q6V n).take i, (q6V n)[i], ?_, by omega, ?_⟩
  · rw [List.take_concat_get' _ _ hlt]
    exact List.take_prefix _ _
  · rw [List.take_concat_get' _ _ hlt, ← hi]
    exact hjs

theorem q6_big (n : ℕ) (hn : 13 ≤ n) : n < a n ∧ 2 * a n ≤ 5 * n + 5 := by
  obtain ⟨v, c, hv, h1, h2⟩ := q6_split n hn
  obtain ⟨s1, s2⟩ := q6_sand n v c hv n h1 h2
  have hz := q6_ZL v
  have hZ := q6_Z_app v [c]
  have hc : q6Z [c] ≤ 6 := by cases c <;> decide
  obtain ⟨j, hj⟩ := hv
  have hp := q6_psi_V n (v ++ [c]).length
  rw [← hj, List.take_left] at hp
  have hl := q6_psi_lin (v ++ [c])
  omega

theorem q6_aH (p : ℕ) (hp : p < 19) (h0 : q6H.getD p 0 = 0) :
    a (q6zl (q6H.take p) + 1) = p + 1 := by
  have hpre : q6H.take p <+: q6H ++ q6enc (q6V 0) := (List.take_prefix _ _).trans
    (List.prefix_append _ _)
  have hc := q6_C_pre 0 _ hpre
  have hl : (q6H.take p).length = p := by
    rw [List.length_take]
    have : q6H.length = 19 := rfl
    omega
  rw [hl] at hc
  have hW : W p = 0 := by
    rw [q6_W_eq p 0 q6H (List.prefix_append _ _) (by have : q6H.length = 19 := rfl; omega)]
    exact h0
  unfold a
  rw [Nat.add_sub_cancel, ← hc]
  unfold q6C
  rw [Nat.nth_count (p := fun i => W i = 0) hW]

theorem q6_small (n : ℕ) (h1 : 3 ≤ n) (h2 : n ≤ 12) : n < a n ∧ 100 * a n < 294 * n := by
  interval_cases n
  · have := q6_aH 3 (by norm_num) rfl; simp only [show q6zl (q6H.take 3) + 1 = 3 from rfl] at this; omega
  · have := q6_aH 5 (by norm_num) rfl; simp only [show q6zl (q6H.take 5) + 1 = 4 from rfl] at this; omega
  · have := q6_aH 6 (by norm_num) rfl; simp only [show q6zl (q6H.take 6) + 1 = 5 from rfl] at this; omega
  · have := q6_aH 8 (by norm_num) rfl; simp only [show q6zl (q6H.take 8) + 1 = 6 from rfl] at this; omega
  · have := q6_aH 9 (by norm_num) rfl; simp only [show q6zl (q6H.take 9) + 1 = 7 from rfl] at this; omega
  · have := q6_aH 10 (by norm_num) rfl; simp only [show q6zl (q6H.take 10) + 1 = 8 from rfl] at this; omega
  · have := q6_aH 13 (by norm_num) rfl; simp only [show q6zl (q6H.take 13) + 1 = 9 from rfl] at this; omega
  · have := q6_aH 14 (by norm_num) rfl; simp only [show q6zl (q6H.take 14) + 1 = 10 from rfl] at this; omega
  · have := q6_aH 16 (by norm_num) rfl; simp only [show q6zl (q6H.take 16) + 1 = 11 from rfl] at this; omega
  · have := q6_aH 17 (by norm_num) rfl; simp only [show q6zl (q6H.take 17) + 1 = 12 from rfl] at this; omega

theorem q6_bnd (n : ℕ) (hn : 3 ≤ n) : n < a n ∧ 100 * a n < 294 * n := by
  rcases le_or_gt n 12 with h | h
  · exact q6_small n hn h
  · have := q6_big n (by omega)
    omega

def q6wt (β : ℝ) : q6B → ℝ
  | .A => 1
  | .B => 3 - (β ^ 3 - β)
  | .C => 4 - 2 * (β ^ 3 - β)
  | .D => 5 - 3 * (β ^ 3 - β)
  | .E => 6 - 3 * (β ^ 3 - β)
  | .F => 8 - 5 * (β ^ 3 - β)
  | .G => 9 - 6 * (β ^ 3 - β)

def q6f (β : ℝ) : List q6B → ℝ
  | [] => 0
  | c :: u => q6wt β c + q6f β u

theorem q6_f_app (β : ℝ) (u v : List q6B) : q6f β (u ++ v) = q6f β u + q6f β v := by
  induction u with
  | nil => simp [q6f]
  | cons c u ih =>
    simp only [List.cons_append, q6f, ih]
    ring

theorem q6_f_eq (β : ℝ) (u : List q6B) :
    q6f β u = (q6L u : ℝ) - (β ^ 3 - β) * (q6Z u : ℝ) := by
  induction u with
  | nil => simp [q6f, q6_L_nil, q6_Z_nil]
  | cons c u ih =>
    rw [q6f, ih, q6_L_cons, q6_Z_cons]
    push_cast
    cases c <;> simp only [q6wt, q6bl, q6bz] <;> push_cast <;> ring

def q6e (β : ℝ) (u : List q6B) : ℝ := q6f β (q6sig (q6sig u)) + q6f β u

def q6g (β : ℝ) (u : List q6B) : ℝ := q6e β (q6sig u) - q6e β u

theorem q6_e_app (β : ℝ) (u v : List q6B) : q6e β (u ++ v) = q6e β u + q6e β v := by
  simp only [q6e, q6_sig_app, q6_f_app]
  ring

theorem q6_g_app (β : ℝ) (u v : List q6B) : q6g β (u ++ v) = q6g β u + q6g β v := by
  simp only [q6g, q6_sig_app, q6_e_app]
  ring

theorem q6_rec1 (β : ℝ) (hβ : β ^ 4 - β ^ 3 - β ^ 2 + β - 1 = 0) (c : q6B) :
    q6g β (q6sig (q6sig (q6sig [c]))) + (β - 1) * q6g β (q6sig (q6sig [c])) +
      (β ^ 2 - β - 1) * q6g β (q6sig [c]) + (β ^ 3 - β ^ 2 - β + 1) * q6g β [c] = 0 := by
  cases c <;> simp only [q6g, q6e, q6sig, q6s1, q6f, q6wt, List.cons_append, List.nil_append,
    List.append_nil]
  · linear_combination (0) * hβ
  · linear_combination ((-3) + (-3) * β + (-3) * β ^ 2) * hβ
  · linear_combination ((-4) + (-6) * β + (-3) * β ^ 2) * hβ
  · linear_combination ((-7) + (-7) * β + (-6) * β ^ 2) * hβ
  · linear_combination ((-6) + (-9) * β + (-4) * β ^ 2) * hβ
  · linear_combination ((-10) + (-13) * β + (-7) * β ^ 2) * hβ
  · linear_combination ((-13) + (-14) * β + (-10) * β ^ 2) * hβ

theorem q6_rec (β : ℝ) (hβ : β ^ 4 - β ^ 3 - β ^ 2 + β - 1 = 0) (u : List q6B) :
    q6g β (q6sig (q6sig (q6sig u))) + (β - 1) * q6g β (q6sig (q6sig u)) +
      (β ^ 2 - β - 1) * q6g β (q6sig u) + (β ^ 3 - β ^ 2 - β + 1) * q6g β u = 0 := by
  induction u with
  | nil => simp [q6g, q6e, q6f, q6sig]
  | cons c u ih =>
    have e : c :: u = [c] ++ u := rfl
    rw [e]
    simp only [q6_sig_app, q6_g_app]
    linear_combination ih + q6_rec1 β hβ c

def q6Bd (β : ℝ) (u : List q6B) (M : ℝ) : Prop :=
  |q6f β u| ≤ M ∧ |q6f β (q6sig u)| ≤ M ∧ 4 * |q6e β u| ≤ M ∧
    338 / 25 * |q6g β u| ≤ M ∧ 52 / 5 * |q6g β (q6sig u)| ≤ M ∧
    8 * |q6g β (q6sig (q6sig u))| ≤ M

theorem q6_Bd_app (β : ℝ) (u v : List q6B) (M1 M2 : ℝ) (h1 : q6Bd β u M1) (h2 : q6Bd β v M2) :
    q6Bd β (u ++ v) (M1 + M2) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
  simp only [q6Bd, q6_sig_app, q6_f_app, q6_e_app, q6_g_app]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := abs_add_le (q6f β u) (q6f β v); linarith
  · have := abs_add_le (q6f β (q6sig u)) (q6f β (q6sig v)); linarith
  · have := abs_add_le (q6e β u) (q6e β v); linarith
  · have := abs_add_le (q6g β u) (q6g β v); linarith
  · have := abs_add_le (q6g β (q6sig u)) (q6g β (q6sig v)); linarith
  · have := abs_add_le (q6g β (q6sig (q6sig u))) (q6g β (q6sig (q6sig v))); linarith

theorem q6_Bd_mono (β : ℝ) (u : List q6B) (M M' : ℝ) (h : q6Bd β u M) (hM : M ≤ M') :
    q6Bd β u M' := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem q6_Bd_sig (β M : ℝ) (hβ : β ^ 4 - β ^ 3 - β ^ 2 + β - 1 = 0) (hc2 : |β - 1| ≤ 13 / 25)
    (hc1 : |β ^ 2 - β - 1| ≤ 23 / 100) (hc0 : |β ^ 3 - β ^ 2 - β + 1| ≤ 67 / 100)
    (u : List q6B) (h : q6Bd β u M) : q6Bd β (q6sig u) (13 / 10 * M) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  have hM : 0 ≤ M := le_trans (abs_nonneg _) a1
  have hr := q6_rec β hβ u
  refine ⟨by linarith, ?_, ?_, by linarith, by linarith, ?_⟩
  · have e1 : q6f β (q6sig (q6sig u)) = q6e β u + -q6f β u := by unfold q6e; ring
    rw [e1]
    have := abs_add_le (q6e β u) (-q6f β u)
    rw [abs_neg] at this
    linarith
  · have e1 : q6e β (q6sig u) = q6e β u + q6g β u := by unfold q6g; ring
    rw [e1]
    have := abs_add_le (q6e β u) (q6g β u)
    linarith
  · have e1 : q6g β (q6sig (q6sig (q6sig u))) = -(((β - 1) * q6g β (q6sig (q6sig u)) +
        (β ^ 2 - β - 1) * q6g β (q6sig u)) + (β ^ 3 - β ^ 2 - β + 1) * q6g β u) := by
      linarith
    rw [e1, abs_neg]
    have t1 := abs_add_le ((β - 1) * q6g β (q6sig (q6sig u)) +
        (β ^ 2 - β - 1) * q6g β (q6sig u)) ((β ^ 3 - β ^ 2 - β + 1) * q6g β u)
    have t2 := abs_add_le ((β - 1) * q6g β (q6sig (q6sig u))) ((β ^ 2 - β - 1) * q6g β (q6sig u))
    rw [abs_mul] at t1 t2
    rw [abs_mul] at t2
    have m1 := mul_le_mul_of_nonneg_right hc2 (abs_nonneg (q6g β (q6sig (q6sig u))))
    have m2 := mul_le_mul_of_nonneg_right hc1 (abs_nonneg (q6g β (q6sig u)))
    have m3 := mul_le_mul_of_nonneg_right hc0 (abs_nonneg (q6g β u))
    linarith

noncomputable def q6nm (β : ℝ) (u : List q6B) : ℝ :=
  |q6f β u| + |q6f β (q6sig u)| + 4 * |q6e β u| + 338 / 25 * |q6g β u| +
    52 / 5 * |q6g β (q6sig u)| + 8 * |q6g β (q6sig (q6sig u))|

theorem q6_nm_nonneg (β : ℝ) (u : List q6B) : 0 ≤ q6nm β u := by
  unfold q6nm
  positivity

theorem q6_Bd_any (β : ℝ) (u : List q6B) : q6Bd β u (q6nm β u) := by
  have := abs_nonneg (q6f β u)
  have := abs_nonneg (q6f β (q6sig u))
  have := abs_nonneg (q6e β u)
  have := abs_nonneg (q6g β u)
  have := abs_nonneg (q6g β (q6sig u))
  have := abs_nonneg (q6g β (q6sig (q6sig u)))
  unfold q6nm
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

def q6base (x : List q6B) : Prop :=
  x = [] ∨ x = [.A] ∨ x = [.A, .D] ∨ x = [.A, .D, .E] ∨ q6isS x

noncomputable def q6B0 (β : ℝ) : ℝ :=
  q6nm β [] + q6nm β [.A] + q6nm β [.A, .D] + q6nm β [.A, .D, .E] + q6nm β [.D] +
    q6nm β [.D, .B] + q6nm β [.G] + q6nm β [.G, .B]

theorem q6_base_Bd (β : ℝ) (x : List q6B) (hx : q6base x) : q6Bd β x (q6B0 β) := by
  have h0 := q6_nm_nonneg β []
  have h1 := q6_nm_nonneg β [.A]
  have h2 := q6_nm_nonneg β [.A, .D]
  have h3 := q6_nm_nonneg β [.A, .D, .E]
  have h4 := q6_nm_nonneg β [.D]
  have h5 := q6_nm_nonneg β [.D, .B]
  have h6 := q6_nm_nonneg β [.G]
  have h7 := q6_nm_nonneg β [.G, .B]
  apply q6_Bd_mono β x (q6nm β x) _ (q6_Bd_any β x)
  unfold q6B0
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

theorem q6_pre_cases (k n : ℕ) : q6base ((q6V k).take n) ∨
    ∃ k' n' s, k = k' + 1 ∧ n' ≤ (q6V k').length ∧ q6isS s ∧
      (q6V k).take n = [.A, .D, .E] ++ (q6sig ((q6V k').take n') ++ s) := by
  rcases k with _ | k
  · left
    left
    simp [q6V]
  · rcases q6_dec k n with ⟨h, e⟩ | ⟨n', s, h1, h2, h3⟩
    · left
      rw [e]
      unfold q6base
      interval_cases n <;> simp
    · right
      exact ⟨k, n', s, rfl, h1, h2, h3⟩

theorem q6_ind (β : ℝ) (hβ : β ^ 4 - β ^ 3 - β ^ 2 + β - 1 = 0) (hc2 : |β - 1| ≤ 13 / 25)
    (hc1 : |β ^ 2 - β - 1| ≤ 23 / 100) (hc0 : |β ^ 3 - β ^ 2 - β + 1| ≤ 67 / 100) :
    ∀ t k n, (q6Z ((q6V k).take n) : ℝ) < (4 / 3) ^ t →
      q6Bd β ((q6V k).take n) (26 / 3 * q6B0 β * (13 / 10) ^ t - 20 / 3 * q6B0 β) := by
  have hB0 : 0 ≤ q6B0 β := le_trans (abs_nonneg _) (q6_base_Bd β [] (Or.inl rfl)).1
  intro t
  induction t with
  | zero =>
    intro k n hz
    rcases q6_pre_cases k n with hb | ⟨k', n', s, rfl, _, _, e⟩
    · apply q6_Bd_mono _ _ _ _ (q6_base_Bd β _ hb)
      rw [pow_zero]
      linarith
    · exfalso
      rw [e, q6_Z_app] at hz
      have : q6Z [.A, .D, .E] = 6 := rfl
      rw [pow_zero] at hz
      have hz' : q6Z [.A, .D, .E] + q6Z (q6sig ((q6V k').take n') ++ s) < 1 := by exact_mod_cast hz
      omega
  | succ t ih =>
    intro k n hz
    have hp1 : (1 : ℝ) ≤ (13 / 10) ^ t := one_le_pow₀ (by norm_num)
    have hps : (13 / 10 : ℝ) ^ (t + 1) = 13 / 10 * (13 / 10) ^ t := by ring
    rcases q6_pre_cases k n with hb | ⟨k', n', s, rfl, _, hs, e⟩
    · apply q6_Bd_mono _ _ _ _ (q6_base_Bd β _ hb)
      rw [hps]
      nlinarith
    · have hz2 := q6_Z_sig ((q6V k').take n')
      rw [e] at hz ⊢
      have hzz : q6Z (q6sig ((q6V k').take n')) ≤ q6Z ([.A, .D, .E] ++ (q6sig ((q6V k').take n') ++ s)) := by
        rw [q6_Z_app, q6_Z_app]
        omega
      have hr : (q6Z ((q6V k').take n') : ℝ) < (4 / 3) ^ t := by
        have c1 : (4 * q6Z ((q6V k').take n') : ℝ) ≤ 3 * q6Z ([.A, .D, .E] ++
            (q6sig ((q6V k').take n') ++ s)) := by exact_mod_cast (by omega)
        have : (4 / 3 : ℝ) ^ (t + 1) = 4 / 3 * (4 / 3) ^ t := by ring
        linarith
      have b1 := q6_Bd_sig β _ hβ hc2 hc1 hc0 _ (ih k' n' hr)
      have b2 := q6_Bd_app β _ _ _ _ b1 (q6_base_Bd β s (Or.inr (Or.inr (Or.inr (Or.inr hs)))))
      have b3 := q6_Bd_app β _ _ _ _ (q6_base_Bd β [.A, .D, .E] (Or.inr (Or.inr (Or.inr
        (Or.inl rfl))))) b2
      apply q6_Bd_mono _ _ _ _ b3
      rw [hps]
      linarith

theorem q6_dev (β : ℝ) (hβ : β ^ 4 - β ^ 3 - β ^ 2 + β - 1 = 0) (hc2 : |β - 1| ≤ 13 / 25)
    (hc1 : |β ^ 2 - β - 1| ≤ 23 / 100) (hc0 : |β ^ 3 - β ^ 2 - β + 1| ≤ 67 / 100)
    (hm0 : 0 ≤ β ^ 3 - β) (hm2 : β ^ 3 - β < 2) (n : ℕ) (hn : 13 ≤ n) (t : ℕ)
    (ht : (n : ℝ) < (4 / 3) ^ (t + 1)) :
    |(a n : ℝ) - (β ^ 3 - β) * n| ≤ 26 / 3 * q6B0 β * (13 / 10) ^ (t + 1) + 40 := by
  obtain ⟨v, c, hv, h1, h2⟩ := q6_split n hn
  obtain ⟨s1, s2⟩ := q6_sand n v c hv n h1 h2
  have hZ := q6_Z_app v [c]
  have hL := q6_L_app v [c]
  have hc : q6Z [c] ≤ 6 := by cases c <;> decide
  have hpv : v = (q6V n).take v.length :=
    List.prefix_iff_eq_take.mp ((List.prefix_append _ _).trans hv)
  have hpq : v ++ [c] = (q6V n).take (v ++ [c]).length := List.prefix_iff_eq_take.mp hv
  have hzv : (q6Z ((q6V n).take v.length) : ℝ) < (4 / 3) ^ (t + 1) := by
    rw [← hpv]
    have : q6Z v < n := by omega
    have : (q6Z v : ℝ) < n := by exact_mod_cast this
    linarith
  have hzq : (q6Z ((q6V n).take (v ++ [c]).length) : ℝ) < (4 / 3) ^ (t + 1) := by
    rw [← hpq]
    have : q6Z (v ++ [c]) < n := by omega
    have : (q6Z (v ++ [c]) : ℝ) < n := by exact_mod_cast this
    linarith
  have B1 := (q6_ind β hβ hc2 hc1 hc0 (t + 1) n _ hzv).1
  have B2 := (q6_ind β hβ hc2 hc1 hc0 (t + 1) n _ hzq).1
  rw [← hpv, q6_f_eq] at B1
  rw [← hpq, q6_f_eq] at B2
  have hB0 : 0 ≤ q6B0 β := le_trans (abs_nonneg _) (q6_base_Bd β [] (Or.inl rfl)).1
  set M := 26 / 3 * q6B0 β * (13 / 10) ^ (t + 1) - 20 / 3 * q6B0 β with hM
  set m := β ^ 3 - β with hm
  have f1 := abs_le.mp B1
  have f2 := abs_le.mp B2
  have s1' : (20 : ℝ) + q6L v ≤ a n := by exact_mod_cast s1
  have s2' : (a n : ℝ) ≤ 19 + q6L (v ++ [c]) := by exact_mod_cast s2
  have h1' : (13 : ℝ) + q6Z v ≤ n := by exact_mod_cast (by omega : 13 + q6Z v ≤ n)
  have h2' : (n : ℝ) ≤ 12 + q6Z (v ++ [c]) := by exact_mod_cast h2
  have hZ' : (q6Z (v ++ [c]) : ℝ) = q6Z v + q6Z [c] := by exact_mod_cast hZ
  have hc' : (q6Z [c] : ℝ) ≤ 6 := by exact_mod_cast hc
  have k1 : m * (13 + q6Z v) ≤ m * n := mul_le_mul_of_nonneg_left h1' hm0
  have k2 : m * n ≤ m * (12 + q6Z (v ++ [c])) := mul_le_mul_of_nonneg_left h2' hm0
  have k3 : m * q6Z [c] ≤ m * 6 := mul_le_mul_of_nonneg_left hc' hm0
  have hM2 : M ≤ 26 / 3 * q6B0 β * (13 / 10) ^ (t + 1) := by rw [hM]; linarith
  rw [hZ'] at f2 k2
  rw [abs_le]
  constructor <;> nlinarith

theorem q6_tend (β : ℝ) (hβ : β ^ 4 - β ^ 3 - β ^ 2 + β - 1 = 0) (hb1 : 151287 / 100000 ≤ β)
    (hb2 : β ≤ 151288 / 100000) :
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (β ^ 3 - β)) := by
  have l2 : (151287 / 100000 : ℝ) ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ (by norm_num) hb1 2
  have u2 : β ^ 2 ≤ (151288 / 100000 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hb2 2
  have l3 : (151287 / 100000 : ℝ) ^ 3 ≤ β ^ 3 := pow_le_pow_left₀ (by norm_num) hb1 3
  have u3 : β ^ 3 ≤ (151288 / 100000 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hb2 3
  norm_num at l2 u2 l3 u3
  have hc2 : |β - 1| ≤ 13 / 25 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hc1 : |β ^ 2 - β - 1| ≤ 23 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hc0 : |β ^ 3 - β ^ 2 - β + 1| ≤ 67 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hm0 : 0 ≤ β ^ 3 - β := by linarith
  have hm2 : β ^ 3 - β < 2 := by linarith
  have hB0 : 0 ≤ q6B0 β := le_trans (abs_nonneg _) (q6_base_Bd β [] (Or.inl rfl)).1
  set K := 26 / 3 * q6B0 β * (13 / 10) + 40 with hKd
  have hK : 0 < K := by rw [hKd]; positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : (0 : ℝ) < K + 1))
    (by norm_num : (39 / 40 : ℝ) < 1)
  obtain ⟨N0, hN0⟩ := exists_nat_ge ((4 / 3 : ℝ) ^ (T + 1))
  refine ⟨max 13 N0, fun n hn => ?_⟩
  have hn13 : 13 ≤ n := le_trans (le_max_left _ _) hn
  have hnN : (4 / 3 : ℝ) ^ (T + 1) ≤ n :=
    hN0.trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨t, ht1, ht2⟩ := exists_nat_pow_near hn1 (by norm_num : (1 : ℝ) < 4 / 3)
  have hTt : T ≤ t := by
    have h3 : (4 / 3 : ℝ) ^ (T + 1) < (4 / 3) ^ (t + 1) := lt_of_le_of_lt hnN ht2
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 4 / 3)).mp h3
    omega
  have hd := q6_dev β hβ hc2 hc1 hc0 hm0 hm2 n hn13 t ht2
  rw [Real.dist_eq]
  have hnpos : (0 : ℝ) < n := by linarith
  have e : (a n : ℝ) / n - (β ^ 3 - β) = ((a n : ℝ) - (β ^ 3 - β) * n) / n := by
    field_simp
  rw [e, abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
  have hpow : (4 / 3 : ℝ) ^ t * (39 / 40) ^ t = (13 / 10) ^ t := by
    rw [← mul_pow]
    norm_num
  have hρ1 : (1 : ℝ) ≤ (13 / 10) ^ t := one_le_pow₀ (by norm_num)
  have hq : (39 / 40 : ℝ) ^ t ≤ (39 / 40) ^ T := pow_le_pow_of_le_one (by norm_num) (by norm_num) hTt
  have s1 : 26 / 3 * q6B0 β * (13 / 10) ^ (t + 1) + 40 ≤ K * (13 / 10) ^ t := by
    rw [pow_succ, hKd]
    nlinarith
  have s2 : K * (13 / 10) ^ t = K * (39 / 40) ^ t * (4 / 3) ^ t := by
    rw [← hpow]
    ring
  have s3 : K * (39 / 40) ^ t * (4 / 3) ^ t ≤ K * (39 / 40) ^ T * n :=
    mul_le_mul (mul_le_mul_of_nonneg_left hq hK.le) ht1 (by positivity) (by positivity)
  have s4 : K * (39 / 40) ^ T < ε := by
    have h5 := (lt_div_iff₀ (by linarith : (0 : ℝ) < K + 1)).mp hT
    have h6 : (0 : ℝ) ≤ (39 / 40) ^ T := pow_nonneg (by norm_num) T
    nlinarith
  have s5 : K * (39 / 40) ^ T * n < ε * n := mul_lt_mul_of_pos_right s4 hnpos
  linarith

theorem q6_lam : ∃ β : ℝ, 151287 / 100000 ≤ β ∧ β ≤ 151288 / 100000 ∧
    β ^ 4 - β ^ 3 - β ^ 2 + β - 1 = 0 := by
  have hc : ContinuousOn (fun t : ℝ => t ^ 4 - t ^ 3 - t ^ 2 + t - 1)
      (Set.Icc (151287 / 100000) (151288 / 100000)) := by
    fun_prop
  have h := intermediate_value_Icc (by norm_num : (151287 / 100000 : ℝ) ≤ 151288 / 100000) hc
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun t : ℝ => t ^ 4 - t ^ 3 - t ^ 2 + t - 1) (151287 / 100000))
      ((fun t : ℝ => t ^ 4 - t ^ 3 - t ^ 2 + t - 1) (151288 / 100000)) := by
    simp only [Set.mem_Icc]
    norm_num
  obtain ⟨β, ⟨h1, h2⟩, hβ⟩ := h h0
  exact ⟨β, h1, h2, hβ⟩

end A289075Corrected

open OMA.S_oeis_a289075 A289075Corrected Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a289075.main := by
  obtain ⟨β, hb1, hb2, hβ⟩ := q6_lam
  have l3 : (151287 / 100000 : ℝ) ^ 3 ≤ β ^ 3 := pow_le_pow_left₀ (by norm_num) hb1 3
  have u3 : β ^ 3 ≤ (151288 / 100000 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hb2 3
  norm_num at l3 u3
  have hm1 : (194 / 100 : ℝ) ≤ β ^ 3 - β := by linarith
  have hm2 : β ^ 3 - β < 195 / 100 := by linarith
  refine ⟨β ^ 3 - β, ⟨?_, ?_⟩, q6_tend β hβ hb1 hb2, ?_⟩
  · have e : (1.94 : ℝ) = 194 / 100 := by norm_num
    rw [e]
    exact hm1
  · have e : (1.95 : ℝ) = 195 / 100 := by norm_num
    rw [e]
    exact hm2
  · intro n hn
    obtain ⟨h1, h2⟩ := q6_bnd n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have c1 : (n : ℝ) < a n := by exact_mod_cast h1
    have c2 : 100 * (a n : ℝ) < 294 * n := by exact_mod_cast h2
    have d1 : (a n : ℝ) / n < 294 / 100 := by
      rw [div_lt_iff₀ hnpos]
      linarith
    have d2 : 1 < (a n : ℝ) / n := by
      rw [lt_div_iff₀ hnpos]
      linarith
    constructor <;> linarith

