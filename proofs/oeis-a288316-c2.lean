import OMAStatements.S_oeis_a288316_c2

import Mathlib

/-!
# OEIS A288316: a(n)/n → m = 5.41… and -1 < m - a(n)/n < 2

The word is cut into finitely many blocks on which one pass acts as a substitution;
the limit is λ² + λ = 5.41147… with λ = 2cos(π/9), the root of x³ − 3x − 1 near 1.879.
-/

namespace A288316Corrected
open OMA.S_oeis_a288316_c2 Filter Topology

theorem p8_s1 (l : List ℕ) : step (0 :: 0 :: l) = 0 :: 0 :: 0 :: 1 :: step l := by
  rw [step]

theorem p8_s2 (l : List ℕ) : step (1 :: l) = 0 :: 0 :: step l := by
  rw [step]

theorem p8_s3 (b : ℕ) (l : List ℕ) (hb : b ≠ 0) : step (0 :: b :: l) = 0 :: step (b :: l) := by
  rcases b with _ | b
  · exact absurd rfl hb
  · rw [step] <;> (intros; simp_all)

theorem p8_s01 (l : List ℕ) : step (0 :: 1 :: l) = 0 :: step (1 :: l) :=
  p8_s3 1 l (by omega)

theorem p8_s4 : step [0] = [0] := by
  rw [step] <;> (intros; simp_all) <;> rfl

theorem p8_s5 (c : ℕ) (l : List ℕ) (hc : 2 ≤ c) : step (c :: l) = c :: step l := by
  obtain ⟨b, rfl⟩ : ∃ b, c = b + 2 := ⟨c - 2, by omega⟩
  rw [step] <;> (intros; simp_all)

theorem p8_pc (c : ℕ) {l1 l2 : List ℕ} (h : l1 <+: l2) : c :: l1 <+: c :: l2 := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t, rfl⟩

theorem p8_pre0 (v : List ℕ) : [0] <+: step (0 :: v) := by
  rcases v with _ | ⟨b, v⟩
  · rw [p8_s4]
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [p8_s1]
      exact ⟨_, rfl⟩
    · rw [p8_s3 b v (by omega)]
      exact ⟨_, rfl⟩

theorem p8_mono : ∀ (N : ℕ) (w v : List ℕ), w.length ≤ N → step w <+: step (w ++ v) := by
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
    · simp only [List.length_cons] at hw
      rcases (by omega : c = 0 ∨ c = 1 ∨ 2 ≤ c) with rfl | rfl | hc
      · rcases w with _ | ⟨b, w⟩
        · rw [p8_s4]
          exact p8_pre0 v
        · simp only [List.length_cons] at hw
          simp only [List.cons_append]
          rcases Nat.eq_zero_or_pos b with rfl | hb
          · rw [p8_s1, p8_s1]
            exact p8_pc 0 (p8_pc 0 (p8_pc 0 (p8_pc 1 (ih w v (by omega)))))
          · rw [p8_s3 b w (by omega), p8_s3 b (w ++ v) (by omega)]
            have := ih (b :: w) v (by simp only [List.length_cons]; omega)
            simp only [List.cons_append] at this
            exact p8_pc 0 this
      · simp only [List.cons_append]
        rw [p8_s2, p8_s2]
        exact p8_pc 0 (p8_pc 0 (ih w v (by omega)))
      · simp only [List.cons_append]
        rw [p8_s5 c w hc, p8_s5 c (w ++ v) hc]
        exact p8_pc c (ih w v (by omega))

theorem p8_slen : ∀ (N : ℕ) (w : List ℕ), w.length ≤ N → w.length ≤ (step w).length := by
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
    · simp only [List.length_cons] at hw
      rcases (by omega : c = 0 ∨ c = 1 ∨ 2 ≤ c) with rfl | rfl | hc
      · rcases w with _ | ⟨b, w⟩
        · rw [p8_s4]
        · simp only [List.length_cons] at hw
          rcases Nat.eq_zero_or_pos b with rfl | hb
          · rw [p8_s1]
            have := ih w (by omega)
            simp only [List.length_cons]
            omega
          · rw [p8_s3 b w (by omega)]
            have := ih (b :: w) (by simp only [List.length_cons]; omega)
            simp only [List.length_cons] at this ⊢
            omega
      · rw [p8_s2]
        have := ih w (by omega)
        simp only [List.length_cons]
        omega
      · rw [p8_s5 c w hc]
        have := ih w (by omega)
        simp only [List.length_cons]
        omega

theorem p8_it00 : ∀ k : ℕ, ∃ l, iter k = 0 :: 0 :: l ∧ k ≤ l.length := by
  intro k
  induction k with
  | zero => exact ⟨[], rfl, le_refl _⟩
  | succ k ih =>
    obtain ⟨l, hl, hk⟩ := ih
    refine ⟨0 :: 1 :: step l, ?_, ?_⟩
    · show step (iter k) = _
      rw [hl, p8_s1]
    · have := p8_slen l.length l (le_refl _)
      simp only [List.length_cons]
      omega

inductive p8B
  | x
  | y
  | z
  | w

def p8bw : p8B → List ℕ
  | .x => [0, 0, 1]
  | .y => [0, 0, 0, 1]
  | .z => [0, 0, 0, 0, 0, 1]
  | .w => [0, 0, 0, 0, 0, 0, 1]

def p8sb : p8B → List ℕ
  | .x => [0, 0, 0, 1, 0, 0]
  | .y => [0, 0, 0, 1, 0, 0, 0]
  | .z => [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]
  | .w => [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]

def p8enc : List p8B → List ℕ
  | [] => []
  | c :: u => p8bw c ++ p8enc u

def p8t1 : p8B → List p8B
  | .x => [.z]
  | .y => [.w]
  | .z => [.y, .w]
  | .w => [.y, .y, .z]

def p8tau : List p8B → List p8B
  | [] => []
  | c :: u => p8t1 c ++ p8tau u

def p8U : ℕ → List p8B
  | 0 => [.y]
  | k + 1 => .y :: p8tau (p8U k)

theorem p8_enc_app (u v : List p8B) : p8enc (u ++ v) = p8enc u ++ p8enc v := by
  induction u with
  | nil => rfl
  | cons c u ih => simp only [List.cons_append, p8enc, ih, List.append_assoc]

theorem p8_tau_app (u v : List p8B) : p8tau (u ++ v) = p8tau u ++ p8tau v := by
  induction u with
  | nil => rfl
  | cons c u ih => simp only [List.cons_append, p8tau, ih, List.append_assoc]

theorem p8_step_blk (c : p8B) (w : List ℕ) : step (p8bw c ++ w) = p8sb c ++ step w := by
  cases c <;> simp only [p8bw, p8sb, List.cons_append, List.nil_append, p8_s1, p8_s01, p8_s2]

theorem p8_sb (c : p8B) : p8sb c ++ p8bw .y = p8bw .y ++ p8enc (p8t1 c) := by
  cases c <;> rfl

theorem p8_step_enc (u : List p8B) :
    step (p8enc u) ++ p8bw .y = p8bw .y ++ p8enc (p8tau u) := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    rw [p8enc, p8_step_blk, List.append_assoc, ih, ← List.append_assoc, p8_sb c,
      List.append_assoc, p8tau, p8_enc_app]

theorem p8_iter_pre (k : ℕ) : iter k <+: p8enc (p8U k) := by
  induction k with
  | zero => exact ⟨[0, 1], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    show step (iter k) <+: p8bw .y ++ p8enc (p8tau (p8U k))
    rw [← p8_step_enc]
    have h1 := p8_mono (iter k).length (iter k) t (le_refl _)
    rw [ht] at h1
    exact h1.trans (List.prefix_append _ _)

theorem p8_tau_len (u : List p8B) : u.length ≤ (p8tau u).length := by
  induction u with
  | nil => exact le_refl _
  | cons c u ih =>
    rw [p8tau, List.length_append, List.length_cons]
    cases c <;> simp only [p8t1, List.length_cons, List.length_nil] <;> omega

theorem p8_U_pre (k : ℕ) : p8U k <+: p8U (k + 1) := by
  induction k with
  | zero => exact ⟨p8t1 .y, rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨p8tau t, ?_⟩
    show (.y :: p8tau (p8U k)) ++ p8tau t = .y :: p8tau (p8U (k + 1))
    rw [← ht, p8_tau_app, List.cons_append]

theorem p8_U_pre_add (k d : ℕ) : p8U k <+: p8U (k + d) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (p8_U_pre (k + d))

theorem p8_U_len (k : ℕ) : k + 1 ≤ (p8U k).length := by
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    show k + 2 ≤ (.y :: p8tau (p8U k)).length
    have := p8_tau_len (p8U k)
    rw [List.length_cons]
    omega

theorem p8_enc_pre {u v : List p8B} (h : u <+: v) : p8enc u <+: p8enc v := by
  obtain ⟨t, rfl⟩ := h
  rw [p8_enc_app]
  exact List.prefix_append _ _

theorem p8_getD_prefix (i : ℕ) (l1 l2 : List ℕ) (hp : l1 <+: l2) (hi : i < l1.length) :
    l1.getD i 0 = l2.getD i 0 := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.getD_append _ _ _ _ hi]

theorem p8_W_eq (i k : ℕ) (h : i < (p8enc (p8U k)).length) : W i = (p8enc (p8U k)).getD i 0 := by
  obtain ⟨l, hl, hk⟩ := p8_it00 (i + 1)
  have hlen : i < (iter (i + 1)).length := by rw [hl]; simp only [List.length_cons]; omega
  have h1 : W i = (p8enc (p8U (i + 1))).getD i 0 :=
    p8_getD_prefix i _ _ (p8_iter_pre (i + 1)) hlen
  have hlen2 : i < (p8enc (p8U (i + 1))).length :=
    lt_of_lt_of_le hlen (p8_iter_pre (i + 1)).length_le
  rw [h1]
  rcases le_total (i + 1) k with hk | hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact p8_getD_prefix _ _ _ (p8_enc_pre (p8_U_pre_add _ _)) hlen2
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have hp := p8_enc_pre (p8_U_pre_add k d)
    rw [← hd] at hp
    exact (p8_getD_prefix _ _ _ hp h).symm

def p8C (q : ℕ) : ℕ := Nat.count (fun i => W i = 1) q

def p8z : List ℕ → ℕ
  | [] => 0
  | c :: t => (if c = 1 then 1 else 0) + p8z t

theorem p8_C_succ (q : ℕ) : p8C (q + 1) = p8C q + if W q = 1 then 1 else 0 := by
  unfold p8C
  rw [Nat.count_succ]

theorem p8_C_add (l : List ℕ) : ∀ q : ℕ, (∀ j, j < l.length → W (q + j) = l.getD j 0) →
    p8C (q + l.length) = p8C q + p8z l := by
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
    rw [e, ih (q + 1) ht, p8_C_succ, h0]
    simp only [p8z]
    omega

theorem p8_z_app (u v : List ℕ) : p8z (u ++ v) = p8z u + p8z v := by
  induction u with
  | nil => simp only [List.nil_append, p8z, Nat.zero_add]
  | cons c u ih => simp only [List.cons_append, p8z, ih]; omega

theorem p8_z_enc (u : List p8B) : p8z (p8enc u) = u.length := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    rw [p8enc, p8_z_app, ih, List.length_cons]
    cases c <;> simp only [p8bw, p8z] <;> norm_num <;> omega

theorem p8_C_enc (k : ℕ) (v : List p8B) (hv : v <+: p8U k) :
    p8C (p8enc v).length = v.length := by
  have hp := p8_enc_pre hv
  have h1 := p8_C_add (p8enc v) 0 (by
    intro j hj
    rw [Nat.zero_add, p8_getD_prefix j _ _ hp hj]
    exact p8_W_eq j k (lt_of_lt_of_le hj hp.length_le))
  have c0 : p8C 0 = 0 := Nat.count_zero _
  rw [Nat.zero_add, c0, Nat.zero_add, p8_z_enc] at h1
  exact h1

theorem p8_a_of (p : ℕ) (h : W p = 1) : a (p8C p + 1) = p + 1 := by
  unfold a p8C
  rw [Nat.add_sub_cancel, Nat.nth_count (p := fun i => W i = 1) h]

def p8eL (u : List p8B) : ℕ := (p8enc u).length

theorem p8_a (k n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ (p8U k).length) :
    a n = p8eL ((p8U k).take n) := by
  have hv : (p8U k).take n <+: p8U k := List.take_prefix n _
  have hvl : ((p8U k).take n).length = n := by
    rw [List.length_take]
    omega
  rcases List.eq_nil_or_concat ((p8U k).take n) with h0 | ⟨v', c, hc⟩
  · rw [h0] at hvl
    simp only [List.length_nil] at hvl
    omega
  · rw [List.concat_eq_append] at hc
    have hC := p8_C_enc k _ hv
    have hC' := p8_C_enc k v' (by rw [hc] at hv; exact (List.prefix_append _ _).trans hv)
    have hp := p8_enc_pre hv
    rw [hc, p8_enc_app] at hp hC
    have hlen1 : (p8enc v' ++ p8enc [c]).length = (p8enc v').length + (p8bw c).length := by
      rw [List.length_append]
      cases c <;> rfl
    have hbw : 1 ≤ (p8bw c).length := by cases c <;> simp [p8bw]
    set p := (p8enc v').length + (p8bw c).length - 1 with hpdef
    have hW : W p = 1 := by
      have hpl : p < (p8enc v' ++ p8enc [c]).length := by rw [hlen1]; omega
      rw [p8_W_eq p k (lt_of_lt_of_le hpl hp.length_le), ← p8_getD_prefix p _ _ hp hpl,
        List.getD_append_right _ _ _ _ (by omega)]
      have e : p - (p8enc v').length = (p8bw c).length - 1 := by omega
      rw [e]
      cases c <;> rfl
    have hs := p8_C_succ p
    rw [if_pos hW, (by omega : p + 1 = (p8enc v' ++ p8enc [c]).length), hC] at hs
    have ha := p8_a_of p hW
    have e2 : p8C p + 1 = n := by rw [← hvl, hc]; omega
    rw [e2] at ha
    rw [ha, hc]
    unfold p8eL
    rw [p8_enc_app, hlen1]
    omega

def p8isS (s : List p8B) : Prop :=
  s = [] ∨ s = [.y] ∨ s = [.y, .y]

theorem p8_take_t1 (c : p8B) (r : ℕ) (hr : r < (p8t1 c).length) : p8isS ((p8t1 c).take r) := by
  unfold p8isS
  cases c <;> simp only [p8t1, List.length_cons, List.length_nil] at hr <;> interval_cases r <;>
    simp [p8t1]

theorem p8_take_tau : ∀ (u : List p8B) (r : ℕ), ∃ n' s, n' ≤ u.length ∧ p8isS s ∧
    (p8tau u).take r = p8tau (u.take n') ++ s := by
  intro u
  induction u with
  | nil =>
    intro r
    refine ⟨0, [], le_refl _, Or.inl rfl, ?_⟩
    simp only [p8tau, List.take_nil, List.append_nil]
  | cons c u ih =>
    intro r
    rw [p8tau]
    rcases lt_or_ge r (p8t1 c).length with hr | hr
    · refine ⟨0, _, Nat.zero_le _, p8_take_t1 c r hr, ?_⟩
      rw [List.take_append_of_le_length hr.le, List.take_zero, p8tau, List.nil_append]
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
      obtain ⟨n', s, hn', hs, h⟩ := ih r'
      refine ⟨n' + 1, s, by simp only [List.length_cons]; omega, hs, ?_⟩
      rw [List.take_length_add_append, h, List.take_succ_cons, p8tau, List.append_assoc]

theorem p8_dec (k n : ℕ) (hn : 1 ≤ n) : ∃ n' s, n' ≤ (p8U k).length ∧ p8isS s ∧
    (p8U (k + 1)).take n = .y :: (p8tau ((p8U k).take n') ++ s) := by
  obtain ⟨n0, rfl⟩ : ∃ n0, n = n0 + 1 := ⟨n - 1, by omega⟩
  obtain ⟨n', s, h1, h2, h3⟩ := p8_take_tau (p8U k) n0
  refine ⟨n', s, h1, h2, ?_⟩
  show List.take (n0 + 1) (.y :: p8tau (p8U k)) = _
  rw [List.take_succ_cons, h3]

theorem p8_take0 (n : ℕ) (hn : 1 ≤ n) : (p8U 0).take n = [.y] := by
  obtain ⟨n0, rfl⟩ : ∃ n0, n = n0 + 1 := ⟨n - 1, by omega⟩
  show List.take (n0 + 1) [p8B.y] = _
  rw [List.take_succ_cons, List.take_nil]

theorem p8_eL_cons (c : p8B) (u : List p8B) : p8eL (c :: u) = (p8bw c).length + p8eL u := by
  unfold p8eL
  rw [p8enc, List.length_append]

theorem p8_eL_app (u v : List p8B) : p8eL (u ++ v) = p8eL u + p8eL v := by
  unfold p8eL
  rw [p8_enc_app, List.length_append]

theorem p8_eL_tau (u : List p8B) : 7 * p8eL u ≤ 4 * p8eL (p8tau u) := by
  induction u with
  | nil => decide
  | cons c u ih =>
    rw [p8tau, p8_eL_app, p8_eL_cons]
    have : 7 * (p8bw c).length ≤ 4 * p8eL (p8t1 c) := by cases c <;> decide
    omega

theorem p8_eL_lo (u : List p8B) : 3 * u.length ≤ p8eL u ∧ p8eL u ≤ 7 * u.length := by
  induction u with
  | nil => decide
  | cons c u ih =>
    rw [p8_eL_cons, List.length_cons]
    have : 3 ≤ (p8bw c).length ∧ (p8bw c).length ≤ 7 := by cases c <;> decide
    omega

def p8cc : p8B → ℕ
  | .x => 1
  | .y => 0
  | .z => 0
  | .w => 0

def p8cx : List p8B → ℕ
  | [] => 0
  | c :: u => p8cc c + p8cx u

theorem p8_cx_app (u v : List p8B) : p8cx (u ++ v) = p8cx u + p8cx v := by
  induction u with
  | nil => simp [p8cx]
  | cons c u ih => simp only [List.cons_append, p8cx, ih]; omega

theorem p8_cx_tau (u : List p8B) : p8cx (p8tau u) = 0 := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    rw [p8tau, p8_cx_app, ih]
    cases c <;> rfl

theorem p8_cx_take : ∀ (u : List p8B) (n : ℕ), p8cx (u.take n) ≤ p8cx u := by
  intro u
  induction u with
  | nil => intro n; simp
  | cons c u ih =>
    intro n
    rcases n with _ | n
    · simp [p8cx]
    · rw [List.take_succ_cons, p8cx, p8cx]
      have := ih n
      omega

theorem p8_cx_U (k : ℕ) : p8cx (p8U k) = 0 := by
  rcases k with _ | k
  · rfl
  · show p8cx (p8B.y :: p8tau (p8U k)) = _
    rw [p8cx, p8_cx_tau]
    rfl

theorem p8_lo4 (u : List p8B) : 4 * u.length ≤ p8eL u + p8cx u := by
  induction u with
  | nil => decide
  | cons c u ih =>
    rw [p8_eL_cons, List.length_cons, p8cx]
    have : 4 ≤ (p8bw c).length + p8cc c := by cases c <;> decide
    omega

def p8ps : p8B → ℤ
  | .x => -9
  | .y => -12
  | .z => -2
  | .w => 3

def p8psi : List p8B → ℤ
  | [] => 0
  | c :: u => p8ps c + p8psi u

theorem p8_psi_app (u v : List p8B) : p8psi (u ++ v) = p8psi u + p8psi v := by
  induction u with
  | nil => simp [p8psi]
  | cons c u ih => simp only [List.cons_append, p8psi, ih]; ring

theorem p8_psi_tau2 (u : List p8B) : p8psi (p8tau (p8tau u)) ≤ p8psi u := by
  induction u with
  | nil => decide
  | cons c u ih =>
    rw [p8tau, p8_tau_app, p8_psi_app, p8psi]
    have : p8psi (p8tau (p8t1 c)) ≤ p8ps c := by cases c <;> decide
    omega

theorem p8_psi_lin (u : List p8B) : 5 * (p8eL u : ℤ) - 32 * (u.length : ℤ) ≤ p8psi u := by
  induction u with
  | nil => simp [p8psi, p8eL, p8enc]
  | cons c u ih =>
    rw [p8_eL_cons, p8psi, List.length_cons]
    have : 5 * ((p8bw c).length : ℤ) - 32 ≤ p8ps c := by cases c <;> decide
    push_cast
    omega

theorem p8_psi_S (s : List p8B) (hs : p8isS s) : p8psi s ≤ 0 ∧ p8psi (p8tau s) ≤ 6 := by
  rcases hs with rfl | rfl | rfl <;> decide

theorem p8_psi_V (k : ℕ) : ∀ n, p8psi ((p8U k).take n) ≤ 0 ∧ p8psi (p8tau ((p8U k).take n)) ≤ 9 := by
  induction k with
  | zero =>
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      decide
    · rw [p8_take0 n h0]
      decide
  | succ k ih =>
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      rw [List.take_zero]
      decide
    · obtain ⟨n', s, _, hs, e⟩ := p8_dec k n h0
      rw [e]
      obtain ⟨i1, i2⟩ := ih n'
      have t2 := p8_psi_tau2 ((p8U k).take n')
      obtain ⟨s1, s2⟩ := p8_psi_S s hs
      have eh : p8psi (p8tau (.y :: (p8tau ((p8U k).take n') ++ s))) = p8psi (p8t1 .y) +
          (p8psi (p8tau (p8tau ((p8U k).take n'))) + p8psi (p8tau s)) := by
        rw [p8tau, p8_tau_app, p8_psi_app, p8_psi_app]
      have eh2 : p8psi (.y :: (p8tau ((p8U k).take n') ++ s)) = p8ps .y +
          (p8psi (p8tau ((p8U k).take n')) + p8psi s) := by
        rw [p8psi, p8_psi_app]
      have c1 : p8ps .y = -12 := rfl
      have c2 : p8psi (p8t1 .y) = 3 := rfl
      rw [eh, eh2]
      constructor <;> omega

theorem p8_bnd (n : ℕ) (hn : 1 ≤ n) : 4 * n ≤ a n + 0 ∧ 5 * a n ≤ 32 * n := by
  have hk : n ≤ (p8U n).length := by
    have := p8_U_len n
    omega
  have ha := p8_a n n hn hk
  have hP : ((p8U n).take n).length = n := by
    rw [List.length_take]
    omega
  have h1 := (p8_psi_V n n).1
  have h2 := p8_psi_lin ((p8U n).take n)
  have h3 := p8_lo4 ((p8U n).take n)
  have h4 := p8_cx_take (p8U n) n
  rw [p8_cx_U] at h4
  rw [hP, ← ha] at h2 h3
  constructor <;> omega

noncomputable def p8wt (L : ℝ) : p8B → ℝ
  | .x => 3 - (L ^ 2 + L)
  | .y => 4 - (L ^ 2 + L)
  | .z => 6 - (L ^ 2 + L)
  | .w => 7 - (L ^ 2 + L)

noncomputable def p8f (L : ℝ) : List p8B → ℝ
  | [] => 0
  | c :: u => p8wt L c + p8f L u

theorem p8_f_app (L : ℝ) (u v : List p8B) : p8f L (u ++ v) = p8f L u + p8f L v := by
  induction u with
  | nil => simp [p8f]
  | cons c u ih =>
    simp only [List.cons_append, p8f, ih]
    ring

theorem p8_f_eq (L : ℝ) (u : List p8B) : p8f L u = (p8eL u : ℝ) - (L ^ 2 + L) * u.length := by
  induction u with
  | nil => simp [p8f, p8eL, p8enc]
  | cons c u ih =>
    rw [p8f, ih, p8_eL_cons]
    cases c <;> simp [p8wt, p8bw] <;> ring

theorem p8_rec (L : ℝ) (hL : L ^ 3 = 3 * L + 1) (u : List p8B) :
    p8f L (p8tau (p8tau u)) + L * p8f L (p8tau u) + (L ^ 2 - 3) * p8f L u = 0 := by
  induction u with
  | nil => simp [p8f, p8tau]
  | cons c u ih =>
    rw [p8tau, p8_tau_app, p8_f_app, p8_f_app, p8f]
    cases c
    · simp [p8t1, p8tau, p8f, p8wt]
      linear_combination ih + (-L - 2) * hL
    · simp [p8t1, p8tau, p8f, p8wt]
      linear_combination ih + (-L - 2) * hL
    · simp [p8t1, p8tau, p8f, p8wt]
      linear_combination ih + (-L - 3) * hL
    · simp [p8t1, p8tau, p8f, p8wt]
      linear_combination ih + (-L - 4) * hL

noncomputable def p8h (L ρ : ℝ) (u : List p8B) : ℝ := p8f L (p8tau u) - ρ * p8f L u

theorem p8_h_app (L ρ : ℝ) (u v : List p8B) : p8h L ρ (u ++ v) = p8h L ρ u + p8h L ρ v := by
  simp only [p8h, p8_tau_app, p8_f_app]
  ring

theorem p8_h_tau (L ρ σ : ℝ) (hL : L ^ 3 = 3 * L + 1) (hs : ρ + σ = -L) (hp : ρ * σ = L ^ 2 - 3)
    (u : List p8B) : p8h L ρ (p8tau u) = σ * p8h L ρ u := by
  have r := p8_rec L hL u
  simp only [p8h]
  linear_combination r + (-(p8f L (p8tau u))) * hs + (p8f L u) * hp

noncomputable def p8N (L μ ν : ℝ) (u : List p8B) : ℝ := |p8h L ν u| + |p8h L μ u|

theorem p8_N_nonneg (L μ ν : ℝ) (u : List p8B) : 0 ≤ p8N L μ ν u := by
  unfold p8N
  positivity

theorem p8_N_nil (L μ ν : ℝ) : p8N L μ ν [] = 0 := by
  simp [p8N, p8h, p8f, p8tau]

theorem p8_abs3 (a b c k : ℝ) : |a + k * b + c| ≤ |a| + |c| + |k| * |b| := by
  have h1 := abs_add_le (a + k * b) c
  have h2 := abs_add_le a (k * b)
  rw [abs_mul] at h2
  linarith

theorem p8_N_step (L μ ν : ℝ) (hL : L ^ 3 = 3 * L + 1) (hs : μ + ν = -L) (hp : μ * ν = L ^ 2 - 3)
    (hν : |ν| ≤ -μ) (hμ0 : μ < 0) (P s : List p8B) :
    p8N L μ ν (.y :: (p8tau P ++ s)) ≤
      p8N L μ ν [.y] + p8N L μ ν s + (-μ) * p8N L μ ν P := by
  have e : ∀ ρ, p8h L ρ (.y :: (p8tau P ++ s)) =
      p8h L ρ [.y] + p8h L ρ (p8tau P) + p8h L ρ s := by
    intro ρ
    rw [show (p8B.y :: (p8tau P ++ s)) = [.y] ++ (p8tau P ++ s) from rfl, p8_h_app, p8_h_app]
    ring
  have t1 := p8_h_tau L ν μ hL (by linarith) (by rw [mul_comm]; exact hp) P
  have t2 := p8_h_tau L μ ν hL hs hp P
  unfold p8N
  rw [e ν, e μ, t1, t2]
  have a1 := p8_abs3 (p8h L ν [.y]) (p8h L ν P) (p8h L ν s) μ
  have a2 := p8_abs3 (p8h L μ [.y]) (p8h L μ P) (p8h L μ s) ν
  rw [abs_of_neg hμ0] at a1
  have a3 := mul_le_mul_of_nonneg_right hν (abs_nonneg (p8h L μ P))
  linarith

theorem p8_ind (L μ ν B C : ℝ) (hL : L ^ 3 = 3 * L + 1) (hs : μ + ν = -L)
    (hp : μ * ν = L ^ 2 - 3) (hν : |ν| ≤ -μ) (hμ : μ < -1)
    (hB : B = p8N L μ ν [.y] + p8N L μ ν [.y] + p8N L μ ν [.y, .y])
    (hC : B ≤ C * (-μ - 1)) (hC0 : 0 ≤ C) :
    ∀ t k n, ((p8eL ((p8U k).take n) : ℕ) : ℝ) < (7 / 4) ^ t →
      p8N L μ ν ((p8U k).take n) ≤ C * ((-μ) ^ t - 1) := by
  have nH := p8_N_nonneg L μ ν [.y]
  have ny := p8_N_nonneg L μ ν [.y]
  have nyy := p8_N_nonneg L μ ν [.y, .y]
  intro t
  induction t with
  | zero =>
    intro k n h
    rw [pow_zero] at h
    have h0 : p8eL ((p8U k).take n) < 1 := by exact_mod_cast h
    have hl := (p8_eL_lo ((p8U k).take n)).1
    have hnil : (p8U k).take n = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hnil, p8_N_nil]
    simp
  | succ t ih =>
    intro k n h
    have hr1 : 1 ≤ (-μ) ^ t := one_le_pow₀ (by linarith)
    have hps : (-μ) ^ (t + 1) = (-μ) * (-μ) ^ t := by ring
    have m1 : -μ ≤ (-μ) * (-μ) ^ t := by nlinarith
    have m2 : C * (-μ - 1) ≤ C * ((-μ) * (-μ) ^ t - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hC0
    have base : B ≤ C * ((-μ) ^ (t + 1) - 1) := by
      rw [hps]
      linarith
    rcases Nat.eq_zero_or_pos n with hn0 | hn0
    · subst hn0
      rw [List.take_zero, p8_N_nil]
      linarith
    · rcases k with _ | k
      · rw [p8_take0 n hn0]
        linarith
      · obtain ⟨n', s, _, hs', e⟩ := p8_dec k n hn0
        rw [e] at h ⊢
        have st := p8_N_step L μ ν hL hs hp hν (by linarith) ((p8U k).take n') s
        have l1 : 7 * p8eL ((p8U k).take n') ≤
            4 * p8eL (.y :: (p8tau ((p8U k).take n') ++ s)) := by
          have := p8_eL_tau ((p8U k).take n')
          rw [p8_eL_cons, p8_eL_app]
          omega
        have l1' : (7 * p8eL ((p8U k).take n') : ℝ) ≤
            4 * p8eL (.y :: (p8tau ((p8U k).take n') ++ s)) := by exact_mod_cast l1
        have l2 : (p8eL ((p8U k).take n') : ℝ) < (7 / 4) ^ t := by
          have : (7 / 4 : ℝ) ^ (t + 1) = 7 / 4 * (7 / 4) ^ t := by ring
          linarith
        have i1 := ih k n' l2
        have hsB : p8N L μ ν [.y] + p8N L μ ν s ≤ B := by
          rcases hs' with rfl | rfl | rfl
          · rw [p8_N_nil]
            linarith
          · linarith
          · linarith
        have m3 := mul_le_mul_of_nonneg_left i1 (show (0 : ℝ) ≤ -μ by linarith)
        rw [hps]
        nlinarith

theorem p8_dev (L μ ν : ℝ) (hνμ : 1 ≤ ν - μ) (n : ℕ) (hn : 1 ≤ n) :
    |(a n : ℝ) - (L ^ 2 + L) * n| ≤ p8N L μ ν ((p8U n).take n) := by
  have hk : n ≤ (p8U n).length := by
    have := p8_U_len n
    omega
  have ha := p8_a n n hn hk
  have hP : ((p8U n).take n).length = n := by
    rw [List.length_take]
    omega
  have hf := p8_f_eq L ((p8U n).take n)
  rw [hP, ← ha] at hf
  have e : p8h L ν ((p8U n).take n) + -p8h L μ ((p8U n).take n) =
      (μ - ν) * p8f L ((p8U n).take n) := by
    unfold p8h
    ring
  rw [hf] at e
  unfold p8N
  have h1 := abs_add_le (p8h L ν ((p8U n).take n)) (-p8h L μ ((p8U n).take n))
  rw [abs_neg, e, abs_mul] at h1
  have h2 : |μ - ν| = ν - μ := by
    rw [abs_sub_comm]
    exact abs_of_pos (by linarith)
  rw [h2] at h1
  have h3 := abs_nonneg ((a n : ℝ) - (L ^ 2 + L) * n)
  have h4 := mul_le_mul_of_nonneg_right hνμ h3
  linarith

theorem p8_tend (L μ ν : ℝ) (hL : L ^ 3 = 3 * L + 1) (hs : μ + ν = -L)
    (hp : μ * ν = L ^ 2 - 3) (hν : |ν| ≤ -μ) (hμ1 : μ < -1) (hμ2 : -μ < 7 / 4)
    (hνμ : 1 ≤ ν - μ) :
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (L ^ 2 + L)) := by
  obtain ⟨B, hB⟩ : ∃ B, B = p8N L μ ν [.y] + p8N L μ ν [.y] + p8N L μ ν [.y, .y] :=
    ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    have := p8_N_nonneg L μ ν [.y]
    have := p8_N_nonneg L μ ν [.y]
    have := p8_N_nonneg L μ ν [.y, .y]
    linarith
  obtain ⟨C, hCd⟩ : ∃ C : ℝ, C = B / (-μ - 1) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hCd]
    exact div_nonneg hB0 (by linarith)
  have hC : B ≤ C * (-μ - 1) := by
    rw [hCd, div_mul_cancel₀]
    linarith
  set q : ℝ := 4 * (-μ) / 7 with hqd
  have hq0 : 0 ≤ q := by rw [hqd]; linarith
  have hq1 : q < 1 := by rw [hqd]; linarith
  set K : ℝ := 7 * C * (-μ) with hKd
  have hK : 0 ≤ K := by rw [hKd]; nlinarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : (0 : ℝ) < K + 1)) hq1
  obtain ⟨N0, hN0⟩ := exists_nat_ge ((7 / 4 : ℝ) ^ (T + 1))
  refine ⟨max 1 N0, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN : (7 / 4 : ℝ) ^ (T + 1) ≤ n :=
    hN0.trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hk : n ≤ (p8U n).length := by
    have := p8_U_len n
    omega
  have ha := p8_a n n hn1 hk
  have hP : ((p8U n).take n).length = n := by
    rw [List.length_take]
    omega
  obtain ⟨e1, e2⟩ := p8_eL_lo ((p8U n).take n)
  rw [hP] at e1 e2
  have e1' : (n : ℝ) ≤ p8eL ((p8U n).take n) := by exact_mod_cast (by omega : n ≤ p8eL ((p8U n).take n))
  have e2' : (p8eL ((p8U n).take n) : ℝ) ≤ 7 * n := by exact_mod_cast e2
  have hE1 : (1 : ℝ) ≤ p8eL ((p8U n).take n) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  obtain ⟨t, ht1, ht2⟩ := exists_nat_pow_near hE1 (by norm_num : (1 : ℝ) < 7 / 4)
  have hTt : T ≤ t := by
    have h3 : (7 / 4 : ℝ) ^ (T + 1) < (7 / 4) ^ (t + 1) := by linarith
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 7 / 4)).mp h3
    omega
  have hN := p8_ind L μ ν B C hL hs hp hν hμ1 hB hC hC0 (t + 1) n n ht2
  have hd := p8_dev L μ ν hνμ n hn1
  rw [Real.dist_eq]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have e : (a n : ℝ) / n - (L ^ 2 + L) = ((a n : ℝ) - (L ^ 2 + L) * n) / n := by
    field_simp
  rw [e, abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
  have hpow : q ^ t * (7 / 4 : ℝ) ^ t = (-μ) ^ t := by
    rw [← mul_pow]
    congr 1
    rw [hqd]
    ring
  have hqT : q ^ t ≤ q ^ T := pow_le_pow_of_le_one hq0 hq1.le hTt
  have s1 : C * ((-μ) ^ (t + 1) - 1) ≤ C * (-μ) * (-μ) ^ t := by
    have : C * ((-μ) ^ (t + 1) - 1) = C * (-μ) * (-μ) ^ t - C := by ring
    linarith
  have s2 : C * (-μ) * (-μ) ^ t = C * (-μ) * q ^ t * (7 / 4 : ℝ) ^ t := by
    rw [← hpow]
    ring
  have hCm : 0 ≤ C * (-μ) := by nlinarith
  have s3 : C * (-μ) * q ^ t * (7 / 4 : ℝ) ^ t ≤ C * (-μ) * q ^ T * p8eL ((p8U n).take n) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hqT hCm) ht1 (by positivity) (by positivity)
  have s4 : C * (-μ) * q ^ T * p8eL ((p8U n).take n) ≤ C * (-μ) * q ^ T * (7 * n) :=
    mul_le_mul_of_nonneg_left e2' (by positivity)
  have s5 : K * q ^ T < ε := by
    have h5 := (lt_div_iff₀ (by linarith : (0 : ℝ) < K + 1)).mp hT
    have h6 : (0 : ℝ) ≤ q ^ T := pow_nonneg hq0 T
    nlinarith
  have s6 : K * q ^ T * n < ε * n := mul_lt_mul_of_pos_right s5 hnpos
  have s7 : C * (-μ) * q ^ T * (7 * n) = K * q ^ T * n := by
    rw [hKd]
    ring
  linarith

theorem p8_lam : ∃ L : ℝ, 18793 / 10000 ≤ L ∧ L ≤ 18794 / 10000 ∧ L ^ 3 = 3 * L + 1 := by
  have hc : ContinuousOn (fun t : ℝ => t ^ 3 - 3 * t - 1) (Set.Icc (18793 / 10000) (18794 / 10000)) := by
    fun_prop
  have h := intermediate_value_Icc (by norm_num : (18793 / 10000 : ℝ) ≤ 18794 / 10000) hc
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun t : ℝ => t ^ 3 - 3 * t - 1) (18793 / 10000))
      ((fun t : ℝ => t ^ 3 - 3 * t - 1) (18794 / 10000)) := by
    simp only [Set.mem_Icc]
    norm_num
  obtain ⟨L, ⟨h1, h2⟩, hL⟩ := h h0
  simp only at hL
  exact ⟨L, h1, h2, by linarith⟩

theorem p8_mu : ∃ μ : ℝ, -15321 / 10000 ≤ μ ∧ μ ≤ -15320 / 10000 ∧ μ ^ 3 = 3 * μ + 1 := by
  have hc : ContinuousOn (fun t : ℝ => t ^ 3 - 3 * t - 1)
      (Set.Icc (-15321 / 10000) (-15320 / 10000)) := by
    fun_prop
  have h := intermediate_value_Icc (by norm_num : (-15321 / 10000 : ℝ) ≤ -15320 / 10000) hc
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun t : ℝ => t ^ 3 - 3 * t - 1) (-15321 / 10000))
      ((fun t : ℝ => t ^ 3 - 3 * t - 1) (-15320 / 10000)) := by
    simp only [Set.mem_Icc]
    norm_num
  obtain ⟨μ, ⟨h1, h2⟩, hμ⟩ := h h0
  simp only at hμ
  exact ⟨μ, h1, h2, by linarith⟩

end A288316Corrected

open OMA.S_oeis_a288316_c2 A288316Corrected Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a288316_c2.main := by
  obtain ⟨L, hL1, hL2, hL⟩ := p8_lam
  obtain ⟨μ, hm1, hm2, hμ⟩ := p8_mu
  have key : (L - μ) * (L ^ 2 + L * μ + μ ^ 2 - 3) = 0 := by linear_combination hL - hμ
  have hq : L ^ 2 + L * μ + μ ^ 2 - 3 = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · exfalso
      linarith
    · exact h
  have hM1 : (541 / 100 : ℝ) ≤ L ^ 2 + L := by nlinarith
  have hM2 : L ^ 2 + L < 542 / 100 := by nlinarith
  have hν : |-L - μ| ≤ -μ := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨L ^ 2 + L, ⟨?_, ?_⟩,
    p8_tend L μ (-L - μ) hL (by ring) (by linear_combination (-1 : ℝ) * hq) hν (by linarith)
      (by linarith) (by linarith), ?_⟩
  · have e : (5.41 : ℝ) = 541 / 100 := by norm_num
    rw [e]
    exact hM1
  · have e : (5.42 : ℝ) = 542 / 100 := by norm_num
    rw [e]
    exact hM2
  · intro n hn
    obtain ⟨b1, b2⟩ := p8_bnd n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have c1 : (4 : ℝ) * n ≤ a n := by exact_mod_cast (by omega : 4 * n ≤ a n)
    have c2 : 5 * (a n : ℝ) ≤ 32 * n := by exact_mod_cast b2
    have d1 : (a n : ℝ) / n ≤ 32 / 5 := by
      rw [div_le_iff₀ hnpos]
      linarith
    have d2 : (4 : ℝ) ≤ (a n : ℝ) / n := by
      rw [le_div_iff₀ hnpos]
      linarith
    constructor <;> linarith
