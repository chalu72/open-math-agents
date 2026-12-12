import OMAStatements.S_oeis_a285564

import Mathlib

/-!
# OEIS A285564: a(n)/n -> m = 4.8996..., and -1 < a(n)/n - m < 2 for n >= 2

Blocks 001, 000001, 0000001 with the substitution x -> y, y -> xz, z -> xxy; m = L^2 + L with L the real root of
t^3 - 2t - 2; the discrepancy is controlled by a complex potential multiplied by the complex eigenvalue.
-/

namespace A285564Corrected
open OMA.S_oeis_a285564 Filter Topology

theorem q5_s1 (l : List ℕ) : step (0 :: 0 :: l) = 0 :: 0 :: 1 :: step l := by
  rw [step]

theorem q5_s2 (l : List ℕ) : step (1 :: l) = 0 :: 0 :: 0 :: step l := by
  rw [step]

theorem q5_s3 (b : ℕ) (l : List ℕ) (hb : b ≠ 0) : step (0 :: b :: l) = 0 :: step (b :: l) := by
  rcases b with _ | b
  · exact absurd rfl hb
  · rw [step] <;> (intros; simp_all)

theorem q5_s4 : step [0] = [0] := by
  rw [step] <;> (intros; simp_all) <;> rfl

theorem q5_s5 (c : ℕ) (l : List ℕ) (hc : 2 ≤ c) : step (c :: l) = c :: step l := by
  obtain ⟨b, rfl⟩ : ∃ b, c = b + 2 := ⟨c - 2, by omega⟩
  rw [step] <;> (intros; simp_all)

theorem q5_pc (c : ℕ) {l1 l2 : List ℕ} (h : l1 <+: l2) : c :: l1 <+: c :: l2 := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t, rfl⟩

theorem q5_pre0 (v : List ℕ) : [0] <+: step (0 :: v) := by
  rcases v with _ | ⟨b, v⟩
  · rw [q5_s4]
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [q5_s1]
      exact ⟨_, rfl⟩
    · rw [q5_s3 b v (by omega)]
      exact ⟨_, rfl⟩

theorem q5_mono : ∀ (N : ℕ) (w v : List ℕ), w.length ≤ N → step w <+: step (w ++ v) := by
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
        · rw [q5_s4]
          exact q5_pre0 v
        · simp only [List.length_cons] at hw
          simp only [List.cons_append]
          rcases Nat.eq_zero_or_pos b with rfl | hb
          · rw [q5_s1, q5_s1]
            exact q5_pc 0 (q5_pc 0 (q5_pc 1 (ih w v (by omega))))
          · rw [q5_s3 b w (by omega), q5_s3 b (w ++ v) (by omega)]
            have := ih (b :: w) v (by simp only [List.length_cons]; omega)
            simp only [List.cons_append] at this
            exact q5_pc 0 this
      · simp only [List.cons_append]
        rw [q5_s2, q5_s2]
        exact q5_pc 0 (q5_pc 0 (q5_pc 0 (ih w v (by omega))))
      · simp only [List.cons_append]
        rw [q5_s5 c w hc, q5_s5 c (w ++ v) hc]
        exact q5_pc c (ih w v (by omega))

theorem q5_slen : ∀ (N : ℕ) (w : List ℕ), w.length ≤ N → w.length ≤ (step w).length := by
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
        · rw [q5_s4]
        · simp only [List.length_cons] at hw
          rcases Nat.eq_zero_or_pos b with rfl | hb
          · rw [q5_s1]
            have := ih w (by omega)
            simp only [List.length_cons]
            omega
          · rw [q5_s3 b w (by omega)]
            have := ih (b :: w) (by simp only [List.length_cons]; omega)
            simp only [List.length_cons] at this ⊢
            omega
      · rw [q5_s2]
        have := ih w (by omega)
        simp only [List.length_cons]
        omega
      · rw [q5_s5 c w hc]
        have := ih w (by omega)
        simp only [List.length_cons]
        omega

theorem q5_it00 : ∀ k : ℕ, ∃ l, iter k = 0 :: 0 :: l ∧ k ≤ l.length := by
  intro k
  induction k with
  | zero => exact ⟨[], rfl, le_refl _⟩
  | succ k ih =>
    obtain ⟨l, hl, hk⟩ := ih
    refine ⟨1 :: step l, ?_, ?_⟩
    · show step (iter k) = _
      rw [hl, q5_s1]
    · have := q5_slen l.length l (le_refl _)
      simp only [List.length_cons]
      omega

inductive q5B
  | x
  | y
  | z

def q5bw : q5B → List ℕ
  | .x => [0, 0, 1]
  | .y => [0, 0, 0, 0, 0, 1]
  | .z => [0, 0, 0, 0, 0, 0, 1]

def q5sb : q5B → List ℕ
  | .x => [0, 0, 1, 0, 0, 0]
  | .y => [0, 0, 1, 0, 0, 1, 0, 0, 0, 0]
  | .z => [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0]

def q5enc : List q5B → List ℕ
  | [] => []
  | c :: u => q5bw c ++ q5enc u

def q5t1 : q5B → List q5B
  | .x => [.y]
  | .y => [.x, .z]
  | .z => [.x, .x, .y]

def q5tau : List q5B → List q5B
  | [] => []
  | c :: u => q5t1 c ++ q5tau u

def q5U : ℕ → List q5B
  | 0 => [.x]
  | k + 1 => .x :: q5tau (q5U k)

theorem q5_enc_app (u v : List q5B) : q5enc (u ++ v) = q5enc u ++ q5enc v := by
  induction u with
  | nil => rfl
  | cons c u ih => simp only [List.cons_append, q5enc, ih, List.append_assoc]

theorem q5_tau_app (u v : List q5B) : q5tau (u ++ v) = q5tau u ++ q5tau v := by
  induction u with
  | nil => rfl
  | cons c u ih => simp only [List.cons_append, q5tau, ih, List.append_assoc]

theorem q5_step_blk (c : q5B) (w : List ℕ) : step (q5bw c ++ w) = q5sb c ++ step w := by
  cases c
  · simp only [q5bw, q5sb, List.cons_append, List.nil_append]
    rw [q5_s1, q5_s2]
  · simp only [q5bw, q5sb, List.cons_append, List.nil_append]
    rw [q5_s1, q5_s1, q5_s3 1 _ (by omega), q5_s2]
  · simp only [q5bw, q5sb, List.cons_append, List.nil_append]
    rw [q5_s1, q5_s1, q5_s1, q5_s2]

theorem q5_sb (c : q5B) : q5sb c ++ [0, 0, 1] = [0, 0, 1] ++ q5enc (q5t1 c) := by
  cases c <;> rfl

theorem q5_step_enc (u : List q5B) :
    step (q5enc u) ++ [0, 0, 1] = [0, 0, 1] ++ q5enc (q5tau u) := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    rw [q5enc, q5_step_blk, List.append_assoc, ih, ← List.append_assoc, q5_sb c,
      List.append_assoc, q5tau, q5_enc_app]

theorem q5_iter_pre (k : ℕ) : iter k <+: q5enc (q5U k) := by
  induction k with
  | zero => exact ⟨[1], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    show step (iter k) <+: [0, 0, 1] ++ q5enc (q5tau (q5U k))
    rw [← q5_step_enc]
    have h1 := q5_mono (iter k).length (iter k) t (le_refl _)
    rw [ht] at h1
    exact h1.trans (List.prefix_append _ _)

theorem q5_tau_len (u : List q5B) : u.length ≤ (q5tau u).length := by
  induction u with
  | nil => exact le_refl _
  | cons c u ih =>
    rw [q5tau, List.length_append, List.length_cons]
    cases c <;> simp only [q5t1, List.length_cons, List.length_nil] <;> omega

theorem q5_tau2_len (u : List q5B) : 2 * u.length ≤ (q5tau (q5tau u)).length := by
  induction u with
  | nil => exact Nat.zero_le _
  | cons c u ih =>
    rw [q5tau, q5_tau_app, List.length_append, List.length_cons]
    cases c <;> simp only [q5t1, q5tau, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append, List.append_nil] <;> omega

theorem q5_U_pre (k : ℕ) : q5U k <+: q5U (k + 1) := by
  induction k with
  | zero => exact ⟨[.y], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨q5tau t, ?_⟩
    show (.x :: q5tau (q5U k)) ++ q5tau t = .x :: q5tau (q5U (k + 1))
    rw [← ht, q5_tau_app, List.cons_append]

theorem q5_U_pre_add (k d : ℕ) : q5U k <+: q5U (k + d) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (q5_U_pre (k + d))

theorem q5_U_len (k : ℕ) : k + 1 ≤ (q5U k).length := by
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    show k + 2 ≤ (.x :: q5tau (q5U k)).length
    have := q5_tau_len (q5U k)
    rw [List.length_cons]
    omega

theorem q5_U_head (k : ℕ) : ∃ r, q5U k = .x :: r := by
  cases k with
  | zero => exact ⟨[], rfl⟩
  | succ k => exact ⟨_, rfl⟩

theorem q5_enc_pre {u v : List q5B} (h : u <+: v) : q5enc u <+: q5enc v := by
  obtain ⟨t, rfl⟩ := h
  rw [q5_enc_app]
  exact List.prefix_append _ _

theorem q5_getD_prefix (i : ℕ) (l1 l2 : List ℕ) (hp : l1 <+: l2) (hi : i < l1.length) :
    l1.getD i 0 = l2.getD i 0 := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.getD_append _ _ _ _ hi]

theorem q5_W_eq (i k : ℕ) (h : i < (q5enc (q5U k)).length) : W i = (q5enc (q5U k)).getD i 0 := by
  obtain ⟨l, hl, hk⟩ := q5_it00 (i + 1)
  have hlen : i < (iter (i + 1)).length := by rw [hl]; simp only [List.length_cons]; omega
  have h1 : W i = (q5enc (q5U (i + 1))).getD i 0 :=
    q5_getD_prefix i _ _ (q5_iter_pre (i + 1)) hlen
  have hlen2 : i < (q5enc (q5U (i + 1))).length :=
    lt_of_lt_of_le hlen (q5_iter_pre (i + 1)).length_le
  rw [h1]
  rcases le_total (i + 1) k with hk | hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact q5_getD_prefix _ _ _ (q5_enc_pre (q5_U_pre_add _ _)) hlen2
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have hp := q5_enc_pre (q5_U_pre_add k d)
    rw [← hd] at hp
    exact (q5_getD_prefix _ _ _ hp h).symm

def q5C (q : ℕ) : ℕ := Nat.count (fun i => W i = 1) q

def q5z : List ℕ → ℕ
  | [] => 0
  | c :: t => (if c = 1 then 1 else 0) + q5z t

theorem q5_C_succ (q : ℕ) : q5C (q + 1) = q5C q + if W q = 1 then 1 else 0 := by
  unfold q5C
  rw [Nat.count_succ]

theorem q5_C_add (l : List ℕ) : ∀ q : ℕ, (∀ j, j < l.length → W (q + j) = l.getD j 0) →
    q5C (q + l.length) = q5C q + q5z l := by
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
    rw [e, ih (q + 1) ht, q5_C_succ, h0]
    simp only [q5z]
    omega

theorem q5_z_app (u v : List ℕ) : q5z (u ++ v) = q5z u + q5z v := by
  induction u with
  | nil => simp only [List.nil_append, q5z, Nat.zero_add]
  | cons c u ih => simp only [List.cons_append, q5z, ih]; omega

theorem q5_z_enc (u : List q5B) : q5z (q5enc u) = u.length := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    rw [q5enc, q5_z_app, ih, List.length_cons]
    cases c <;> simp only [q5bw, q5z] <;> norm_num <;> omega

theorem q5_C_enc (k : ℕ) (v : List q5B) (hv : v <+: q5U k) :
    q5C (q5enc v).length = v.length := by
  have hp := q5_enc_pre hv
  have h1 := q5_C_add (q5enc v) 0 (by
    intro j hj
    rw [Nat.zero_add, q5_getD_prefix j _ _ hp hj]
    exact q5_W_eq j k (lt_of_lt_of_le hj hp.length_le))
  have c0 : q5C 0 = 0 := Nat.count_zero _
  rw [Nat.zero_add, c0, Nat.zero_add, q5_z_enc] at h1
  exact h1

theorem q5_a_of (p : ℕ) (h : W p = 1) : a (q5C p + 1) = p + 1 := by
  unfold a q5C
  rw [Nat.add_sub_cancel, Nat.nth_count (p := fun i => W i = 1) h]

def q5eL (u : List q5B) : ℕ := (q5enc u).length

theorem q5_a (k n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ (q5U k).length) :
    a n = q5eL ((q5U k).take n) := by
  have hv : (q5U k).take n <+: q5U k := List.take_prefix n _
  have hvl : ((q5U k).take n).length = n := by
    rw [List.length_take]
    omega
  rcases List.eq_nil_or_concat ((q5U k).take n) with h0 | ⟨v', c, hc⟩
  · rw [h0] at hvl
    simp only [List.length_nil] at hvl
    omega
  · rw [List.concat_eq_append] at hc
    have hC := q5_C_enc k _ hv
    have hC' := q5_C_enc k v' (by rw [hc] at hv; exact (List.prefix_append _ _).trans hv)
    have hp := q5_enc_pre hv
    rw [hc, q5_enc_app] at hp hC
    have hlen1 : (q5enc v' ++ q5enc [c]).length = (q5enc v').length + (q5bw c).length := by
      rw [List.length_append]
      cases c <;> rfl
    have hbw : 1 ≤ (q5bw c).length := by cases c <;> simp [q5bw]
    set p := (q5enc v').length + (q5bw c).length - 1 with hpdef
    have hW : W p = 1 := by
      have hpl : p < (q5enc v' ++ q5enc [c]).length := by rw [hlen1]; omega
      rw [q5_W_eq p k (lt_of_lt_of_le hpl hp.length_le), ← q5_getD_prefix p _ _ hp hpl,
        List.getD_append_right _ _ _ _ (by omega)]
      have e : p - (q5enc v').length = (q5bw c).length - 1 := by omega
      rw [e]
      cases c <;> rfl
    have hs := q5_C_succ p
    rw [if_pos hW, (by omega : p + 1 = (q5enc v' ++ q5enc [c]).length), hC] at hs
    have ha := q5_a_of p hW
    have e2 : q5C p + 1 = n := by rw [← hvl, hc]; omega
    rw [e2] at ha
    rw [ha, hc]
    unfold q5eL
    rw [q5_enc_app, hlen1]
    omega

theorem q5_take_t1 (c : q5B) (r : ℕ) (hr : r < (q5t1 c).length) :
    ∃ j, j ≤ 2 ∧ (q5t1 c).take r = List.replicate j .x := by
  refine ⟨r, ?_, ?_⟩
  · cases c <;> simp only [q5t1, List.length_cons, List.length_nil] at hr <;> omega
  · cases c <;> simp only [q5t1, List.length_cons, List.length_nil] at hr <;> interval_cases r <;>
      rfl

theorem q5_take_tau : ∀ (u : List q5B) (r : ℕ), ∃ n' j, n' ≤ u.length ∧ j ≤ 2 ∧
    (q5tau u).take r = q5tau (u.take n') ++ List.replicate j .x := by
  intro u
  induction u with
  | nil =>
    intro r
    refine ⟨0, 0, le_refl _, by omega, ?_⟩
    simp only [q5tau, List.take_nil, List.replicate_zero, List.append_nil]
  | cons c u ih =>
    intro r
    rw [q5tau]
    rcases lt_or_ge r (q5t1 c).length with hr | hr
    · obtain ⟨j, hj, hjr⟩ := q5_take_t1 c r hr
      refine ⟨0, j, Nat.zero_le _, hj, ?_⟩
      rw [List.take_append_of_le_length hr.le, hjr, List.take_zero, q5tau, List.nil_append]
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
      obtain ⟨n', j, hn', hj, h⟩ := ih r'
      refine ⟨n' + 1, j, by simp only [List.length_cons]; omega, hj, ?_⟩
      rw [List.take_length_add_append, h, List.take_succ_cons, q5tau, List.append_assoc]

theorem q5_dec (k n : ℕ) (hn : 1 ≤ n) : ∃ n' j, n' ≤ (q5U k).length ∧ j ≤ 2 ∧ (n' = 0 → j = 0) ∧
    (q5U (k + 1)).take n = .x :: (q5tau ((q5U k).take n') ++ List.replicate j .x) := by
  obtain ⟨n0, rfl⟩ : ∃ n0, n = n0 + 1 := ⟨n - 1, by omega⟩
  obtain ⟨n', j, h1, h2, h3⟩ := q5_take_tau (q5U k) n0
  refine ⟨n', j, h1, h2, ?_, ?_⟩
  · intro h0
    subst h0
    obtain ⟨r, hr⟩ := q5_U_head k
    rw [hr, List.take_zero] at h3
    rcases j with _ | j
    · rfl
    · exfalso
      rcases n0 with _ | n0
      · simp [q5tau, List.replicate_succ] at h3
      · simp [q5tau, q5t1, List.replicate_succ] at h3
  · show List.take (n0 + 1) (.x :: q5tau (q5U k)) = _
    rw [List.take_succ_cons, h3]

theorem q5_eL_cons (c : q5B) (u : List q5B) : q5eL (c :: u) = (q5bw c).length + q5eL u := by
  unfold q5eL
  rw [q5enc, List.length_append]

theorem q5_eL_app (u v : List q5B) : q5eL (u ++ v) = q5eL u + q5eL v := by
  unfold q5eL
  rw [q5_enc_app, List.length_append]

theorem q5_eL_rep (j : ℕ) : q5eL (List.replicate j .x) = 3 * j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ, q5_eL_cons, ih]
    have : (q5bw .x).length = 3 := rfl
    omega

theorem q5_t1x : (q5t1 .x).length = 1 ∧ q5eL (q5t1 .x) = 6 := ⟨rfl, rfl⟩
theorem q5_t1y : (q5t1 .y).length = 2 ∧ q5eL (q5t1 .y) = 10 := ⟨rfl, rfl⟩
theorem q5_t1z : (q5t1 .z).length = 3 ∧ q5eL (q5t1 .z) = 12 := ⟨rfl, rfl⟩

theorem q5_lo (u : List q5B) : 4 * (q5tau u).length ≤ q5eL (q5tau u) := by
  induction u with
  | nil => exact Nat.zero_le _
  | cons c u ih =>
    rw [q5tau, q5_eL_app, List.length_append]
    cases c
    · have := q5_t1x; omega
    · have := q5_t1y; omega
    · have := q5_t1z; omega

theorem q5_hi (u : List q5B) : 2 * q5eL (q5tau u) ≤ 13 * (q5tau u).length := by
  induction u with
  | nil => exact Nat.zero_le _
  | cons c u ih =>
    rw [q5tau, q5_eL_app, List.length_append]
    cases c
    · have := q5_t1x; omega
    · have := q5_t1y; omega
    · have := q5_t1z; omega

theorem q5_lo2 (u : List q5B) : 4 * (q5tau (.x :: u)).length + 2 ≤ q5eL (q5tau (.x :: u)) := by
  rw [q5tau, q5_eL_app, List.length_append]
  have := q5_t1x
  have := q5_lo u
  omega

theorem q5_bnd (k n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ (q5U k).length) :
    4 * n ≤ q5eL ((q5U k).take n) + 1 ∧ 2 * q5eL ((q5U k).take n) + 7 ≤ 13 * n := by
  rcases k with _ | k
  · have hl : (q5U 0).length = 1 := rfl
    obtain rfl : n = 1 := by omega
    have e : q5eL ((q5U 0).take 1) = 3 := rfl
    omega
  · obtain ⟨n', j, hn', hj, h0, hd⟩ := q5_dec k n h1
    have hlen : ((q5U (k + 1)).take n).length = n := by
      rw [List.length_take]
      omega
    rw [hd] at hlen ⊢
    simp only [List.length_cons, List.length_append, List.length_replicate] at hlen
    rw [q5_eL_cons, q5_eL_app, q5_eL_rep]
    have hbx : (q5bw .x).length = 3 := rfl
    have lo := q5_lo ((q5U k).take n')
    have hi := q5_hi ((q5U k).take n')
    rcases Nat.eq_zero_or_pos n' with hz | hpos
    · have := h0 hz
      omega
    · obtain ⟨r, hr⟩ := q5_U_head k
      obtain ⟨m', rfl⟩ : ∃ m', n' = m' + 1 := ⟨n' - 1, by omega⟩
      have hh : (q5U k).take (m' + 1) = .x :: r.take m' := by
        rw [hr, List.take_succ_cons]
      have := q5_lo2 (r.take m')
      rw [← hh] at this
      omega

def q5wt (L : ℝ) : q5B → ℝ
  | .x => 3 - (L ^ 2 + L)
  | .y => 6 - (L ^ 2 + L)
  | .z => 7 - (L ^ 2 + L)

def q5f (L : ℝ) : List q5B → ℝ
  | [] => 0
  | c :: u => q5wt L c + q5f L u

theorem q5_f_app (L : ℝ) (u v : List q5B) : q5f L (u ++ v) = q5f L u + q5f L v := by
  induction u with
  | nil => simp [q5f]
  | cons c u ih =>
    simp only [List.cons_append, q5f, ih]
    ring

theorem q5_f_eq (L : ℝ) (u : List q5B) : q5f L u = (q5eL u : ℝ) - (L ^ 2 + L) * u.length := by
  induction u with
  | nil => simp [q5f, q5eL, q5enc]
  | cons c u ih =>
    rw [q5f, ih, q5_eL_cons]
    cases c <;> simp [q5wt, q5bw] <;> ring

theorem q5_rec (L : ℝ) (hL : L ^ 3 = 2 * L + 2) (u : List q5B) :
    q5f L (q5tau (q5tau u)) + L * q5f L (q5tau u) + (L ^ 2 - 2) * q5f L u = 0 := by
  induction u with
  | nil => simp [q5f, q5tau]
  | cons c u ih =>
    rw [q5tau, q5_tau_app, q5_f_app, q5_f_app, q5f]
    cases c
    · simp [q5t1, q5tau, q5f, q5wt]
      linear_combination ih + (-L - 2) * hL
    · simp [q5t1, q5tau, q5f, q5wt]
      linear_combination ih + (-L - 3) * hL
    · simp [q5t1, q5tau, q5f, q5wt]
      linear_combination ih + (-L - 4) * hL

noncomputable def q5Z (L s : ℝ) (u : List q5B) : ℂ := ⟨q5f L (q5tau u) + L / 2 * q5f L u, s * q5f L u⟩

theorem q5_Z_app (L s : ℝ) (u v : List q5B) : q5Z L s (u ++ v) = q5Z L s u + q5Z L s v := by
  apply Complex.ext
  · simp only [q5Z, Complex.add_re, q5_tau_app, q5_f_app]
    ring
  · simp only [q5Z, Complex.add_im, q5_f_app]
    ring

theorem q5_Z_nil (L s : ℝ) : q5Z L s [] = 0 := by
  apply Complex.ext <;> simp [q5Z, q5f, q5tau]

theorem q5_Z_tau (L s : ℝ) (hL : L ^ 3 = 2 * L + 2) (hs : s ^ 2 = 3 * L ^ 2 / 4 - 2)
    (u : List q5B) : q5Z L s (q5tau u) = ⟨-L / 2, s⟩ * q5Z L s u := by
  have h := q5_rec L hL u
  apply Complex.ext
  · simp only [q5Z, Complex.mul_re]
    linear_combination h + q5f L u * hs
  · simp only [q5Z, Complex.mul_im]
    ring

theorem q5_step_norm (L s : ℝ) (hL : L ^ 3 = 2 * L + 2) (hs : s ^ 2 = 3 * L ^ 2 / 4 - 2)
    (P : List q5B) (j : ℕ) (hj : j ≤ 2) :
    ‖q5Z L s (.x :: (q5tau P ++ List.replicate j .x))‖ ≤
      3 * ‖q5Z L s [.x]‖ + ‖(⟨-L / 2, s⟩ : ℂ)‖ * ‖q5Z L s P‖ := by
  have e : ∀ w : List q5B, q5Z L s (.x :: w) = q5Z L s [.x] + q5Z L s w :=
    fun w => q5_Z_app L s [.x] w
  rw [e, q5_Z_app, q5_Z_tau L s hL hs]
  have hx := norm_nonneg (q5Z L s [.x])
  have hr : ‖q5Z L s (List.replicate j .x)‖ ≤ 2 * ‖q5Z L s [.x]‖ := by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [List.replicate_zero, q5_Z_nil, norm_zero]
      linarith
    · rw [show List.replicate 1 q5B.x = [.x] from rfl]
      linarith
    · rw [show List.replicate 2 q5B.x = [.x] ++ [.x] from rfl, q5_Z_app]
      have := norm_add_le (q5Z L s [.x]) (q5Z L s [.x])
      linarith
  have h1 := norm_add_le (q5Z L s [.x])
    ((⟨-L / 2, s⟩ : ℂ) * q5Z L s P + q5Z L s (List.replicate j .x))
  have h2 := norm_add_le ((⟨-L / 2, s⟩ : ℂ) * q5Z L s P) (q5Z L s (List.replicate j .x))
  rw [norm_mul] at h2
  linarith

theorem q5_ind (L s B r q C : ℝ) (hL : L ^ 3 = 2 * L + 2) (hs : s ^ 2 = 3 * L ^ 2 / 4 - 2)
    (hBd : B = 3 * ‖q5Z L s [.x]‖) (hr : r = ‖(⟨-L / 2, s⟩ : ℂ)‖) (hq : q = r ^ 2)
    (hq1 : 1 < q) (hC0 : 0 ≤ C) (hC : B * (1 + r) ≤ C * (q - 1)) :
    ∀ t k n, n ≤ (q5U k).length → n < 2 ^ t → ‖q5Z L s ((q5U k).take n)‖ ≤ C * (q ^ t - 1) := by
  have hr0 : 0 ≤ r := by rw [hr]; exact norm_nonneg _
  have hB0 : 0 ≤ B := by rw [hBd]; positivity
  have hrr : r * r = q := by rw [hq]; ring
  have stp : ∀ (P : List q5B) (j : ℕ), j ≤ 2 →
      ‖q5Z L s (.x :: (q5tau P ++ List.replicate j .x))‖ ≤ B + r * ‖q5Z L s P‖ := by
    intro P j hj
    rw [hBd, hr]
    exact q5_step_norm L s hL hs P j hj
  have hZx : ‖q5Z L s [.x]‖ ≤ B := by
    have h := stp [] 0 (by omega)
    have e : (q5B.x :: (q5tau [] ++ List.replicate 0 q5B.x) : List q5B) = [.x] := rfl
    rw [q5_Z_nil, norm_zero, mul_zero, add_zero, e] at h
    exact h
  have hBr : B ≤ B * (1 + r) := by nlinarith
  intro t
  induction t with
  | zero =>
    intro k n _ hn
    obtain rfl : n = 0 := by simp at hn; omega
    rw [List.take_zero, q5_Z_nil, norm_zero]
    simp
  | succ t ih =>
    intro k n hk hn
    have hqt : 1 ≤ q ^ t := one_le_pow₀ hq1.le
    have hqt1 : q ^ (t + 1) = q * q ^ t := by ring
    have base : B * (1 + r) ≤ C * (q ^ (t + 1) - 1) := by
      have h3 : q - 1 ≤ q * q ^ t - 1 := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 hC0
      rw [hqt1]
      linarith
    rcases Nat.eq_zero_or_pos n with hn0 | hn0
    · subst hn0
      rw [List.take_zero, q5_Z_nil, norm_zero]
      nlinarith
    · rcases k with _ | k
      · have hl : (q5U 0).length = 1 := rfl
        obtain rfl : n = 1 := by omega
        have e : (q5U 0).take 1 = [.x] := rfl
        rw [e]
        linarith
      · obtain ⟨n', j, hn', hj, _, hd⟩ := q5_dec k n hn0
        have hlen : ((q5U (k + 1)).take n).length = n := by
          rw [List.length_take]
          omega
        rw [hd] at hlen ⊢
        have s1 := stp ((q5U k).take n') j hj
        rcases Nat.eq_zero_or_pos n' with hz | hz
        · subst hz
          simp only [List.take_zero] at s1 ⊢
          rw [q5_Z_nil, norm_zero, mul_zero, add_zero] at s1
          linarith
        · rcases k with _ | k
          · have hl : (q5U 0).length = 1 := rfl
            obtain rfl : n' = 1 := by omega
            have e : (q5U 0).take 1 = [.x] := rfl
            rw [e] at s1 ⊢
            have := mul_le_mul_of_nonneg_left hZx hr0
            nlinarith
          · obtain ⟨n'', j', hn'', hj', _, hd'⟩ := q5_dec k n' hz
            have s2 := stp ((q5U k).take n'') j' hj'
            rw [← hd'] at s2
            have hP : ((q5U k).take n'').length = n'' := by
              rw [List.length_take]
              omega
            have hl3 : 1 + 2 * n'' ≤ (q5tau ((q5U (k + 1)).take n')).length := by
              rw [hd', q5tau, q5_tau_app, List.length_append, List.length_append]
              have := q5_tau2_len ((q5U k).take n'')
              have := q5_t1x
              omega
            simp only [List.length_cons, List.length_append, List.length_replicate] at hlen
            have hn'' : n'' < 2 ^ t := by
              rw [pow_succ] at hn
              omega
            have ih2 := ih k n'' (by omega) hn''
            have m1 : r * ‖q5Z L s ((q5U (k + 1)).take n')‖ ≤
                r * B + q * ‖q5Z L s ((q5U k).take n'')‖ := by
              have := mul_le_mul_of_nonneg_left s2 hr0
              have e : r * (B + r * ‖q5Z L s ((q5U k).take n'')‖) =
                  r * B + q * ‖q5Z L s ((q5U k).take n'')‖ := by
                rw [← hrr]
                ring
              linarith
            have m2 := mul_le_mul_of_nonneg_left ih2 (by linarith : (0 : ℝ) ≤ q)
            rw [hqt1]
            linarith

theorem q5_dev (L s B r q C : ℝ) (hL : L ^ 3 = 2 * L + 2) (hs : s ^ 2 = 3 * L ^ 2 / 4 - 2)
    (hBd : B = 3 * ‖q5Z L s [.x]‖) (hr : r = ‖(⟨-L / 2, s⟩ : ℂ)‖) (hq : q = r ^ 2)
    (hq1 : 1 < q) (hC0 : 0 ≤ C) (hC : B * (1 + r) ≤ C * (q - 1)) (hs0 : 0 < s)
    (n : ℕ) (hn : 1 ≤ n) :
    |(a n : ℝ) / n - (L ^ 2 + L)| ≤ C * q / s * (q / 2) ^ (Nat.log 2 n) := by
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hk : n ≤ (q5U n).length := by
    have := q5_U_len n
    omega
  have hb := q5_ind L s B r q C hL hs hBd hr hq hq1 hC0 hC (Nat.log 2 n + 1) n n hk h1
  have ha := q5_a n n hn hk
  have hP : ((q5U n).take n).length = n := by
    rw [List.length_take]
    omega
  have hf := q5_f_eq L ((q5U n).take n)
  rw [hP, ← ha] at hf
  have him := Complex.abs_im_le_norm (q5Z L s ((q5U n).take n))
  have him' : (q5Z L s ((q5U n).take n)).im = s * q5f L ((q5U n).take n) := rfl
  rw [him', abs_mul, abs_of_pos hs0, hf] at him
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h2r : (2 : ℝ) ^ (Nat.log 2 n) ≤ n := by exact_mod_cast h2
  have e : (a n : ℝ) / n - (L ^ 2 + L) = ((a n : ℝ) - (L ^ 2 + L) * n) / n := by
    field_simp
  rw [e, abs_div, abs_of_pos hnpos, div_le_iff₀ hnpos]
  have hq0 : 0 < q := by linarith
  have hK : 0 ≤ C * q / s * (q / 2) ^ (Nat.log 2 n) :=
    mul_nonneg (div_nonneg (mul_nonneg hC0 hq0.le) hs0.le) (pow_nonneg (by linarith) _)
  have e2 : C * q / s * (q / 2) ^ (Nat.log 2 n) * 2 ^ (Nat.log 2 n) =
      C * q ^ (Nat.log 2 n + 1) / s := by
    rw [div_pow]
    field_simp
    ring
  have hmono := mul_le_mul_of_nonneg_left h2r hK
  have hqp : 0 ≤ q ^ (Nat.log 2 n + 1) := pow_nonneg hq0.le _
  have h5 : |(a n : ℝ) - (L ^ 2 + L) * n| ≤ C * q ^ (Nat.log 2 n + 1) / s := by
    rw [le_div_iff₀ hs0]
    nlinarith
  linarith

theorem q5_lam : ∃ L : ℝ, 17692 / 10000 ≤ L ∧ L ≤ 17693 / 10000 ∧ L ^ 3 = 2 * L + 2 := by
  have hc : ContinuousOn (fun t : ℝ => t ^ 3 - 2 * t - 2) (Set.Icc (17692 / 10000) (17693 / 10000)) := by
    fun_prop
  have h := intermediate_value_Icc (by norm_num : (17692 / 10000 : ℝ) ≤ 17693 / 10000) hc
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun t : ℝ => t ^ 3 - 2 * t - 2) (17692 / 10000))
      ((fun t : ℝ => t ^ 3 - 2 * t - 2) (17693 / 10000)) := by
    simp only [Set.mem_Icc]
    norm_num
  obtain ⟨L, ⟨h1, h2⟩, hL⟩ := h h0
  simp only at hL
  exact ⟨L, h1, h2, by linarith⟩

theorem q5_tend (L : ℝ) (hL1 : 17692 / 10000 ≤ L) (hL2 : L ≤ 17693 / 10000)
    (hL : L ^ 3 = 2 * L + 2) : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (L ^ 2 + L)) := by
  have hpos : 0 < 3 * L ^ 2 / 4 - 2 := by nlinarith
  obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, s ^ 2 = 3 * L ^ 2 / 4 - 2 ∧ 0 < s :=
    ⟨Real.sqrt (3 * L ^ 2 / 4 - 2), Real.sq_sqrt hpos.le, Real.sqrt_pos.mpr hpos⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖(⟨-L / 2, s⟩ : ℂ)‖ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = r ^ 2 := ⟨_, rfl⟩
  have hqL : q = L ^ 2 - 2 := by
    rw [hq, hr, Complex.sq_norm, Complex.normSq_mk]
    linear_combination hs
  have hq1 : 1 < q := by rw [hqL]; nlinarith
  have hq2 : q < 2 := by rw [hqL]; nlinarith
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, B = 3 * ‖q5Z L s [.x]‖ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBd]; positivity
  have hr0 : 0 ≤ r := by rw [hr]; exact norm_nonneg _
  obtain ⟨C, hCd⟩ : ∃ C : ℝ, C = B * (1 + r) / (q - 1) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hCd]
    exact div_nonneg (mul_nonneg hB0 (by linarith)) (by linarith)
  have hC : B * (1 + r) ≤ C * (q - 1) := by
    rw [hCd, div_mul_cancel₀]
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hK : 0 ≤ C * q / s := div_nonneg (mul_nonneg hC0 (by linarith)) hs0.le
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one
    (div_pos hε (by linarith : (0 : ℝ) < C * q / s + 1)) (by linarith : q / 2 < 1)
  refine ⟨2 ^ T, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn
  rw [Real.dist_eq]
  have hd := q5_dev L s B r q C hL hs hBd hr hq hq1 hC0 hC hs0 n hn1
  have hlog : T ≤ Nat.log 2 n := by
    have := Nat.log_mono_right (b := 2) hn
    rwa [Nat.log_pow (by norm_num)] at this
  have hp := pow_le_pow_of_le_one (by linarith : (0 : ℝ) ≤ q / 2) (by linarith) hlog
  have hqT : 0 ≤ (q / 2) ^ T := pow_nonneg (by linarith) T
  have h3 := mul_le_mul_of_nonneg_left hp hK
  have h4 := (lt_div_iff₀ (by linarith : (0 : ℝ) < C * q / s + 1)).mp hT
  nlinarith

theorem q5_vals : a 2 = 9 ∧ a 3 = 12 ∧ a 4 = 19 ∧ a 5 = 25 ∧ a 6 = 28 ∧ a 7 = 31 ∧ a 8 = 37 ∧
    a 9 = 40 := by
  have hl : (q5U 4).length = 14 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [q5_a 4 _ (by norm_num) (by omega)]; decide)

theorem q5_bounds (m : ℝ) (hm1 : 489 / 100 ≤ m) (hm2 : m < 49 / 10) (n : ℕ) (hn : 2 ≤ n) :
    -1 < (a n : ℝ) / n - m ∧ (a n : ℝ) / n - m < 2 := by
  rcases (by omega : n ≤ 9 ∨ 10 ≤ n) with h | h
  · obtain ⟨v2, v3, v4, v5, v6, v7, v8, v9⟩ := q5_vals
    interval_cases n <;> simp only [v2, v3, v4, v5, v6, v7, v8, v9] <;> norm_num <;>
      constructor <;> linarith
  · have hk := q5_U_len n
    obtain ⟨b1, b2⟩ := q5_bnd n n (by omega) (by omega)
    rw [← q5_a n n (by omega) (by omega)] at b1 b2
    have c1 : (4 : ℝ) * n ≤ a n + 1 := by exact_mod_cast b1
    have c2 : 2 * (a n : ℝ) + 7 ≤ 13 * n := by exact_mod_cast b2
    have hn10 : (10 : ℝ) ≤ n := by exact_mod_cast h
    have hpos : (0 : ℝ) < n := by linarith
    have m1 : m * n < 49 / 10 * n := mul_lt_mul_of_pos_right hm2 hpos
    have m2 : 489 / 100 * n ≤ m * n := mul_le_mul_of_nonneg_right hm1 hpos.le
    have l1 : m - 1 < (a n : ℝ) / n := by
      rw [lt_div_iff₀ hpos]
      linarith
    have l2 : (a n : ℝ) / n < m + 2 := by
      rw [div_lt_iff₀ hpos]
      linarith
    constructor <;> linarith

end A285564Corrected

open OMA.S_oeis_a285564 A285564Corrected Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a285564.main := by
  obtain ⟨L, hL1, hL2, hL⟩ := q5_lam
  have hm1 : (489 / 100 : ℝ) ≤ L ^ 2 + L := by nlinarith
  have hm2 : L ^ 2 + L < 49 / 10 := by nlinarith
  refine ⟨L ^ 2 + L, ⟨?_, ?_⟩, q5_tend L hL1 hL2 hL, q5_bounds (L ^ 2 + L) hm1 hm2⟩
  · have e : (4.89 : ℝ) = 489 / 100 := by norm_num
    rw [e]
    exact hm1
  · have e : (4.90 : ℝ) = 49 / 10 := by norm_num
    rw [e]
    exact hm2

