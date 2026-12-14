import OMAStatements.S_oeis_a288928

import Mathlib

/-!
# OEIS A288928: a(n)/n → m = 3.53… and -1 < m - a(n)/n < 3

The word is cut into finitely many blocks on which one pass acts as a substitution;
the limit is 1/2 − λ/4 − 3λ²/4 + λ³/2 + λ⁴/4 = 3.53306… with λ the root of x⁵ − x⁴ − x³ − 3x + 2 near 1.846.
-/

namespace A288928Corrected
open OMA.S_oeis_a288928 Filter Topology

theorem p9_s00 (l : List ℕ) : step (0 :: 0 :: l) = 1 :: 0 :: 0 :: 0 :: step l := by
  rw [step]

theorem p9_s10 (l : List ℕ) : step (1 :: 0 :: l) = 0 :: 0 :: 0 :: 1 :: step l := by
  rw [step]

theorem p9_s01 (l : List ℕ) : step (0 :: 1 :: l) = 0 :: step (1 :: l) := by
  rw [step] <;> (intros; simp_all)

theorem p9_s11 (l : List ℕ) : step (1 :: 1 :: l) = 1 :: step (1 :: l) := by
  rw [step] <;> (intros; simp_all)

theorem p9_one (c : ℕ) : step [c] = [c] := by
  rw [step] <;> (intros; simp_all) <;> rfl

theorem p9_cls (c b : ℕ) (l : List ℕ) : (c = 0 ∧ b = 0) ∨ (c = 1 ∧ b = 0) ∨
    step (c :: b :: l) = c :: step (b :: l) := by
  rcases c with _ | _ | c <;> rcases b with _ | _ | b
  · exact Or.inl ⟨rfl, rfl⟩
  all_goals first
    | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | exact Or.inr (Or.inr (by rw [step] <;> (intros; simp_all)))

theorem p9_st1 (c : ℕ) (l : List ℕ) (hl : l = [] ∨ ∃ r, l = 1 :: r) : step (c :: l) = c :: step l := by
  rcases hl with rfl | ⟨r, rfl⟩
  · rw [p9_one]
    rfl
  · rcases p9_cls c 1 r with ⟨_, h⟩ | ⟨_, h⟩ | h
    · exact absurd h (by omega)
    · exact absurd h (by omega)
    · exact h

theorem p9_split : ∀ (N : ℕ) (w v : List ℕ), w.length ≤ N → (v = [] ∨ ∃ r, v = 1 :: r) →
    step (w ++ v) = step w ++ step v := by
  intro N
  induction N with
  | zero =>
    intro w v hw _
    have hw0 : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst hw0
    rfl
  | succ N ih =>
    intro w v hw hv
    rcases w with _ | ⟨c, w⟩
    · rfl
    · rcases w with _ | ⟨b, w⟩
      · rw [List.singleton_append, p9_st1 c v hv, p9_one]
        rfl
      · simp only [List.length_cons] at hw
        simp only [List.cons_append]
        rcases p9_cls c b w with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h1
        · rw [p9_s00, p9_s00, ih w v (by omega) hv]
          rfl
        · rw [p9_s10, p9_s10, ih w v (by omega) hv]
          rfl
        · rcases p9_cls c b (w ++ v) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h2
          · rw [p9_s00, p9_s00, ih w v (by omega) hv]
            rfl
          · rw [p9_s10, p9_s10, ih w v (by omega) hv]
            rfl
          · rw [h1, h2]
            have := ih (b :: w) v (by simp only [List.length_cons]; omega) hv
            simp only [List.cons_append] at this
            rw [this]
            rfl

inductive p9B
  | A
  | B
  | C
  | D
  | E

def p9bw : p9B → List ℕ
  | .A => [1, 0, 0, 0]
  | .B => [1, 0, 0, 0, 1]
  | .C => [1, 0, 0, 0, 0]
  | .D => [1, 0, 0, 0, 0, 0, 0, 1]
  | .E => [1, 0, 0, 0, 0, 0, 0, 0, 1]

def p9sb : p9B → List ℕ
  | .A => [0, 0, 0, 1, 1, 0, 0, 0]
  | .B => [0, 0, 0, 1, 1, 0, 0, 0, 1]
  | .C => [0, 0, 0, 1, 1, 0, 0, 0, 0]
  | .D => [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1]
  | .E => [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]

def p9enc : List p9B → List ℕ
  | [] => []
  | c :: u => p9bw c ++ p9enc u

def p9t1 : p9B → List p9B
  | .A => [.D]
  | .B => [.A, .B]
  | .C => [.E]
  | .D => [.A, .C, .B]
  | .E => [.A, .A, .A, .B]

def p9tau : List p9B → List p9B
  | [] => []
  | c :: u => p9t1 c ++ p9tau u

def p9G : ℕ → List p9B
  | 0 => []
  | k + 1 => .C :: .B :: p9tau (p9tau (p9G k))

theorem p9_enc_app (u v : List p9B) : p9enc (u ++ v) = p9enc u ++ p9enc v := by
  induction u with
  | nil => rfl
  | cons c u ih => simp only [List.cons_append, p9enc, ih, List.append_assoc]

theorem p9_tau_app (u v : List p9B) : p9tau (u ++ v) = p9tau u ++ p9tau v := by
  induction u with
  | nil => rfl
  | cons c u ih => simp only [List.cons_append, p9tau, ih, List.append_assoc]

theorem p9_enc_head (u : List p9B) : p9enc u = [] ∨ ∃ r, p9enc u = 1 :: r := by
  rcases u with _ | ⟨c, u⟩
  · left
    rfl
  · right
    cases c <;> exact ⟨_, rfl⟩

theorem p9_step_blk (c : p9B) (w : List ℕ) (hw : w = [] ∨ ∃ r, w = 1 :: r) :
    step (p9bw c ++ w) = p9sb c ++ step w := by
  cases c <;> simp only [p9bw, p9sb, List.cons_append, List.nil_append, p9_s00, p9_s10, p9_s01,
    p9_st1 0 w hw, p9_st1 1 w hw]

theorem p9_conj (u : List p9B) : step (p9enc u) ++ [0, 0, 0, 1] = [0, 0, 0, 1] ++ p9enc (p9tau u) := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    rw [p9enc, p9_step_blk c _ (p9_enc_head u), List.append_assoc, ih, p9tau, p9_enc_app,
      ← List.append_assoc, ← List.append_assoc]
    congr 1
    cases c <;> rfl

theorem p9_L1 (u : List p9B) : step (p9enc (u ++ [.A])) = [0, 0, 0, 1] ++ p9enc (p9tau u ++ [.A]) := by
  have h := p9_conj (u ++ [.A])
  rw [p9_tau_app] at h
  have e : p9enc (p9tau u ++ p9tau [.A]) = p9enc (p9tau u ++ [.A]) ++ [0, 0, 0, 1] := by
    rw [p9_enc_app, p9_enc_app, List.append_assoc]
    rfl
  rw [e, ← List.append_assoc] at h
  exact List.append_cancel_right h

theorem p9_L2 (w : List p9B) :
    step ([0, 0, 0, 1] ++ p9enc (w ++ [.A])) = [1, 0, 0, 0, 0, 1] ++ step (p9enc (w ++ [.A])) := by
  rcases p9_enc_head (w ++ [.A]) with h | ⟨r, h⟩
  · exfalso
    rw [p9_enc_app] at h
    simp [p9enc, p9bw] at h
  · rw [h]
    simp only [List.cons_append, List.nil_append]
    rw [p9_s00, p9_s01, p9_s11]

theorem p9_iter (k : ℕ) : iter (2 * k + 1) = p9enc (p9G k ++ [.A]) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, iter, iter, ih, p9_L1, p9_L2, p9_L1]
    show _ = p9bw .C ++ (p9bw .B ++ p9enc (p9tau (p9tau (p9G k)) ++ [.A]))
    simp only [p9bw, List.cons_append, List.nil_append]

theorem p9_tau_pre {u v : List p9B} (h : u <+: v) : p9tau u <+: p9tau v := by
  obtain ⟨t, rfl⟩ := h
  rw [p9_tau_app]
  exact List.prefix_append _ _

theorem p9_enc_pre {u v : List p9B} (h : u <+: v) : p9enc u <+: p9enc v := by
  obtain ⟨t, rfl⟩ := h
  rw [p9_enc_app]
  exact List.prefix_append _ _

theorem p9_G_pre (k : ℕ) : p9G k <+: p9G (k + 1) := by
  induction k with
  | zero => exact List.nil_prefix
  | succ k ih =>
    obtain ⟨t, ht⟩ := p9_tau_pre (p9_tau_pre ih)
    exact ⟨t, by rw [p9G, p9G, List.cons_append, List.cons_append, ht]⟩

theorem p9_G_pre_add (k d : ℕ) : p9G k <+: p9G (k + d) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (p9_G_pre (k + d))

theorem p9_tau_len (u : List p9B) : u.length ≤ (p9tau u).length := by
  induction u with
  | nil => exact le_refl _
  | cons c u ih =>
    rw [p9tau, List.length_append, List.length_cons]
    cases c <;> simp only [p9t1, List.length_cons, List.length_nil] <;> omega

theorem p9_G_len (k : ℕ) : 2 * k ≤ (p9G k).length := by
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    rw [p9G, List.length_cons, List.length_cons]
    have := p9_tau_len (p9G k)
    have := p9_tau_len (p9tau (p9G k))
    omega

theorem p9_enc_len (u : List p9B) : 4 * u.length ≤ (p9enc u).length := by
  induction u with
  | nil => exact le_refl _
  | cons c u ih =>
    rw [p9enc, List.length_append, List.length_cons]
    have : 4 ≤ (p9bw c).length := by cases c <;> decide
    omega

theorem p9_getD_prefix (i : ℕ) (l1 l2 : List ℕ) (hp : l1 <+: l2) (hi : i < l1.length) :
    l1.getD i 0 = l2.getD i 0 := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.getD_append _ _ _ _ hi]

theorem p9_W_G (i k : ℕ) (h : i < (p9enc (p9G k)).length) : W i = (p9enc (p9G k)).getD i 0 := by
  have hlen : i < (p9enc (p9G (i + 1))).length := by
    have := p9_G_len (i + 1)
    have := p9_enc_len (p9G (i + 1))
    omega
  have h1 : W i = (p9enc (p9G (i + 1))).getD i 0 := by
    unfold W
    rw [p9_iter, p9_enc_app]
    exact (p9_getD_prefix i _ _ (List.prefix_append _ _) hlen).symm
  rw [h1]
  rcases le_total (i + 1) k with hk | hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact p9_getD_prefix _ _ _ (p9_enc_pre (p9_G_pre_add _ _)) hlen
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have hp := p9_enc_pre (p9_G_pre_add k d)
    rw [← hd] at hp
    exact (p9_getD_prefix _ _ _ hp h).symm

theorem p9_W_eq (i k : ℕ) (l : List ℕ) (hl : l <+: p9enc (p9G k)) (h : i < l.length) :
    W i = l.getD i 0 := by
  rw [p9_W_G i k (lt_of_lt_of_le h hl.length_le), p9_getD_prefix i _ _ hl h]

def p9C (q : ℕ) : ℕ := Nat.count (fun i => W i = 1) q

def p9z : List ℕ → ℕ
  | [] => 0
  | c :: t => (if c = 1 then 1 else 0) + p9z t

theorem p9_C_succ (q : ℕ) : p9C (q + 1) = p9C q + if W q = 1 then 1 else 0 := by
  unfold p9C
  rw [Nat.count_succ]

theorem p9_C_add (l : List ℕ) : ∀ q : ℕ, (∀ j, j < l.length → W (q + j) = l.getD j 0) →
    p9C (q + l.length) = p9C q + p9z l := by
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
    rw [e, ih (q + 1) ht, p9_C_succ, h0]
    simp only [p9z]
    omega

theorem p9_z_app (u v : List ℕ) : p9z (u ++ v) = p9z u + p9z v := by
  induction u with
  | nil => simp only [List.nil_append, p9z, Nat.zero_add]
  | cons c u ih => simp only [List.cons_append, p9z, ih]; omega

theorem p9_C_pre (k : ℕ) (l : List ℕ) (hl : l <+: p9enc (p9G k)) : p9C l.length = p9z l := by
  have h1 := p9_C_add l 0 (by
    intro j hj
    rw [Nat.zero_add]
    exact p9_W_eq j k l hl hj)
  have c0 : p9C 0 = 0 := Nat.count_zero _
  rw [Nat.zero_add, c0, Nat.zero_add] at h1
  exact h1

def p9bl : p9B → ℕ
  | .A => 4
  | .B => 5
  | .C => 5
  | .D => 8
  | .E => 9

def p9bz : p9B → ℕ
  | .A => 1
  | .B => 2
  | .C => 1
  | .D => 2
  | .E => 2

def p9L (u : List p9B) : ℕ := (p9enc u).length

def p9Z (u : List p9B) : ℕ := p9z (p9enc u)

theorem p9_L_cons (c : p9B) (u : List p9B) : p9L (c :: u) = p9bl c + p9L u := by
  unfold p9L
  rw [p9enc, List.length_append]
  cases c <;> rfl

theorem p9_Z_cons (c : p9B) (u : List p9B) : p9Z (c :: u) = p9bz c + p9Z u := by
  unfold p9Z
  rw [p9enc, p9_z_app]
  cases c <;> rfl

theorem p9_L_app (u v : List p9B) : p9L (u ++ v) = p9L u + p9L v := by
  unfold p9L
  rw [p9_enc_app, List.length_append]

theorem p9_Z_app (u v : List p9B) : p9Z (u ++ v) = p9Z u + p9Z v := by
  unfold p9Z
  rw [p9_enc_app, p9_z_app]

theorem p9_L_nil : p9L [] = 0 := rfl

theorem p9_Z_nil : p9Z [] = 0 := rfl

theorem p9_ZL (u : List p9B) : p9Z u ≤ p9L u := by
  induction u with
  | nil => exact le_refl _
  | cons c u ih =>
    rw [p9_Z_cons, p9_L_cons]
    cases c <;> simp only [p9bz, p9bl] <;> omega

theorem p9_Z_tau (u : List p9B) : p9Z u ≤ p9Z (p9tau u) := by
  induction u with
  | nil => exact le_refl _
  | cons c u ih =>
    rw [p9tau, p9_Z_app, p9_Z_cons]
    have : p9bz c ≤ p9Z (p9t1 c) := by cases c <;> decide
    omega

theorem p9_ZG (k : ℕ) : k ≤ p9Z (p9G k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [p9G, p9_Z_cons, p9_Z_cons]
    have := p9_Z_tau (p9G k)
    have := p9_Z_tau (p9tau (p9G k))
    simp only [p9bz]
    omega

theorem p9_C_V (k : ℕ) (v : List p9B) (hv : v <+: p9G k) : p9C (p9L v) = p9Z v :=
  p9_C_pre k _ (p9_enc_pre hv)

theorem p9_inf : (Set.ofPred (fun i => W i = 1)).Infinite := by
  intro hf
  have h := Nat.count_le_card hf (p9L (p9G (hf.toFinset.card + 1)))
  have h2 := p9_C_V (hf.toFinset.card + 1) _ (List.prefix_refl _)
  have h3 := p9_ZG (hf.toFinset.card + 1)
  unfold p9C at h2
  omega

theorem p9_a_of (p : ℕ) (h : W p = 1) : a (p9C p + 1) = p + 1 := by
  unfold a p9C
  rw [Nat.add_sub_cancel, Nat.nth_count (p := fun i => W i = 1) h]

theorem p9_first (k : ℕ) (v : List p9B) (c : p9B) (hv : v ++ [c] <+: p9G k) :
    a (p9Z v + 1) = p9L v + 1 := by
  have hp := p9_enc_pre hv
  rw [p9_enc_app] at hp
  have hv' : v <+: p9G k := (List.prefix_append _ _).trans hv
  have hW : W (p9L v) = 1 := by
    have hl : p9L v < (p9enc v ++ p9enc [c]).length := by
      unfold p9L
      rw [List.length_append]
      have : 1 ≤ (p9enc [c]).length := by cases c <;> decide
      omega
    rw [p9_W_eq _ k _ hp hl]
    unfold p9L
    rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
    cases c <;> rfl
  have := p9_a_of _ hW
  rw [p9_C_V k v hv'] at this
  exact this

theorem p9_second (k : ℕ) (v : List p9B) (c : p9B) (hv : v ++ [c] <+: p9G k) (hc : p9bz c = 2) :
    a (p9Z v + 2) = p9L (v ++ [c]) := by
  have hp := p9_enc_pre hv
  have hl1 : p9L [c] = p9bl c := by cases c <;> rfl
  have hlv : p9L (v ++ [c]) = (p9enc v).length + p9bl c := by
    rw [p9_L_app, hl1]
    rfl
  have hbl : 2 ≤ p9bl c := by cases c <;> decide
  set x := (p9enc v).length + p9bl c - 1 with hx
  have hxl : x < (p9enc (v ++ [c])).length := by
    have : (p9enc (v ++ [c])).length = p9L (v ++ [c]) := rfl
    omega
  have hW : W x = 1 := by
    rw [p9_W_eq _ k _ hp hxl, p9_enc_app, List.getD_append_right _ _ _ _ (by omega)]
    have e : x - (p9enc v).length = p9bl c - 1 := by omega
    rw [e]
    cases c <;> first | rfl | exact absurd hc (by decide)
  have hC := p9_C_V k _ hv
  have hs := p9_C_succ x
  have hzc : p9Z [c] = 2 := by rw [← hc]; cases c <;> rfl
  rw [if_pos hW, (show x + 1 = p9L (v ++ [c]) by omega), hC, p9_Z_app, hzc] at hs
  have ha := p9_a_of x hW
  rw [(by omega : p9C x + 1 = p9Z v + 2)] at ha
  rw [ha]
  omega

theorem p9_split_n (n : ℕ) (hn : 1 ≤ n) : ∃ v c, v ++ [c] <+: p9G n ∧ p9Z v < n ∧
    n ≤ p9Z (v ++ [c]) := by
  have hex : ∃ j, n ≤ p9Z ((p9G n).take j) :=
    ⟨(p9G n).length, by rw [List.take_length]; exact p9_ZG n⟩
  classical
  set j := Nat.find hex with hj
  have hjs : n ≤ p9Z ((p9G n).take j) := Nat.find_spec hex
  have hj0 : j ≠ 0 := by
    intro h0
    rw [h0, List.take_zero, p9_Z_nil] at hjs
    omega
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hmin : ¬ n ≤ p9Z ((p9G n).take i) := Nat.find_min hex (by omega)
  have hlt : i < (p9G n).length := by
    by_contra hge'
    have hge := not_lt.mp hge'
    apply hmin
    rw [List.take_of_length_le hge]
    rw [hi, List.take_of_length_le (by omega)] at hjs
    exact hjs
  refine ⟨(p9G n).take i, (p9G n)[i], ?_, by omega, ?_⟩
  · rw [List.take_concat_get' _ _ hlt]
    exact List.take_prefix _ _
  · rw [List.take_concat_get' _ _ hlt, ← hi]
    exact hjs

theorem p9_aform (n : ℕ) (hn : 1 ≤ n) : ∃ w : List p9B, w <+: p9G n ∧
    ((a n = p9L w + 1 ∧ n = p9Z w + 1) ∨ (a n = p9L w ∧ n = p9Z w ∧ 2 ≤ n)) := by
  obtain ⟨v, c, hv, h1, h2⟩ := p9_split_n n hn
  have hZ := p9_Z_app v [c]
  have hc : p9Z [c] = p9bz c := by cases c <;> rfl
  have hc12 : p9bz c = 1 ∨ p9bz c = 2 := by cases c <;> simp [p9bz]
  rcases (by omega : n = p9Z v + 1 ∨ (n = p9Z v + 2 ∧ p9bz c = 2)) with e | ⟨e, e2⟩
  · refine ⟨v, (List.prefix_append _ _).trans hv, Or.inl ⟨?_, e⟩⟩
    rw [e]
    exact p9_first n v c hv
  · refine ⟨v ++ [c], hv, Or.inr ⟨?_, by omega, by omega⟩⟩
    rw [e]
    exact p9_second n v c hv e2

def p9isS (s : List p9B) : Prop :=
  s = [] ∨ s = [.A] ∨ s = [.A, .A] ∨ s = [.A, .A, .A] ∨ s = [.A, .C]

theorem p9_take_t1 (c : p9B) (r : ℕ) (hr : r < (p9t1 c).length) : p9isS ((p9t1 c).take r) := by
  unfold p9isS
  cases c <;> simp only [p9t1, List.length_cons, List.length_nil] at hr <;> interval_cases r <;>
    simp [p9t1]

theorem p9_take_tau : ∀ (u : List p9B) (r : ℕ), ∃ n' s, n' ≤ u.length ∧ p9isS s ∧
    (p9tau u).take r = p9tau (u.take n') ++ s := by
  intro u
  induction u with
  | nil =>
    intro r
    refine ⟨0, [], le_refl _, Or.inl rfl, ?_⟩
    simp only [p9tau, List.take_nil, List.append_nil]
  | cons c u ih =>
    intro r
    rw [p9tau]
    rcases lt_or_ge r (p9t1 c).length with hr | hr
    · refine ⟨0, _, Nat.zero_le _, p9_take_t1 c r hr, ?_⟩
      rw [List.take_append_of_le_length hr.le, List.take_zero, p9tau, List.nil_append]
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
      obtain ⟨n', s, hn', hs, h⟩ := ih r'
      refine ⟨n' + 1, s, by simp only [List.length_cons]; omega, hs, ?_⟩
      rw [List.take_length_add_append, h, List.take_succ_cons, p9tau, List.append_assoc]

theorem p9_dec (k n : ℕ) : (n ≤ 2 ∧ (p9G (k + 1)).take n = [.C, .B].take n) ∨
    ∃ n' s s', p9isS s ∧ p9isS s' ∧
      (p9G (k + 1)).take n = [.C, .B] ++ (p9tau (p9tau ((p9G k).take n')) ++ (p9tau s' ++ s)) := by
  rcases le_or_gt n 2 with h | h
  · left
    refine ⟨h, ?_⟩
    show (.C :: .B :: p9tau (p9tau (p9G k))).take n = _
    interval_cases n <;> rfl
  · right
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
    obtain ⟨n1, s, _, hs, h3⟩ := p9_take_tau (p9tau (p9G k)) r
    obtain ⟨n2, s', _, hs', h4⟩ := p9_take_tau (p9G k) n1
    refine ⟨n2, s, s', hs, hs', ?_⟩
    show (.C :: .B :: p9tau (p9tau (p9G k))).take (r + 2) = _
    rw [List.take_succ_cons, List.take_succ_cons, h3, h4, p9_tau_app, List.append_assoc]
    rfl

def p9ps (u : List p9B) : ℤ := (p9L u : ℤ) - 4 * (p9Z u : ℤ)

theorem p9_ps_app (u v : List p9B) : p9ps (u ++ v) = p9ps u + p9ps v := by
  unfold p9ps
  rw [p9_L_app, p9_Z_app]
  push_cast
  ring

theorem p9_ps_tau2 (u : List p9B) : p9ps (p9tau (p9tau u)) ≤ p9ps u := by
  induction u with
  | nil => decide
  | cons c u ih =>
    rw [p9tau, p9_tau_app, p9_ps_app, show c :: u = [c] ++ u from rfl, p9_ps_app]
    have : p9ps (p9tau (p9t1 c)) ≤ p9ps [c] := by cases c <;> decide
    omega

theorem p9_ps_S (s : List p9B) (hs : p9isS s) : p9ps s ≤ 1 ∧ p9ps (p9tau s) ≤ 1 := by
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide

theorem p9_ps_G : ∀ k n, p9ps ((p9G k).take n) ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro n
    simp only [p9G, List.take_nil]
    decide
  | succ k ih =>
    intro n
    rcases p9_dec k n with ⟨h, e⟩ | ⟨n', s, s', hs, hs', e⟩
    · rw [e]
      interval_cases n <;> decide
    · rw [e, p9_ps_app, p9_ps_app, p9_ps_app]
      have h1 := p9_ps_tau2 ((p9G k).take n')
      have h2 := ih n'
      have h3 := (p9_ps_S s hs).1
      have h4 := (p9_ps_S s' hs').2
      have h5 : p9ps [.C, .B] = -2 := by decide
      omega

theorem p9_pre_take {w : List p9B} {k : ℕ} (h : w <+: p9G k) : w = (p9G k).take w.length :=
  List.prefix_iff_eq_take.mp h

theorem p9_bnd (n : ℕ) (hn : 1 ≤ n) : n ≤ a n ∧ 2 * a n ≤ 9 * n := by
  obtain ⟨w, hw, h⟩ := p9_aform n hn
  have hp := p9_ps_G n w.length
  rw [← p9_pre_take hw] at hp
  unfold p9ps at hp
  have hz := p9_ZL w
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> omega

noncomputable def p9mm (β : ℝ) : ℝ := 1 / 2 - β / 4 - 3 * β ^ 2 / 4 + β ^ 3 / 2 + β ^ 4 / 4

noncomputable def p9wt (β : ℝ) : p9B → ℝ
  | .A => 4 - p9mm β
  | .B => 5 - 2 * p9mm β
  | .C => 5 - p9mm β
  | .D => 8 - 2 * p9mm β
  | .E => 9 - 2 * p9mm β

noncomputable def p9f (β : ℝ) : List p9B → ℝ
  | [] => 0
  | c :: u => p9wt β c + p9f β u

theorem p9_f_app (β : ℝ) (u v : List p9B) : p9f β (u ++ v) = p9f β u + p9f β v := by
  induction u with
  | nil => simp [p9f]
  | cons c u ih =>
    simp only [List.cons_append, p9f, ih]
    ring

theorem p9_f_eq (β : ℝ) (u : List p9B) : p9f β u = (p9L u : ℝ) - p9mm β * (p9Z u : ℝ) := by
  induction u with
  | nil => simp [p9f, p9_L_nil, p9_Z_nil]
  | cons c u ih =>
    rw [p9f, ih, p9_L_cons, p9_Z_cons]
    push_cast
    cases c <;> simp only [p9wt, p9bl, p9bz] <;> push_cast <;> ring

theorem p9_rec (β : ℝ) (hβ : β ^ 5 = β ^ 4 + β ^ 3 + 3 * β - 2) (u : List p9B) :
    p9f β (p9tau (p9tau (p9tau (p9tau u)))) + (β - 1) * p9f β (p9tau (p9tau (p9tau u))) +
      (β ^ 2 - β - 1) * p9f β (p9tau (p9tau u)) + (β ^ 3 - β ^ 2 - β) * p9f β (p9tau u) +
      (β ^ 4 - β ^ 3 - β ^ 2 - 3) * p9f β u = 0 := by
  induction u with
  | nil => simp [p9f, p9tau]
  | cons c u ih =>
    cases c <;> simp only [p9tau, p9t1, p9_tau_app, List.cons_append, List.nil_append,
      p9_f_app, p9f, p9wt, p9mm] at ih ⊢
    · linear_combination ih + (-2 - 5 / 4 * β - β ^ 2 - 1 / 4 * β ^ 3) * hβ
    · linear_combination ih + (-2 - 5 / 4 * β - 7 / 4 * β ^ 2 - 1 / 2 * β ^ 3) * hβ
    · linear_combination ih + (-3 - 3 / 2 * β - β ^ 2 - 1 / 4 * β ^ 3) * hβ
    · linear_combination ih + (-7 / 2 - 9 / 4 * β - 2 * β ^ 2 - 1 / 2 * β ^ 3) * hβ
    · linear_combination ih + (-9 / 2 - 13 / 4 * β - 9 / 4 * β ^ 2 - 1 / 2 * β ^ 3) * hβ

def p9Bd (β : ℝ) (u : List p9B) (M : ℝ) : Prop :=
  |p9f β u| ≤ M ∧ |p9f β (p9tau u)| ≤ 87 / 50 * M ∧ |p9f β (p9tau (p9tau u))| ≤ 3 * M ∧
    |p9f β (p9tau (p9tau (p9tau u)))| ≤ 26 / 5 * M

theorem p9_Bd_app (β : ℝ) (u v : List p9B) (M1 M2 : ℝ) (h1 : p9Bd β u M1) (h2 : p9Bd β v M2) :
    p9Bd β (u ++ v) (M1 + M2) := by
  obtain ⟨a1, a2, a3, a4⟩ := h1
  obtain ⟨b1, b2, b3, b4⟩ := h2
  simp only [p9Bd, p9_tau_app, p9_f_app]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := abs_add_le (p9f β u) (p9f β v); linarith
  · have := abs_add_le (p9f β (p9tau u)) (p9f β (p9tau v)); linarith
  · have := abs_add_le (p9f β (p9tau (p9tau u))) (p9f β (p9tau (p9tau v))); linarith
  · have := abs_add_le (p9f β (p9tau (p9tau (p9tau u)))) (p9f β (p9tau (p9tau (p9tau v))))
    linarith

theorem p9_Bd_mono (β : ℝ) (u : List p9B) (M M' : ℝ) (h : p9Bd β u M) (hM : M ≤ M') :
    p9Bd β u M' := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem p9_abs4 (x y z w : ℝ) : |x + y + z + w| ≤ |x| + |y| + |z| + |w| := by
  have h1 := abs_add_le (x + y + z) w
  have h2 := abs_add_le (x + y) z
  have h3 := abs_add_le x y
  linarith

theorem p9_Bd_tau (β M : ℝ) (hβ : β ^ 5 = β ^ 4 + β ^ 3 + 3 * β - 2)
    (h3 : |β - 1| ≤ 8463 / 10000) (h2 : |β ^ 2 - β - 1| ≤ 5627 / 10000)
    (h1 : |β ^ 3 - β ^ 2 - β| ≤ 10391 / 10000) (h0 : |β ^ 4 - β ^ 3 - β ^ 2 - 3| ≤ 10850 / 10000)
    (u : List p9B) (h : p9Bd β u M) : p9Bd β (p9tau u) (87 / 50 * M) := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  have hM : 0 ≤ M := le_trans (abs_nonneg _) a1
  have hr := p9_rec β hβ u
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have e : p9f β (p9tau (p9tau (p9tau (p9tau u)))) =
      -((β - 1) * p9f β (p9tau (p9tau (p9tau u))) + (β ^ 2 - β - 1) * p9f β (p9tau (p9tau u)) +
        (β ^ 3 - β ^ 2 - β) * p9f β (p9tau u) + (β ^ 4 - β ^ 3 - β ^ 2 - 3) * p9f β u) := by
    linarith
  rw [e, abs_neg]
  have t := p9_abs4 ((β - 1) * p9f β (p9tau (p9tau (p9tau u))))
    ((β ^ 2 - β - 1) * p9f β (p9tau (p9tau u))) ((β ^ 3 - β ^ 2 - β) * p9f β (p9tau u))
    ((β ^ 4 - β ^ 3 - β ^ 2 - 3) * p9f β u)
  rw [abs_mul, abs_mul, abs_mul, abs_mul] at t
  have m3 := mul_le_mul h3 a4 (abs_nonneg _) (by norm_num)
  have m2 := mul_le_mul h2 a3 (abs_nonneg _) (by norm_num)
  have m1 := mul_le_mul h1 a2 (abs_nonneg _) (by norm_num)
  have m0 := mul_le_mul h0 a1 (abs_nonneg _) (by norm_num)
  linarith

noncomputable def p9nm (β : ℝ) (u : List p9B) : ℝ :=
  |p9f β u| + |p9f β (p9tau u)| + |p9f β (p9tau (p9tau u))| + |p9f β (p9tau (p9tau (p9tau u)))|

theorem p9_nm_nonneg (β : ℝ) (u : List p9B) : 0 ≤ p9nm β u := by
  unfold p9nm
  positivity

theorem p9_Bd_nm (β : ℝ) (u : List p9B) : p9Bd β u (p9nm β u) := by
  have := abs_nonneg (p9f β u)
  have := abs_nonneg (p9f β (p9tau u))
  have := abs_nonneg (p9f β (p9tau (p9tau u)))
  have := abs_nonneg (p9f β (p9tau (p9tau (p9tau u))))
  unfold p9nm
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem p9_nm_nil (β : ℝ) : p9nm β [] = 0 := by
  simp [p9nm, p9f, p9tau]

noncomputable def p9K1 (β : ℝ) : ℝ :=
  p9nm β [.A] + p9nm β [.A, .A] + p9nm β [.A, .A, .A] + p9nm β [.A, .C]

noncomputable def p9K2 (β : ℝ) : ℝ :=
  p9nm β [.D] + p9nm β [.D, .D] + p9nm β [.D, .D, .D] + p9nm β [.D, .E]

noncomputable def p9K (β : ℝ) : ℝ := p9nm β [.C] + p9nm β [.C, .B] + p9K1 β + p9K2 β

theorem p9_K_nonneg (β : ℝ) : 0 ≤ p9nm β [.C] ∧ 0 ≤ p9nm β [.C, .B] ∧ 0 ≤ p9K1 β ∧ 0 ≤ p9K2 β := by
  have := p9_nm_nonneg β [.A]
  have := p9_nm_nonneg β [.A, .A]
  have := p9_nm_nonneg β [.A, .A, .A]
  have := p9_nm_nonneg β [.A, .C]
  have := p9_nm_nonneg β [.D]
  have := p9_nm_nonneg β [.D, .D]
  have := p9_nm_nonneg β [.D, .D, .D]
  have := p9_nm_nonneg β [.D, .E]
  refine ⟨p9_nm_nonneg _ _, p9_nm_nonneg _ _, ?_, ?_⟩
  · unfold p9K1; linarith
  · unfold p9K2; linarith

theorem p9_S_nm (β : ℝ) (s : List p9B) (hs : p9isS s) : p9nm β s ≤ p9K1 β ∧ p9nm β (p9tau s) ≤ p9K2 β := by
  have := p9_nm_nonneg β [.A]
  have := p9_nm_nonneg β [.A, .A]
  have := p9_nm_nonneg β [.A, .A, .A]
  have := p9_nm_nonneg β [.A, .C]
  have := p9_nm_nonneg β [.D]
  have := p9_nm_nonneg β [.D, .D]
  have := p9_nm_nonneg β [.D, .D, .D]
  have := p9_nm_nonneg β [.D, .E]
  unfold p9K1 p9K2
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · rw [show p9tau [] = [] from rfl, p9_nm_nil]
    constructor <;> linarith
  · rw [show p9tau [.A] = [.D] from rfl]
    constructor <;> linarith
  · rw [show p9tau [.A, .A] = [.D, .D] from rfl]
    constructor <;> linarith
  · rw [show p9tau [.A, .A, .A] = [.D, .D, .D] from rfl]
    constructor <;> linarith
  · rw [show p9tau [.A, .C] = [.D, .E] from rfl]
    constructor <;> linarith

theorem p9_L_tau (u : List p9B) : 7 * p9L u ≤ 4 * p9L (p9tau u) := by
  induction u with
  | nil => decide
  | cons c u ih =>
    rw [p9tau, p9_L_app, p9_L_cons]
    have : 7 * p9bl c ≤ 4 * p9L (p9t1 c) := by cases c <;> decide
    omega

theorem p9_L_lo (u : List p9B) : 4 * u.length ≤ p9L u := p9_enc_len u

theorem p9_ind (β : ℝ) (hβ : β ^ 5 = β ^ 4 + β ^ 3 + 3 * β - 2)
    (h3 : |β - 1| ≤ 8463 / 10000) (h2 : |β ^ 2 - β - 1| ≤ 5627 / 10000)
    (h1 : |β ^ 3 - β ^ 2 - β| ≤ 10391 / 10000) (h0 : |β ^ 4 - β ^ 3 - β ^ 2 - 3| ≤ 10850 / 10000)
    (C : ℝ) (hC : 7569 / 2500 * p9K β ≤ C * (7569 / 2500 - 1)) (hC0 : 0 ≤ C) :
    ∀ t k n, ((p9L ((p9G k).take n) : ℕ) : ℝ) < (49 / 16) ^ t →
      p9Bd β ((p9G k).take n) (C * ((7569 / 2500) ^ t - 1) + p9K β) := by
  obtain ⟨k1, k2, k3, k4⟩ := p9_K_nonneg β
  have hK0 : 0 ≤ p9K β := by unfold p9K; linarith
  intro t
  induction t with
  | zero =>
    intro k n h
    rw [pow_zero] at h
    have h0' : p9L ((p9G k).take n) < 1 := by exact_mod_cast h
    have hl := p9_L_lo ((p9G k).take n)
    have hnil : (p9G k).take n = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hnil]
    apply p9_Bd_mono _ _ _ _ (p9_Bd_nm β [])
    rw [p9_nm_nil]
    simp only [pow_zero, sub_self, mul_zero, zero_add]
    exact hK0
  | succ t ih =>
    intro k n h
    have hr1 : 1 ≤ (7569 / 2500 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    have hps : (7569 / 2500 : ℝ) ^ (t + 1) = 7569 / 2500 * (7569 / 2500) ^ t := by ring
    have hpos : 0 ≤ C * ((7569 / 2500 : ℝ) ^ (t + 1) - 1) := by
      apply mul_nonneg hC0
      rw [hps]
      linarith
    rcases k with _ | k
    · have e : (p9G 0).take n = [] := by simp [p9G]
      rw [e]
      apply p9_Bd_mono _ _ _ _ (p9_Bd_nm β [])
      rw [p9_nm_nil]
      linarith
    · rcases p9_dec k n with ⟨hn, e⟩ | ⟨n', s, s', hs, hs', e⟩
      · rw [e]
        have hb : p9nm β ([p9B.C, p9B.B].take n) ≤ p9K β := by
          interval_cases n
          · simp only [List.take_zero, p9_nm_nil]
            exact hK0
          · show p9nm β [.C] ≤ _
            unfold p9K
            linarith
          · show p9nm β [.C, .B] ≤ _
            unfold p9K
            linarith
        apply p9_Bd_mono _ _ _ _ (p9_Bd_nm β _)
        linarith
      · rw [e] at h ⊢
        have l1 : 49 * p9L ((p9G k).take n') ≤
            16 * p9L ([.C, .B] ++ (p9tau (p9tau ((p9G k).take n')) ++ (p9tau s' ++ s))) := by
          have a1 := p9_L_tau ((p9G k).take n')
          have a2 := p9_L_tau (p9tau ((p9G k).take n'))
          rw [p9_L_app, p9_L_app]
          omega
        have l1' : (49 * p9L ((p9G k).take n') : ℝ) ≤
            16 * p9L ([.C, .B] ++ (p9tau (p9tau ((p9G k).take n')) ++ (p9tau s' ++ s))) := by
          exact_mod_cast l1
        have l2 : (p9L ((p9G k).take n') : ℝ) < (49 / 16) ^ t := by
          have : (49 / 16 : ℝ) ^ (t + 1) = 49 / 16 * (49 / 16) ^ t := by ring
          linarith
        have i1 := ih k n' l2
        have b1 := p9_Bd_tau β _ hβ h3 h2 h1 h0 _ (p9_Bd_tau β _ hβ h3 h2 h1 h0 _ i1)
        obtain ⟨sn1, sn2⟩ := p9_S_nm β s hs
        obtain ⟨sn3, sn4⟩ := p9_S_nm β s' hs'
        have b2 := p9_Bd_app β _ _ _ _ (p9_Bd_nm β (p9tau s')) (p9_Bd_nm β s)
        have b3 := p9_Bd_app β _ _ _ _ b1 b2
        have b4 := p9_Bd_app β _ _ _ _ (p9_Bd_nm β [.C, .B]) b3
        apply p9_Bd_mono _ _ _ _ b4
        rw [hps]
        unfold p9K at hC ⊢
        nlinarith

theorem p9_devn (β : ℝ) (hβ : β ^ 5 = β ^ 4 + β ^ 3 + 3 * β - 2)
    (h3 : |β - 1| ≤ 8463 / 10000) (h2 : |β ^ 2 - β - 1| ≤ 5627 / 10000)
    (h1 : |β ^ 3 - β ^ 2 - β| ≤ 10391 / 10000) (h0 : |β ^ 4 - β ^ 3 - β ^ 2 - 3| ≤ 10850 / 10000)
    (hm1 : 1 ≤ p9mm β) (hm2 : p9mm β ≤ 4) (n : ℕ) (hn1 : 1 ≤ n) :
    ∃ t : ℕ, (49 / 16 : ℝ) ^ t ≤ 11 / 2 * n ∧ (n : ℝ) < (49 / 16) ^ (t + 1) ∧
      |(a n : ℝ) - p9mm β * n| ≤
        7569 / 5069 * p9K β * ((7569 / 2500) ^ (t + 1) - 1) + p9K β + 3 := by
  obtain ⟨k1, k2, k3, k4⟩ := p9_K_nonneg β
  have hK0 : 0 ≤ p9K β := by unfold p9K; linarith
  have hC0 : 0 ≤ 7569 / 5069 * p9K β := by positivity
  have hC : 7569 / 2500 * p9K β ≤ 7569 / 5069 * p9K β * (7569 / 2500 - 1) := by linarith
  obtain ⟨w, hw, hform⟩ := p9_aform n hn1
  obtain ⟨hb1, hb2⟩ := p9_bnd n hn1
  have hwt := p9_pre_take hw
  have hE : (1 : ℝ) ≤ (p9L w : ℝ) + 1 := by
    have : (0 : ℝ) ≤ p9L w := Nat.cast_nonneg _
    linarith
  obtain ⟨t, ht1, ht2⟩ := exists_nat_pow_near hE (by norm_num : (1 : ℝ) < 49 / 16)
  have hLw : (p9L ((p9G n).take w.length) : ℝ) < (49 / 16) ^ (t + 1) := by
    rw [← hwt]
    linarith
  have hB := (p9_ind β hβ h3 h2 h1 h0 _ hC hC0 (t + 1) n w.length hLw).1
  rw [← hwt, p9_f_eq] at hB
  have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hb2' : 2 * (a n : ℝ) ≤ 9 * n := by exact_mod_cast hb2
  refine ⟨t, ?_, ?_, ?_⟩
  · rcases hform with ⟨f1, _⟩ | ⟨f1, _, _⟩
    · have g1 : (a n : ℝ) = p9L w + 1 := by exact_mod_cast f1
      linarith
    · have g1 : (a n : ℝ) = p9L w := by exact_mod_cast f1
      linarith
  · have hb1' : (n : ℝ) ≤ a n := by exact_mod_cast hb1
    rcases hform with ⟨f1, _⟩ | ⟨f1, _, _⟩
    · have g1 : (a n : ℝ) = p9L w + 1 := by exact_mod_cast f1
      linarith
    · have g1 : (a n : ℝ) = p9L w := by exact_mod_cast f1
      linarith
  · rcases hform with ⟨f1, f2⟩ | ⟨f1, f2, _⟩
    · have g1 : (a n : ℝ) = p9L w + 1 := by exact_mod_cast f1
      have g2 : (n : ℝ) = p9Z w + 1 := by exact_mod_cast f2
      rw [g1, g2]
      have e : (p9L w : ℝ) + 1 - p9mm β * (p9Z w + 1) =
          ((p9L w : ℝ) - p9mm β * p9Z w) + (1 - p9mm β) := by ring
      rw [e]
      have := abs_add_le ((p9L w : ℝ) - p9mm β * p9Z w) (1 - p9mm β)
      have : |1 - p9mm β| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · have g1 : (a n : ℝ) = p9L w := by exact_mod_cast f1
      have g2 : (n : ℝ) = p9Z w := by exact_mod_cast f2
      rw [g1, g2]
      linarith

theorem p9_tend (β : ℝ) (hβ : β ^ 5 = β ^ 4 + β ^ 3 + 3 * β - 2)
    (h3 : |β - 1| ≤ 8463 / 10000) (h2 : |β ^ 2 - β - 1| ≤ 5627 / 10000)
    (h1 : |β ^ 3 - β ^ 2 - β| ≤ 10391 / 10000) (h0 : |β ^ 4 - β ^ 3 - β ^ 2 - 3| ≤ 10850 / 10000)
    (hm1 : 1 ≤ p9mm β) (hm2 : p9mm β ≤ 4) :
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (p9mm β)) := by
  obtain ⟨k1, k2, k3, k4⟩ := p9_K_nonneg β
  have hK0 : 0 ≤ p9K β := by unfold p9K; linarith
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = p9K β := ⟨_, rfl⟩
  rw [← hKd] at hK0
  obtain ⟨C, hCd⟩ : ∃ C : ℝ, C = 7569 / 5069 * K := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hCd]; positivity
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = 121104 / 122500 := ⟨_, rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D : ℝ, D = 11 / 2 * (7569 / 2500) * C := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hDd]; positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : (0 : ℝ) < 2 * D + 1))
    (by rw [hqd]; norm_num : q < 1)
  obtain ⟨N0, hN0⟩ := exists_nat_ge ((49 / 16 : ℝ) ^ (T + 1) + 4 * (K + 3) / ε)
  refine ⟨max 1 N0, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN : (49 / 16 : ℝ) ^ (T + 1) + 4 * (K + 3) / ε ≤ n :=
    hN0.trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hKe : 0 ≤ 4 * (K + 3) / ε := by positivity
  obtain ⟨t, s2, ht2, hd⟩ := p9_devn β hβ h3 h2 h1 h0 hm1 hm2 n hn1
  rw [← hKd, ← hCd] at hd
  have hTt : T ≤ t := by
    have h3' : (49 / 16 : ℝ) ^ (T + 1) < (49 / 16) ^ (t + 1) := by linarith
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 49 / 16)).mp h3'
    omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [Real.dist_eq]
  have e : (a n : ℝ) / n - p9mm β = ((a n : ℝ) - p9mm β * n) / n := by
    field_simp
  rw [e, abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
  have hpow : q ^ t * (49 / 16 : ℝ) ^ t = (7569 / 2500) ^ t := by
    rw [← mul_pow, hqd]
    norm_num
  have hqT : q ^ t ≤ q ^ T := pow_le_pow_of_le_one (by rw [hqd]; norm_num) (by rw [hqd]; norm_num) hTt
  have hq0 : (0 : ℝ) ≤ q ^ T := pow_nonneg (by rw [hqd]; norm_num) T
  have s1 : C * ((7569 / 2500 : ℝ) ^ (t + 1) - 1) ≤ C * (7569 / 2500) * q ^ t * (49 / 16) ^ t := by
    have e1 : (7569 / 2500 : ℝ) ^ (t + 1) = 7569 / 2500 * (q ^ t * (49 / 16 : ℝ) ^ t) := by
      rw [hpow]
      ring
    have e2 : C * (7569 / 2500 * (q ^ t * (49 / 16 : ℝ) ^ t) - 1) =
        C * (7569 / 2500) * q ^ t * (49 / 16) ^ t - C := by ring
    rw [e1, e2]
    linarith
  have s3 : C * (7569 / 2500) * q ^ t * (49 / 16) ^ t ≤ C * (7569 / 2500) * q ^ T * (11 / 2 * n) := by
    have hpt : (0 : ℝ) ≤ (49 / 16) ^ t := by positivity
    have hCR : 0 ≤ C * (7569 / 2500) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hqT hCR) s2 hpt (by positivity)
  have s4 : D * q ^ T < ε / 2 := by
    have h5 := (lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * D + 1)).mp hT
    have e3 : q ^ T * (2 * D + 1) = 2 * (D * q ^ T) + q ^ T := by ring
    rw [e3] at h5
    linarith
  have s5 : (K + 3) < ε / 2 * n := by
    have hpT : (0 : ℝ) ≤ (49 / 16) ^ (T + 1) := by positivity
    have h6 : 4 * (K + 3) / ε ≤ n := by linarith
    rw [div_le_iff₀ hε] at h6
    have := mul_pos hε hnpos
    linarith
  have s6 : D * q ^ T * n ≤ ε / 2 * n := mul_le_mul_of_nonneg_right s4.le hnpos.le
  have s7 : C * (7569 / 2500) * q ^ T * (11 / 2 * n) = D * q ^ T * n := by
    rw [hDd]
    ring
  linarith

theorem p9_lam : ∃ β : ℝ, 18462 / 10000 ≤ β ∧ β ≤ 18463 / 10000 ∧
    β ^ 5 = β ^ 4 + β ^ 3 + 3 * β - 2 := by
  have hc : ContinuousOn (fun t : ℝ => t ^ 5 - t ^ 4 - t ^ 3 - 3 * t + 2)
      (Set.Icc (18462 / 10000) (18463 / 10000)) := by
    fun_prop
  have h := intermediate_value_Icc (by norm_num : (18462 / 10000 : ℝ) ≤ 18463 / 10000) hc
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun t : ℝ => t ^ 5 - t ^ 4 - t ^ 3 - 3 * t + 2) (18462 / 10000))
      ((fun t : ℝ => t ^ 5 - t ^ 4 - t ^ 3 - 3 * t + 2) (18463 / 10000)) := by
    simp only [Set.mem_Icc]
    norm_num
  obtain ⟨β, ⟨b1, b2⟩, hβ⟩ := h h0
  simp only at hβ
  exact ⟨β, b1, b2, by linarith⟩

end A288928Corrected

open OMA.S_oeis_a288928 A288928Corrected Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a288928.main := by
  obtain ⟨β, hb1, hb2, hβ⟩ := p9_lam
  have l2 : (18462 / 10000 : ℝ) ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ (by norm_num) hb1 2
  have u2 : β ^ 2 ≤ (18463 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hb2 2
  have l3 : (18462 / 10000 : ℝ) ^ 3 ≤ β ^ 3 := pow_le_pow_left₀ (by norm_num) hb1 3
  have u3 : β ^ 3 ≤ (18463 / 10000 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hb2 3
  have l4 : (18462 / 10000 : ℝ) ^ 4 ≤ β ^ 4 := pow_le_pow_left₀ (by norm_num) hb1 4
  have u4 : β ^ 4 ≤ (18463 / 10000 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) hb2 4
  norm_num at l2 u2 l3 u3 l4 u4
  have h3 : |β - 1| ≤ 8463 / 10000 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |β ^ 2 - β - 1| ≤ 5627 / 10000 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 : |β ^ 3 - β ^ 2 - β| ≤ 10391 / 10000 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h0 : |β ^ 4 - β ^ 3 - β ^ 2 - 3| ≤ 10850 / 10000 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hm1 : (353 / 100 : ℝ) ≤ p9mm β := by unfold p9mm; linarith
  have hm2 : p9mm β < 354 / 100 := by unfold p9mm; linarith
  refine ⟨p9mm β, ⟨?_, ?_⟩, p9_tend β hβ h3 h2 h1 h0 (by linarith) (by linarith), ?_⟩
  · have e : (3.53 : ℝ) = 353 / 100 := by norm_num
    rw [e]
    exact hm1
  · have e : (3.54 : ℝ) = 354 / 100 := by norm_num
    rw [e]
    exact hm2
  · intro n hn
    obtain ⟨b1, b2⟩ := p9_bnd n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have c1 : (n : ℝ) ≤ a n := by exact_mod_cast b1
    have c2 : 2 * (a n : ℝ) ≤ 9 * n := by exact_mod_cast b2
    have d1 : (a n : ℝ) / n ≤ 9 / 2 := by
      rw [div_le_iff₀ hnpos]
      linarith
    have d2 : (1 : ℝ) ≤ (a n : ℝ) / n := by
      rw [le_div_iff₀ hnpos]
      linarith
    constructor <;> linarith
