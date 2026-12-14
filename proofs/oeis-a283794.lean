import OMAStatements.S_oeis_a283794

import Mathlib

/-!
# OEIS A283794: a(n)/n → 2 and -1/4 ≤ 2 - a(n)/n ≤ 1 for the positions of 1 in the limit word

Cutting the word before every 1 gives blocks 1, 10, 100, 1000 on which the pass acts as a substitution; the limit word
is the image of its fixed point. Then a(n) = 2n - 1 + W with a weight W that is invariant under the substitution, and
induction along the substitution bounds W by 0 ≤ 4W ≤ n + 4 and W² ≤ 4n.
-/

namespace A283794Corrected
open OMA.S_oeis_a283794 Filter Topology

inductive q8B
  | A
  | B
  | C
  | D
  deriving DecidableEq

def q8sig : q8B → List q8B
  | .A => [.A]
  | .B => [.C, .A]
  | .C => [.C, .B]
  | .D => [.C, .A, .D]

def q8S (u : List q8B) : List q8B := u.flatMap q8sig

def q8bw : q8B → List Bool
  | .A => [true]
  | .B => [true, false]
  | .C => [true, false, false]
  | .D => [true, false, false, false]

def q8enc (u : List q8B) : List Bool := u.flatMap q8bw

def q8V : ℕ → List q8B
  | 0 => [.C]
  | k + 1 => q8S (q8V k)

def q8Dk : ℕ → List q8B
  | 0 => [.D]
  | k + 1 => q8S (q8Dk k)

theorem q8_S_app (u v : List q8B) : q8S (u ++ v) = q8S u ++ q8S v := by
  simp [q8S, List.flatMap_append]

theorem q8_enc_app (u v : List q8B) : q8enc (u ++ v) = q8enc u ++ q8enc v := by
  simp [q8enc, List.flatMap_append]

theorem q8_enc_cons (x : q8B) (u : List q8B) : q8enc (x :: u) = q8bw x ++ q8enc u := by
  simp [q8enc]

theorem q8_S_cons (x : q8B) (u : List q8B) : q8S (x :: u) = q8sig x ++ q8S u := by
  simp [q8S]

theorem q8_enc_head (u : List q8B) : q8enc u = [] ∨ ∃ r, q8enc u = true :: r := by
  rcases u with _ | ⟨x, u⟩
  · left; rfl
  · right
    rw [q8_enc_cons]
    cases x <;> exact ⟨_, rfl⟩

theorem q8_step_true (l : List Bool) (hl : l = [] ∨ ∃ r, l = true :: r) :
    step (true :: l) = true :: step l := by
  rcases hl with rfl | ⟨r, rfl⟩
  · rfl
  · simp [step]

theorem q8_step_false (l : List Bool) (hl : l = [] ∨ ∃ r, l = true :: r) :
    step (false :: l) = false :: step l := by
  rcases hl with rfl | ⟨r, rfl⟩
  · rfl
  · simp [step]

theorem q8_step_blk (x : q8B) (l : List Bool) (hl : l = [] ∨ ∃ r, l = true :: r) :
    step (q8bw x ++ l) = q8enc (q8sig x) ++ step l := by
  cases x
  · simp only [q8bw, q8sig, q8enc, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.append_nil]
    exact q8_step_true l hl
  · simp [q8bw, q8sig, q8enc, step]
  · simp only [q8bw, q8sig, q8enc, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.append_nil]
    rw [step, q8_step_false l hl]
  · simp only [q8bw, q8sig, q8enc, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.append_nil]
    rw [step, step]

theorem q8_step_enc (u : List q8B) : step (q8enc u) = q8enc (q8S u) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [q8_enc_cons, q8_step_blk x _ (q8_enc_head u), ih, q8_S_cons, q8_enc_app]

theorem q8_word (t : ℕ) : word (t + 1) = q8enc (q8Dk t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [word, ih, q8_step_enc]
    rfl

theorem q8_Dk_pre (k : ℕ) : ∃ r, q8Dk (k + 1) = q8V k ++ r := by
  induction k with
  | zero => exact ⟨[.A, .D], rfl⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨q8S r, by rw [q8Dk, hr, q8_S_app]; rfl⟩

theorem q8_V_succ (k : ℕ) : q8V k <+: q8V (k + 1) := by
  induction k with
  | zero => exact ⟨[.B], rfl⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨q8S r, ?_⟩
    show q8S (q8V k) ++ q8S r = q8S (q8V (k + 1))
    rw [← hr, q8_S_app]

theorem q8_V_mono (k d : ℕ) : q8V k <+: q8V (k + d) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (q8_V_succ (k + d))

theorem q8_places_blk (x : q8B) (p : ℕ) (l : List Bool) :
    places true p (q8bw x ++ l) = p :: places true (p + (q8bw x).length) l := by
  cases x <;> simp [q8bw, places]

theorem q8_places (u : List q8B) (r : List Bool) (p j : ℕ) (hj : j < u.length) :
    (places true p (q8enc u ++ r))[j]? = some (p + (q8enc (u.take j)).length) := by
  induction u generalizing p j with
  | nil => simp at hj
  | cons x u ih =>
    rw [q8_enc_cons, List.append_assoc, q8_places_blk]
    rcases j with _ | j
    · simp [q8enc]
    · simp only [List.getElem?_cons_succ, List.take_succ_cons, q8_enc_cons, List.length_append]
      rw [ih _ _ (by simpa using hj)]
      congr 1
      omega

theorem q8_cnt_S (u : List q8B) :
    (q8S u).count .A = u.count .A + u.count .B + u.count .D ∧
    (q8S u).count .B = u.count .C ∧
    (q8S u).count .C = u.count .B + u.count .C + u.count .D ∧
    (q8S u).count .D = u.count .D := by
  induction u with
  | nil => simp [q8S]
  | cons x u ih =>
    rw [q8_S_cons]
    simp only [List.count_append, List.count_cons]
    cases x <;> simp [q8sig] <;> omega

theorem q8_len (u : List q8B) : u.length = u.count .A + u.count .B + u.count .C + u.count .D := by
  induction u with
  | nil => simp
  | cons x u ih =>
    simp only [List.count_cons, List.length_cons]
    cases x <;> simp <;> omega

theorem q8_enc_len (u : List q8B) :
    (q8enc u).length = u.count .A + 2 * u.count .B + 3 * u.count .C + 4 * u.count .D := by
  induction u with
  | nil => simp [q8enc]
  | cons x u ih =>
    rw [q8_enc_cons, List.length_append, ih]
    simp only [List.count_cons]
    cases x <;> simp [q8bw] <;> omega

theorem q8_dec (u : List q8B) (m : ℕ) (hm : m ≤ (q8S u).length) :
    ∃ m' q, m' ≤ u.length ∧ (q = [] ∨ q = [.C] ∨ q = [.C, .A]) ∧
      (q8S u).take m = q8S (u.take m') ++ q := by
  induction u generalizing m with
  | nil =>
    refine ⟨0, [], le_rfl, Or.inl rfl, ?_⟩
    simp [q8S]
  | cons x u ih =>
    rw [q8_S_cons] at hm ⊢
    by_cases h : m ≤ (q8sig x).length
    · rw [List.take_append_of_le_length h]
      cases x <;> simp [q8sig] at h <;> interval_cases m <;>
        first
        | exact ⟨0, [], by simp, Or.inl rfl, rfl⟩
        | exact ⟨1, [], by simp, Or.inl rfl, rfl⟩
        | exact ⟨0, [.C], by simp, Or.inr (Or.inl rfl), rfl⟩
        | exact ⟨0, [.C, .A], by simp, Or.inr (Or.inr rfl), rfl⟩
    · rw [List.length_append] at hm
      obtain ⟨m', q, h1, h2, h3⟩ := ih (m - (q8sig x).length) (by omega)
      refine ⟨m' + 1, q, by simp; omega, h2, ?_⟩
      rw [List.take_append, List.take_of_length_le (by omega), h3, List.take_succ_cons,
        q8_S_cons, List.append_assoc]

def q8Q (m : ℕ) (P : List q8B) : Prop :=
  P.count .A ≤ P.count .C + 2 * P.count .D ∧
  4 * (P.count .C + 2 * P.count .D) ≤ m + 5 + 4 * P.count .A ∧
  3 ^ (P.count .C + 2 * P.count .D - P.count .A) ≤
    2 ^ (P.count .C + 2 * P.count .D - P.count .A) * (m + 1)

theorem q8_V6_len : (q8V 6).length = 33 := by decide

theorem q8_small : ∀ m, m ≤ 20 →
    ((q8V 6).take m).count .A ≤ ((q8V 6).take m).count .C + 2 * ((q8V 6).take m).count .D ∧
    4 * (((q8V 6).take m).count .C + 2 * ((q8V 6).take m).count .D) ≤
      m + 5 + 4 * ((q8V 6).take m).count .A ∧
    3 ^ (((q8V 6).take m).count .C + 2 * ((q8V 6).take m).count .D - ((q8V 6).take m).count .A) ≤
      2 ^ (((q8V 6).take m).count .C + 2 * ((q8V 6).take m).count .D -
        ((q8V 6).take m).count .A) * (m + 1) := by
  decide

theorem q8_take_pre (l1 l2 : List q8B) (h : l1 <+: l2) (m : ℕ) (hm : m ≤ l1.length) :
    l1.take m = l2.take m := by
  obtain ⟨r, rfl⟩ := h
  rw [List.take_append_of_le_length hm]

theorem q8_pow_step (w m' m : ℕ) (h : 3 ^ w ≤ 2 ^ w * (m' + 1)) (hm : 3 * m' + 1 ≤ 2 * m) :
    3 ^ (w + 1) ≤ 2 ^ (w + 1) * (m + 1) := by
  have h2 : (m' + 1) * 3 ≤ 2 * (m + 1) := by omega
  calc 3 ^ (w + 1) = 3 ^ w * 3 := pow_succ 3 w
    _ ≤ 2 ^ w * (m' + 1) * 3 := Nat.mul_le_mul_right 3 h
    _ = 2 ^ w * ((m' + 1) * 3) := by ring
    _ ≤ 2 ^ w * (2 * (m + 1)) := Nat.mul_le_mul_left _ h2
    _ = 2 ^ (w + 1) * (m + 1) := by ring

theorem q8_pow_mono (w m' m : ℕ) (h : 3 ^ w ≤ 2 ^ w * (m' + 1)) (hm : m' ≤ m) :
    3 ^ w ≤ 2 ^ w * (m + 1) :=
  h.trans (Nat.mul_le_mul_left _ (by omega))

theorem q8_inv (k : ℕ) : ∀ m, m ≤ (q8V k).length → q8Q m ((q8V k).take m) := by
  induction k with
  | zero =>
    intro m hm
    simp [q8V] at hm
    interval_cases m <;> (unfold q8Q; decide)
  | succ k ih =>
    intro m hm
    by_cases hs : m ≤ 20
    · have he : (q8V (k + 1)).take m = (q8V 6).take m := by
        rcases le_total (k + 1) 6 with h6 | h6
        · have := q8_V_mono (k + 1) (6 - (k + 1))
          rw [show k + 1 + (6 - (k + 1)) = 6 by omega] at this
          exact q8_take_pre _ _ this m hm
        · have := q8_V_mono 6 (k + 1 - 6)
          rw [show 6 + (k + 1 - 6) = k + 1 by omega] at this
          exact (q8_take_pre _ _ this m (by rw [q8_V6_len]; omega)).symm
      rw [he]
      exact q8_small m hs
    · have hm2 : m ≤ (q8S (q8V k)).length := hm
      obtain ⟨m', q, h1, h2, h3⟩ := q8_dec (q8V k) m hm2
      have hP := ih m' h1
      unfold q8Q at hP ⊢
      have hl1 : ((q8V k).take m').length = m' := by simp; omega
      have hl : ((q8V (k + 1)).take m).length = m := by simp; omega
      have e : (q8V (k + 1)).take m = q8S ((q8V k).take m') ++ q := h3
      rw [e] at hl ⊢
      set P := (q8V k).take m'
      have hc := q8_cnt_S P
      have hlP := q8_len P
      have hlS := q8_len (q8S P)
      rw [List.length_append] at hl
      simp only [List.count_append]
      rcases h2 with rfl | rfl | rfl
      · simp only [List.count_nil, List.length_nil, add_zero] at hl ⊢
        simp only [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2] at hlS ⊢
        have ew : P.count .B + P.count .C + P.count .D + 2 * P.count .D -
            (P.count .A + P.count .B + P.count .D) = P.count .C + 2 * P.count .D - P.count .A := by
          omega
        rw [ew]
        refine ⟨by omega, by omega, q8_pow_mono _ _ _ hP.2.2 (by omega)⟩
      · simp only [List.length_cons, List.length_nil, List.count_cons, List.count_nil] at hl ⊢
        simp only [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2] at hlS ⊢
        simp only [beq_self_eq_true, if_true, reduceCtorEq, beq_iff_eq, if_false]
        have ew : P.count .B + P.count .C + P.count .D + (0 + 1) + 2 * (P.count .D + 0) -
            (P.count .A + P.count .B + P.count .D + 0) =
            (P.count .C + 2 * P.count .D - P.count .A) + 1 := by
          omega
        rw [ew]
        refine ⟨by omega, by omega, q8_pow_step _ _ _ hP.2.2 (by omega)⟩
      · simp only [List.length_cons, List.length_nil, List.count_cons, List.count_nil] at hl ⊢
        simp only [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2] at hlS ⊢
        simp only [beq_self_eq_true, if_true, reduceCtorEq, beq_iff_eq, if_false]
        have ew : P.count .B + P.count .C + P.count .D + (0 + 0 + 1) + 2 * (P.count .D + 0 + 0) -
            (P.count .A + P.count .B + P.count .D + (0 + 1 + 0)) =
            P.count .C + 2 * P.count .D - P.count .A := by
          omega
        rw [ew]
        refine ⟨by omega, by omega, q8_pow_mono _ _ _ hP.2.2 (by omega)⟩

theorem q8_V_len (k : ℕ) : k + 1 ≤ (q8V k).length ∧ ∃ r, q8V k = .C :: r := by
  induction k with
  | zero => exact ⟨le_rfl, [], rfl⟩
  | succ k ih =>
    obtain ⟨h1, r, hr⟩ := ih
    have hS : q8V (k + 1) = .C :: .B :: q8S r := by
      show q8S (q8V k) = _
      rw [hr, q8_S_cons]
      rfl
    refine ⟨?_, _, hS⟩
    have h2 : r.length ≤ (q8S r).length := by
      clear hr hS h1
      induction r with
      | nil => simp [q8S]
      | cons x r ihr =>
        rw [q8_S_cons, List.length_append]
        cases x <;> simp [q8sig] <;> omega
    rw [hS]
    rw [hr] at h1
    simp only [List.length_cons] at h1 ⊢
    omega

def q8a (n : ℕ) : ℕ := 1 + (q8enc ((q8V n).take (n - 1))).length

theorem q8_pos (n : ℕ) (hn : 1 ≤ n) : isPosition n (q8a n) := by
  unfold isPosition
  rw [Filter.eventually_atTop]
  refine ⟨n + 2, fun t ht => ?_⟩
  obtain ⟨r, hr⟩ := q8_Dk_pre (t - 2)
  obtain ⟨r2, hr2⟩ := q8_V_mono n (t - 2 - n)
  rw [show n + (t - 2 - n) = t - 2 by omega] at hr2
  rw [show t = t - 2 + 1 + 1 by omega, q8_word, hr, ← hr2, List.append_assoc, q8_enc_app]
  rw [q8_places _ _ _ _ (by have := (q8_V_len n).1; omega)]
  rfl

theorem q8_sq (w : ℕ) : 2 ^ w * w ^ 2 ≤ 4 * 3 ^ w := by
  induction w with
  | zero => norm_num
  | succ w ih =>
    rcases Nat.lt_or_ge w 5 with h | h
    · interval_cases w <;> norm_num
    · have h2 : 2 * (w + 1) ^ 2 ≤ 3 * w ^ 2 := by nlinarith
      calc 2 ^ (w + 1) * (w + 1) ^ 2 = 2 ^ w * (2 * (w + 1) ^ 2) := by ring
        _ ≤ 2 ^ w * (3 * w ^ 2) := Nat.mul_le_mul_left _ h2
        _ = 3 * (2 ^ w * w ^ 2) := by ring
        _ ≤ 3 * (4 * 3 ^ w) := Nat.mul_le_mul_left _ ih
        _ = 4 * 3 ^ (w + 1) := by ring

theorem q8_main_nat (n : ℕ) (hn : 1 ≤ n) : ∃ w, q8a n + 1 = 2 * n + w ∧ 4 * w ≤ n + 4 ∧
    w ^ 2 ≤ 4 * n := by
  have hl := (q8_V_len n).1
  have hQ := q8_inv n (n - 1) (by omega)
  unfold q8Q at hQ
  set P := (q8V n).take (n - 1)
  have hP : P.length = n - 1 := by simp [P]; omega
  have hlen := q8_len P
  have he := q8_enc_len P
  set w := P.count .C + 2 * P.count .D - P.count .A with hw
  refine ⟨w, ?_, ?_, ?_⟩
  · unfold q8a
    rw [he]
    omega
  · omega
  · have h3 := hQ.2.2
    rw [show n - 1 + 1 = n by omega] at h3
    have h4 := q8_sq w
    have h5 : 2 ^ w * w ^ 2 ≤ 2 ^ w * (4 * n) := by
      calc 2 ^ w * w ^ 2 ≤ 4 * 3 ^ w := h4
        _ ≤ 4 * (2 ^ w * n) := Nat.mul_le_mul_left _ h3
        _ = 2 ^ w * (4 * n) := by ring
    exact Nat.le_of_mul_le_mul_left h5 (by positivity)

theorem q8_bounds (n : ℕ) (hn : 1 ≤ n) : -(1 / 4 : ℝ) ≤ 2 - (q8a n : ℝ) / n ∧
    2 - (q8a n : ℝ) / n ≤ 1 := by
  obtain ⟨w, h1, h2, h3⟩ := q8_main_nat n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have e1 : 4 * q8a n ≤ 9 * n := by omega
  have e2 : n ≤ q8a n := by omega
  have r1 : 4 * (q8a n : ℝ) ≤ 9 * n := by exact_mod_cast e1
  have r2 : (n : ℝ) ≤ q8a n := by exact_mod_cast e2
  constructor
  · have : (q8a n : ℝ) / n ≤ 9 / 4 := by
      rw [div_le_iff₀ hnpos]; linarith
    linarith
  · have : 1 ≤ (q8a n : ℝ) / n := by
      rw [le_div_iff₀ hnpos]; linarith
    linarith

theorem q8_lim : Filter.Tendsto (fun n : ℕ => (q8a n : ℝ) / n) Filter.atTop (nhds 2) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_ge (16 / (ε * ε) + 4 / ε)
  refine ⟨K + 1, fun n hn => ?_⟩
  obtain ⟨w, h1, h2, h3⟩ := q8_main_nat n (by omega)
  have hn1 : (K : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have r1 : (q8a n : ℝ) + 1 = 2 * n + w := by exact_mod_cast h1
  have r3 : (w : ℝ) ^ 2 ≤ 4 * n := by exact_mod_cast h3
  have r0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hA : 16 ≤ ε * ε * n := by
    have h4 : 16 / (ε * ε) ≤ n := by
      have : (0 : ℝ) ≤ 4 / ε := by positivity
      linarith
    rw [div_le_iff₀ (by positivity)] at h4
    linarith
  have hB : 4 ≤ ε * n := by
    have h4 : 4 / ε ≤ n := by
      have : (0 : ℝ) ≤ 16 / (ε * ε) := by positivity
      linarith
    rw [div_le_iff₀ hε] at h4
    linarith
  have r5 : (w : ℝ) < ε * n / 2 + 1 := by
    by_contra hcon
    push Not at hcon
    have h6 : 0 ≤ ε * n / 2 := by positivity
    have : (ε * n / 2) ^ 2 ≤ (w : ℝ) ^ 2 := pow_le_pow_left₀ h6 (by linarith) 2
    nlinarith
  rw [Real.dist_eq]
  have e : (q8a n : ℝ) / n - 2 = ((w : ℝ) - 1) / n := by
    field_simp
    linarith
  rw [e, abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos, abs_lt]
  constructor <;> linarith

end A283794Corrected

open OMA.S_oeis_a283794 A283794Corrected Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a283794.main := by
  exact ⟨q8a, q8_pos, q8_lim, q8_bounds⟩
