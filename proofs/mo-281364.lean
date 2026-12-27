import OMAStatements.S_mo_281364

import Mathlib

/-!
# Two walkers on a grid: exponential bounds for the survival probability

The bounds for opposite corners are from a comment by Cameron-Lyons in issue 243639; the parity facts, the
meeting probability 16^-(m-1) within m - 1 steps and the 3 × 3 data are from a comment by ckpxgfnksd-max there.
Parity: every move changes the coordinate sum of a walker by exactly 1 (also at the boundary, where the
walker is reflected), so the parity of the sum of all four coordinates is preserved by a simultaneous step.
Opposite parity: the walkers never meet. Lower bound: if the walkers differ in the first coordinate, the 4 of the 16 move
pairs in which both change only the second coordinate keep them distinct (and symmetrically). Upper bound: two walkers of the same parity at
Manhattan distance at most 2k meet within k steps with probability at least 16^-k (one move of each walker
reduces the distance by 2); the distance is at most 2(n + 1), and the estimate is iterated over blocks of
n + 1 steps. Matrix identity: induction on t, using that the survival probability of a coincident pair is 0.
Recurrence on the 3 × 3 grid: the pairs of the same parity fall into 7 classes with a fixed table of
successor counts (checked by `decide`), and the recurrence holds for the resulting linear system.
-/

namespace Mo281364Corrected
open OMA.S_mo_281364

-- MODULE 1: basic facts, parity, lower bound, opposite parity
theorem p458_self {n : ℕ} (t : ℕ) (a : Cell n) : survive t a a = 0 := by
  cases t <;> simp only [survive, if_true]

theorem p458_step {n : ℕ} (t : ℕ) (a b : Cell n) (h : a ≠ b) :
    survive (t + 1) a b = ∑ d : Bool × Bool, ∑ e : Bool × Bool, survive t (move a d) (move b e) / 16 := by
  simp only [survive, if_neg h]

theorem p458_avg_le (F G : Bool × Bool → Bool × Bool → ℚ) (h : ∀ d e, F d e ≤ G d e) :
    ∑ d : Bool × Bool, ∑ e : Bool × Bool, F d e / 16 ≤ ∑ d : Bool × Bool, ∑ e : Bool × Bool, G d e / 16 := by
  refine Finset.sum_le_sum (fun d _ => Finset.sum_le_sum (fun e _ => ?_))
  have := h d e
  linarith

theorem p458_avg_const (c : ℚ) : ∑ _d : Bool × Bool, ∑ _e : Bool × Bool, c / 16 = c := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  ring

theorem p458_avg_flag (c : Bool) (L : ℚ) :
    ∑ d : Bool × Bool, ∑ e : Bool × Bool, (if d.1 = c ∧ e.1 = c then L else 0) / 16 = L / 4 := by
  cases c <;> simp only [Fintype.sum_prod_type, Fintype.sum_bool] <;> norm_num <;> ring

theorem p458_nonneg {n : ℕ} (t : ℕ) (a b : Cell n) : 0 ≤ survive t a b := by
  induction t generalizing a b with
  | zero => simp only [survive]; split_ifs <;> norm_num
  | succ t ih =>
    by_cases h : a = b
    · rw [h, p458_self]
    · rw [p458_step t a b h]
      exact Finset.sum_nonneg (fun d _ => Finset.sum_nonneg (fun e _ => div_nonneg (ih _ _) (by norm_num)))

theorem p458_le_one {n : ℕ} (t : ℕ) (a b : Cell n) : survive t a b ≤ 1 := by
  induction t generalizing a b with
  | zero => simp only [survive]; split_ifs <;> norm_num
  | succ t ih =>
    by_cases h : a = b
    · rw [h, p458_self]; norm_num
    · rw [p458_step t a b h]
      exact le_trans (p458_avg_le _ (fun _ _ => (1 : ℚ)) (fun d e => ih _ _)) (le_of_eq (p458_avg_const 1))

theorem p458_inc_val {n : ℕ} (x : Fin (n + 2)) : (inc x).val = x.val + 1 ∨ (inc x).val + 1 = x.val := by
  unfold inc
  split_ifs with h
  · exact Or.inl rfl
  · right
    show x.val - 1 + 1 = x.val
    omega

theorem p458_dec_val {n : ℕ} (x : Fin (n + 2)) : (dec x).val = x.val + 1 ∨ (dec x).val + 1 = x.val := by
  unfold dec
  split_ifs with h
  · left
    show 1 = x.val + 1
    omega
  · right
    show x.val - 1 + 1 = x.val
    omega

theorem p458_move_sum {n : ℕ} (a : Cell n) (d : Bool × Bool) :
    (move a d).1.val + (move a d).2.val = a.1.val + a.2.val + 1 ∨
      (move a d).1.val + (move a d).2.val + 1 = a.1.val + a.2.val := by
  rcases d with ⟨_ | _, _ | _⟩
  · show a.1.val + (dec a.2).val = _ ∨ a.1.val + (dec a.2).val + 1 = _
    rcases p458_dec_val a.2 with h | h <;> omega
  · show a.1.val + (inc a.2).val = _ ∨ a.1.val + (inc a.2).val + 1 = _
    rcases p458_inc_val a.2 with h | h <;> omega
  · show (dec a.1).val + a.2.val = _ ∨ (dec a.1).val + a.2.val + 1 = _
    rcases p458_dec_val a.1 with h | h <;> omega
  · show (inc a.1).val + a.2.val = _ ∨ (inc a.1).val + a.2.val + 1 = _
    rcases p458_inc_val a.1 with h | h <;> omega

theorem p458_par_step {n : ℕ} (a b : Cell n) (d e : Bool × Bool) :
    ((move a d).1.val + (move a d).2.val + (move b e).1.val + (move b e).2.val) % 2
      = (a.1.val + a.2.val + b.1.val + b.2.val) % 2 := by
  rcases p458_move_sum a d with h | h <;> rcases p458_move_sum b e with h' | h' <;> omega

theorem p458_par_one {n : ℕ} (a b : Cell n) (d : Bool × Bool) :
    ((move a d).1.val + (move a d).2.val + b.1.val + b.2.val) % 2
      = (a.1.val + a.2.val + b.1.val + b.2.val + 1) % 2 := by
  rcases p458_move_sum a d with h | h <;> omega

theorem p458_odd_ne {n : ℕ} (a b : Cell n) (h : (a.1.val + a.2.val + b.1.val + b.2.val) % 2 = 1) : a ≠ b := by
  intro hab
  rw [hab] at h
  omega

theorem p458_move_false {n : ℕ} (a : Cell n) (x : Bool) : (move a (false, x)).1 = a.1 := by
  cases x <;> rfl

theorem p458_move_true {n : ℕ} (a : Cell n) (x : Bool) : (move a (true, x)).2 = a.2 := by
  cases x <;> rfl

theorem p458_odd {n : ℕ} (t : ℕ) (a b : Cell n) (h : (a.1.val + a.2.val + b.1.val + b.2.val) % 2 = 1) :
    survive t a b = 1 := by
  induction t generalizing a b with
  | zero => simp only [survive, if_neg (p458_odd_ne a b h)]
  | succ t ih =>
    rw [p458_step t a b (p458_odd_ne a b h)]
    have h1 : ∀ d e : Bool × Bool, survive t (move a d) (move b e) = 1 :=
      fun d e => ih _ _ ((p458_par_step a b d e).trans h)
    simp only [h1]
    exact p458_avg_const 1

theorem p458_lower {n : ℕ} (t : ℕ) (a b : Cell n) (h : a ≠ b) : (1 / 4 : ℚ) ^ t ≤ survive t a b := by
  induction t generalizing a b with
  | zero => simp only [survive, if_neg h, pow_zero, le_refl]
  | succ t ih =>
    rw [p458_step t a b h]
    have key : ∀ c : Bool, (∀ d e : Bool × Bool, d.1 = c ∧ e.1 = c → move a d ≠ move b e) →
        (1 / 4 : ℚ) ^ (t + 1) ≤ ∑ d : Bool × Bool, ∑ e : Bool × Bool, survive t (move a d) (move b e) / 16 := by
      intro c hc
      have h2 := p458_avg_le (fun d e => if d.1 = c ∧ e.1 = c then (1 / 4 : ℚ) ^ t else 0)
        (fun d e => survive t (move a d) (move b e)) (fun d e => by
          show (if d.1 = c ∧ e.1 = c then (1 / 4 : ℚ) ^ t else 0) ≤ survive t (move a d) (move b e)
          split_ifs with hde
          · exact ih _ _ (hc d e hde)
          · exact p458_nonneg _ _ _)
      rw [p458_avg_flag c ((1 / 4 : ℚ) ^ t)] at h2
      calc (1 / 4 : ℚ) ^ (t + 1) = (1 / 4 : ℚ) ^ t / 4 := by ring
        _ ≤ _ := h2
    by_cases h1 : a.1 = b.1
    · have h2 : a.2 ≠ b.2 := fun h2 => h (Prod.ext h1 h2)
      refine key true (fun d e hde hm => h2 ?_)
      rcases d with ⟨d1, d2⟩
      rcases e with ⟨e1, e2⟩
      obtain ⟨hd, he⟩ := hde
      simp only at hd he
      subst hd he
      have := congrArg Prod.snd hm
      rwa [p458_move_true, p458_move_true] at this
    · refine key false (fun d e hde hm => h1 ?_)
      rcases d with ⟨d1, d2⟩
      rcases e with ⟨e1, e2⟩
      obtain ⟨hd, he⟩ := hde
      simp only at hd he
      subst hd he
      have := congrArg Prod.fst hm
      rwa [p458_move_false, p458_move_false] at this
-- MODULE 2: upper bound for pairs of the same parity
def p458_D {n : ℕ} (a b : Cell n) : ℕ :=
  (a.1.val - b.1.val) + (b.1.val - a.1.val) + ((a.2.val - b.2.val) + (b.2.val - a.2.val))

theorem p458_inc_lt {n : ℕ} (x : Fin (n + 2)) (h : x.val + 1 < n + 2) : (inc x).val = x.val + 1 := by
  unfold inc
  rw [dif_pos h]

theorem p458_dec_pos {n : ℕ} (x : Fin (n + 2)) (h : x.val ≠ 0) : (dec x).val = x.val - 1 := by
  unfold dec
  rw [if_neg h]

theorem p458_D_comm {n : ℕ} (a b : Cell n) : p458_D a b = p458_D b a := by
  unfold p458_D
  omega

theorem p458_D_le {n : ℕ} (a b : Cell n) : p458_D a b ≤ 2 * (n + 1) := by
  have h1 := a.1.isLt
  have h2 := a.2.isLt
  have h3 := b.1.isLt
  have h4 := b.2.isLt
  unfold p458_D
  omega

theorem p458_D_zero {n : ℕ} (a b : Cell n) (h : p458_D a b = 0) : a = b := by
  unfold p458_D at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem p458_toward {n : ℕ} (a b : Cell n) (h : a ≠ b) : ∃ d : Bool × Bool, p458_D (move a d) b + 1 = p458_D a b := by
  have hb1 := b.1.isLt
  have hb2 := b.2.isLt
  by_cases h1 : a.1.val < b.1.val
  · refine ⟨(true, true), ?_⟩
    have h5 := p458_inc_lt a.1 (by omega)
    show p458_D (inc a.1, a.2) b + 1 = p458_D a b
    unfold p458_D
    show ((inc a.1).val - b.1.val) + (b.1.val - (inc a.1).val) + ((a.2.val - b.2.val) + (b.2.val - a.2.val)) + 1 = _
    omega
  by_cases h2 : b.1.val < a.1.val
  · refine ⟨(true, false), ?_⟩
    have h5 := p458_dec_pos a.1 (by omega)
    show p458_D (dec a.1, a.2) b + 1 = p458_D a b
    unfold p458_D
    show ((dec a.1).val - b.1.val) + (b.1.val - (dec a.1).val) + ((a.2.val - b.2.val) + (b.2.val - a.2.val)) + 1 = _
    omega
  by_cases h3 : a.2.val < b.2.val
  · refine ⟨(false, true), ?_⟩
    have h5 := p458_inc_lt a.2 (by omega)
    show p458_D (a.1, inc a.2) b + 1 = p458_D a b
    unfold p458_D
    show (a.1.val - b.1.val) + (b.1.val - a.1.val) + (((inc a.2).val - b.2.val) + (b.2.val - (inc a.2).val)) + 1 = _
    omega
  by_cases h4 : b.2.val < a.2.val
  · refine ⟨(false, false), ?_⟩
    have h5 := p458_dec_pos a.2 (by omega)
    show p458_D (a.1, dec a.2) b + 1 = p458_D a b
    unfold p458_D
    show (a.1.val - b.1.val) + (b.1.val - a.1.val) + (((dec a.2).val - b.2.val) + (b.2.val - (dec a.2).val)) + 1 = _
    omega
  exact absurd (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))) h

theorem p458_ind_sum (d0 e0 : Bool × Bool) (c : ℚ) :
    ∑ d : Bool × Bool, ∑ e : Bool × Bool, (if d = d0 ∧ e = e0 then c else 0) = c := by
  rw [Finset.sum_eq_single d0 (fun d _ hd => Finset.sum_eq_zero (fun e _ => if_neg (fun hh => hd hh.1)))
    (fun hh => absurd (Finset.mem_univ _) hh)]
  rw [Finset.sum_eq_single e0 (fun e _ he => if_neg (fun hh => he hh.2)) (fun hh => absurd (Finset.mem_univ _) hh)]
  exact if_pos ⟨rfl, rfl⟩

theorem p458_avg_one (F : Bool × Bool → Bool × Bool → ℚ) (h : ∀ d e, F d e ≤ 1) (d0 e0 : Bool × Bool) :
    ∑ d : Bool × Bool, ∑ e : Bool × Bool, F d e / 16 ≤ (15 + F d0 e0) / 16 := by
  have h2 := p458_avg_le F (fun d e => 1 - (if d = d0 ∧ e = e0 then 1 - F d0 e0 else 0)) (fun d e => by
    show F d e ≤ 1 - (if d = d0 ∧ e = e0 then 1 - F d0 e0 else 0)
    split_ifs with hde
    · rw [hde.1, hde.2]
      linarith
    · linarith [h d e])
  have h3 : ∑ d : Bool × Bool, ∑ e : Bool × Bool, (1 - (if d = d0 ∧ e = e0 then 1 - F d0 e0 else 0)) / 16
      = (15 + F d0 e0) / 16 := by
    have h4 := p458_avg_const 1
    have h5 := p458_ind_sum d0 e0 (1 - F d0 e0)
    simp only [sub_div, Finset.sum_sub_distrib, ← Finset.sum_div] at h4 h5 ⊢
    rw [h4, h5]
    ring
  exact h2.trans (le_of_eq h3)

theorem p458_c_le (k : ℕ) : 1 / (16 : ℚ) ^ k ≤ 1 := by
  rw [div_le_one (by positivity)]
  exact one_le_pow₀ (by norm_num)

theorem p458_meet {n : ℕ} (k : ℕ) : ∀ a b : Cell n, p458_D a b ≤ 2 * k →
    (a.1.val + a.2.val + b.1.val + b.2.val) % 2 = 0 → survive k a b ≤ 1 - 1 / (16 : ℚ) ^ k := by
  induction k with
  | zero =>
    intro a b hD _
    rw [p458_D_zero a b (by omega), p458_self]
    norm_num
  | succ k ih =>
    intro a b hD hp
    by_cases h : a = b
    · rw [h, p458_self]
      linarith [p458_c_le (k + 1)]
    · obtain ⟨d, hd⟩ := p458_toward a b h
      have hne : move a d ≠ b := p458_odd_ne _ _ (by rw [p458_par_one]; omega)
      obtain ⟨e, he⟩ := p458_toward b (move a d) hne.symm
      have he' : p458_D (move a d) (move b e) + 1 = p458_D (move a d) b := by
        rw [p458_D_comm (move a d) (move b e), p458_D_comm (move a d) b]
        exact he
      have hterm := ih (move a d) (move b e) (by omega) ((p458_par_step a b d e).trans hp)
      rw [p458_step k a b h]
      have h6 := p458_avg_one (fun d e => survive k (move a d) (move b e)) (fun d e => p458_le_one _ _ _) d e
      have e1 : 1 / (16 : ℚ) ^ (k + 1) = 1 / (16 : ℚ) ^ k / 16 := by rw [pow_succ, ← div_div]
      rw [e1]
      have h7 : (15 + survive k (move a d) (move b e)) / 16 ≤ 1 - 1 / (16 : ℚ) ^ k / 16 := by linarith
      exact h6.trans h7

theorem p458_submul {n : ℕ} (t : ℕ) (B : ℚ)
    (hB : ∀ a b : Cell n, (a.1.val + a.2.val + b.1.val + b.2.val) % 2 = 0 → survive t a b ≤ B) (k : ℕ) :
    ∀ a b : Cell n, (a.1.val + a.2.val + b.1.val + b.2.val) % 2 = 0 → survive (k + t) a b ≤ survive k a b * B := by
  induction k with
  | zero =>
    intro a b hp
    rw [Nat.zero_add]
    by_cases h : a = b
    · rw [h, p458_self, p458_self, zero_mul]
    · have h0 : survive 0 a b = 1 := by simp only [survive, if_neg h]
      rw [h0, one_mul]
      exact hB a b hp
  | succ k ih =>
    intro a b hp
    have e : k + 1 + t = (k + t) + 1 := by omega
    rw [e]
    by_cases h : a = b
    · rw [h, p458_self, p458_self, zero_mul]
    · rw [p458_step (k + t) a b h, p458_step k a b h, Finset.sum_mul]
      refine Finset.sum_le_sum (fun d _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun e _ => ?_)
      have h1 := ih (move a d) (move b e) ((p458_par_step a b d e).trans hp)
      have e2 : survive k (move a d) (move b e) / 16 * B = survive k (move a d) (move b e) * B / 16 := by ring
      rw [e2]
      linarith

theorem p458_upper_q {n : ℕ} (q : ℕ) : ∀ (r : ℕ) (a b : Cell n), (a.1.val + a.2.val + b.1.val + b.2.val) % 2 = 0 →
    survive (q * (n + 1) + r) a b ≤ (1 - 1 / (16 : ℚ) ^ (n + 1)) ^ q := by
  have hc0 : (0 : ℚ) ≤ 1 - 1 / (16 : ℚ) ^ (n + 1) := by linarith [p458_c_le (n + 1)]
  induction q with
  | zero =>
    intro r a b _
    rw [pow_zero]
    exact p458_le_one _ _ _
  | succ q ih =>
    intro r a b hp
    have e : (q + 1) * (n + 1) + r = (n + 1) + (q * (n + 1) + r) := by ring
    rw [e]
    have h1 := p458_submul (q * (n + 1) + r) _ (fun a b hp => ih r a b hp) (n + 1) a b hp
    have h2 := p458_meet (n + 1) a b (p458_D_le a b) hp
    calc survive (n + 1 + (q * (n + 1) + r)) a b
        ≤ survive (n + 1) a b * (1 - 1 / (16 : ℚ) ^ (n + 1)) ^ q := h1
      _ ≤ (1 - 1 / (16 : ℚ) ^ (n + 1)) * (1 - 1 / (16 : ℚ) ^ (n + 1)) ^ q :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg hc0 q)
      _ = (1 - 1 / (16 : ℚ) ^ (n + 1)) ^ (q + 1) := by ring

theorem p458_upper {n : ℕ} (t : ℕ) (a b : Cell n) (hp : (a.1.val + a.2.val + b.1.val + b.2.val) % 2 = 0) :
    survive t a b ≤ (1 - 1 / (16 : ℚ) ^ (n + 1)) ^ (t / (n + 1)) := by
  have h := p458_upper_q (t / (n + 1)) (t % (n + 1)) a b hp
  rwa [Nat.div_add_mod'] at h
-- MODULE 3: the matrix-power identity (first conjunct)
theorem p458_P_sum {n : ℕ} (a : Cell n) (h : Cell n → ℚ) :
    ∑ x : Cell n, P a x * h x = ∑ d : Bool × Bool, h (move a d) / 4 := by
  unfold P
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  ring

theorem p458_Q_sum {n : ℕ} (t : ℕ) (s : Live n) :
    ∑ s' : Live n, P s.val.1 s'.val.1 * P s.val.2 s'.val.2 * survive t s'.val.1 s'.val.2
      = ∑ d : Bool × Bool, ∑ e : Bool × Bool, survive t (move s.val.1 d) (move s.val.2 e) / 16 := by
  have h1 : ∑ s' : Live n, P s.val.1 s'.val.1 * P s.val.2 s'.val.2 * survive t s'.val.1 s'.val.2
      = ∑ p ∈ Finset.univ.filter (fun p : Cell n × Cell n => p.1 ≠ p.2),
          P s.val.1 p.1 * P s.val.2 p.2 * survive t p.1 p.2 :=
    (Finset.sum_subtype (Finset.univ.filter (fun p : Cell n × Cell n => p.1 ≠ p.2))
      (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun p : Cell n × Cell n => P s.val.1 p.1 * P s.val.2 p.2 * survive t p.1 p.2)).symm
  have h2 : ∑ p ∈ Finset.univ.filter (fun p : Cell n × Cell n => p.1 ≠ p.2),
        P s.val.1 p.1 * P s.val.2 p.2 * survive t p.1 p.2
      = ∑ p : Cell n × Cell n, P s.val.1 p.1 * P s.val.2 p.2 * survive t p.1 p.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    split_ifs with hp
    · rfl
    · rw [not_not.mp hp, p458_self, mul_zero]
  have h3 : ∀ x : Cell n, ∑ y : Cell n, P s.val.1 x * P s.val.2 y * survive t x y
      = P s.val.1 x * (∑ e : Bool × Bool, survive t x (move s.val.2 e) / 4) := by
    intro x
    rw [← p458_P_sum s.val.2 (fun y => survive t x y), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun y _ => mul_assoc _ _ _)
  rw [h1, h2, Fintype.sum_prod_type]
  simp only [h3]
  rw [p458_P_sum s.val.1 (fun x => ∑ e : Bool × Bool, survive t x (move s.val.2 e) / 4)]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  ring

theorem p458_matrix {n : ℕ} (t : ℕ) :
    ∀ s : Live n, survive t s.val.1 s.val.2 = ((Q n ^ t).mulVec (fun _ => 1)) s := by
  induction t with
  | zero =>
    intro s
    rw [pow_zero, Matrix.one_mulVec]
    simp only [survive, if_neg s.property]
  | succ t ih =>
    intro s
    have hf : (Q n ^ t).mulVec (fun _ => (1 : ℚ)) = fun s' : Live n => survive t s'.val.1 s'.val.2 :=
      funext (fun s' => (ih s').symm)
    rw [pow_succ', ← Matrix.mulVec_mulVec, hf, p458_step t _ _ s.property, ← p458_Q_sum t s]
    rfl
-- MODULE 4: the 3 x 3 grid, exact recurrence (classes of pairs: 0 equal, 1 corners on a side, 2 opposite corners,
-- 3 corner or edge midpoint with the centre, 4 adjacent edge midpoints, 5 opposite edge midpoints, 6 opposite parity)
def p458_cls (a b : Cell 1) : Fin 7 :=
  if a = b then 0 else if (a.1.val + a.2.val + b.1.val + b.2.val) % 2 = 1 then 6
  else if a = (1, 1) ∨ b = (1, 1) then 3
  else if a.1.val % 2 = 0 ∧ a.2.val % 2 = 0 then (if a.1 = b.1 ∨ a.2 = b.2 then 1 else 2)
  else (if a.1 = b.1 ∨ a.2 = b.2 then 5 else 4)

def p458_N : Fin 7 → Fin 7 → ℕ
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0 | 0, 4 => 0 | 0, 5 => 0 | 0, 6 => 0
  | 1, 0 => 4 | 1, 1 => 0 | 1, 2 => 0 | 1, 3 => 0 | 1, 4 => 8 | 1, 5 => 4 | 1, 6 => 0
  | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 0 | 2, 3 => 0 | 2, 4 => 8 | 2, 5 => 8 | 2, 6 => 0
  | 3, 0 => 4 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => 0 | 3, 4 => 8 | 3, 5 => 4 | 3, 6 => 0
  | 4, 0 => 5 | 4, 1 => 2 | 4, 2 => 1 | 4, 3 => 8 | 4, 4 => 0 | 4, 5 => 0 | 4, 6 => 0
  | 5, 0 => 4 | 5, 1 => 2 | 5, 2 => 2 | 5, 3 => 8 | 5, 4 => 0 | 5, 5 => 0 | 5, 6 => 0
  | 6, 0 => 0 | 6, 1 => 0 | 6, 2 => 0 | 6, 3 => 0 | 6, 4 => 0 | 6, 5 => 0 | 6, 6 => 16

def p458_L (f : Fin 7 → ℚ) : Fin 7 → ℚ
  | 0 => 0
  | 1 => (4 * f 0 + 8 * f 4 + 4 * f 5) / 16
  | 2 => (8 * f 4 + 8 * f 5) / 16
  | 3 => (4 * f 0 + 8 * f 4 + 4 * f 5) / 16
  | 4 => (5 * f 0 + 2 * f 1 + 1 * f 2 + 8 * f 3) / 16
  | 5 => (4 * f 0 + 2 * f 1 + 2 * f 2 + 8 * f 3) / 16
  | 6 => (16 * f 6) / 16

def p458_u0 : Fin 7 → ℚ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1

theorem p458_u0_ne : ∀ k : Fin 7, k ≠ 0 → p458_u0 k = 1 := by
  intro k hk
  match k, hk with
  | 0, hk => exact absurd rfl hk
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl

def p458_u : ℕ → Fin 7 → ℚ
  | 0 => p458_u0
  | t + 1 => p458_L (p458_u t)

theorem p458_count : ∀ a b : Cell 1, a ≠ b → ∀ c : Fin 7,
    (Finset.univ.filter (fun p : (Bool × Bool) × (Bool × Bool) => p458_cls (move a p.1) (move b p.2) = c)).card
      = p458_N (p458_cls a b) c := by
  decide

theorem p458_NL (k : Fin 7) (f : Fin 7 → ℚ) : (∑ c : Fin 7, (p458_N k c : ℚ) * f c) / 16 = p458_L f k := by
  match k with
  | 0 => simp only [Fin.sum_univ_seven, p458_N, p458_L]; push_cast; ring
  | 1 => simp only [Fin.sum_univ_seven, p458_N, p458_L]; push_cast; ring
  | 2 => simp only [Fin.sum_univ_seven, p458_N, p458_L]; push_cast; ring
  | 3 => simp only [Fin.sum_univ_seven, p458_N, p458_L]; push_cast; ring
  | 4 => simp only [Fin.sum_univ_seven, p458_N, p458_L]; push_cast; ring
  | 5 => simp only [Fin.sum_univ_seven, p458_N, p458_L]; push_cast; ring
  | 6 => simp only [Fin.sum_univ_seven, p458_N, p458_L]; push_cast; ring

theorem p458_avg_cls (a b : Cell 1) (h : a ≠ b) (f : Fin 7 → ℚ) :
    ∑ d : Bool × Bool, ∑ e : Bool × Bool, f (p458_cls (move a d) (move b e)) / 16 = p458_L f (p458_cls a b) := by
  have h1 : ∑ d : Bool × Bool, ∑ e : Bool × Bool, f (p458_cls (move a d) (move b e)) / 16
      = (∑ p : (Bool × Bool) × (Bool × Bool), f (p458_cls (move a p.1) (move b p.2))) / 16 := by
    rw [Fintype.sum_prod_type (fun p : (Bool × Bool) × (Bool × Bool) => f (p458_cls (move a p.1) (move b p.2))), Finset.sum_div]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.sum_div]
  have h2 := Finset.sum_fiberwise' (Finset.univ : Finset ((Bool × Bool) × (Bool × Bool)))
    (fun p : (Bool × Bool) × (Bool × Bool) => p458_cls (move a p.1) (move b p.2)) f
  rw [h1, ← h2, ← p458_NL]
  congr 1
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_const, p458_count a b h c, nsmul_eq_mul]

theorem p458_cls_ne (a b : Cell 1) (h : a ≠ b) : p458_cls a b ≠ 0 := by
  unfold p458_cls
  rw [if_neg h]
  split_ifs <;> decide

theorem p458_tab (t : ℕ) : ∀ a b : Cell 1, survive t a b = p458_u t (p458_cls a b) := by
  induction t with
  | zero =>
    intro a b
    by_cases h : a = b
    · subst h
      have hc : p458_cls a a = 0 := if_pos rfl
      rw [p458_self, hc]
      rfl
    · have h0 : survive 0 a b = 1 := by simp only [survive, if_neg h]
      rw [h0]
      exact (p458_u0_ne _ (p458_cls_ne a b h)).symm
  | succ t ih =>
    intro a b
    by_cases h : a = b
    · subst h
      have hc : p458_cls a a = 0 := if_pos rfl
      rw [p458_self, hc]
      rfl
    · rw [p458_step t a b h]
      simp only [ih]
      exact p458_avg_cls a b h (p458_u t)

theorem p458_base : ∀ c : Fin 7, c ≠ 6 → p458_u 4 c = 9 / 16 * p458_u 2 c - 5 / 1024 * p458_u 0 c := by
  intro c hc
  match c, hc with
  | 0, _ => simp only [p458_u, p458_L, p458_u0]; norm_num
  | 1, _ => simp only [p458_u, p458_L, p458_u0]; norm_num
  | 2, _ => simp only [p458_u, p458_L, p458_u0]; norm_num
  | 3, _ => simp only [p458_u, p458_L, p458_u0]; norm_num
  | 4, _ => simp only [p458_u, p458_L, p458_u0]; norm_num
  | 5, _ => simp only [p458_u, p458_L, p458_u0]; norm_num
  | 6, hc => exact absurd rfl hc

theorem p458_rec_u (t : ℕ) : ∀ c : Fin 7, c ≠ 6 →
    p458_u (t + 4) c = 9 / 16 * p458_u (t + 2) c - 5 / 1024 * p458_u t c := by
  induction t with
  | zero => exact p458_base
  | succ t ih =>
    intro c hc
    have e1 : p458_u (t + 1 + 4) c = p458_L (p458_u (t + 4)) c := rfl
    have e2 : p458_u (t + 1 + 2) c = p458_L (p458_u (t + 2)) c := rfl
    have e3 : p458_u (t + 1) c = p458_L (p458_u t) c := rfl
    rw [e1, e2, e3]
    have i0 := ih 0 (by decide)
    have i1 := ih 1 (by decide)
    have i2 := ih 2 (by decide)
    have i3 := ih 3 (by decide)
    have i4 := ih 4 (by decide)
    have i5 := ih 5 (by decide)
    match c, hc with
    | 0, _ => simp only [p458_L]; norm_num
    | 1, _ => simp only [p458_L]; linarith
    | 2, _ => simp only [p458_L]; linarith
    | 3, _ => simp only [p458_L]; linarith
    | 4, _ => simp only [p458_L]; linarith
    | 5, _ => simp only [p458_L]; linarith
    | 6, hc => exact absurd rfl hc

theorem p458_corner (t : ℕ) : survive (n := 1) (t + 4) (0, 0) (2, 2)
    = 9 / 16 * survive (n := 1) (t + 2) (0, 0) (2, 2) - 5 / 1024 * survive (n := 1) t (0, 0) (2, 2) := by
  have hc : p458_cls (0, 0) (2, 2) = 2 := by decide
  rw [p458_tab, p458_tab, p458_tab, hc]
  exact p458_rec_u t 2 (by decide)

end Mo281364Corrected

open OMA.S_mo_281364 Mo281364Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_281364.main := by
  exact ⟨fun n t s => p458_matrix t s, fun n t a b h => p458_lower t a b h, fun n t a b h => p458_upper t a b h,
    fun n t a b h => p458_odd t a b h, fun t => p458_corner t⟩
