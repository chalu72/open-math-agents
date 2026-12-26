import OMAStatements.S_oeis_a340063

import Mathlib

/-!
# A340063 is a permutation of the positive integers

pr k is the k-th prime. The sequence is built by an explicit recursion on the state (terms so far, index K of the
last prime placed, digit sum R still missing before the next prime), starting from the term 2: if R = 0 the next
term is pr (K + 1); otherwise it is the least positive non-prime not yet used with digit sum at most R (a large
power of 10 always qualifies). Invariant: R + 2 + (digit sum of the non-prime terms so far) = pr (K + 1).

Validity follows from the invariant; R drops strictly at non-prime steps, so every prime is reached. Minimality:
if b is valid, starts with 2 and agrees with the sequence below n + 1, then either the next prime of b stands at
n + 1 (then R = 0 and the terms agree) or b (n + 1) is a legal candidate, so the least choice is at most it.
Range: by strong induction on a non-prime m, all smaller positive non-primes occur by some index; prime gaps are
unbounded (n! + j is composite for 2 ≤ j ≤ n), so later some R is at least the digit sum of m, and then m is
chosen unless it occurred before.
-/

namespace OeisA340063Corrected
open OMA.S_oeis_a340063

/-! ### Primes by index -/

/-- The `k`-th prime, `p401_pr 0 = 2`. -/
noncomputable def p401_pr (k : ℕ) : ℕ := Nat.nth Nat.Prime k

theorem p401_pr_prime (k : ℕ) : (p401_pr k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

theorem p401_pr_lt {i j : ℕ} (h : i < j) : p401_pr i < p401_pr j :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime h

theorem p401_pr_inj {i j : ℕ} (h : p401_pr i = p401_pr j) : i = j :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h

theorem p401_pr_zero : p401_pr 0 = 2 := Nat.nth_prime_zero_eq_two

theorem p401_pr_one : p401_pr 1 = 3 := Nat.nth_prime_one_eq_three

/-- There is no prime strictly between two consecutive primes. -/
theorem p401_pr_next (k q : ℕ) (hq : q.Prime) (h : p401_pr k < q) : p401_pr (k + 1) ≤ q := by
  by_contra hc
  rw [not_le] at hc
  have h2 : q ≤ Nat.nth Nat.Prime k := Nat.le_nth_of_lt_nth_succ hc hq
  unfold p401_pr at h
  omega

theorem p401_pr_surj (q : ℕ) (hq : q.Prime) : ∃ k, p401_pr k = q :=
  ⟨Nat.count Nat.Prime q, Nat.nth_count hq⟩

/-- Prime gaps are unbounded beyond any index. -/
theorem p401_gap (g N : ℕ) : ∃ k, N ≤ k ∧ p401_pr k + g ≤ p401_pr (k + 1) := by
  obtain ⟨n, hn1, hn2, hn3⟩ : ∃ n, g ≤ n ∧ p401_pr N ≤ n ∧ 2 ≤ n :=
    ⟨g + p401_pr N + 2, by omega, by omega, by omega⟩
  have hF : n ≤ n.factorial := Nat.self_le_factorial n
  have hc : N < Nat.count Nat.Prime (n.factorial + 2) :=
    (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).2
      (lt_of_le_of_lt hn2 (by omega : n < n.factorial + 2))
  obtain ⟨k, hk⟩ : ∃ k, Nat.count Nat.Prime (n.factorial + 2) = k + 1 :=
    ⟨Nat.count Nat.Prime (n.factorial + 2) - 1, by omega⟩
  have h1 : p401_pr k < n.factorial + 2 := Nat.nth_lt_of_lt_count (by omega)
  have h2 : n.factorial + 2 ≤ p401_pr (k + 1) := by
    by_contra hlt
    rw [not_le] at hlt
    have h3 : k + 1 < Nat.count Nat.Prime (n.factorial + 2) :=
      (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).2 hlt
    omega
  have h3 : n.factorial + n + 1 ≤ p401_pr (k + 1) := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨j, hj⟩ : ∃ j, p401_pr (k + 1) = n.factorial + j :=
      ⟨p401_pr (k + 1) - n.factorial, by omega⟩
    have hd : j ∣ n.factorial := Nat.dvd_factorial (by omega) (by omega)
    have hd2 : j ∣ p401_pr (k + 1) := by
      rw [hj]
      exact Dvd.dvd.add hd dvd_rfl
    have hpos := Nat.factorial_pos n
    rcases Nat.Prime.eq_one_or_self_of_dvd (p401_pr_prime (k + 1)) j hd2 with h4 | h4
    · omega
    · omega
  exact ⟨k, by omega, by omega⟩

/-! ### Digit sums -/

theorem p401_ds_pos : ∀ m : ℕ, 0 < m → 0 < OMA.S_oeis_a340063.digitSum m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    unfold OMA.S_oeis_a340063.digitSum
    rw [Nat.digits_def' (by norm_num) hm, List.sum_cons]
    by_cases h : m % 10 = 0
    · have h2 := ih (m / 10) (by omega) (by omega)
      unfold OMA.S_oeis_a340063.digitSum at h2
      omega
    · omega

theorem p401_ds_pow (e : ℕ) : OMA.S_oeis_a340063.digitSum (10 ^ e) = 1 := by
  induction e with
  | zero =>
    unfold OMA.S_oeis_a340063.digitSum
    norm_num
  | succ e ih =>
    unfold OMA.S_oeis_a340063.digitSum at ih ⊢
    rw [pow_succ', Nat.digits_base_mul (by norm_num) (by positivity), List.sum_cons, ih]

theorem p401_le_sum (L : List ℕ) : ∀ x ∈ L, x ≤ L.sum := by
  induction L with
  | nil =>
    intro x hx
    cases hx
  | cons y L ih =>
    intro x hx
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with h | h
    · omega
    · have := ih x h
      omega

/-! ### The greedy choice -/

/-- The least positive non-prime outside `L` with digit sum at most `r`. -/
noncomputable def p401_pick (L : List ℕ) (r : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ¬ m.Prime ∧ m ∉ L ∧ OMA.S_oeis_a340063.digitSum m ≤ r}

theorem p401_pick_spec (L : List ℕ) (r : ℕ) (hr : r ≠ 0) :
    0 < p401_pick L r ∧ ¬ (p401_pick L r).Prime ∧ p401_pick L r ∉ L ∧
      OMA.S_oeis_a340063.digitSum (p401_pick L r) ≤ r := by
  have hne : {m : ℕ | 0 < m ∧ ¬ m.Prime ∧ m ∉ L ∧
      OMA.S_oeis_a340063.digitSum m ≤ r}.Nonempty := by
    refine ⟨10 ^ (L.sum + 2), by positivity, Nat.Prime.not_prime_pow (by omega), ?_, ?_⟩
    · intro hmem
      have h1 := p401_le_sum L _ hmem
      have h2 : L.sum + 2 < 10 ^ (L.sum + 2) := Nat.lt_pow_self (by norm_num)
      omega
    · rw [p401_ds_pow]
      omega
  exact Nat.sInf_mem hne

theorem p401_pick_le (L : List ℕ) (r m : ℕ) (h1 : 0 < m) (h2 : ¬ m.Prime) (h3 : m ∉ L)
    (h4 : OMA.S_oeis_a340063.digitSum m ≤ r) : p401_pick L r ≤ m :=
  Nat.sInf_le ⟨h1, h2, h3, h4⟩

/-! ### The greedy sequence with its state -/

/-- Value, list of the terms so far, index of the last prime, digit sum still missing. -/
noncomputable def p401_st : ℕ → ℕ × List ℕ × ℕ × ℕ
  | 0 => (2, [2], 0, 1)
  | n + 1 =>
    if (p401_st n).2.2.2 = 0 then
      (p401_pr ((p401_st n).2.2.1 + 1), p401_pr ((p401_st n).2.2.1 + 1) :: (p401_st n).2.1,
        (p401_st n).2.2.1 + 1,
        p401_pr ((p401_st n).2.2.1 + 1 + 1) - p401_pr ((p401_st n).2.2.1 + 1))
    else
      (p401_pick (p401_st n).2.1 (p401_st n).2.2.2,
        p401_pick (p401_st n).2.1 (p401_st n).2.2.2 :: (p401_st n).2.1,
        (p401_st n).2.2.1,
        (p401_st n).2.2.2 -
          OMA.S_oeis_a340063.digitSum (p401_pick (p401_st n).2.1 (p401_st n).2.2.2))

noncomputable def p401_a (n : ℕ) : ℕ := (p401_st n).1
noncomputable def p401_U (n : ℕ) : List ℕ := (p401_st n).2.1
noncomputable def p401_K (n : ℕ) : ℕ := (p401_st n).2.2.1
noncomputable def p401_R (n : ℕ) : ℕ := (p401_st n).2.2.2

theorem p401_a_zero : p401_a 0 = 2 := by
  unfold p401_a
  rw [p401_st]

theorem p401_U_zero : p401_U 0 = [2] := by
  unfold p401_U
  rw [p401_st]

theorem p401_K_zero : p401_K 0 = 0 := by
  unfold p401_K
  rw [p401_st]

theorem p401_R_zero : p401_R 0 = 1 := by
  unfold p401_R
  rw [p401_st]

theorem p401_step0 (n : ℕ) (h : p401_R n = 0) :
    p401_a (n + 1) = p401_pr (p401_K n + 1) ∧ p401_U (n + 1) = p401_a (n + 1) :: p401_U n ∧
    p401_K (n + 1) = p401_K n + 1 ∧
    p401_R (n + 1) = p401_pr (p401_K n + 1 + 1) - p401_pr (p401_K n + 1) := by
  have h' : (p401_st n).2.2.2 = 0 := h
  have e : p401_st (n + 1) = (p401_pr ((p401_st n).2.2.1 + 1),
      p401_pr ((p401_st n).2.2.1 + 1) :: (p401_st n).2.1, (p401_st n).2.2.1 + 1,
      p401_pr ((p401_st n).2.2.1 + 1 + 1) - p401_pr ((p401_st n).2.2.1 + 1)) := by
    rw [p401_st, if_pos h']
  unfold p401_a p401_U p401_K p401_R
  rw [e]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem p401_step1 (n : ℕ) (h : p401_R n ≠ 0) :
    p401_a (n + 1) = p401_pick (p401_U n) (p401_R n) ∧
    p401_U (n + 1) = p401_a (n + 1) :: p401_U n ∧
    p401_K (n + 1) = p401_K n ∧
    p401_R (n + 1) = p401_R n - OMA.S_oeis_a340063.digitSum (p401_a (n + 1)) := by
  have h' : ¬ (p401_st n).2.2.2 = 0 := h
  have e : p401_st (n + 1) = (p401_pick (p401_st n).2.1 (p401_st n).2.2.2,
      p401_pick (p401_st n).2.1 (p401_st n).2.2.2 :: (p401_st n).2.1, (p401_st n).2.2.1,
      (p401_st n).2.2.2 -
        OMA.S_oeis_a340063.digitSum (p401_pick (p401_st n).2.1 (p401_st n).2.2.2)) := by
    rw [p401_st, if_neg h']
  unfold p401_a p401_U p401_K p401_R
  rw [e]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A non-prime step: the new term is positive, not prime, unused, of small digit sum. -/
theorem p401_step1_spec (n : ℕ) (h : p401_R n ≠ 0) :
    0 < p401_a (n + 1) ∧ ¬ (p401_a (n + 1)).Prime ∧ p401_a (n + 1) ∉ p401_U n ∧
      OMA.S_oeis_a340063.digitSum (p401_a (n + 1)) ≤ p401_R n := by
  rw [(p401_step1 n h).1]
  exact p401_pick_spec _ _ h

theorem p401_prime_iff (n : ℕ) : (p401_a (n + 1)).Prime ↔ p401_R n = 0 := by
  constructor
  · intro hp
    by_contra h
    exact (p401_step1_spec n h).2.1 hp
  · intro h
    rw [(p401_step0 n h).1]
    exact p401_pr_prime _

theorem p401_a_pos (n : ℕ) : 0 < p401_a n := by
  cases n with
  | zero =>
    rw [p401_a_zero]
    omega
  | succ n =>
    by_cases h : p401_R n = 0
    · exact ((p401_prime_iff n).2 h).pos
    · exact (p401_step1_spec n h).1

theorem p401_U_succ (n : ℕ) : p401_U (n + 1) = p401_a (n + 1) :: p401_U n := by
  by_cases h : p401_R n = 0
  · exact (p401_step0 n h).2.1
  · exact (p401_step1 n h).2.1

theorem p401_U_mem (n m : ℕ) : m ∈ p401_U n ↔ ∃ j, j ≤ n ∧ p401_a j = m := by
  induction n with
  | zero =>
    rw [p401_U_zero]
    constructor
    · intro h
      refine ⟨0, le_refl 0, ?_⟩
      rw [p401_a_zero]
      exact (List.mem_singleton.1 h).symm
    · rintro ⟨j, hj, e⟩
      have hj0 : j = 0 := by omega
      rw [hj0, p401_a_zero] at e
      exact List.mem_singleton.2 e.symm
  | succ n ih =>
    rw [p401_U_succ, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact ⟨n + 1, le_refl _, h.symm⟩
      · obtain ⟨j, hj, e⟩ := ih.1 h
        exact ⟨j, by omega, e⟩
    · rintro ⟨j, hj, e⟩
      by_cases hjn : j = n + 1
      · left
        rw [← e, hjn]
      · right
        exact ih.2 ⟨j, by omega, e⟩

theorem p401_K_step (n : ℕ) : p401_K n ≤ p401_K (n + 1) ∧ p401_K (n + 1) ≤ p401_K n + 1 := by
  by_cases h : p401_R n = 0
  · rw [(p401_step0 n h).2.2.1]
    omega
  · rw [(p401_step1 n h).2.2.1]
    omega

theorem p401_K_mono (i d : ℕ) : p401_K i ≤ p401_K (i + d) := by
  induction d with
  | zero => exact le_refl _
  | succ d ih =>
    have := (p401_K_step (i + d)).1
    exact le_trans ih this

theorem p401_K_le (n : ℕ) : p401_K n ≤ n := by
  induction n with
  | zero =>
    rw [p401_K_zero]
  | succ n ih =>
    have := (p401_K_step n).2
    omega

/-- A prime term is the prime with the current index. -/
theorem p401_prime_eq (n : ℕ) (hp : (p401_a n).Prime) : p401_a n = p401_pr (p401_K n) := by
  cases n with
  | zero => rw [p401_a_zero, p401_K_zero, p401_pr_zero]
  | succ n =>
    have h := (p401_prime_iff n).1 hp
    rw [(p401_step0 n h).1, (p401_step0 n h).2.2.1]

theorem p401_K_lt (i j : ℕ) (h : i < j) (hp : (p401_a j).Prime) : p401_K i < p401_K j := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  have h0 := (p401_prime_iff (i + d)).1 hp
  have h1 := (p401_step0 (i + d) h0).2.2.1
  have h2 := p401_K_mono i d
  omega

/-- Total digit sum of the non-prime terms so far. -/
noncomputable def p401_T : ℕ → ℕ
  | 0 => 0
  | n + 1 => if p401_R n = 0 then p401_T n
      else p401_T n + OMA.S_oeis_a340063.digitSum (p401_a (n + 1))

theorem p401_T_zero : p401_T 0 = 0 := by
  rw [p401_T]

theorem p401_T_succ0 (n : ℕ) (h : p401_R n = 0) : p401_T (n + 1) = p401_T n := by
  rw [p401_T, if_pos h]

theorem p401_T_succ1 (n : ℕ) (h : p401_R n ≠ 0) :
    p401_T (n + 1) = p401_T n + OMA.S_oeis_a340063.digitSum (p401_a (n + 1)) := by
  rw [p401_T, if_neg h]

theorem p401_inv (n : ℕ) : p401_R n + 2 + p401_T n = p401_pr (p401_K n + 1) := by
  induction n with
  | zero =>
    rw [p401_R_zero, p401_T_zero, p401_K_zero, p401_pr_one]
  | succ n ih =>
    by_cases h : p401_R n = 0
    · rw [(p401_step0 n h).2.2.2, (p401_step0 n h).2.2.1, p401_T_succ0 n h]
      have hlt : p401_pr (p401_K n + 1) < p401_pr (p401_K n + 1 + 1) := p401_pr_lt (by omega)
      omega
    · rw [(p401_step1 n h).2.2.2, (p401_step1 n h).2.2.1, p401_T_succ1 n h]
      have := (p401_step1_spec n h).2.2.2
      omega

theorem p401_inv_prime (n : ℕ) (hp : (p401_a n).Prime) : 2 + p401_T n = p401_a n := by
  cases n with
  | zero => rw [p401_T_zero, p401_a_zero]
  | succ n =>
    have h := (p401_prime_iff n).1 hp
    have h1 := p401_inv n
    rw [p401_T_succ0 n h, (p401_step0 n h).1]
    omega

theorem p401_R_prime (n : ℕ) (hp : (p401_a n).Prime) :
    p401_R n + p401_pr (p401_K n) = p401_pr (p401_K n + 1) := by
  have h1 := p401_inv n
  have h2 := p401_inv_prime n hp
  have h3 := p401_prime_eq n hp
  omega

/-- Digit sums over a stretch without primes. -/
theorem p401_sum (i d : ℕ) (h : ∀ k, i < k → k < i + 1 + d → ¬ (p401_a k).Prime) :
    p401_T (i + d) = p401_T i +
      ∑ k ∈ Finset.Ioo i (i + 1 + d), OMA.S_oeis_a340063.digitSum (p401_a k) := by
  induction d with
  | zero =>
    have h0 : ∑ k ∈ Finset.Ioo i (i + 1 + 0), OMA.S_oeis_a340063.digitSum (p401_a k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have := Finset.mem_Ioo.1 hk
      omega
    rw [h0]
    rfl
  | succ d ih =>
    have h1 := ih (fun k hk1 hk2 => h k hk1 (by omega))
    have hnp : ¬ (p401_a (i + d + 1)).Prime := h (i + d + 1) (by omega) (by omega)
    have hR : p401_R (i + d) ≠ 0 := fun h0 => hnp ((p401_prime_iff (i + d)).2 h0)
    have hins : Finset.Ioo i (i + 1 + (d + 1)) = insert (i + d + 1) (Finset.Ioo i (i + 1 + d)) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Ioo]
      omega
    have hnm : i + d + 1 ∉ Finset.Ioo i (i + 1 + d) := by
      simp only [Finset.mem_Ioo]
      omega
    rw [hins, Finset.sum_insert hnm]
    have h2 : p401_T (i + (d + 1)) =
        p401_T (i + d) + OMA.S_oeis_a340063.digitSum (p401_a (i + d + 1)) :=
      p401_T_succ1 (i + d) hR
    omega

/-- The position of the last prime. -/
theorem p401_last (n : ℕ) : ∃ ip, ip ≤ n ∧ (p401_a ip).Prime ∧ p401_K ip = p401_K n ∧
    ∀ j, ip < j → j ≤ n → ¬ (p401_a j).Prime := by
  induction n with
  | zero =>
    refine ⟨0, le_refl 0, ?_, rfl, fun j h1 h2 => by omega⟩
    rw [p401_a_zero]
    exact Nat.prime_two
  | succ n ih =>
    by_cases h : p401_R n = 0
    · exact ⟨n + 1, le_refl _, (p401_prime_iff n).2 h, rfl, fun j h1 h2 => by omega⟩
    · obtain ⟨ip, h1, h2, h3, h4⟩ := ih
      refine ⟨ip, by omega, h2, ?_, ?_⟩
      · rw [(p401_step1 n h).2.2.1, h3]
      · intro j hj1 hj2
        by_cases hjn : j = n + 1
        · rw [hjn]
          exact (p401_step1_spec n h).2.1
        · exact h4 j hj1 (by omega)

theorem p401_star (n ip : ℕ) (h1 : ip ≤ n) (hp : (p401_a ip).Prime) (hK : p401_K ip = p401_K n)
    (hno : ∀ j, ip < j → j ≤ n → ¬ (p401_a j).Prime) :
    ∑ k ∈ Finset.Ioo ip (n + 1), OMA.S_oeis_a340063.digitSum (p401_a k) + p401_R n
      + p401_pr (p401_K n) = p401_pr (p401_K n + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = ip + d := ⟨n - ip, by omega⟩
  have h2 := p401_sum ip d (fun k hk1 hk2 => hno k hk1 (by omega))
  have h3 := p401_inv (ip + d)
  have h4 := p401_inv_prime ip hp
  have h5 := p401_prime_eq ip hp
  rw [hK] at h5
  have e : ip + d + 1 = ip + 1 + d := by omega
  rw [e]
  omega

/-! ### The greedy sequence is valid -/

theorem p401_fresh (n : ℕ) : p401_a (n + 1) ∉ p401_U n := by
  by_cases h : p401_R n = 0
  · intro hmem
    obtain ⟨j, hj, e⟩ := (p401_U_mem n _).1 hmem
    have hp : (p401_a j).Prime := by
      rw [e]
      exact (p401_prime_iff n).2 h
    have h1 := p401_prime_eq j hp
    rw [e, (p401_step0 n h).1] at h1
    have h2 := p401_pr_inj h1
    obtain ⟨d, rfl⟩ : ∃ d, n = j + d := ⟨n - j, by omega⟩
    have h3 := p401_K_mono j d
    omega
  · exact (p401_step1_spec n h).2.2.1

theorem p401_ne (i j : ℕ) (h : i < j) : p401_a i ≠ p401_a j := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  intro e
  exact p401_fresh n ((p401_U_mem n _).2 ⟨i, by omega, e⟩)

theorem p401_inj : Function.Injective p401_a := by
  intro i j e
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact p401_ne i j h e
  · exact p401_ne j i h e.symm

theorem p401_reach : ∀ r n : ℕ, p401_R n = r →
    ∃ n', n ≤ n' ∧ p401_R n' = 0 ∧ p401_K n' = p401_K n := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro n hn
    by_cases h : p401_R n = 0
    · exact ⟨n, le_refl _, h, rfl⟩
    · have h1 := (p401_step1 n h).2.2.2
      have h2 := p401_ds_pos _ (p401_step1_spec n h).1
      obtain ⟨n', h3, h4, h5⟩ := ih (p401_R (n + 1)) (by omega) (n + 1) rfl
      exact ⟨n', by omega, h4, by rw [h5, (p401_step1 n h).2.2.1]⟩

theorem p401_prime_at (k : ℕ) : ∃ n, p401_a n = p401_pr k ∧ p401_K n = k := by
  induction k with
  | zero => exact ⟨0, by rw [p401_a_zero, p401_pr_zero], p401_K_zero⟩
  | succ k ih =>
    obtain ⟨n, -, h2⟩ := ih
    obtain ⟨n', -, h4, h5⟩ := p401_reach (p401_R n) n rfl
    refine ⟨n' + 1, ?_, ?_⟩
    · rw [(p401_step0 n' h4).1, h5, h2]
    · rw [(p401_step0 n' h4).2.2.1, h5, h2]

theorem p401_valid : OMA.S_oeis_a340063.Valid p401_a := by
  refine ⟨p401_a_pos, p401_inj, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨k, hk⟩ := p401_pr_surj p hp
    obtain ⟨n, hn, -⟩ := p401_prime_at k
    exact ⟨n, by rw [hn, hk]⟩
  · intro i j hij hi hj
    rw [p401_prime_eq i hi, p401_prime_eq j hj]
    exact p401_pr_lt (p401_K_lt i j hij hj)
  · intro i j hij hi hj hno
    obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - i - 1, by omega⟩
    have h1 := p401_sum i d hno
    have e : i + 1 + d = i + d + 1 := by omega
    have hj' : (p401_a (i + d + 1)).Prime := by
      rw [← e]
      exact hj
    have h0 := (p401_prime_iff (i + d)).1 hj'
    have h2 := p401_T_succ0 (i + d) h0
    have h3 := p401_inv_prime (i + d + 1) hj'
    have h4 := p401_inv_prime i hi
    have e2 : p401_a (i + 1 + d) = p401_a (i + d + 1) := by rw [e]
    omega

/-! ### First terms -/

theorem p401_a_one : p401_a 1 = 1 := by
  have hR : p401_R 0 ≠ 0 := by
    rw [p401_R_zero]
    omega
  have h1 := (p401_step1 0 hR).1
  have h2 := (p401_step1_spec 0 hR).1
  have hds : OMA.S_oeis_a340063.digitSum 1 = 1 := p401_ds_pow 0
  have h3 : p401_pick (p401_U 0) (p401_R 0) ≤ 1 := by
    refine p401_pick_le _ _ 1 (by omega) Nat.not_prime_one ?_ ?_
    · rw [p401_U_zero]
      intro hmem
      have := List.mem_singleton.1 hmem
      omega
    · rw [hds, p401_R_zero]
  have h4 : p401_a (0 + 1) ≤ 1 := by
    rw [h1]
    exact h3
  have h5 : p401_a (0 + 1) = 1 := by omega
  exact h5

theorem p401_a_two : p401_a 2 = 3 := by
  have hR : p401_R 0 ≠ 0 := by
    rw [p401_R_zero]
    omega
  have hds : OMA.S_oeis_a340063.digitSum 1 = 1 := p401_ds_pow 0
  have h1 : p401_R (0 + 1) = 0 := by
    have h2 : p401_a (0 + 1) = 1 := p401_a_one
    rw [(p401_step1 0 hR).2.2.2, h2, hds, p401_R_zero]
  have h3 : p401_K (0 + 1) = 0 := by
    rw [(p401_step1 0 hR).2.2.1, p401_K_zero]
  have h4 := (p401_step0 (0 + 1) h1).1
  rw [h3, p401_pr_one] at h4
  exact h4

/-! ### Minimality -/

theorem p401_least (b : ℕ → ℕ) (hb : OMA.S_oeis_a340063.Valid b) (h0 : b 0 = 2) (i : ℕ)
    (hag : ∀ j < i, p401_a j = b j) : p401_a i ≤ b i := by
  cases i with
  | zero => rw [p401_a_zero, h0]
  | succ n =>
    obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := hb
    obtain ⟨ip, hip, hpp, hKip, hno⟩ := p401_last n
    have star := p401_star n ip hip hpp hKip hno
    have hap : p401_a ip = p401_pr (p401_K n) := by
      rw [p401_prime_eq ip hpp, hKip]
    have hbp : b ip = p401_pr (p401_K n) := by
      rw [← hag ip (by omega)]
      exact hap
    obtain ⟨l, hl⟩ := hb3 (p401_pr (p401_K n + 1)) (p401_pr_prime _)
    have hlt : p401_pr (p401_K n) < p401_pr (p401_K n + 1) := p401_pr_lt (by omega)
    have hblp : (b l).Prime := by
      rw [hl]
      exact p401_pr_prime _
    have hbipp : (b ip).Prime := by
      rw [hbp]
      exact p401_pr_prime _
    have h_ip_l : ip < l := by
      by_contra hc
      by_cases he : l = ip
      · rw [he] at hl
        omega
      · have := hb4 l ip (by omega) hblp hbipp
        omega
    have hmid : ∀ k, ip < k → k < l → ¬ (b k).Prime := by
      intro k hk1 hk2 hk
      have h1 := hb4 ip k hk1 hbipp hk
      have h2 := hb4 k l hk2 hk hblp
      have h3 := p401_pr_next (p401_K n) (b k) hk (by omega)
      omega
    have hsum := hb5 ip l h_ip_l hbipp hblp hmid
    rw [hl, hbp] at hsum
    have hl_gt : n < l := by
      by_contra hc
      apply hno l h_ip_l (by omega)
      rw [hag l (by omega)]
      exact hblp
    have hcongr : ∑ k ∈ Finset.Ioo ip (n + 1), OMA.S_oeis_a340063.digitSum (p401_a k) =
        ∑ k ∈ Finset.Ioo ip (n + 1), OMA.S_oeis_a340063.digitSum (b k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_Ioo.1 hk
      rw [hag k (by omega)]
    by_cases hgt : n + 1 < l
    · have hnm : n + 1 ∉ Finset.Ioo ip (n + 1) := by
        simp only [Finset.mem_Ioo]
        omega
      have hsub : ∑ k ∈ Finset.Ioo ip (n + 1), OMA.S_oeis_a340063.digitSum (b k) +
          OMA.S_oeis_a340063.digitSum (b (n + 1)) ≤
          ∑ k ∈ Finset.Ioo ip l, OMA.S_oeis_a340063.digitSum (b k) := by
        have hins := Finset.sum_insert (f := fun k => OMA.S_oeis_a340063.digitSum (b k)) hnm
        have hss : insert (n + 1) (Finset.Ioo ip (n + 1)) ⊆ Finset.Ioo ip l := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_Ioo] at hk ⊢
          omega
        have hle := Finset.sum_le_sum_of_subset
          (f := fun k => OMA.S_oeis_a340063.digitSum (b k)) hss
        beta_reduce at hins hle
        omega
      have hds : OMA.S_oeis_a340063.digitSum (b (n + 1)) ≤ p401_R n := by omega
      have hpos := p401_ds_pos (b (n + 1)) (hb1 _)
      have hR : p401_R n ≠ 0 := by omega
      rw [(p401_step1 n hR).1]
      refine p401_pick_le _ _ _ (hb1 _) (hmid (n + 1) (by omega) hgt) ?_ hds
      intro hmem
      obtain ⟨j, hj, e⟩ := (p401_U_mem n _).1 hmem
      rw [hag j (by omega)] at e
      have := hb2 e
      omega
    · have hln : l = n + 1 := by omega
      rw [hln] at hsum hl
      have hR : p401_R n = 0 := by omega
      rw [(p401_step0 n hR).1, hl]

/-! ### Every positive integer occurs -/

theorem p401_Rgap (g N : ℕ) : ∃ n, N ≤ n ∧ g ≤ p401_R n := by
  obtain ⟨k, hk1, hk2⟩ := p401_gap g N
  obtain ⟨n, hn1, hn2⟩ := p401_prime_at k
  have hp : (p401_a n).Prime := by
    rw [hn1]
    exact p401_pr_prime k
  have h1 := p401_R_prime n hp
  rw [hn2] at h1
  have h2 := p401_K_le n
  exact ⟨n, by omega, by omega⟩

theorem p401_bound (M : ℕ) (h : ∀ m', m' < M → 0 < m' → ¬ m'.Prime → ∃ j, p401_a j = m') :
    ∃ N, ∀ m', m' < M → 0 < m' → ¬ m'.Prime → ∃ j, j ≤ N ∧ p401_a j = m' := by
  induction M with
  | zero => exact ⟨0, fun m' hm => by omega⟩
  | succ M ih =>
    obtain ⟨N, hN⟩ := ih (fun m' hm h1 h2 => h m' (by omega) h1 h2)
    by_cases hc : 0 < M ∧ ¬ M.Prime
    · obtain ⟨j, hj⟩ := h M (by omega) hc.1 hc.2
      refine ⟨N + j, fun m' hm h1 h2 => ?_⟩
      by_cases hm' : m' = M
      · exact ⟨j, by omega, by rw [hj, hm']⟩
      · obtain ⟨j', hj1, hj2⟩ := hN m' (by omega) h1 h2
        exact ⟨j', by omega, hj2⟩
    · refine ⟨N, fun m' hm h1 h2 => ?_⟩
      by_cases hm' : m' = M
      · rw [hm'] at h1 h2
        exact absurd ⟨h1, h2⟩ hc
      · exact hN m' (by omega) h1 h2

theorem p401_nonprime : ∀ m : ℕ, 0 < m → ¬ m.Prime → ∃ j, p401_a j = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hnp
    obtain ⟨N, hN⟩ := p401_bound m (fun m' h h1 h2 => ih m' h h1 h2)
    obtain ⟨n, hn, hg⟩ := p401_Rgap (OMA.S_oeis_a340063.digitSum m) N
    by_cases hU : m ∈ p401_U n
    · obtain ⟨j, -, e⟩ := (p401_U_mem n m).1 hU
      exact ⟨j, e⟩
    · have hpos := p401_ds_pos m hm
      have hR : p401_R n ≠ 0 := by omega
      have h1 := (p401_step1 n hR).1
      have h2 : p401_a (n + 1) ≤ m := by
        rw [h1]
        exact p401_pick_le _ _ m hm hnp hU hg
      obtain ⟨h3, h4, h5, -⟩ := p401_step1_spec n hR
      by_cases hlt : p401_a (n + 1) < m
      · obtain ⟨j, hj1, hj2⟩ := hN _ hlt h3 h4
        exact absurd ((p401_U_mem n _).2 ⟨j, by omega, hj2⟩) h5
      · exact ⟨n + 1, by omega⟩

theorem p401_range : Set.range p401_a = Set.Ici 1 := by
  ext m
  constructor
  · rintro ⟨j, rfl⟩
    exact p401_a_pos j
  · intro hm
    have hm' : 0 < m := hm
    by_cases hp : m.Prime
    · obtain ⟨k, hk⟩ := p401_pr_surj m hp
      obtain ⟨n, hn, -⟩ := p401_prime_at k
      exact ⟨n, by rw [hn, hk]⟩
    · obtain ⟨j, hj⟩ := p401_nonprime m hm' hp
      exact ⟨j, hj⟩

end OeisA340063Corrected

open OMA.S_oeis_a340063 OeisA340063Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a340063.main := by
  exact ⟨p401_a, ⟨p401_valid, p401_a_zero, p401_a_one, p401_a_two,
    fun b hb h0 i hag => p401_least b hb h0 i hag⟩, p401_inj, p401_range⟩
