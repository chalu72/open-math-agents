import OMAStatements.S_oeis_a224342

import Mathlib

/-!
# OEIS A224342: a mutually counting pair extending the tables, with the 16th term of A224342 corrected to 5603

The pair is built by a simultaneous recursion on the sets of values produced so far, seeded with a = 1, 2, 4 and
b = 1, 2, 3. Both sequences grow at least like j + 2, so membership of a number m in the range of a sequence is decided
by the terms produced before step m; this gives both transform identities, and the tables follow by computation.
-/

namespace A224342Corrected
open OMA.S_oeis_a224342 Filter Topology

theorem a224342_c0 (S : Set ℕ) : count S 0 = 1 := by
  rw [count]

theorem a224342_congr (S T : Set ℕ) : ∀ n : ℕ,
    (∀ m, 1 ≤ m → m ≤ n → (m ∈ S ↔ m ∈ T)) → count S n = count T n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    cases n with
    | zero => rw [a224342_c0, a224342_c0]
    | succ n =>
      rw [count.eq_2 S n, count.eq_2 T n]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (i.val + 1 ∈ S ↔ i.val + 1 ∈ T) := h _ (by omega) (by omega)
      have h2 : count S (n - i.val) = count T (n - i.val) :=
        ih _ (by omega) fun m hm1 hm2 => h m hm1 (by omega)
      by_cases hS : i.val + 1 ∈ S
      · rw [if_pos hS, if_pos (h1.mp hS), h2]
      · rw [if_neg hS, if_neg (fun hT => hS (h1.mpr hT))]

theorem a224342_step (S : Set ℕ) (f : ℕ → ℕ) (n : ℕ)
    (h1 : ∀ m, m ∈ S → f m = 1) (h0 : ∀ m, m ∉ S → f m = 0) :
    count S (n + 1) = ∑ i ∈ Finset.range (n + 1), f (i + 1) * count S (n - i) := by
  rw [count.eq_2 S n, ← Fin.sum_univ_eq_sum_range (fun i => f (i + 1) * count S (n - i)) (n + 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  show _ = f (i.val + 1) * count S (n - i.val)
  by_cases h : i.val + 1 ∈ S
  · rw [if_pos h, h1 _ h, one_mul]
  · rw [if_neg h, h0 _ h, zero_mul]

noncomputable def a224342_ind (S : Set ℕ) (m : ℕ) : ℕ :=
  @ite ℕ (m ∈ S) (Classical.propDecidable _) 1 0

theorem a224342_ind_pos (S : Set ℕ) (m : ℕ) (h : m ∈ S) : a224342_ind S m = 1 := if_pos h

theorem a224342_ind_neg (S : Set ℕ) (m : ℕ) (h : m ∉ S) : a224342_ind S m = 0 := if_neg h

theorem a224342_stepI (S : Set ℕ) (n : ℕ) : count S (n + 1) =
    ∑ i ∈ Finset.range (n + 1), a224342_ind S (i + 1) * count S (n - i) :=
  a224342_step S _ n (a224342_ind_pos S) (a224342_ind_neg S)

theorem a224342_c1 (S : Set ℕ) (h1 : 1 ∈ S) : count S 1 = 1 := by
  have i1 := a224342_ind_pos S 1 h1
  rw [a224342_stepI S 0]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, i1, a224342_c0]

theorem a224342_c2 (S : Set ℕ) (h1 : 1 ∈ S) (h2 : 2 ∈ S) : count S 2 = 2 := by
  have i1 := a224342_ind_pos S 1 h1
  have i2 := a224342_ind_pos S 2 h2
  rw [a224342_stepI S 1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, i1, i2, a224342_c0, a224342_c1 S h1]

theorem a224342_c3in (S : Set ℕ) (h1 : 1 ∈ S) (h2 : 2 ∈ S) (h3 : 3 ∈ S) : count S 3 = 4 := by
  have i1 := a224342_ind_pos S 1 h1
  have i2 := a224342_ind_pos S 2 h2
  have i3 := a224342_ind_pos S 3 h3
  rw [a224342_stepI S 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, i1, i2, i3, a224342_c0, a224342_c1 S h1, a224342_c2 S h1 h2]

theorem a224342_c3out (S : Set ℕ) (h1 : 1 ∈ S) (h2 : 2 ∈ S) (h3 : 3 ∉ S) : count S 3 = 3 := by
  have i1 := a224342_ind_pos S 1 h1
  have i2 := a224342_ind_pos S 2 h2
  have i3 := a224342_ind_neg S 3 h3
  rw [a224342_stepI S 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, i1, i2, i3, a224342_c0, a224342_c1 S h1, a224342_c2 S h1 h2]

theorem a224342_fib (S : Set ℕ) (h1 : 1 ∈ S) (h2 : 2 ∈ S) (n : ℕ) :
    count S (n + 1) + count S n ≤ count S (n + 2) := by
  rw [count.eq_2 S (n + 1), Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [↓reduceIte, Fin.val_zero, Fin.val_succ, zero_add, Nat.sub_zero, h1, h2,
    Nat.reduceAdd, Nat.add_sub_cancel]
  omega

theorem a224342_lb (S : Set ℕ) (h1 : 1 ∈ S) (h2 : 2 ∈ S) (n : ℕ) :
    3 ≤ count S (n + 3) ∧ n + 5 ≤ count S (n + 4) := by
  induction n with
  | zero =>
    have c0 := a224342_c0 S
    have c1 := a224342_c1 S h1
    have f0 : count S 1 + count S 0 ≤ count S 2 := a224342_fib S h1 h2 0
    have f1 : count S 2 + count S 1 ≤ count S 3 := a224342_fib S h1 h2 1
    have f2 : count S 3 + count S 2 ≤ count S 4 := a224342_fib S h1 h2 2
    constructor
    · show 3 ≤ count S 3
      omega
    · show 5 ≤ count S 4
      omega
  | succ n ih =>
    have f : count S (n + 4) + count S (n + 3) ≤ count S (n + 5) := a224342_fib S h1 h2 (n + 3)
    constructor
    · show 3 ≤ count S (n + 4)
      omega
    · show n + 1 + 5 ≤ count S (n + 5)
      omega

noncomputable def a224342_st : ℕ → Set ℕ × Set ℕ
  | 0 => ({1, 2, 4}, {1, 2, 3})
  | k + 1 => (insert (count (a224342_st k).2 (k + 4)) (a224342_st k).1,
      insert (count (a224342_st k).1 (k + 4)) (a224342_st k).2)

noncomputable def a224342_a : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | k + 3 => count (a224342_st k).2 (k + 4)

noncomputable def a224342_b : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | k + 3 => count (a224342_st k).1 (k + 4)

theorem a224342_a0 : a224342_a 0 = 1 := rfl

theorem a224342_a1 : a224342_a 1 = 2 := rfl

theorem a224342_a2 : a224342_a 2 = 4 := rfl

theorem a224342_b0 : a224342_b 0 = 1 := rfl

theorem a224342_b1 : a224342_b 1 = 2 := rfl

theorem a224342_b2 : a224342_b 2 = 3 := rfl

theorem a224342_seed (k : ℕ) : (1 ∈ (a224342_st k).1 ∧ 2 ∈ (a224342_st k).1) ∧
    (1 ∈ (a224342_st k).2 ∧ 2 ∈ (a224342_st k).2) := by
  induction k with
  | zero => exact ⟨⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  | succ k ih =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ih
    exact ⟨⟨Set.mem_insert_of_mem _ h1, Set.mem_insert_of_mem _ h2⟩,
      Set.mem_insert_of_mem _ h3, Set.mem_insert_of_mem _ h4⟩

theorem a224342_a_lb (k : ℕ) : k + 5 ≤ a224342_a (k + 3) :=
  (a224342_lb _ (a224342_seed k).2.1 (a224342_seed k).2.2 k).2

theorem a224342_b_lb (k : ℕ) : k + 5 ≤ a224342_b (k + 3) :=
  (a224342_lb _ (a224342_seed k).1.1 (a224342_seed k).1.2 k).2

theorem a224342_mem_a (k x : ℕ) :
    x ∈ (a224342_st k).1 ↔ ∃ i, i < k + 3 ∧ a224342_a i = x := by
  induction k with
  | zero =>
    constructor
    · intro h
      simp only [a224342_st, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h | h
      · exact ⟨0, by omega, h.symm⟩
      · exact ⟨1, by omega, h.symm⟩
      · exact ⟨2, by omega, h.symm⟩
    · rintro ⟨i, hi, rfl⟩
      interval_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  | succ k ih =>
    rw [show (a224342_st (k + 1)).1 = insert (a224342_a (k + 3)) (a224342_st k).1 from rfl,
      Set.mem_insert_iff, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨k + 3, by omega, h.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases hik : i = k + 3
      · left
        rw [← h, hik]
      · right
        exact ⟨i, by omega, h⟩

theorem a224342_range_a (k m : ℕ) (hm : m ≤ k + 4) :
    m ∈ Set.range a224342_a ↔ m ∈ (a224342_st k).1 := by
  rw [a224342_mem_a]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i < k + 3
    · exact ⟨i, hi, rfl⟩
    · exfalso
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
      have := a224342_a_lb j
      omega
  · rintro ⟨i, _, h⟩
    exact ⟨i, h⟩

theorem a224342_mem_b (k x : ℕ) :
    x ∈ (a224342_st k).2 ↔ ∃ i, i < k + 3 ∧ a224342_b i = x := by
  induction k with
  | zero =>
    constructor
    · intro h
      simp only [a224342_st, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h | h
      · exact ⟨0, by omega, h.symm⟩
      · exact ⟨1, by omega, h.symm⟩
      · exact ⟨2, by omega, h.symm⟩
    · rintro ⟨i, hi, rfl⟩
      interval_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  | succ k ih =>
    rw [show (a224342_st (k + 1)).2 = insert (a224342_b (k + 3)) (a224342_st k).2 from rfl,
      Set.mem_insert_iff, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨k + 3, by omega, h.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases hik : i = k + 3
      · left
        rw [← h, hik]
      · right
        exact ⟨i, by omega, h⟩

theorem a224342_range_b (k m : ℕ) (hm : m ≤ k + 4) :
    m ∈ Set.range a224342_b ↔ m ∈ (a224342_st k).2 := by
  rw [a224342_mem_b]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i < k + 3
    · exact ⟨i, hi, rfl⟩
    · exfalso
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
      have := a224342_b_lb j
      omega
  · rintro ⟨i, _, h⟩
    exact ⟨i, h⟩

theorem a224342_not3 : 3 ∉ Set.range a224342_a := by
  rintro ⟨i, hi⟩
  by_cases h : i < 3
  · interval_cases i
    · rw [a224342_a0] at hi
      omega
    · rw [a224342_a1] at hi
      omega
    · rw [a224342_a2] at hi
      omega
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
    have := a224342_a_lb j
    omega

theorem a224342_mainA (j : ℕ) : count (Set.range a224342_b) (j + 1) = a224342_a j := by
  rcases j with _ | _ | _ | k
  · exact a224342_c1 _ ⟨0, rfl⟩
  · exact a224342_c2 _ ⟨0, rfl⟩ ⟨1, rfl⟩
  · exact a224342_c3in _ ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩
  · show count (Set.range a224342_b) (k + 4) = count (a224342_st k).2 (k + 4)
    exact a224342_congr _ _ (k + 4) fun m _ hm => a224342_range_b k m hm

theorem a224342_mainB (j : ℕ) : count (Set.range a224342_a) (j + 1) = a224342_b j := by
  rcases j with _ | _ | _ | k
  · exact a224342_c1 _ ⟨0, rfl⟩
  · exact a224342_c2 _ ⟨0, rfl⟩ ⟨1, rfl⟩
  · exact a224342_c3out _ ⟨0, rfl⟩ ⟨1, rfl⟩ a224342_not3
  · show count (Set.range a224342_a) (k + 4) = count (a224342_st k).1 (k + 4)
    exact a224342_congr _ _ (k + 4) fun m _ hm => a224342_range_a k m hm

theorem a224342_pre (f : ℕ → ℕ) (N M m : ℕ) (hbig : ∀ i, N ≤ i → M < f i) (hm : m ≤ M) :
    m ∈ Set.range f ↔ ∃ i, i < N ∧ f i = m := by
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i < N
    · exact ⟨i, hi, rfl⟩
    · have := hbig i (by omega)
      omega
  · rintro ⟨i, _, h⟩
    exact ⟨i, h⟩

def a224342_TA : Set ℕ := {1, 2, 4, 7, 13}

theorem a224342_memTA (m : ℕ) : m ∈ a224342_TA ↔ m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 7 ∨ m = 13 := by
  simp only [a224342_TA, Set.mem_insert_iff, Set.mem_singleton_iff]

def a224342_fA (m : ℕ) : ℕ := if m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 7 ∨ m = 13 then 1 else 0

theorem a224342_stepA (n : ℕ) : count a224342_TA (n + 1) =
    ∑ i ∈ Finset.range (n + 1), a224342_fA (i + 1) * count a224342_TA (n - i) :=
  a224342_step _ _ n (fun m hm => if_pos ((a224342_memTA m).mp hm))
    (fun m hm => if_neg (fun h => hm ((a224342_memTA m).mpr h)))

theorem a224342_fA_1 : a224342_fA 1 = 1 := rfl

theorem a224342_fA_2 : a224342_fA 2 = 1 := rfl

theorem a224342_fA_3 : a224342_fA 3 = 0 := rfl

theorem a224342_fA_4 : a224342_fA 4 = 1 := rfl

theorem a224342_fA_5 : a224342_fA 5 = 0 := rfl

theorem a224342_fA_6 : a224342_fA 6 = 0 := rfl

theorem a224342_fA_7 : a224342_fA 7 = 1 := rfl

theorem a224342_fA_8 : a224342_fA 8 = 0 := rfl

theorem a224342_fA_9 : a224342_fA 9 = 0 := rfl

theorem a224342_fA_10 : a224342_fA 10 = 0 := rfl

theorem a224342_fA_11 : a224342_fA 11 = 0 := rfl

theorem a224342_fA_12 : a224342_fA 12 = 0 := rfl

theorem a224342_fA_13 : a224342_fA 13 = 1 := rfl

theorem a224342_fA_14 : a224342_fA 14 = 0 := rfl

theorem a224342_fA_15 : a224342_fA 15 = 0 := rfl

theorem a224342_fA_16 : a224342_fA 16 = 0 := rfl

theorem a224342_A0 : count a224342_TA 0 = 1 := a224342_c0 _

theorem a224342_A1 : count a224342_TA 1 = 1 := by
  rw [a224342_stepA 0]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul,
    a224342_fA_1, a224342_A0]

theorem a224342_A2 : count a224342_TA 2 = 2 := by
  rw [a224342_stepA 1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul,
    a224342_fA_1, a224342_fA_2, a224342_A0, a224342_A1]

theorem a224342_A3 : count a224342_TA 3 = 3 := by
  rw [a224342_stepA 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul,
    a224342_fA_1, a224342_fA_2, a224342_fA_3, a224342_A0, a224342_A1, a224342_A2]

theorem a224342_A4 : count a224342_TA 4 = 6 := by
  rw [a224342_stepA 3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul,
    a224342_fA_1, a224342_fA_2, a224342_fA_3, a224342_fA_4, a224342_A0, a224342_A1, a224342_A2,
    a224342_A3]

theorem a224342_A5 : count a224342_TA 5 = 10 := by
  rw [a224342_stepA 4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul,
    a224342_fA_1, a224342_fA_2, a224342_fA_3, a224342_fA_4, a224342_fA_5, a224342_A0, a224342_A1,
    a224342_A2, a224342_A3, a224342_A4]

theorem a224342_A6 : count a224342_TA 6 = 18 := by
  rw [a224342_stepA 5]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul,
    a224342_fA_1, a224342_fA_2, a224342_fA_3, a224342_fA_4, a224342_fA_5, a224342_fA_6,
    a224342_A0, a224342_A1, a224342_A2, a224342_A3, a224342_A4, a224342_A5]

theorem a224342_A7 : count a224342_TA 7 = 32 := by
  rw [a224342_stepA 6]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul,
    a224342_fA_1, a224342_fA_2, a224342_fA_3, a224342_fA_4, a224342_fA_5, a224342_fA_6,
    a224342_fA_7, a224342_A0, a224342_A1, a224342_A2, a224342_A3, a224342_A4, a224342_A5,
    a224342_A6]

theorem a224342_A8 : count a224342_TA 8 = 57 := by
  rw [a224342_stepA 7]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul,
    a224342_fA_1, a224342_fA_2, a224342_fA_3, a224342_fA_4, a224342_fA_5, a224342_fA_6,
    a224342_fA_7, a224342_fA_8, a224342_A0, a224342_A1, a224342_A2, a224342_A3, a224342_A4,
    a224342_A5, a224342_A6, a224342_A7]

theorem a224342_A9 : count a224342_TA 9 = 101 := by
  rw [a224342_stepA 8]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul,
    a224342_fA_1, a224342_fA_2, a224342_fA_3, a224342_fA_4, a224342_fA_5, a224342_fA_6,
    a224342_fA_7, a224342_fA_8, a224342_fA_9, a224342_A0, a224342_A1, a224342_A2, a224342_A3,
    a224342_A4, a224342_A5, a224342_A6, a224342_A7, a224342_A8]

theorem a224342_A10 : count a224342_TA 10 = 179 := by
  rw [a224342_stepA 9]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul,
    a224342_fA_1, a224342_fA_2, a224342_fA_3, a224342_fA_4, a224342_fA_5, a224342_fA_6,
    a224342_fA_7, a224342_fA_8, a224342_fA_9, a224342_fA_10, a224342_A0, a224342_A1, a224342_A2,
    a224342_A3, a224342_A4, a224342_A5, a224342_A6, a224342_A7, a224342_A8, a224342_A9]

theorem a224342_A11 : count a224342_TA 11 = 318 := by
  rw [a224342_stepA 10]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul,
    a224342_fA_1, a224342_fA_2, a224342_fA_3, a224342_fA_4, a224342_fA_5, a224342_fA_6,
    a224342_fA_7, a224342_fA_8, a224342_fA_9, a224342_fA_10, a224342_fA_11, a224342_A0,
    a224342_A1, a224342_A2, a224342_A3, a224342_A4, a224342_A5, a224342_A6, a224342_A7,
    a224342_A8, a224342_A9, a224342_A10]

theorem a224342_A12 : count a224342_TA 12 = 564 := by
  rw [a224342_stepA 11]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul,
    a224342_fA_1, a224342_fA_2, a224342_fA_3, a224342_fA_4, a224342_fA_5, a224342_fA_6,
    a224342_fA_7, a224342_fA_8, a224342_fA_9, a224342_fA_10, a224342_fA_11, a224342_fA_12,
    a224342_A0, a224342_A1, a224342_A2, a224342_A3, a224342_A4, a224342_A5, a224342_A6,
    a224342_A7, a224342_A8, a224342_A9, a224342_A10, a224342_A11]

theorem a224342_A13 : count a224342_TA 13 = 1002 := by
  rw [a224342_stepA 12]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul,
    a224342_fA_1, a224342_fA_2, a224342_fA_3, a224342_fA_4, a224342_fA_5, a224342_fA_6,
    a224342_fA_7, a224342_fA_8, a224342_fA_9, a224342_fA_10, a224342_fA_11, a224342_fA_12,
    a224342_fA_13, a224342_A0, a224342_A1, a224342_A2, a224342_A3, a224342_A4, a224342_A5,
    a224342_A6, a224342_A7, a224342_A8, a224342_A9, a224342_A10, a224342_A11, a224342_A12]

theorem a224342_A14 : count a224342_TA 14 = 1778 := by
  rw [a224342_stepA 13]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul,
    a224342_fA_1, a224342_fA_2, a224342_fA_3, a224342_fA_4, a224342_fA_5, a224342_fA_6,
    a224342_fA_7, a224342_fA_8, a224342_fA_9, a224342_fA_10, a224342_fA_11, a224342_fA_12,
    a224342_fA_13, a224342_fA_14, a224342_A0, a224342_A1, a224342_A2, a224342_A3, a224342_A4,
    a224342_A5, a224342_A6, a224342_A7, a224342_A8, a224342_A9, a224342_A10, a224342_A11,
    a224342_A12, a224342_A13]

theorem a224342_A15 : count a224342_TA 15 = 3157 := by
  rw [a224342_stepA 14]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul,
    a224342_fA_1, a224342_fA_2, a224342_fA_3, a224342_fA_4, a224342_fA_5, a224342_fA_6,
    a224342_fA_7, a224342_fA_8, a224342_fA_9, a224342_fA_10, a224342_fA_11, a224342_fA_12,
    a224342_fA_13, a224342_fA_14, a224342_fA_15, a224342_A0, a224342_A1, a224342_A2, a224342_A3,
    a224342_A4, a224342_A5, a224342_A6, a224342_A7, a224342_A8, a224342_A9, a224342_A10,
    a224342_A11, a224342_A12, a224342_A13, a224342_A14]

theorem a224342_A16 : count a224342_TA 16 = 5603 := by
  rw [a224342_stepA 15]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul,
    a224342_fA_1, a224342_fA_2, a224342_fA_3, a224342_fA_4, a224342_fA_5, a224342_fA_6,
    a224342_fA_7, a224342_fA_8, a224342_fA_9, a224342_fA_10, a224342_fA_11, a224342_fA_12,
    a224342_fA_13, a224342_fA_14, a224342_fA_15, a224342_fA_16, a224342_A0, a224342_A1,
    a224342_A2, a224342_A3, a224342_A4, a224342_A5, a224342_A6, a224342_A7, a224342_A8,
    a224342_A9, a224342_A10, a224342_A11, a224342_A12, a224342_A13, a224342_A14, a224342_A15]

def a224342_TB : Set ℕ := {1, 2, 3, 6}

theorem a224342_memTB (m : ℕ) : m ∈ a224342_TB ↔ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 6 := by
  simp only [a224342_TB, Set.mem_insert_iff, Set.mem_singleton_iff]

def a224342_fB (m : ℕ) : ℕ := if m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 6 then 1 else 0

theorem a224342_stepB (n : ℕ) : count a224342_TB (n + 1) =
    ∑ i ∈ Finset.range (n + 1), a224342_fB (i + 1) * count a224342_TB (n - i) :=
  a224342_step _ _ n (fun m hm => if_pos ((a224342_memTB m).mp hm))
    (fun m hm => if_neg (fun h => hm ((a224342_memTB m).mpr h)))

theorem a224342_fB_1 : a224342_fB 1 = 1 := rfl

theorem a224342_fB_2 : a224342_fB 2 = 1 := rfl

theorem a224342_fB_3 : a224342_fB 3 = 1 := rfl

theorem a224342_fB_4 : a224342_fB 4 = 0 := rfl

theorem a224342_fB_5 : a224342_fB 5 = 0 := rfl

theorem a224342_fB_6 : a224342_fB 6 = 1 := rfl

theorem a224342_B0 : count a224342_TB 0 = 1 := a224342_c0 _

theorem a224342_B1 : count a224342_TB 1 = 1 := by
  rw [a224342_stepB 0]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul,
    a224342_fB_1, a224342_B0]

theorem a224342_B2 : count a224342_TB 2 = 2 := by
  rw [a224342_stepB 1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul,
    a224342_fB_1, a224342_fB_2, a224342_B0, a224342_B1]

theorem a224342_B3 : count a224342_TB 3 = 4 := by
  rw [a224342_stepB 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul,
    a224342_fB_1, a224342_fB_2, a224342_fB_3, a224342_B0, a224342_B1, a224342_B2]

theorem a224342_B4 : count a224342_TB 4 = 7 := by
  rw [a224342_stepB 3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul,
    a224342_fB_1, a224342_fB_2, a224342_fB_3, a224342_fB_4, a224342_B0, a224342_B1, a224342_B2,
    a224342_B3]

theorem a224342_B5 : count a224342_TB 5 = 13 := by
  rw [a224342_stepB 4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul,
    a224342_fB_1, a224342_fB_2, a224342_fB_3, a224342_fB_4, a224342_fB_5, a224342_B0, a224342_B1,
    a224342_B2, a224342_B3, a224342_B4]

theorem a224342_B6 : count a224342_TB 6 = 25 := by
  rw [a224342_stepB 5]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul,
    a224342_fB_1, a224342_fB_2, a224342_fB_3, a224342_fB_4, a224342_fB_5, a224342_fB_6,
    a224342_B0, a224342_B1, a224342_B2, a224342_B3, a224342_B4, a224342_B5]

theorem a224342_hA4 (m : ℕ) (hm : m ≤ 4) : m ∈ Set.range a224342_a ↔ m ∈ a224342_TA := by
  have hbig : ∀ i, 3 ≤ i → 4 < a224342_a i := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
    have := a224342_a_lb j
    omega
  rw [a224342_pre a224342_a 3 4 m hbig hm, a224342_memTA]
  constructor
  · rintro ⟨i, hi, rfl⟩
    interval_cases i
    · exact Or.inl a224342_a0
    · exact Or.inr (Or.inl a224342_a1)
    · exact Or.inr (Or.inr (Or.inl a224342_a2))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by omega, a224342_a0⟩
    · exact ⟨1, by omega, a224342_a1⟩
    · exact ⟨2, by omega, a224342_a2⟩
    · omega
    · omega

theorem a224342_hB4 (m : ℕ) (hm : m ≤ 4) : m ∈ Set.range a224342_b ↔ m ∈ a224342_TB := by
  have hbig : ∀ i, 3 ≤ i → 4 < a224342_b i := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
    have := a224342_b_lb j
    omega
  rw [a224342_pre a224342_b 3 4 m hbig hm, a224342_memTB]
  constructor
  · rintro ⟨i, hi, rfl⟩
    interval_cases i
    · exact Or.inl a224342_b0
    · exact Or.inr (Or.inl a224342_b1)
    · exact Or.inr (Or.inr (Or.inl a224342_b2))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by omega, a224342_b0⟩
    · exact ⟨1, by omega, a224342_b1⟩
    · exact ⟨2, by omega, a224342_b2⟩
    · omega

theorem a224342_a3 : a224342_a 3 = 7 := by
  rw [← a224342_mainA 3, a224342_congr _ a224342_TB 4 fun m _ hm => a224342_hB4 m hm]
  exact a224342_B4

theorem a224342_b3 : a224342_b 3 = 6 := by
  rw [← a224342_mainB 3, a224342_congr _ a224342_TA 4 fun m _ hm => a224342_hA4 m hm]
  exact a224342_A4

theorem a224342_hB5 (m : ℕ) (hm : m ≤ 5) : m ∈ Set.range a224342_b ↔ m ∈ a224342_TB := by
  have hbig : ∀ i, 3 ≤ i → 5 < a224342_b i := by
    intro i hi
    by_cases h3 : i = 3
    · rw [h3, a224342_b3]
      omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
      have := a224342_b_lb j
      omega
  rw [a224342_pre a224342_b 3 5 m hbig hm, a224342_memTB]
  constructor
  · rintro ⟨i, hi, rfl⟩
    interval_cases i
    · exact Or.inl a224342_b0
    · exact Or.inr (Or.inl a224342_b1)
    · exact Or.inr (Or.inr (Or.inl a224342_b2))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by omega, a224342_b0⟩
    · exact ⟨1, by omega, a224342_b1⟩
    · exact ⟨2, by omega, a224342_b2⟩
    · omega

theorem a224342_a4 : a224342_a 4 = 13 := by
  rw [← a224342_mainA 4, a224342_congr _ a224342_TB 5 fun m _ hm => a224342_hB5 m hm]
  exact a224342_B5

theorem a224342_fibA (j : ℕ) : a224342_a (j + 1) + a224342_a j ≤ a224342_a (j + 2) := by
  have h : count (Set.range a224342_b) (j + 1 + 1) + count (Set.range a224342_b) (j + 1) ≤
      count (Set.range a224342_b) (j + 2 + 1) := a224342_fib (Set.range a224342_b) ⟨0, rfl⟩ ⟨1, rfl⟩ (j + 1)
  rw [a224342_mainA (j + 1), a224342_mainA j, a224342_mainA (j + 2)] at h
  exact h

theorem a224342_Abig (i : ℕ) : 13 ≤ a224342_a (i + 4) ∧ 17 ≤ a224342_a (i + 5) := by
  induction i with
  | zero =>
    have f : a224342_a 4 + a224342_a 3 ≤ a224342_a 5 := a224342_fibA 3
    have h3 := a224342_a3
    have h4 := a224342_a4
    constructor
    · show 13 ≤ a224342_a 4
      omega
    · show 17 ≤ a224342_a 5
      omega
  | succ i ih =>
    have f : a224342_a (i + 5) + a224342_a (i + 4) ≤ a224342_a (i + 6) := a224342_fibA (i + 4)
    constructor
    · show 13 ≤ a224342_a (i + 5)
      omega
    · show 17 ≤ a224342_a (i + 6)
      omega

theorem a224342_hA16 (m : ℕ) (hm : m ≤ 16) : m ∈ Set.range a224342_a ↔ m ∈ a224342_TA := by
  have hbig : ∀ i, 5 ≤ i → 16 < a224342_a i := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 5 := ⟨i - 5, by omega⟩
    have := (a224342_Abig j).2
    omega
  rw [a224342_pre a224342_a 5 16 m hbig hm, a224342_memTA]
  constructor
  · rintro ⟨i, hi, rfl⟩
    interval_cases i
    · exact Or.inl a224342_a0
    · exact Or.inr (Or.inl a224342_a1)
    · exact Or.inr (Or.inr (Or.inl a224342_a2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl a224342_a3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (a224342_a4))))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by omega, a224342_a0⟩
    · exact ⟨1, by omega, a224342_a1⟩
    · exact ⟨2, by omega, a224342_a2⟩
    · exact ⟨3, by omega, a224342_a3⟩
    · exact ⟨4, by omega, a224342_a4⟩

theorem a224342_tabB (i : Fin 16) : a224342_b i = tableB i := by
  rw [← a224342_mainB i, a224342_congr _ a224342_TA (i + 1) fun m _ hm => a224342_hA16 m (by omega)]
  fin_cases i
  exacts [a224342_A1, a224342_A2, a224342_A3, a224342_A4, a224342_A5, a224342_A6, a224342_A7, a224342_A8,
    a224342_A9, a224342_A10, a224342_A11, a224342_A12, a224342_A13, a224342_A14, a224342_A15, a224342_A16]

theorem a224342_b4 : a224342_b 4 = 10 := by
  rw [← a224342_mainB 4, a224342_congr _ a224342_TA 5 fun m _ hm => a224342_hA16 m (by omega)]
  exact a224342_A5

theorem a224342_hB6 (m : ℕ) (hm : m ≤ 6) : m ∈ Set.range a224342_b ↔ m ∈ a224342_TB := by
  have hbig : ∀ i, 4 ≤ i → 6 < a224342_b i := by
    intro i hi
    by_cases h4 : i = 4
    · rw [h4, a224342_b4]
      omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
      have := a224342_b_lb j
      omega
  rw [a224342_pre a224342_b 4 6 m hbig hm, a224342_memTB]
  constructor
  · rintro ⟨i, hi, rfl⟩
    interval_cases i
    · exact Or.inl a224342_b0
    · exact Or.inr (Or.inl a224342_b1)
    · exact Or.inr (Or.inr (Or.inl a224342_b2))
    · exact Or.inr (Or.inr (Or.inr (a224342_b3)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by omega, a224342_b0⟩
    · exact ⟨1, by omega, a224342_b1⟩
    · exact ⟨2, by omega, a224342_b2⟩
    · exact ⟨3, by omega, a224342_b3⟩

theorem a224342_a5 : a224342_a 5 = 25 := by
  rw [← a224342_mainA 5, a224342_congr _ a224342_TB 6 fun m _ hm => a224342_hB6 m hm]
  exact a224342_B6

theorem a224342_tabA (i : Fin 6) : a224342_a i = tableA i := by
  fin_cases i
  exacts [rfl, rfl, rfl, a224342_a3, a224342_a4, a224342_a5]

end A224342Corrected

open OMA.S_oeis_a224342 A224342Corrected Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a224342.main := by
  unfold reciprocalTables
  exact ⟨a224342_a, a224342_b, a224342_tabA, a224342_tabB,
    funext a224342_mainB, funext a224342_mainA⟩
