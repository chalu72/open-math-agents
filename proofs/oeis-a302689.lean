import OMAStatements.S_oeis_a302689

import Mathlib

/-!
# OEIS A302689: Weisstein's formula with the index corrected

The two-column arrays are counted through a bijection with sequences of bit pairs with nondecreasing sums.
-/

namespace A302689Corrected
open OMA.S_oeis_a302689

def sm (v : Fin 2 × Fin 2) : ℕ := v.1.val + v.2.val

def NN (n t : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Fin 2 × Fin 2 =>
    (∀ i j : Fin n, i ≤ j → sm (w i) ≤ sm (w j)) ∧ ∀ i : Fin n, t ≤ sm (w i))).card

theorem cons_iff (n t : ℕ) (v : Fin 2 × Fin 2) (w : Fin n → Fin 2 × Fin 2) :
    ((∀ i j : Fin (n + 1), i ≤ j → sm ((Fin.cons v w : Fin (n + 1) → Fin 2 × Fin 2) i) ≤
        sm ((Fin.cons v w : Fin (n + 1) → Fin 2 × Fin 2) j)) ∧
      ∀ i : Fin (n + 1), t ≤ sm ((Fin.cons v w : Fin (n + 1) → Fin 2 × Fin 2) i)) ↔
    (t ≤ sm v ∧ ((∀ i j : Fin n, i ≤ j → sm (w i) ≤ sm (w j)) ∧ ∀ i : Fin n, sm v ≤ sm (w i))) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa using h2 0
    · intro i j hij
      simpa using h1 i.succ j.succ (Fin.succ_le_succ_iff.mpr hij)
    · intro i
      simpa using h1 0 i.succ (Fin.zero_le _)
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro i j
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => intro _; exact le_rfl
        | succ j' => intro _; simpa using h2 j'
      | succ i' =>
        cases j using Fin.cases with
        | zero => intro h; exact absurd h (not_le.mpr (Fin.succ_pos i'))
        | succ j' => intro h; simpa using h1 i' j' (Fin.succ_le_succ_iff.mp h)
    · intro i
      cases i using Fin.cases with
      | zero => simpa using h0
      | succ i' => simpa using le_trans h0 (h2 i')

theorem fib (n t : ℕ) (v : Fin 2 × Fin 2) :
    (Finset.univ.filter (fun w : Fin n → Fin 2 × Fin 2 =>
      (∀ i j : Fin (n + 1), i ≤ j → sm ((Fin.cons v w : Fin (n + 1) → Fin 2 × Fin 2) i) ≤
        sm ((Fin.cons v w : Fin (n + 1) → Fin 2 × Fin 2) j)) ∧
      ∀ i : Fin (n + 1), t ≤ sm ((Fin.cons v w : Fin (n + 1) → Fin 2 × Fin 2) i))).card =
    if t ≤ sm v then NN n (sm v) else 0 := by
  by_cases h : t ≤ sm v
  · rw [if_pos h]
    unfold NN
    refine congrArg Finset.card (Finset.filter_congr (fun w _ => ?_))
    exact (cons_iff n t v w).trans ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
  · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ hw
    exact h ((cons_iff n t v w).mp hw).1

theorem NN_succ (n t : ℕ) :
    NN (n + 1) t = ∑ v : Fin 2 × Fin 2, if t ≤ sm v then NN n (sm v) else 0 := by
  have h : NN (n + 1) t = ∑ v : Fin 2 × Fin 2,
      (Finset.univ.filter (fun w : Fin n → Fin 2 × Fin 2 =>
        (∀ i j : Fin (n + 1), i ≤ j → sm ((Fin.cons v w : Fin (n + 1) → Fin 2 × Fin 2) i) ≤
          sm ((Fin.cons v w : Fin (n + 1) → Fin 2 × Fin 2) j)) ∧
        ∀ i : Fin (n + 1), t ≤ sm ((Fin.cons v w : Fin (n + 1) → Fin 2 × Fin 2) i))).card := by
    unfold NN
    rw [Finset.card_filter, ← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 2 × Fin 2)).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl (fun w _ => if_congr Iff.rfl rfl rfl)
  rw [h]
  exact Finset.sum_congr rfl (fun v _ => fib n t v)

theorem NN_zero (t : ℕ) : NN 0 t = 1 := by
  unfold NN
  rw [Finset.filter_true_of_mem (fun w _ => ⟨fun i => i.elim0, fun i => i.elim0⟩)]
  simp

theorem NN_exp (n t : ℕ) : NN (n + 1) t =
    ((if t ≤ 0 then NN n 0 else 0) + (if t ≤ 1 then NN n 1 else 0)) +
      ((if t ≤ 1 then NN n 1 else 0) + (if t ≤ 2 then NN n 2 else 0)) := by
  rw [NN_succ, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

theorem NN_two : ∀ n : ℕ, NN n 2 = 1 := by
  intro n
  induction n with
  | zero => exact NN_zero 2
  | succ n ih => rw [NN_exp]; simp [ih]

theorem NN_one : ∀ n : ℕ, NN n 1 + 1 = 2 ^ (n + 1) := by
  intro n
  induction n with
  | zero => rw [NN_zero]; norm_num
  | succ n ih =>
    have h := NN_exp n 1
    simp at h
    have h2 := NN_two n
    have e : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
    omega

theorem NN_0 : ∀ n : ℕ, NN n 0 + n + 3 = 2 ^ (n + 2) := by
  intro n
  induction n with
  | zero => rw [NN_zero]; norm_num
  | succ n ih =>
    have h := NN_exp n 0
    simp at h
    have h1 := NN_one n
    have h2 := NN_two n
    have e1 : 2 ^ (n + 1 + 2) = 2 * 2 ^ (n + 2) := by ring
    have e2 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
    omega

def Phi (n : ℕ) (x : Fin (n + 1) → Fin (1 + 1) → Fin 2) :
    (Fin 2 × Fin 2) × (Fin n → Fin 2 × Fin 2) :=
  ((x 0 1, x (Fin.last n) 0), fun i => (x i.castSucc 0, x i.succ 1))

theorem Phi_inj (n : ℕ) : Function.Injective (Phi n) := by
  intro x y h
  have h1 : x 0 1 = y 0 1 := congrArg (fun p => p.1.1) h
  have h2 : x (Fin.last n) 0 = y (Fin.last n) 0 := congrArg (fun p => p.1.2) h
  have h3 : ∀ i : Fin n, x i.castSucc 0 = y i.castSucc 0 := fun i => congrArg (fun p => (p.2 i).1) h
  have h4 : ∀ i : Fin n, x i.succ 1 = y i.succ 1 := fun i => congrArg (fun p => (p.2 i).2) h
  funext i
  have H : ∀ j : Fin 2, x i j = y i j := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · induction i using Fin.lastCases with
      | last => exact h2
      | cast i => exact h3 i
    · induction i using Fin.cases with
      | zero => exact h1
      | succ i => exact h4 i
  exact funext H

theorem Phi_bij (n : ℕ) : Function.Bijective (Phi n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨Phi_inj n, ?_⟩
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  ring

theorem entry_eq {n m : ℕ} (x : Fin (n + 1) → Fin (m + 1) → Fin 2) (i j : ℕ)
    (hi : i < n + 1) (hj : j < m + 1) : entry x i j = ((x ⟨i, hi⟩ ⟨j, hj⟩ : ℕ) : ℤ) := by
  unfold entry
  rw [dif_pos ⟨hi, hj⟩]

theorem Good_iff (k : ℕ) (x : Fin (k + 1 + 1) → Fin (1 + 1) → Fin 2) :
    Good x ↔ ∀ i : Fin k, sm (x i.castSucc.castSucc 0, x i.castSucc.succ 1) ≤
      sm (x i.succ.castSucc 0, x i.succ.succ 1) := by
  have e1 : ∀ i : Fin k, entry x i.val 0 = ((x i.castSucc.castSucc 0 : ℕ) : ℤ) := by
    intro i
    rw [entry_eq x i.val 0 (by have := i.isLt; omega) (by omega)]
    rfl
  have e2 : ∀ i : Fin k, entry x (i.val + 1) (0 + 1) = ((x i.castSucc.succ 1 : ℕ) : ℤ) := by
    intro i
    rw [entry_eq x (i.val + 1) (0 + 1) (by have := i.isLt; omega) (by omega)]
    rfl
  have e3 : ∀ i : Fin k, entry x (i.val + 1) 0 = ((x i.succ.castSucc 0 : ℕ) : ℤ) := by
    intro i
    rw [entry_eq x (i.val + 1) 0 (by have := i.isLt; omega) (by omega)]
    rfl
  have e4 : ∀ i : Fin k, entry x (i.val + 2) (0 + 1) = ((x i.succ.succ 1 : ℕ) : ℤ) := by
    intro i
    rw [entry_eq x (i.val + 2) (0 + 1) (by have := i.isLt; omega) (by omega)]
    rfl
  constructor
  · intro h i
    have h' := h.2 i.val (Finset.mem_range.mpr (by have := i.isLt; omega)) 0
      (Finset.mem_range.mpr (by omega))
    rw [e1 i, e2 i, e3 i, e4 i] at h'
    simp only [sm]
    exact_mod_cast h'
  · intro h
    refine ⟨?_, ?_⟩
    · intro i _ j hj
      simp at hj
    · intro i hi j hj
      have hi' : i < k := by simpa using hi
      have hj' : j = 0 := by simpa using hj
      subst hj'
      have h' := h ⟨i, hi'⟩
      simp only [sm] at h'
      have a1 : entry x i 0 = _ := e1 ⟨i, hi'⟩
      have a2 : entry x (i + 1) (0 + 1) = _ := e2 ⟨i, hi'⟩
      have a3 : entry x (i + 1) 0 = _ := e3 ⟨i, hi'⟩
      have a4 : entry x (i + 2) (0 + 1) = _ := e4 ⟨i, hi'⟩
      rw [a1, a2, a3, a4]
      exact_mod_cast h'

theorem good_mono (k : ℕ) (x : Fin (k + 1 + 1) → Fin (1 + 1) → Fin 2) :
    Good x ↔ ∀ i j : Fin (k + 1), i ≤ j → sm ((Phi (k + 1) x).2 i) ≤ sm ((Phi (k + 1) x).2 j) :=
  (Good_iff k x).trans
    (Fin.monotone_iff_le_succ (f := fun i : Fin (k + 1) => sm ((Phi (k + 1) x).2 i))).symm

theorem hardin_eq (k : ℕ) : hardin (k + 1) 1 = 4 * NN (k + 1) 0 := by
  have step1 : hardin (k + 1) 1 =
      (Finset.univ.filter (fun p : (Fin 2 × Fin 2) × (Fin (k + 1) → Fin 2 × Fin 2) =>
        ∀ i j : Fin (k + 1), i ≤ j → sm (p.2 i) ≤ sm (p.2 j))).card := by
    unfold hardin
    refine Finset.card_bij (fun x _ => Phi (k + 1) x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (good_mono k x).mp hx
    · intro x _ y _ h
      exact Phi_inj (k + 1) h
    · intro p hp
      obtain ⟨x, rfl⟩ := (Phi_bij (k + 1)).2 p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨x, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (good_mono k x).mpr hp
  have inner : ∀ b : Fin 2 × Fin 2, (∑ w : Fin (k + 1) → Fin 2 × Fin 2,
      if (∀ i j : Fin (k + 1), i ≤ j → sm (w i) ≤ sm (w j)) then 1 else 0) = NN (k + 1) 0 := by
    intro b
    unfold NN
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    simp
  rw [step1, Finset.card_filter, Fintype.sum_prod_type]
  exact (Finset.sum_congr rfl (fun b _ => inner b)).trans (by simp)

end A302689Corrected

open OMA.S_oeis_a302689 A302689Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a302689.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  have e : k + 5 - 4 = k + 1 := by omega
  rw [e]
  unfold A258547 a
  rw [hardin_eq]
  have h := NN_0 (k + 1)
  have h' : ((NN (k + 1) 0 : ℕ) : ℤ) + ((k : ℤ) + 1) + 3 = 2 ^ (k + 1 + 2) := by exact_mod_cast h
  push_cast
  linear_combination (-4 : ℤ) * h'

