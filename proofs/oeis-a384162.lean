import OMAStatements.S_oeis_a384162

import Mathlib

/-!
# OEIS A384162 (marked runs in words): a(n) = n * U_{n-1}((n+1)/2)

`g l b j` is the product of the run lengths of `b :: l` when the run of `b` already has `j`
letters in front (`loop_prod`, `markings_cons`: `markings (a :: as) = g as a 0`). Summing over the
words `w` of length `k` over `q` letters gives `∑ g w b j = α_k + j β_k` for every letter `b`
(`sumG_eq`), with `α_{k+1} = q α_k + β_k`, `β_{k+1} = (q - 1) α_k + β_k`. Hence
`α_{k+2} = (q + 1) α_{k+1} - α_k`, i.e. `α_k = scaledU (q + 1) k` (`alpha_cheb`), and the number
of marked words of length `m + 1` over `m + 1` letters is `(m + 1) α_m` (`marked_eq`).
-/

namespace A384162Corrected
open OMA.S_oeis_a384162

/-- `g l b j`: the product of the run lengths of `b :: l`, when the run that contains `b` already
has `j` further letters in front of `b`. -/
def g : List ℕ → ℕ → ℕ → ℕ
  | [], _, j => j + 1
  | a :: as, b, j => if b = a then g as a (j + 1) else (j + 1) * g as a 0

lemma loop_prod (l : List ℕ) : ∀ (b : ℕ) (r : List ℕ) (acc : List (List ℕ)),
    ((List.splitBy.loop (· == ·) l b r acc).map List.length).prod =
      (acc.map List.length).prod * g l b r.length := by
  induction l with
  | nil =>
    intro b r acc
    simp [List.splitBy.loop, g, mul_comm]
  | cons a as ih =>
    intro b r acc
    by_cases h : b = a
    · subst h
      simp [List.splitBy.loop, g, ih]
    · have hb : (b == a) = false := by simpa using h
      simp [List.splitBy.loop, g, ih, hb, h]
      ring

lemma markings_cons (a : ℕ) (as : List ℕ) : markings (a :: as) = g as a 0 := by
  unfold markings
  show ((List.splitBy.loop (· == ·) as a [] []).map List.length).prod = _
  rw [loop_prod]
  simp

def sumG (q k b j : ℕ) : ℕ := ((words q k).map (fun w => g w b j)).sum

lemma sum_flatMap_map {α : Type} (l : List ℕ) (f : ℕ → List α) (F : α → ℕ) :
    ((l.flatMap f).map F).sum = (l.map (fun c => ((f c).map F).sum)).sum := by
  induction l with
  | nil => simp
  | cons c l ih => simp [List.flatMap_cons, ih]

lemma sum_const_range (q Y b : ℕ) (hb : q ≤ b) (X : ℕ) :
    ((List.range q).map (fun c => if b = c then X else Y)).sum = q * Y := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [if_neg (by omega)]
    ring

lemma sum_ite_range (q b X Y : ℕ) (hb : b < q) :
    ((List.range q).map (fun c => if b = c then X else Y)).sum = X + (q - 1) * Y := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_sub_cancel]
    rcases Nat.lt_or_ge b q with h | h
    · rw [ih h, if_neg (by omega)]
      obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    · have hbq : q = b := by omega
      subst hbq
      rw [sum_const_range q Y q le_rfl X, if_pos rfl]
      ring

lemma sumG_succ (q k b j : ℕ) :
    sumG q (k + 1) b j = ((List.range q).map (fun c =>
      if b = c then sumG q k c (j + 1) else (j + 1) * sumG q k c 0)).sum := by
  unfold sumG
  rw [words, sum_flatMap_map]
  congr 1
  apply List.map_congr_left
  intro c _
  rw [List.map_map]
  by_cases h : b = c
  · rw [if_pos h]
    congr 1
    apply List.map_congr_left
    intro w _
    simp [g, h]
  · rw [if_neg h, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro w _
    simp [g, h]

/-- The pair `(α_k, β_k)`: `∑_w g w b j = α_k + j β_k` over the words `w` of length `k`. -/
def ab (q : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 => (q * (ab q k).1 + (ab q k).2, (q - 1) * (ab q k).1 + (ab q k).2)

lemma ab_succ1 (q k : ℕ) : (ab q (k + 1)).1 = q * (ab q k).1 + (ab q k).2 := rfl
lemma ab_succ2 (q k : ℕ) : (ab q (k + 1)).2 = (q - 1) * (ab q k).1 + (ab q k).2 := rfl

lemma sumG_eq (q k : ℕ) : ∀ b, b < q → ∀ j, sumG q k b j = (ab q k).1 + j * (ab q k).2 := by
  induction k with
  | zero =>
    intro b _ j
    simp [sumG, words, g, ab]
    ring
  | succ k ih =>
    intro b hb j
    rw [sumG_succ]
    have hc : ∀ c ∈ List.range q,
        (if b = c then sumG q k c (j + 1) else (j + 1) * sumG q k c 0) =
        (if b = c then (ab q k).1 + (j + 1) * (ab q k).2 else (j + 1) * (ab q k).1) := by
      intro c hc
      have hcq : c < q := List.mem_range.mp hc
      rw [ih c hcq (j + 1), ih c hcq 0]
      simp
    rw [List.map_congr_left hc, sum_ite_range q b _ _ hb, ab_succ1, ab_succ2]
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring

lemma marked_eq (m : ℕ) : markedWords (m + 1) = (m + 1) * (ab (m + 1) m).1 := by
  unfold markedWords
  rw [words, sum_flatMap_map]
  have hc : ∀ c ∈ List.range (m + 1),
      (((words (m + 1) m).map (c :: ·)).map markings).sum = (ab (m + 1) m).1 := by
    intro c hc
    have hcq : c < m + 1 := List.mem_range.mp hc
    rw [List.map_map]
    have h := sumG_eq (m + 1) m c hcq 0
    unfold sumG at h
    rw [zero_mul, add_zero] at h
    rw [← h]
    congr 1
    apply List.map_congr_left
    intro w _
    simp [markings_cons]
  rw [List.map_congr_left hc]
  simp

lemma alpha_cheb (p : ℕ) : ∀ k, (((ab (p + 1) k).1 : ℕ) : ℤ) = scaledU ((p : ℤ) + 2) k ∧
    (((ab (p + 1) (k + 1)).1 : ℕ) : ℤ) = scaledU ((p : ℤ) + 2) (k + 1) := by
  intro k
  induction k with
  | zero =>
    constructor
    · simp [ab, scaledU]
    · simp [ab, scaledU]
      ring
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h1 : (((ab (p + 1) (k + 2)).1 : ℕ) : ℤ) =
        ((p : ℤ) + 1) * (ab (p + 1) (k + 1)).1 + (ab (p + 1) (k + 1)).2 := by
      rw [ab_succ1]
      push_cast
      ring
    have h2 : (((ab (p + 1) (k + 1)).2 : ℕ) : ℤ) =
        (p : ℤ) * (ab (p + 1) k).1 + (ab (p + 1) k).2 := by
      rw [ab_succ2]
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
    have h3 : (((ab (p + 1) (k + 1)).1 : ℕ) : ℤ) =
        ((p : ℤ) + 1) * (ab (p + 1) k).1 + (ab (p + 1) k).2 := by
      rw [ab_succ1]
      push_cast
      ring
    have hU : scaledU ((p : ℤ) + 2) (k + 1 + 1) =
        ((p : ℤ) + 2) * scaledU ((p : ℤ) + 2) (k + 1) - scaledU ((p : ℤ) + 2) k := by
      rw [scaledU]
    rw [hU, ← ih.1, ← ih.2]
    linear_combination h1 + h2 - h3

end A384162Corrected

open OMA.S_oeis_a384162 A384162Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a384162.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [marked_eq m]
  unfold companion
  simp only [Nat.add_sub_cancel]
  push_cast
  rw [(alpha_cheb m m).1]

