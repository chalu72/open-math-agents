import OMAStatements.S_oeis_a183978

import Mathlib

/-!
# OEIS A183978: Gibone's formula with the index corrected

The valid arrays are exactly those with alternating row sums; counting them gives the product formula.
-/

namespace A183978Corrected
open OMA.S_oeis_a183978


/-- The sum of a row. -/
def p5rs (r : Fin 2 → Bool) : ℕ := (r 0).toNat + (r 1).toNat

/-- The rows with a given sum. -/
def p5rows (c : ℕ) : Finset (Fin 2 → Bool) := Finset.univ.filter (fun r => p5rs r = c)

lemma p5rows_card0 : (p5rows 0).card = 1 := by decide
lemma p5rows_card1 : (p5rows 1).card = 2 := by decide
lemma p5rows_card2 : (p5rows 2).card = 1 := by decide

lemma p5rs_le : ∀ r : Fin 2 → Bool, p5rs r ≤ 2 := by decide

lemma p5_sub {n : ℕ} (A : Fin (n + 1) → Fin 2 → Bool) (i : Fin n) (j : Fin 1) :
    subblockSum A i j = p5rs (A i.castSucc) + p5rs (A i.succ) := by
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  show (A i.castSucc 0).toNat + (A i.castSucc 1).toNat + (A i.succ 0).toNat + (A i.succ 1).toNat = _
  unfold p5rs
  ring

/-- The valid arrays: row sums `p` on even rows and `q` on odd rows. -/
def p5S (n : ℕ) : Finset (Fin (n + 1) → Fin 2 → Bool) :=
  (Finset.range 3 ×ˢ Finset.range 3).biUnion
    (fun pq => Fintype.piFinset (fun i : Fin (n + 1) => p5rows (if (i : ℕ) % 2 = 0 then pq.1 else pq.2)))

lemma p5_mem (n : ℕ) (pq : ℕ × ℕ) (A : Fin (n + 1) → Fin 2 → Bool) :
    A ∈ Fintype.piFinset (fun i : Fin (n + 1) => p5rows (if (i : ℕ) % 2 = 0 then pq.1 else pq.2)) ↔
      ∀ i : Fin (n + 1), p5rs (A i) = if (i : ℕ) % 2 = 0 then pq.1 else pq.2 := by
  simp [Fintype.mem_piFinset, p5rows]

lemma p5_valid_iff (n : ℕ) (hn : 1 ≤ n) (A : Fin (n + 1) → Fin 2 → Bool) : isValid n A ↔ A ∈ p5S n := by
  have h0 : 0 < n + 1 := by omega
  have h1 : 1 < n + 1 := by omega
  unfold p5S
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨s, hs⟩
    have key : ∀ k, (∀ hk : k < n + 1, p5rs (A ⟨k, hk⟩) =
          if k % 2 = 0 then p5rs (A ⟨0, h0⟩) else p5rs (A ⟨1, h1⟩)) ∧
        (∀ hk : k + 1 < n + 1, p5rs (A ⟨k + 1, hk⟩) =
          if (k + 1) % 2 = 0 then p5rs (A ⟨0, h0⟩) else p5rs (A ⟨1, h1⟩)) := by
      intro k
      induction k with
      | zero => exact ⟨fun hk => by simp, fun hk => by simp⟩
      | succ k ih =>
        refine ⟨ih.2, fun hk => ?_⟩
        have hk0 : k < n + 1 := by omega
        have hk1 : k + 1 < n + 1 := by omega
        have e1 : p5rs (A ⟨k, hk0⟩) + p5rs (A ⟨k + 1, hk1⟩) = s := by
          have h := hs ⟨k, by omega⟩ 0
          rw [p5_sub] at h
          exact h
        have e2 : p5rs (A ⟨k + 1, hk1⟩) + p5rs (A ⟨k + 1 + 1, hk⟩) = s := by
          have h := hs ⟨k + 1, by omega⟩ 0
          rw [p5_sub] at h
          exact h
        have e : p5rs (A ⟨k + 1 + 1, hk⟩) = p5rs (A ⟨k, hk0⟩) := by omega
        have e3 : (k + 1 + 1) % 2 = k % 2 := by omega
        rw [e, ih.1 hk0, e3]
    refine ⟨(p5rs (A ⟨0, h0⟩), p5rs (A ⟨1, h1⟩)), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (p5rs_le _), Nat.lt_succ_of_le (p5rs_le _)⟩
    · rw [p5_mem]
      intro i
      exact (key i.1).1 i.2
  · rintro ⟨pq, _, hpq⟩
    rw [p5_mem] at hpq
    refine ⟨pq.1 + pq.2, fun i j => ?_⟩
    rw [p5_sub, hpq, hpq]
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

lemma p5_prod (g : ℕ → ℕ) (p q : ℕ) (N : ℕ) :
    ∏ i : Fin N, g (if (i : ℕ) % 2 = 0 then p else q) = g p ^ ((N + 1) / 2) * g q ^ (N / 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    rcases Nat.mod_two_eq_zero_or_one N with h | h
    · rw [if_pos h, show (N + 1 + 1) / 2 = (N + 1) / 2 + 1 by omega, show (N + 1) / 2 = N / 2 by omega]
      ring
    · rw [if_neg (by omega), show (N + 1 + 1) / 2 = (N + 1) / 2 by omega,
        show (N + 1) / 2 = N / 2 + 1 by omega]
      ring

lemma p5_card (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {A : Fin (n + 1) → Fin 2 → Bool // isValid n A} =
      (2 + 2 ^ ((n + 1 + 1) / 2)) * (2 + 2 ^ ((n + 1) / 2)) := by
  have h0 : 0 < n + 1 := by omega
  have h1 : 1 < n + 1 := by omega
  have e1 : Nat.card {A : Fin (n + 1) → Fin 2 → Bool // isValid n A} = (p5S n).card := by
    rw [← Fintype.card_coe (p5S n), ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight (p5_valid_iff n hn))
  rw [e1]
  unfold p5S
  rw [Finset.card_biUnion]
  · simp only [Fintype.card_piFinset]
    have e2 : ∀ pq : ℕ × ℕ, ∏ i : Fin (n + 1), (p5rows (if (i : ℕ) % 2 = 0 then pq.1 else pq.2)).card =
        (p5rows pq.1).card ^ ((n + 1 + 1) / 2) * (p5rows pq.2).card ^ ((n + 1) / 2) :=
      fun pq => p5_prod (fun c => (p5rows c).card) pq.1 pq.2 (n + 1)
    simp only [e2]
    rw [Finset.sum_product]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, p5rows_card0, p5rows_card1, p5rows_card2,
      one_pow]
    ring
  · intro x _ y _ hxy
    change Disjoint
      (Fintype.piFinset fun i : Fin (n + 1) => p5rows (if (i : ℕ) % 2 = 0 then x.1 else x.2))
      (Fintype.piFinset fun i : Fin (n + 1) => p5rows (if (i : ℕ) % 2 = 0 then y.1 else y.2))
    rw [Finset.disjoint_left]
    intro A hx hy
    apply hxy
    have a0 : p5rs (A ⟨0, h0⟩) = x.1 := by simpa using (p5_mem n x A).1 hx ⟨0, h0⟩
    have b0 : p5rs (A ⟨0, h0⟩) = y.1 := by simpa using (p5_mem n y A).1 hy ⟨0, h0⟩
    have a1 : p5rs (A ⟨1, h1⟩) = x.2 := by simpa using (p5_mem n x A).1 hx ⟨1, h1⟩
    have b1 : p5rs (A ⟨1, h1⟩) = y.2 := by simpa using (p5_mem n y A).1 hy ⟨1, h1⟩
    exact Prod.ext (by omega) (by omega)

lemma p5_floor (m : ℕ) : ⌊(((m + 1 : ℕ) : ℚ) - 1) / 2⌋₊ = m / 2 := by
  have e : (((m + 1 : ℕ) : ℚ) - 1) / 2 = (m : ℚ) / ((2 : ℕ) : ℚ) := by push_cast; ring
  rw [e, Nat.floor_div_eq_div]

lemma p5_ceil (m : ℕ) : ⌈(((m + 1 : ℕ) : ℚ) - 1) / 2⌉₊ = (m + 1) / 2 := by
  have e : (((m + 1 : ℕ) : ℚ) - 1) / 2 = (m : ℚ) / 2 := by push_cast; ring
  rw [e]
  rcases Nat.even_or_odd' m with ⟨t, rfl | rfl⟩
  · have e2 : ((2 * t : ℕ) : ℚ) / 2 = ((t : ℕ) : ℚ) := by push_cast; ring
    rw [e2, Nat.ceil_natCast]
    omega
  · rw [show (2 * t + 1 + 1) / 2 = t + 1 by omega, Nat.ceil_eq_iff (by omega)]
    simp only [Nat.add_sub_cancel]
    push_cast
    constructor <;> linarith

end A183978Corrected

open OMA.S_oeis_a183978 A183978Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a183978.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [p5_ceil, p5_floor]
  unfold a
  rw [p5_card (m + 1) (by omega)]
  rw [show (m + 1 + 1 + 1) / 2 = (m + 1) / 2 + 1 by omega, show (m + 1 + 1) / 2 = m / 2 + 1 by omega]
  have e : (2 + 2 ^ ((m + 1) / 2 + 1)) * (2 + 2 ^ (m / 2 + 1)) =
      4 * ((2 ^ ((m + 1) / 2) + 1) * (2 ^ (m / 2) + 1)) := by ring
  rw [e, Nat.mul_div_cancel_left _ (by norm_num)]

