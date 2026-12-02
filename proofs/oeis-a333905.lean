import OMAStatements.S_oeis_a333905

import Mathlib

/-!
# OEIS A333905: Barker's recurrence on the correct range

From the eighth term on, the divisibility condition reduces to a | y, so the next term is twice the term two places back.
-/

namespace A333905Corrected
open OMA.S_oeis_a333905

theorem p7_least (h : List ℕ) (y : ℕ) (hy : eligible h y = true)
    (hmin : ∀ z : ℕ, z < y → eligible h z = false) : leastNext h = y := by
  unfold leastNext
  apply le_antisymm
  · exact Nat.sInf_le hy
  · apply le_csInf ⟨y, hy⟩
    intro z hz
    by_contra hlt
    have h1 := hmin z (by omega)
    have h2 : eligible h z = true := hz
    rw [h1] at h2
    exact Bool.false_ne_true h2

theorem p7_join_dvd (a b y : ℕ) (hd : a ∣ b * 10) : a ∣ joinDecimal b y ↔ a ∣ y := by
  unfold joinDecimal
  have h1 : a ∣ b * 10 ^ Nat.log 10 y * 10 := by
    have h2 : b * 10 ^ Nat.log 10 y * 10 = b * 10 * 10 ^ Nat.log 10 y := by ring
    rw [h2]
    exact Dvd.dvd.mul_right hd _
  exact Nat.dvd_add_right h1

theorem p7_elig (a b y : ℕ) (r : List ℕ) :
    eligible (b :: a :: r) y = true ↔ (0 < y ∧ y ∉ b :: a :: r ∧ a ∣ joinDecimal b y) := by
  unfold eligible
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not]
  tauto

theorem p7_double (a b : ℕ) (r : List ℕ) (ha : 0 < a) (hd : a ∣ b * 10)
    (hnot : 2 * a ∉ b :: a :: r) : leastNext (b :: a :: r) = 2 * a := by
  apply p7_least
  · rw [p7_elig, p7_join_dvd a b _ hd]
    exact ⟨by omega, hnot, Dvd.intro_left 2 rfl⟩
  · intro z hz
    cases hE : eligible (b :: a :: r) z with
    | false => rfl
    | true =>
      exfalso
      rw [p7_elig, p7_join_dvd a b _ hd] at hE
      obtain ⟨h0, hmem, c, hc⟩ := hE
      have hc1 : c = 1 := by
        have h1 : 0 < c := by
          rcases Nat.eq_zero_or_pos c with h | h
          · rw [h] at hc; omega
          · exact h
        have h2 : c < 2 := by
          by_contra h3
          have h4 : a * 2 ≤ a * c := Nat.mul_le_mul_left a (by omega)
          omega
        omega
      rw [hc1] at hc
      apply hmem
      rw [hc]
      simp

theorem p7_h1 : history 1 = [1] := by
  have h : leastNext [] = 1 := by
    apply p7_least
    · decide
    · intro z hz
      interval_cases z
      decide
  simp only [history, h]

theorem p7_h2 : history 2 = [2, 1] := by
  have h : leastNext [1] = 2 := by
    apply p7_least
    · decide
    · intro z hz
      interval_cases z <;> decide
  have e : history 2 = leastNext (history 1) :: history 1 := rfl
  rw [e, p7_h1, h]

theorem p7_h3 : history 3 = [3, 2, 1] := by
  have h : leastNext [2, 1] = 3 := by
    apply p7_least
    · decide
    · intro z hz
      interval_cases z <;> decide
  have e : history 3 = leastNext (history 2) :: history 2 := rfl
  rw [e, p7_h2, h]

theorem p7_h4 : history 4 = [4, 3, 2, 1] := by
  have h : leastNext [3, 2, 1] = 4 := by
    apply p7_least
    · decide
    · intro z hz
      interval_cases z <;> decide
  have e : history 4 = leastNext (history 3) :: history 3 := rfl
  rw [e, p7_h3, h]

theorem p7_h5 : history 5 = [5, 4, 3, 2, 1] := by
  have h : leastNext [4, 3, 2, 1] = 5 := by
    apply p7_least
    · decide
    · intro z hz
      interval_cases z <;> decide
  have e : history 5 = leastNext (history 4) :: history 4 := rfl
  rw [e, p7_h4, h]

theorem p7_h6 : history 6 = [6, 5, 4, 3, 2, 1] := by
  have h : leastNext [5, 4, 3, 2, 1] = 6 := by
    apply p7_least
    · decide
    · intro z hz
      interval_cases z <;> decide
  have e : history 6 = leastNext (history 5) :: history 5 := rfl
  rw [e, p7_h5, h]

theorem p7_h7 : history 7 = [10, 6, 5, 4, 3, 2, 1] := by
  have h : leastNext [6, 5, 4, 3, 2, 1] = 10 := by
    apply p7_least
    · decide
    · intro z hz
      interval_cases z <;> decide
  have e : history 7 = leastNext (history 6) :: history 6 := rfl
  rw [e, p7_h6, h]

theorem p7_h8 : history 8 = [8, 10, 6, 5, 4, 3, 2, 1] := by
  have h : leastNext [10, 6, 5, 4, 3, 2, 1] = 8 := by
    apply p7_least
    · decide
    · intro z hz
      interval_cases z <;> decide
  have e : history 8 = leastNext (history 7) :: history 7 := rfl
  rw [e, p7_h7, h]

theorem p7_inv (k : ℕ) : ∃ r : List ℕ, history (2 * k + 8) = 8 * 2 ^ k :: 10 * 2 ^ k :: r ∧
    ∀ x ∈ r, x ≤ 6 * 2 ^ k := by
  induction k with
  | zero =>
    refine ⟨[6, 5, 4, 3, 2, 1], ?_, ?_⟩
    · rw [p7_h8]; rfl
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  | succ k ih =>
    obtain ⟨r, hr, hb⟩ := ih
    have hp : 0 < 2 ^ k := Nat.two_pow_pos k
    have hp2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    generalize 2 ^ k = p at *
    have e1 : history (2 * k + 9) = leastNext (history (2 * k + 8)) :: history (2 * k + 8) := rfl
    have e2 : history (2 * (k + 1) + 8) = leastNext (history (2 * k + 9)) :: history (2 * k + 9) := rfl
    have l1 : leastNext (8 * p :: 10 * p :: r) = 2 * (10 * p) := by
      apply p7_double
      · omega
      · exact ⟨8, by ring⟩
      · intro hm
        simp only [List.mem_cons] at hm
        rcases hm with h | h | h
        · omega
        · omega
        · have := hb _ h
          omega
    have l2 : leastNext (2 * (10 * p) :: 8 * p :: 10 * p :: r) = 2 * (8 * p) := by
      apply p7_double
      · omega
      · exact ⟨25, by ring⟩
      · intro hm
        simp only [List.mem_cons] at hm
        rcases hm with h | h | h | h
        · omega
        · omega
        · omega
        · have := hb _ h
          omega
    refine ⟨8 * p :: 10 * p :: r, ?_, ?_⟩
    · rw [e2, e1, hr, l1, l2, hp2]
      have q1 : 2 * (8 * p) = 8 * (2 * p) := by ring
      have q2 : 2 * (10 * p) = 10 * (2 * p) := by ring
      rw [q1, q2]
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with h | h | h
      · omega
      · omega
      · have := hb _ h
        omega

theorem p7_seq (n : ℕ) : sequence n = ((history n).headD 0 : ℤ) := rfl

theorem p7_even (k : ℕ) : sequence (2 * k + 8) = 8 * (2 : ℤ) ^ k := by
  obtain ⟨r, hr, _⟩ := p7_inv k
  rw [p7_seq, hr]
  simp

theorem p7_odd (k : ℕ) : sequence (2 * k + 7) = 10 * (2 : ℤ) ^ k := by
  obtain ⟨r, hr, _⟩ := p7_inv k
  have e : history (2 * k + 8) = leastNext (history (2 * k + 7)) :: history (2 * k + 7) := rfl
  rw [e] at hr
  have h2 := (List.cons.inj hr).2
  rw [p7_seq, h2]
  simp

theorem p7_rec (k : ℕ) : sequence (k + 9) = 2 * sequence (k + 7) := by
  rcases Nat.even_or_odd' k with ⟨j, hj | hj⟩
  · have e1 : k + 9 = 2 * (j + 1) + 7 := by omega
    have e2 : k + 7 = 2 * j + 7 := by omega
    rw [e1, e2, p7_odd, p7_odd]
    ring
  · have e1 : k + 9 = 2 * (j + 1) + 8 := by omega
    have e2 : k + 7 = 2 * j + 8 := by omega
    rw [e1, e2, p7_even, p7_even]
    ring

theorem p7_small : sequence 0 = 0 ∧ sequence 1 = 1 ∧ sequence 2 = 2 ∧ sequence 3 = 3 ∧
    sequence 4 = 4 ∧ sequence 5 = 5 ∧ sequence 6 = 6 ∧ sequence 7 = 10 ∧ sequence 8 = 8 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p7_seq, p7_h1]; rfl
  · rw [p7_seq, p7_h2]; rfl
  · rw [p7_seq, p7_h3]; rfl
  · rw [p7_seq, p7_h4]; rfl
  · rw [p7_seq, p7_h5]; rfl
  · rw [p7_seq, p7_h6]; rfl
  · rw [p7_seq, p7_h7]; rfl
  · rw [p7_seq, p7_h8]; rfl

theorem p7_lag0 (n : ℕ) : lag 0 n = sequence n := by
  unfold lag
  rw [if_pos (Nat.zero_le n)]
  rfl

theorem p7_lag2 (n : ℕ) : lag 2 (n + 2) = sequence n := by
  unfold lag
  rw [if_pos (by omega)]
  rfl

theorem p7_lag2s (n : ℕ) (h : n < 2) : lag 2 n = 0 := by
  unfold lag
  rw [if_neg (by omega)]

end A333905Corrected

open OMA.S_oeis_a333905 A333905Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a333905.main := by
  refine ⟨?_, p7_rec, fun k => ⟨p7_odd k, p7_even k⟩⟩
  intro n
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8⟩ := p7_small
  rcases Nat.lt_or_ge n 9 with h | h
  · interval_cases n
    · rw [p7_lag0, p7_lag2s 0 (by omega), s0]; rfl
    · rw [p7_lag0, p7_lag2s 1 (by omega), s1]; rfl
    · rw [p7_lag0, p7_lag2 0, s2, s0]; rfl
    · rw [p7_lag0, p7_lag2 1, s3, s1]; rfl
    · rw [p7_lag0, p7_lag2 2, s4, s2]; rfl
    · rw [p7_lag0, p7_lag2 3, s5, s3]; rfl
    · rw [p7_lag0, p7_lag2 4, s6, s4]; rfl
    · rw [p7_lag0, p7_lag2 5, s7, s5]; rfl
    · rw [p7_lag0, p7_lag2 6, s8, s6]; rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have e : m + 9 = (m + 7) + 2 := rfl
    rw [p7_lag0, e, p7_lag2, ← e, p7_rec]
    have hn : numerator (m + 9) = 0 := by
      unfold numerator
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega)]
    rw [hn]
    ring

