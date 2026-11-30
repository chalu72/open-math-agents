import OMAStatements.S_oeis_a069187

import Mathlib

/-!
# OEIS A069187: the terms larger than 1 are the numbers m^2*(m^2+1) with m^2+1 squarefree

If `n = m^2*d` with `d = sqrt(n-1) + 1` squarefree, then `(d-1)^2 < n ≤ d^2` forces
`m^2 ≤ d ≤ m^2 + 1`. The case `d = m^2` is squarefree only for `m = 1`, i.e. `n = 1`; otherwise
`d = m^2 + 1`. Conversely `sqrt(m^2*(m^2+1) - 1) = m^2`.
-/

namespace A069187Corrected
open OMA.S_oeis_a069187


lemma sqrt_pred (n d : ℕ) (hd : d = (n - 1).sqrt + 1) (hn : 1 ≤ n) :
    (d - 1) ^ 2 < n ∧ n ≤ d ^ 2 := by
  have h1 := Nat.sqrt_le' (n - 1)
  have h2 := Nat.lt_succ_sqrt' (n - 1)
  have e : d - 1 = (n - 1).sqrt := by omega
  rw [e, hd]
  constructor
  · omega
  · have : n - 1 < ((n - 1).sqrt + 1) ^ 2 := h2
    omega

end A069187Corrected

open OMA.S_oeis_a069187 A069187Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a069187.main := by
  intro n hn
  constructor
  · rintro ⟨m, d, hsq, hnm, hd⟩
    obtain ⟨hlo, hhi⟩ := sqrt_pred n d hd (by omega)
    have hd1 : 1 ≤ d := by omega
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · simp at hnm; omega
      · exact h
    -- m^2 ≤ d
    have hle : m ^ 2 ≤ d := by
      by_contra hc
      rw [not_le] at hc
      have : d * d < m ^ 2 * d := Nat.mul_lt_mul_of_pos_right hc (by omega)
      nlinarith
    -- d - 1 ≤ m^2
    have hge : d ≤ m ^ 2 + 1 := by
      by_contra hc
      rw [not_le] at hc
      obtain ⟨e, rfl⟩ : ∃ e, d = m ^ 2 + 2 + e := ⟨d - (m ^ 2 + 2), by omega⟩
      have e1 : m ^ 2 + 2 + e - 1 = m ^ 2 + 1 + e := by omega
      rw [e1] at hlo
      nlinarith
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · -- d = m^2 is squarefree, so m = 1 and n = 1
      exfalso
      have hu : IsUnit m := hsq m (by rw [← heq, sq])
      have hm1 : m = 1 := Nat.isUnit_iff.mp hu
      subst hm1
      omega
    · have hdm : d = m ^ 2 + 1 := by omega
      subst hdm
      exact ⟨m, hm0, hsq, hnm⟩
  · rintro ⟨m, hm0, hsq, hnm⟩
    refine ⟨m, m ^ 2 + 1, hsq, hnm, ?_⟩
    have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm0
    have hs : (n - 1).sqrt = m ^ 2 := by
      symm
      rw [Nat.eq_sqrt']
      have e1 : m ^ 2 * (m ^ 2 + 1) = (m ^ 2) ^ 2 + m ^ 2 := by ring
      have e2 : (m ^ 2 + 1) ^ 2 = (m ^ 2) ^ 2 + 2 * m ^ 2 + 1 := by ring
      rw [hnm, e1, e2]
      constructor <;> omega
    rw [hs]

