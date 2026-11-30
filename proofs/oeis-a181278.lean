import OMAStatements.S_oeis_a181278

import Mathlib

/-!
# OEIS A181278: Barker's g.f. and the recurrence for n > 4

One step of `afterFirst` adds the values at four of the eight states. For the combinations
`U`, `Z`, `W` (sums) and `D`, `F`, `E` (differences) this gives `U n = Z n`, hence
`W (n + 1) = 2 U (n + 1)` and `U (n + 2) = 4 U (n + 1)` (`U_four`), and `E (n + 2) = 4 E n`
(`E_four`). With `T n = beforeFirst n false + beforeFirst n true` and
`S n = beforeFirst n false - beforeFirst n true` one has `T (n + 1) = 2 T n + U n` and
`S (n + 1) = D n`, so both satisfy the recurrence from index 2 on (`T_rec`, `S_rec`), and
`2 sequence n = T n + S n`.
-/

namespace A181278Corrected
open OMA.S_oeis_a181278

lemma af_fff (n : ℕ) : afterFirst (n + 1) false false false =
    afterFirst n false false false + afterFirst n false false true +
      afterFirst n true false false + afterFirst n true true true := rfl
lemma af_fft (n : ℕ) : afterFirst (n + 1) false false true =
    afterFirst n false false true + afterFirst n false false false +
      afterFirst n true false true + afterFirst n true true false := rfl
lemma af_ftf (n : ℕ) : afterFirst (n + 1) false true false =
    afterFirst n false true false + afterFirst n false true true +
      afterFirst n true true false + afterFirst n true false true := rfl
lemma af_ftt (n : ℕ) : afterFirst (n + 1) false true true =
    afterFirst n false true true + afterFirst n false true false +
      afterFirst n true true true + afterFirst n true false false := rfl
lemma af_tff (n : ℕ) : afterFirst (n + 1) true false false =
    afterFirst n true false false + afterFirst n true false true +
      afterFirst n false false false + afterFirst n false true true := rfl
lemma af_tft (n : ℕ) : afterFirst (n + 1) true false true =
    afterFirst n true false true + afterFirst n true false false +
      afterFirst n false false true + afterFirst n false true false := rfl
lemma af_ttf (n : ℕ) : afterFirst (n + 1) true true false =
    afterFirst n true true false + afterFirst n true true true +
      afterFirst n false true false + afterFirst n false false true := rfl
lemma af_ttt (n : ℕ) : afterFirst (n + 1) true true true =
    afterFirst n true true true + afterFirst n true true false +
      afterFirst n false true true + afterFirst n false false false := rfl

lemma bf_f (n : ℕ) : beforeFirst (n + 1) false =
    beforeFirst n false + afterFirst n false false true + beforeFirst n true := rfl
lemma bf_t (n : ℕ) : beforeFirst (n + 1) true =
    beforeFirst n true + afterFirst n true true false + beforeFirst n false := rfl

def U (n : ℕ) : ℤ := afterFirst n false false true + afterFirst n true true false
def Z (n : ℕ) : ℤ := afterFirst n false true true + afterFirst n true false false
def W (n : ℕ) : ℤ := afterFirst n false false false + afterFirst n true false true +
  afterFirst n true true true + afterFirst n false true false
def D (n : ℕ) : ℤ := afterFirst n false false true - afterFirst n true true false
def F (n : ℕ) : ℤ := afterFirst n true false false - afterFirst n false true true
def E (n : ℕ) : ℤ := afterFirst n false false false + afterFirst n true false true -
  afterFirst n true true true - afterFirst n false true false

lemma U_succ (n : ℕ) : U (n + 1) = 2 * U n + W n := by
  unfold U W
  rw [af_fft, af_ttf]
  ring

lemma Z_succ (n : ℕ) : Z (n + 1) = 2 * Z n + W n := by
  unfold Z W
  rw [af_ftt, af_tff]
  ring

lemma W_succ (n : ℕ) : W (n + 1) = 2 * W n + 2 * U n + 2 * Z n := by
  unfold W U Z
  rw [af_fff, af_tft, af_ttt, af_ftf]
  ring

lemma D_succ (n : ℕ) : D (n + 1) = E n := by
  unfold D E
  rw [af_fft, af_ttf]
  ring

lemma F_succ (n : ℕ) : F (n + 1) = E n := by
  unfold F E
  rw [af_tff, af_ftt]
  ring

lemma E_succ (n : ℕ) : E (n + 1) = 2 * D n + 2 * F n := by
  unfold E D F
  rw [af_fff, af_tft, af_ttt, af_ftf]
  ring

lemma U_eq_Z (n : ℕ) : U n = Z n := by
  induction n with
  | zero => decide
  | succ n ih => rw [U_succ, Z_succ, ih]

lemma U_four (n : ℕ) : U (n + 2) = 4 * U (n + 1) := by
  have h1 := U_succ (n + 1)
  have h2 := W_succ n
  have h3 := U_succ n
  have h4 := U_eq_Z n
  have e : n + 1 + 1 = n + 2 := rfl
  rw [e] at h1
  linarith

lemma E_four (n : ℕ) : E (n + 2) = 4 * E n := by
  have h1 := E_succ (n + 1)
  have h2 := D_succ n
  have h3 := F_succ n
  have e : n + 1 + 1 = n + 2 := rfl
  rw [e] at h1
  linarith

def T (n : ℕ) : ℤ := beforeFirst n false + beforeFirst n true
def S (n : ℕ) : ℤ := beforeFirst n false - beforeFirst n true

lemma T_succ (n : ℕ) : T (n + 1) = 2 * T n + U n := by
  unfold T U
  rw [bf_f, bf_t]
  ring

lemma S_succ (n : ℕ) : S (n + 1) = D n := by
  unfold S D
  rw [bf_f, bf_t]
  ring

lemma seq_eq (n : ℕ) : 2 * OMA.S_oeis_a181278.sequence n = T n + S n := by
  unfold OMA.S_oeis_a181278.sequence T S
  ring

lemma T_rec (n : ℕ) : T (n + 5) = 4 * T (n + 4) + 4 * T (n + 3) - 16 * T (n + 2) := by
  have h1 : T (n + 5) = 2 * T (n + 4) + U (n + 4) := T_succ (n + 4)
  have h2 : T (n + 4) = 2 * T (n + 3) + U (n + 3) := T_succ (n + 3)
  have h3 : T (n + 3) = 2 * T (n + 2) + U (n + 2) := T_succ (n + 2)
  have h4 : U (n + 4) = 4 * U (n + 3) := U_four (n + 2)
  have h5 : U (n + 3) = 4 * U (n + 2) := U_four (n + 1)
  linarith

lemma S_rec (n : ℕ) : S (n + 5) = 4 * S (n + 4) + 4 * S (n + 3) - 16 * S (n + 2) := by
  have h1 : S (n + 5) = D (n + 4) := S_succ (n + 4)
  have h2 : S (n + 4) = D (n + 3) := S_succ (n + 3)
  have h3 : S (n + 3) = D (n + 2) := S_succ (n + 2)
  have h4 : S (n + 2) = D (n + 1) := S_succ (n + 1)
  have d1 : D (n + 4) = E (n + 3) := D_succ (n + 3)
  have d2 : D (n + 3) = E (n + 2) := D_succ (n + 2)
  have d3 : D (n + 2) = E (n + 1) := D_succ (n + 1)
  have d4 : D (n + 1) = E n := D_succ n
  have e1 : E (n + 3) = 4 * E (n + 1) := E_four (n + 1)
  have e2 : E (n + 2) = 4 * E n := E_four n
  linarith

lemma rec_big (k : ℕ) :
    OMA.S_oeis_a181278.sequence (k + 5) = 4 * OMA.S_oeis_a181278.sequence (k + 4) + 4 * OMA.S_oeis_a181278.sequence (k + 3) - 16 * OMA.S_oeis_a181278.sequence (k + 2) := by
  have h1 := seq_eq (k + 5)
  have h2 := seq_eq (k + 4)
  have h3 := seq_eq (k + 3)
  have h4 := seq_eq (k + 2)
  have h5 := T_rec k
  have h6 := S_rec k
  linarith

lemma s0 : OMA.S_oeis_a181278.sequence 0 = 0 := by decide
lemma s1 : OMA.S_oeis_a181278.sequence 1 = 0 := by decide
lemma s2 : OMA.S_oeis_a181278.sequence 2 = 3 := by decide
lemma s3 : OMA.S_oeis_a181278.sequence 3 = 11 := by decide
lemma s4 : OMA.S_oeis_a181278.sequence 4 = 48 := by decide

end A181278Corrected

open OMA.S_oeis_a181278 A181278Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a181278.main := by
  refine ⟨?_, rec_big⟩
  intro n
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n <;> simp [lag, numerator, s0, s1, s2, s3, s4]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    have e1 : k + 5 - 1 = k + 4 := by omega
    have e2 : k + 5 - 2 = k + 3 := by omega
    have e3 : k + 5 - 3 = k + 2 := by omega
    unfold lag numerator
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), e1, e2, e3, Nat.sub_zero,
      rec_big k]
    ring

