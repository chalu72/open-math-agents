import OMAStatements.S_oeis_a342346

import Mathlib

/-!
# A342346 with digit multiplicities: the conjectured formula fails at n = 9

V8 = 7568·(10^32 − 1)/9 = 84088888888888888888888888888888048 (the formula at n = 8, 35 digits).
W = 844488484848444848488848484844880088448484848884848444848484884448
  = V8 · 10042807034402753219344128387426 (66 digits)
is a palindrome, V8 < W, and every digit occurs in W at least as often as in V8
(V8: two 0, two 4, thirty-one 8; W: two 0, thirty-two 4, thirty-two 8). So W lies in the set whose infimum
is `step V8`, and `step V8 ≤ W`.
If the formula held at n = 8 and at n = 9, then a 8 = V8 and a 9 = step (a 8) = step V8 would be
7568·(10^64 − 1)/9, a number of 67 digits, larger than W. Contradiction.
The digits of V8 and W are obtained from `Nat.digits_ofDigits`; the multiset inequality is checked through
`Multiset.le_iff_count`.
-/

namespace OeisA342346Corrected
open OMA.S_oeis_a342346

/-- The decimal digits of `N` are the list `L` as soon as `L` consists of digits, does not end
in `0`, and evaluates to `N`. -/
theorem p364_digits_of (L : List ℕ) (N : ℕ) (h1 : ∀ l ∈ L, l < 10)
    (h2 : ∀ h : L ≠ [], L.getLast h ≠ 0) (h3 : Nat.ofDigits 10 L = N) :
    Nat.digits 10 N = L := by
  rw [← h3]
  exact Nat.digits_ofDigits 10 (by norm_num) L h1 h2

/-- The digits (least significant first) of `V8 = 7568 * (10 ^ 32 - 1) / 9`. -/
theorem p364_digits_V8 :
    Nat.digits 10 84088888888888888888888888888888048 =
    [8, 4, 0, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
     8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 0, 4, 8] := by
  apply p364_digits_of
  · decide
  · decide
  · norm_num [Nat.ofDigits]

/-- The digits (least significant first) of the witness `W`. -/
theorem p364_digits_W :
    Nat.digits 10 844488484848444848488848484844880088448484848884848444848484884448 =
    [8, 4, 4, 4, 8, 8, 4, 8, 4, 8, 4, 8, 4, 4, 4, 8, 4, 8, 4, 8,
     8, 8, 4, 8, 4, 8, 4, 8, 4, 4, 8, 8, 0, 0, 8, 8, 4, 4, 8, 4,
     8, 4, 8, 4, 8, 8, 8, 4, 8, 4, 8, 4, 4, 4, 8, 4, 8, 4, 8, 4,
     8, 8, 4, 4, 4, 8] := by
  apply p364_digits_of
  · decide
  · decide
  · norm_num [Nat.ofDigits]

/-- Every `d` occurs among the digits of `W` at least as often as among the digits of `V8`. -/
theorem p364_count (d : ℕ) :
    (Nat.digits 10 84088888888888888888888888888888048).count d ≤
    (Nat.digits 10 844488484848444848488848484844880088448484848884848444848484884448).count d := by
  by_cases hd : d ∈ Nat.digits 10 84088888888888888888888888888888048
  · have hlt : d < 10 := Nat.digits_lt_base (by norm_num) hd
    rw [p364_digits_V8, p364_digits_W]
    interval_cases d <;> decide
  · rw [List.count_eq_zero_of_not_mem hd]
    exact Nat.zero_le _

/-- The digits of `V8`, as a multiset, are contained in the digits of `W`. -/
theorem p364_le :
    ((Nat.digits 10 84088888888888888888888888888888048 : List ℕ) : Multiset ℕ) ≤
    ((Nat.digits 10 844488484848444848488848484844880088448484848884848444848484884448 : List ℕ) : Multiset ℕ) := by
  rw [Multiset.le_iff_count]
  intro d
  rw [Multiset.coe_count, Multiset.coe_count]
  exact p364_count d

/-- `W` is a decimal palindrome. -/
theorem p364_pal :
    OMA.S_oeis_a342346.IsPal 844488484848444848488848484844880088448484848884848444848484884448 := by
  unfold OMA.S_oeis_a342346.IsPal
  rw [p364_digits_W]
  decide

/-- `W` belongs to the set whose infimum is `step V8`. -/
theorem p364_step_le :
    OMA.S_oeis_a342346.step 84088888888888888888888888888888048 ≤
    844488484848444848488848484844880088448484848884848444848484884448 := by
  unfold OMA.S_oeis_a342346.step
  exact Nat.sInf_le ⟨by norm_num, by norm_num, ⟨10042807034402753219344128387426, by norm_num⟩, p364_pal, p364_le⟩

/-- The conjectured value at `n = 8`. -/
theorem p364_val8 : 7568 * ((10 ^ (2 ^ (8 - 3)) - 1) / 9) =
    84088888888888888888888888888888048 := by
  norm_num

/-- The conjectured value at `n = 9`. -/
theorem p364_val9 : 7568 * ((10 ^ (2 ^ (9 - 3)) - 1) / 9) =
    8408888888888888888888888888888888888888888888888888888888888888048 := by
  norm_num

/-- The recursion at `n = 9`. -/
theorem p364_rec9 : OMA.S_oeis_a342346.a 9 =
    OMA.S_oeis_a342346.step (OMA.S_oeis_a342346.a 8) :=
  Function.iterate_succ_apply' OMA.S_oeis_a342346.step 7 4

end OeisA342346Corrected

open OMA.S_oeis_a342346 OeisA342346Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a342346.main) := by
  intro h
  have h8 := h 8 (by norm_num)
  have h9 := h 9 (by norm_num)
  rw [p364_val8] at h8
  rw [p364_val9, p364_rec9, h8] at h9
  have hle := p364_step_le
  rw [h9] at hle
  norm_num at hle
