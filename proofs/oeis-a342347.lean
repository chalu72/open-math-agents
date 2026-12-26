import OMAStatements.S_oeis_a342347

import Mathlib

/-!
# A342347 with digit multiplicities: the conjectured formula fails at n = 9

V8 = 196930692·(10^32 − 1)/9 = 2188118799999999999999999999999978118812 (the formula at n = 8, 40 digits).
W = 880100209099990000909799891199991198997909000099990902001088 = V8 · 402217744804345175824 (60 digits)
is a palindrome, V8 < W, and every digit occurs in W at least as often as in V8
(V8: six 1, two 2, two 7, six 8, twenty-four 9; W: the same and twenty 0). So W lies in the set whose infimum
is `next V8`, and `next V8 ≤ W`.
If the formula held at n = 8 and at n = 9, then a 8 = V8 and a 9 = next (a 8) = next V8 would be
196930692·(10^64 − 1)/9, a number of 72 digits, larger than W. Contradiction.
The digits of V8 and W are obtained from `Nat.digits_ofDigits`; the count condition for a digit d that does not
occur in V8 is trivial, and for the others d < 10 and the ten cases are decided.
-/

namespace OeisA342347Corrected
open OMA.S_oeis_a342347

/-- The decimal digits of `N` are the list `L` as soon as `L` consists of digits, does not end
in `0`, and evaluates to `N`. -/
theorem p361_digits_of (L : List ℕ) (N : ℕ) (h1 : ∀ l ∈ L, l < 10)
    (h2 : ∀ h : L ≠ [], L.getLast h ≠ 0) (h3 : Nat.ofDigits 10 L = N) :
    Nat.digits 10 N = L := by
  rw [← h3]
  exact Nat.digits_ofDigits 10 (by norm_num) L h1 h2

/-- The digits (least significant first) of `V8 = 196930692 * (10 ^ 32 - 1) / 9`. -/
theorem p361_digits_V8 :
    Nat.digits 10 2188118799999999999999999999999978118812 =
    [2, 1, 8, 8, 1, 1, 8, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9,
     9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 7, 8, 1, 1, 8, 8, 1, 2] := by
  apply p361_digits_of
  · decide
  · decide
  · norm_num [Nat.ofDigits]

/-- The digits (least significant first) of the witness `W`. -/
theorem p361_digits_W :
    Nat.digits 10 880100209099990000909799891199991198997909000099990902001088 =
    [8, 8, 0, 1, 0, 0, 2, 0, 9, 0, 9, 9, 9, 9, 0, 0, 0, 0, 9, 0,
     9, 7, 9, 9, 8, 9, 1, 1, 9, 9, 9, 9, 1, 1, 9, 8, 9, 9, 7, 9,
     0, 9, 0, 0, 0, 0, 9, 9, 9, 9, 0, 9, 0, 2, 0, 0, 1, 0, 8, 8] := by
  apply p361_digits_of
  · decide
  · decide
  · norm_num [Nat.ofDigits]

/-- Every `d` occurs among the digits of `W` at least as often as among the digits of `V8`. -/
theorem p361_count (d : ℕ) :
    (Nat.digits 10 2188118799999999999999999999999978118812).count d ≤
    (Nat.digits 10 880100209099990000909799891199991198997909000099990902001088).count d := by
  by_cases hd : d ∈ Nat.digits 10 2188118799999999999999999999999978118812
  · have hlt : d < 10 := Nat.digits_lt_base (by norm_num) hd
    rw [p361_digits_V8, p361_digits_W]
    interval_cases d <;> decide
  · rw [List.count_eq_zero_of_not_mem hd]
    exact Nat.zero_le _

/-- `W` is a decimal palindrome. -/
theorem p361_pal :
    (Nat.digits 10 880100209099990000909799891199991198997909000099990902001088).reverse =
    Nat.digits 10 880100209099990000909799891199991198997909000099990902001088 := by
  rw [p361_digits_W]
  decide

/-- `W` belongs to the set whose infimum is `next V8`. -/
theorem p361_next_le :
    OMA.S_oeis_a342347.next 2188118799999999999999999999999978118812 ≤
    880100209099990000909799891199991198997909000099990902001088 := by
  unfold OMA.S_oeis_a342347.next
  exact Nat.sInf_le ⟨⟨402217744804345175824, by norm_num⟩, by norm_num, p361_pal, p361_count⟩

/-- The conjectured value at `n = 8`. -/
theorem p361_val8 : 196930692 * ((10 ^ (2 ^ (8 - 3)) - 1) / 9) =
    2188118799999999999999999999999978118812 := by
  norm_num

/-- The conjectured value at `n = 9`. -/
theorem p361_val9 : 196930692 * ((10 ^ (2 ^ (9 - 3)) - 1) / 9) =
    218811879999999999999999999999999999999999999999999999999999999978118812 := by
  norm_num

/-- The recursion at `n = 9`. -/
theorem p361_rec9 : OMA.S_oeis_a342347.a 9 =
    OMA.S_oeis_a342347.next (OMA.S_oeis_a342347.a 8) := rfl

end OeisA342347Corrected

open OMA.S_oeis_a342347 OeisA342347Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a342347.main) := by
  intro h
  have h8 := h 8 (by norm_num)
  have h9 := h 9 (by norm_num)
  rw [p361_val8] at h8
  rw [p361_val9, p361_rec9, h8] at h9
  have hle := p361_next_le
  rw [h9] at hle
  norm_num at hle
