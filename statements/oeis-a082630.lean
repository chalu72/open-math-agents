import Mathlib.Data.Nat.Basic

/-!
# The ratio-determined insertion sequence A082630

S(0) = (1, 1) and S(n+1) = I(S(n)), where I inserts x+y between adjacent x,y
of the row whenever 7y ≤ 11x (all insertions of a round are decided on the old
row). The sequence is the termwise limit of the rows, as in the OEIS entry:
a(n) is the value at which the n-th term of S(m) stabilizes (and 0 if it did
not, which `main` excludes). The first value has source index 1.

A143643 uses its published linear recurrence for the lower convergent
numerators of sqrt(3), with an auxiliary value 0 at index 0. A005246 uses
its defining nonlinear recurrence. A001353 is the Lucas sequence U(4,1).
The targets express the Pell-type equation in the source, the sum formula
of Richard R. Forberg (2013), and the quotient of Andrei Zabolotskii (2024).

Sources: https://oeis.org/A082630, https://oeis.org/A143643,
https://oeis.org/A005246 and https://oeis.org/A001353
Credit: @KoaOkano

Corrected statement, following issue 316116: the sequence is no longer defined by the sequential algorithm of
a 2025 comment (`stream` is removed) but as in the OEIS entry, as the limit of the rows produced by
simultaneous insertion (`ins`, `S`, `IsLimit`). `main` is unchanged in text; its first part now also implies
that the limit exists.
-/

namespace OMA.S_oeis_a082630

def ins : List ℕ → List ℕ
  | x :: y :: l => if 7 * y ≤ 11 * x then x :: (x + y) :: ins (y :: l) else x :: ins (y :: l)
  | l => l

def S : ℕ → List ℕ
  | 0 => [1, 1]
  | n + 1 => ins (S n)

def IsLimit (n v : ℕ) : Prop := ∃ N : ℕ, ∀ m : ℕ, N ≤ m → (S m)[n - 1]? = some v

open Classical in
noncomputable def a (n : ℕ) : ℕ := if h : ∃ v, IsLimit n v then Classical.choose h else 0

def lower : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 5
  | k+4 => 4*lower (k+2)-lower k

def denominator : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | k+3 => (1+denominator (k+1)*denominator (k+2))/denominator k

def lucasU : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k+2 => 4*lucasU (k+1)-lucasU k

def pell (x y : ℕ) : Prop := 0 < x ∧ x^2 = y^2/3+1

theorem main :
    (∀ n : ℕ, 1 ≤ n → pell (denominator n) (lower (n-1)) ∧
      a n = lower (n-1)+denominator n) ∧
    (∀ x y : ℕ, pell x y → ∃ n : ℕ, 1 ≤ n ∧ denominator n=x ∧ lower (n-1)=y) ∧
    ∀ n : ℕ, 1 ≤ n → a n = lucasU n / denominator (n+1) := by
  sorry

end OMA.S_oeis_a082630
