import Mathlib

/-!
# OEIS A299409

A299409: Solution (e(n)) of the system of 5 complementary equations in Comments.

Source: https://oeis.org/A299409 (offset 0; data 10, 26, 45, 62, 78, 94, 114, 130, 146, 162, ...)

"Define sequences a(n), b(n), c(n), d(n) recursively, starting with a(0) = 1, b(0) = 2,
c(0) = 3: a(n) = least new; b(n) = least new; c(n) = least new; d(n) = least new;
e(n) = a(n) + b(n) + c(n) + d(n); where "least new k" means the least positive integer not yet
placed.

Conjecture: for all n >= 0,
0 <= 17n - 11 - 4 a(n) <= 4
0 <= 17n - 7 - 4 b(n) <= 4
0 <= 17n - 3 - 4 c(n) <= 3
0 <= 17n + 1 - 4 d(n) <= 3
0 <= 17n - 5 - e(n) <= 3"

Formalization: `placed n` is the set of values placed at steps `0, …, n-1`; at step `n`,
`a n, b n, c n, d n` are successively the least positive integers not yet placed (this also gives
`a 0 = 1, b 0 = 2, c 0 = 3`) and `e n` is their sum, which is placed as well. These definitions
reproduce the listed data of a, b, c, d, e. `main` is the conjecture exactly as written, for all
`n ≥ 0`. As written it fails at n = 0 (17·0 − 11 − 4·a(0) = −15 < 0; every lower bound fails
at n = 0, 1, 2). The shifted reading (n replaced by n + 1) is not a rescue either: its third
inequality fails at n = 26, where c(26) = 113 and 17·27 − 3 − 4·113 = 4 > 3 (and again at
n = 90, 154, 218, …); which variant of the bounds was intended stays open.

Corrected statement, following issue 262580: n is replaced by n + 1 in the five double inequalities (the system is
indexed from 1 in arXiv:2503.04122, as that issue says; with the printed 17n every lower bound fails at n = 0),
and the upper bound for the c-expression is 4, not 3 (the misprint named in arXiv:2503.04122, as quoted in that
issue; c(26) = 113 gives 4). The definitions are unchanged. The corrected statement is true; see the proof file.
-/

namespace OMA.S_oeis_a299409

/-- The least positive integer not in `S`. -/
def leastNew (S : Finset ℕ) : ℕ :=
  Nat.find (⟨S.sup id + 1, Nat.succ_pos _, fun h => by
    have := Finset.le_sup (f := id) h
    simp only [id] at this
    omega⟩ : ∃ k, 0 < k ∧ k ∉ S)

/-- One step: from the placed set `S`, the values `a, b, c, d` and the new placed set. -/
def step (S : Finset ℕ) : ℕ × ℕ × ℕ × ℕ × Finset ℕ :=
  let a := leastNew S
  let b := leastNew (insert a S)
  let c := leastNew (insert b (insert a S))
  let d := leastNew (insert c (insert b (insert a S)))
  (a, b, c, d, insert (a + b + c + d) (insert d (insert c (insert b (insert a S)))))

/-- The values placed at steps `0, …, n-1`. -/
def placed : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => (step (placed n)).2.2.2.2

def a (n : ℕ) : ℕ := (step (placed n)).1
def b (n : ℕ) : ℕ := (step (placed n)).2.1
def c (n : ℕ) : ℕ := (step (placed n)).2.2.1
def d (n : ℕ) : ℕ := (step (placed n)).2.2.2.1
def e (n : ℕ) : ℕ := a n + b n + c n + d n

theorem main : ∀ n : ℕ,
    (0 ≤ 17 * ((n : ℤ) + 1) - 11 - 4 * a n ∧ 17 * ((n : ℤ) + 1) - 11 - 4 * a n ≤ 4) ∧
    (0 ≤ 17 * ((n : ℤ) + 1) - 7 - 4 * b n ∧ 17 * ((n : ℤ) + 1) - 7 - 4 * b n ≤ 4) ∧
    (0 ≤ 17 * ((n : ℤ) + 1) - 3 - 4 * c n ∧ 17 * ((n : ℤ) + 1) - 3 - 4 * c n ≤ 4) ∧
    (0 ≤ 17 * ((n : ℤ) + 1) + 1 - 4 * d n ∧ 17 * ((n : ℤ) + 1) + 1 - 4 * d n ≤ 3) ∧
    (0 ≤ 17 * ((n : ℤ) + 1) - 5 - e n ∧ 17 * ((n : ℤ) + 1) - 5 - e n ≤ 3) := by
  sorry

end OMA.S_oeis_a299409
