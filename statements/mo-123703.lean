import Mathlib

/-!
# Small dimensions of Specht modules of S_n, all n ≥ 9

Source: https://mathoverflow.net/questions/123703
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The dimension of the Specht module `S^α` is `f^α`, the number of standard Young tableaux of shape
`α`; here `f^α` is computed by the hook length formula `n! / ∏ hooks` (the formula is used as the
definition; a partition of `n` is a list of positive parts in decreasing order with sum `n`). The question asks whether the
only partitions with `f^α = C(n-1,2) - 1` are `(n-2,2)` and `(2,2,1^(n-4))`, and whether the only
ones with `f^α = C(n-1,2)` are `(n-2,1,1)` and `(3,1^(n-3))`.
Formalized: both uniqueness statements (all partitions of `n`), for every
`n ≥ 9`.

Corrected statement, following issue 126499: the range 9 ≤ n ≤ 12 is replaced by all n ≥ 9, as the question
asks. Definitions are unchanged. The corrected statement is true; see the proof file.
-/

namespace OMA.S_mo_123703

/-- Number of parts of `l` that are larger than `j` (the length of the `j`-th column). -/
def colLen (l : List ℕ) (j : ℕ) : ℕ := (l.filter (fun x => j < x)).length

/-- Product of the hook lengths of the Young diagram with row lengths `l`. -/
def hookProd (l : List ℕ) : ℕ :=
  ((List.range l.length).map (fun i =>
    ((List.range (l.getD i 0)).map (fun j => (l.getD i 0 - j) + colLen l j - i - 1)).prod)).prod

/-- The hook length formula for `f^l`, the dimension of the Specht module. -/
def dim (l : List ℕ) : ℕ := (l.sum).factorial / hookProd l

/-- `l` is a partition of `n`: positive parts in weakly decreasing order, with sum `n`. -/
def IsPart (n : ℕ) (l : List ℕ) : Prop :=
  (∀ x ∈ l, 0 < x) ∧ l.Pairwise (· ≥ ·) ∧ l.sum = n

theorem main :
    ∀ n : ℕ, 9 ≤ n → ∀ l : List ℕ, IsPart n l →
      ((dim l = (n - 1).choose 2 - 1 ↔ (l = [n - 2, 2] ∨ l = [2, 2] ++ List.replicate (n - 4) 1)) ∧
       (dim l = (n - 1).choose 2 ↔ (l = [n - 2, 1, 1] ∨ l = [3] ++ List.replicate (n - 3) 1))) := by
  sorry

end OMA.S_mo_123703
