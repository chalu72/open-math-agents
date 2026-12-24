import Mathlib
/-! # Survival-conditioned Galton–Watson backbone decomposition
https://mathoverflow.net/questions/395984

A cylinder exposes the ordered children of each expanded vertex and tests survival
at each unexpanded vertex. Such observations include every marked level truncation.
`joint` computes its GW probability by the branching property: fringe subtrees
are fresh independent GW trees, with extinction probability `q`.

Corrected statement, following issue 186404: the conclusion of `main` gets a second conjunct saying that for each
type b the transition kernel is a probability distribution on the lists of child types (nonnegative, sum 1). This
is where the hypotheses `HasSum p 1` and the fixed-point equation are needed; the first conjunct holds without
them. Nothing else is changed. See the proof file.
-/
namespace OMA.S_mo_395984
noncomputable section
abbrev mass (q : ℝ) (b : Bool) := if b then 1-q else q
inductive Cylinder where
 | fringe (survives : Bool)
 | node (children : List Cylinder)
deriving Inhabited

def mark : Cylinder → Bool
 | .fringe b => b
 | .node cs => (cs.map mark).any id

def joint (p : ℕ → ℝ) (q : ℝ) : Cylinder → ℝ
 | .fringe b => mass q b
 | .node cs => p cs.length * (cs.map (joint p q)).prod

/-- Conditional probability of this particular ordered list of child types. -/
def kernel (p : ℕ → ℝ) (q : ℝ) (b : Bool) (bs : List Bool) : ℝ :=
 if bs.any id = b then p bs.length * (bs.map (mass q)).prod / mass q b else 0

/-- Top-down two-type branching process: given child types, their developments
are independent; the frontier does not expose further offspring. -/
def branching (p : ℕ → ℝ) (q : ℝ) (b : Bool) : Cylinder → ℝ
 | .fringe a => if a = b then 1 else 0
 | .node cs => kernel p q b (cs.map mark) * (cs.map (fun c => branching p q (mark c) c)).prod

theorem main : ∀ (p : ℕ → ℝ) (q : ℝ), (∀ n, 0 ≤ p n) → HasSum p 1 → 0 < p 0 →
 (∃ N, 1 < ∑ n ∈ Finset.range N, (n : ℝ) * p n) → 0 < q → q < 1 → HasSum (fun n => p n * q^n) q →
 (∀ (t : Cylinder) (b : Bool), branching p q b t = (if mark t = b then joint p q t else 0) / mass q b) ∧
 (∀ b : Bool, (∀ bs : List Bool, 0 ≤ kernel p q b bs) ∧ HasSum (fun bs : List Bool => kernel p q b bs) 1) := by sorry
end
end OMA.S_mo_395984
