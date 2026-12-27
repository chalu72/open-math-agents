import Mathlib
/-! # Verifying if Markov process's dependency on time is not random
https://mathoverflow.net/questions/281364

Corrected statement, following issue 243639: the question asks whether the survival probability decays
exponentially on larger grids and at which rate; the identity with the matrix power does not address this.
Added to `main`: for distinct cells the survival probability is at least (1/4)^t; for cells of the same
checkerboard parity it is at most (1 - 16^-(m-1))^⌊t/(m-1)⌋, where m = n + 2 is the side; for cells of opposite
parity it is 1; and on the 3 × 3 grid from opposite corners it satisfies an exact linear recurrence. The two
bounds for opposite corners are from a comment by Cameron-Lyons in that issue; the parity facts, the meeting
probability and the 3 × 3 data are from a comment by ckpxgfnksd-max there.
-/
namespace OMA.S_mo_281364
abbrev Cell (n : ℕ) := Fin (n+2) × Fin (n+2)
abbrev Live (n : ℕ) := {p : Cell n × Cell n // p.1 ≠ p.2}
def inc {n : ℕ} (x : Fin (n+2)) : Fin (n+2) := if h : x.val+1 < n+2 then ⟨x.val+1,h⟩ else ⟨x.val-1,by omega⟩
def dec {n : ℕ} (x : Fin (n+2)) : Fin (n+2) := if x.val = 0 then ⟨1,by omega⟩ else ⟨x.val-1,by omega⟩
def move {n} (p : Cell n) (d : Bool × Bool) : Cell n := match d with
| (true,true) => (inc p.1,p.2)
| (true,false) => (dec p.1,p.2)
| (false,true) => (p.1,inc p.2)
| (false,false) => (p.1,dec p.2)
def P {n} (a b : Cell n) : ℚ := ∑ d : Bool × Bool, if move a d = b then 1/4 else 0
def Q (n) : Matrix (Live n) (Live n) ℚ := fun a b => P a.val.1 b.val.1 * P a.val.2 b.val.2
/-- Average the continuation probability over independent uniform choices, stopping at a meeting. -/
def survive {n} : ℕ → Cell n → Cell n → ℚ
| 0,a,b => if a=b then 0 else 1
| t+1,a,b => if a=b then 0 else ∑ d : Bool × Bool, ∑ e : Bool × Bool, survive t (move a d) (move b e) / 16
theorem main :
  (∀ n t (s : Live n), survive t s.val.1 s.val.2 = ((Q n ^ t).mulVec (fun _ => 1)) s) ∧
  (∀ (n t : ℕ) (a b : Cell n), a ≠ b → (1/4 : ℚ) ^ t ≤ survive t a b) ∧
  (∀ (n t : ℕ) (a b : Cell n), (a.1.val + a.2.val + b.1.val + b.2.val) % 2 = 0 →
      survive t a b ≤ (1 - 1 / (16 : ℚ) ^ (n + 1)) ^ (t / (n + 1))) ∧
  (∀ (n t : ℕ) (a b : Cell n), (a.1.val + a.2.val + b.1.val + b.2.val) % 2 = 1 →
      survive t a b = 1) ∧
  (∀ t : ℕ, survive (n := 1) (t + 4) (0, 0) (2, 2)
      = 9/16 * survive (n := 1) (t + 2) (0, 0) (2, 2) - 5/1024 * survive (n := 1) t (0, 0) (2, 2)) := by sorry
end OMA.S_mo_281364
