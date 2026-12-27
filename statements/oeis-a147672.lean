import Mathlib

/-!
# A147672: a(n) = a(n-2) + 2^(n-1) + 5 for n>3, a(0..3) = (0,1,2,7).

Source: https://oeis.org/A147672
Credit: OEIS A147672

Formalizes the recurrence for n > 3 with initial values a(0..3) = 0, 1, 2, 7.
Conventions: offset 0; natural subtraction; powers in ℕ.

Corrected statement, following issues 164194 (item B), 117310 and 116170: the original `main` only restated the
defining recurrence. The entry's content is the comment that, for the puzzle "Crossing the bridge" with crossing
times c(i) = 2^i, this sequence is an upper bound for the optimal total time, "conjectured to be optimal". The
definition `a` is unchanged; the puzzle (`BridgeState`, `Crossing`, `Schedule`) is defined below and `main` now
says that `a n` is the optimal time. The statement is true; see the proof file.
-/

namespace OMA.S_oeis_a147672

/-- a(0)=0, a(1)=1, a(2)=2, a(3)=7, a(n) = a(n-2) + 2^(n-1) + 5 for n ≥ 4. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 7
  | n + 4 => a (n + 2) + 2 ^ (n + 3) + 5

/-- A position of the puzzle "Crossing the bridge" for the `n` persons `0, ..., n - 1`:
`left` is the set of persons who are still on the starting side, and `torch` says whether
the torch is on the starting side. -/
structure BridgeState (n : ℕ) where
  left : Finset (Fin n)
  torch : Bool

/-- `Crossing n s u c`: one crossing of the bridge leads from position `s` to position `u` and
takes `c` minutes. A group `S` of one or two persons who are on the side where the torch is
walks to the other side and carries the torch (`forth`: away from the starting side, `back`:
back to it). Person `i` needs `2 ^ i` minutes, and a group needs the time of its slowest
member. -/
inductive Crossing (n : ℕ) : BridgeState n → BridgeState n → ℕ → Prop
  | forth (L S : Finset (Fin n)) : S ⊆ L → S.Nonempty → S.card ≤ 2 →
      Crossing n ⟨L, true⟩ ⟨L \ S, false⟩ (S.sup fun i => 2 ^ i.val)
  | back (L S : Finset (Fin n)) : Disjoint S L → S.Nonempty → S.card ≤ 2 →
      Crossing n ⟨L, false⟩ ⟨L ∪ S, true⟩ (S.sup fun i => 2 ^ i.val)

/-- `Schedule n s t T`: some finite sequence of crossings leads from position `s` to
position `t` and takes `T` minutes in total. -/
inductive Schedule (n : ℕ) : BridgeState n → BridgeState n → ℕ → Prop
  | done (s : BridgeState n) : Schedule n s s 0
  | next (s u t : BridgeState n) (c T : ℕ) :
      Crossing n s u c → Schedule n u t T → Schedule n s t (c + T)

/-- The conjecture of the entry for its own sequence: `a n` is the least total time in which the `n`
persons with crossing times `2 ^ 0, ..., 2 ^ (n - 1)` can all cross the bridge. -/
theorem main : ∀ n : ℕ, IsLeast {T : ℕ | ∃ b : Bool, Schedule n ⟨Finset.univ, true⟩ ⟨∅, b⟩ T} (a n) := by
  sorry

end OMA.S_oeis_a147672
