import Mathlib

/-!
# Nine horses on a circular track that only pass at the start

Source: https://mathoverflow.net/questions/366028

Nine horses start together at one point of a circular track and run forever,
each at its own constant speed, all speeds different. They may pass each other
only at the common starting point; anywhere else they would collide. Can the
speeds be chosen so that no collision ever happens?

The track has length one, so at time `t` horse `i` is at position `v i * t`
modulo one, and the starting point is the class of zero. Two horses are at the
same point exactly when the difference of their positions is an integer. The
statement says that for every number n of horses the speeds can be chosen (positive and pairwise distinct)
so that whenever two distinct horses meet, they meet at the starting point.

Corrected statement, following issue 202087: the question asks whether there is a solution for any number
of horses, so the fixed number 9 is replaced by an arbitrary n. The corrected statement is true; see the
proof file.
-/

namespace OMA.S_mo_366028

theorem main : ∀ n : ℕ,
    ∃ v : Fin n → ℝ, Function.Injective v ∧ (∀ i, 0 < v i) ∧
      ∀ i j, i ≠ j → ∀ t : ℝ, 0 ≤ t →
        (∃ k : ℤ, v i * t - v j * t = k) → ∃ m : ℤ, v i * t = m := by
  sorry

end OMA.S_mo_366028
