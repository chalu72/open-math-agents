import Mathlib

/-!
# The limit conjecture for the factorial triangle A140356

Source: https://oeis.org/A140356
Credit: @etaubman

The conjecture is stated in the form sum 1/C(n,m) - (1/e) sum 1/T(n,m) -> 0.

Corrected statement: `summand` subtracts `1 / (e * T(n,m))` instead of `T(n,m)` itself. The current formula line
of the entry, read literally, is trivially false (the row sums tend to minus infinity); the conjecture of the authors is
lim (sum_{m=0..n} 1/C(n,m) - (1/e) sum_{m=0..n} 1/T(n,m)) = 0, which is what `main` now says.
-/

namespace OMA.S_oeis_a140356

open Filter Topology

def triangle (n m : ℕ) : ℕ :=
  if m ≤ n / 2 then m.factorial else (n - m).factorial

noncomputable def summand (n m : ℕ) : ℝ :=
  1 / (n.choose m : ℝ) - 1 / (Real.exp 1 * (triangle n m : ℝ))

noncomputable def rowSum (n : ℕ) : ℝ := ∑ m ∈ Finset.range (n + 1), summand n m

def conjecture : Prop := Tendsto rowSum atTop (𝓝 0)

theorem main : conjecture := by
  sorry

end OMA.S_oeis_a140356
