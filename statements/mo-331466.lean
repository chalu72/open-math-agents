import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic

/-!
# Zudilin's identity A_n = B_n from Apéry's theorem

For every positive integer n, let
R_n(t) = ((∏_{k=1}^n (t - k)) / (∏_{k=0}^n (t + k)))^2.
Then A_n = ∑_{t ≥ 1} R'_n(t) equals
B_n = ∑_{t ≥ 1} (n!)^2 * (2t + n) * (∏_{k=1}^n (t - k)) * (∏_{k=1}^n (t + n + k)) / (∏_{k=0}^n (t + k))^4.

Source: https://mathoverflow.net/questions/331466

Corrected statement: `main` states `A n = -B n`. In Zudilin's paper the left-hand side is minus the sum of
the derivatives, `−∑_{t ≥ 1} R'_n(t) = B_n`; the definitions `A` and `B` are unchanged here.
-/

namespace OMA.S_mo_331466

/-- Zudilin's rational function R_n(t). -/
noncomputable def R (n : ℕ) (t : ℝ) : ℝ :=
  ((∏ k ∈ Finset.Icc 1 n, (t - (k : ℝ))) / (∏ k ∈ Finset.range (n + 1), (t + (k : ℝ)))) ^ 2

/-- The series A_n = ∑_{t ≥ 1} R'_n(t). -/
noncomputable def A (n : ℕ) : ℝ :=
  ∑' t : ℕ, deriv (R n) ((t + 1 : ℕ) : ℝ)

/-- The series B_n in Zudilin's identity. -/
noncomputable def B (n : ℕ) : ℝ :=
  ∑' t : ℕ,
    let x : ℝ := ((t + 1 : ℕ) : ℝ)
    (((n.factorial : ℝ) ^ 2) * (2 * x + (n : ℝ)) *
      (∏ k ∈ Finset.Icc 1 n, (x - (k : ℝ))) *
      (∏ k ∈ Finset.Icc 1 n, (x + (n : ℝ) + (k : ℝ)))) /
      ((∏ k ∈ Finset.range (n + 1), (x + (k : ℝ))) ^ 4)

theorem main : ∀ n : ℕ, 0 < n → A n = -B n := by
  sorry

end OMA.S_mo_331466

