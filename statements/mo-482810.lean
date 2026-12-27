import Mathlib
/-! Source: https://mathoverflow.net/questions/482810
Formalization credit: @brownjasonlee. Semiaxes a are the singular values
of the invertible map. The centers have coordinates (aᵢ xᵢ) for x in the
unit ball. We pack open translates of the unit ball, so tangency is allowed
and center separation is at least 2. Each test uses a finite integer grid.

Corrected statement, following issue 236312: a third part is added to `main`, the exact packing number of a
ball of radius s with 1 ≤ s < sqrt 2: m points are feasible if and only if m ≤ d + 1 and m (2 - s²) ≤ 2, that
is, M = min(d + 1, floor(1 + s² / (2 - s²))). The value is from a comment by ckpxgfnksd-max in that issue.
General ellipsoids are still not characterized.
-/
namespace OMA.S_mo_482810
noncomputable section
def lengthsq {d : ℕ} (x : Fin d → ℝ) := ∑ i, (x i)^2
def dsq {d : ℕ} (a x y : Fin d → ℝ) := ∑ i, (a i)^2*(x i-y i)^2
def feasible {d : ℕ} (a : Fin d → ℝ) (m : ℕ) : Prop :=
  ∃ x : Fin m → Fin d → ℝ, (∀ j, lengthsq (x j) ≤ 1) ∧
    ∀ j l, j ≠ l → 4 ≤ dsq a (x j) (x l)
def decode {d : ℕ} (k : ℕ) (z : Fin d → ℤ) (i : Fin d) : ℝ := (z i:ℝ)/(k+1)
def grid {d : ℕ} (a : Fin d → ℝ) (m k : ℕ) : Prop :=
  ∃ z : Fin m → Fin d → ℤ,
    (∀ j i, |z j i| ≤ (k+1:ℕ)) ∧ (∀ j, lengthsq (decode k (z j)) ≤ 1) ∧
    ∀ j l, j ≠ l → 4 ≤ dsq a (decode k (z j)) (decode k (z l)) +
      8 * lengthsq a / (k+1)
theorem main :
    (∀ (d : ℕ) (a : Fin d → ℝ) (m : ℕ),
      (feasible a m ↔ ∀ k, grid a m k) ∧
      (∀ R : ℝ, (∀ i, |a i| ≤ R) → feasible a m → (m:ℝ)*(2-R^2) ≤ 2)) ∧
    ∀ (d m : ℕ) (s : ℝ), 1 ≤ s → s ^ 2 < 2 →
      (feasible (fun _ : Fin d => s) m ↔ m ≤ d + 1 ∧ (m : ℝ) * (2 - s ^ 2) ≤ 2) := by sorry
end
end OMA.S_mo_482810
