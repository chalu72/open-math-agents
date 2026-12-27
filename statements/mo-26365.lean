import Mathlib

/-! Source: https://mathoverflow.net/questions/26365

Corrected statement, following issue 201112: the hypothesis is strict row diagonal dominance, the criterion the
question asks about, in place of convergence of the unprojected Jacobi iteration from every start (with that
hypothesis `main` is false). Dominance implies a nonzero diagonal, so that hypothesis is dropped. The corrected
statement is true; see the proof file.
-/

open Filter Topology

namespace OMA.S_mo_26365

noncomputable def jacobi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (b i - ∑ j ∈ Finset.univ.erase i, A i j * x j) / A i i

def projection {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun i => max (x i) 0

def convergesFrom {n : ℕ} (step : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ y : Fin n → ℝ, Tendsto (fun k : ℕ => step^[k] x) atTop (𝓝 y)

/-- Does strict row diagonal dominance, the convergence criterion of ordinary Jacobi iteration, carry
over to Jacobi iteration with a coordinatewise projection onto the orthant? -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ),
    (∀ i, ∑ j ∈ Finset.univ.erase i, |A i j| < |A i i|) →
    ∀ x, (∀ i, 0 ≤ x i) → convergesFrom (projection ∘ jacobi A b) x := by sorry

end OMA.S_mo_26365
