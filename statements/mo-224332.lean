import Mathlib

/-!
# An eigenvalue inequality for regular graphs

Source: https://mathoverflow.net/questions/224332

Let `G` be a connected `k`-regular graph on `n` vertices which is not complete. Let `θ` be the
second largest eigenvalue of the adjacency matrix of `G` and `τ` its smallest eigenvalue. Then
`θ ≥ k (n + τ - k) / (τ - n τ - k)`, with equality if and only if `G` is strongly regular (the second part of
`main`; strongly regular as in Mathlib: `G.IsSRGWith n k ℓ μ` for some `ℓ`, `μ`).

The eigenvalues are listed with multiplicity in decreasing order as `lam 0 ≥ lam 1 ≥ ⋯ ≥
lam (n - 1)`, that is `lam` is antitone and the roots of the characteristic polynomial of the
adjacency matrix, with multiplicity, are the values of `lam`; so `θ = lam 1` and
`τ = lam (n - 1)`.

Corrected statement, following issue 163898: the question's clause "with equality if and only if G is strongly
regular" was left out. `main` keeps the inequality and adds the equality characterisation.
-/

namespace OMA.S_mo_224332

theorem main :
    (∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsRegularOfDegree k → G.Connected → G ≠ ⊤ →
      ∀ (lam : Fin n → ℝ), Antitone lam →
        (G.adjMatrix ℝ).charpoly.roots = Multiset.map lam Finset.univ.val →
        ∀ (h1 : 1 < n),
          (k : ℝ) * (n + lam ⟨n - 1, by omega⟩ - k) /
              (lam ⟨n - 1, by omega⟩ - n * lam ⟨n - 1, by omega⟩ - k) ≤ lam ⟨1, h1⟩) ∧
    (∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsRegularOfDegree k → G.Connected → G ≠ ⊤ →
      ∀ (lam : Fin n → ℝ), Antitone lam →
        (G.adjMatrix ℝ).charpoly.roots = Multiset.map lam Finset.univ.val →
        ∀ (h1 : 1 < n),
          ((k : ℝ) * (n + lam ⟨n - 1, by omega⟩ - k) /
              (lam ⟨n - 1, by omega⟩ - n * lam ⟨n - 1, by omega⟩ - k) = lam ⟨1, h1⟩ ↔
            ∃ ℓ μ : ℕ, G.IsSRGWith n k ℓ μ)) := by
  sorry

end OMA.S_mo_224332
