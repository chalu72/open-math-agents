import Mathlib

namespace OMA.S_mo_453178

def IsRealAlgebraic {n : ℕ} (G : Subgroup (GL (Fin n) ℝ)) : Prop :=
  ∃ p : MvPolynomial (Fin n × Fin n) ℝ, ∀ x : GL (Fin n) ℝ,
    x ∈ G ↔ MvPolynomial.eval (fun ij => (x : Matrix (Fin n) (Fin n) ℝ) ij.1 ij.2) p = 0

/-- Corrected statement, following issue 378034: the original `main` was the case n = 1 (subgroups of `ℝˣ`, one
polynomial in one variable). Here G and H are subgroups of GL(n, ℝ) for every n, `IsRealAlgebraic` uses a polynomial
in the n² matrix entries, and H is required to be normal in G, as in the definition on the problem page
(H(ℝ) is a cocompact normal subgroup of G). This statement is true; see the proof file. -/
theorem main : ∀ (n : ℕ) (G : Subgroup (GL (Fin n) ℝ)),
    (∃ H : Subgroup (GL (Fin n) ℝ), IsRealAlgebraic H ∧ H ≤ G ∧ (H.subgroupOf G).Normal ∧
      CompactSpace (G ⧸ H.subgroupOf G)) →
    IsRealAlgebraic G := by
  sorry

end OMA.S_mo_453178
