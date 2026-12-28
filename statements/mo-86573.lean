import Mathlib

/-!
# MathOverflow 86573: Minimal polynomials of trigonometric sums and divisibility by p

Source: https://mathoverflow.net/questions/86573
Credit: Sudharsan Rajendiran

For an odd prime `p` and integers `a_j, b_j, c_j` put
`x_0 = ∑_{j=0}^{p-1} (a_j √p cos(jπ/p) + b_j sin(jπ/p) + c_j tan(jπ/p))`. The asker conjectures, with
numerical evidence, that `p` divides all coefficients of the minimal polynomial `f` of `x_0` except the
leading one. We state this. The second part of `main` states the generalization the question also proposes:
the same divisibility with `jπ/p` replaced by `jπ/p^r` and the sum taken over `j = 0, …, p^r - 1` (`x0r`), for
every `r`.

Conventions: as in the question (where the minimal polynomial of `sin(jπ/p)` is given with a non-unit
leading coefficient), `f` is the minimal polynomial over `ℤ`: a primitive integer polynomial vanishing at
`x_0` whose degree is that of `minpoly ℚ x_0`; this determines `f` up to sign.

Corrected statement, following issue 345459: the generalisation to p^r stated in the question was not covered.
`main` keeps the case of p and adds the same divisibility with jπ/p^r and the sum over j < p^r, for every r.
-/

namespace OMA.S_mo_86573

/-- The trigonometric sum `x_0` of the question. -/
noncomputable def x0 (p : ℕ) (a b c : ℕ → ℤ) : ℝ :=
  ∑ j ∈ Finset.range p, ((a j : ℝ) * Real.sqrt p * Real.cos (j * Real.pi / p) +
    (b j : ℝ) * Real.sin (j * Real.pi / p) + (c j : ℝ) * Real.tan (j * Real.pi / p))

noncomputable def x0r (p r : ℕ) (a b c : ℕ → ℤ) : ℝ := ∑ j ∈ Finset.range (p ^ r), ((a j : ℝ) * Real.sqrt p * Real.cos (j * Real.pi / (p ^ r : ℕ)) + (b j : ℝ) * Real.sin (j * Real.pi / (p ^ r : ℕ)) + (c j : ℝ) * Real.tan (j * Real.pi / (p ^ r : ℕ)))


theorem main : (∀ p : ℕ, p.Prime → p ≠ 2 → ∀ a b c : ℕ → ℤ, ∀ f : Polynomial ℤ, f.IsPrimitive →
      Polynomial.aeval (x0 p a b c) f = 0 → f.natDegree = (minpoly ℚ (x0 p a b c)).natDegree →
        ∀ i < f.natDegree, (p : ℤ) ∣ f.coeff i) ∧ (∀ p : ℕ, p.Prime → p ≠ 2 → ∀ r : ℕ, ∀ a b c : ℕ → ℤ, ∀ f : Polynomial ℤ, f.IsPrimitive → Polynomial.aeval (x0r p r a b c) f = 0 → f.natDegree = (minpoly ℚ (x0r p r a b c)).natDegree → ∀ i < f.natDegree, (p : ℤ) ∣ f.coeff i) := by
  sorry

end OMA.S_mo_86573
