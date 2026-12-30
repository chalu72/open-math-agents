import Mathlib

/-!
# Uniform upper bound on the fiber lengths of `(A^n)^d -> Sym^d(A^n)`

Source: https://mathoverflow.net/questions/299860

For any field `k` and natural numbers `n, d`, the canonical morphism
`(A_k^n)^d -> Sym^d(A_k^n)` corresponds to the inclusion of the `S_d`-invariant
subalgebra `R = k[x_{i,j}]^{S_d}` into `A = k[x_{i,j}]`. Over every point
`p` of `Spec R` with residue field `κ(p)`, the scheme-theoretic fiber has
coordinate ring `A ⊗_R κ(p)`. Because each coordinate `x_{i,j}` satisfies the
monic degree-`d` polynomial `∏_r (T - x_{r,j}) ∈ R[T]`, sequential monic
factorization produces `(d!)^n` spanning monomials for `A` over `R`, yielding
the characteristic-independent upper bound `(d!)^n` on both the residue-field
dimension and the module length of every fiber.

Supplemented statement, following issue 232092: the statement gave only the elementary bound `(d!)^n`. `main` keeps
that bound and adds the exact maximal fibre length for `d = 2` given in a comment there: `n + 1` when `2 ≠ 0`
and `2 ^ n` when `2 = 0`.
-/

namespace OMA.S_mo_299860

open TensorProduct

noncomputable section

/-- The `S_d`-action by `k`-algebra automorphisms on `k[x_{i,j}]` permuting the `d` factors. -/
def permAction {k : Type} [CommRing k] {n d : ℕ} (σ : Equiv.Perm (Fin d)) :
    MvPolynomial (Fin d × Fin n) k →ₐ[k] MvPolynomial (Fin d × Fin n) k :=
  MvPolynomial.rename (Equiv.prodCongr σ (Equiv.refl (Fin n)))

/-- The `S_d`-invariant subalgebra of `k[x_{i,j}]`, coordinate ring of `Sym^d(A_k^n)`. -/
def Invariants (k : Type) [Field k] (n d : ℕ) :
    Subalgebra k (MvPolynomial (Fin d × Fin n) k) where
  carrier := {f | ∀ σ : Equiv.Perm (Fin d), permAction σ f = f}
  mul_mem' ha hb σ := by simp [ha σ, hb σ]
  one_mem' σ := by simp
  add_mem' ha hb σ := by simp [ha σ, hb σ]
  zero_mem' σ := by simp
  algebraMap_mem' c σ := by simp [permAction]

/-- Coordinate ring of the scheme-theoretic fiber of `(A_k^n)^d -> Sym^d(A_k^n)` over `p`. -/
abbrev Fiber (k : Type) [Field k] (n d : ℕ) (p : PrimeSpectrum (Invariants k n d)) : Type :=
  p.asIdeal.ResidueField ⊗[Invariants k n d] (MvPolynomial (Fin d × Fin n) k)

/-- Both the residue-field dimension and the ring length of every fiber are bounded by `(d!)^n`
(first part, the earlier statement). Added: for `d = 2` and `2 ≠ 0` every fiber has dimension and
length at most `n + 1` and some fiber has length exactly `n + 1`; for `d = 2` and `2 = 0` some fiber
has length exactly `2 ^ n` (which is the bound `(2!)^n` of the first part). -/
theorem main :
    (∀ (k : Type) [Field k] (n d : ℕ) (p : PrimeSpectrum (Invariants k n d)),
      Module.Finite p.asIdeal.ResidueField (Fiber k n d p) ∧
      Module.finrank p.asIdeal.ResidueField (Fiber k n d p) ≤ (Nat.factorial d) ^ n ∧
      Module.length (Fiber k n d p) (Fiber k n d p) ≤ ((Nat.factorial d) ^ n : ℕ∞)) ∧
    (∀ (k : Type) [Field k] (n : ℕ), (2 : k) ≠ 0 →
      (∀ p : PrimeSpectrum (Invariants k n 2),
        Module.finrank p.asIdeal.ResidueField (Fiber k n 2 p) ≤ n + 1 ∧
        Module.length (Fiber k n 2 p) (Fiber k n 2 p) ≤ ((n + 1 : ℕ) : ℕ∞)) ∧
      ∃ p : PrimeSpectrum (Invariants k n 2),
        Module.length (Fiber k n 2 p) (Fiber k n 2 p) = ((n + 1 : ℕ) : ℕ∞)) ∧
    (∀ (k : Type) [Field k] (n : ℕ), (2 : k) = 0 →
      ∃ p : PrimeSpectrum (Invariants k n 2),
        Module.length (Fiber k n 2 p) (Fiber k n 2 p) = ((2 ^ n : ℕ) : ℕ∞)) := by
  sorry

end

end OMA.S_mo_299860
