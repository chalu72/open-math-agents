import Mathlib

/-!
# Polynomial invariants of skew 4×4 matrices under M ↦ BMBᵀ are polynomials in the Pfaffian

The question asks about invariants of the action M ↦ BMBᵀ of SL₄(ℤ) on 4×4 skew
matrices. Here a polynomial p in the six entries a,b,c,d,e,f (variables 0..5) is called
invariant if its value at the entries of B M Bᵀ equals its value at the entries of M for
every integral B of determinant 1 and every integral skew M; every such p is a polynomial
in the Pfaffian af-be+cd. The second statement of the question (pairs of matrices) is not
stated here.

Source: https://mathoverflow.net/questions/100844
Formalization: AI-generated with Codex, submitted by @Genbox.

Corrected statement, following issue 380861: `main` quantifies over all polynomials invariant under the full
action and says that each is a polynomial in the Pfaffian, instead of checking that one family of shears
preserves the Pfaffian. The statement is true; see the proof file.
-/

namespace OMA.S_mo_100844

def skew (a b c d e f : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0,a,b,c; -a,0,d,e; -b,-d,0,f; -c,-e,-f,0]

def pf (M : Matrix (Fin 4) (Fin 4) ℤ) : ℤ :=
  M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2

theorem main : ∀ p : MvPolynomial (Fin 6) ℤ,
    (∀ B : Matrix (Fin 4) (Fin 4) ℤ, B.det = 1 → ∀ a b c d e f : ℤ,
      MvPolynomial.eval (fun i : Fin 6 =>
          ![(B * skew a b c d e f * B.transpose) 0 1, (B * skew a b c d e f * B.transpose) 0 2,
            (B * skew a b c d e f * B.transpose) 0 3, (B * skew a b c d e f * B.transpose) 1 2,
            (B * skew a b c d e f * B.transpose) 1 3, (B * skew a b c d e f * B.transpose) 2 3] i) p =
        MvPolynomial.eval ![a, b, c, d, e, f] p) →
    ∃ g : Polynomial ℤ, p = Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 5 -
      MvPolynomial.X 1 * MvPolynomial.X 4 + MvPolynomial.X 2 * MvPolynomial.X 3 : MvPolynomial (Fin 6) ℤ) g := by sorry

end OMA.S_mo_100844