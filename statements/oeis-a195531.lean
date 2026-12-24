import Mathlib

/-!
# OEIS A195531 — primitive Pythagorean hypotenuses from convergents to 2 + sqrt(3)
Source: https://oeis.org/A195531
Related: https://oeis.org/A195499 and https://oeis.org/A195503

The entry's construction (program of P. Moses in A195499 with r = sqrt(3)): take the n-th convergent p/q of
r + sqrt(1 + r^2) = 2 + sqrt(3) = [3; 1, 2, 1, 2, ...], that is 3/1, 4/1, 11/3, 15/4, ..., reduce the fraction
(p^2 - q^2)/(2*p*q) = b/a to lowest terms, and output the hypotenuse sqrt(a^2 + b^2) of the primitive triple,
which is (p^2 + q^2)/gcd(p^2 - q^2, 2*p*q): 5, 17, 65, 241, 901, ...
Putting a(0)=0 expresses the published OGF with zero constant term.

Corrected statement, following issue 316791: the sequence is defined by the entry's own construction (convergents
of 2 + sqrt(3), reduction of (p^2 - q^2)/(2*p*q) by the gcd), in place of the hard-coded two-step recurrence and the
two already reduced quadratic forms; the header is adjusted accordingly. `a` and `main` are unchanged. In this form
Barker's conjecture is still true; see the proof file.
-/
namespace OMA.S_oeis_a195531

abbrev Pair := ℤ × ℤ

/-- Consecutive convergents p/q of 2 + √3 = [3; 1, 2, 1, 2, ...]: `conv n` is (convergent n-1, convergent n),
starting from the formal convergent 1/0 and 3/1. -/
def conv : ℕ → Pair × Pair
  | 0 => ((1, 0), (3, 1))
  | n+1 =>
    let z := conv n
    let c : ℤ := if n % 2 = 0 then 1 else 2
    (z.2, (c * z.2.1 + z.1.1, c * z.2.2 + z.1.2))
/-- Hypotenuse of the reduced triple of p/q: (p² + q²) / gcd(p² − q², 2pq). -/
def hyp (z : Pair) : ℤ := (z.1^2 + z.2^2) / (Int.gcd (z.1^2 - z.2^2) (2 * z.1 * z.2) : ℤ)
def b (n : ℕ) : ℤ := hyp (conv n).2
def a (n : ℕ) : ℤ := if n=0 then 0 else b (n-1)

open PowerSeries in
theorem main :
  (∀ n : ℕ, a (n+4)=3 * a (n+3)+3 * a (n+2)-a (n+1)) ∧
  ((1-3*X-3*X^2+X^3)*mk a : ℤ⟦X⟧) =
     X*(5+2*X-X^2) := by
  sorry

end OMA.S_oeis_a195531
