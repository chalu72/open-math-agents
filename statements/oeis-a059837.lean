import Mathlib.Data.Nat.Choose.Basic

/-!
# The recurrence for the diagonal of A059836

The OEIS offset is one, and the entry gives a(j+1) as j! times the central
binomial coefficient in row j. This is recorded below as diagonal j.
Setting n=t+3 in the printed recurrence includes the first admissible index,
where a(n-2)=a(1). The zero-offset interpretation can be checked separately.

Source: https://oeis.org/A059837 (R. J. Mathar's conjecture)
Credit: @KoaOkano

Corrected statement: n = t + 2, i.e. the recurrence is read with the terms indexed from 0
(a(n) = n! * binomial(n, floor(n/2))). The maintainers' review (content/open_review.json, flagged)
records that Mathar's recurrence holds in that indexing and fails at every index with offset 1.
-/

namespace OMA.S_oeis_a059837

def diagonal (j : ℕ) : ℤ := (j.factorial : ℤ)*(j.choose (j/2) : ℤ)

theorem main : ∀ t : ℕ, let n : ℤ := (t : ℤ)+2;
    (n+1)*diagonal (t+2) - 2*n*diagonal (t+1) - 4*n*(n-1)^2*diagonal t = 0 := by
  sorry

end OMA.S_oeis_a059837
