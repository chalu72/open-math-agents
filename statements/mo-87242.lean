import Mathlib
/-! # Lemma of Hironaka in Hartshorne III.9.12
https://mathoverflow.net/questions/87242

Work on the special fibre: R is the base quotient A/(t), and S is the quotient of the normalization by t. The common generic fibre must be nonzero.

Corrected statement, following issue 334564: R is a noetherian local ring, as in Hartshorne's lemma, where the hypothesis at
the maximal ideal was the conclusion itself. The localizations of S are assumed to be domains only at the primes of R other
than the maximal ideal m, and the closed point is controlled by the hypothesis that m is not an associated prime of the
R-module S (the depth condition of the argument on the page).
-/
namespace OMA.S_mo_87242
theorem main : ∀ (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing R] [IsNoetherianRing R]
    (p : Ideal R) [p.IsPrime] (hp : ∀ q : Ideal R, q.IsPrime → p ≤ q),
    Nontrivial (Localization (p.primeCompl.map (algebraMap R S))) →
    IsLocalRing.maximalIdeal R ∉ associatedPrimes R S →
    (∀ (q : Ideal R) [q.IsPrime], q ≠ IsLocalRing.maximalIdeal R →
      IsDomain (Localization (q.primeCompl.map (algebraMap R S)))) → IsDomain S := by sorry
end OMA.S_mo_87242
