import OMAStatements.S_mo_87242

import Mathlib

/-!
# MathOverflow 87242 (Hartshorne III.9.12, the step at the closed point)

Let q = ann(y) be an associated prime of the R-module S. Then q ≠ m, so S_q is a domain, and y/1 ≠ 0 there. For r ∈ q,
(r/1)(y/1) = 0, hence r/1 = 0, i.e. u·r lies in the kernel of R → S for some u ∉ q. The kernel is contained in p because
S_p ≠ 0, and u ∉ p, so r ∈ p. Thus every associated prime equals p. Since R is noetherian, the annihilator of every nonzero
element of S lies in an associated prime, so S → S_p is injective; p ≠ m, S_p is a domain, and so is S.
-/

namespace Mo87242Corrected
open OMA.S_mo_87242

/-- The kernel of `R → S` lies in `p` as soon as the localization of `S` at `p` is non-zero. -/
theorem p239_ker_le {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (p : Ideal R) [p.IsPrime]
    (hnt : Nontrivial (Localization (p.primeCompl.map (algebraMap R S))))
    (a : R) (ha : algebraMap R S a = 0) : a ∈ p := by
  by_contra hap
  have hmem : (0 : S) ∈ p.primeCompl.map (algebraMap R S) := ⟨a, hap, ha⟩
  have hu := IsLocalization.map_units (Localization (p.primeCompl.map (algebraMap R S)))
    (⟨0, hmem⟩ : p.primeCompl.map (algebraMap R S))
  simp only [map_zero] at hu
  exact not_isUnit_zero hu

/-- Every associated prime of the `R`-module `S` equals `p`. -/
theorem p239_ass_eq {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing R]
    [IsNoetherianRing R] (p : Ideal R) [p.IsPrime] (hp : ∀ q : Ideal R, q.IsPrime → p ≤ q)
    (hnt : Nontrivial (Localization (p.primeCompl.map (algebraMap R S))))
    (hm : IsLocalRing.maximalIdeal R ∉ associatedPrimes R S)
    (hd : ∀ (q : Ideal R) [q.IsPrime], q ≠ IsLocalRing.maximalIdeal R →
      IsDomain (Localization (q.primeCompl.map (algebraMap R S))))
    (q : Ideal R) (hq : IsAssociatedPrime q S) : q = p := by
  have hqm : q ≠ IsLocalRing.maximalIdeal R := fun h => hm (h ▸ hq)
  obtain ⟨hqp, y, hy⟩ := isAssociatedPrime_iff.mp hq
  have := hqp
  have := hd q hqm
  refine le_antisymm ?_ (hp q hqp)
  intro r hr
  have hry : r • y = 0 := by
    rw [hy, Submodule.mem_colon_singleton, Submodule.mem_bot] at hr
    exact hr
  have h1 : algebraMap S (Localization (q.primeCompl.map (algebraMap R S))) (algebraMap R S r) *
      algebraMap S (Localization (q.primeCompl.map (algebraMap R S))) y = 0 := by
    rw [← map_mul, ← Algebra.smul_def, hry, map_zero]
  have h2 : algebraMap S (Localization (q.primeCompl.map (algebraMap R S))) y ≠ 0 := by
    intro h0
    obtain ⟨⟨_, u, hu, rfl⟩, hm0⟩ := (IsLocalization.map_eq_zero_iff
      (q.primeCompl.map (algebraMap R S)) (Localization (q.primeCompl.map (algebraMap R S))) y).mp h0
    apply hu
    rw [hy, SetLike.mem_coe, Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def]
    exact hm0
  have h3 := (mul_eq_zero.mp h1).resolve_right h2
  obtain ⟨⟨_, u, hu, rfl⟩, hm0⟩ := (IsLocalization.map_eq_zero_iff
    (q.primeCompl.map (algebraMap R S)) (Localization (q.primeCompl.map (algebraMap R S)))
    (algebraMap R S r)).mp h3
  have hur : u * r ∈ p := p239_ker_le p hnt _ (by rw [map_mul]; exact hm0)
  exact (Ideal.IsPrime.mem_or_mem inferInstance hur).resolve_left (fun hup => hu (hp q hqp hup))

end Mo87242Corrected

open OMA.S_mo_87242 Mo87242Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_87242.main := by
  intro R S _ _ _ _ _ p _ hp hnt hm hd
  have h10 : (1 : S) ≠ 0 := by
    intro h
    have h1p : (1 : R) ∈ p := p239_ker_le p hnt 1 (by rw [map_one]; exact h)
    exact (Ideal.ne_top_iff_one p).mp Ideal.IsPrime.ne_top' h1p
  obtain ⟨P, hP, _⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R (1 : S) h10
  have hPp : P = p := p239_ass_eq p hp hnt hm hd P hP
  have hpm : p ≠ IsLocalRing.maximalIdeal R := fun h => hm (h ▸ hPp ▸ hP)
  have := hd p hpm
  have hinj : Function.Injective
      (algebraMap S (Localization (p.primeCompl.map (algebraMap R S)))) := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    by_contra hs0
    obtain ⟨⟨_, u, hu, rfl⟩, hm0⟩ := (IsLocalization.map_eq_zero_iff
      (p.primeCompl.map (algebraMap R S)) (Localization (p.primeCompl.map (algebraMap R S))) s).mp hs
    obtain ⟨Q, hQ, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R s hs0
    have hQp : Q = p := p239_ass_eq p hp hnt hm hd Q hQ
    apply hu
    rw [← hQp]
    apply hle
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def]
    exact hm0
  exact Function.Injective.isDomain
    (algebraMap S (Localization (p.primeCompl.map (algebraMap R S)))) hinj
