import OMAStatements.S_mo_379877

import Mathlib

/-!
# The root set is closed neither under products nor under sums

p/q is a root of q X - p, so 2/3 and 3/2 are in the set. If a reduced fraction m/n is a root of an integer
polynomial, n divides the leading coefficient (rational root theorem). The leading coefficient of a nonzero
polynomial with allowed coefficients is ± a prime, which is divisible neither by 9 nor by 6. So
4/9 = (2/3) * (2/3) and 13/6 = 2/3 + 3/2 are not in the set.
-/

namespace Mo379877Corrected
open OMA.S_mo_379877

theorem p428_mem (p q : ℕ) (hp : p.Prime) (hq : q.Prime) : InP ((p : ℂ) / (q : ℂ)) := by
  refine ⟨Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C (p : ℤ), ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun f => Polynomial.coeff f 1) h
    simp only [map_natCast, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
        Polynomial.coeff_natCast_ite,
      ↓reduceIte, one_ne_zero, CharP.cast_eq_zero, sub_zero, Polynomial.coeff_zero,
      Int.natCast_eq_zero] at h1
    exact hq.ne_zero h1
  · intro i
    by_cases h0 : i = 0
    · subst h0
      right
      refine ⟨p, hp, Or.inr ?_⟩
      simp only [map_natCast, Polynomial.coeff_sub, Polynomial.mul_coeff_zero,
          Polynomial.coeff_natCast_ite,
        ↓reduceIte, Polynomial.coeff_X_zero, mul_zero, zero_sub]
    · by_cases h1 : i = 1
      · subst h1
        right
        refine ⟨q, hq, Or.inl ?_⟩
        simp only [map_natCast, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
            Polynomial.coeff_natCast_ite,
          ↓reduceIte, one_ne_zero, CharP.cast_eq_zero, sub_zero]
      · left
        simp only [map_natCast, Polynomial.coeff_sub, Polynomial.coeff_natCast_mul,
            Polynomial.coeff_X,
          Ne.symm h1, ↓reduceIte, mul_zero, Polynomial.coeff_natCast_ite, h0, CharP.cast_eq_zero,
          sub_self]
  · have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    simp only [map_natCast, Polynomial.aeval_sub, map_mul, Polynomial.aeval_X]
    field_simp
    ring

theorem p428_den (m n : ℤ) (hn : n ≠ 0) (hc : IsCoprime n m) (f : Polynomial ℤ)
    (hf : Polynomial.aeval ((m : ℂ) / (n : ℂ)) f = 0) : n ∣ f.leadingCoeff := by
  have hQ : Polynomial.aeval ((m : ℚ) / (n : ℚ)) f = 0 := by
    have hcast : ((m : ℂ) / (n : ℂ)) = algebraMap ℚ ℂ ((m : ℚ) / (n : ℚ)) := by
      simp only [map_div₀, map_intCast]
    rw [hcast, Polynomial.aeval_algebraMap_apply] at hf
    exact (algebraMap ℚ ℂ).injective (by rw [hf, map_zero])
  have h1 : ((IsFractionRing.den ℤ ((m : ℚ) / (n : ℚ)) : ℤ)) ∣ f.leadingCoeff :=
    den_dvd_of_is_root hQ
  have h2 := IsFractionRing.mk'_num_den' ℤ ((m : ℚ) / (n : ℚ))
  have hden : ((IsFractionRing.den ℤ ((m : ℚ) / (n : ℚ)) : ℤ)) ≠ 0 :=
    nonZeroDivisors.coe_ne_zero _
  have hnq : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hdq : ((IsFractionRing.den ℤ ((m : ℚ) / (n : ℚ)) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hden
  have h3 : IsFractionRing.num ℤ ((m : ℚ) / (n : ℚ)) * n =
      m * (IsFractionRing.den ℤ ((m : ℚ) / (n : ℚ)) : ℤ) := by
    have h4 : ((IsFractionRing.num ℤ ((m : ℚ) / (n : ℚ)) : ℤ) : ℚ) * (n : ℚ) =
        (m : ℚ) * ((IsFractionRing.den ℤ ((m : ℚ) / (n : ℚ)) : ℤ) : ℚ) := by
      have h5 : ((IsFractionRing.num ℤ ((m : ℚ) / (n : ℚ)) : ℤ) : ℚ) /
          ((IsFractionRing.den ℤ ((m : ℚ) / (n : ℚ)) : ℤ) : ℚ) = (m : ℚ) / (n : ℚ) := h2
      rw [div_eq_div_iff hdq hnq] at h5
      exact h5
    exact_mod_cast h4
  have h6 : n ∣ m * (IsFractionRing.den ℤ ((m : ℚ) / (n : ℚ)) : ℤ) := ⟨_, by rw [← h3, mul_comm]⟩
  exact (hc.dvd_of_dvd_mul_left h6).trans h1

theorem p428_not (m n : ℤ) (hn0 : n ≠ 0) (hc : IsCoprime n m)
    (hn : ∀ p : ℕ, p.Prime → ¬ (n ∣ (p : ℤ))) : ¬ InP ((m : ℂ) / (n : ℂ)) := by
  rintro ⟨f, hf0, hall, hroot⟩
  have hd := p428_den m n hn0 hc f hroot
  have hl : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  rcases hall f.natDegree with h | ⟨p, hp, h | h⟩
  · exact hl h
  · rw [Polynomial.leadingCoeff, h] at hd
    exact hn p hp hd
  · rw [Polynomial.leadingCoeff, h] at hd
    exact hn p hp ((dvd_neg).mp hd)

theorem p428_nine (p : ℕ) (hp : p.Prime) : ¬ ((9 : ℤ) ∣ (p : ℤ)) := by
  intro h
  have h9 : 9 ∣ p := by exact_mod_cast h
  have h3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (dvd_trans (by norm_num) h9)).symm
  subst h3
  omega

theorem p428_six (p : ℕ) (hp : p.Prime) : ¬ ((6 : ℤ) ∣ (p : ℤ)) := by
  intro h
  have h6 : 6 ∣ p := by exact_mod_cast h
  have h2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (dvd_trans (by norm_num) h6)).symm
  subst h2
  omega

end Mo379877Corrected

open OMA.S_mo_379877 Mo379877Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_379877.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q hp hq
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    refine ⟨-(p : ℤ), (q : ℤ), Or.inr ⟨p, hp, Or.inr rfl⟩, Or.inr ⟨q, hq, Or.inl rfl⟩,
      Int.natCast_ne_zero.mpr hq.ne_zero, ?_⟩
    push_cast
    field_simp
    ring
  · refine ⟨((2 : ℕ) : ℂ) / ((3 : ℕ) : ℂ), ((2 : ℕ) : ℂ) / ((3 : ℕ) : ℂ),
      p428_mem 2 3 Nat.prime_two Nat.prime_three, p428_mem 2 3 Nat.prime_two Nat.prime_three, ?_⟩
    have h := p428_not 4 9 (by norm_num) (by norm_num) p428_nine
    have e : ((2 : ℕ) : ℂ) / ((3 : ℕ) : ℂ) * (((2 : ℕ) : ℂ) / ((3 : ℕ) : ℂ)) =
        ((4 : ℤ) : ℂ) / ((9 : ℤ) : ℂ) := by norm_num
    rw [e]
    exact h
  · refine ⟨((2 : ℕ) : ℂ) / ((3 : ℕ) : ℂ), ((3 : ℕ) : ℂ) / ((2 : ℕ) : ℂ),
      p428_mem 2 3 Nat.prime_two Nat.prime_three, p428_mem 3 2 Nat.prime_three Nat.prime_two, ?_⟩
    have h := p428_not 13 6 (by norm_num) (by norm_num) p428_six
    have e : ((2 : ℕ) : ℂ) / ((3 : ℕ) : ℂ) + (((3 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) =
        ((13 : ℤ) : ℂ) / ((6 : ℤ) : ℂ) := by norm_num
    rw [e]
    exact h
