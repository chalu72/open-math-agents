import OMAStatements.S_mo_86573

import Mathlib

/-!
# MO 86573: divisibility of the minimal polynomial, for p^r

Let O be the ring of algebraic integers in ℂ and J the radical of pO. For ω with ω^(p^r) = 1, ω − 1 ∈ J (binomial expansion
mod p), and √p ∈ J. With E = exp(iθ), θ = jπ/p^r, ω = E²: 2 cos θ = E + E⁻¹, 2 sin θ = −i E⁻¹(ω − 1), tan θ = −i(ω − 1)S with S a
polynomial in ω (1 + ω is a unit). Hence 2·x0 ∈ J, so (2·x0)^n = p·w with w an algebraic integer. If g is monic in ℤ[X] with
g(w) = 0, then H(X) = p^(deg g)·g((2X)^n/p) is in ℤ[X], vanishes at x0, and H ≡ (2X)^(n·deg g) mod p. By Gauss's lemma the
primitive minimal polynomial f divides H in ℤ[X]; mod p, f divides a unit times a power of X and keeps its degree (p odd),
so all non-leading coefficients of f vanish mod p.
-/

namespace Mo86573Corrected
open OMA.S_mo_86573

theorem p502_H (p : ℕ) (x : ℝ) (n : ℕ) (w : ℂ) (hw : IsIntegral ℤ w)
    (hx : (2 * (x : ℂ)) ^ n = (p : ℂ) * w) :
    ∃ (H : Polynomial ℤ) (d : ℕ), Polynomial.aeval x H = 0 ∧
      H.map (Int.castRingHom (ZMod p)) = (Polynomial.C (2 : ZMod p) * Polynomial.X) ^ (n * d) ∧
      H.natDegree ≤ d * n := by
  obtain ⟨g, hg, hgw⟩ := hw
  have hgw' : Polynomial.aeval w g = 0 := hgw
  refine ⟨(Polynomial.scaleRoots g (p : ℤ)).comp ((Polynomial.C (2 : ℤ) * Polynomial.X) ^ n), g.natDegree, ?_, ?_, ?_⟩
  · have h1 : Polynomial.aeval (x : ℂ)
        ((Polynomial.scaleRoots g (p : ℤ)).comp ((Polynomial.C (2 : ℤ) * Polynomial.X) ^ n)) = 0 := by
      rw [Polynomial.aeval_comp]
      have h2 : Polynomial.aeval (x : ℂ) ((Polynomial.C (2 : ℤ) * Polynomial.X) ^ n) = (algebraMap ℤ ℂ (p : ℤ)) * w := by
        rw [map_pow, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast, eq_intCast, Int.cast_ofNat,
          Int.cast_natCast]
        exact hx
      rw [h2]
      exact Polynomial.scaleRoots_aeval_eq_zero hgw'
    have h3 := Polynomial.aeval_algebraMap_apply ℂ x
      ((Polynomial.scaleRoots g (p : ℤ)).comp ((Polynomial.C (2 : ℤ) * Polynomial.X) ^ n))
    rw [Complex.coe_algebraMap, h1] at h3
    exact Complex.ofReal_eq_zero.1 h3.symm
  · have hs : (Polynomial.scaleRoots g (p : ℤ)).map (Int.castRingHom (ZMod p)) = Polynomial.X ^ g.natDegree := by
      ext i
      rw [Polynomial.coeff_map, Polynomial.coeff_scaleRoots, Polynomial.coeff_X_pow]
      rcases lt_trichotomy i g.natDegree with h | h | h
      · rw [if_neg (Nat.ne_of_lt h), map_mul, map_pow]
        have hz : (Int.castRingHom (ZMod p)) (p : ℤ) = 0 := by
          rw [eq_intCast, Int.cast_natCast]
          exact ZMod.natCast_self p
        rw [hz, zero_pow (by omega), mul_zero]
      · rw [if_pos h, h, Nat.sub_self, pow_zero, mul_one]
        have : g.coeff g.natDegree = 1 := hg
        rw [this, map_one]
      · rw [if_neg (Nat.ne_of_gt h), Polynomial.coeff_eq_zero_of_natDegree_lt h, zero_mul, map_zero]
    rw [Polynomial.map_comp, hs, Polynomial.X_pow_comp, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, ← pow_mul, eq_intCast, Int.cast_ofNat]
  · refine le_trans Polynomial.natDegree_comp_le ?_
    rw [Polynomial.natDegree_scaleRoots]
    refine Nat.mul_le_mul_left _ ?_
    refine le_trans Polynomial.natDegree_pow_le ?_
    have h1 : (Polynomial.C (2 : ℤ) * Polynomial.X).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le
    calc n * (Polynomial.C (2 : ℤ) * Polynomial.X).natDegree ≤ n * 1 := Nat.mul_le_mul_left _ h1
      _ = n := mul_one n

theorem p502_alg (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (x : ℝ) (n : ℕ) (w : ℂ) (hw : IsIntegral ℤ w)
    (hx : (2 * (x : ℂ)) ^ n = (p : ℂ) * w) (f : Polynomial ℤ) (hf : f.IsPrimitive)
    (h0 : Polynomial.aeval x f = 0) (hd : f.natDegree = (minpoly ℚ x).natDegree) :
    ∀ i < f.natDegree, (p : ℤ) ∣ f.coeff i := by
  intro i hi
  have hfact : Fact p.Prime := ⟨hp⟩
  obtain ⟨H, d, hH0, hHmap, hHdeg⟩ := p502_H p x n w hw hx
  have hf0 : f ≠ 0 := hf.ne_zero
  have hinj : Function.Injective (algebraMap ℤ ℚ) := (algebraMap ℤ ℚ).injective_int
  have hfQ : Polynomial.aeval x (f.map (algebraMap ℤ ℚ)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]; exact h0
  have hHQ : Polynomial.aeval x (H.map (algebraMap ℤ ℚ)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]; exact hH0
  have hfQ0 : f.map (algebraMap ℤ ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hf0
  obtain ⟨c, hc⟩ := minpoly.dvd ℚ x hfQ
  obtain ⟨e, he⟩ := minpoly.dvd ℚ x hHQ
  have hm0 : minpoly ℚ x ≠ 0 := fun h => hfQ0 (by rw [hc, h, zero_mul])
  have hc0 : c ≠ 0 := fun h => hfQ0 (by rw [hc, h, mul_zero])
  have hcd : c.natDegree = 0 := by
    have h1 := Polynomial.natDegree_mul hm0 hc0
    rw [← hc, Polynomial.natDegree_map_eq_of_injective hinj, hd] at h1
    omega
  obtain ⟨a, ha⟩ : ∃ a : ℚ, c = Polynomial.C a := ⟨c.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hcd⟩
  have ha0 : a ≠ 0 := fun h => hc0 (by rw [ha, h, Polynomial.C_0])
  have hmf : minpoly ℚ x = f.map (algebraMap ℤ ℚ) * Polynomial.C a⁻¹ := by
    rw [hc, ha, mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ ha0, Polynomial.C_1, mul_one]
  have hdvdQ : f.map (algebraMap ℤ ℚ) ∣ H.map (algebraMap ℤ ℚ) := by
    rw [he, hmf, mul_assoc]; exact Dvd.intro _ rfl
  obtain ⟨k, hk⟩ := hf.dvd_of_fraction_map_dvd_fraction_map hdvdQ
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h3 : ((2 : ℕ) : ZMod p) = 0 := by rw [Nat.cast_ofNat]; exact h
    rw [ZMod.natCast_eq_zero_iff] at h3
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h3)
  have hu : (2 : ZMod p) ^ (n * d) ≠ 0 := pow_ne_zero _ h2
  have hprod : f.map (Int.castRingHom (ZMod p)) * k.map (Int.castRingHom (ZMod p)) =
      Polynomial.C ((2 : ZMod p) ^ (n * d)) * Polynomial.X ^ (n * d) := by
    rw [← Polynomial.map_mul, ← hk, hHmap, mul_pow, Polynomial.C_pow]
  have hR0 : Polynomial.C ((2 : ZMod p) ^ (n * d)) * (Polynomial.X : Polynomial (ZMod p)) ^ (n * d) ≠ 0 := by
    intro h
    have h3 := Polynomial.natDegree_C_mul_X_pow (n * d) _ hu
    have h4 := congrArg (fun P : Polynomial (ZMod p) => P.coeff (n * d)) h
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_true, mul_one, Polynomial.coeff_zero] at h4
    exact hu h4
  have hF0 : f.map (Int.castRingHom (ZMod p)) ≠ 0 := fun h => hR0 (by rw [← hprod, h, zero_mul])
  have hK0 : k.map (Int.castRingHom (ZMod p)) ≠ 0 := fun h => hR0 (by rw [← hprod, h, mul_zero])
  have hH00 : H ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at hHmap
    exact hR0 (by rw [Polynomial.C_pow, ← mul_pow, ← hHmap])
  have hk0 : k ≠ 0 := fun h => hH00 (by rw [hk, h, mul_zero])
  have hdegF : (f.map (Int.castRingHom (ZMod p))).natDegree = f.natDegree := by
    have h3 := Polynomial.natDegree_mul hF0 hK0
    rw [hprod, Polynomial.natDegree_C_mul_X_pow (n * d) _ hu] at h3
    have h4 := Polynomial.natDegree_mul hf0 hk0
    rw [← hk] at h4
    have h5 : (f.map (Int.castRingHom (ZMod p))).natDegree ≤ f.natDegree := Polynomial.natDegree_map_le
    have h6 : (k.map (Int.castRingHom (ZMod p))).natDegree ≤ k.natDegree := Polynomial.natDegree_map_le
    have h7 : n * d = d * n := mul_comm n d
    omega
  have hdvd : f.map (Int.castRingHom (ZMod p)) ∣ (Polynomial.X : Polynomial (ZMod p)) ^ (n * d) := by
    have hunit : IsUnit (Polynomial.C ((2 : ZMod p) ^ (n * d))) := Polynomial.isUnit_C.2 (IsUnit.mk0 _ hu)
    exact (IsUnit.dvd_mul_left hunit).1 (Dvd.intro _ hprod)
  obtain ⟨m, -, hm⟩ := (dvd_prime_pow Polynomial.prime_X (n * d)).1 hdvd
  obtain ⟨u, hu1⟩ := hm
  obtain ⟨r, hr, hr1⟩ := Polynomial.isUnit_iff.1 u.isUnit
  have hr0 : r ≠ 0 := hr.ne_zero
  rw [← hr1] at hu1
  have hmdeg : m = f.natDegree := by
    have h3 := congrArg Polynomial.natDegree hu1
    rw [Polynomial.natDegree_mul_C hr0, Polynomial.natDegree_X_pow, hdegF] at h3
    exact h3.symm
  have h8 := congrArg (fun P : Polynomial (ZMod p) => P.coeff i) hu1
  simp only [Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, Polynomial.coeff_map] at h8
  rw [if_neg (by omega)] at h8
  have h9 : (Int.castRingHom (ZMod p)) (f.coeff i) = 0 := by
    rcases mul_eq_zero.1 h8 with h | h
    · exact h
    · exact absurd h hr0
  rw [eq_intCast] at h9
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h9

def p502_Rad (p : ℕ) (z : ℂ) : Prop :=
  ∃ t : integralClosure ℤ ℂ, (t : ℂ) = z ∧ t ∈ (Ideal.span {(p : integralClosure ℤ ℂ)}).radical

theorem p502_Rad_add (p : ℕ) (z z' : ℂ) (h : p502_Rad p z) (h' : p502_Rad p z') : p502_Rad p (z + z') := by
  obtain ⟨t, rfl, ht⟩ := h
  obtain ⟨t', rfl, ht'⟩ := h'
  exact ⟨t + t', rfl, Ideal.add_mem _ ht ht'⟩

theorem p502_Rad_mul (p : ℕ) (u z : ℂ) (hu : IsIntegral ℤ u) (h : p502_Rad p z) : p502_Rad p (u * z) := by
  obtain ⟨t, rfl, ht⟩ := h
  exact ⟨(⟨u, hu⟩ : integralClosure ℤ ℂ) * t, rfl, Ideal.mul_mem_left _ _ ht⟩

theorem p502_Rad_sum (p : ℕ) (s : Finset ℕ) (F : ℕ → ℂ) (h : ∀ j ∈ s, p502_Rad p (F j)) :
    p502_Rad p (∑ j ∈ s, F j) :=
  Finset.sum_induction F (p502_Rad p) (fun x y hx hy => p502_Rad_add p x y hx hy)
    ⟨0, rfl, Ideal.zero_mem _⟩ h

theorem p502_Rad_out (p : ℕ) (z : ℂ) (h : p502_Rad p z) :
    ∃ (n : ℕ) (w : ℂ), IsIntegral ℤ w ∧ z ^ n = (p : ℂ) * w := by
  obtain ⟨t, rfl, ht⟩ := h
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.1 ht
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 hn
  refine ⟨n, (s : ℂ), s.2, ?_⟩
  have h1 := congrArg (fun y : integralClosure ℤ ℂ => (y : ℂ)) hs
  have h2 : ((s * (p : integralClosure ℤ ℂ) : integralClosure ℤ ℂ) : ℂ) = (s : ℂ) * (p : ℂ) := rfl
  have h3 : ((t ^ n : integralClosure ℤ ℂ) : ℂ) = (t : ℂ) ^ n := rfl
  rw [← h3, mul_comm, ← h2]
  exact h1.symm

theorem p502_K1 (p : ℕ) (hp : p.Prime) (r : ℕ) (ω : ℂ) (h : ω ^ (p ^ r) = 1) : p502_Rad p (ω - 1) := by
  have hpos : 0 < p ^ r := pos_of_ne_zero (pow_ne_zero r hp.ne_zero)
  have hω : IsIntegral ℤ ω := IsIntegral.of_pow hpos (by rw [h]; exact isIntegral_one)
  obtain ⟨s, hs⟩ := exists_add_pow_prime_pow_eq hp ((⟨ω, hω⟩ : integralClosure ℤ ℂ) - 1) 1 r
  have h1 : ((⟨ω, hω⟩ : integralClosure ℤ ℂ) - 1 + 1) ^ (p ^ r) = 1 := by
    rw [sub_add_cancel]
    exact Subtype.ext h
  rw [h1, one_pow] at hs
  refine ⟨(⟨ω, hω⟩ : integralClosure ℤ ℂ) - 1, rfl, Ideal.mem_radical_iff.2 ⟨p ^ r, ?_⟩⟩
  refine Ideal.mem_span_singleton'.2 ⟨-(((⟨ω, hω⟩ : integralClosure ℤ ℂ) - 1) * s), ?_⟩
  linear_combination hs

theorem p502_K2 (p : ℕ) : p502_Rad p ((Real.sqrt (p : ℝ) : ℝ) : ℂ) := by
  have h2 : ((Real.sqrt (p : ℝ) : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
  have hpi : IsIntegral ℤ (p : ℂ) := by
    have h3 : (p : ℂ) = algebraMap ℤ ℂ (p : ℤ) := by rw [eq_intCast, Int.cast_natCast]
    rw [h3]; exact isIntegral_algebraMap
  have hi : IsIntegral ℤ ((Real.sqrt (p : ℝ) : ℝ) : ℂ) := IsIntegral.of_pow (Nat.succ_pos 1) (by rw [h2]; exact hpi)
  refine ⟨⟨_, hi⟩, rfl, Ideal.mem_radical_iff.2 ⟨2, ?_⟩⟩
  have h4 : (⟨_, hi⟩ : integralClosure ℤ ℂ) ^ 2 = (p : integralClosure ℤ ℂ) := Subtype.ext h2
  rw [h4]
  exact Ideal.mem_span_singleton_self _

theorem p502_trig (q : ℕ) (hq : Odd q) (j : ℕ) :
    ∃ E E' S : ℂ, IsIntegral ℤ E' ∧ IsIntegral ℤ S ∧ IsIntegral ℤ (E + E') ∧ (E ^ 2) ^ q = 1 ∧
      2 * ((Real.cos ((j : ℝ) * Real.pi / ((q : ℕ) : ℝ)) : ℝ) : ℂ) = E + E' ∧
      2 * ((Real.sin ((j : ℝ) * Real.pi / ((q : ℕ) : ℝ)) : ℝ) : ℂ) = -Complex.I * E' * (E ^ 2 - 1) ∧
      ((Real.tan ((j : ℝ) * Real.pi / ((q : ℕ) : ℝ)) : ℝ) : ℂ) = -Complex.I * (E ^ 2 - 1) * S := by
  obtain ⟨m, hm⟩ := hq
  have hq0 : (q : ℂ) ≠ 0 := by
    have : q ≠ 0 := by omega
    exact Nat.cast_ne_zero.2 this
  have hqpos : 0 < 2 * q := by omega
  set θ : ℂ := (((j : ℝ) * Real.pi / ((q : ℕ) : ℝ) : ℝ) : ℂ) with hθ
  have hθq : ((2 * q : ℕ) : ℂ) * (θ * Complex.I) = (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hθ, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast, Nat.cast_mul,
      Nat.cast_ofNat, div_eq_mul_inv]
    linear_combination (2 * (j : ℂ) * (Real.pi : ℂ) * Complex.I) * (mul_inv_cancel₀ hq0)
  have hE2q : Complex.exp (θ * Complex.I) ^ (2 * q) = 1 := by
    rw [← Complex.exp_nat_mul, hθq, Complex.exp_nat_mul_two_pi_mul_I]
  have hEE : Complex.exp (θ * Complex.I) * Complex.exp (-θ * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  have hE'2q : Complex.exp (-θ * Complex.I) ^ (2 * q) = 1 := by
    have h1 : (Complex.exp (θ * Complex.I) * Complex.exp (-θ * Complex.I)) ^ (2 * q) = 1 := by rw [hEE, one_pow]
    rw [mul_pow, hE2q, one_mul] at h1
    exact h1
  have hiE : IsIntegral ℤ (Complex.exp (θ * Complex.I)) :=
    IsIntegral.of_pow hqpos (by rw [hE2q]; exact isIntegral_one)
  have hiE' : IsIntegral ℤ (Complex.exp (-θ * Complex.I)) :=
    IsIntegral.of_pow hqpos (by rw [hE'2q]; exact isIntegral_one)
  have hω : (Complex.exp (θ * Complex.I) ^ 2) ^ q = 1 := by rw [← pow_mul]; exact hE2q
  have hcos : 2 * Complex.cos θ = Complex.exp (θ * Complex.I) + Complex.exp (-θ * Complex.I) := by
    unfold Complex.cos; ring
  have hsin : 2 * Complex.sin θ = (Complex.exp (-θ * Complex.I) - Complex.exp (θ * Complex.I)) * Complex.I := by
    unfold Complex.sin; ring
  have hgeo := geom_sum_mul ((Complex.exp (θ * Complex.I) ^ 2) ^ 2) (m + 1)
  have hpw : ((Complex.exp (θ * Complex.I) ^ 2) ^ 2) ^ (m + 1) = Complex.exp (θ * Complex.I) ^ 2 := by
    have h1 : ((Complex.exp (θ * Complex.I) ^ 2) ^ 2) ^ (m + 1)
        = (Complex.exp (θ * Complex.I) ^ 2) ^ q * Complex.exp (θ * Complex.I) ^ 2 := by
      rw [hm]; ring
    rw [h1, hω, one_mul]
  rw [hpw] at hgeo
  have hne : Complex.exp (θ * Complex.I) + Complex.exp (-θ * Complex.I) ≠ 0 := by
    intro h0
    have h1 : Complex.exp (θ * Complex.I) ^ 2 = -1 := by linear_combination Complex.exp (θ * Complex.I) * h0 - hEE
    rw [h1, hm, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at hω
    exact absurd hω (by norm_num)
  have hcos0 : Complex.cos θ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcos
    exact hne hcos.symm
  refine ⟨Complex.exp (θ * Complex.I), Complex.exp (-θ * Complex.I),
    ∑ i ∈ Finset.range (m + 1), ((Complex.exp (θ * Complex.I) ^ 2) ^ 2) ^ i, hiE',
    IsIntegral.sum _ (fun i _ => ((hiE.pow 2).pow 2).pow i), hiE.add hiE', hω, ?_, ?_, ?_⟩
  · rw [Complex.ofReal_cos]; exact hcos
  · rw [Complex.ofReal_sin, ← hθ, hsin]
    linear_combination (Complex.I * Complex.exp (θ * Complex.I)) * hEE
  · rw [Complex.ofReal_tan, ← hθ, Complex.tan_eq_sin_div_cos, div_eq_iff hcos0]
    linear_combination (1 / 2 : ℂ) * hsin
      + (Complex.I * (Complex.exp (θ * Complex.I) ^ 2 - 1) * (∑ i ∈ Finset.range (m + 1),
          ((Complex.exp (θ * Complex.I) ^ 2) ^ 2) ^ i) / 2) * hcos
      + (Complex.I / 2 * Complex.exp (-θ * Complex.I)) * hgeo
      + (Complex.I / 2 * (Complex.exp (θ * Complex.I) - (Complex.exp (θ * Complex.I) ^ 2 - 1) *
          (∑ i ∈ Finset.range (m + 1), ((Complex.exp (θ * Complex.I) ^ 2) ^ 2) ^ i) * Complex.exp (θ * Complex.I))) * hEE

theorem p502_sum (p r : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (a b c : ℕ → ℤ) :
    p502_Rad p (2 * ((x0r p r a b c : ℝ) : ℂ)) := by
  have hodd : Odd (p ^ r) := (hp.eq_two_or_odd'.resolve_left hp2).pow
  have hI : IsIntegral ℤ Complex.I :=
    IsIntegral.of_pow (Nat.succ_pos 1) (by rw [Complex.I_sq]; exact isIntegral_one.neg)
  have hint : ∀ k : ℤ, IsIntegral ℤ (k : ℂ) := by
    intro k
    have h3 : (k : ℂ) = algebraMap ℤ ℂ k := by rw [eq_intCast]
    rw [h3]; exact isIntegral_algebraMap
  unfold x0r
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine p502_Rad_sum p _ _ ?_
  intro j _
  obtain ⟨E, E', S, hE', hS, hEE', hω, hcos, hsin, htan⟩ := p502_trig (p ^ r) hodd j
  have h1 : 2 * ((((a j : ℝ) * Real.sqrt (p : ℝ) * Real.cos ((j : ℝ) * Real.pi / ((p ^ r : ℕ) : ℝ)) +
      (b j : ℝ) * Real.sin ((j : ℝ) * Real.pi / ((p ^ r : ℕ) : ℝ)) +
      (c j : ℝ) * Real.tan ((j : ℝ) * Real.pi / ((p ^ r : ℕ) : ℝ)) : ℝ)) : ℂ)
      = (((a j : ℤ) : ℂ) * (E + E')) * ((Real.sqrt (p : ℝ) : ℝ) : ℂ)
        + ((((b j : ℤ) : ℂ) * (-Complex.I * E')) * (E ^ 2 - 1)
        + (((c j : ℤ) : ℂ) * ((2 : ℤ) : ℂ) * (-Complex.I * S)) * (E ^ 2 - 1)) := by
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, Int.cast_ofNat]
    linear_combination ((a j : ℂ) * ((Real.sqrt (p : ℝ) : ℝ) : ℂ)) * hcos + (b j : ℂ) * hsin + (2 * (c j : ℂ)) * htan
  rw [h1]
  have hK1 := p502_K1 p hp r (E ^ 2) hω
  refine p502_Rad_add p _ _ (p502_Rad_mul p _ _ ((hint _).mul hEE') (p502_K2 p)) (p502_Rad_add p _ _ ?_ ?_)
  · exact p502_Rad_mul p _ _ ((hint _).mul (hI.neg.mul hE')) hK1
  · exact p502_Rad_mul p _ _ (((hint _).mul (hint _)).mul (hI.neg.mul hS)) hK1

end Mo86573Corrected

open OMA.S_mo_86573 Mo86573Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_86573.main := by
  have key : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ r : ℕ, ∀ a b c : ℕ → ℤ, ∀ f : Polynomial ℤ, f.IsPrimitive →
      Polynomial.aeval (x0r p r a b c) f = 0 → f.natDegree = (minpoly ℚ (x0r p r a b c)).natDegree →
      ∀ i < f.natDegree, (p : ℤ) ∣ f.coeff i := by
    intro p hp hp2 r a b c f hf h0 hd
    obtain ⟨n, w, hw, hx⟩ := p502_Rad_out p _ (p502_sum p r hp hp2 a b c)
    exact p502_alg p hp hp2 _ n w hw hx f hf h0 hd
  refine ⟨?_, key⟩
  intro p hp hp2 a b c
  have h1 : x0 p a b c = x0r p 1 a b c := by
    unfold x0 x0r
    simp only [pow_one]
  rw [h1]
  exact key p hp hp2 1 a b c
