import OMAStatements.S_mo_354302

import Mathlib

/-!
# With coordinate lines excluded, the first conjunct has no witness

Suppose f satisfies the conditions. For every prime p the zero set mod p has p points and its first projection is
one point a_p, so the zero set is exactly the line x₀ = a_p. The degree in X 1 of f(a, X 1) is bounded
independently of the ring and of a, so for large p the polynomial f(a_p, X 1) mod p has p roots and smaller
degree, hence is 0, and X 0 - a_p divides f mod p; as the ideal of f over ZMod p is prime, the cofactor is a unit,
i.e. a constant. So every coefficient of f at a monomial other than 1 and X 0 is divisible by arbitrarily large
primes and vanishes: f = b + u X 0. A prime dividing u (or u = 0) would make f constant mod that prime, which
contradicts the line. So u = ±1 and X 0 - c divides f, against the added condition.
-/

namespace Mo354302Corrected
open OMA.S_mo_354302

/-- Substitution `X 0 := a`, `X 1 := X` into a one-variable polynomial. -/
noncomputable def p402_psi (R : Type) [CommRing R] (a : R) :
    MvPolynomial (Fin 2) R →ₐ[R] Polynomial R :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then Polynomial.C a else Polynomial.X)

theorem p402_psi_X (R : Type) [CommRing R] (a : R) (i : Fin 2) :
    p402_psi R a (MvPolynomial.X i) = if i = 0 then Polynomial.C a else Polynomial.X :=
  MvPolynomial.aeval_X _ _

theorem p402_psi_C (R : Type) [CommRing R] (a c : R) :
    p402_psi R a (MvPolynomial.C c) = Polynomial.C c :=
  MvPolynomial.aeval_C _ _

/-- The degree of the substituted polynomial is bounded independently of the ring and of `a`. -/
theorem p402_deg (f : MvPolynomial (Fin 2) ℤ) :
    ∃ N : ℕ, ∀ (R : Type) [CommRing R] (a : R),
      (p402_psi R a (MvPolynomial.map (Int.castRingHom R) f)).natDegree ≤ N := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, fun R _ a => ?_⟩
    rw [MvPolynomial.map_C, p402_psi_C, Polynomial.natDegree_C]
  | add f g hf hg =>
    obtain ⟨N, hN⟩ := hf
    obtain ⟨M, hM⟩ := hg
    refine ⟨max N M, fun R _ a => ?_⟩
    rw [map_add, map_add]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le_max (hN R a) (hM R a))
  | mul_X f i hf =>
    obtain ⟨N, hN⟩ := hf
    refine ⟨N + 1, fun R _ a => ?_⟩
    rw [map_mul, map_mul, MvPolynomial.map_X, p402_psi_X]
    refine Polynomial.natDegree_mul_le.trans (add_le_add (hN R a) ?_)
    split_ifs
    · exact (Polynomial.natDegree_C a).le.trans (Nat.zero_le 1)
    · exact Polynomial.natDegree_X_le

theorem p402_eval (R : Type) [CommRing R] (a y : R) (f : MvPolynomial (Fin 2) R) :
    Polynomial.eval y (p402_psi R a f) =
      MvPolynomial.eval (fun i : Fin 2 => if i = 0 then a else y) f := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [p402_psi_C, Polynomial.eval_C, MvPolynomial.eval_C]
  | add f g hf hg => rw [map_add, Polynomial.eval_add, hf, hg, map_add]
  | mul_X f i hf =>
    rw [map_mul, Polynomial.eval_mul, hf, p402_psi_X, map_mul, MvPolynomial.eval_X]
    congr 1
    split_ifs
    · exact Polynomial.eval_C
    · exact Polynomial.eval_X

/-- Factor theorem for the substitution `X 0 := a`. -/
theorem p402_factor (R : Type) [CommRing R] (a : R) (f : MvPolynomial (Fin 2) R) :
    (MvPolynomial.X 0 - MvPolynomial.C a : MvPolynomial (Fin 2) R) ∣
      f - Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) (p402_psi R a f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [p402_psi_C, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, sub_self]
    exact dvd_zero _
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hf hg
  | mul_X f i hf =>
    rw [map_mul, map_mul, p402_psi_X]
    have key : ∀ A B Xi T : MvPolynomial (Fin 2) R,
        A * Xi - B * T = (A - B) * Xi + B * (Xi - T) := by
      intros
      ring
    rw [key]
    refine dvd_add (Dvd.dvd.mul_right hf _) (Dvd.dvd.mul_left ?_ _)
    by_cases hi : i = 0
    · rw [if_pos hi, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, hi]
    · have h1 : i = 1 := by omega
      rw [if_neg hi, Polynomial.aeval_X, h1, sub_self]
      exact dvd_zero _

/-- The zero set mod `p` is a line `x 0 = a`. -/
theorem p402_line (p : ℕ) (hp : p.Prime) (f : MvPolynomial (Fin 2) ℤ)
    (h1 : Nat.card (OMA.S_mo_354302.points p f) = p)
    (h2 : Nat.card (OMA.S_mo_354302.project p f 0) = 1) :
    ∃ a : ZMod p, ∀ x : Fin 2 → ZMod p, x ∈ OMA.S_mo_354302.points p f ↔ x 0 = a := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨a, ha⟩, hu⟩ := Nat.card_eq_one_iff_exists.1 h2
  have hsub : ∀ x ∈ OMA.S_mo_354302.points p f, x 0 = a := by
    intro x hx
    exact congrArg Subtype.val (hu ⟨x 0, ⟨x, hx, rfl⟩⟩)
  have hg : Function.Injective
      (fun (y : ZMod p) (i : Fin 2) => if i = 0 then a else y) := by
    intro y z h
    have h3 : (if (1 : Fin 2) = 0 then a else y) = (if (1 : Fin 2) = 0 then a else z) :=
      congrFun h 1
    rwa [if_neg one_ne_zero, if_neg one_ne_zero] at h3
  have hrange : ∀ x : Fin 2 → ZMod p, x 0 = a →
      x ∈ Set.range (fun (y : ZMod p) (i : Fin 2) => if i = 0 then a else y) := by
    intro x hx
    refine ⟨x 1, ?_⟩
    funext i
    show (if i = 0 then a else x 1) = x i
    by_cases hi : i = 0
    · rw [if_pos hi, hi, hx]
    · have hi1 : i = 1 := by omega
      rw [if_neg hi, hi1]
  have hss : OMA.S_mo_354302.points p f ⊆
      Set.range (fun (y : ZMod p) (i : Fin 2) => if i = 0 then a else y) :=
    fun x hx => hrange x (hsub x hx)
  have hc : (Set.range (fun (y : ZMod p) (i : Fin 2) => if i = 0 then a else y)).ncard ≤
      (OMA.S_mo_354302.points p f).ncard := by
    rw [Set.ncard_range_of_injective hg, Nat.card_zmod]
    exact h1.ge
  have heq := Set.eq_of_subset_of_ncard_le hss hc
  refine ⟨a, fun x => ⟨hsub x, fun hx => ?_⟩⟩
  rw [heq]
  exact hrange x hx

/-- For a large prime the reduction of `f` is a unit times `X 0 - a`. -/
theorem p402_shape (p : ℕ) (hp : p.Prime) (f : MvPolynomial (Fin 2) ℤ) (N : ℕ) (hNp : N < p)
    (hN : ∀ a : ZMod p,
      (p402_psi (ZMod p) a (MvPolynomial.map (Int.castRingHom (ZMod p)) f)).natDegree ≤ N)
    (hI : (Ideal.span {MvPolynomial.map (Int.castRingHom (ZMod p)) f}).IsPrime)
    (a : ZMod p)
    (hl : ∀ x : Fin 2 → ZMod p, x ∈ OMA.S_mo_354302.points p f ↔ x 0 = a) :
    ∃ u : ZMod p, MvPolynomial.map (Int.castRingHom (ZMod p)) f =
      MvPolynomial.C u * (MvPolynomial.X 0 - MvPolynomial.C a) := by
  have : Fact p.Prime := ⟨hp⟩
  generalize hFdef : MvPolynomial.map (Int.castRingHom (ZMod p)) f = F at hN hI ⊢
  have hev : ∀ x : Fin 2 → ZMod p, MvPolynomial.eval x F = 0 ↔ x 0 = a := by
    intro x
    rw [← hFdef]
    exact hl x
  have hq : p402_psi (ZMod p) a F = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := id)
      Function.injective_id (fun y => ?_) ?_
    · rw [id, p402_eval]
      exact (hev _).2 (if_pos rfl)
    · rw [ZMod.card]
      exact lt_of_le_of_lt (hN a) hNp
  obtain ⟨h, hh⟩ := p402_factor (ZMod p) a F
  rw [hq, map_zero, sub_zero] at hh
  have hXa : ∀ y : ZMod p, MvPolynomial.eval (fun i : Fin 2 => if i = 0 then y else 0)
      (MvPolynomial.X 0 - MvPolynomial.C a : MvPolynomial (Fin 2) (ZMod p)) = y - a := by
    intro y
    rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, if_pos rfl]
  have hF0 : F ≠ 0 := by
    intro h0
    have h3 := (hev (fun i => if i = 0 then a + 1 else 0)).1 (by rw [h0, map_zero])
    rw [if_pos rfl] at h3
    exact one_ne_zero (add_left_cancel (h3.trans (add_zero a).symm))
  have hL0 : (MvPolynomial.X 0 - MvPolynomial.C a : MvPolynomial (Fin 2) (ZMod p)) ≠ 0 := by
    intro h0
    have h3 := hXa (a + 1)
    rw [h0, map_zero, add_sub_cancel_left] at h3
    exact zero_ne_one h3
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact hF0 (by rw [hh, mul_zero])
  have hmem : (MvPolynomial.X 0 - MvPolynomial.C a) * h ∈ Ideal.span {F} := by
    rw [← hh]
    exact Ideal.mem_span_singleton_self F
  rcases hI.mem_or_mem hmem with h1 | h1
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.1 h1
    have hu : h * k = 1 := by
      apply mul_left_cancel₀ hL0
      rw [mul_one, ← mul_assoc, ← hh]
      exact hk.symm
    obtain ⟨r, -, hr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 (IsUnit.of_mul_eq_one k hu)
    exact ⟨r, by rw [hh, hr, mul_comm]⟩
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.1 h1
    have hu : (MvPolynomial.X 0 - MvPolynomial.C a) * k = 1 := by
      apply mul_left_cancel₀ hh0
      rw [mul_one, ← mul_assoc, mul_comm h, ← hh]
      exact hk.symm
    have h3 := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then a else 0)) hu
    rw [map_mul, hXa, sub_self, zero_mul, map_one] at h3
    exact absurd h3 zero_ne_one

/-- Coefficients at monomials other than `1` and `X 0` vanish. -/
theorem p402_coeff (f : MvPolynomial (Fin 2) ℤ) (N : ℕ)
    (H : ∀ p : ℕ, p.Prime → N < p → ∃ u a : ZMod p,
      MvPolynomial.map (Int.castRingHom (ZMod p)) f =
        MvPolynomial.C u * (MvPolynomial.X 0 - MvPolynomial.C a))
    (m : Fin 2 →₀ ℕ) (hm0 : m ≠ 0) (hm1 : m ≠ Finsupp.single 0 1) :
    MvPolynomial.coeff m f = 0 := by
  classical
  obtain ⟨p, hpge, hp⟩ :=
    Nat.exists_infinite_primes (N + (MvPolynomial.coeff m f).natAbs + 1)
  obtain ⟨u, a, hua⟩ := H p hp (by omega)
  have h1 := congrArg (MvPolynomial.coeff m) hua
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sub,
    MvPolynomial.coeff_X, MvPolynomial.coeff_C, if_neg (Ne.symm hm1), if_neg (Ne.symm hm0),
    sub_zero, mul_zero, eq_intCast] at h1
  have h2 : (p : ℤ) ∣ MvPolynomial.coeff m f := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
  have h3 : p ∣ (MvPolynomial.coeff m f).natAbs := Int.natCast_dvd.1 h2
  have h4 := Nat.eq_zero_of_dvd_of_lt h3 (by omega)
  exact Int.natAbs_eq_zero.1 h4

theorem p402_form (f : MvPolynomial (Fin 2) ℤ)
    (H : ∀ m : Fin 2 →₀ ℕ, m ≠ 0 → m ≠ Finsupp.single 0 1 → MvPolynomial.coeff m f = 0) :
    f = MvPolynomial.C (MvPolynomial.coeff 0 f) +
      MvPolynomial.C (MvPolynomial.coeff (Finsupp.single 0 1) f) * MvPolynomial.X 0 := by
  classical
  ext m
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
    MvPolynomial.coeff_C]
  by_cases h0 : m = 0
  · subst h0
    rw [if_pos rfl, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), mul_zero, add_zero]
  · by_cases h1 : m = Finsupp.single 0 1
    · subst h1
      rw [if_neg (Ne.symm h0), if_pos rfl, zero_add, mul_one]
    · rw [if_neg (Ne.symm h0), if_neg (Ne.symm h1), H m h0 h1, mul_zero, add_zero]

/-- A prime dividing the coefficient of `X 0` makes the reduction constant. -/
theorem p402_unit (b u : ℤ) (q : ℕ) (hq : q.Prime) (hqu : (q : ℤ) ∣ u) (a : ZMod q)
    (hl : ∀ x : Fin 2 → ZMod q,
      x ∈ OMA.S_mo_354302.points q (MvPolynomial.C b + MvPolynomial.C u * MvPolynomial.X 0) ↔
        x 0 = a) : False := by
  have : Fact q.Prime := ⟨hq⟩
  have hu : ((u : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hqu
  have hF : MvPolynomial.map (Int.castRingHom (ZMod q))
      (MvPolynomial.C b + MvPolynomial.C u * MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) =
        MvPolynomial.C (b : ZMod q) := by
    rw [map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_C, eq_intCast, eq_intCast, hu,
      map_zero, zero_mul, add_zero]
  have hev : ∀ x : Fin 2 → ZMod q, (b : ZMod q) = 0 ↔ x 0 = a := by
    intro x
    have hval : MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom (ZMod q))
        (MvPolynomial.C b + MvPolynomial.C u * MvPolynomial.X 0)) = (b : ZMod q) :=
      (congrArg (MvPolynomial.eval x) hF).trans (MvPolynomial.eval_C _)
    exact ⟨fun hb => (hl x).1 (hval.trans hb), fun hx => hval.symm.trans ((hl x).2 hx)⟩
  have h1 := (hev (fun _ => a)).2 rfl
  have h2 := (hev (fun _ => a + 1)).1 h1
  exact one_ne_zero (add_left_cancel (h2.trans (add_zero a).symm))

end Mo354302Corrected

open OMA.S_mo_354302 Mo354302Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354302.main) := by
  rintro ⟨⟨f, hdiv, hprime, hcount⟩, -⟩
  obtain ⟨N, hN⟩ := p402_deg f
  have hline : ∀ p : ℕ, p.Prime → ∃ a : ZMod p, ∀ x : Fin 2 → ZMod p,
      x ∈ OMA.S_mo_354302.points p f ↔ x 0 = a :=
    fun p hp => p402_line p hp f (hcount p hp).1 (hcount p hp).2.1
  have hshape : ∀ p : ℕ, p.Prime → N < p → ∃ u a : ZMod p,
      MvPolynomial.map (Int.castRingHom (ZMod p)) f =
        MvPolynomial.C u * (MvPolynomial.X 0 - MvPolynomial.C a) := by
    intro p hp hNp
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, ha⟩ := hline p hp
    obtain ⟨u, hu⟩ := p402_shape p hp f N hNp (fun a => hN (ZMod p) a) (hprime (ZMod p)) a ha
    exact ⟨u, a, hu⟩
  obtain ⟨b, u, hform⟩ : ∃ b u : ℤ, f = MvPolynomial.C b + MvPolynomial.C u * MvPolynomial.X 0 :=
    ⟨_, _, p402_form f (fun m h0 h1 => p402_coeff f N hshape m h0 h1)⟩
  have hu1 : u.natAbs = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨a, ha⟩ := hline q hq
    rw [hform] at ha
    exact p402_unit b u q hq (Int.natCast_dvd.2 hqd) a ha
  have hu2 : u = 1 ∨ u = -1 := by omega
  rcases hu2 with h1 | h1
  · refine hdiv 0 (-b) ⟨1, ?_⟩
    rw [hform, h1, map_neg, map_one]
    ring
  · refine hdiv 0 b ⟨-1, ?_⟩
    rw [hform, h1, map_neg, map_one]
    ring
