import OMAStatements.S_mo_77153

import Mathlib

/-!
# MathOverflow 77153 with B/N flat over A: a ring section still need not exist

The counterexample is the case p = 3, e = 2 of the family A = ℤ_p, B = A[X]/((X^e - p)²) described by
Cameron-Lyons in a comment on issue 264825.

A = ℤ_[3] is a henselian local ring (`p313_hensel`). Let F = X² - 3 and B = A[X]/(F²); B is finite and free over A
(`p313B_finite`, `p313B_free`). B is torsion-free over the domain A, hence so is B/N, and a torsion-free module
over a Dedekind domain is flat (`p313_red_torsionFree`, `p313_red_flat`). 3 is not a square in ℤ_[3], so F is
prime (`p313_no_root`, `p313F_prime`).
No y in B has y² = 3 and y - X nilpotent (`p313_no_lift`): lift y to q = X + F·g; then F² divides
q² - 3 = F·(1 + 2Xg + F·g²), so F divides 1 + 2Xg, and evaluating at X = 0 gives 3 | 1 in ℤ_[3].
A ring section s fixes 3, so y = s(class of X) would be such an element.
-/

namespace Mo77153Corrected
open OMA.S_mo_77153

-- The 3-adic integers are a Henselian local ring.
theorem p313_hensel : HenselianLocalRing ℤ_[3] where
  is_henselian f hf a₀ h₁ h₂ :=
    HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal ℤ_[3]) f hf a₀ h₁
      (h₂.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[3])))

theorem p313_prime_three : Prime (3 : ℤ_[3]) := by
  have h := PadicInt.prime_p (p := 3)
  exact_mod_cast h

-- The Eisenstein polynomial X^2 - 3 over the 3-adic integers.
noncomputable def p313F : Polynomial ℤ_[3] := Polynomial.X ^ 2 - Polynomial.C 3

theorem p313F_monic : p313F.Monic :=
  Polynomial.monic_X_pow_sub_C (3 : ℤ_[3]) two_ne_zero

theorem p313F_natDegree : p313F.natDegree = 2 :=
  Polynomial.natDegree_X_pow_sub_C

-- 3 is not a square in the 3-adic integers.
theorem p313_no_root (r : ℤ_[3]) : r ^ 2 ≠ 3 := by
  intro hr
  have h3 := p313_prime_three
  obtain ⟨c, rfl⟩ : (3 : ℤ_[3]) ∣ r := h3.dvd_of_dvd_pow (n := 2) (by rw [hr])
  apply h3.not_isUnit
  refine IsUnit.of_mul_eq_one (c ^ 2) ?_
  apply mul_left_cancel₀ h3.ne_zero
  linear_combination hr

theorem p313F_prime : Prime p313F := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  rw [Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three p313F_monic
    (by rw [p313F_natDegree]) (by rw [p313F_natDegree]; norm_num)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  have h := (Polynomial.mem_roots'.mp hr).2
  apply p313_no_root r
  simp only [p313F, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at h
  exact sub_eq_zero.mp h

-- The algebra Z_3[X]/((X^2-3)^2).
noncomputable abbrev P313B : Type := AdjoinRoot (p313F ^ 2)

theorem p313B_finite : Module.Finite ℤ_[3] P313B :=
  (p313F_monic.pow 2).finite_adjoinRoot

theorem p313B_free : Module.Free ℤ_[3] P313B :=
  (p313F_monic.pow 2).free_adjoinRoot

-- Over a domain, the reduction of a torsion-free algebra is torsion-free.
theorem p313_red_torsionFree (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
    [Module.IsTorsionFree A B] : Module.IsTorsionFree A (B ⧸ nilradical B) where
  isSMulRegular a ha := by
    rw [isSMulRegular_iff_right_eq_zero_of_smul]
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : Ideal.Quotient.mk (nilradical B) (a • b) = 0 := hx
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_nilradical] at h1
    obtain ⟨n, hn⟩ := h1
    rw [smul_pow] at hn
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_nilradical]
    refine ⟨n, ?_⟩
    have h2 : IsSMulRegular B (a ^ n) := Module.IsTorsionFree.isSMulRegular (ha.pow n)
    exact h2.right_eq_zero_of_smul hn

theorem p313_red_flat : Module.Flat ℤ_[3] (P313B ⧸ nilradical P313B) := by
  have := p313B_free
  have : Module.IsTorsionFree ℤ_[3] (P313B ⧸ nilradical P313B) :=
    p313_red_torsionFree ℤ_[3] P313B
  infer_instance

-- No element y of B with y^2 = 3 is congruent to the class of X modulo nilpotents.
theorem p313_no_lift (y : P313B) (hy : y ^ 2 = 3)
    (hn : IsNilpotent (y - AdjoinRoot.mk (p313F ^ 2) Polynomial.X)) : False := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective y
  rw [← map_sub] at hn
  obtain ⟨k, hk⟩ := hn
  rw [← map_pow, AdjoinRoot.mk_eq_zero] at hk
  have hF := p313F_prime
  obtain ⟨g, hg⟩ : p313F ∣ q - Polynomial.X :=
    hF.dvd_of_dvd_pow ((dvd_pow_self p313F two_ne_zero).trans hk)
  have h3 : (3 : P313B) = AdjoinRoot.mk (p313F ^ 2) (Polynomial.C 3) := by
    rw [map_ofNat Polynomial.C 3, map_ofNat]
  rw [h3, ← map_pow, AdjoinRoot.mk_eq_mk] at hy
  obtain ⟨h, hh⟩ := hy
  have hq : q = Polynomial.X + p313F * g := by linear_combination hg
  have hX : (Polynomial.X : Polynomial ℤ_[3]) ^ 2 = p313F + Polynomial.C 3 := by
    rw [p313F, sub_add_cancel]
  have key : 1 + 2 * Polynomial.X * g = p313F * (h - g ^ 2) := by
    apply mul_left_cancel₀ hF.ne_zero
    rw [hq] at hh
    linear_combination hh - hX
  have he := congrArg (Polynomial.eval 0) key
  simp only [p313F, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
    mul_zero, zero_mul, add_zero] at he
  apply p313_prime_three.not_isUnit
  refine IsUnit.of_mul_eq_one (-(Polynomial.eval 0 h - Polynomial.eval 0 g ^ 2)) ?_
  linear_combination -he

end Mo77153Corrected

open OMA.S_mo_77153 Mo77153Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77153.main) := by
  intro H
  have := p313_hensel
  have := p313B_finite
  have := p313B_free
  have := p313_red_flat
  obtain ⟨s, hs⟩ := H ℤ_[3] P313B
  have hF0 : Ideal.Quotient.mk (nilradical P313B)
      (AdjoinRoot.mk (p313F ^ 2) Polynomial.X) ^ 2 = 3 := by
    rw [← map_pow, ← map_ofNat (Ideal.Quotient.mk (nilradical P313B)) 3, Ideal.Quotient.eq,
      mem_nilradical]
    refine ⟨2, ?_⟩
    rw [← map_ofNat (AdjoinRoot.mk (p313F ^ 2)) 3, ← map_pow, ← map_sub, ← map_pow,
      AdjoinRoot.mk_eq_zero, p313F, map_ofNat Polynomial.C 3]
  refine p313_no_lift
    (s (Ideal.Quotient.mk (nilradical P313B) (AdjoinRoot.mk (p313F ^ 2) Polynomial.X))) ?_ ?_
  · rw [← map_pow, hF0, map_ofNat]
  · rw [← mem_nilradical, ← Ideal.Quotient.eq]
    exact hs _
