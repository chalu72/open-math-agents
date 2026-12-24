import OMAStatements.S_mo_403284

import Mathlib

/-!
# MathOverflow 403284 with algebraically independent substitutions

A nonconstant f involves some variable x_j. Substitute u_j = x_j + f² and u_i = x_i for the other variables. Viewing
polynomials as one-variable polynomials in x_j over the ring R of polynomials in the other variables, f becomes F of degree
e ≥ 1 and the substitution becomes P ↦ P.comp(X + F²). It is injective because X + F² is not constant, so the u_i are
algebraically independent. F divides F.comp(X + F²) − F, hence f(u) = f·g, and comparing degrees in x_j gives
2e² = e + deg g, so g has positive degree. Over the algebraic closure both factors stay non-units, so f(u) is reducible.
-/

namespace Mo403284Corrected
open OMA.S_mo_403284

/-- `K[x_0, ..., x_m]` as polynomials in the variable `x_j` over the remaining variables. -/
noncomputable def viewAt (K : Type) [Field K] (m : ℕ) (j : Fin (m + 1)) :
    MvPolynomial (Fin (m + 1)) K ≃ₐ[K] Polynomial (MvPolynomial (Fin m) K) :=
  (MvPolynomial.renameEquiv K (Equiv.swap 0 j)).trans (MvPolynomial.finSuccEquiv K m)

theorem viewAt_apply (K : Type) [Field K] (m : ℕ) (j : Fin (m + 1))
    (p : MvPolynomial (Fin (m + 1)) K) :
    viewAt K m j p =
      MvPolynomial.finSuccEquiv K m (MvPolynomial.rename (Equiv.swap 0 j) p) := rfl

theorem viewAt_C (K : Type) [Field K] (m : ℕ) (j : Fin (m + 1)) (a : K) :
    viewAt K m j (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
  rw [viewAt_apply, MvPolynomial.rename_C]
  have h : (MvPolynomial.finSuccEquiv K m).symm (Polynomial.C (MvPolynomial.C a)) =
      MvPolynomial.C a :=
    RingHom.congr_fun (MvPolynomial.finSuccEquiv_comp_C_eq_C (R := K) m) a
  exact ((AlgEquiv.symm_apply_eq _).mp h).symm

theorem viewAt_X_self (K : Type) [Field K] (m : ℕ) (j : Fin (m + 1)) :
    viewAt K m j (MvPolynomial.X j) = Polynomial.X := by
  rw [viewAt_apply, MvPolynomial.rename_X, Equiv.swap_apply_right,
    MvPolynomial.finSuccEquiv_X_zero]

theorem viewAt_X_ne (K : Type) [Field K] (m : ℕ) (j i : Fin (m + 1)) (h : i ≠ j) :
    ∃ r, viewAt K m j (MvPolynomial.X i) = Polynomial.C r := by
  have h0 : Equiv.swap 0 j i ≠ 0 := by
    intro h1
    apply h
    apply (Equiv.swap 0 j).injective
    rw [h1, Equiv.swap_apply_right]
  obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr h0
  exact ⟨MvPolynomial.X k, by
    rw [viewAt_apply, MvPolynomial.rename_X, ← hk, MvPolynomial.finSuccEquiv_X_succ]⟩

theorem viewAt_natDegree (K : Type) [Field K] (m : ℕ) (j : Fin (m + 1))
    (p : MvPolynomial (Fin (m + 1)) K) :
    (viewAt K m j p).natDegree = MvPolynomial.degreeOf j p := by
  rw [viewAt_apply, MvPolynomial.natDegree_finSuccEquiv]
  have h := MvPolynomial.degreeOf_rename_of_injective (p := p)
    (Equiv.swap (0 : Fin (m + 1)) j).injective j
  rwa [Equiv.swap_apply_right] at h

/-- The substitution `x_j ↦ x_j + f ^ 2`, all other variables fixed. -/
noncomputable def shiftAt (K : Type) [Field K] (m : ℕ) (j : Fin (m + 1))
    (f : MvPolynomial (Fin (m + 1)) K) (i : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) K :=
  if i = j then MvPolynomial.X j + f ^ 2 else MvPolynomial.X i

theorem viewAt_shift (K : Type) [Field K] (m : ℕ) (j : Fin (m + 1))
    (f p : MvPolynomial (Fin (m + 1)) K) :
    viewAt K m j (MvPolynomial.aeval (shiftAt K m j f) p) =
      (viewAt K m j p).comp (Polynomial.X + (viewAt K m j f) ^ 2) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, viewAt_C, Polynomial.C_comp]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, Polynomial.add_comp]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, Polynomial.mul_comp, MvPolynomial.aeval_X]
    congr 1
    by_cases h : i = j
    · subst h
      rw [shiftAt, if_pos rfl, map_add, map_pow, viewAt_X_self, Polynomial.X_comp]
    · obtain ⟨r, hr⟩ := viewAt_X_ne K m j i h
      rw [shiftAt, if_neg h, hr, Polynomial.C_comp]

theorem dvd_comp_shift {R : Type} [CommRing R] (P : Polynomial R) :
    P ∣ P.comp (Polynomial.X + P ^ 2) := by
  have h := Polynomial.sub_dvd_eval_sub (Polynomial.X + P ^ 2) Polynomial.X (P.map Polynomial.C)
  rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.eval₂_C_X, add_sub_cancel_left] at h
  exact (dvd_sub_left (dvd_refl P)).mp ((dvd_pow_self P two_ne_zero).trans h)

theorem natDegree_shift {R : Type} [CommRing R] [IsDomain R] (P : Polynomial R)
    (hP : P.natDegree ≠ 0) :
    (Polynomial.X + P ^ 2).natDegree = 2 * P.natDegree := by
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt, Polynomial.natDegree_pow]
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X]
  omega

theorem exists_degreeOf_ne {K : Type} [Field K] {n : ℕ} (f : MvPolynomial (Fin n) K)
    (hf : ∀ c : K, f ≠ MvPolynomial.C c) : ∃ j, MvPolynomial.degreeOf j f ≠ 0 := by
  by_contra! h
  apply hf (MvPolynomial.coeff 0 f)
  apply MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
  rw [MvPolynomial.totalDegree_eq_zero_iff]
  intro d hd i
  have h1 := MvPolynomial.monomial_le_degreeOf i hd
  rw [h i] at h1
  exact Nat.le_zero.mp h1

/-- A polynomial that really involves `x_j` stays a non-unit over any extension field. -/
theorem not_isUnit_map {K L : Type} [Field K] [Field L] (φ : K →+* L) {n : ℕ}
    (p : MvPolynomial (Fin n) K) (j : Fin n) (hp : MvPolynomial.degreeOf j p ≠ 0) :
    ¬ IsUnit (MvPolynomial.map φ p) := by
  intro h
  obtain ⟨r, -, hr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp h
  apply hp
  have h2 : p = MvPolynomial.C (MvPolynomial.coeff 0 p) := by
    apply MvPolynomial.map_injective φ φ.injective
    have h3 := congrArg (MvPolynomial.coeff 0) hr
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_C] at h3
    rw [MvPolynomial.map_C, h3, hr]
  rw [h2, MvPolynomial.degreeOf_C]

end Mo403284Corrected

open OMA.S_mo_403284 Mo403284Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_403284.main := by
  intro K _ _ n hn f hf
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, hj⟩ := exists_degreeOf_ne f hf
  have hP : (viewAt K m j f).natDegree ≠ 0 := by rwa [viewAt_natDegree]
  have hq := natDegree_shift _ hP
  have hinj : Function.Injective (MvPolynomial.aeval (R := K) (shiftAt K m j f)) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h1 := viewAt_shift K m j f p
    rw [hp, map_zero] at h1
    rcases Polynomial.comp_eq_zero_iff.mp h1.symm with h2 | ⟨-, h2⟩
    · exact (map_eq_zero_iff _ (viewAt K m j).injective).mp h2
    · rw [h2, Polynomial.natDegree_C] at hq
      omega
  have hf0 : f ≠ 0 := fun h => hf 0 (by rw [h, MvPolynomial.C_0])
  have hfu0 : MvPolynomial.aeval (shiftAt K m j f) f ≠ 0 := fun h =>
    hf0 (hinj (by rw [h, map_zero]))
  obtain ⟨g, hg⟩ : f ∣ MvPolynomial.aeval (shiftAt K m j f) f := by
    rw [← map_dvd_iff (viewAt K m j), viewAt_shift]
    exact dvd_comp_shift _
  have hg0 : g ≠ 0 := fun h => hfu0 (by rw [hg, h, mul_zero])
  have hgj : MvPolynomial.degreeOf j g ≠ 0 := by
    intro h
    have h1 := congrArg Polynomial.natDegree (viewAt_shift K m j f f)
    rw [Polynomial.natDegree_comp, hq, hg, map_mul, Polynomial.natDegree_mul
      ((map_ne_zero_iff _ (viewAt K m j).injective).mpr hf0)
      ((map_ne_zero_iff _ (viewAt K m j).injective).mpr hg0),
      viewAt_natDegree K m j g, h] at h1
    have h2 : 1 ≤ (viewAt K m j f).natDegree := Nat.one_le_iff_ne_zero.mpr hP
    nlinarith
  have huf := not_isUnit_map (algebraMap K (AlgebraicClosure K)) f j hj
  have hug := not_isUnit_map (algebraMap K (AlgebraicClosure K)) g j hgj
  refine ⟨shiftAt K m j f, hinj, ?_⟩
  have hv : MvPolynomial.eval₂Hom MvPolynomial.C (shiftAt K m j f) f = f * g := hg
  intro v
  have hv' : v = MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f *
      MvPolynomial.map (algebraMap K (AlgebraicClosure K)) g := by
    rw [← map_mul, ← hv]
  refine ⟨?_, fun h => huf ?_, fun h => ?_⟩
  · rw [hv', ← map_mul]
    exact (map_ne_zero_iff _ (MvPolynomial.map_injective _
      (algebraMap K (AlgebraicClosure K)).injective)).mpr (mul_ne_zero hf0 hg0)
  · rw [hv'] at h
    exact isUnit_of_mul_isUnit_left h
  · exact (h.isUnit_or_isUnit hv').elim huf hug
