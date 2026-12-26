import OMAStatements.S_mo_176634

import Mathlib

/-!
# Hilbert functions of unions: the two-ideal formula, and no formula for three components

First conjunct (`p396_*` lemmas on the degree t parts): `hilbertFn I t` is the dimension of the space of forms of
degree t minus the dimension of its intersection with I; for homogeneous ideals the degree t part of I + J is the
sum of the degree t parts, so the formula is the dimension formula for a sum and an intersection of subspaces.
The polynomial form follows since two polynomials that agree at infinitely many integers are equal.

Second conjunct, in k[x, y, z, w]: I₁ = J₁ = (z, x), I₂ = (z, y), J₂ = (x, y), I₃ = J₃ = (z, x - y). The sums
agree as ideals and h(I₂) = h(J₂) by exchanging x and z. With A = I₁ ⊓ I₃, the two-ideal formula for (A, I₂) and
(A, J₂) reduces the claim to h(A + I₂) = h(A + J₂) + 1 in degrees t ≥ 1. A + I₂ ≤ A + J₂; the functional
p ↦ (∂p/∂x)(0, 0, 0, 1) vanishes on A + I₂, is 1 on x w^(t-1), and a form of A + J₂ on which it vanishes lies in
A + I₂ (first-order expansion modulo (x², y, z) and x² = x (x - y) + x y). Rank-nullity gives the difference 1.
-/

namespace Mo176634Corrected
open OMA.S_mo_176634

/-- The degree `t` part of an ideal, as a `k`-subspace of the polynomial ring. -/
noncomputable def p396_d {k : Type} [Field k] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k))
    (t : ℕ) : Submodule k (MvPolynomial (Fin n) k) :=
  MvPolynomial.homogeneousSubmodule (Fin n) k t ⊓ I.restrictScalars k

theorem p396_mem_d {k : Type} [Field k] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k))
    (t : ℕ) (p : MvPolynomial (Fin n) k) :
    p ∈ p396_d I t ↔ p.IsHomogeneous t ∧ p ∈ I := by
  simp only [p396_d, Submodule.mem_inf, MvPolynomial.mem_homogeneousSubmodule,
    Submodule.restrictScalars_mem]

theorem p396_fd {k : Type} [Field k] (n t : ℕ) :
    FiniteDimensional k ↥(MvPolynomial.homogeneousSubmodule (Fin n) k t) :=
  Module.Finite.iff_fg.2 (MvPolynomial.homogeneousSubmodule_fg (Fin n) k t)

theorem p396_fd_d {k : Type} [Field k] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)) (t : ℕ) :
    FiniteDimensional k ↥(p396_d I t) := by
  have := p396_fd (k := k) n t
  exact Submodule.finiteDimensional_of_le (inf_le_left : p396_d I t ≤ _)

theorem p396_hd {k : Type} [Field k] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)) (t : ℕ) :
    hilbertFn I t + Module.finrank k ↥(p396_d I t) =
      Module.finrank k ↥(MvPolynomial.homogeneousSubmodule (Fin n) k t) := by
  have := p396_fd (k := k) n t
  have h1 := Submodule.finrank_quotient_add_finrank
    ((I.restrictScalars k).comap (MvPolynomial.homogeneousSubmodule (Fin n) k t).subtype)
  have h2 : Module.finrank k ↥((I.restrictScalars k).comap
      (MvPolynomial.homogeneousSubmodule (Fin n) k t).subtype) =
      Module.finrank k ↥(p396_d I t) := by
    rw [p396_d, ← Submodule.map_comap_subtype]
    exact LinearEquiv.finrank_eq (Submodule.equivSubtypeMap _ _)
  unfold hilbertFn
  omega

theorem p396_two {k : Type} [Field k] {n : ℕ} (I J : Ideal (MvPolynomial (Fin n) k))
    (hI : IsHomogIdeal I) (hJ : IsHomogIdeal J) (t : ℕ) :
    hilbertFn (I ⊓ J) t + hilbertFn (I ⊔ J) t = hilbertFn I t + hilbertFn J t := by
  have := p396_fd_d I t
  have := p396_fd_d J t
  have e1 : p396_d (I ⊓ J) t = p396_d I t ⊓ p396_d J t := by
    ext p
    simp only [Submodule.mem_inf, p396_mem_d]
    tauto
  have e2 : p396_d (I ⊔ J) t = p396_d I t ⊔ p396_d J t := by
    apply le_antisymm
    · intro p hp
      rw [p396_mem_d] at hp
      obtain ⟨hp1, hp2⟩ := hp
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hp2
      have h3 : MvPolynomial.homogeneousComponent t p = p :=
        MvPolynomial.homogeneousComponent_of_mem hp1 |>.trans (if_pos rfl)
      rw [← h3, ← hab, map_add]
      exact Submodule.add_mem_sup
        ((p396_mem_d I t _).2 ⟨MvPolynomial.homogeneousComponent_isHomogeneous t a, hI a ha t⟩)
        ((p396_mem_d J t _).2 ⟨MvPolynomial.homogeneousComponent_isHomogeneous t b, hJ b hb t⟩)
    · apply sup_le
      · intro p hp
        rw [p396_mem_d] at hp ⊢
        exact ⟨hp.1, Ideal.mem_sup_left hp.2⟩
      · intro p hp
        rw [p396_mem_d] at hp ⊢
        exact ⟨hp.1, Ideal.mem_sup_right hp.2⟩
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq (p396_d I t) (p396_d J t)
  rw [← e1, ← e2] at h4
  have h5 := p396_hd (I ⊓ J) t
  have h6 := p396_hd (I ⊔ J) t
  have h7 := p396_hd I t
  have h8 := p396_hd J t
  omega

theorem p396_poly (P Q R S : Polynomial ℚ) (a b c d : ℕ → ℕ)
    (h : ∀ t, a t + b t = c t + d t)
    (hP : ∀ᶠ t : ℕ in Filter.atTop, P.eval (t : ℚ) = a t)
    (hQ : ∀ᶠ t : ℕ in Filter.atTop, Q.eval (t : ℚ) = b t)
    (hR : ∀ᶠ t : ℕ in Filter.atTop, R.eval (t : ℚ) = c t)
    (hS : ∀ᶠ t : ℕ in Filter.atTop, S.eval (t : ℚ) = d t) : P + Q = R + S := by
  apply Polynomial.eq_of_infinite_eval_eq
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hP.and (hQ.and (hR.and hS)))
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => ((m + N : ℕ) : ℚ)) ?_ ?_
  · intro x y hxy
    have h1 : x + N = y + N := Nat.cast_injective hxy
    omega
  · intro m
    obtain ⟨h1, h2, h3, h4⟩ := hN (m + N) (by omega)
    simp only [Set.mem_ofPred_eq, Polynomial.eval_add]
    rw [h1, h2, h3, h4]
    exact_mod_cast h (m + N)

/-- If `K ≤ M` and a linear functional vanishes on `K` and cuts `K` out of `M` in degree `t`
without vanishing on `M` there, the Hilbert functions differ by one. -/
theorem p396_rel {k : Type} [Field k] {n : ℕ} (K M : Ideal (MvPolynomial (Fin n) k)) (t : ℕ)
    (l : MvPolynomial (Fin n) k →ₗ[k] k) (hKM : K ≤ M) (ha : ∀ p ∈ K, l p = 0)
    (hb : ∀ p ∈ M, p.IsHomogeneous t → l p = 0 → p ∈ K)
    (hc : ∃ p ∈ M, p.IsHomogeneous t ∧ l p ≠ 0) :
    hilbertFn K t = hilbertFn M t + 1 := by
  have := p396_fd_d M t
  have h1 := LinearMap.finrank_range_add_finrank_ker (l.domRestrict (p396_d M t))
  have h2 : LinearMap.range (l.domRestrict (p396_d M t)) = ⊤ := by
    obtain ⟨p, hpM, hpt, hp⟩ := hc
    apply LinearMap.range_eq_top.2
    intro c
    refine ⟨(c / l p) • ⟨p, (p396_mem_d M t p).2 ⟨hpt, hpM⟩⟩, ?_⟩
    rw [map_smul, LinearMap.domRestrict_apply, smul_eq_mul]
    exact div_mul_cancel₀ c hp
  have h3 : (LinearMap.ker (l.domRestrict (p396_d M t))).map (p396_d M t).subtype =
      p396_d K t := by
    ext p
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.subtype_apply, p396_mem_d]
    constructor
    · rintro ⟨⟨q, hq⟩, hq0, rfl⟩
      rw [p396_mem_d] at hq
      exact ⟨hq.1, hb q hq.2 hq.1 hq0⟩
    · rintro ⟨hp1, hp2⟩
      exact ⟨⟨p, (p396_mem_d M t p).2 ⟨hp1, hKM hp2⟩⟩, ha p hp2, rfl⟩
  have h4 : Module.finrank k ↥(LinearMap.ker (l.domRestrict (p396_d M t))) =
      Module.finrank k ↥(p396_d K t) := by
    rw [← h3]
    exact LinearEquiv.finrank_eq (Submodule.equivSubtypeMap _ _)
  rw [h2, finrank_top, Module.finrank_self, h4] at h1
  have h5 := p396_hd K t
  have h6 := p396_hd M t
  omega

/-- A linear automorphism matching the degree `t` parts of two ideals. -/
theorem p396_transport {k : Type} [Field k] {n : ℕ} (I J : Ideal (MvPolynomial (Fin n) k))
    (t : ℕ) (e : MvPolynomial (Fin n) k ≃ₗ[k] MvPolynomial (Fin n) k)
    (h : ∀ p, (p.IsHomogeneous t ∧ p ∈ I) ↔ ((e p).IsHomogeneous t ∧ e p ∈ J)) :
    hilbertFn I t = hilbertFn J t := by
  have h1 : p396_d I t = (p396_d J t).comap e.toLinearMap := by
    ext p
    simp only [Submodule.mem_comap, p396_mem_d, LinearEquiv.coe_coe]
    exact h p
  have h2 : Module.finrank k ↥(p396_d I t) = Module.finrank k ↥(p396_d J t) := by
    rw [h1, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  have h5 := p396_hd I t
  have h6 := p396_hd J t
  omega

/-- A span of homogeneous polynomials is a homogeneous ideal. -/
theorem p396_homog_span {k : Type} [Field k] {n : ℕ} (s : Set (MvPolynomial (Fin n) k))
    (h : ∀ x ∈ s, ∃ d : ℕ, x.IsHomogeneous d) : IsHomogIdeal (Ideal.span s) := by
  intro p hp t
  let := MvPolynomial.gradedAlgebra (σ := Fin n) (R := k)
  exact MvPolynomial.homogeneousComponent_mem_of_mem
    (Ideal.homogeneous_span (MvPolynomial.homogeneousSubmodule (Fin n) k) s h) hp t

theorem p396_homog_pair {k : Type} [Field k] {n : ℕ} (a b : MvPolynomial (Fin n) k)
    (ha : a.IsHomogeneous 1) (hb : b.IsHomogeneous 1) :
    IsHomogIdeal (Ideal.span {a, b}) := by
  apply p396_homog_span
  rintro x (rfl | rfl)
  · exact ⟨1, ha⟩
  · exact ⟨1, hb⟩

theorem p396_homog_inf {k : Type} [Field k] {n : ℕ} (I J : Ideal (MvPolynomial (Fin n) k))
    (hI : IsHomogIdeal I) (hJ : IsHomogIdeal J) : IsHomogIdeal (I ⊓ J) :=
  fun p hp t => ⟨hI p hp.1 t, hJ p hp.2 t⟩

theorem p396_pair_le {k : Type} [Field k] {n : ℕ} (a b : MvPolynomial (Fin n) k)
    (N : Ideal (MvPolynomial (Fin n) k)) (ha : a ∈ N) (hb : b ∈ N) :
    Ideal.span {a, b} ≤ N := by
  apply Ideal.span_le.2
  rintro x (rfl | rfl)
  · exact ha
  · exact hb

/-- The line `z = x = 0`. -/
noncomputable def p396_I1 (k : Type) [Field k] : Ideal (MvPolynomial (Fin 4) k) :=
  Ideal.span {MvPolynomial.X 2, MvPolynomial.X 0}

/-- The line `z = y = 0`. -/
noncomputable def p396_I2 (k : Type) [Field k] : Ideal (MvPolynomial (Fin 4) k) :=
  Ideal.span {MvPolynomial.X 2, MvPolynomial.X 1}

/-- The line `z = x - y = 0`. -/
noncomputable def p396_I3 (k : Type) [Field k] : Ideal (MvPolynomial (Fin 4) k) :=
  Ideal.span {MvPolynomial.X 2, MvPolynomial.X 0 - MvPolynomial.X 1}

/-- The line `x = y = 0`. -/
noncomputable def p396_J2 (k : Type) [Field k] : Ideal (MvPolynomial (Fin 4) k) :=
  Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}

/-- Evaluation at the common point `(0, 0, 0, 1)`. -/
noncomputable def p396_eps (k : Type) [Field k] : MvPolynomial (Fin 4) k →ₐ[k] k :=
  MvPolynomial.aeval (fun i : Fin 4 => if i = 3 then (1 : k) else 0)

/-- The substitution `x, y, z ↦ 0`, `w ↦ w`. -/
noncomputable def p396_phim (k : Type) [Field k] :
    MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 4) k :=
  MvPolynomial.aeval (fun i : Fin 4 =>
    MvPolynomial.C (if i = 3 then (1 : k) else 0) * MvPolynomial.X 3)

/-- The functional: derivative in `x` at the point `(0, 0, 0, 1)`. -/
noncomputable def p396_l (k : Type) [Field k] : MvPolynomial (Fin 4) k →ₗ[k] k where
  toFun p := p396_eps k (MvPolynomial.pderiv 0 p)
  map_add' p q := by simp only [map_add]
  map_smul' c p := by simp only [Derivation.map_smul, map_smul, RingHom.id_apply]

theorem p396_eps_X (k : Type) [Field k] :
    p396_eps k (MvPolynomial.X 0) = 0 ∧ p396_eps k (MvPolynomial.X 1) = 0 ∧
    p396_eps k (MvPolynomial.X 2) = 0 ∧ p396_eps k (MvPolynomial.X 3) = 1 := by
  simp [p396_eps]

theorem p396_phim_X (k : Type) [Field k] :
    p396_phim k (MvPolynomial.X 0) = 0 ∧ p396_phim k (MvPolynomial.X 1) = 0 ∧
    p396_phim k (MvPolynomial.X 2) = 0 ∧ p396_phim k (MvPolynomial.X 3) = MvPolynomial.X 3 := by
  simp [p396_phim]

theorem p396_pderiv_X (k : Type) [Field k] :
    MvPolynomial.pderiv 0 (MvPolynomial.X 0 : MvPolynomial (Fin 4) k) = 1 ∧
    MvPolynomial.pderiv 0 (MvPolynomial.X 1 : MvPolynomial (Fin 4) k) = 0 ∧
    MvPolynomial.pderiv 0 (MvPolynomial.X 2 : MvPolynomial (Fin 4) k) = 0 ∧
    MvPolynomial.pderiv 0 (MvPolynomial.X 3 : MvPolynomial (Fin 4) k) = 0 ∧
    MvPolynomial.pderiv 1 (MvPolynomial.X 0 : MvPolynomial (Fin 4) k) = 0 ∧
    MvPolynomial.pderiv 1 (MvPolynomial.X 1 : MvPolynomial (Fin 4) k) = 1 ∧
    MvPolynomial.pderiv 1 (MvPolynomial.X 2 : MvPolynomial (Fin 4) k) = 0 := by
  refine ⟨MvPolynomial.pderiv_X_self 0, MvPolynomial.pderiv_X_of_ne (by decide),
    MvPolynomial.pderiv_X_of_ne (by decide), MvPolynomial.pderiv_X_of_ne (by decide),
    MvPolynomial.pderiv_X_of_ne (by decide), MvPolynomial.pderiv_X_self 1,
    MvPolynomial.pderiv_X_of_ne (by decide)⟩

/-- On a homogeneous polynomial of degree `d` the substitution gives `u(0,0,0,1) * w ^ d`. -/
theorem p396_scale (k : Type) [Field k] (u : MvPolynomial (Fin 4) k) (d : ℕ)
    (hu : u.IsHomogeneous d) :
    p396_phim k u = MvPolynomial.C (p396_eps k u) * MvPolynomial.X 3 ^ d := by
  rw [p396_phim, p396_eps, MvPolynomial.aeval_def, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  have h1 : ∑ i, s i = d := by
    rw [hu.degree_eq_sum_deg_support hs]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)).symm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul, map_prod,
    map_pow, MvPolynomial.algebraMap_eq, Algebra.algebraMap_self, RingHom.id_apply, h1]
  ring

/-- Taylor expansion to first order in `x` at `x = y = z = 0`, modulo `(x ^ 2, y, z)`. -/
theorem p396_taylor (k : Type) [Field k] (N : Ideal (MvPolynomial (Fin 4) k))
    (h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 4) k) ^ 2 ∈ N)
    (h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 4) k) ∈ N)
    (h2 : (MvPolynomial.X 2 : MvPolynomial (Fin 4) k) ∈ N) (q : MvPolynomial (Fin 4) k) :
    q - p396_phim k q - MvPolynomial.X 0 * p396_phim k (MvPolynomial.pderiv 0 q) ∈ N := by
  obtain ⟨f0, f1, f2, f3⟩ := p396_phim_X k
  obtain ⟨d0, d1, d2, d3, -, -, -⟩ := p396_pderiv_X k
  induction q using MvPolynomial.induction_on with
  | C a =>
    have h3 : p396_phim k (MvPolynomial.C a) = MvPolynomial.C a := by
      simp [p396_phim]
    rw [h3, MvPolynomial.pderiv_C, map_zero, mul_zero, sub_self, sub_zero]
    exact N.zero_mem
  | add p q hp hq =>
    have h3 := N.add_mem hp hq
    convert h3 using 1
    simp only [map_add]
    ring
  | mul_X p i hp =>
    fin_cases i
    · have h3 := N.add_mem (N.mul_mem_left (MvPolynomial.X 0) hp)
        (N.mul_mem_right (p396_phim k (MvPolynomial.pderiv 0 p)) h0)
      convert h3 using 1
      simp only [Fin.zero_eta, Fin.isValue, map_mul, f0, MvPolynomial.pderiv_mul, d0, map_add,
        mul_one, mul_zero]
      ring
    · have h3 := N.mul_mem_left p h1
      convert h3 using 1
      simp only [Fin.mk_one, Fin.isValue, map_mul, f1, MvPolynomial.pderiv_mul, d1,
        mul_zero, add_zero, sub_zero]
    · have h3 := N.mul_mem_left p h2
      convert h3 using 1
      simp only [Fin.reduceFinMk, Fin.isValue, map_mul, f2, MvPolynomial.pderiv_mul, d2,
        mul_zero, add_zero, sub_zero]
    · have h3 := N.mul_mem_right (MvPolynomial.X 3) hp
      convert h3 using 1
      simp only [Fin.reduceFinMk, Fin.isValue, map_mul, f3, MvPolynomial.pderiv_mul, d3,
        mul_zero, add_zero]
      ring

theorem p396_phim_I1 (k : Type) [Field k] (p : MvPolynomial (Fin 4) k) (hp : p ∈ p396_I1 k) :
    p396_phim k p = 0 := by
  obtain ⟨f0, f1, f2, f3⟩ := p396_phim_X k
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hp
  simp only [map_add, map_mul, f0, f2, mul_zero, add_zero]

theorem p396_phim_J2 (k : Type) [Field k] (p : MvPolynomial (Fin 4) k) (hp : p ∈ p396_J2 k) :
    p396_phim k p = 0 := by
  obtain ⟨f0, f1, f2, f3⟩ := p396_phim_X k
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hp
  simp only [map_add, map_mul, f0, f1, mul_zero, add_zero]

theorem p396_l_I2 (k : Type) [Field k] (p : MvPolynomial (Fin 4) k) (hp : p ∈ p396_I2 k) :
    p396_l k p = 0 := by
  obtain ⟨e0, e1, e2, e3⟩ := p396_eps_X k
  obtain ⟨d0, d1, d2, d3, -, -, -⟩ := p396_pderiv_X k
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hp
  show p396_eps k (MvPolynomial.pderiv 0 (a * MvPolynomial.X 2 + b * MvPolynomial.X 1)) = 0
  simp only [map_add, MvPolynomial.pderiv_mul, d1, d2, map_mul, e1, e2, mul_zero, add_zero]

theorem p396_l_A (k : Type) [Field k] (p : MvPolynomial (Fin 4) k)
    (hp : p ∈ p396_I1 k ⊓ p396_I3 k) : p396_l k p = 0 := by
  obtain ⟨e0, e1, e2, e3⟩ := p396_eps_X k
  obtain ⟨d0, d1, d2, d3, c0, c1, c2⟩ := p396_pderiv_X k
  obtain ⟨a, b, h1⟩ := Ideal.mem_span_pair.1 hp.1
  obtain ⟨c, d, h3⟩ := Ideal.mem_span_pair.1 hp.2
  have g1 : p396_eps k (MvPolynomial.pderiv 1 p) = 0 := by
    rw [← h1]
    simp only [map_add, MvPolynomial.pderiv_mul, c0, c2, map_mul, e0, e2, mul_zero, add_zero]
  have g2 : p396_eps k (MvPolynomial.pderiv 1 p) = - p396_eps k d := by
    rw [← h3]
    simp only [map_add, map_sub, MvPolynomial.pderiv_mul, c0, c1, c2, map_mul, e0, e1, e2,
      mul_zero, add_zero, zero_sub, sub_self, mul_neg, mul_one, zero_add, map_neg]
  have g3 : p396_eps k (MvPolynomial.pderiv 0 p) = p396_eps k d := by
    rw [← h3]
    simp only [map_add, map_sub, MvPolynomial.pderiv_mul, d0, d1, d2, map_mul, e0, e1, e2,
      mul_zero, add_zero, sub_zero, sub_self, mul_one, zero_add]
  show p396_eps k (MvPolynomial.pderiv 0 p) = 0
  rw [g3]
  rw [g1] at g2
  exact neg_eq_zero.1 g2.symm

theorem p396_step (k : Type) [Field k] (s : ℕ) :
    hilbertFn ((p396_I1 k ⊓ p396_I3 k) ⊔ p396_I2 k) (s + 1) =
      hilbertFn ((p396_I1 k ⊓ p396_I3 k) ⊔ p396_J2 k) (s + 1) + 1 := by
  obtain ⟨e0, e1, e2, e3⟩ := p396_eps_X k
  obtain ⟨d0, d1, d2, d3, -, -, -⟩ := p396_pderiv_X k
  have hz : (MvPolynomial.X 2 : MvPolynomial (Fin 4) k) ∈ p396_I1 k ⊓ p396_I3 k :=
    ⟨Ideal.subset_span (Set.mem_insert _ _), Ideal.subset_span (Set.mem_insert _ _)⟩
  have hxx : (MvPolynomial.X 0 : MvPolynomial (Fin 4) k) * (MvPolynomial.X 0 - MvPolynomial.X 1) ∈
      p396_I1 k ⊓ p396_I3 k :=
    ⟨Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)),
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))⟩
  have hy : (MvPolynomial.X 1 : MvPolynomial (Fin 4) k) ∈ p396_I2 k :=
    Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  apply p396_rel _ _ _ (p396_l k)
  · apply sup_le le_sup_left
    apply p396_pair_le
    · exact Ideal.mem_sup_left hz
    · exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  · intro p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hp
    rw [map_add, p396_l_A k a ha, p396_l_I2 k b hb, add_zero]
  · intro p hp hpt hl
    have h1 : p396_phim k p = 0 := by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hp
      rw [map_add, p396_phim_I1 k a ha.1, p396_phim_J2 k b hb, add_zero]
    have h2 : p396_phim k (MvPolynomial.pderiv 0 p) = 0 := by
      have h3 : (MvPolynomial.pderiv 0 p).IsHomogeneous s := by
        simpa using hpt.pderiv (i := (0 : Fin 4))
      rw [p396_scale k _ s h3]
      have h4 : p396_eps k (MvPolynomial.pderiv 0 p) = 0 := hl
      rw [h4, map_zero, zero_mul]
    have h5 := p396_taylor k ((p396_I1 k ⊓ p396_I3 k) ⊔ p396_I2 k) ?_
      (Ideal.mem_sup_right hy) (Ideal.mem_sup_left hz) p
    · rw [h1, h2, mul_zero, sub_zero, sub_zero] at h5
      exact h5
    · have h6 : (MvPolynomial.X 0 : MvPolynomial (Fin 4) k) ^ 2 =
          MvPolynomial.X 0 * (MvPolynomial.X 0 - MvPolynomial.X 1) +
            MvPolynomial.X 0 * MvPolynomial.X 1 := by ring
      rw [h6]
      exact Ideal.add_mem _ (Ideal.mem_sup_left hxx)
        (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hy))
  · refine ⟨MvPolynomial.X 0 * MvPolynomial.X 3 ^ s, ?_, ?_, ?_⟩
    · exact Ideal.mem_sup_right
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    · have h1 := (MvPolynomial.isHomogeneous_X k (0 : Fin 4)).mul
        (MvPolynomial.isHomogeneous_X_pow (R := k) (3 : Fin 4) s)
      rwa [add_comm] at h1
    · show p396_eps k (MvPolynomial.pderiv 0
        (MvPolynomial.X 0 * MvPolynomial.X 3 ^ s)) ≠ 0
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, d0, d3, mul_zero, add_zero,
        one_mul, map_pow, e3, one_pow, ne_eq, one_ne_zero, not_false_eq_true]

/-- The two lines `z = y = 0` and `x = y = 0` have the same Hilbert function. -/
theorem p396_lines (k : Type) [Field k] (t : ℕ) :
    hilbertFn (p396_I2 k) t = hilbertFn (p396_J2 k) t := by
  have hinv : ∀ p : MvPolynomial (Fin 4) k,
      MvPolynomial.rename (Equiv.swap (0 : Fin 4) 2)
        (MvPolynomial.rename (Equiv.swap (0 : Fin 4) 2) p) = p := by
    intro p
    rw [MvPolynomial.rename_rename]
    have h1 : (⇑(Equiv.swap (0 : Fin 4) 2) ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) = id := by
      funext i
      exact Equiv.swap_apply_self _ _ i
    rw [h1, MvPolynomial.rename_id_apply]
  have s0 : Equiv.swap (0 : Fin 4) 2 0 = 2 := by decide
  have s1 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by decide
  have s2 : Equiv.swap (0 : Fin 4) 2 2 = 0 := by decide
  have h12 : ∀ p ∈ p396_I2 k, MvPolynomial.rename (Equiv.swap (0 : Fin 4) 2) p ∈ p396_J2 k := by
    intro p hp
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hp
    rw [map_add, map_mul, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X, s1, s2]
    exact Ideal.mem_span_pair.2 ⟨_, _, rfl⟩
  have h21 : ∀ p ∈ p396_J2 k, MvPolynomial.rename (Equiv.swap (0 : Fin 4) 2) p ∈ p396_I2 k := by
    intro p hp
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hp
    rw [map_add, map_mul, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X, s0, s1]
    exact Ideal.mem_span_pair.2 ⟨_, _, rfl⟩
  apply p396_transport _ _ t (MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 4) 2)).toLinearEquiv
  intro p
  have h3 : (MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 4) 2)).toLinearEquiv p =
      MvPolynomial.rename (Equiv.swap (0 : Fin 4) 2) p := rfl
  rw [h3, MvPolynomial.IsHomogeneous.rename_isHomogeneous_iff (Equiv.injective _)]
  constructor
  · exact fun h => ⟨h.1, h12 p h.2⟩
  · intro h
    refine ⟨h.1, ?_⟩
    have h4 := h21 _ h.2
    rwa [hinv] at h4

theorem p396_three (k : Type) [Field k] :
    ∃ I₁ I₂ I₃ J₁ J₂ J₃ : Ideal (MvPolynomial (Fin 4) k),
      (IsHomogIdeal I₁ ∧ IsHomogIdeal I₂ ∧ IsHomogIdeal I₃ ∧
        IsHomogIdeal J₁ ∧ IsHomogIdeal J₂ ∧ IsHomogIdeal J₃) ∧
      (∀ t : ℕ, hilbertFn I₁ t = hilbertFn J₁ t ∧ hilbertFn I₂ t = hilbertFn J₂ t ∧
        hilbertFn I₃ t = hilbertFn J₃ t ∧
        hilbertFn (I₁ ⊔ I₂) t = hilbertFn (J₁ ⊔ J₂) t ∧
        hilbertFn (I₁ ⊔ I₃) t = hilbertFn (J₁ ⊔ J₃) t ∧
        hilbertFn (I₂ ⊔ I₃) t = hilbertFn (J₂ ⊔ J₃) t ∧
        hilbertFn (I₁ ⊔ I₂ ⊔ I₃) t = hilbertFn (J₁ ⊔ J₂ ⊔ J₃) t) ∧
      (∀ t : ℕ, 1 ≤ t → hilbertFn (I₁ ⊓ I₂ ⊓ I₃) t + 1 = hilbertFn (J₁ ⊓ J₂ ⊓ J₃) t) := by
  have hX : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) k).IsHomogeneous 1 :=
    fun i => MvPolynomial.isHomogeneous_X k i
  have hI1 : IsHomogIdeal (p396_I1 k) := p396_homog_pair _ _ (hX 2) (hX 0)
  have hI2 : IsHomogIdeal (p396_I2 k) := p396_homog_pair _ _ (hX 2) (hX 1)
  have hI3 : IsHomogIdeal (p396_I3 k) := p396_homog_pair _ _ (hX 2) ((hX 0).sub (hX 1))
  have hJ2 : IsHomogIdeal (p396_J2 k) := p396_homog_pair _ _ (hX 0) (hX 1)
  have m20 : (MvPolynomial.X 2 : MvPolynomial (Fin 4) k) ∈ p396_I1 k :=
    Ideal.subset_span (Set.mem_insert _ _)
  have m00 : (MvPolynomial.X 0 : MvPolynomial (Fin 4) k) ∈ p396_I1 k :=
    Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have m22 : (MvPolynomial.X 2 : MvPolynomial (Fin 4) k) ∈ p396_I2 k :=
    Ideal.subset_span (Set.mem_insert _ _)
  have m12 : (MvPolynomial.X 1 : MvPolynomial (Fin 4) k) ∈ p396_I2 k :=
    Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have m23 : (MvPolynomial.X 2 : MvPolynomial (Fin 4) k) ∈ p396_I3 k :=
    Ideal.subset_span (Set.mem_insert _ _)
  have m03 : (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 4) k) ∈ p396_I3 k :=
    Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have n0 : (MvPolynomial.X 0 : MvPolynomial (Fin 4) k) ∈ p396_J2 k :=
    Ideal.subset_span (Set.mem_insert _ _)
  have n1 : (MvPolynomial.X 1 : MvPolynomial (Fin 4) k) ∈ p396_J2 k :=
    Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have e12 : p396_I1 k ⊔ p396_I2 k = p396_I1 k ⊔ p396_J2 k := by
    apply le_antisymm
    · exact sup_le le_sup_left
        (p396_pair_le _ _ _ (Ideal.mem_sup_left m20) (Ideal.mem_sup_right n1))
    · exact sup_le le_sup_left
        (p396_pair_le _ _ _ (Ideal.mem_sup_left m00) (Ideal.mem_sup_right m12))
  have e23 : p396_I2 k ⊔ p396_I3 k = p396_J2 k ⊔ p396_I3 k := by
    apply le_antisymm
    · exact sup_le
        (p396_pair_le _ _ _ (Ideal.mem_sup_right m23) (Ideal.mem_sup_left n1)) le_sup_right
    · refine sup_le (p396_pair_le _ _ _ ?_ (Ideal.mem_sup_left m12)) le_sup_right
      have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 4) k) =
          (MvPolynomial.X 0 - MvPolynomial.X 1) + MvPolynomial.X 1 := by ring
      rw [h1]
      exact Ideal.add_mem _ (Ideal.mem_sup_right m03) (Ideal.mem_sup_left m12)
  refine ⟨p396_I1 k, p396_I2 k, p396_I3 k, p396_I1 k, p396_J2 k, p396_I3 k,
    ⟨hI1, hI2, hI3, hI1, hJ2, hI3⟩, fun t => ⟨rfl, p396_lines k t, rfl, ?_, rfl, ?_, ?_⟩, ?_⟩
  · rw [e12]
  · rw [e23]
  · rw [e12]
  · intro t ht
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have hA := p396_homog_inf _ _ hI1 hI3
    have h1 := p396_two _ _ hA hI2 (s + 1)
    have h2 := p396_two _ _ hA hJ2 (s + 1)
    have h3 := p396_step k s
    have h4 := p396_lines k (s + 1)
    rw [inf_right_comm (p396_I1 k) (p396_I2 k) (p396_I3 k),
      inf_right_comm (p396_I1 k) (p396_J2 k) (p396_I3 k)]
    omega

end Mo176634Corrected

open OMA.S_mo_176634 Mo176634Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_176634.main := by
  refine ⟨?_, fun k _ => p396_three k⟩
  intro k _ n I J hI hJ
  exact ⟨p396_two I J hI hJ, fun P Q R S hP hQ hR hS =>
    p396_poly P Q R S _ _ _ _ (p396_two I J hI hJ) hP hQ hR hS⟩
