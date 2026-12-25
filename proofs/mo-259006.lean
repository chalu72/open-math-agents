import OMAStatements.S_mo_259006

import Mathlib

/-!
# MathOverflow 259006 with the convention x (k * i): the Galois group is isomorphic to G

The proof is written for a field F of characteristic zero and an extension K (`p325_general`); `main` is the case
F = ℚ, K = ℂ.
1. B_K = M·diag(α)·M⁻¹ with M invertible, so the characteristic polynomial p of B splits over K as ∏ (X − α(g))
   (`p325_charpoly`, `p325_root_iff`). It is irreducible, hence separable, so α is injective (`p325_inj`) and its
   values are exactly the roots.
2. The splitting field L of p embeds into K and the roots lift to β : G → L; the matrix N = (β(k·i)) is invertible
   and B_L·N = N·diag(β), so the columns of N are eigenvectors for pairwise distinct eigenvalues.
3. If G is trivial, p has degree one and both groups are trivial (`p325_trivial`). Otherwise no root is zero
   (`p325_root_ne_zero`).
4. For σ in the Galois group, the vector (σ β(k))_k is an eigenvector of B_L for σ β(1) = β(h). Expanding it in the
   eigenbasis shows that it is c times column h, and the coordinate k = 1 with β(h) ≠ 0 gives c = 1 (`p325_key`).
   So σ(β(k)) = β(k·h_σ) for all k.
5. Then h_{στ} = h_τ·h_σ, so σ ↦ h_σ⁻¹ is a homomorphism from the Galois group to G; it is injective because an
   element of the Galois group is determined by its action on the roots, and surjective because the Galois group
   acts transitively on the roots of an irreducible polynomial (`p325_gal`).
-/

namespace Mo259006Corrected
open OMA.S_mo_259006

/-- Linear algebra core. `N` is the matrix with entries `β (k * i)`, it is invertible, and
`BL * N = N * diagonal β` (the columns of `N` are eigenvectors of `BL` for the pairwise distinct,
nonzero eigenvalues `β i`). A ring homomorphism `s` that fixes the entries of `BL` and maps every
`β g` to some `β g'` then acts on the values of `β` as a right translation of the group. -/
theorem p325_key {G : Type*} [Group G] [Fintype G] [DecidableEq G] {L : Type*} [Field L]
    (β : G → L) (hinj : Function.Injective β) (hne : ∀ g, β g ≠ 0)
    (N : Matrix G G L) (hN : ∀ k i, N k i = β (k * i)) (hdet : N.det ≠ 0)
    (BL : Matrix G G L) (hBL : BL * N = N * Matrix.diagonal β)
    (s : L →+* L) (hfix : ∀ j k, s (BL j k) = BL j k)
    (hperm : ∀ g, ∃ g', s (β g) = β g') :
    ∃ h : G, ∀ k, s (β k) = β (k * h) := by
  obtain ⟨h, hh⟩ := hperm 1
  refine ⟨h, ?_⟩
  have hU : IsUnit N.det := isUnit_iff_ne_zero.mpr hdet
  obtain ⟨w, hw⟩ : ∃ w : G → L, ∀ k, w k = s (β k) :=
    ⟨fun k => s (β k), fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : G → L, u = Matrix.mulVec N⁻¹ w := ⟨_, rfl⟩
  have hNu : Matrix.mulVec N u = w := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N hU, Matrix.one_mulVec]
  -- `w` is an eigenvector of `BL` for the eigenvalue `β h`
  have hBw : Matrix.mulVec BL w = β h • w := by
    funext j
    have e : (BL * N) j 1 = (N * Matrix.diagonal β) j 1 := by rw [hBL]
    rw [Matrix.mul_apply, Matrix.mul_diagonal, hN j 1, mul_one] at e
    have e2 : ∑ x, BL j x * β x = β j * β 1 := by
      rw [← e]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hN x 1, mul_one]
    have e3 := congrArg s e2
    rw [map_sum, map_mul, hh] at e3
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hw j, mul_comm (β h), ← e3]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, hfix, hw x]
  -- so the coordinates `u` of `w` in the eigenbasis satisfy `diagonal β * u = β h • u`
  have hDu : Matrix.mulVec (Matrix.diagonal β) u = β h • u := by
    have h1 : Matrix.mulVec N (Matrix.mulVec (Matrix.diagonal β) u) =
        Matrix.mulVec N (β h • u) := by
      rw [Matrix.mulVec_mulVec, ← hBL, ← Matrix.mulVec_mulVec, hNu, hBw, Matrix.mulVec_smul,
        hNu]
    have h2 := congrArg (Matrix.mulVec N⁻¹) h1
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul N hU, Matrix.one_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul N hU, Matrix.one_mulVec] at h2
    exact h2
  have hu0 : ∀ g, g ≠ h → u g = 0 := by
    intro g hg
    have e := congrFun hDu g
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at e
    have e' : (β g - β h) * u g = 0 := by rw [sub_mul, e, sub_self]
    rcases mul_eq_zero.mp e' with h0 | h0
    · exact absurd (hinj (sub_eq_zero.mp h0)) hg
    · exact h0
  have hwk : ∀ k, w k = β (k * h) * u h := by
    intro k
    rw [← hNu, Matrix.mulVec, dotProduct, Finset.sum_eq_single h, hN]
    · intro g _ hg
      rw [hu0 g hg, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ h) hmem
  have hc : u h = 1 := by
    have e := hwk 1
    rw [one_mul, hw 1, hh] at e
    have e' : β h * 1 = β h * u h := by rw [mul_one]; exact e
    exact (mul_left_cancel₀ (hne h) e').symm
  intro k
  rw [← hw k, hwk k, hc, mul_one]

/-- The characteristic polynomial of `B`, mapped to `K`, is the product of the `X - α g`. -/
theorem p325_charpoly {F K : Type*} [Field F] [Field K] [Algebra F K]
    {G : Type*} [Fintype G] [DecidableEq G] (α : G → K)
    (M : Matrix G G K) (hdet : M.det ≠ 0) (B : Matrix G G F)
    (hB : B.map (algebraMap F K) = M * Matrix.diagonal α * M⁻¹) :
    Polynomial.map (algebraMap F K) B.charpoly =
      ∏ g : G, (Polynomial.X - Polynomial.C (α g)) := by
  rw [← Matrix.charpoly_map, hB]
  have hU : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨U, hU'⟩ := hU
  rw [← hU', Matrix.charpoly_units_conj, Matrix.charpoly_diagonal]

/-- The roots of `p` in `K` are exactly the values of `α`. -/
theorem p325_root_iff {F K : Type*} [Field F] [Field K] [Algebra F K]
    {G : Type*} [Fintype G] (α : G → K) (p : Polynomial F)
    (hp : Polynomial.map (algebraMap F K) p = ∏ g : G, (Polynomial.X - Polynomial.C (α g)))
    (x : K) : Polynomial.aeval x p = 0 ↔ ∃ g, x = α g := by
  rw [← Polynomial.eval_map_algebraMap, hp, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨g, _, hg⟩
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hg
    exact ⟨g, sub_eq_zero.mp hg⟩
  · rintro ⟨g, hg⟩
    refine ⟨g, Finset.mem_univ g, ?_⟩
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_eq_zero.mpr hg

/-- An irreducible polynomial over a field of characteristic zero is separable, so `α` is
injective. -/
theorem p325_inj {F K : Type*} [Field F] [CharZero F] [Field K] [Algebra F K]
    {G : Type*} [Fintype G] (α : G → K) (p : Polynomial F) (hirr : Irreducible p)
    (hp : Polynomial.map (algebraMap F K) p = ∏ g : G, (Polynomial.X - Polynomial.C (α g))) :
    Function.Injective α := by
  have hsep : (Polynomial.map (algebraMap F K) p).Separable := hirr.separable.map
  have hnd := Polynomial.nodup_roots hsep
  have hr : (∏ g : G, (Polynomial.X - Polynomial.C (α g))).roots =
      Multiset.map α (Finset.univ : Finset G).val := by
    have e : Multiset.map (fun g => Polynomial.X - Polynomial.C (α g))
          (Finset.univ : Finset G).val =
        Multiset.map (fun a => Polynomial.X - Polynomial.C a)
          (Multiset.map α (Finset.univ : Finset G).val) := by
      rw [Multiset.map_map]
      rfl
    rw [Finset.prod_eq_multiset_prod, e, Polynomial.roots_multiset_prod_X_sub_C]
  rw [hp, hr] at hnd
  intro a b hab
  exact Multiset.inj_on_of_nodup_map hnd a (Finset.mem_univ_val a) b (Finset.mem_univ_val b) hab

/-- A root of an irreducible polynomial of degree other than one is nonzero. -/
theorem p325_root_ne_zero {F K : Type*} [Field F] [Field K] [Algebra F K]
    (p : Polynomial F) (hirr : Irreducible p) (hdeg : p.natDegree ≠ 1)
    (x : K) (hx : Polynomial.aeval x p = 0) : x ≠ 0 := by
  intro hx0
  rw [hx0, ← Polynomial.coeff_zero_eq_aeval_zero'] at hx
  have h0 : p.coeff 0 = 0 := (map_eq_zero (algebraMap F K)).mp hx
  have hroot : p.IsRoot 0 := by
    rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero]
    exact h0
  exact hdeg (Polynomial.natDegree_eq_of_degree_eq_some
    (Polynomial.degree_eq_one_of_irreducible_of_root hirr hroot))

/-- The case of the trivial group: a polynomial of degree one has trivial Galois group. -/
theorem p325_trivial {F : Type*} [Field F] {G : Type*} [Group G] [Fintype G] (p : Polynomial F)
    (hdeg : p.natDegree = Fintype.card G) (hcard : Fintype.card G = 1) :
    Nonempty (p.Gal ≃* G) := by
  have hs : p.Splits := Polynomial.Splits.of_natDegree_le_one (by omega)
  have hu1 : Nonempty (Unique p.Gal) := ⟨Polynomial.Gal.uniqueGalOfSplits p hs⟩
  have hu2 : Nonempty (Unique G) := Fintype.card_eq_one_iff_nonempty_unique.mp hcard
  obtain ⟨u1⟩ := hu1
  obtain ⟨u2⟩ := hu2
  exact ⟨MulEquiv.ofUnique⟩

/-- Galois theory part. If the roots of the irreducible monic `p` in its splitting field are
indexed injectively by `β : G → _` and every element of the Galois group acts on them as a right
translation of `G`, then the Galois group is isomorphic to `G`. -/
theorem p325_gal {F : Type*} [Field F] {G : Type*} [Group G] (p : Polynomial F)
    (hirr : Irreducible p) (hmonic : p.Monic)
    (β : G → p.SplittingField) (hinj : Function.Injective β)
    (hroot : ∀ x : p.SplittingField, Polynomial.aeval x p = 0 ↔ ∃ g, x = β g)
    (hmul : ∀ σ : p.Gal, ∃ h : G, ∀ k, σ (β k) = β (k * h)) :
    Nonempty (p.Gal ≃* G) := by
  choose h hh using hmul
  have h1 : h 1 = 1 := by
    apply hinj
    have e := hh 1 1
    rw [one_mul] at e
    rw [← e]
    rfl
  have hmulh : ∀ σ τ : p.Gal, h (σ * τ) = h τ * h σ := by
    intro σ τ
    apply hinj
    have e := hh (σ * τ) 1
    rw [one_mul] at e
    rw [← e]
    change σ (τ (β 1)) = _
    rw [hh τ 1, one_mul, hh σ (h τ)]
  let φ : p.Gal →* G :=
    { toFun := fun σ => (h σ)⁻¹
      map_one' := by rw [h1, inv_one]
      map_mul' := fun σ τ => by rw [hmulh, mul_inv_rev] }
  have hφ : ∀ σ : p.Gal, φ σ = (h σ)⁻¹ := fun _ => rfl
  have hφinj : Function.Injective φ := by
    intro σ τ hστ
    rw [hφ, hφ] at hστ
    have e : h σ = h τ := inv_injective hστ
    apply Polynomial.Gal.ext
    intro x hx
    obtain ⟨g, rfl⟩ := (hroot x).mp (Polynomial.mem_rootSet.mp hx).2
    rw [hh σ g, hh τ g, e]
  have hφsurj : Function.Surjective φ := by
    intro g
    have hy : IsAlgebraic F (β g⁻¹) := Algebra.IsAlgebraic.isAlgebraic _
    have hmin : p = minpoly F (β g⁻¹) :=
      minpoly.eq_of_irreducible_of_monic hirr ((hroot _).mpr ⟨_, rfl⟩) hmonic
    have hev : Polynomial.aeval (β 1) (minpoly F (β g⁻¹)) = 0 := by
      rw [← hmin]
      exact (hroot _).mpr ⟨_, rfl⟩
    obtain ⟨σ', hσ'⟩ := minpoly.exists_algEquiv_of_root hy hev
    obtain ⟨σ, hσ⟩ : ∃ σ : p.Gal, σ (β 1) = β g⁻¹ := ⟨σ', hσ'⟩
    refine ⟨σ, ?_⟩
    rw [hφ]
    have e := hh σ 1
    rw [one_mul] at e
    have e2 : h σ = g⁻¹ := hinj (e.symm.trans hσ)
    rw [e2, inv_inv]
  exact ⟨MulEquiv.ofBijective φ ⟨hφinj, hφsurj⟩⟩

/-- The statement over a general base field `F` of characteristic zero and a general extension
field `K` in which the eigenvalues live. -/
theorem p325_general {F K : Type*} [Field F] [CharZero F] [Field K] [Algebra F K]
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] (α : G → K)
    (M : Matrix G G K) (hM : ∀ k i, M k i = α (k * i)) (hdet : M.det ≠ 0)
    (B : Matrix G G F) (hB : B.map (algebraMap F K) = M * Matrix.diagonal α * M⁻¹)
    (hirr : Irreducible B.charpoly) : Nonempty (B.charpoly.Gal ≃* G) := by
  have hp := p325_charpoly α M hdet B hB
  have hdeg : B.charpoly.natDegree = Fintype.card G := Matrix.charpoly_natDegree_eq_dim B
  by_cases hcard : Fintype.card G = 1
  · exact p325_trivial B.charpoly hdeg hcard
  have hαinj := p325_inj α B.charpoly hirr hp
  have hrootC := p325_root_iff α B.charpoly hp
  -- an embedding of the splitting field into `K`
  have hsplitK : (Polynomial.map (algebraMap F K) B.charpoly).Splits := by
    rw [hp]
    exact Polynomial.Splits.prod fun g _ => Polynomial.Splits.X_sub_C (α g)
  obtain ⟨ι⟩ : Nonempty (B.charpoly.SplittingField →ₐ[F] K) :=
    ⟨Polynomial.IsSplittingField.lift B.charpoly.SplittingField B.charpoly hsplitK⟩
  have hιinj : Function.Injective ι := ι.toRingHom.injective
  have himg := (Polynomial.SplittingField.splits B.charpoly).image_rootSet ι
  -- the roots, lifted to the splitting field
  have hex : ∀ g, ∃ b : B.charpoly.SplittingField, ι b = α g := by
    intro g
    have hm : α g ∈ B.charpoly.rootSet K :=
      Polynomial.mem_rootSet.mpr ⟨hirr.ne_zero, (hrootC _).mpr ⟨g, rfl⟩⟩
    rw [← himg] at hm
    obtain ⟨b, _, hb⟩ := hm
    exact ⟨b, hb⟩
  choose β hβ using hex
  have hβinj : Function.Injective β := fun a b hab => hαinj (by rw [← hβ a, ← hβ b, hab])
  have hrootL : ∀ x : B.charpoly.SplittingField,
      Polynomial.aeval x B.charpoly = 0 ↔ ∃ g, x = β g := by
    intro x
    have e : Polynomial.aeval (ι x) B.charpoly = ι (Polynomial.aeval x B.charpoly) :=
      Polynomial.aeval_algHom_apply ι x _
    constructor
    · intro hx
      obtain ⟨g, hg⟩ := (hrootC (ι x)).mp (by rw [e, hx, map_zero])
      exact ⟨g, hιinj (hg.trans (hβ g).symm)⟩
    · rintro ⟨g, rfl⟩
      apply hιinj
      rw [← e, hβ, map_zero]
      exact (hrootC _).mpr ⟨g, rfl⟩
  have hβne : ∀ g, β g ≠ 0 := fun g =>
    p325_root_ne_zero B.charpoly hirr (by omega) (β g) ((hrootL _).mpr ⟨g, rfl⟩)
  -- the matrices over the splitting field
  obtain ⟨N, hN⟩ : ∃ N : Matrix G G B.charpoly.SplittingField, ∀ k i, N k i = β (k * i) :=
    ⟨Matrix.of fun k i => β (k * i), fun _ _ => rfl⟩
  have hNmap : N.map ι = M := by
    ext k i
    rw [Matrix.map_apply, hN, hβ, hM]
  have hNdet : N.det ≠ 0 := by
    intro h0
    apply hdet
    have e := AlgHom.map_det ι N
    rw [h0, map_zero] at e
    rw [← hNmap]
    exact e.symm
  obtain ⟨BL, hBLdef⟩ : ∃ BL : Matrix G G B.charpoly.SplittingField,
      BL = B.map (algebraMap F B.charpoly.SplittingField) := ⟨_, rfl⟩
  have hBLmap : BL.map ι = B.map (algebraMap F K) := by
    ext j k
    rw [hBLdef, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, AlgHom.commutes]
  have hDmap : (Matrix.diagonal β).map ι = Matrix.diagonal α := by
    rw [Matrix.diagonal_map (map_zero ι)]
    congr 1
    funext g
    exact hβ g
  have hBN : BL * N = N * Matrix.diagonal β := by
    apply Matrix.map_injective hιinj
    change (BL * N).map ι = (N * Matrix.diagonal β).map ι
    rw [Matrix.map_mul, Matrix.map_mul, hBLmap, hNmap, hDmap, hB, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]
  apply p325_gal B.charpoly hirr (Matrix.charpoly_monic B) β hβinj hrootL
  intro σ
  obtain ⟨σ', hσ'⟩ : ∃ σ' : B.charpoly.SplittingField ≃ₐ[F] B.charpoly.SplittingField,
      ∀ x, σ' x = σ x := ⟨σ, fun _ => rfl⟩
  obtain ⟨h, hh⟩ := p325_key β hβinj hβne N hN hNdet BL hBN
    (σ' : B.charpoly.SplittingField →+* B.charpoly.SplittingField)
    (by
      intro j k
      rw [hBLdef, Matrix.map_apply]
      exact AlgEquiv.commutes σ' (B j k))
    (by
      intro g
      apply (hrootL _).mp
      have e : Polynomial.aeval (σ' (β g)) B.charpoly =
          σ' (Polynomial.aeval (β g) B.charpoly) :=
        Polynomial.aeval_algHom_apply σ' (β g) _
      exact e.trans (by rw [(hrootL _).mpr ⟨g, rfl⟩, map_zero]))
  exact ⟨h, fun k => by rw [← hσ']; exact hh k⟩

end Mo259006Corrected

open OMA.S_mo_259006 Mo259006Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_259006.main := by
  intro G _ _ _ α hdet B hB hirr
  exact p325_general α (OMA.S_mo_259006.groupMat α) (fun _ _ => rfl) hdet B hB hirr
