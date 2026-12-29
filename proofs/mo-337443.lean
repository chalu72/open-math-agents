import OMAStatements.S_mo_337443

import Mathlib

/-!
# mo-337443: surjections of power series rings over a complete local ring

R = A[[x]] is complete for its maximal ideal M (coefficientwise limits). Lift the variables of the target exactly;
their linear parts are independent in M/(m_A R + M²), so m ≤ n; complete them by elements of the kernel to a
family t whose linear parts span. By Nakayama M = m_A R + (t). The A-algebra map x_i ↦ t_i exists by completeness,
is surjective (surjective modulo powers of M), and a surjective endomorphism of a Noetherian ring is injective.
-/

namespace Mo337443Corrected
open OMA.S_mo_337443
open scoped BigOperators

theorem p535_smul_top {B : Type} [CommRing B] (J : Ideal B) : (J • ⊤ : Submodule B B) = J :=
  Ideal.mul_top J

theorem p535_smodEq {B : Type} [CommRing B] (J : Ideal B) (x y : B) :
    x ≡ y [SMOD (J • ⊤ : Submodule B B)] ↔ x - y ∈ J := by
  rw [SModEq.sub_mem, p535_smul_top]

theorem p535_map_C {A : Type} [CommRing A] (n p : ℕ)
    (φ : MvPowerSeries (Fin n) A →ₐ[A] MvPowerSeries (Fin p) A) (a : A) :
    φ (MvPowerSeries.C a) = MvPowerSeries.C a :=
  φ.commutes a

theorem p535_mem_max {A : Type} [CommRing A] [IsLocalRing A] (n : ℕ) (g : MvPowerSeries (Fin n) A) :
    g ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) A) ↔
      MvPowerSeries.constantCoeff g ∈ IsLocalRing.maximalIdeal A := by
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
    MvPowerSeries.isUnit_iff_constantCoeff]

theorem p535_X_mem {A : Type} [CommRing A] [IsLocalRing A] (n : ℕ) (s : Fin n) :
    (MvPowerSeries.X s : MvPowerSeries (Fin n) A) ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) A) := by
  rw [p535_mem_max, MvPowerSeries.constantCoeff_X]
  exact Ideal.zero_mem _

theorem p535_dec {A : Type} [CommRing A] (n : ℕ) (g : MvPowerSeries (Fin n) A) :
    ∃ h : Fin n → MvPowerSeries (Fin n) A,
      g = MvPowerSeries.C (MvPowerSeries.constantCoeff g) + ∑ s, MvPowerSeries.X s * h s ∧
      ∀ s d, MvPowerSeries.coeff d (h s) = 0 ∨
        MvPowerSeries.coeff d (h s) = MvPowerSeries.coeff (d + Finsupp.single s 1) g := by
  have key : ∃ H : Fin n → MvPowerSeries (Fin n) A, ∀ s d, MvPowerSeries.coeff d (H s) =
      if (∀ s' : Fin n, s' < s → d s' = 0) then MvPowerSeries.coeff (d + Finsupp.single s 1) g else 0 :=
    ⟨fun s d => if (∀ s' : Fin n, s' < s → d s' = 0) then
      MvPowerSeries.coeff (d + Finsupp.single s 1) g else 0, fun s d => rfl⟩
  obtain ⟨H, hH⟩ := key
  refine ⟨H, ?_, ?_⟩
  · refine MvPowerSeries.ext (fun D => ?_)
    rw [map_add, map_sum]
    by_cases hD : D = 0
    · subst hD
      rw [MvPowerSeries.coeff_zero_C, Finset.sum_eq_zero (fun s _ => MvPowerSeries.coeff_zero_X_mul _ s),
        add_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    · rw [MvPowerSeries.coeff_C_of_ne_zero hD, zero_add]
      have hne : (Finset.univ.filter (fun s : Fin n => D s ≠ 0)).Nonempty := by
        by_contra hcon
        rw [Finset.not_nonempty_iff_eq_empty] at hcon
        refine hD (Finsupp.ext (fun s => ?_))
        by_contra hs
        have : s ∈ Finset.univ.filter (fun s : Fin n => D s ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
        rw [hcon] at this
        exact Finset.notMem_empty s this
      obtain ⟨s0, hs0⟩ : ∃ s0, s0 = (Finset.univ.filter (fun s : Fin n => D s ≠ 0)).min' hne := ⟨_, rfl⟩
      have hs0D : D s0 ≠ 0 := by
        have := Finset.min'_mem _ hne
        rw [← hs0] at this
        exact (Finset.mem_filter.mp this).2
      have hmin : ∀ s : Fin n, D s ≠ 0 → s0 ≤ s := by
        intro s hs
        rw [hs0]
        exact Finset.min'_le _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)
      have hle0 : Finsupp.single s0 1 ≤ D := by
        refine Finsupp.le_def.mpr (fun i => ?_)
        rw [Finsupp.single_apply]
        split_ifs with hi
        · subst hi
          exact Nat.one_le_iff_ne_zero.mpr hs0D
        · exact Nat.zero_le _
      rw [Finset.sum_eq_single s0]
      · rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, if_pos hle0, one_mul, hH, if_pos,
          tsub_add_cancel_of_le hle0]
        intro s' hs'
        rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (ne_of_gt hs'), Nat.sub_zero]
        by_contra hc
        exact absurd (hmin s' hc) (not_le.mpr hs')
      · intro s _ hs
        rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
        split_ifs with hle
        · rw [one_mul, hH, if_neg]
          intro hall
          have h1 : D s ≠ 0 := by
            have := Finsupp.le_def.mp hle s
            rw [Finsupp.single_eq_same] at this
            omega
          have h2 : s0 < s := lt_of_le_of_ne (hmin s h1) (fun h => hs h.symm)
          have h3 := hall s0 h2
          rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (ne_of_gt h2), Nat.sub_zero] at h3
          exact hs0D h3
        · rfl
      · intro h
        exact absurd (Finset.mem_univ s0) h
  · intro s d
    rw [hH]
    by_cases hc : ∀ s' : Fin n, s' < s → d s' = 0
    · right
      exact if_pos hc
    · left
      exact if_neg hc

theorem p535_F_mul {A : Type} [CommRing A] (I : Ideal A) (n i j : ℕ) (g h : MvPowerSeries (Fin n) A)
    (hg : ∀ d, MvPowerSeries.coeff d g ∈ I ^ (i - Finsupp.degree d))
    (hh : ∀ d, MvPowerSeries.coeff d h ∈ I ^ (j - Finsupp.degree d)) :
    ∀ d, MvPowerSeries.coeff d (g * h) ∈ I ^ (i + j - Finsupp.degree d) := by
  intro d
  rw [MvPowerSeries.coeff_mul]
  refine Ideal.sum_mem _ (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hdeg : Finsupp.degree d = Finsupp.degree p.1 + Finsupp.degree p.2 := by
    rw [← hp, map_add]
  have hmem := Ideal.mul_mem_mul (hg p.1) (hh p.2)
  rw [← pow_add] at hmem
  exact Ideal.pow_le_pow_right (by omega) hmem

theorem p535_coeff_of_mem_pow {A : Type} [CommRing A] [IsLocalRing A] (n k : ℕ) :
    ∀ g : MvPowerSeries (Fin n) A, g ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) A) ^ k →
      ∀ d, MvPowerSeries.coeff d g ∈ IsLocalRing.maximalIdeal A ^ (k - Finsupp.degree d) := by
  induction k with
  | zero =>
    intro g _ d
    rw [Nat.zero_sub, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ k ih =>
    intro g hg
    rw [pow_succ] at hg
    refine Submodule.smul_induction_on
      (p := fun g : MvPowerSeries (Fin n) A => ∀ d, MvPowerSeries.coeff d g ∈
        IsLocalRing.maximalIdeal A ^ (k + 1 - Finsupp.degree d)) hg (fun a ha b hb => ?_)
      (fun x y hx hy d => ?_)
    · have hb' : ∀ d, MvPowerSeries.coeff d b ∈ IsLocalRing.maximalIdeal A ^ (1 - Finsupp.degree d) := by
        intro d
        by_cases hd : d = 0
        · subst hd
          rw [map_zero, Nat.sub_zero, pow_one, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
          exact (p535_mem_max n b).mp hb
        · have hd' : Finsupp.degree d ≠ 0 := fun h0 => hd ((Finsupp.degree_eq_zero_iff d).mp h0)
          rw [show 1 - Finsupp.degree d = 0 by omega, pow_zero, Ideal.one_eq_top]
          exact Submodule.mem_top
      exact p535_F_mul _ n k 1 a b (ih a ha) hb'
    · rw [map_add]
      exact Ideal.add_mem _ (hx d) (hy d)

theorem p535_C_mem_pow {A : Type} [CommRing A] [IsLocalRing A] (n k : ℕ) (a : A)
    (ha : a ∈ IsLocalRing.maximalIdeal A ^ k) :
    (MvPowerSeries.C a : MvPowerSeries (Fin n) A) ∈
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) A) ^ k := by
  have h1 : Ideal.map (MvPowerSeries.C : A →+* MvPowerSeries (Fin n) A) (IsLocalRing.maximalIdeal A) ≤
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) A) := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, p535_mem_max, MvPowerSeries.constantCoeff_C]
    exact hx
  have h2 := Ideal.mem_map_of_mem (MvPowerSeries.C : A →+* MvPowerSeries (Fin n) A) ha
  rw [Ideal.map_pow] at h2
  exact Ideal.pow_right_mono h1 k h2

theorem p535_mem_pow_of_coeff {A : Type} [CommRing A] [IsLocalRing A] (n k : ℕ) :
    ∀ g : MvPowerSeries (Fin n) A,
      (∀ d, MvPowerSeries.coeff d g ∈ IsLocalRing.maximalIdeal A ^ (k - Finsupp.degree d)) →
      g ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) A) ^ k := by
  induction k with
  | zero =>
    intro g _
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ k ih =>
    intro g hg
    obtain ⟨h, hgh, hh⟩ := p535_dec n g
    rw [hgh]
    refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ (fun s _ => ?_))
    · refine p535_C_mem_pow n (k + 1) _ ?_
      have h0 := hg 0
      rw [map_zero, Nat.sub_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
      exact h0
    · rw [pow_succ']
      refine Ideal.mul_mem_mul (p535_X_mem n s) (ih (h s) (fun d => ?_))
      rcases hh s d with h0 | h1
      · rw [h0]
        exact Ideal.zero_mem _
      · rw [h1]
        have h2 := hg (d + Finsupp.single s 1)
        rw [map_add, Finsupp.degree_single, Nat.add_sub_add_right] at h2
        exact h2

theorem p535_precomplete {A : Type} [CommRing A] [IsLocalRing A]
    [hA : IsPrecomplete (IsLocalRing.maximalIdeal A) A] (n : ℕ) :
    IsPrecomplete (IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) A)) (MvPowerSeries (Fin n) A) := by
  refine ⟨fun g hg => ?_⟩
  have hg' : ∀ a b : ℕ, a ≤ b →
      g a - g b ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) A) ^ a :=
    fun a b hab => (p535_smodEq _ _ _).mp (hg hab)
  have hc : ∀ d : Fin n →₀ ℕ, ∃ L : A, ∀ k : ℕ,
      MvPowerSeries.coeff d (g (k + Finsupp.degree d)) - L ∈ IsLocalRing.maximalIdeal A ^ k := by
    intro d
    have hcau : ∀ a b : ℕ, a ≤ b → MvPowerSeries.coeff d (g (a + Finsupp.degree d)) -
        MvPowerSeries.coeff d (g (b + Finsupp.degree d)) ∈ IsLocalRing.maximalIdeal A ^ a := by
      intro a b hab
      have h := p535_coeff_of_mem_pow n (a + Finsupp.degree d) _
        (hg' (a + Finsupp.degree d) (b + Finsupp.degree d) (by omega)) d
      rw [Nat.add_sub_cancel, map_sub] at h
      exact h
    obtain ⟨L, hL⟩ := IsPrecomplete.prec hA
      (f := fun k => MvPowerSeries.coeff d (g (k + Finsupp.degree d)))
      (@fun a b hab => (p535_smodEq _ _ _).mpr (hcau a b hab))
    exact ⟨L, fun k => (p535_smodEq _ _ _).mp (hL k)⟩
  choose L hL using hc
  obtain ⟨L', hL'⟩ : ∃ L' : MvPowerSeries (Fin n) A, ∀ d, MvPowerSeries.coeff d L' = L d :=
    ⟨fun d => L d, fun d => rfl⟩
  refine ⟨L', fun k => (p535_smodEq _ _ _).mpr ?_⟩
  refine p535_mem_pow_of_coeff n k _ (fun d => ?_)
  rw [map_sub, hL']
  by_cases hk : k ≤ Finsupp.degree d
  · rw [Nat.sub_eq_zero_of_le hk, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  · have h := hL d (k - Finsupp.degree d)
    rw [Nat.sub_add_cancel (by omega)] at h
    exact h

theorem p535_exists_eval {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B)
    [IsAdicComplete I B] (n : ℕ) (b : Fin n → B) (hb : ∀ i, b i ∈ I) :
    ∃ φ : MvPowerSeries (Fin n) A →ₐ[A] B, ∀ i, φ (MvPowerSeries.X i) = b i := by
  obtain ⟨av, hav⟩ : ∃ av : MvPolynomial (Fin n) A →+* B, ∀ p, av p = MvPolynomial.aeval b p :=
    ⟨(MvPolynomial.aeval b : MvPolynomial (Fin n) A →ₐ[A] B).toRingHom, fun p => rfl⟩
  have hle : ∀ N : ℕ, MvPolynomial.idealOfVars (Fin n) A ^ N ≤ (I ^ N).comap av := by
    intro N
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    refine Ideal.pow_right_mono ?_ N
    rw [Ideal.map_le_iff_le_comap, MvPolynomial.idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    show av (MvPolynomial.X i) ∈ I
    rw [hav, MvPolynomial.aeval_X]
    exact hb i
  have hcoe : ∀ (N : ℕ) (p : MvPolynomial (Fin n) A),
      MvPowerSeries.truncTotalAlgHom (Fin n) A N (p : MvPowerSeries (Fin n) A) =
        Ideal.Quotient.mk (MvPolynomial.idealOfVars (Fin n) A ^ N) p :=
    fun N p => (MvPowerSeries.truncTotalAlgHom (Fin n) A N).commutes p
  have hρ : ∃ ρ : (N : ℕ) → MvPowerSeries (Fin n) A →+* B ⧸ I ^ N, ∀ N g, ρ N g =
      Ideal.quotientMap (I ^ N) av (hle N) (MvPowerSeries.truncTotalAlgHom (Fin n) A N g) :=
    ⟨fun N => (Ideal.quotientMap (I ^ N) av (hle N)).comp
      (MvPowerSeries.truncTotalAlgHom (Fin n) A N).toRingHom, fun N g => rfl⟩
  obtain ⟨ρ, hρ⟩ := hρ
  have hρcoe : ∀ (N : ℕ) (p : MvPolynomial (Fin n) A),
      ρ N (p : MvPowerSeries (Fin n) A) = Ideal.Quotient.mk (I ^ N) (av p) := by
    intro N p
    rw [hρ, hcoe, Ideal.quotientMap_mk]
  have hρC : ∀ (N : ℕ) (a : A), ρ N (algebraMap A (MvPowerSeries (Fin n) A) a) =
      algebraMap A (B ⧸ I ^ N) a := by
    intro N a
    rw [← MvPowerSeries.c_eq_algebraMap, ← MvPolynomial.coe_C, hρcoe, hav, MvPolynomial.aeval_C]
    rfl
  have hψ : ∃ ψ : (N : ℕ) → MvPowerSeries (Fin n) A →ₐ[A] B ⧸ I ^ N, ∀ N g, ψ N g = ρ N g :=
    ⟨fun N => { ρ N with commutes' := hρC N }, fun N g => rfl⟩
  obtain ⟨ψ, hψ⟩ := hψ
  have hcomp : ∀ {m k : ℕ} (hmk : m ≤ k),
      (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right hmk)).comp (ψ k) = ψ m := by
    intro m k hmk
    refine AlgHom.ext (fun g => ?_)
    rw [AlgHom.comp_apply, hψ, hψ, hρ, hρ]
    show Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right hmk)
      (Ideal.quotientMap (I ^ k) av (hle k) (Ideal.Quotient.mk _ (MvPowerSeries.truncTotal k g))) =
      Ideal.quotientMap (I ^ m) av (hle m) (Ideal.Quotient.mk _ (MvPowerSeries.truncTotal m g))
    rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.Quotient.factorₐ_apply_mk,
      Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← map_sub]
    exact hle m (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars hmk (le_refl m) g)
  refine ⟨IsAdicComplete.liftAlgHom I ψ hcomp, fun i => ?_⟩
  refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr (fun N => (p535_smodEq _ _ _).mpr ?_)
  rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  refine (IsAdicComplete.mk_liftAlgHom I ψ hcomp N (MvPowerSeries.X i)).trans ?_
  rw [hψ, ← MvPolynomial.coe_X, hρcoe, hav, MvPolynomial.aeval_X]

theorem p535_loc {A : Type} [CommRing A] [IsLocalRing A] (n p : ℕ)
    (φ : MvPowerSeries (Fin n) A →ₐ[A] MvPowerSeries (Fin p) A) (g : MvPowerSeries (Fin n) A)
    (hg : MvPowerSeries.constantCoeff g ∈ IsLocalRing.maximalIdeal A) :
    MvPowerSeries.constantCoeff (φ g) ∈ IsLocalRing.maximalIdeal A := by
  by_contra hc
  obtain ⟨c, hcdef⟩ : ∃ c, c = MvPowerSeries.constantCoeff (φ g) := ⟨_, rfl⟩
  rw [← hcdef, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hc
  have hu : IsUnit (MvPowerSeries.C c - g : MvPowerSeries (Fin n) A) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, MvPowerSeries.constantCoeff_C]
    by_contra hnu
    have h1 : c - MvPowerSeries.constantCoeff g ∈ IsLocalRing.maximalIdeal A := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact hnu
    have h2 : c ∈ IsLocalRing.maximalIdeal A := by
      have h3 := Ideal.add_mem _ h1 hg
      rw [sub_add_cancel] at h3
      exact h3
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h2
    exact h2 hc
  have hu2 : IsUnit (φ (MvPowerSeries.C c - g)) := hu.map φ
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_sub, p535_map_C,
    MvPowerSeries.constantCoeff_C, ← hcdef, sub_self] at hu2
  exact not_isUnit_zero hu2

theorem p535_loc' {A : Type} [CommRing A] [IsLocalRing A] (n p : ℕ)
    (φ : MvPowerSeries (Fin n) A →ₐ[A] MvPowerSeries (Fin p) A) (g : MvPowerSeries (Fin n) A)
    (hg : MvPowerSeries.constantCoeff (φ g) ∈ IsLocalRing.maximalIdeal A) :
    MvPowerSeries.constantCoeff g ∈ IsLocalRing.maximalIdeal A := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hg ⊢
  intro hu
  exact hg (MvPowerSeries.isUnit_iff_constantCoeff.mp
    ((MvPowerSeries.isUnit_iff_constantCoeff.mpr hu).map φ))

noncomputable def p535_L (A : Type) [CommRing A] [IsLocalRing A] (n : ℕ) :
    MvPowerSeries (Fin n) A →+ (Fin n → IsLocalRing.ResidueField A) where
  toFun g l := IsLocalRing.residue A (MvPowerSeries.coeff (Finsupp.single l 1) g)
  map_zero' := by
    funext l
    show IsLocalRing.residue A (MvPowerSeries.coeff (Finsupp.single l 1) (0 : MvPowerSeries (Fin n) A)) = 0
    rw [map_zero, map_zero]
  map_add' x y := by
    funext l
    show IsLocalRing.residue A (MvPowerSeries.coeff (Finsupp.single l 1) (x + y)) =
      IsLocalRing.residue A (MvPowerSeries.coeff (Finsupp.single l 1) x) +
      IsLocalRing.residue A (MvPowerSeries.coeff (Finsupp.single l 1) y)
    rw [map_add, map_add]

theorem p535_L_apply {A : Type} [CommRing A] [IsLocalRing A] (n : ℕ) (g : MvPowerSeries (Fin n) A)
    (l : Fin n) : p535_L A n g l =
      IsLocalRing.residue A (MvPowerSeries.coeff (Finsupp.single l 1) g) := rfl

theorem p535_L_C {A : Type} [CommRing A] [IsLocalRing A] (n : ℕ) (a : A) :
    p535_L A n (MvPowerSeries.C a) = 0 := by
  funext l
  rw [p535_L_apply, MvPowerSeries.coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero), map_zero]
  rfl

theorem p535_L_X {A : Type} [CommRing A] [IsLocalRing A] (n : ℕ) (s : Fin n) :
    p535_L A n (MvPowerSeries.X s) = Pi.single s 1 := by
  funext l
  rw [p535_L_apply, MvPowerSeries.coeff_index_single_X]
  by_cases h : l = s
  · subst h
    rw [if_pos rfl, map_one, Pi.single_eq_same]
  · rw [if_neg h, map_zero, Pi.single_eq_of_ne h]

theorem p535_coeff_single_mul {A : Type} [CommRing A] (n : ℕ) (r g : MvPowerSeries (Fin n) A)
    (l : Fin n) : MvPowerSeries.coeff (Finsupp.single l 1) (r * g) =
      MvPowerSeries.constantCoeff r * MvPowerSeries.coeff (Finsupp.single l 1) g +
      MvPowerSeries.coeff (Finsupp.single l 1) r * MvPowerSeries.constantCoeff g := by
  have hanti : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, hanti,
    Finset.sum_pair (by decide)]
  simp only [Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map_fst, Prod.map_snd,
    Finsupp.single_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem p535_L_mul {A : Type} [CommRing A] [IsLocalRing A] (n : ℕ) (r g : MvPowerSeries (Fin n) A)
    (hg : MvPowerSeries.constantCoeff g ∈ IsLocalRing.maximalIdeal A) :
    p535_L A n (r * g) = IsLocalRing.residue A (MvPowerSeries.constantCoeff r) • p535_L A n g := by
  funext l
  rw [Pi.smul_apply, p535_L_apply, p535_L_apply, smul_eq_mul, p535_coeff_single_mul, map_add, map_mul,
    map_mul, (IsLocalRing.residue_eq_zero_iff _).mpr hg, mul_zero, add_zero]

theorem p535_L_zero {A : Type} [CommRing A] [IsLocalRing A] (n : ℕ) (g : MvPowerSeries (Fin n) A)
    (hL : p535_L A n g = 0) : ∃ h : Fin n → MvPowerSeries (Fin n) A,
      g = MvPowerSeries.C (MvPowerSeries.constantCoeff g) + ∑ s, MvPowerSeries.X s * h s ∧
      ∀ s, MvPowerSeries.constantCoeff (h s) ∈ IsLocalRing.maximalIdeal A := by
  obtain ⟨h, hgh, hh⟩ := p535_dec n g
  refine ⟨h, hgh, fun s => ?_⟩
  rcases hh s 0 with h0 | h1
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
    exact Ideal.zero_mem _
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h1, zero_add]
    have h2 := congrFun hL s
    rw [p535_L_apply] at h2
    exact (IsLocalRing.residue_eq_zero_iff _).mp h2

theorem p535_indep {A : Type} [CommRing A] [IsLocalRing A] (n m : ℕ)
    (f : MvPowerSeries (Fin n) A →ₐ[A] MvPowerSeries (Fin m) A)
    (u : Fin m → MvPowerSeries (Fin n) A) (hu : ∀ i, f (u i) = MvPowerSeries.X i) :
    LinearIndependent (IsLocalRing.ResidueField A) (fun i => p535_L A n (u i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  choose a ha using fun i => IsLocalRing.residue_surjective (R := A) (c i)
  have hu0 : ∀ i, MvPowerSeries.constantCoeff (u i) ∈ IsLocalRing.maximalIdeal A := by
    intro i
    refine p535_loc' n m f (u i) ?_
    rw [hu i, MvPowerSeries.constantCoeff_X]
    exact Ideal.zero_mem _
  obtain ⟨v, hv⟩ : ∃ v, v = ∑ i, MvPowerSeries.C (a i) * u i := ⟨_, rfl⟩
  have hLv : p535_L A n v = 0 := by
    rw [hv, map_sum, ← hc]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [p535_L_mul n _ _ (hu0 i), MvPowerSeries.constantCoeff_C, ha i]
  obtain ⟨h, hvh, hh⟩ := p535_L_zero n v hLv
  have hv0 : MvPowerSeries.constantCoeff v ∈ IsLocalRing.maximalIdeal A := by
    rw [hv, map_sum]
    refine Ideal.sum_mem _ (fun i _ => ?_)
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (hu0 i)
  have e1 : f v = f (MvPowerSeries.C (MvPowerSeries.constantCoeff v)) +
      ∑ s, f (MvPowerSeries.X s) * f (h s) := by
    calc f v = f (MvPowerSeries.C (MvPowerSeries.constantCoeff v) + ∑ s, MvPowerSeries.X s * h s) :=
          congrArg (fun x => f x) hvh
      _ = _ := by
          rw [map_add, map_sum]
          exact congrArg _ (Finset.sum_congr rfl (fun s _ => map_mul f _ _))
  have hfv : p535_L A m (f v) = 0 := by
    rw [e1, map_add, map_sum, p535_map_C, p535_L_C, zero_add]
    refine Finset.sum_eq_zero (fun s _ => ?_)
    rw [p535_L_mul m _ _ (p535_loc n m f _ (hh s)), (IsLocalRing.residue_eq_zero_iff _).mpr
      (p535_loc n m f _ (by rw [MvPowerSeries.constantCoeff_X]; exact Ideal.zero_mem _)), zero_smul]
  have hfv2 : f v = ∑ i, MvPowerSeries.C (a i) * MvPowerSeries.X i := by
    rw [hv, map_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [map_mul, p535_map_C, hu i])
  rw [hfv2, map_sum] at hfv
  have hj := congrFun hfv j
  rw [Finset.sum_apply] at hj
  have hterm : ∀ i, p535_L A m (MvPowerSeries.C (a i) * MvPowerSeries.X i) j =
      if i = j then c i else 0 := by
    intro i
    rw [p535_L_mul m _ _ (by rw [MvPowerSeries.constantCoeff_X]; exact Ideal.zero_mem _),
      MvPowerSeries.constantCoeff_C, ha i, p535_L_X, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij.symm, mul_one]
    · rw [if_neg hij, if_neg (fun h => hij h.symm), mul_zero]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_ite_eq', if_pos (Finset.mem_univ j)] at hj
  exact hj

theorem p535_span {A : Type} [CommRing A] [IsLocalRing A] (n m : ℕ)
    (f : MvPowerSeries (Fin n) A →ₐ[A] MvPowerSeries (Fin m) A) (hf : Function.Surjective f)
    (u : Fin m → MvPowerSeries (Fin n) A) (hu : ∀ i, f (u i) = MvPowerSeries.X i)
    (W : Submodule (IsLocalRing.ResidueField A) (Fin n → IsLocalRing.ResidueField A))
    (hW1 : ∀ i, p535_L A n (u i) ∈ W) (hW2 : ∀ w, f w = 0 → p535_L A n w ∈ W) : W = ⊤ := by
  have hu0 : ∀ i, MvPowerSeries.constantCoeff (u i) ∈ IsLocalRing.maximalIdeal A := by
    intro i
    refine p535_loc' n m f (u i) ?_
    rw [hu i, MvPowerSeries.constantCoeff_X]
    exact Ideal.zero_mem _
  have key : ∀ v : MvPowerSeries (Fin n) A, p535_L A n v ∈ W := by
    intro v
    obtain ⟨q, hq, -⟩ := p535_dec m (f v)
    choose q' hq' using fun i => hf (q i)
    have hs : ∑ i, f (u i * q' i) = ∑ i, MvPowerSeries.X i * q i :=
      Finset.sum_congr rfl (fun i _ => by rw [map_mul, hu i, hq' i])
    have hw : f (v - MvPowerSeries.C (MvPowerSeries.constantCoeff (f v)) - ∑ i, u i * q' i) = 0 := by
      rw [map_sub, map_sub, map_sum, p535_map_C, hs, sub_sub, ← hq, sub_self]
    have h1 := hW2 _ hw
    have hs2 : ∑ i, p535_L A n (u i * q' i) =
        ∑ i, IsLocalRing.residue A (MvPowerSeries.constantCoeff (q' i)) • p535_L A n (u i) :=
      Finset.sum_congr rfl (fun i _ => by rw [mul_comm, p535_L_mul n _ _ (hu0 i)])
    have e : p535_L A n v =
        p535_L A n (v - MvPowerSeries.C (MvPowerSeries.constantCoeff (f v)) - ∑ i, u i * q' i) +
        ∑ i, IsLocalRing.residue A (MvPowerSeries.constantCoeff (q' i)) • p535_L A n (u i) := by
      rw [map_sub, map_sub, p535_L_C, sub_zero, map_sum, hs2, sub_add_cancel]
    rw [e]
    exact W.add_mem h1 (W.sum_mem (fun i _ => W.smul_mem _ (hW1 i)))
  rw [Submodule.eq_top_iff']
  intro x
  rw [pi_eq_sum_univ' x]
  refine W.sum_mem (fun l _ => W.smul_mem _ ?_)
  have h2 := key (MvPowerSeries.X l)
  rw [p535_L_X] at h2
  exact h2

theorem p535_select {A : Type} [CommRing A] [IsLocalRing A] (n m : ℕ)
    (f : MvPowerSeries (Fin n) A →ₐ[A] MvPowerSeries (Fin m) A) (hf : Function.Surjective f) :
    ∃ t : Fin n → MvPowerSeries (Fin n) A,
      (∀ i : Fin n, f (t i) = if h : i.val < m then MvPowerSeries.X ⟨i.val, h⟩ else 0) ∧
      Submodule.span (IsLocalRing.ResidueField A) (Set.range (fun i => p535_L A n (t i))) = ⊤ := by
  choose u hu using fun i : Fin m => hf (MvPowerSeries.X i)
  have hind := p535_indep n m f u hu
  have hmn : m ≤ n := by
    have h := hind.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at h
    exact h
  have P : ∀ j, m ≤ j → j ≤ n → ∃ t : Fin j → MvPowerSeries (Fin n) A,
      (∀ i : Fin j, f (t i) = if h : i.val < m then MvPowerSeries.X ⟨i.val, h⟩ else 0) ∧
      (∀ i : Fin m, p535_L A n (u i) ∈
        Submodule.span (IsLocalRing.ResidueField A) (Set.range (fun i => p535_L A n (t i)))) ∧
      LinearIndependent (IsLocalRing.ResidueField A) (fun i => p535_L A n (t i)) := by
    intro j hmj
    induction j, hmj using Nat.le_induction with
    | base =>
      intro _
      refine ⟨u, fun i => ?_, fun i => Submodule.subset_span ⟨i, rfl⟩, hind⟩
      rw [dif_pos i.isLt]
      exact hu i
    | succ j hmj ih =>
      intro hjn
      obtain ⟨t, ht1, ht2, ht3⟩ := ih (by omega)
      have hne : Submodule.span (IsLocalRing.ResidueField A)
          (Set.range (fun i => p535_L A n (t i))) ≠ ⊤ := by
        intro htop
        have h1 := finrank_span_eq_card ht3
        rw [htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h1
        omega
      have hex : ∃ w, f w = 0 ∧ p535_L A n w ∉ Submodule.span (IsLocalRing.ResidueField A)
          (Set.range (fun i => p535_L A n (t i))) := by
        by_contra hcon
        exact hne (p535_span n m f hf u hu _ ht2
          (fun w hw => by
            by_contra hw'
            exact hcon ⟨w, hw, hw'⟩))
      obtain ⟨w, hw1, hw2⟩ := hex
      obtain ⟨t', ht'c, ht'l⟩ : ∃ t' : Fin (j + 1) → MvPowerSeries (Fin n) A,
          (∀ i' : Fin j, t' (Fin.castSucc i') = t i') ∧ t' (Fin.last j) = w :=
        ⟨Fin.snoc (α := fun _ => MvPowerSeries (Fin n) A) t w,
          fun i' => Fin.snoc_castSucc (α := fun _ => MvPowerSeries (Fin n) A) w t i',
          Fin.snoc_last (α := fun _ => MvPowerSeries (Fin n) A) w t⟩
      have hfam : (fun i => p535_L A n (t' i)) =
          Fin.snoc (α := fun _ => Fin n → IsLocalRing.ResidueField A)
            (fun i => p535_L A n (t i)) (p535_L A n w) := by
        funext i
        cases i using Fin.lastCases with
        | last => rw [ht'l, Fin.snoc_last]
        | cast i' => rw [ht'c, Fin.snoc_castSucc]
      refine ⟨t', fun i => ?_, fun i => ?_, ?_⟩
      · cases i using Fin.lastCases with
        | last =>
          rw [ht'l, dif_neg (show ¬ ((Fin.last j : Fin (j + 1)).val < m) by rw [Fin.val_last]; omega)]
          exact hw1
        | cast i' =>
          rw [ht'c]
          exact ht1 i'
      · refine Submodule.span_mono ?_ (ht2 i)
        rintro _ ⟨i', rfl⟩
        refine ⟨Fin.castSucc i', ?_⟩
        show p535_L A n (t' (Fin.castSucc i')) = p535_L A n (t i')
        rw [ht'c]
      · rw [hfam, linearIndependent_finSnoc]
        exact ⟨ht3, hw2⟩
  obtain ⟨t, ht1, -, ht3⟩ := P n hmn le_rfl
  exact ⟨t, ht1, ht3.span_eq_top_of_card_eq_finrank'
    (by rw [Fintype.card_fin, Module.finrank_fin_fun])⟩

theorem p535_nak {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (n : ℕ)
    (t : Fin n → MvPowerSeries (Fin n) A)
    (ht0 : ∀ i, MvPowerSeries.constantCoeff (t i) ∈ IsLocalRing.maximalIdeal A)
    (ht : Submodule.span (IsLocalRing.ResidueField A) (Set.range (fun i => p535_L A n (t i))) = ⊤) :
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) A) ≤
      Ideal.map (MvPowerSeries.C : A →+* MvPowerSeries (Fin n) A) (IsLocalRing.maximalIdeal A) ⊔
        Ideal.span (Set.range t) := by
  refine Submodule.le_of_le_smul_of_le_jacobson_bot
    (I := IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) A))
    (IsNoetherian.noetherian _) (IsLocalRing.maximalIdeal_le_jacobson _) ?_
  intro v hv
  rw [p535_mem_max] at hv
  have hmem : p535_L A n v ∈ Submodule.span (IsLocalRing.ResidueField A)
      (Set.range (fun i => p535_L A n (t i))) := by
    rw [ht]
    exact Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  choose a ha using fun i => IsLocalRing.residue_surjective (R := A) (c i)
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, MvPowerSeries.C (a i) * t i := ⟨_, rfl⟩
  have hLw : p535_L A n (v - S) = 0 := by
    rw [map_sub, hS, map_sum, ← hc, sub_eq_zero]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [p535_L_mul n _ _ (ht0 i), MvPowerSeries.constantCoeff_C, ha i]
  obtain ⟨h, hwh, hh⟩ := p535_L_zero n _ hLw
  have hS0 : MvPowerSeries.constantCoeff S ∈ IsLocalRing.maximalIdeal A := by
    rw [hS, map_sum]
    refine Ideal.sum_mem _ (fun i _ => ?_)
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (ht0 i)
  have hw0 : MvPowerSeries.constantCoeff (v - S) ∈ IsLocalRing.maximalIdeal A := by
    rw [map_sub]
    exact Ideal.sub_mem _ hv hS0
  have hv' : v = (MvPowerSeries.C (MvPowerSeries.constantCoeff (v - S)) +
      ∑ s, MvPowerSeries.X s * h s) + S := by
    rw [← hwh, sub_add_cancel]
  rw [hv']
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Ideal.mem_map_of_mem _ hw0))
  · refine Submodule.mem_sup_right (Submodule.sum_mem _ (fun s _ => ?_))
    exact Submodule.smul_mem_smul (p535_X_mem n s) ((p535_mem_max n _).mpr (hh s))
  · rw [hS]
    exact Submodule.mem_sup_left (Submodule.mem_sup_right (Ideal.sum_mem _
      (fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))))

theorem p535_inj {R : Type} [CommRing R] [IsNoetherianRing R] (e : R →+* R)
    (he : Function.Surjective e) : Function.Injective e := by
  have hstep : ∀ (j : ℕ) (x : R), (e ^ (j + 1)) x = e ((e ^ j) x) := fun j x => by
    rw [pow_succ']
    rfl
  have hmono : Monotone (fun j : ℕ => RingHom.ker (e ^ j)) := by
    refine monotone_nat_of_le_succ (fun j x hx => ?_)
    rw [RingHom.mem_ker] at hx ⊢
    rw [hstep, hx, map_zero]
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R)
    ⟨fun j : ℕ => RingHom.ker (e ^ j), hmono⟩
  have hsurj : ∀ j : ℕ, Function.Surjective (e ^ j) := by
    intro j
    induction j with
    | zero =>
      intro x
      exact ⟨x, by rw [pow_zero]; rfl⟩
    | succ j ih =>
      intro x
      obtain ⟨y, rfl⟩ := he x
      obtain ⟨z, rfl⟩ := ih y
      exact ⟨z, hstep j z⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := hsurj N x
  have h1 : y ∈ RingHom.ker (e ^ (N + 1)) := by
    rw [RingHom.mem_ker, hstep]
    exact hx
  have h2 : RingHom.ker (e ^ N) = RingHom.ker (e ^ (N + 1)) := hN (N + 1) (Nat.le_succ N)
  rw [← h2] at h1
  exact RingHom.mem_ker.mp h1

theorem p535_main_aux (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [hA : IsAdicComplete (IsLocalRing.maximalIdeal A) A] (n m : ℕ)
    (f : MvPowerSeries (Fin n) A →ₐ[A] MvPowerSeries (Fin m) A) (hf : Function.Surjective f) :
    ∃ e : MvPowerSeries (Fin n) A ≃ₐ[A] MvPowerSeries (Fin n) A,
      ∀ i : Fin n, f (e (MvPowerSeries.X i)) =
        if h : i.val < m then MvPowerSeries.X ⟨i.val, h⟩ else 0 := by
  obtain ⟨t, ht1, ht2⟩ := p535_select n m f hf
  have ht0 : ∀ i, MvPowerSeries.constantCoeff (t i) ∈ IsLocalRing.maximalIdeal A := by
    intro i
    refine p535_loc' n m f (t i) ?_
    rw [ht1 i]
    split_ifs with h
    · rw [MvPowerSeries.constantCoeff_X]
      exact Ideal.zero_mem _
    · rw [map_zero]
      exact Ideal.zero_mem _
  have hprec : IsPrecomplete (IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) A))
      (MvPowerSeries (Fin n) A) := p535_precomplete (hA := hA.toIsPrecomplete) n
  have hhaus : IsHausdorff (IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) A))
      (MvPowerSeries (Fin n) A) := inferInstance
  have hcomp : IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) A))
      (MvPowerSeries (Fin n) A) := { toIsHausdorff := hhaus, toIsPrecomplete := hprec }
  obtain ⟨e0, he0⟩ := p535_exists_eval (A := A) (IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) A)) n t
    (fun i => (p535_mem_max n _).mpr (ht0 i))
  have hmap : Ideal.map e0.toRingHom (IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) A)) =
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) A) := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, p535_mem_max]
      exact p535_loc n n e0 x ((p535_mem_max n x).mp hx)
    · refine (p535_nak n t ht0 ht2).trans (sup_le ?_ ?_)
      · rw [Ideal.map_le_iff_le_comap]
        intro a ha
        rw [Ideal.mem_comap]
        have h1 : (MvPowerSeries.C a : MvPowerSeries (Fin n) A) ∈
            IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) A) := by
          rw [p535_mem_max, MvPowerSeries.constantCoeff_C]
          exact ha
        have h2 := Ideal.mem_map_of_mem e0.toRingHom h1
        have h3 : e0.toRingHom (MvPowerSeries.C a) = MvPowerSeries.C a := p535_map_C n n e0 a
        rw [h3] at h2
        exact h2
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        have h2 := Ideal.mem_map_of_mem e0.toRingHom (p535_X_mem (A := A) n i)
        have h3 : e0.toRingHom (MvPowerSeries.X i) = t i := he0 i
        rw [h3] at h2
        exact h2
  have hsurj : Function.Surjective e0.toRingHom := by
    have hh2 : IsHausdorff (Ideal.map e0.toRingHom (IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) A)))
        (MvPowerSeries (Fin n) A) := by
      rw [hmap]
      exact hhaus
    refine surjective_of_mk_map_comp_surjective
      (I := IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) A)) e0.toRingHom ?_
    intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨MvPowerSeries.C (MvPowerSeries.constantCoeff r), ?_⟩
    show Ideal.Quotient.mk _ (e0 (MvPowerSeries.C (MvPowerSeries.constantCoeff r))) =
      Ideal.Quotient.mk _ r
    rw [p535_map_C, Ideal.Quotient.mk_eq_mk_iff_sub_mem, hmap, p535_mem_max, map_sub,
      MvPowerSeries.constantCoeff_C, sub_self]
    exact Ideal.zero_mem _
  have hinj : Function.Injective e0.toRingHom := p535_inj e0.toRingHom hsurj
  have hbij : Function.Bijective e0 := ⟨hinj, hsurj⟩
  refine ⟨AlgEquiv.ofBijective e0 hbij, fun i => ?_⟩
  rw [AlgEquiv.ofBijective_apply, he0 i]
  exact ht1 i

end Mo337443Corrected

open scoped BigOperators in
open OMA.S_mo_337443 Mo337443Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_337443.main := by
  intro A _ _ _ _ n m f hf
  exact p535_main_aux A n m f hf
