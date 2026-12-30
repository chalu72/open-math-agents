import OMAStatements.S_mo_299860

import Mathlib

/-!
# mo-299860: fibre lengths of (A^n)^d -> Sym^d(A^n): the bound (d!)^n and the exact maximum for d = 2

First part: column by column, A is spanned over the invariants R by at most (d!)^n elements (division of
∏(T − x_{r,j}) by its linear factors). d = 2, 2 ≠ 0: A = R + Σ R·(x_j − y_j). Lower bounds: a surjective
algebra map φ from A with φ(f) = f(0) on R, onto `TrivSqZeroExt k (Fin n → k)` (x_j ↦ ε_j, y_j ↦ −ε_j) resp.
onto the group algebra of (ZMod 2)^n (x_j, y_j ↦ g_j + 1) when 2 = 0, induces a surjection from the fibre over
the origin; these algebras are local with residue field k, so their length equals their dimension.
-/

namespace Mo299860Corrected
open OMA.S_mo_299860 TensorProduct

theorem p552_len_le {K F : Type} [Field K] [Ring F] [Module K F] [IsScalarTower K F F] [Module.Finite K F] :
    Module.length F F ≤ (Module.finrank K F : ℕ∞) := by
  have h3 : Module.length F (⊤ : Submodule F F) ≤
      Module.length K ((⊤ : Submodule F F).restrictScalars K) :=
    Submodule.length_le_length_restrictScalars K (⊤ : Submodule F F)
  have h4 : Module.length F (⊤ : Submodule F F) = Module.length F F := Module.length_top
  have h5 : Module.length K ((⊤ : Submodule F F).restrictScalars K) = Module.length K F := by
    rw [Submodule.restrictScalars_top]
    exact Module.length_top
  have h6 : Module.length K F = (Module.finrank K F : ℕ∞) := Module.length_eq_finrank K F
  rw [h4, h5, h6] at h3
  exact h3

theorem p552_span_bc {R A K : Type} [CommRing R] [CommRing A] [Field K] [Algebra R A] [Algebra R K]
    (s : Finset A) (hspan : Submodule.span R (s : Set A) = ⊤) :
    Submodule.span K ((TensorProduct.mk R K A 1) '' (s : Set A)) = ⊤ := by
  rw [← Submodule.baseChange_span, hspan, Submodule.baseChange_top]

theorem p552_Gabs {R A K : Type} [CommRing R] [CommRing A] [Field K] [Algebra R A] [Algebra R K] (N : ℕ)
    (h : ∃ s : Finset A, s.card ≤ N ∧ Submodule.span R (s : Set A) = ⊤) :
    Module.Finite K (K ⊗[R] A) ∧ Module.finrank K (K ⊗[R] A) ≤ N ∧
      Module.length (K ⊗[R] A) (K ⊗[R] A) ≤ (N : ℕ∞) := by
  classical
  obtain ⟨s, hs, hspan⟩ := h
  have h1 : Submodule.span K ((TensorProduct.mk R K A 1) '' (s : Set A)) = ⊤ := p552_span_bc s hspan
  have hfin : Module.Finite K (K ⊗[R] A) := by
    refine ⟨⟨s.image (TensorProduct.mk R K A 1), ?_⟩⟩
    rw [Finset.coe_image]
    exact h1
  have hrank : Module.finrank K (K ⊗[R] A) ≤ N := by
    have h2 := finrank_span_finset_le_card (R := K) (s.image (TensorProduct.mk R K A 1))
    rw [Set.finrank, Finset.coe_image, h1, finrank_top] at h2
    exact h2.trans (Finset.card_image_le.trans hs)
  have hcast : (Module.finrank K (K ⊗[R] A) : ℕ∞) ≤ (N : ℕ∞) := Nat.cast_le.mpr hrank
  exact ⟨hfin, hrank, le_trans (p552_len_le (K := K) (F := K ⊗[R] A)) hcast⟩

theorem p552_G (k : Type) [Field k] (n d N : ℕ)
    (h : ∃ s : Finset (MvPolynomial (Fin d × Fin n) k), s.card ≤ N ∧
      Submodule.span (Invariants k n d) (s : Set (MvPolynomial (Fin d × Fin n) k)) = ⊤)
    (p : PrimeSpectrum (Invariants k n d)) :
      Module.Finite p.asIdeal.ResidueField (Fiber k n d p) ∧
      Module.finrank p.asIdeal.ResidueField (Fiber k n d p) ≤ N ∧
      Module.length (Fiber k n d p) (Fiber k n d p) ≤ (N : ℕ∞) :=
  p552_Gabs (R := Invariants k n d) (A := MvPolynomial (Fin d × Fin n) k) (K := p.asIdeal.ResidueField) N h

theorem p552_mem {k : Type} [Field k] {n d : ℕ} (f : MvPolynomial (Fin d × Fin n) k) :
    f ∈ Invariants k n d ↔ ∀ σ : Equiv.Perm (Fin d), permAction σ f = f := Iff.rfl

theorem p552_permX {k : Type} [Field k] {n d : ℕ} (σ : Equiv.Perm (Fin d)) (r : Fin d) (j : Fin n) :
    permAction σ (MvPolynomial.X (r, j) : MvPolynomial (Fin d × Fin n) k) = MvPolynomial.X (σ r, j) := by
  unfold permAction
  rw [MvPolynomial.rename_X]
  rfl

theorem p552_perm2 : ∀ σ : Equiv.Perm (Fin 2), (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
  decide

theorem p552_smul_def {k : Type} [Field k] {n d : ℕ} (r : Invariants k n d)
    (a : MvPolynomial (Fin d × Fin n) k) : r • a = (r : MvPolynomial (Fin d × Fin n) k) * a := rfl

theorem p552_C_mem {k : Type} [Field k] {n d : ℕ} (a : k) :
    (MvPolynomial.C a : MvPolynomial (Fin d × Fin n) k) ∈ Invariants k n d :=
  (Invariants k n d).algebraMap_mem a

theorem p552_u_mem {k : Type} [Field k] {n : ℕ} (j : Fin n) :
    (MvPolynomial.X (0, j) + MvPolynomial.X (1, j) : MvPolynomial (Fin 2 × Fin n) k) ∈ Invariants k n 2 := by
  rw [p552_mem]
  intro σ
  rw [map_add, p552_permX, p552_permX]
  rcases p552_perm2 σ with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]
  · rw [h0, h1, add_comm]

theorem p552_vv_mem {k : Type} [Field k] {n : ℕ} (i j : Fin n) :
    ((MvPolynomial.X (0, i) - MvPolynomial.X (1, i)) * (MvPolynomial.X (0, j) - MvPolynomial.X (1, j)) :
      MvPolynomial (Fin 2 × Fin n) k) ∈ Invariants k n 2 := by
  rw [p552_mem]
  intro σ
  rw [map_mul, map_sub, map_sub, p552_permX, p552_permX, p552_permX, p552_permX]
  rcases p552_perm2 σ with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]
  · rw [h0, h1]
    ring

theorem p552_span2 (k : Type) [Field k] (n : ℕ) (h2 : (2 : k) ≠ 0) :
    ∃ s : Finset (MvPolynomial (Fin 2 × Fin n) k), s.card ≤ n + 1 ∧
      Submodule.span (Invariants k n 2) (s : Set (MvPolynomial (Fin 2 × Fin n) k)) = ⊤ := by
  classical
  let v : Fin n → MvPolynomial (Fin 2 × Fin n) k :=
    fun j => MvPolynomial.X (0, j) - MvPolynomial.X (1, j)
  refine ⟨insert 1 (Finset.univ.image v), ?_, ?_⟩
  · refine (Finset.card_insert_le _ _).trans ?_
    have h := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := v)
    rw [Finset.card_univ, Fintype.card_fin] at h
    omega
  · have h1 : (1 : MvPolynomial (Fin 2 × Fin n) k) ∈ Submodule.span (Invariants k n 2)
        ((insert 1 (Finset.univ.image v) : Finset _) : Set (MvPolynomial (Fin 2 × Fin n) k)) :=
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    have hR : ∀ f : MvPolynomial (Fin 2 × Fin n) k, f ∈ Invariants k n 2 →
        f ∈ Submodule.span (Invariants k n 2)
        ((insert 1 (Finset.univ.image v) : Finset _) : Set (MvPolynomial (Fin 2 × Fin n) k)) := by
      intro f hf
      have h := Submodule.smul_mem _ (⟨f, hf⟩ : Invariants k n 2) h1
      rw [p552_smul_def, mul_one] at h
      exact h
    have hv : ∀ j : Fin n, ∀ q ∈ Submodule.span (Invariants k n 2)
        ((insert 1 (Finset.univ.image v) : Finset _) : Set (MvPolynomial (Fin 2 × Fin n) k)),
        v j * q ∈ Submodule.span (Invariants k n 2)
        ((insert 1 (Finset.univ.image v) : Finset _) : Set (MvPolynomial (Fin 2 × Fin n) k)) := by
      intro j q hq
      induction hq using Submodule.span_induction with
      | mem x hx =>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with hx1 | hx2
        · rw [hx1, mul_one]
          exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem v (Finset.mem_univ j))))
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx2
          exact hR _ (p552_vv_mem j i)
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ r hx
    have hc : (MvPolynomial.C (2⁻¹ : k) * 2 : MvPolynomial (Fin 2 × Fin n) k) = 1 := by
      have h : (MvPolynomial.C (2⁻¹ : k) * MvPolynomial.C (2 : k) : MvPolynomial (Fin 2 × Fin n) k) = 1 := by
        rw [← MvPolynomial.C_mul, inv_mul_cancel₀ h2, MvPolynomial.C_1]
      rw [show (2 : k) = 1 + 1 by norm_num, MvPolynomial.C_add, MvPolynomial.C_1] at h
      rw [← h]
      norm_num
    rw [eq_top_iff]
    intro p hp0
    clear hp0
    induction p using MvPolynomial.induction_on with
    | C a => exact hR _ (p552_C_mem a)
    | add p q hp hq => exact Submodule.add_mem _ hp hq
    | mul_X p i hp =>
      obtain ⟨r, j⟩ := i
      have hu := Submodule.smul_mem _ (⟨_, p552_u_mem j⟩ : Invariants k n 2) hp
      rw [p552_smul_def] at hu
      have hvj := hv j p hp
      have hadd := Submodule.smul_mem _ (⟨_, p552_C_mem (n := n) (d := 2) (2⁻¹ : k)⟩ : Invariants k n 2)
        (Submodule.add_mem _ hu hvj)
      have hsub := Submodule.smul_mem _ (⟨_, p552_C_mem (n := n) (d := 2) (2⁻¹ : k)⟩ : Invariants k n 2)
        (Submodule.sub_mem _ hu hvj)
      rw [p552_smul_def] at hadd hsub
      fin_cases r
      · have e : p * MvPolynomial.X (0, j) = MvPolynomial.C (2⁻¹ : k) *
            ((MvPolynomial.X (0, j) + MvPolynomial.X (1, j)) * p + v j * p) := by
          simp only [v]
          linear_combination (-(p * MvPolynomial.X (0, j))) * hc
        change p * MvPolynomial.X (0, j) ∈ _
        rw [e]
        exact hadd
      · have e : p * MvPolynomial.X (1, j) = MvPolynomial.C (2⁻¹ : k) *
            ((MvPolynomial.X (0, j) + MvPolynomial.X (1, j)) * p - v j * p) := by
          simp only [v]
          linear_combination (-(p * MvPolynomial.X (1, j))) * hc
        change p * MvPolynomial.X (1, j) ∈ _
        rw [e]
        exact hsub

theorem p552_L (k T : Type) [Field k] [CommRing T] [Algebra k T] [Module.Finite k T]
    (π : T →ₐ[k] k) (hπ : ∀ x : T, π x = 0 → IsNilpotent x) :
    (Module.finrank k T : ℕ∞) ≤ Module.length T T := by
  have hnt : Nontrivial T := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have h1 := congrArg π h
    rw [map_zero, map_one] at h1
    exact zero_ne_one h1
  have hunit : ∀ x : T, IsUnit x ↔ π x ≠ 0 := by
    intro x
    constructor
    · intro h
      exact (h.map π).ne_zero
    · intro h
      have hn : IsNilpotent (x - algebraMap k T (π x)) := by
        apply hπ
        rw [map_sub, AlgHom.commutes]
        exact sub_self _
      have hu : IsUnit (algebraMap k T (π x)) := (IsUnit.mk0 _ h).map (algebraMap k T)
      have h3 := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
      rw [add_sub_cancel] at h3
      exact h3
  have hloc : IsLocalRing T := by
    apply IsLocalRing.of_nonunits_add
    intro a b ha hb
    rw [mem_nonunits_iff, hunit, not_not] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]
  have hhom : IsLocalHom (algebraMap k T) := by
    refine ⟨fun a ha => ?_⟩
    rw [hunit, AlgHom.commutes] at ha
    exact IsUnit.mk0 _ ha
  have h := IsLocalRing.length_restrictScalars k T T
  rw [Module.length_eq_finrank] at h
  rw [h]
  have hsurj : Function.Surjective (Algebra.linearMap (IsLocalRing.ResidueField k) (IsLocalRing.ResidueField T)) := by
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    refine ⟨IsLocalRing.residue k (π x), ?_⟩
    rw [Algebra.linearMap_apply, IsLocalRing.ResidueField.algebraMap_residue]
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      hunit, not_not, map_sub, AlgHom.commutes]
    exact sub_self _
  have h1 := Module.length_le_of_surjective _ hsurj
  have h0 : Module.length (IsLocalRing.ResidueField k) (IsLocalRing.ResidueField k) = 1 := by
    rw [Module.length_eq_finrank (IsLocalRing.ResidueField k) (IsLocalRing.ResidueField k), Module.finrank_self,
      Nat.cast_one]
  rw [h0] at h1
  calc Module.length T T * Module.length (IsLocalRing.ResidueField k) (IsLocalRing.ResidueField T)
      ≤ Module.length T T * 1 := mul_le_mul_right h1 _
    _ = Module.length T T := mul_one _

theorem p552_len_surj {F T : Type} [CommRing F] [CommRing T] (ψ : F →+* T) (hψ : Function.Surjective ψ) :
    Module.length T T ≤ Module.length F F := by
  let algF : Algebra F T := ψ.toAlgebra
  have h1 : Module.length F T = Module.length T T :=
    Module.length_eq_of_surjective (S := F) (R := T) (M := T) hψ
  have h2 : Module.length F T ≤ Module.length F F :=
    Module.length_le_of_surjective (Algebra.linearMap F T) hψ
  rw [h1] at h2
  exact h2

theorem p552_Oabs {R A k T : Type} [CommRing R] [CommRing A] [Field k] [CommRing T] [Algebra R A]
    (ε : R →+* k) [hpr : (RingHom.ker ε).IsPrime] (φ : A →+* T) (hφ : Function.Surjective φ)
    (ι : k →+* T) (hR : ∀ r : R, φ (algebraMap R A r) = ι (ε r)) :
    Module.length T T ≤ Module.length ((RingHom.ker ε).ResidueField ⊗[R] A)
      ((RingHom.ker ε).ResidueField ⊗[R] A) := by
  have hu : (RingHom.ker ε).primeCompl ≤ (IsUnit.submonoid k).comap ε := by
    intro x hx
    have hx' : ε x ≠ 0 := fun h0 => hx ((RingHom.mem_ker).mpr h0)
    exact IsUnit.mk0 _ hx'
  let g : (RingHom.ker ε).ResidueField →+* k := Ideal.ResidueField.lift (RingHom.ker ε) ε le_rfl hu
  let algT : Algebra R T := (φ.comp (algebraMap R A)).toAlgebra
  let f1 : (RingHom.ker ε).ResidueField →ₐ[R] T :=
    { toRingHom := ι.comp g
      commutes' := by
        intro r
        change ι (g (algebraMap R (RingHom.ker ε).ResidueField r)) = φ (algebraMap R A r)
        rw [Ideal.ResidueField.lift_algebraMap, hR] }
  let f2 : A →ₐ[R] T :=
    { toRingHom := φ
      commutes' := fun r => rfl }
  let algK : Algebra R ((RingHom.ker ε).ResidueField ⊗[R] A) := Algebra.TensorProduct.instAlgebra
  let ψ : (RingHom.ker ε).ResidueField ⊗[R] A →ₐ[R] T :=
    Algebra.TensorProduct.lift (S := R) f1 f2 (fun _ _ => Commute.all _ _)
  have hψ : Function.Surjective ψ.toRingHom := by
    intro t
    obtain ⟨a, rfl⟩ := hφ t
    refine ⟨1 ⊗ₜ a, ?_⟩
    change ψ (1 ⊗ₜ a) = φ a
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  exact p552_len_surj ψ.toRingHom hψ

theorem p552_O (k : Type) [Field k] (n d : ℕ) (T : Type) [CommRing T] [Algebra k T]
    (φ : MvPolynomial (Fin d × Fin n) k →ₐ[k] T) (hφ : Function.Surjective φ)
    (hR : ∀ f : MvPolynomial (Fin d × Fin n) k, f ∈ Invariants k n d →
      φ f = algebraMap k T (MvPolynomial.constantCoeff f)) :
    ∃ p : PrimeSpectrum (Invariants k n d),
      Module.length T T ≤ Module.length (Fiber k n d p) (Fiber k n d p) := by
  let ε : Invariants k n d →+* k :=
    (MvPolynomial.constantCoeff).comp (algebraMap (Invariants k n d) (MvPolynomial (Fin d × Fin n) k))
  have hε : Function.Surjective ε := by
    intro c
    refine ⟨⟨MvPolynomial.C c, (Invariants k n d).algebraMap_mem c⟩, ?_⟩
    exact MvPolynomial.constantCoeff_C _ c
  have hmax : (RingHom.ker ε).IsMaximal := RingHom.ker_isMaximal_of_surjective ε hε
  have hpr : (RingHom.ker ε).IsPrime := hmax.isPrime
  exact ⟨⟨RingHom.ker ε, hpr⟩, p552_Oabs (R := Invariants k n d) (A := MvPolynomial (Fin d × Fin n) k)
    (k := k) (T := T) ε φ.toRingHom hφ (algebraMap k T) (fun r => hR _ r.2)⟩

theorem p552_swap2 : ∀ r : Fin 2, (Equiv.swap (0 : Fin 2) 1 r = 0 ↔ ¬ r = 0) := by
  decide

theorem p552_low2 (k : Type) [Field k] (n : ℕ) (h2 : (2 : k) ≠ 0) :
    ∃ p : PrimeSpectrum (Invariants k n 2),
      ((n + 1 : ℕ) : ℕ∞) ≤ Module.length (Fiber k n 2 p) (Fiber k n 2 p) := by
  classical
  let φ : MvPolynomial (Fin 2 × Fin n) k →ₐ[k] TrivSqZeroExt k (Fin n → k) :=
    MvPolynomial.aeval (fun i : Fin 2 × Fin n =>
      (TrivSqZeroExt.inr (Pi.single i.2 (if i.1 = 0 then (1 : k) else -1)) : TrivSqZeroExt k (Fin n → k)))
  have hφX : ∀ i : Fin 2 × Fin n, φ (MvPolynomial.X i) =
      TrivSqZeroExt.inr (Pi.single i.2 (if i.1 = 0 then (1 : k) else -1)) := fun i => MvPolynomial.aeval_X _ i
  have hφC : ∀ a : k, φ (MvPolynomial.C a) = TrivSqZeroExt.inl a := by
    intro a
    rw [MvPolynomial.aeval_C, TrivSqZeroExt.algebraMap_eq_inl]
  let ν : TrivSqZeroExt k (Fin n → k) →ₐ[k] TrivSqZeroExt k (Fin n → k) :=
    TrivSqZeroExt.map (-(LinearMap.id : (Fin n → k) →ₗ[k] (Fin n → k)))
  have hcomm : φ.comp (permAction (Equiv.swap (0 : Fin 2) 1)) = ν.comp φ := by
    apply MvPolynomial.algHom_ext
    intro i
    obtain ⟨r, j⟩ := i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, p552_permX, hφX, hφX, TrivSqZeroExt.map_inr]
    congr 1
    change _ = -(Pi.single j (if r = 0 then (1 : k) else -1) : Fin n → k)
    rw [← Pi.single_neg]
    congr 1
    by_cases hr : r = 0
    · rw [if_pos hr, if_neg (fun h => (p552_swap2 r).mp h hr)]
    · rw [if_neg hr, if_pos ((p552_swap2 r).mpr hr), neg_neg]
  have hfst : ∀ p : MvPolynomial (Fin 2 × Fin n) k,
      TrivSqZeroExt.fst (φ p) = MvPolynomial.constantCoeff p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => rw [hφC, TrivSqZeroExt.fst_inl, MvPolynomial.constantCoeff_C]
    | add p q hp hq => rw [map_add, map_add, TrivSqZeroExt.fst_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, TrivSqZeroExt.fst_mul, hφX, TrivSqZeroExt.fst_inr, MvPolynomial.constantCoeff_X,
        mul_zero, mul_zero]
  have hR : ∀ f : MvPolynomial (Fin 2 × Fin n) k, f ∈ Invariants k n 2 →
      φ f = algebraMap k (TrivSqZeroExt k (Fin n → k)) (MvPolynomial.constantCoeff f) := by
    intro f hf
    have h1 : φ f = ν (φ f) := by
      have h := congrArg (fun g : MvPolynomial (Fin 2 × Fin n) k →ₐ[k] TrivSqZeroExt k (Fin n → k) => g f) hcomm
      simp only [AlgHom.comp_apply] at h
      rw [hf (Equiv.swap (0 : Fin 2) 1)] at h
      exact h
    have h3 : TrivSqZeroExt.snd (φ f) = -TrivSqZeroExt.snd (φ f) := by
      conv_lhs => rw [h1]
      rw [TrivSqZeroExt.snd_map]
      rfl
    have h4 : TrivSqZeroExt.snd (φ f) = 0 := by
      funext j
      have h5 := congrFun h3 j
      rw [Pi.neg_apply] at h5
      rw [Pi.zero_apply]
      have h6 : (2 : k) * TrivSqZeroExt.snd (φ f) j = 0 := by linear_combination h5
      rcases mul_eq_zero.mp h6 with h7 | h7
      · exact absurd h7 h2
      · exact h7
    rw [TrivSqZeroExt.algebraMap_eq_inl]
    exact TrivSqZeroExt.ext (hfst f) h4
  have hsurj : Function.Surjective φ := by
    intro x
    have hinr : ∀ m : Fin n → k, (TrivSqZeroExt.inr m : TrivSqZeroExt k (Fin n → k)) ∈ φ.range := by
      intro m
      rw [← Finset.univ_sum_single m, TrivSqZeroExt.inr_sum]
      refine Subalgebra.sum_mem _ (fun j _ => ?_)
      refine ⟨MvPolynomial.C (m j) * MvPolynomial.X (0, j), ?_⟩
      change φ (MvPolynomial.C (m j) * MvPolynomial.X (0, j)) = _
      rw [map_mul, hφC, hφX, TrivSqZeroExt.inl_mul_inr, if_pos rfl]
      congr 1
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    have hinl : (TrivSqZeroExt.inl x.fst : TrivSqZeroExt k (Fin n → k)) ∈ φ.range :=
      ⟨MvPolynomial.C x.fst, hφC _⟩
    have hx := Subalgebra.add_mem _ hinl (hinr x.snd)
    rw [TrivSqZeroExt.inl_fst_add_inr_snd_eq] at hx
    exact hx
  obtain ⟨p, hp⟩ := p552_O k n 2 (TrivSqZeroExt k (Fin n → k)) φ hsurj hR
  refine ⟨p, le_trans ?_ hp⟩
  have hfin : Module.Finite k (TrivSqZeroExt k (Fin n → k)) :=
    inferInstanceAs (Module.Finite k (k × (Fin n → k)))
  have hrank : Module.finrank k (TrivSqZeroExt k (Fin n → k)) = n + 1 := by
    change Module.finrank k (k × (Fin n → k)) = n + 1
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, add_comm]
  have hL := p552_L k (TrivSqZeroExt k (Fin n → k)) (TrivSqZeroExt.fstHom k k (Fin n → k)) (by
    intro x hx
    have hx' : x = TrivSqZeroExt.inr x.snd := TrivSqZeroExt.ext hx rfl
    refine ⟨2, ?_⟩
    rw [hx', pow_two, TrivSqZeroExt.inr_mul_inr])
  rw [hrank] at hL
  exact hL

theorem p552_swap_ne : ∀ r : Fin 2, Equiv.swap (0 : Fin 2) 1 r ≠ r := by
  decide

theorem p552_perm_rename {k : Type} [Field k] {n : ℕ} (f : MvPolynomial (Fin 2 × Fin n) k) :
    permAction (Equiv.swap (0 : Fin 2) 1) f =
      MvPolynomial.rename (Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin n))) f := rfl

theorem p552_tau_tau {n : ℕ} (m : Fin 2 × Fin n →₀ ℕ) :
    Finsupp.mapDomain (Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin n)))
      (Finsupp.mapDomain (Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin n))) m) = m := by
  rw [← Finsupp.mapDomain_comp]
  have h : (⇑(Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin n))) ∘
      ⇑(Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin n)))) = id := by
    funext i
    exact Prod.ext (Equiv.swap_apply_self _ _ _) rfl
  rw [h, Finsupp.mapDomain_id]

theorem p552_fixed_split {n : ℕ} (m : Fin 2 × Fin n →₀ ℕ) (hm : m ≠ 0)
    (hfix : Finsupp.mapDomain (Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin n))) m = m) :
    ∃ (m' : Fin 2 × Fin n →₀ ℕ) (j : Fin n),
      m = m' + (Finsupp.single ((0 : Fin 2), j) 1 + Finsupp.single ((1 : Fin 2), j) 1) := by
  classical
  have hex : ∃ i, m i ≠ 0 := by
    by_contra hcon
    apply hm
    ext i
    by_contra hi
    exact hcon ⟨i, hi⟩
  obtain ⟨⟨r, j⟩, hi⟩ := hex
  have hei : m (Equiv.swap (0 : Fin 2) 1 r, j) ≠ 0 := by
    have h := Finsupp.mapDomain_apply
      (Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin n))).injective m (r, j)
    rw [hfix] at h
    change m (Equiv.swap (0 : Fin 2) 1 r, j) = m (r, j) at h
    rw [h]
    exact hi
  have h0 : m ((0 : Fin 2), j) ≠ 0 ∧ m ((1 : Fin 2), j) ≠ 0 := by
    fin_cases r
    · exact ⟨hi, hei⟩
    · exact ⟨hei, hi⟩
  refine ⟨m - (Finsupp.single ((0 : Fin 2), j) 1 + Finsupp.single ((1 : Fin 2), j) 1), j, ?_⟩
  ext x
  rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h1 : ((0 : Fin 2), j) = x
  · have h2 : ¬ ((1 : Fin 2), j) = x := by
      rw [← h1]
      intro h
      exact absurd (congrArg Prod.fst h) (show ¬ (1 : Fin 2) = 0 by decide)
    rw [if_pos h1, if_neg h2, ← h1]
    have := h0.1
    omega
  · by_cases h2 : ((1 : Fin 2), j) = x
    · rw [if_neg h1, if_pos h2, ← h2]
      have := h0.2
      omega
    · rw [if_neg h1, if_neg h2]
      omega

theorem p552_Z (k : Type) [Field k] (n : ℕ) (T : Type) [CommRing T] [Algebra k T] (h2 : (2 : k) = 0)
    (t : Fin n → T) (ht : ∀ j, t j * t j = 0) (f : MvPolynomial (Fin 2 × Fin n) k)
    (hf : f ∈ Invariants k n 2) (h0 : MvPolynomial.coeff 0 f = 0) :
    MvPolynomial.aeval (fun i : Fin 2 × Fin n => t i.2) f = 0 := by
  classical
  have h2T : (2 : T) = 0 := by
    have h := map_ofNat (algebraMap k T) 2
    rw [h2, map_zero] at h
    exact h.symm
  have hren : ∀ q : MvPolynomial (Fin 2 × Fin n) k,
      MvPolynomial.aeval (fun i : Fin 2 × Fin n => t i.2)
        (MvPolynomial.rename (Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin n))) q) =
      MvPolynomial.aeval (fun i : Fin 2 × Fin n => t i.2) q := by
    intro q
    rw [MvPolynomial.aeval_rename]
    rfl
  have hcoef : ∀ m : Fin 2 × Fin n →₀ ℕ, MvPolynomial.coeff
      (Finsupp.mapDomain (Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin n))) m) f =
      MvPolynomial.coeff m f := by
    intro m
    have h := MvPolynomial.coeff_rename_mapDomain
      (Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin n)))
      (Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin n))).injective f m
    rw [← p552_perm_rename, hf (Equiv.swap (0 : Fin 2) 1)] at h
    exact h
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff f]
  rw [map_sum]
  refine Finset.sum_involution (fun m _ =>
    Finsupp.mapDomain (Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin n))) m) ?_ ?_ ?_ ?_
  · intro m _
    rw [hcoef m, ← MvPolynomial.rename_monomial, hren]
    linear_combination (MvPolynomial.aeval (fun i : Fin 2 × Fin n => t i.2)
      (MvPolynomial.monomial m (MvPolynomial.coeff m f))) * h2T
  · intro m hm hne hfix
    apply hne
    have hm0 : m ≠ 0 := by
      intro h
      rw [h, MvPolynomial.mem_support_iff] at hm
      exact hm h0
    obtain ⟨m', j, hsplit⟩ := p552_fixed_split m hm0 hfix
    have hmon : MvPolynomial.monomial m (MvPolynomial.coeff m f) =
        MvPolynomial.monomial m' (MvPolynomial.coeff m f) *
          (MvPolynomial.X ((0 : Fin 2), j) * MvPolynomial.X ((1 : Fin 2), j)) := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, mul_one, mul_one,
        ← hsplit]
    rw [hmon, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, ht, mul_zero]
  · intro m hm
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [hcoef]
    exact hm
  · intro m _
    exact p552_tau_tau m

theorem p552_invol (k : Type) [Field k] (n : ℕ) (T : Type) [CommRing T] [Algebra k T] (h2 : (2 : k) = 0)
    (t : Fin n → T) (ht : ∀ j, t j * t j = 0) (f : MvPolynomial (Fin 2 × Fin n) k)
    (hf : f ∈ Invariants k n 2) :
    MvPolynomial.aeval (fun i : Fin 2 × Fin n => t i.2) f = algebraMap k T (MvPolynomial.constantCoeff f) := by
  have hmem : f - MvPolynomial.C (MvPolynomial.constantCoeff f) ∈ Invariants k n 2 :=
    Subalgebra.sub_mem _ hf (p552_C_mem _)
  have h := p552_Z k n T h2 t ht _ hmem (by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_zero_C, MvPolynomial.constantCoeff_eq, sub_self])
  rw [map_sub, MvPolynomial.aeval_C, sub_eq_zero] at h
  exact h

theorem p552_zmod2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by
  decide

theorem p552_zmod2_add : ∀ z : ZMod 2, z + z = 0 := by
  decide

theorem p552_G_sq {n : ℕ} (g : Multiplicative (Fin n → ZMod 2)) : g * g = 1 := by
  have h : Multiplicative.toAdd g + Multiplicative.toAdd g = 0 := by
    funext j
    exact p552_zmod2_add _
  exact congrArg Multiplicative.ofAdd h

theorem p552_sq (k : Type) [Field k] (n : ℕ) (h2 : (2 : k) = 0)
    (x : MonoidAlgebra k (Multiplicative (Fin n → ZMod 2))) :
    x ^ 2 = algebraMap k (MonoidAlgebra k (Multiplicative (Fin n → ZMod 2)))
      ((MonoidAlgebra.lift k k (Multiplicative (Fin n → ZMod 2)) (1 : Multiplicative (Fin n → ZMod 2) →* k) x) ^ 2) := by
  have h2T : (2 : MonoidAlgebra k (Multiplicative (Fin n → ZMod 2))) = 0 := by
    have h := map_ofNat (algebraMap k (MonoidAlgebra k (Multiplicative (Fin n → ZMod 2)))) 2
    rw [h2, map_zero] at h
    exact h.symm
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.lift_of, MonoidHom.one_apply, one_pow, map_one, pow_two, ← map_mul, p552_G_sq, map_one]
  | add x y hx hy =>
    have e : (MonoidAlgebra.lift k k (Multiplicative (Fin n → ZMod 2)) (1 : Multiplicative (Fin n → ZMod 2) →* k)
        (x + y)) ^ 2 =
        (MonoidAlgebra.lift k k (Multiplicative (Fin n → ZMod 2)) (1 : Multiplicative (Fin n → ZMod 2) →* k) x) ^ 2 +
        (MonoidAlgebra.lift k k (Multiplicative (Fin n → ZMod 2)) (1 : Multiplicative (Fin n → ZMod 2) →* k) y) ^ 2 := by
      rw [map_add]
      linear_combination
        ((MonoidAlgebra.lift k k (Multiplicative (Fin n → ZMod 2)) (1 : Multiplicative (Fin n → ZMod 2) →* k) x) *
        (MonoidAlgebra.lift k k (Multiplicative (Fin n → ZMod 2)) (1 : Multiplicative (Fin n → ZMod 2) →* k) y)) * h2
    rw [e, map_add, ← hx, ← hy]
    linear_combination (x * y) * h2T
  | smul r x hx =>
    rw [smul_pow, hx, map_smul, smul_eq_mul, mul_pow, map_mul, Algebra.smul_def]

theorem p552_low_char2 (k : Type) [Field k] (n : ℕ) (h2 : (2 : k) = 0) :
    ∃ p : PrimeSpectrum (Invariants k n 2),
      ((2 ^ n : ℕ) : ℕ∞) ≤ Module.length (Fiber k n 2 p) (Fiber k n 2 p) := by
  classical
  have h2T : (2 : MonoidAlgebra k (Multiplicative (Fin n → ZMod 2))) = 0 := by
    have h := map_ofNat (algebraMap k (MonoidAlgebra k (Multiplicative (Fin n → ZMod 2)))) 2
    rw [h2, map_zero] at h
    exact h.symm
  let γ : Fin n → MonoidAlgebra k (Multiplicative (Fin n → ZMod 2)) := fun j =>
    MonoidAlgebra.of k (Multiplicative (Fin n → ZMod 2)) (Multiplicative.ofAdd (Pi.single j 1))
  have hγ : ∀ j, γ j * γ j = 1 := by
    intro j
    change MonoidAlgebra.of k _ _ * MonoidAlgebra.of k _ _ = 1
    rw [← map_mul, p552_G_sq, map_one]
  have ht : ∀ j, (γ j + 1) * (γ j + 1) = 0 := by
    intro j
    linear_combination hγ j + (1 + γ j) * h2T
  let φ : MvPolynomial (Fin 2 × Fin n) k →ₐ[k] MonoidAlgebra k (Multiplicative (Fin n → ZMod 2)) :=
    MvPolynomial.aeval (fun i : Fin 2 × Fin n => γ i.2 + 1)
  have hR := p552_invol k n (MonoidAlgebra k (Multiplicative (Fin n → ZMod 2))) h2 (fun j => γ j + 1) ht
  have hgen : ∀ j, γ j ∈ φ.range := by
    intro j
    have h1 : γ j + 1 ∈ φ.range := ⟨MvPolynomial.X (0, j), MvPolynomial.aeval_X _ _⟩
    have h3 := Subalgebra.sub_mem _ h1 (Subalgebra.one_mem φ.range)
    rw [add_sub_cancel_right] at h3
    exact h3
  have hof : ∀ g : Multiplicative (Fin n → ZMod 2),
      MonoidAlgebra.of k (Multiplicative (Fin n → ZMod 2)) g ∈ φ.range := by
    intro g
    have hg : g = ∏ j : Fin n, Multiplicative.ofAdd (Pi.single j (Multiplicative.toAdd g j) : Fin n → ZMod 2) := by
      rw [← ofAdd_sum, Finset.univ_sum_single]
      rfl
    rw [hg, map_prod]
    refine Subalgebra.prod_mem _ (fun j _ => ?_)
    rcases p552_zmod2 (Multiplicative.toAdd g j) with h | h
    · rw [h, Pi.single_zero]
      change MonoidAlgebra.of k (Multiplicative (Fin n → ZMod 2)) 1 ∈ _
      rw [map_one]
      exact Subalgebra.one_mem _
    · rw [h]
      exact hgen j
  have hsurj : Function.Surjective φ := by
    intro x
    change x ∈ φ.range
    induction x using MonoidAlgebra.induction_on with
    | of g => exact hof g
    | add x y hx hy => exact Subalgebra.add_mem _ hx hy
    | smul r x hx => exact Subalgebra.smul_mem _ hx r
  obtain ⟨p, hp⟩ := p552_O k n 2 (MonoidAlgebra k (Multiplicative (Fin n → ZMod 2))) φ hsurj hR
  refine ⟨p, le_trans ?_ hp⟩
  have hfin : Module.Finite k (MonoidAlgebra k (Multiplicative (Fin n → ZMod 2))) :=
    Module.Finite.of_basis (MonoidAlgebra.basis (Multiplicative (Fin n → ZMod 2)) k)
  have hrank : Module.finrank k (MonoidAlgebra k (Multiplicative (Fin n → ZMod 2))) = 2 ^ n := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (Fin n → ZMod 2)) k),
      Fintype.card_multiplicative, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hL := p552_L k (MonoidAlgebra k (Multiplicative (Fin n → ZMod 2)))
    (MonoidAlgebra.lift k k (Multiplicative (Fin n → ZMod 2)) (1 : Multiplicative (Fin n → ZMod 2) →* k)) (by
    intro x hx
    refine ⟨2, ?_⟩
    rw [p552_sq k n h2 x, hx, zero_pow two_ne_zero, map_zero])
  rw [hrank] at hL
  exact hL

theorem p552_tower {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (B : Subalgebra R A) (y : A) (c : ℕ)
    (hc0 : 0 < c)
    (hc : y ^ c ∈ Subalgebra.toSubmodule B *
      Submodule.span R ((fun e : ℕ => y ^ e) '' Set.Iio c))
    (N : ℕ) (hB : ∃ s : Finset A, s.card ≤ N ∧ Submodule.span R (s : Set A) = Subalgebra.toSubmodule B) :
    ∃ B' : Subalgebra R A, B ≤ B' ∧ y ∈ B' ∧
      ∃ s : Finset A, s.card ≤ N * c ∧ Submodule.span R (s : Set A) = Subalgebra.toSubmodule B' := by
  classical
  have hpow : ∀ e : ℕ, e < c → y ^ e ∈
      Submodule.span R ((fun e : ℕ => y ^ e) '' Set.Iio c) := by
    intro e he
    exact Submodule.subset_span (Set.mem_image_of_mem _ (Set.mem_Iio.mpr he))
  have h7 : ∀ b0 : A, b0 ∈ Subalgebra.toSubmodule B → ∀ z : A, z ∈ Subalgebra.toSubmodule B *
      Submodule.span R ((fun e : ℕ => y ^ e) '' Set.Iio c) →
      b0 * z ∈ Subalgebra.toSubmodule B *
      Submodule.span R ((fun e : ℕ => y ^ e) '' Set.Iio c) := by
    intro b0 hb0 z hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro b hb p hp
      rw [← mul_assoc]
      exact Submodule.mul_mem_mul (Subalgebra.mul_mem B hb0 hb) hp
    · intro x1 x2 h1 h2
      rw [mul_add]
      exact Submodule.add_mem _ h1 h2
  have h2 : ∀ z : A, z ∈ Subalgebra.toSubmodule B *
      Submodule.span R ((fun e : ℕ => y ^ e) '' Set.Iio c) →
      y * z ∈ Subalgebra.toSubmodule B *
      Submodule.span R ((fun e : ℕ => y ^ e) '' Set.Iio c) := by
    intro z hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro b hb p hp
      induction hp using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨e, he, rfl⟩ := hx
        have he' := Set.mem_Iio.mp he
        have e1 : y * (b * y ^ e) = b * y ^ (e + 1) := by
          rw [pow_succ]
          ring
        change y * (b * y ^ e) ∈ _
        rw [e1]
        by_cases hlt : e + 1 < c
        · exact Submodule.mul_mem_mul hb (hpow _ hlt)
        · have hec : e + 1 = c := by omega
          rw [hec]
          exact h7 b hb _ hc
      | zero =>
        rw [mul_zero, mul_zero]
        exact Submodule.zero_mem _
      | add x1 x2 _ _ h1 h2 =>
        rw [mul_add, mul_add]
        exact Submodule.add_mem _ h1 h2
      | smul r x _ hx =>
        rw [mul_smul_comm, mul_smul_comm]
        exact Submodule.smul_mem _ r hx
    · intro x1 x2 h1 h2
      rw [mul_add]
      exact Submodule.add_mem _ h1 h2
  have h1 : (1 : A) ∈ Subalgebra.toSubmodule B *
      Submodule.span R ((fun e : ℕ => y ^ e) '' Set.Iio c) := by
    have h := Submodule.mul_mem_mul (show (1 : A) ∈ Subalgebra.toSubmodule B from Subalgebra.one_mem B) (hpow 0 hc0)
    rw [pow_zero, mul_one] at h
    exact h
  have h8 : ∀ m : ℕ, ∀ z : A, z ∈ Subalgebra.toSubmodule B *
      Submodule.span R ((fun e : ℕ => y ^ e) '' Set.Iio c) →
      y ^ m * z ∈ Subalgebra.toSubmodule B *
      Submodule.span R ((fun e : ℕ => y ^ e) '' Set.Iio c) := by
    intro m
    induction m with
    | zero =>
      intro z hz
      rw [pow_zero, one_mul]
      exact hz
    | succ m ih =>
      intro z hz
      rw [pow_succ', mul_assoc]
      exact h2 _ (ih z hz)
  have hmul : ∀ a b : A, a ∈ Subalgebra.toSubmodule B *
      Submodule.span R ((fun e : ℕ => y ^ e) '' Set.Iio c) →
      b ∈ Subalgebra.toSubmodule B *
      Submodule.span R ((fun e : ℕ => y ^ e) '' Set.Iio c) →
      a * b ∈ Subalgebra.toSubmodule B *
      Submodule.span R ((fun e : ℕ => y ^ e) '' Set.Iio c) := by
    intro a b ha hb
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro b0 hb0 p hp
      induction hp using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨e, he, rfl⟩ := hx
        change b0 * y ^ e * b ∈ _
        rw [mul_assoc]
        exact h7 b0 hb0 _ (h8 e b hb)
      | zero =>
        rw [mul_zero, zero_mul]
        exact Submodule.zero_mem _
      | add x1 x2 _ _ h1 h2 =>
        rw [mul_add, add_mul]
        exact Submodule.add_mem _ h1 h2
      | smul r x _ hx =>
        rw [mul_smul_comm, smul_mul_assoc]
        exact Submodule.smul_mem _ r hx
    · intro x1 x2 h1 h2
      rw [add_mul]
      exact Submodule.add_mem _ h1 h2
  obtain ⟨s, hs, hspan⟩ := hB
  refine ⟨Submodule.toSubalgebra _ h1 hmul, ?_, ?_, ?_⟩
  · intro b hb
    rw [Submodule.mem_toSubalgebra]
    have h := Submodule.mul_mem_mul (show b ∈ Subalgebra.toSubmodule B from hb) (hpow 0 hc0)
    rw [pow_zero, mul_one] at h
    exact h
  · rw [Submodule.mem_toSubalgebra]
    have h := h8 1 1 h1
    rw [pow_one, mul_one] at h
    exact h
  · refine ⟨Finset.image₂ (fun a b : A => a * b) s ((Finset.range c).image (fun e : ℕ => y ^ e)), ?_, ?_⟩
    · refine (Finset.card_image₂_le _ _ _).trans ?_
      have h := Finset.card_image_le (s := Finset.range c) (f := fun e : ℕ => y ^ e)
      rw [Finset.card_range] at h
      exact Nat.mul_le_mul hs h
    · rw [Submodule.toSubalgebra_toSubmodule, ← hspan, Submodule.span_mul_span, Finset.coe_image₂,
        Finset.coe_image, Finset.coe_range]
      rfl

theorem p552_div {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (B : Subalgebra R A) (a : A) (ha : a ∈ B)
    (q f : Polynomial A) (h : (Polynomial.X - Polynomial.C a) * q = f) (hf : ∀ i, f.coeff i ∈ B) :
    ∀ i, q.coeff i ∈ B := by
  have hrec : ∀ i, q.coeff i = f.coeff (i + 1) + a * q.coeff (i + 1) := by
    intro i
    rw [← h, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    ring
  have key : ∀ m i : ℕ, q.natDegree < i + m → q.coeff i ∈ B := by
    intro m
    induction m with
    | zero =>
      intro i hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show q.natDegree < i from hi)]
      exact Subalgebra.zero_mem B
    | succ m ih =>
      intro i hi
      rw [hrec i]
      exact Subalgebra.add_mem B (hf _) (Subalgebra.mul_mem B ha (ih (i + 1) (by omega)))
  intro i
  exact key (q.natDegree + 1) i (by omega)

theorem p552_root {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (B : Subalgebra R A) (y : A)
    (q : Polynomial A) (hm : q.Monic) (hq : ∀ i, q.coeff i ∈ B) (hy : Polynomial.eval y q = 0) :
    y ^ q.natDegree ∈ Subalgebra.toSubmodule B *
      Submodule.span R ((fun e : ℕ => y ^ e) '' Set.Iio q.natDegree) := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul] at hy
  have h1 : y ^ q.natDegree = -(∑ i ∈ Finset.range q.natDegree, q.coeff i * y ^ i) := by
    linear_combination hy
  rw [h1]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ (fun i hi => ?_))
  exact Submodule.mul_mem_mul (show q.coeff i ∈ Subalgebra.toSubmodule B from hq i)
    (Submodule.subset_span (Set.mem_image_of_mem _ (Set.mem_Iio.mpr (Finset.mem_range.mp hi))))

noncomputable def p552_Q {A : Type} [CommRing A] {d : ℕ} (x : Fin d → A) (r : ℕ) : Polynomial A :=
  ∏ s ∈ Finset.univ.filter (fun s : Fin d => r ≤ s.val), (Polynomial.X - Polynomial.C (x s))

theorem p552_filter_succ {d : ℕ} (r : ℕ) (h : r < d) :
    Finset.univ.filter (fun s : Fin d => r ≤ s.val) =
      insert (⟨r, h⟩ : Fin d) (Finset.univ.filter (fun s : Fin d => r + 1 ≤ s.val)) := by
  ext s
  rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter, Fin.ext_iff]
  constructor
  · intro hs
    have := hs.2
    by_cases he : s.val = r
    · exact Or.inl he
    · exact Or.inr ⟨Finset.mem_univ _, by omega⟩
  · intro hs
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hs with he | he
    · exact le_of_eq he.symm
    · have := he.2
      omega

theorem p552_filter_notMem {d : ℕ} (r : ℕ) (h : r < d) :
    (⟨r, h⟩ : Fin d) ∉ Finset.univ.filter (fun s : Fin d => r + 1 ≤ s.val) := by
  rw [Finset.mem_filter]
  intro hs
  have := hs.2
  exact absurd this (by exact Nat.not_succ_le_self r)

theorem p552_Q_succ {A : Type} [CommRing A] {d : ℕ} (x : Fin d → A) (r : ℕ) (h : r < d) :
    p552_Q x r = (Polynomial.X - Polynomial.C (x ⟨r, h⟩)) * p552_Q x (r + 1) := by
  unfold p552_Q
  rw [p552_filter_succ r h, Finset.prod_insert (p552_filter_notMem r h)]

theorem p552_filter_card {d : ℕ} : ∀ j r : ℕ, r + j = d →
    (Finset.univ.filter (fun s : Fin d => r ≤ s.val)).card = j := by
  intro j
  induction j with
  | zero =>
    intro r hr
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _
    have := s.isLt
    omega
  | succ j ih =>
    intro r hr
    have h : r < d := by omega
    rw [p552_filter_succ r h, Finset.card_insert_of_notMem (p552_filter_notMem r h), ih (r + 1) (by omega)]

theorem p552_Q_monic {A : Type} [CommRing A] {d : ℕ} (x : Fin d → A) (r : ℕ) : (p552_Q x r).Monic := by
  unfold p552_Q
  exact Polynomial.monic_prod_of_monic _ _ (fun s _ => Polynomial.monic_X_sub_C (x s))

theorem p552_Q_natDegree {A : Type} [CommRing A] [Nontrivial A] {d : ℕ} (x : Fin d → A) (r : ℕ) (h : r ≤ d) :
    (p552_Q x r).natDegree = d - r := by
  unfold p552_Q
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun s _ => Polynomial.monic_X_sub_C (x s))]
  rw [Finset.sum_congr rfl (fun s _ => Polynomial.natDegree_X_sub_C (x s)), Finset.sum_const, smul_eq_mul, mul_one]
  exact p552_filter_card (d - r) r (by omega)

theorem p552_Q_eval {A : Type} [CommRing A] {d : ℕ} (x : Fin d → A) (r : ℕ) (h : r < d) :
    Polynomial.eval (x ⟨r, h⟩) (p552_Q x r) = 0 := by
  rw [p552_Q_succ x r h, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
    zero_mul]

theorem p552_Q_zero_mem {k : Type} [Field k] {n d : ℕ} (j : Fin n) (i : ℕ) :
    (p552_Q (fun s : Fin d => (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k)) 0).coeff i ∈
      Invariants k n d := by
  rw [p552_mem]
  intro σ
  have hmap : (p552_Q (fun s : Fin d => (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k)) 0).map
      (permAction σ).toRingHom =
      p552_Q (fun s : Fin d => (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k)) 0 := by
    unfold p552_Q
    rw [Finset.filter_true_of_mem (fun s _ => Nat.zero_le _), Polynomial.map_prod]
    have e : ∀ s : Fin d, (Polynomial.X - Polynomial.C (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k)).map
        (permAction σ).toRingHom =
        Polynomial.X - Polynomial.C (MvPolynomial.X (σ s, j) : MvPolynomial (Fin d × Fin n) k) := by
      intro s
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      congr 2
      exact p552_permX σ s j
    rw [Finset.prod_congr rfl (fun s _ => e s)]
    exact Equiv.prod_comp σ
      (fun s : Fin d => Polynomial.X - Polynomial.C (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k))
  have h := Polynomial.coeff_map (p := p552_Q (fun s : Fin d =>
    (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k)) 0) (permAction σ).toRingHom i
  rw [hmap] at h
  exact h.symm

theorem p552_col_aux (k : Type) [Field k] (n d : ℕ) (j : Fin n)
    (B : Subalgebra (Invariants k n d) (MvPolynomial (Fin d × Fin n) k)) (N : ℕ)
    (hB : ∃ s : Finset (MvPolynomial (Fin d × Fin n) k), s.card ≤ N ∧
      Submodule.span (Invariants k n d) (s : Set (MvPolynomial (Fin d × Fin n) k)) = Subalgebra.toSubmodule B) :
    ∀ r : ℕ, r ≤ d → ∃ B' : Subalgebra (Invariants k n d) (MvPolynomial (Fin d × Fin n) k), B ≤ B' ∧
      (∀ s : Fin d, s.val < r → (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k) ∈ B') ∧
      (∀ i : ℕ, (p552_Q (fun s : Fin d => (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k)) r).coeff i ∈ B') ∧
      ∃ s : Finset (MvPolynomial (Fin d × Fin n) k), s.card ≤ N * d.descFactorial r ∧
        Submodule.span (Invariants k n d) (s : Set (MvPolynomial (Fin d × Fin n) k)) = Subalgebra.toSubmodule B' := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨B, le_rfl, fun s hs => absurd hs (Nat.not_lt_zero _), fun i => ?_, ?_⟩
    · exact (bot_le : (⊥ : Subalgebra (Invariants k n d) (MvPolynomial (Fin d × Fin n) k)) ≤ B)
        (Algebra.mem_bot.mpr ⟨⟨_, p552_Q_zero_mem j i⟩, rfl⟩)
    · rw [Nat.descFactorial_zero, mul_one]
      exact hB
  | succ r ih =>
    intro hr
    have h : r < d := by omega
    obtain ⟨B1, hle, hX, hQ, hfin⟩ := ih (by omega)
    have hroot := p552_root B1 (MvPolynomial.X ((⟨r, h⟩ : Fin d), j) : MvPolynomial (Fin d × Fin n) k)
      (p552_Q (fun s : Fin d => (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k)) r)
      (p552_Q_monic _ r) hQ
      (p552_Q_eval (fun s : Fin d => (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k)) r h)
    rw [p552_Q_natDegree _ r (by omega)] at hroot
    obtain ⟨B2, hle2, hy, hfin2⟩ := p552_tower B1 _ (d - r) (by omega) hroot (N * d.descFactorial r) hfin
    refine ⟨B2, hle.trans hle2, ?_, ?_, ?_⟩
    · intro s hs
      by_cases hs' : s.val < r
      · exact hle2 (hX s hs')
      · have e : s = (⟨r, h⟩ : Fin d) := Fin.ext (show s.val = r by omega)
        rw [e]
        exact hy
    · exact p552_div B2 _ hy _ _
        (p552_Q_succ (fun s : Fin d => (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k)) r h).symm
        (fun i => hle2 (hQ i))
    · rw [Nat.descFactorial_succ, mul_comm (d - r), ← mul_assoc]
      exact hfin2

theorem p552_cols (k : Type) [Field k] (n d : ℕ) : ∀ m : ℕ, m ≤ n →
    ∃ B : Subalgebra (Invariants k n d) (MvPolynomial (Fin d × Fin n) k),
      (∀ j : Fin n, j.val < m → ∀ s : Fin d, (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k) ∈ B) ∧
      ∃ s : Finset (MvPolynomial (Fin d × Fin n) k), s.card ≤ (Nat.factorial d) ^ m ∧
        Submodule.span (Invariants k n d) (s : Set (MvPolynomial (Fin d × Fin n) k)) = Subalgebra.toSubmodule B := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨⊥, fun j hj => absurd hj (Nat.not_lt_zero _), {1}, ?_, ?_⟩
    · rw [Finset.card_singleton, pow_zero]
    · rw [Finset.coe_singleton, Algebra.toSubmodule_bot, Submodule.one_eq_span]
  | succ m ih =>
    intro hm
    have h : m < n := by omega
    obtain ⟨B, hX, hfin⟩ := ih (by omega)
    obtain ⟨B', hle, hX', -, hfin'⟩ := p552_col_aux k n d ⟨m, h⟩ B _ hfin d le_rfl
    refine ⟨B', ?_, ?_⟩
    · intro j hj s
      by_cases hj' : j.val < m
      · exact hle (hX j hj' s)
      · have e : j = (⟨m, h⟩ : Fin n) := Fin.ext (show j.val = m by omega)
        rw [e]
        exact hX' s s.isLt
    · rw [Nat.descFactorial_self, ← pow_succ] at hfin'
      exact hfin'

theorem p552_spanB (k : Type) [Field k] (n d : ℕ) :
    ∃ s : Finset (MvPolynomial (Fin d × Fin n) k), s.card ≤ (Nat.factorial d) ^ n ∧
      Submodule.span (Invariants k n d) (s : Set (MvPolynomial (Fin d × Fin n) k)) = ⊤ := by
  obtain ⟨B, hX, s, hs, hspan⟩ := p552_cols k n d n le_rfl
  refine ⟨s, hs, ?_⟩
  rw [hspan, eq_top_iff]
  intro p hp0
  clear hp0
  change p ∈ B
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact Subalgebra.algebraMap_mem B (⟨MvPolynomial.C a, p552_C_mem a⟩ : Invariants k n d)
  | add p q hp hq => exact Subalgebra.add_mem B hp hq
  | mul_X p i hp => exact Subalgebra.mul_mem B hp (hX i.2 i.2.isLt i.1)

theorem p552_Gabs_pow {R A K : Type} [CommRing R] [CommRing A] [Field K] [Algebra R A] [Algebra R K] (a n : ℕ)
    (h : ∃ s : Finset A, s.card ≤ a ^ n ∧ Submodule.span R (s : Set A) = ⊤) :
    Module.Finite K (K ⊗[R] A) ∧ Module.finrank K (K ⊗[R] A) ≤ a ^ n ∧
      Module.length (K ⊗[R] A) (K ⊗[R] A) ≤ ((a : ℕ∞) ^ n) := by
  have h0 := p552_Gabs (R := R) (A := A) (K := K) (a ^ n) h
  have hc : ((a ^ n : ℕ) : ℕ∞) = (a : ℕ∞) ^ n := Nat.cast_pow a n
  exact ⟨h0.1, h0.2.1, le_of_le_of_eq h0.2.2 hc⟩

theorem p552_c1 (k : Type) [Field k] (n d : ℕ) (p : PrimeSpectrum (Invariants k n d)) :
    Module.Finite p.asIdeal.ResidueField (Fiber k n d p) ∧
      Module.finrank p.asIdeal.ResidueField (Fiber k n d p) ≤ (Nat.factorial d) ^ n ∧
      Module.length (Fiber k n d p) (Fiber k n d p) ≤ ((Nat.factorial d) ^ n : ℕ∞) :=
  p552_Gabs_pow (R := Invariants k n d) (A := MvPolynomial (Fin d × Fin n) k) (K := p.asIdeal.ResidueField)
    (Nat.factorial d) n (p552_spanB k n d)

theorem p552_c2a (k : Type) [Field k] (n : ℕ) (h2 : (2 : k) ≠ 0) (p : PrimeSpectrum (Invariants k n 2)) :
    Module.finrank p.asIdeal.ResidueField (Fiber k n 2 p) ≤ n + 1 ∧
      Module.length (Fiber k n 2 p) (Fiber k n 2 p) ≤ ((n + 1 : ℕ) : ℕ∞) :=
  (p552_Gabs (R := Invariants k n 2) (A := MvPolynomial (Fin 2 × Fin n) k) (K := p.asIdeal.ResidueField)
    (n + 1) (p552_span2 k n h2)).2

theorem p552_c2b (k : Type) [Field k] (n : ℕ) (h2 : (2 : k) ≠ 0) :
    ∃ p : PrimeSpectrum (Invariants k n 2),
      Module.length (Fiber k n 2 p) (Fiber k n 2 p) = ((n + 1 : ℕ) : ℕ∞) := by
  obtain ⟨p, hp⟩ := p552_low2 k n h2
  exact ⟨p, le_antisymm (p552_c2a k n h2 p).2 hp⟩

theorem p552_span22 (k : Type) [Field k] (n : ℕ) :
    ∃ s : Finset (MvPolynomial (Fin 2 × Fin n) k), s.card ≤ 2 ^ n ∧
      Submodule.span (Invariants k n 2) (s : Set (MvPolynomial (Fin 2 × Fin n) k)) = ⊤ := by
  have h := p552_spanB k n 2
  rw [Nat.factorial_two] at h
  exact h

theorem p552_c3 (k : Type) [Field k] (n : ℕ) (h2 : (2 : k) = 0) :
    ∃ p : PrimeSpectrum (Invariants k n 2),
      Module.length (Fiber k n 2 p) (Fiber k n 2 p) = ((2 ^ n : ℕ) : ℕ∞) := by
  obtain ⟨p, hp⟩ := p552_low_char2 k n h2
  exact ⟨p, le_antisymm (p552_Gabs (R := Invariants k n 2) (A := MvPolynomial (Fin 2 × Fin n) k)
    (K := p.asIdeal.ResidueField) (2 ^ n) (p552_span22 k n)).2.2 hp⟩

end Mo299860Corrected

open OMA.S_mo_299860 Mo299860Corrected TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_299860.main := by
  exact ⟨fun k _ n d p => p552_c1 k n d p,
    fun k _ n h2 => ⟨fun p => p552_c2a k n h2 p, p552_c2b k n h2⟩,
    fun k _ n h2 => p552_c3 k n h2⟩
