import OMAStatements.S_mo_359821

import Mathlib

/-!
# mo-359821: the number of elements of order p^n - 1 in GL(n, p)

Let K be the field with p^n elements, viewed as an n-dimensional space over F_p; GL(n, p) is the unit group of End(K).
The map (T, z) ↦ T·(multiplication by z)·T⁻¹, with z a generator of Kˣ, hits exactly the elements of order p^n - 1:
for such U, F_p[X]/(charpoly U) has p^n elements, all powers of the root, so it is a field isomorphic to K. Each fibre
has (p^n - 1)·n elements (multiplications by Kˣ times the n automorphisms of K). Counting gives the formula;
φ(N) ≤ N gives the second part.
-/

namespace Mo359821Corrected
open OMA.S_mo_359821

-- MODULE 0: multiplication maps, basic group and counting lemmas
noncomputable def p533_mul (F K : Type) [Field F] [Field K] [Algebra F K] : K →* Module.End F K where
  toFun a :=
    { toFun := fun x => a * x
      map_add' := fun x y => mul_add a x y
      map_smul' := fun c x => mul_smul_comm c a x }
  map_one' := LinearMap.ext fun x => one_mul x
  map_mul' a b := LinearMap.ext fun x => mul_assoc a b x

noncomputable def p533_mu (F K : Type) [Field F] [Field K] [Algebra F K] : Kˣ →* (Module.End F K)ˣ :=
  Units.map (p533_mul F K)

theorem p533_mu_apply (F K : Type) [Field F] [Field K] [Algebra F K] (c : Kˣ) (x : K) :
    ((p533_mu F K c : (Module.End F K)ˣ) : Module.End F K) x = (c : K) * x := rfl

theorem p533_mul_apply (F K : Type) [Field F] [Field K] [Algebra F K] (A B : (Module.End F K)ˣ) (x : K) :
    ((A * B : (Module.End F K)ˣ) : Module.End F K) x = (A : Module.End F K) ((B : Module.End F K) x) := rfl

theorem p533_mu_inj (F K : Type) [Field F] [Field K] [Algebra F K] : Function.Injective (p533_mu F K) := by
  intro c d h
  apply Units.ext
  have h1 := congrArg (fun V : (Module.End F K)ˣ => (V : Module.End F K) (1 : K)) h
  have h2 : (c : K) * 1 = (d : K) * 1 := h1
  rw [mul_one, mul_one] at h2
  exact h2

theorem p533_End_ne (F K : Type) [Field F] [Field K] [Algebra F K] : (0 : Module.End F K) ≠ 1 := by
  intro h
  have h1 := congrArg (fun g : Module.End F K => g (1 : K)) h
  have h2 : (0 : K) = 1 := h1
  exact zero_ne_one h2

theorem p533_semi {G : Type} [Monoid G] (W A B : G) (h : W * A = B * W) (k : ℕ) : W * A ^ k = B ^ k * W := by
  induction k with
  | zero => rw [pow_zero, pow_zero, mul_one, one_mul]
  | succ k ih => rw [pow_succ, pow_succ, ← mul_assoc W, ih, mul_assoc (B ^ k) W A, h, ← mul_assoc]

theorem p533_powers {G : Type} [Group G] [Finite G] (z : G) (hz : orderOf z = Nat.card G) (a : G) :
    ∃ k : ℕ, z ^ k = a := by
  have h1 : Subgroup.zpowers z = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hz])
  have h2 : a ∈ Subgroup.zpowers z := by rw [h1]; exact Subgroup.mem_top a
  exact (Submonoid.mem_powers_iff a z).mp (mem_powers_iff_mem_zpowers.mpr h2)

theorem p533_card_fib {α β : Type} [Finite α] [Finite β] (f : α → β) (m : ℕ)
    (h : ∀ b, Nat.card {a // f a = b} = m) : Nat.card α = Nat.card β * m := by
  have : Fintype β := Fintype.ofFinite β
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

theorem p533_arith (n N X G t : ℕ) (hn : 2 ≤ n) (hN : 0 < N) (ht : t ≤ N) (h : n * N * X = t * G) :
    2 * X ≤ G := by
  have h3 : N * (n * X) ≤ N * G := by
    calc N * (n * X) = n * N * X := by ring
      _ = t * G := h
      _ ≤ N * G := Nat.mul_le_mul_right G ht
  have h4 : n * X ≤ G := Nat.le_of_mul_le_mul_left h3 hN
  exact le_trans (Nat.mul_le_mul_right X hn) h4

-- MODULE 1: the number of generators of the unit group of a finite field
theorem p533_prim (K : Type) [Field K] [Finite K] :
    Nat.card {z : Kˣ // orderOf z = Nat.card Kˣ} = Nat.totient (Nat.card Kˣ) := by
  have : Fintype Kˣ := Fintype.ofFinite Kˣ
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact IsCyclic.card_orderOf_eq_totient (dvd_refl (Fintype.card Kˣ))

-- MODULE 2: the quotient ring F_p[X]/(f) for an annihilating monic f of the right degree
theorem p533_adj (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Finite K] [Algebra (ZMod p) K]
    (U : (Module.End (ZMod p) K)ˣ) (hU : orderOf U + 1 = Nat.card K)
    (f : Polynomial (ZMod p)) (hmon : f.Monic) (hdeg : Nat.card K = p ^ f.natDegree)
    (hf : Polynomial.aeval (U : Module.End (ZMod p) K) f = 0) :
    ∃ φ : AdjoinRoot f →ₐ[ZMod p] Module.End (ZMod p) K,
      φ (AdjoinRoot.root f) = (U : Module.End (ZMod p) K) ∧ Function.Injective φ ∧
      Nat.card (AdjoinRoot f) = Nat.card K ∧
      (∀ r : AdjoinRoot f, r ≠ 0 → ∃ k : ℕ, r = AdjoinRoot.root f ^ k) := by
  have : Nontrivial (Module.End (ZMod p) K) := ⟨⟨0, 1, p533_End_ne (ZMod p) K⟩⟩
  have hmem : ∀ a : Polynomial (ZMod p), a ∈ Ideal.span {f} →
      (Polynomial.aeval (U : Module.End (ZMod p) K)) a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, hf, zero_mul]
  obtain ⟨φ, hφmk⟩ : ∃ φ : AdjoinRoot f →ₐ[ZMod p] Module.End (ZMod p) K,
      ∀ a, φ (AdjoinRoot.mk f a) = Polynomial.aeval (U : Module.End (ZMod p) K) a := by
    refine ⟨Ideal.Quotient.liftₐ (Ideal.span {f}) (Polynomial.aeval (U : Module.End (ZMod p) K)) hmem, fun a => ?_⟩
    rfl
  have hφroot : φ (AdjoinRoot.root f) = (U : Module.End (ZMod p) K) :=
    (hφmk Polynomial.X).trans (Polynomial.aeval_X _)
  have hfinM : Module.Finite (ZMod p) (AdjoinRoot f) := hmon.finite_adjoinRoot
  have : Finite (AdjoinRoot f) := Module.finite_of_finite (ZMod p)
  have hfr : Module.finrank (ZMod p) (AdjoinRoot f) = f.natDegree := (AdjoinRoot.powerBasis' hmon).finrank
  have hcR : Nat.card (AdjoinRoot f) = Nat.card K := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := AdjoinRoot f), Nat.card_zmod, hfr, hdeg]
  obtain ⟨g, hg⟩ : ∃ g : Fin (Nat.card K) → AdjoinRoot f,
      ∀ k, g k = if (k : ℕ) + 1 = Nat.card K then 0 else AdjoinRoot.root f ^ (k : ℕ) := ⟨_, fun k => rfl⟩
  have hUne : ∀ k : ℕ, (U : Module.End (ZMod p) K) ^ k ≠ 0 := fun k => by
    rw [← Units.val_pow_eq_pow_val]; exact Units.ne_zero _
  have hφg_inj : ∀ i j : Fin (Nat.card K), φ (g i) = φ (g j) → i = j := by
    intro i j hij
    rw [hg i, hg j] at hij
    have hi' := i.isLt
    have hj' := j.isLt
    by_cases hi : (i : ℕ) + 1 = Nat.card K
    · by_cases hj : (j : ℕ) + 1 = Nat.card K
      · exact Fin.ext (by omega)
      · rw [if_pos hi, if_neg hj, map_zero, map_pow, hφroot] at hij
        exact absurd hij.symm (hUne _)
    · by_cases hj : (j : ℕ) + 1 = Nat.card K
      · rw [if_neg hi, if_pos hj, map_zero, map_pow, hφroot] at hij
        exact absurd hij (hUne _)
      · rw [if_neg hi, if_neg hj, map_pow, map_pow, hφroot] at hij
        have h1 : U ^ (i : ℕ) = U ^ (j : ℕ) :=
          Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]; exact hij)
        have h3 : (i : ℕ) % orderOf U = (j : ℕ) % orderOf U := pow_eq_pow_iff_modEq.mp h1
        have hi2 : (i : ℕ) < orderOf U := by omega
        have hj2 : (j : ℕ) < orderOf U := by omega
        rw [Nat.mod_eq_of_lt hi2, Nat.mod_eq_of_lt hj2] at h3
        exact Fin.ext h3
  have hg_inj : Function.Injective g := fun i j h => hφg_inj i j (congrArg φ h)
  have hcfin : Nat.card (Fin (Nat.card K)) = Nat.card (AdjoinRoot f) :=
    (Nat.card_eq_fintype_card.trans (Fintype.card_fin _)).trans hcR.symm
  have hg_bij : Function.Bijective g := (Nat.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcfin⟩
  have hφinj : Function.Injective φ := by
    intro x y hxy
    obtain ⟨i, rfl⟩ := hg_bij.2 x
    obtain ⟨j, rfl⟩ := hg_bij.2 y
    rw [hφg_inj i j hxy]
  refine ⟨φ, hφroot, hφinj, hcR, ?_⟩
  intro r hr
  obtain ⟨k, rfl⟩ := hg_bij.2 r
  rw [hg] at hr ⊢
  by_cases hk : (k : ℕ) + 1 = Nat.card K
  · rw [if_pos hk] at hr
    exact absurd rfl hr
  · exact ⟨k, by rw [if_neg hk]⟩

-- MODULE 3: an element of order p^n - 1 is conjugate to a multiplication map
theorem p533_irr (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K]
    (U : (Module.End (ZMod p) K)ˣ) (f : Polynomial (ZMod p)) (hmon : f.Monic)
    (φ : AdjoinRoot f →ₐ[ZMod p] Module.End (ZMod p) K)
    (hφ : φ (AdjoinRoot.root f) = (U : Module.End (ZMod p) K)) (hinj : Function.Injective φ)
    (hpow : ∀ r : AdjoinRoot f, r ≠ 0 → ∃ k : ℕ, r = AdjoinRoot.root f ^ k)
    (m : ℕ) (hm : m ≠ 0) (hUm : U ^ m = 1) : Irreducible f := by
  have hroot : AdjoinRoot.root f ^ m = 1 := by
    apply hinj
    rw [map_pow, hφ, map_one, ← Units.val_pow_eq_pow_val, hUm, Units.val_one]
  have hunit : IsUnit (AdjoinRoot.root f) := IsUnit.of_pow_eq_one hroot hm
  have hne : (0 : AdjoinRoot f) ≠ 1 := fun h =>
    p533_End_ne (ZMod p) K ((map_zero φ).symm.trans ((congrArg φ h).trans (map_one φ)))
  have hfield : IsField (AdjoinRoot f) :=
    { exists_pair_ne := ⟨0, 1, hne⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {a} ha => by
        obtain ⟨k, rfl⟩ := hpow a ha
        exact (hunit.pow k).exists_right_inv }
  have hmax : (Ideal.span {f}).IsMaximal := Ideal.Quotient.maximal_of_isField _ hfield
  exact ((Ideal.span_singleton_prime hmon.ne_zero).mp hmax.isPrime).irreducible

theorem p533_exists (p n : ℕ) [Fact p.Prime] (K : Type) [Field K] [Finite K] [Algebra (ZMod p) K]
    (hcard : Nat.card K = p ^ n) (hrank : Module.finrank (ZMod p) K = n)
    (U : (Module.End (ZMod p) K)ˣ) (hU : orderOf U = p ^ n - 1) :
    ∃ (T : (Module.End (ZMod p) K)ˣ) (z : Kˣ), T * p533_mu (ZMod p) K z * T⁻¹ = U := by
  have : Nontrivial (Module.End (ZMod p) K) := ⟨⟨0, 1, p533_End_ne (ZMod p) K⟩⟩
  have hmon := LinearMap.charpoly_monic (U : Module.End (ZMod p) K)
  have hdeg : (U : Module.End (ZMod p) K).charpoly.natDegree = n := by
    rw [LinearMap.charpoly_natDegree, hrank]
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hU' : orderOf U + 1 = Nat.card K := by
    rw [hU, hcard]
    omega
  have hm : orderOf U ≠ 0 := by omega
  obtain ⟨φ, hφ, hinj, hcR, hpow⟩ := p533_adj p K U hU' _ hmon (by rw [hdeg, hcard])
    (LinearMap.aeval_self_charpoly _)
  have : Fact (Irreducible (U : Module.End (ZMod p) K).charpoly) :=
    ⟨p533_irr p K U _ hmon φ hφ hinj hpow (orderOf U) hm (pow_orderOf_eq_one U)⟩
  have : Finite (AdjoinRoot (U : Module.End (ZMod p) K).charpoly) :=
    Nat.finite_of_card_ne_zero (by rw [hcR]; omega)
  have : Fintype (AdjoinRoot (U : Module.End (ZMod p) K).charpoly) := Fintype.ofFinite _
  have : Fintype K := Fintype.ofFinite K
  have hcc : Fintype.card (AdjoinRoot (U : Module.End (ZMod p) K).charpoly) = Fintype.card K :=
    (Nat.card_eq_fintype_card.symm.trans hcR).trans Nat.card_eq_fintype_card
  obtain ⟨e⟩ : Nonempty (AdjoinRoot (U : Module.End (ZMod p) K).charpoly ≃ₐ[ZMod p] K) :=
    ⟨FiniteField.algEquivOfCardEq p hcc⟩
  obtain ⟨Tl, hTl⟩ : ∃ Tl : K →ₗ[ZMod p] K, ∀ a, Tl a = φ (e.symm a) 1 :=
    ⟨(LinearMap.applyₗ (1 : K)).comp (φ.toLinearMap.comp e.symm.toLinearMap), fun a => rfl⟩
  have hTinj : Function.Injective Tl := by
    refine (injective_iff_map_eq_zero Tl).mpr ?_
    intro a ha
    by_contra hne
    have hr : e.symm a ≠ 0 := fun h => hne (e.symm.injective (h.trans (map_zero e.symm).symm))
    obtain ⟨k, hk⟩ := hpow _ hr
    have h1 : φ (e.symm a) = ((U ^ k : (Module.End (ZMod p) K)ˣ) : Module.End (ZMod p) K) := by
      rw [hk, map_pow, hφ, Units.val_pow_eq_pow_val]
    have h2 : ((U ^ k : (Module.End (ZMod p) K)ˣ) : Module.End (ZMod p) K) 1 = 0 := by
      rw [← h1, ← hTl]
      exact ha
    have h3 := congrArg (fun V : (Module.End (ZMod p) K)ˣ => (V : Module.End (ZMod p) K) (1 : K))
      (inv_mul_cancel (U ^ k))
    have h4 : (((U ^ k)⁻¹ : (Module.End (ZMod p) K)ˣ) : Module.End (ZMod p) K)
        (((U ^ k : (Module.End (ZMod p) K)ˣ) : Module.End (ZMod p) K) 1) = 1 := h3
    rw [h2, map_zero] at h4
    exact zero_ne_one h4
  obtain ⟨T, hT⟩ : ∃ T : (Module.End (ZMod p) K)ˣ, ∀ a, (T : Module.End (ZMod p) K) a = Tl a :=
    ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.ofInjectiveEndo Tl hTinj), fun a => rfl⟩
  have hne0 : e (AdjoinRoot.root (U : Module.End (ZMod p) K).charpoly) ≠ 0 := fun h => by
    have h0 : AdjoinRoot.root (U : Module.End (ZMod p) K).charpoly = 0 :=
      e.injective (h.trans (map_zero e).symm)
    exact Units.ne_zero U (by rw [← hφ, h0, map_zero])
  have key : ∀ a, Tl (e (AdjoinRoot.root (U : Module.End (ZMod p) K).charpoly) * a) =
      (U : Module.End (ZMod p) K) (Tl a) := by
    intro a
    rw [hTl, hTl, map_mul, AlgEquiv.symm_apply_apply, map_mul, hφ]
    rfl
  refine ⟨T, Units.mk0 _ hne0, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  apply LinearMap.ext
  intro a
  rw [p533_mul_apply, p533_mul_apply, p533_mu_apply, hT, hT, Units.val_mk0]
  exact key a

-- MODULE 4: every fibre of (T, z) -> T * mu z * T⁻¹ is a torsor under K^x x Aut(K/F)
theorem p533_fibre (F K : Type) [Field F] [Field K] [Algebra F K] [Finite K]
    (T0 : (Module.End F K)ˣ) (z0 : Kˣ) (hz0 : orderOf z0 = Nat.card Kˣ) :
    Nat.card {d : (Module.End F K)ˣ × {z : Kˣ // orderOf z = Nat.card Kˣ} //
        d.1 * p533_mu F K d.2.1 * d.1⁻¹ = T0 * p533_mu F K z0 * T0⁻¹} =
      Nat.card Kˣ * Nat.card (K ≃ₐ[F] K) := by
  rw [← Nat.card_prod]
  symm
  obtain ⟨A, hA⟩ : ∃ A : (K ≃ₐ[F] K) → (Module.End F K)ˣ,
      ∀ (t : K ≃ₐ[F] K) (x : K), ((A t : (Module.End F K)ˣ) : Module.End F K) x = t x :=
    ⟨fun t => LinearMap.GeneralLinearGroup.ofLinearEquiv t.toLinearEquiv, fun t x => rfl⟩
  obtain ⟨S, hS1, hS2⟩ : ∃ S : (K ≃ₐ[F] K) → Kˣ → Kˣ,
      (∀ t z, ((S t z : Kˣ) : K) = t.symm (z : K)) ∧ ∀ t z, orderOf (S t z) = orderOf z :=
    ⟨fun t => ⇑(Units.mapEquiv t.symm.toRingEquiv.toMulEquiv), fun t z => rfl,
      fun t z => MulEquiv.orderOf_eq _ z⟩
  have hAS : ∀ (t : K ≃ₐ[F] K) (z : Kˣ), A t * p533_mu F K (S t z) = p533_mu F K z * A t := by
    intro t z
    apply Units.ext
    apply LinearMap.ext
    intro x
    rw [p533_mul_apply, p533_mul_apply, p533_mu_apply, p533_mu_apply, hA, hA, hS1, map_mul,
      AlgEquiv.apply_symm_apply]
  have hcomm : ∀ c z : Kˣ, p533_mu F K c * p533_mu F K z = p533_mu F K z * p533_mu F K c :=
    fun c z => (map_mul (p533_mu F K) c z).symm.trans
      ((congrArg (p533_mu F K) (mul_comm c z)).trans (map_mul (p533_mu F K) z c))
  have hval : ∀ (c : Kˣ) (t : K ≃ₐ[F] K),
      (T0 * p533_mu F K c * A t) * p533_mu F K (S t z0) * (T0 * p533_mu F K c * A t)⁻¹ =
        T0 * p533_mu F K z0 * T0⁻¹ := by
    intro c t
    rw [mul_inv_eq_iff_eq_mul]
    calc T0 * p533_mu F K c * A t * p533_mu F K (S t z0)
        = T0 * p533_mu F K c * (A t * p533_mu F K (S t z0)) := mul_assoc _ _ _
      _ = T0 * p533_mu F K c * (p533_mu F K z0 * A t) := by rw [hAS]
      _ = T0 * (p533_mu F K c * p533_mu F K z0) * A t := by group
      _ = T0 * (p533_mu F K z0 * p533_mu F K c) * A t := by rw [hcomm]
      _ = T0 * p533_mu F K z0 * T0⁻¹ * (T0 * p533_mu F K c * A t) := by group
  let f : Kˣ × (K ≃ₐ[F] K) → {d : (Module.End F K)ˣ × {z : Kˣ // orderOf z = Nat.card Kˣ} //
        d.1 * p533_mu F K d.2.1 * d.1⁻¹ = T0 * p533_mu F K z0 * T0⁻¹} :=
    fun ct => ⟨(T0 * p533_mu F K ct.1 * A ct.2, ⟨S ct.2 z0, (hS2 ct.2 z0).trans hz0⟩), hval ct.1 ct.2⟩
  apply Nat.card_eq_of_bijective f
  constructor
  · rintro ⟨c, t⟩ ⟨c', t'⟩ h
    have h1 : T0 * p533_mu F K c * A t = T0 * p533_mu F K c' * A t' := congrArg (fun d => d.1.1) h
    have h2 : S t z0 = S t' z0 := congrArg (fun d => d.1.2.1) h
    have h4 : t.symm (z0 : K) = t'.symm (z0 : K) := by
      rw [← hS1 t z0, ← hS1 t' z0, h2]
    have h3 : ∀ y : K, t.symm y = t'.symm y := by
      intro y
      by_cases hy : y = 0
      · rw [hy, map_zero, map_zero]
      · obtain ⟨k, hk⟩ := p533_powers z0 hz0 (Units.mk0 y hy)
        have hy' : y = (z0 : K) ^ k := by
          have hv := congrArg Units.val hk
          rw [Units.val_pow_eq_pow_val, Units.val_mk0] at hv
          exact hv.symm
        rw [hy', map_pow, map_pow, h4]
    have h5 : t = t' := AlgEquiv.ext fun x => by
      calc t x = t' (t'.symm (t x)) := (t'.apply_symm_apply (t x)).symm
        _ = t' (t.symm (t x)) := by rw [h3]
        _ = t' x := by rw [t.symm_apply_apply]
    subst h5
    have h6 : p533_mu F K c = p533_mu F K c' := mul_left_cancel (mul_right_cancel h1)
    rw [p533_mu_inj F K h6]
  · rintro ⟨⟨T, ⟨z, hz⟩⟩, hd⟩
    have hd' : T * p533_mu F K z * T⁻¹ = T0 * p533_mu F K z0 * T0⁻¹ := hd
    obtain ⟨W, hWdef⟩ : ∃ W : (Module.End F K)ˣ, W = T0⁻¹ * T := ⟨_, rfl⟩
    have hW : W * p533_mu F K z = p533_mu F K z0 * W := by
      have h1 : T * p533_mu F K z = T0 * p533_mu F K z0 * T0⁻¹ * T := mul_inv_eq_iff_eq_mul.mp hd'
      calc W * p533_mu F K z = T0⁻¹ * (T * p533_mu F K z) := by rw [hWdef, mul_assoc]
        _ = T0⁻¹ * (T0 * p533_mu F K z0 * T0⁻¹ * T) := by rw [h1]
        _ = p533_mu F K z0 * W := by
          rw [hWdef]
          group
    have hWk : ∀ (k : ℕ) (x : K), (W : Module.End F K) ((z : K) ^ k * x) =
        (z0 : K) ^ k * (W : Module.End F K) x := by
      intro k x
      have h := p533_semi W (p533_mu F K z) (p533_mu F K z0) hW k
      rw [← map_pow, ← map_pow] at h
      have h' := congrArg (fun V : (Module.End F K)ˣ => (V : Module.End F K) x) h
      have h'' : ((W * p533_mu F K (z ^ k) : (Module.End F K)ˣ) : Module.End F K) x =
          ((p533_mu F K (z0 ^ k) * W : (Module.End F K)ˣ) : Module.End F K) x := h'
      rw [p533_mul_apply, p533_mul_apply, p533_mu_apply, p533_mu_apply, Units.val_pow_eq_pow_val,
        Units.val_pow_eq_pow_val] at h''
      exact h''
    have hinvW := congrArg (fun V : (Module.End F K)ˣ => (V : Module.End F K) (1 : K)) (inv_mul_cancel W)
    have hinvW' : ((W⁻¹ : (Module.End F K)ˣ) : Module.End F K) ((W : Module.End F K) 1) = 1 := hinvW
    have hc : (W : Module.End F K) 1 ≠ 0 := fun h => by
      rw [h, map_zero] at hinvW'
      exact zero_ne_one hinvW'
    obtain ⟨cu, hcu⟩ : ∃ cu : Kˣ, (cu : K) = (W : Module.End F K) 1 := ⟨Units.mk0 _ hc, rfl⟩
    have hic : ((cu⁻¹ : Kˣ) : K) * (W : Module.End F K) 1 = 1 := by
      rw [← hcu]
      exact Units.inv_mul cu
    obtain ⟨tu, htu⟩ : ∃ tu : (Module.End F K)ˣ, tu = p533_mu F K cu⁻¹ * W := ⟨_, rfl⟩
    have htux : ∀ x, (tu : Module.End F K) x = ((cu⁻¹ : Kˣ) : K) * (W : Module.End F K) x := fun x => by
      rw [htu, p533_mul_apply, p533_mu_apply]
    have e1 : ∀ w, (LinearMap.GeneralLinearGroup.toLinearEquiv tu) w =
        ((cu⁻¹ : Kˣ) : K) * (W : Module.End F K) w := fun w => htux w
    have hone : (LinearMap.GeneralLinearGroup.toLinearEquiv tu) 1 = 1 := (e1 1).trans hic
    have a3 : ∀ k : ℕ, ((cu⁻¹ : Kˣ) : K) * ((z0 : K) ^ k * (W : Module.End F K) 1) = (z0 : K) ^ k := by
      intro k
      rw [mul_left_comm, hic, mul_one]
    have hmul : ∀ x y : K, (LinearMap.GeneralLinearGroup.toLinearEquiv tu) (x * y) =
        (LinearMap.GeneralLinearGroup.toLinearEquiv tu) x *
          (LinearMap.GeneralLinearGroup.toLinearEquiv tu) y := by
      intro x y
      rw [e1, e1, e1]
      by_cases hx : x = 0
      · rw [hx, zero_mul, map_zero, mul_zero, zero_mul]
      · obtain ⟨k, hk⟩ := p533_powers z hz (Units.mk0 x hx)
        have hx' : x = (z : K) ^ k := by
          have hv := congrArg Units.val hk
          rw [Units.val_pow_eq_pow_val, Units.val_mk0] at hv
          exact hv.symm
        have a1 := hWk k y
        have a2 := hWk k 1
        rw [mul_one] at a2
        rw [hx', a1, a2, a3 k, mul_left_comm]
    obtain ⟨t, ht⟩ : ∃ t : K ≃ₐ[F] K, ∀ x, t x = ((cu⁻¹ : Kˣ) : K) * (W : Module.End F K) x :=
      ⟨AlgEquiv.ofLinearEquiv (LinearMap.GeneralLinearGroup.toLinearEquiv tu) hone hmul, fun x => e1 x⟩
    have hAt : A t = p533_mu F K cu⁻¹ * W := by
      apply Units.ext
      apply LinearMap.ext
      intro x
      rw [hA, ht, p533_mul_apply, p533_mu_apply]
    have hWz : (W : Module.End F K) (z : K) = (z0 : K) * (W : Module.End F K) 1 := by
      have a2 := hWk 1 1
      rw [pow_one, pow_one, mul_one] at a2
      exact a2
    refine ⟨(cu, t), ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · show T0 * p533_mu F K cu * A t = T
      rw [hAt, hWdef, map_inv]
      group
    · apply Subtype.ext
      show S t z0 = z
      apply Units.ext
      rw [hS1, AlgEquiv.symm_apply_eq, ht, hWz, mul_left_comm, hic, mul_one]

-- MODULE 5: the count inside a field K with p^n elements
theorem p533_K (p n : ℕ) [Fact p.Prime] (K : Type) [Field K] [Finite K] [Algebra (ZMod p) K]
    (hcard : Nat.card K = p ^ n) (hrank : Module.finrank (ZMod p) K = n) :
    n * (p ^ n - 1) * Nat.card {U : (Module.End (ZMod p) K)ˣ // orderOf U = p ^ n - 1} =
      Nat.totient (p ^ n - 1) * Nat.card (Module.End (ZMod p) K)ˣ := by
  have hN : Nat.card Kˣ = p ^ n - 1 := by rw [Nat.card_units K, hcard]
  have haut : Nat.card (K ≃ₐ[ZMod p] K) = n := (IsGalois.card_aut_eq_finrank (ZMod p) K).trans hrank
  have : Finite (Module.End (ZMod p) K) :=
    Finite.of_injective (fun g : Module.End (ZMod p) K => (g : K → K)) DFunLike.coe_injective
  have : Finite (Module.End (ZMod p) K)ˣ :=
    Finite.of_injective (fun u : (Module.End (ZMod p) K)ˣ => (u : Module.End (ZMod p) K)) (fun _ _ h => Units.ext h)
  rw [← hN]
  have hord : ∀ (T : (Module.End (ZMod p) K)ˣ) (z : Kˣ),
      orderOf (T * p533_mu (ZMod p) K z * T⁻¹) = orderOf z := fun T z =>
    (MulEquiv.orderOf_eq (MulAut.conj T) (p533_mu (ZMod p) K z)).trans
      (orderOf_injective (p533_mu (ZMod p) K) (p533_mu_inj (ZMod p) K) z)
  obtain ⟨f, hf⟩ : ∃ f : (Module.End (ZMod p) K)ˣ × {z : Kˣ // orderOf z = Nat.card Kˣ} →
      {U : (Module.End (ZMod p) K)ˣ // orderOf U = Nat.card Kˣ},
      ∀ d, (f d : (Module.End (ZMod p) K)ˣ) = d.1 * p533_mu (ZMod p) K d.2.1 * d.1⁻¹ :=
    ⟨fun d => ⟨d.1 * p533_mu (ZMod p) K d.2.1 * d.1⁻¹, (hord d.1 d.2.1).trans d.2.2⟩, fun d => rfl⟩
  have hfib : ∀ b, Nat.card {a // f a = b} = Nat.card Kˣ * Nat.card (K ≃ₐ[ZMod p] K) := by
    intro b
    obtain ⟨T0, z0, h0⟩ := p533_exists p n K hcard hrank b.1 (b.2.trans hN)
    have hz0 : orderOf z0 = Nat.card Kˣ := by
      rw [← hord T0 z0, h0]
      exact b.2
    refine (Nat.card_congr (Equiv.subtypeEquivRight (fun d => ?_))).trans
      (p533_fibre (ZMod p) K T0 z0 hz0)
    rw [h0, ← hf d]
    exact Subtype.ext_iff
  have key := p533_card_fib f _ hfib
  rw [Nat.card_prod, p533_prim K, haut] at key
  calc n * Nat.card Kˣ * Nat.card {U : (Module.End (ZMod p) K)ˣ // orderOf U = Nat.card Kˣ}
      = Nat.card {U : (Module.End (ZMod p) K)ˣ // orderOf U = Nat.card Kˣ} * (Nat.card Kˣ * n) := by ring
    _ = Nat.card (Module.End (ZMod p) K)ˣ * Nat.totient (Nat.card Kˣ) := key.symm
    _ = Nat.totient (Nat.card Kˣ) * Nat.card (Module.End (ZMod p) K)ˣ := mul_comm _ _

-- MODULE 6: transfer to GL(n, p) through a basis of GaloisField p n
theorem p533_GL (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    n * (p ^ n - 1) * Nat.card {g : GL (Fin n) (ZMod p) // orderOf g = p ^ n - 1} =
      Nat.totient (p ^ n - 1) * Nat.card (GL (Fin n) (ZMod p)) := by
  have hn0 : n ≠ 0 := by omega
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n hn0
  have hrank : Module.finrank (ZMod p) (GaloisField p n) = n := GaloisField.finrank p hn0
  obtain ⟨e⟩ : Nonempty (GL (Fin n) (ZMod p) ≃* (Module.End (ZMod p) (GaloisField p n))ˣ) :=
    ⟨Units.mapEquiv (Matrix.toLinAlgEquiv
      (Module.finBasisOfFinrankEq (ZMod p) (GaloisField p n) hrank)).toRingEquiv.toMulEquiv⟩
  have h1 : Nat.card (GL (Fin n) (ZMod p)) = Nat.card (Module.End (ZMod p) (GaloisField p n))ˣ :=
    Nat.card_congr e.toEquiv
  have h2 : Nat.card {g : GL (Fin n) (ZMod p) // orderOf g = p ^ n - 1} =
      Nat.card {U : (Module.End (ZMod p) (GaloisField p n))ˣ // orderOf U = p ^ n - 1} :=
    Nat.card_congr (e.toEquiv.subtypeEquiv (fun g => by
      rw [show e.toEquiv g = e g from rfl, MulEquiv.orderOf_eq]))
  rw [h2, h1]
  exact p533_K p n (GaloisField p n) hcard hrank

end Mo359821Corrected

open OMA.S_mo_359821 Mo359821Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_359821.main := by
  refine ⟨fun p hp n hn => ?_, fun p hp n hn => ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    exact p533_GL p n hn
  · have : Fact p.Prime := ⟨hp⟩
    have h5 : p ^ 1 ≤ p ^ n := Nat.pow_le_pow_right hp.pos (by omega)
    rw [pow_one] at h5
    have h6 := hp.two_le
    exact p533_arith n (p ^ n - 1) _ _ _ hn (by omega) (Nat.totient_le _) (p533_GL p n (by omega))
