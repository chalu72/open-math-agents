import OMAStatements.S_mo_506274

import Mathlib

/-!
# Both directions: k[x]/(P₁ⁿ) ≅ k[x]/(P₂ⁿ) and k[x]/(P₁) ≅ k[x]/(P₂)

R = k[X]/(Pⁿ), L = k[X]/(P), f : R → L the projection, π the class of P.

* 1. ⇒ 2.: ker f is the set of nilpotent elements of R, which every ring isomorphism preserves.
* 2. ⇒ 1.: R is isomorphic as a ring to L[t]/(tⁿ), which depends only on the ring L and on n. Given a ring
  section s of f, the map L[t] → R, t ↦ π, is onto (subtract s (f u) and iterate) with kernel (tⁿ).
* A section exists. Characteristic 0: L over k is finite separable, hence formally smooth, and the identity of
  L lifts along the nilpotent surjection f. Characteristic p (no k-linear section need exist): let T_i be the
  subring of p^i-th powers of R; for p^e ≥ n, T_e maps isomorphically onto the p^e-th powers of L. Descending
  in i, a subring K of T_(i+1) on which f is injective with image containing all p^(i+1)-th powers is enlarged,
  by Zorn's lemma and adjoining p-th roots a (a^p in K; X^p - c is irreducible over the field f(K) when c is
  not a p-th power there), to such a subring of T_i; at i = 0 it is a coefficient field.
-/

namespace Mo506274Corrected
open OMA.S_mo_506274 Polynomial

theorem p421_indep (p : ℕ) (hp : p.Prime) (S F : Type) [CommRing S] [Field F] [ExpChar F p]
    (f : S →+* F) (K : Subring S)
    (hinj : ∀ x ∈ K, f x = 0 → x = 0)
    (hinv : ∀ x ∈ K, f x ≠ 0 → ∃ x' ∈ K, f x' = (f x)⁻¹)
    (a : S) (ha : a ^ p ∈ K) (hγ : ∀ x ∈ K, f x ≠ f a) :
    ∀ x ∈ Subring.closure ((K : Set S) ∪ {a}), f x = 0 → x = 0 := by
  classical
  let φ : K →+* F := f.comp K.subtype
  have hφ : ∀ x : K, φ x = f x.1 := fun x => rfl
  have hφinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (hinj x.1 x.2 hx)
  let M : Subfield F :=
    { φ.range with
      inv_mem' := by
        rintro _ ⟨x, rfl⟩
        by_cases h0 : φ x = 0
        · rw [h0, inv_zero]; exact ⟨0, map_zero φ⟩
        · obtain ⟨x', hx', e⟩ := hinv x.1 x.2 h0
          exact ⟨⟨x', hx'⟩, e⟩ }
  have hM : ∀ x : K, φ x ∈ M := fun x => ⟨x, rfl⟩
  let ψ : K →+* M := φ.codRestrict M hM
  have hψ : ∀ x : K, (ψ x : F) = f x.1 := fun x => rfl
  have hψsurj : Function.Surjective ψ := by
    rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩
  have hψinj : Function.Injective ψ := fun x y h => hφinj (congrArg Subtype.val h)
  let κ : K := ⟨a ^ p, ha⟩
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C (ψ κ) : Polynomial M) := by
    apply X_pow_sub_C_irreducible_of_prime hp
    intro b hb
    obtain ⟨k0, rfl⟩ := hψsurj b
    have h1 : (f k0.1) ^ p = (f a) ^ p := by
      have h2 := congrArg Subtype.val hb
      rw [SubmonoidClass.coe_pow, hψ, hψ, map_pow] at h2
      exact h2
    exact hγ k0.1 k0.2 (frobenius_inj F p h1)
  have hga : Polynomial.eval₂ M.subtype (f a)
      (Polynomial.X ^ p - Polynomial.C (ψ κ) : Polynomial M) = 0 := by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    show f a ^ p - f (a ^ p) = 0
    rw [map_pow, sub_self]
  let ev : Polynomial K →+* S := Polynomial.eval₂RingHom K.subtype a
  have hev : ∀ r, ev r = Polynomial.eval₂ K.subtype a r := fun r => rfl
  have hle : Subring.closure ((K : Set S) ∪ {a}) ≤ ev.range := by
    rw [Subring.closure_le]
    rintro x (hx | hx)
    · exact ⟨Polynomial.C ⟨x, hx⟩, by rw [hev, Polynomial.eval₂_C]; rfl⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨Polynomial.X, by rw [hev, Polynomial.eval₂_X]⟩
  intro x hx hfx
  obtain ⟨r, rfl⟩ := hle hx
  rw [hev] at hfx ⊢
  have h2 : Polynomial.eval₂ M.subtype (f a) (r.map ψ) = 0 := by
    rw [Polynomial.eval₂_map]
    have h3 : M.subtype.comp ψ = f.comp K.subtype := rfl
    rw [h3, ← Polynomial.hom_eval₂]
    exact hfx
  rcases dvd_or_isCoprime _ (r.map ψ) hirr with hd | hc
  · obtain ⟨h, hh⟩ := hd
    obtain ⟨h0, rfl⟩ := Polynomial.map_surjective ψ hψsurj h
    have h4 : r.map ψ = ((Polynomial.X ^ p - Polynomial.C κ) * h0).map ψ := by
      rw [hh, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C]
    rw [Polynomial.map_injective ψ hψinj h4, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    show (a ^ p - a ^ p) * _ = 0
    rw [sub_self, zero_mul]
  · exfalso
    obtain ⟨u, v, huv⟩ := hc
    have h5 := congrArg (Polynomial.eval₂ M.subtype (f a)) huv
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hga, h2, mul_zero,
      mul_zero, add_zero, Polynomial.eval₂_one] at h5
    exact zero_ne_one h5

theorem p421_zorn (p : ℕ) (hp : p.Prime) (S F : Type) [CommRing S] [Field F] [ExpChar S p]
    [ExpChar F p] (f : S →+* F) (i : ℕ) (K : Subring S)
    (hinj : ∀ x ∈ K, f x = 0 → x = 0)
    (hpow : ∀ x ∈ K, ∃ b, b ^ p ^ (i + 1) = x)
    (hsur : ∀ y : F, ∃ x ∈ K, f x = y ^ p ^ (i + 1)) :
    ∃ K' : Subring S, (∀ x ∈ K', f x = 0 → x = 0) ∧ (∀ x ∈ K', ∃ b, b ^ p ^ i = x) ∧
      (∀ y : F, ∃ x ∈ K', f x = y ^ p ^ i) := by
  classical
  let T : Subring S := (iterateFrobenius S p i).range
  have hT : ∀ x, x ∈ T ↔ ∃ b, b ^ p ^ i = x := fun x => Iff.rfl
  let Z : Set (Subring S) := {K' | K ≤ K' ∧ K' ≤ T ∧ ∀ x ∈ K', f x = 0 → x = 0}
  have hKT : K ≤ T := by
    intro x hx
    obtain ⟨b, hb⟩ := hpow x hx
    rw [hT]
    exact ⟨b ^ p, by rw [← pow_mul, ← pow_succ']; exact hb⟩
  have hKZ : K ∈ Z := ⟨le_refl K, hKT, hinj⟩
  have hchain : ∀ c ⊆ Z, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ Z, ∀ z ∈ c, z ≤ ub := by
    intro c hc hch y hy
    refine ⟨sSup c, ⟨?_, ?_, ?_⟩, fun z hz => le_sSup hz⟩
    · exact le_trans (hc hy).1 (le_sSup hy)
    · exact sSup_le (fun z hz => (hc hz).2.1)
    · intro x hx hfx
      obtain ⟨z, hz, hxz⟩ := (Subring.mem_sSup_of_directedOn ⟨y, hy⟩ hch.directedOn).1 hx
      exact (hc hz).2.2 x hxz hfx
  obtain ⟨K', hKK', hmax⟩ := zorn_le_nonempty₀ Z hchain K hKZ
  obtain ⟨hK', hK'T, hK'inj⟩ := hmax.1
  refine ⟨K', hK'inj, fun x hx => (hT x).1 (hK'T hx), ?_⟩
  intro y
  by_contra hcon
  obtain ⟨κ, hκK, hκ⟩ := hsur y
  obtain ⟨b, hb⟩ := hpow κ hκK
  have hap : (b ^ p ^ i) ^ p = κ := by rw [← pow_mul, ← pow_succ]; exact hb
  have hfa : f (b ^ p ^ i) = y ^ p ^ i := by
    apply frobenius_inj F p
    show f (b ^ p ^ i) ^ p = (y ^ p ^ i) ^ p
    rw [← map_pow, hap, hκ, ← pow_mul, ← pow_succ]
  have hinv : ∀ x ∈ K', f x ≠ 0 → ∃ x' ∈ K', f x' = (f x)⁻¹ := by
    intro x hx hx0
    obtain ⟨x1, hx1K, hx1⟩ := hsur (f x)⁻¹
    obtain ⟨m, hm⟩ : ∃ m, p ^ (i + 1) = m + 1 :=
      ⟨p ^ (i + 1) - 1, (Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)).symm⟩
    rw [hm] at hx1
    refine ⟨x ^ m * x1, K'.mul_mem (K'.pow_mem hx _) (hK' hx1K), ?_⟩
    rw [map_mul, map_pow, hx1, inv_pow, pow_succ, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hx0), one_mul]
  have hJ := p421_indep p hp S F f K' hK'inj hinv (b ^ p ^ i) (by rw [hap]; exact hK' hκK)
    (fun x hx hfx => hcon ⟨x, hx, hfx.trans hfa⟩)
  have hK'le : K' ≤ Subring.closure ((K' : Set S) ∪ {b ^ p ^ i}) :=
    fun x hx => Subring.subset_closure (Or.inl hx)
  have hZ : Subring.closure ((K' : Set S) ∪ {b ^ p ^ i}) ∈ Z := by
    refine ⟨le_trans hK' hK'le, ?_, hJ⟩
    rw [Subring.closure_le]
    rintro x (hx | hx)
    · exact hK'T hx
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact (hT _).2 ⟨b, rfl⟩
  have hle := hmax.2 hZ hK'le
  exact hcon ⟨b ^ p ^ i, hle (Subring.subset_closure (Or.inr rfl)), hfa⟩

theorem p421_tower (p : ℕ) (hp : p.Prime) (S F : Type) [CommRing S] [Field F] [ExpChar S p]
    [ExpChar F p] (f : S →+* F) (i : ℕ) : ∀ K : Subring S,
    (∀ x ∈ K, f x = 0 → x = 0) → (∀ x ∈ K, ∃ b, b ^ p ^ i = x) →
    (∀ y : F, ∃ x ∈ K, f x = y ^ p ^ i) → ∃ s : F →+* S, ∀ y, f (s y) = y := by
  induction i with
  | zero =>
    intro K hinj _ hsur
    have hbij : Function.Bijective (f.comp K.subtype) := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro x hx
        exact Subtype.ext (hinj x.1 x.2 hx)
      · intro y
        obtain ⟨x, hx, hxy⟩ := hsur y
        rw [pow_zero, pow_one] at hxy
        exact ⟨⟨x, hx⟩, hxy⟩
    refine ⟨K.subtype.comp (RingEquiv.ofBijective _ hbij).symm.toRingHom, fun y => ?_⟩
    exact (RingEquiv.ofBijective _ hbij).apply_symm_apply y
  | succ i ih =>
    intro K hinj hpow hsur
    obtain ⟨K', h1, h2, h3⟩ := p421_zorn p hp S F f i K hinj hpow hsur
    exact ih K' h1 h2 h3

theorem p421_coeff_charp (p : ℕ) (hp : p.Prime) (S F : Type) [CommRing S] [Field F] [ExpChar S p]
    [ExpChar F p] (f : S →+* F) (hf : Function.Surjective f) (e : ℕ)
    (hker : ∀ x, f x = 0 → x ^ p ^ e = 0) : ∃ s : F →+* S, ∀ y, f (s y) = y := by
  apply p421_tower p hp S F f e (iterateFrobenius S p e).range
  · rintro _ ⟨b, rfl⟩ hfb
    rw [iterateFrobenius_def] at hfb ⊢
    rw [map_pow] at hfb
    exact hker b (eq_zero_of_pow_eq_zero hfb)
  · rintro _ ⟨b, rfl⟩
    exact ⟨b, rfl⟩
  · intro y
    obtain ⟨b, rfl⟩ := hf y
    exact ⟨_, ⟨b, rfl⟩, by rw [iterateFrobenius_def, map_pow]⟩

theorem p421_struct (R L : Type) [CommRing R] [Field L] (f : R →+* L) (s : L →+* R)
    (hs : ∀ y, f (s y) = y) (π : R) (n : ℕ)
    (h1 : ∀ u, f u = 0 → ∃ u', u = π * u') (h2 : π ^ n = 0) (h3 : ∀ m, π ^ m = 0 → n ≤ m) :
    Nonempty (R ≃+* (Polynomial L ⧸ Ideal.span {(Polynomial.X : Polynomial L) ^ n})) := by
  have hfπ : f π = 0 := by
    have h : f π ^ n = 0 := by rw [← map_pow, h2, map_zero]
    exact eq_zero_of_pow_eq_zero h
  let Φ : Polynomial L →+* R := Polynomial.eval₂RingHom s π
  have hΦ : ∀ g, Φ g = Polynomial.eval₂ s π g := fun g => rfl
  have hfΦ : ∀ g, f (Φ g) = g.coeff 0 := by
    intro g
    have hid : f.comp s = RingHom.id L := RingHom.ext hs
    rw [hΦ, Polynomial.hom_eval₂, hfπ, hid, Polynomial.eval₂_id,
      ← Polynomial.coeff_zero_eq_eval_zero]
  have hunit : ∀ v, f v ≠ 0 → IsUnit v := by
    intro v hv
    obtain ⟨ν, hν⟩ := h1 (1 - v * s (f v)⁻¹)
      (by rw [map_sub, map_one, map_mul, hs, mul_inv_cancel₀ hv, sub_self])
    have hnil : IsNilpotent (π * ν) := ⟨n, by rw [mul_pow, h2, zero_mul]⟩
    have hu : IsUnit (v * s (f v)⁻¹) := by
      have h := hnil.isUnit_one_sub
      rw [← hν, sub_sub_cancel] at h
      exact h
    exact isUnit_of_mul_isUnit_left hu
  have hstep : ∀ m, ∀ r, ∃ g u, r = Φ g + π ^ m * u := by
    intro m
    induction m with
    | zero =>
      intro r
      exact ⟨0, r, by rw [map_zero, zero_add, pow_zero, one_mul]⟩
    | succ m ih =>
      intro r
      obtain ⟨g, u, hgu⟩ := ih r
      obtain ⟨u', hu'⟩ := h1 (u - s (f u)) (by rw [map_sub, hs, sub_self])
      refine ⟨g + Polynomial.C (f u) * Polynomial.X ^ m, u', ?_⟩
      rw [map_add, map_mul, map_pow, hΦ (Polynomial.C _), hΦ Polynomial.X, Polynomial.eval₂_C,
        Polynomial.eval₂_X, hgu, pow_succ]
      linear_combination (π ^ m) * hu'
  have hΦsurj : Function.Surjective Φ := by
    intro r
    obtain ⟨g, u, hgu⟩ := hstep n r
    exact ⟨g, by rw [hgu, h2, zero_mul, add_zero]⟩
  have hker : RingHom.ker Φ = Ideal.span {(Polynomial.X : Polynomial L) ^ n} := by
    apply le_antisymm
    · intro g hg
      rw [RingHom.mem_ker] at hg
      rw [Ideal.mem_span_singleton]
      have key : ∀ m, m ≤ n → (Polynomial.X : Polynomial L) ^ m ∣ g := by
        intro m
        induction m with
        | zero =>
          intro _
          rw [pow_zero]
          exact one_dvd g
        | succ m ih =>
          intro hm
          obtain ⟨h, hh⟩ := ih (by omega)
          rw [hh, pow_succ]
          apply mul_dvd_mul_left
          rw [Polynomial.X_dvd_iff]
          by_contra h0
          have hu := hunit (Φ h) (by rw [hfΦ]; exact h0)
          rw [hh, map_mul, map_pow, hΦ Polynomial.X, Polynomial.eval₂_X] at hg
          have h4 := h3 m ((IsUnit.mul_left_eq_zero hu).1 hg)
          omega
      exact key n le_rfl
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_pow,
        hΦ, Polynomial.eval₂_X, h2]
  exact ⟨((Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective hΦsurj)).symm⟩

theorem p421_q1 (k : Type) [Field k] (P : Polynomial k) (n : ℕ)
    (hle : Ideal.span {P ^ n} ≤ Ideal.span {P})
    (u : Polynomial k ⧸ Ideal.span {P ^ n}) (hu : Ideal.Quotient.factor hle u = 0) :
    ∃ u', u = Ideal.Quotient.mk (Ideal.span {P ^ n}) P * u' := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hu
  obtain ⟨g', rfl⟩ := hu
  exact ⟨Ideal.Quotient.mk _ g', map_mul _ _ _⟩

theorem p421_q2 (k : Type) [Field k] (P : Polynomial k) (n : ℕ) :
    Ideal.Quotient.mk (Ideal.span {P ^ n}) P ^ n = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

theorem p421_q3 (k : Type) [Field k] (P : Polynomial k) (n : ℕ) (hP : Irreducible P) (m : ℕ)
    (hm : Ideal.Quotient.mk (Ideal.span {P ^ n}) P ^ m = 0) : n ≤ m := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hm
  exact (pow_dvd_pow_iff hP.ne_zero hP.not_isUnit).1 hm

theorem p421_section (k : Type) [Field k] (P : Polynomial k) (n : ℕ) (hP : Irreducible P)
    (hle : Ideal.span {P ^ n} ≤ Ideal.span {P}) :
    ∃ s : (Polynomial k ⧸ Ideal.span {P}) →+* (Polynomial k ⧸ Ideal.span {P ^ n}),
      ∀ y, Ideal.Quotient.factor hle (s y) = y := by
  have hmax : (Ideal.span {P}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hP
  let : Field (Polynomial k ⧸ Ideal.span {P}) := Ideal.Quotient.field (Ideal.span {P})
  have hf : Function.Surjective (Ideal.Quotient.factor hle) := Ideal.Quotient.factor_surjective hle
  have hnt : Nontrivial (Polynomial k ⧸ Ideal.span {P ^ n}) :=
    nontrivial_of_ne 1 0 (fun h => one_ne_zero (α := Polynomial k ⧸ Ideal.span {P})
      (by rw [← map_one (Ideal.Quotient.factor hle), h, map_zero]))
  obtain ⟨p, hchar⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hp | hp0
  · have : ExpChar k p := ExpChar.prime hp
    have : ExpChar (Polynomial k ⧸ Ideal.span {P ^ n}) p :=
      expChar_of_injective_algebraMap
        (algebraMap k (Polynomial k ⧸ Ideal.span {P ^ n})).injective p
    have : ExpChar (Polynomial k ⧸ Ideal.span {P}) p :=
      expChar_of_injective_algebraMap
        (algebraMap k (Polynomial k ⧸ Ideal.span {P})).injective p
    apply p421_coeff_charp p hp _ _ (Ideal.Quotient.factor hle) hf n
    intro x hx
    obtain ⟨u', rfl⟩ := p421_q1 k P n hle x hx
    rw [mul_pow, pow_eq_zero_of_le (Nat.lt_pow_self hp.one_lt).le (p421_q2 k P n), zero_mul]
  · subst hp0
    have : CharZero k := CharP.charP_to_charZero k
    have : Module.Finite k (Polynomial k ⧸ Ideal.span {P}) :=
      (AdjoinRoot.powerBasis hP.ne_zero).finite
    have : Algebra.FormallyEtale k (Polynomial k ⧸ Ideal.span {P}) :=
      Algebra.FormallyEtale.of_isSeparable k (Polynomial k ⧸ Ideal.span {P})
    have hnil : IsNilpotent (RingHom.ker
        (Ideal.Quotient.factorₐ k hle : (Polynomial k ⧸ Ideal.span {P ^ n}) →+*
          (Polynomial k ⧸ Ideal.span {P}))) := by
      refine ⟨n, ?_⟩
      have h1 : RingHom.ker (Ideal.Quotient.factorₐ k hle :
          (Polynomial k ⧸ Ideal.span {P ^ n}) →+* (Polynomial k ⧸ Ideal.span {P})) ≤
          Ideal.span {Ideal.Quotient.mk (Ideal.span {P ^ n}) P} := by
        intro x hx
        rw [RingHom.mem_ker] at hx
        obtain ⟨u', rfl⟩ := p421_q1 k P n hle x hx
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      have h2 := Ideal.pow_right_mono h1 n
      rw [Ideal.span_singleton_pow, p421_q2 k P n] at h2
      rw [Ideal.zero_eq_bot]
      rw [Ideal.span_singleton_eq_bot.2 rfl] at h2
      exact le_bot_iff.1 h2
    refine ⟨(Algebra.FormallySmooth.liftOfSurjective
      (AlgHom.id k (Polynomial k ⧸ Ideal.span {P})) (Ideal.Quotient.factorₐ k hle) hf
      hnil).toRingHom, fun y => ?_⟩
    exact Algebra.FormallySmooth.liftOfSurjective_apply
      (AlgHom.id k (Polynomial k ⧸ Ideal.span {P})) (Ideal.Quotient.factorₐ k hle) hf hnil y

theorem p421_quot_struct (k : Type) [Field k] (P : Polynomial k) (n : ℕ) (hP : Irreducible P)
    (hn : n ≠ 0) :
    Nonempty ((Polynomial k ⧸ Ideal.span {P ^ n}) ≃+*
      (Polynomial (AdjoinRoot P) ⧸
        Ideal.span {(Polynomial.X : Polynomial (AdjoinRoot P)) ^ n})) := by
  have hle : Ideal.span {P ^ n} ≤ Ideal.span {P} :=
    Ideal.span_singleton_le_span_singleton.2 (dvd_pow_self P hn)
  have hfact : Fact (Irreducible P) := ⟨hP⟩
  obtain ⟨s, hs⟩ := p421_section k P n hP hle
  exact p421_struct (Polynomial k ⧸ Ideal.span {P ^ n}) (AdjoinRoot P)
    (Ideal.Quotient.factor hle) s hs
    (Ideal.Quotient.mk (Ideal.span {P ^ n}) P) n (p421_q1 k P n hle) (p421_q2 k P n)
    (p421_q3 k P n hP)

theorem p421_converse (k : Type) [Field k] (P₁ P₂ : Polynomial k) (n : ℕ) (h1 : Irreducible P₁)
    (h2 : Irreducible P₂)
    (φ : (Polynomial k ⧸ Ideal.span {P₁}) ≃+* (Polynomial k ⧸ Ideal.span {P₂})) :
    Nonempty ((Polynomial k ⧸ Ideal.span {P₁ ^ n}) ≃+* (Polynomial k ⧸ Ideal.span {P₂ ^ n})) := by
  by_cases hn : n = 0
  · subst hn
    rw [pow_zero, pow_zero]
    exact ⟨RingEquiv.refl _⟩
  · obtain ⟨e1⟩ := p421_quot_struct k P₁ n h1 hn
    obtain ⟨e2⟩ := p421_quot_struct k P₂ n h2 hn
    let ψ : AdjoinRoot P₁ ≃+* AdjoinRoot P₂ := φ
    have hX : ((Polynomial.mapEquiv ψ : Polynomial (AdjoinRoot P₁) ≃+* Polynomial (AdjoinRoot P₂)) :
        Polynomial (AdjoinRoot P₁) →+* Polynomial (AdjoinRoot P₂))
        (Polynomial.X : Polynomial (AdjoinRoot P₁)) = Polynomial.X := by
      show Polynomial.map _ Polynomial.X = Polynomial.X
      exact Polynomial.map_X _
    have hIJ : Ideal.span {(Polynomial.X : Polynomial (AdjoinRoot P₂)) ^ n} =
        Ideal.map ((Polynomial.mapEquiv ψ : Polynomial (AdjoinRoot P₁) ≃+*
          Polynomial (AdjoinRoot P₂)) : Polynomial (AdjoinRoot P₁) →+* Polynomial (AdjoinRoot P₂))
          (Ideal.span {(Polynomial.X : Polynomial (AdjoinRoot P₁)) ^ n}) := by
      rw [Ideal.map_span, Set.image_singleton, map_pow, hX]
    exact ⟨e1.trans ((Ideal.quotientEquiv _ _ (Polynomial.mapEquiv ψ) hIJ).trans e2.symm)⟩

theorem p421_ker_nil (k : Type) [Field k] (P : Polynomial k) (n : ℕ) (hP : Irreducible P)
    (hle : Ideal.span {P ^ n} ≤ Ideal.span {P}) (u : Polynomial k ⧸ Ideal.span {P ^ n}) :
    Ideal.Quotient.factor hle u = 0 ↔ IsNilpotent u := by
  have hmax : (Ideal.span {P}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hP
  constructor
  · intro hu
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hu
    refine ⟨n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact pow_dvd_pow_of_dvd hu n
  · intro hu
    exact (hu.map (Ideal.Quotient.factor hle)).eq_zero

theorem p421_forward (k : Type) [Field k] (P₁ P₂ : Polynomial k) (n : ℕ) (h1 : Irreducible P₁)
    (h2 : Irreducible P₂) (hn : n ≠ 0)
    (e : (Polynomial k ⧸ Ideal.span {P₁ ^ n}) ≃+* (Polynomial k ⧸ Ideal.span {P₂ ^ n})) :
    Nonempty ((Polynomial k ⧸ Ideal.span {P₁}) ≃+* (Polynomial k ⧸ Ideal.span {P₂})) := by
  have hle1 : Ideal.span {P₁ ^ n} ≤ Ideal.span {P₁} :=
    Ideal.span_singleton_le_span_singleton.2 (dvd_pow_self P₁ hn)
  have hle2 : Ideal.span {P₂ ^ n} ≤ Ideal.span {P₂} :=
    Ideal.span_singleton_le_span_singleton.2 (dvd_pow_self P₂ hn)
  have hf1 : Function.Surjective (Ideal.Quotient.factor hle1) :=
    Ideal.Quotient.factor_surjective hle1
  have hg : Function.Surjective ((Ideal.Quotient.factor hle2).comp e.toRingHom) :=
    (Ideal.Quotient.factor_surjective hle2).comp e.surjective
  have hker : RingHom.ker (Ideal.Quotient.factor hle1) =
      RingHom.ker ((Ideal.Quotient.factor hle2).comp e.toRingHom) := by
    ext u
    rw [RingHom.mem_ker, RingHom.mem_ker, p421_ker_nil k P₁ n h1 hle1]
    show IsNilpotent u ↔ Ideal.Quotient.factor hle2 (e u) = 0
    rw [p421_ker_nil k P₂ n h2 hle2]
    constructor
    · intro hu
      exact hu.map e
    · intro hu
      have h := hu.map e.symm
      rw [RingEquiv.symm_apply_apply] at h
      exact h
  exact ⟨(RingHom.quotientKerEquivOfSurjective hf1).symm.trans
    ((Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hg))⟩

end Mo506274Corrected

open OMA.S_mo_506274 Mo506274Corrected Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_506274.main := by
  constructor
  · intro k _ P₁ P₂ n h1 h2 hn he
    obtain ⟨e⟩ := he
    exact p421_forward k P₁ P₂ n h1 h2 (by omega) e
  · intro k _ P₁ P₂ n h1 h2 hφ
    obtain ⟨φ⟩ := hφ
    exact p421_converse k P₁ P₂ n h1 h2 φ
