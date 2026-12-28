import OMAStatements.S_mo_463508

import Mathlib

/-!
# mo-463508: the dual of a finite module over a finite principal ideal ring is isomorphic to it

In a finite principal ideal ring |(c)|·|ann(c)| = |R|, so ann(ann I) = I and R satisfies Baer's criterion. The dual of R/I is
ann(I) ≅ R/I. Induction on |M|: if an idempotent splits M into two non-zero parts, use both; otherwise the annihilators of
elements are comparable, an element x with the least annihilator generates a copy of R/I, the embedding Rx → R extends
to M by injectivity and gives a retraction, so Rx is a direct summand. Equal lengths follow from the isomorphism.
-/

namespace Mo463508Corrected
open OMA.S_mo_463508

-- MODULE 1: in a finite commutative ring some positive power of every element is idempotent
theorem p534_idem (R : Type) [CommRing R] [Finite R] (c : R) : ∃ n : ℕ, 0 < n ∧ c ^ n * c ^ n = c ^ n := by
  have hni : ¬ Function.Injective (fun i : ℕ => c ^ (i + 1)) := not_injective_infinite_finite _
  have key : ∃ a p : ℕ, 0 < a ∧ 0 < p ∧ c ^ (a + p) = c ^ a := by
    by_contra hcon
    apply hni
    intro i j hij
    by_contra hne
    have hij' : c ^ (i + 1) = c ^ (j + 1) := hij
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · refine hcon ⟨i + 1, j - i, Nat.succ_pos i, Nat.sub_pos_of_lt h, ?_⟩
      rw [show i + 1 + (j - i) = j + 1 by omega]
      exact hij'.symm
    · refine hcon ⟨j + 1, i - j, Nat.succ_pos j, Nat.sub_pos_of_lt h, ?_⟩
      rw [show j + 1 + (i - j) = i + 1 by omega]
      exact hij'
  obtain ⟨a, p, ha, hp, hap⟩ := key
  have h1 : ∀ k : ℕ, c ^ (a + k * p) = c ^ a := by
    intro k
    induction k with
    | zero => rw [Nat.zero_mul, Nat.add_zero]
    | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, pow_add, ih, ← pow_add, hap]
  have h2 : ∀ b k : ℕ, c ^ (a + b + k * p) = c ^ (a + b) := by
    intro b k
    rw [show a + b + k * p = (a + k * p) + b by omega, pow_add, h1, ← pow_add]
  refine ⟨a * p, Nat.mul_pos ha hp, ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, a * p = a + b := ⟨a * p - a, by have := Nat.le_mul_of_pos_right a hp; omega⟩
  rw [← pow_add]
  calc c ^ (a * p + a * p) = c ^ (a + b + a * p) := by rw [← hb]
    _ = c ^ (a + b) := h2 b a
    _ = c ^ (a * p) := by rw [hb]

-- MODULE 2: counting and the double annihilator in a finite principal ideal ring
theorem p534_seteq (R : Type) [CommRing R] [Finite R] (I J : Ideal R) (h : I ≤ J)
    (hc : Nat.card J ≤ Nat.card I) : I = J :=
  SetLike.coe_injective (Set.eq_of_subset_of_ncard_le (s := (I : Set R)) (t := (J : Set R)) h hc (Set.toFinite _))

theorem p534_card (R : Type) [CommRing R] [Finite R] (c : R) :
    Nat.card (Ideal.span {c}) * Nat.card (Submodule.annihilator (Ideal.span {c})) = Nat.card R := by
  have hk : LinearMap.ker (LinearMap.toSpanSingleton R R c) = Submodule.annihilator (Ideal.span {c}) := by
    ext r
    refine Iff.trans ?_ (Submodule.mem_annihilator_span_singleton c r).symm
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
  have hr : LinearMap.range (LinearMap.toSpanSingleton R R c) = Ideal.span {c} :=
    LinearMap.range_toSpanSingleton c
  have h1 := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker (LinearMap.toSpanSingleton R R c))
  have h2 := Nat.card_congr (LinearMap.toSpanSingleton R R c).quotKerEquivRange.toEquiv
  rw [← hk, ← hr, h1, h2, mul_comm]

theorem p534_dann (R : Type) [CommRing R] [Finite R] [IsPrincipalIdealRing R] (I : Ideal R) :
    Submodule.annihilator (Submodule.annihilator I) = I := by
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
  obtain ⟨b, hb⟩ := (IsPrincipalIdealRing.principal (Submodule.annihilator I)).principal
  have ha' : I = Ideal.span {a} := ha
  have hb' : Submodule.annihilator I = Ideal.span {b} := hb
  have c1 := p534_card R a
  rw [← ha'] at c1
  have c2 := p534_card R b
  rw [← hb'] at c2
  have hle : I ≤ Submodule.annihilator (Submodule.annihilator I) := by
    intro i hi
    rw [Submodule.mem_annihilator]
    intro n hn
    rw [Submodule.mem_annihilator] at hn
    rw [smul_eq_mul, mul_comm]
    exact hn i hi
  have hpos : 0 < Nat.card (Submodule.annihilator I) := Nat.card_pos
  have hc : Nat.card (Submodule.annihilator (Submodule.annihilator I)) = Nat.card I :=
    Nat.eq_of_mul_eq_mul_left hpos (by rw [c2, mul_comm, c1])
  exact (p534_seteq R I _ hle hc.le).symm

-- MODULE 3: a finite principal ideal ring satisfies Baer's criterion as a module over itself
theorem p534_baer (R : Type) [CommRing R] [Finite R] [IsPrincipalIdealRing R] : Module.Baer R R := by
  intro I g
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
  have haI : a ∈ I := by
    rw [ha]
    exact Submodule.mem_span_singleton_self a
  have hr : g ⟨a, haI⟩ ∈ Submodule.annihilator (Submodule.annihilator I) := by
    rw [Submodule.mem_annihilator]
    intro t ht
    rw [Submodule.mem_annihilator] at ht
    have h0 : t • (⟨a, haI⟩ : I) = 0 := Subtype.ext (ht a haI)
    rw [smul_eq_mul, mul_comm, ← smul_eq_mul, ← LinearMap.map_smul, h0, map_zero]
  have hr' : g ⟨a, haI⟩ ∈ Ideal.span {a} := by
    have h := hr
    rw [p534_dann R I] at h
    exact ha.le h
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 hr'
  refine ⟨LinearMap.toSpanSingleton R R s, ?_⟩
  intro y hy
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (ha.le hy)
  have e : (⟨y, hy⟩ : I) = t • ⟨a, haI⟩ := Subtype.ext ht.symm
  rw [e, LinearMap.map_smul, ← hs, LinearMap.toSpanSingleton_apply, smul_eq_mul, smul_eq_mul, ← ht]
  ring

-- MODULE 4: the dual of R/I is the annihilator of I, and over a finite principal ideal ring that is R/I again
theorem p534_dualq (R : Type) [CommRing R] (I : Ideal R) :
    Nonempty ((R ⧸ I →ₗ[R] R) ≃ₗ[R] Submodule.annihilator I) := by
  have hmk : ∀ r : R, (Submodule.Quotient.mk r : R ⧸ I) = r • Submodule.Quotient.mk 1 := by
    intro r
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  have hmem : ∀ f : R ⧸ I →ₗ[R] R, f (Submodule.Quotient.mk 1) ∈ Submodule.annihilator I := by
    intro f
    rw [Submodule.mem_annihilator]
    intro i hi
    rw [smul_eq_mul, mul_comm, ← smul_eq_mul, ← LinearMap.map_smul, ← hmk, (Submodule.Quotient.mk_eq_zero I).2 hi, map_zero]
  refine ⟨LinearEquiv.ofBijective
    { toFun := fun f => ⟨f (Submodule.Quotient.mk 1), hmem f⟩
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl } ⟨?_, ?_⟩⟩
  · intro f g hfg
    have h1 : f (Submodule.Quotient.mk 1) = g (Submodule.Quotient.mk 1) := congrArg Subtype.val hfg
    apply LinearMap.ext
    intro q
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I q
    rw [hmk, LinearMap.map_smul, LinearMap.map_smul, h1]
  · intro rr
    obtain ⟨r, hr⟩ := rr
    have hle : I ≤ LinearMap.ker (LinearMap.toSpanSingleton R R r) := by
      intro i hi
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
      exact (Submodule.mem_annihilator.1 hr) i hi
    refine ⟨Submodule.liftQ I (LinearMap.toSpanSingleton R R r) hle, Subtype.ext ?_⟩
    show Submodule.liftQ I (LinearMap.toSpanSingleton R R r) hle (Submodule.Quotient.mk 1) = r
    rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

theorem p534_annq (R : Type) [CommRing R] [Finite R] [IsPrincipalIdealRing R] (I : Ideal R) :
    Nonempty (Submodule.annihilator I ≃ₗ[R] (R ⧸ I)) := by
  obtain ⟨b, hb⟩ := (IsPrincipalIdealRing.principal (Submodule.annihilator I)).principal
  have hr : LinearMap.range (LinearMap.toSpanSingleton R R b) = Submodule.annihilator I := by
    rw [hb]
    exact LinearMap.range_toSpanSingleton b
  have hk : LinearMap.ker (LinearMap.toSpanSingleton R R b) = I := by
    have h := p534_dann R I
    rw [hb] at h
    rw [← h]
    ext r
    refine Iff.trans ?_ (Submodule.mem_annihilator_span_singleton b r).symm
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
  exact ⟨((LinearEquiv.ofEq _ _ hr).symm.trans
    (LinearMap.toSpanSingleton R R b).quotKerEquivRange.symm).trans (Submodule.quotEquivOfEq _ _ hk)⟩

-- MODULE 5: self-duality passes to a direct sum; a complement of a nonzero summand is smaller
theorem p534_prod (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] (P Q : Submodule R M)
    (h : IsCompl P Q) (hP : Nonempty ((P →ₗ[R] R) ≃ₗ[R] P)) (hQ : Nonempty ((Q →ₗ[R] R) ≃ₗ[R] Q)) :
    Nonempty ((M →ₗ[R] R) ≃ₗ[R] M) := by
  obtain ⟨eP⟩ := hP
  obtain ⟨eQ⟩ := hQ
  have e0 : (P × Q) ≃ₗ[R] M := Submodule.prodEquivOfIsCompl P Q h
  have e1 : (M →ₗ[R] R) ≃ₗ[R] ((P × Q) →ₗ[R] R) := LinearEquiv.dualMap e0
  have e2 : ((P →ₗ[R] R) × (Q →ₗ[R] R)) ≃ₗ[R] ((P × Q) →ₗ[R] R) := LinearMap.coprodEquiv R
  exact ⟨(e1.trans e2.symm).trans ((LinearEquiv.prodCongr eP eQ).trans e0)⟩

theorem p534_cardlt (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] [Finite M]
    (P Q : Submodule R M) (h : IsCompl P Q) (hP : P ≠ ⊥) : Nat.card Q < Nat.card M := by
  have hc : Nat.card M = Nat.card P * Nat.card Q := by
    rw [← Nat.card_prod]
    exact (Nat.card_congr (Submodule.prodEquivOfIsCompl P Q h).toEquiv).symm
  have hnt : Nontrivial P := (Submodule.nontrivial_iff_ne_bot).2 hP
  have h1 : 1 < Nat.card P := Finite.one_lt_card
  have h2 : 0 < Nat.card Q := Nat.card_pos
  rw [hc]
  nlinarith

-- MODULE 6: if every idempotent acts on M as 0 or 1, the annihilators of elements form a chain with a least member
theorem p534_chain (R : Type) [CommRing R] [Finite R] [IsPrincipalIdealRing R] (M : Type) [AddCommGroup M] [Module R M]
    (hB : ∀ e : R, e * e = e → (∀ m : M, e • m = 0) ∨ (∀ m : M, e • m = m)) (x y : M) :
    Ideal.torsionOf R M x ≤ Ideal.torsionOf R M y ∨ Ideal.torsionOf R M y ≤ Ideal.torsionOf R M x := by
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (Ideal.torsionOf R M x)).principal
  obtain ⟨b, hb⟩ := (IsPrincipalIdealRing.principal (Ideal.torsionOf R M y)).principal
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (Ideal.span {a, b})).principal
  have ha' : Ideal.torsionOf R M x = Ideal.span {a} := ha
  have hb' : Ideal.torsionOf R M y = Ideal.span {b} := hb
  have hd' : Ideal.span {a, b} = Ideal.span {d} := hd
  have hax : a • x = 0 := (Ideal.mem_torsionOf_iff x a).1 (by rw [ha']; exact Ideal.mem_span_singleton_self a)
  have hby : b • y = 0 := (Ideal.mem_torsionOf_iff y b).1 (by rw [hb']; exact Ideal.mem_span_singleton_self b)
  have hxy : a • y = 0 → Ideal.torsionOf R M x ≤ Ideal.torsionOf R M y := by
    intro h r hr
    rw [ha'] at hr
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hr
    rw [Ideal.mem_torsionOf_iff, ← ht, mul_smul, h, smul_zero]
  have hyx : b • x = 0 → Ideal.torsionOf R M y ≤ Ideal.torsionOf R M x := by
    intro h r hr
    rw [hb'] at hr
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hr
    rw [Ideal.mem_torsionOf_iff, ← ht, mul_smul, h, smul_zero]
  have hda : a ∈ Ideal.span {d} := by
    rw [← hd']
    exact Ideal.subset_span (Set.mem_insert a _)
  have hdb : b ∈ Ideal.span {d} := by
    rw [← hd']
    exact Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_singleton b))
  have hdd : d ∈ Ideal.span {a, b} := by
    rw [hd']
    exact Ideal.mem_span_singleton_self d
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 hda
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.1 hdb
  obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.1 hdd
  obtain ⟨n, hn, hun⟩ := p534_idem R u
  obtain ⟨k, hk, hvk⟩ := p534_idem R v
  rcases hB _ hun with hu0 | hu1
  · rcases hB _ hvk with hv0 | hv1
    · left
      apply hxy
      have hrad : s * u + t * v ∈ (Module.annihilator R M).radical :=
        Ideal.add_mem _ (Ideal.mul_mem_left _ s (Ideal.mem_radical_iff.2 ⟨n, Module.mem_annihilator.2 hu0⟩))
          (Ideal.mul_mem_left _ t (Ideal.mem_radical_iff.2 ⟨k, Module.mem_annihilator.2 hv0⟩))
      obtain ⟨j, hj⟩ := Ideal.mem_radical_iff.1 hrad
      have hdw : d * (s * u + t * v) = d := by linear_combination hst + s * hu + t * hv
      have hdj : ∀ i : ℕ, d * (s * u + t * v) ^ i = d := by
        intro i
        induction i with
        | zero => rw [pow_zero, mul_one]
        | succ i ih => rw [pow_succ, ← mul_assoc, ih, hdw]
      have hdM : ∀ m : M, d • m = 0 := by
        intro m
        rw [← hdj j, mul_smul, Module.mem_annihilator.1 hj m, smul_zero]
      rw [← hu, mul_smul, hdM, smul_zero]
    · left
      apply hxy
      obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, by omega⟩
      have e : d * v ^ (k' + 1) = v ^ k' * b := by linear_combination (v ^ k') * hv
      have hdy : d • y = 0 := by
        rw [← hv1 y, ← mul_smul, e, mul_smul, hby, smul_zero]
      rw [← hu, mul_smul, hdy, smul_zero]
  · right
    apply hyx
    obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = n' + 1 := ⟨n - 1, by omega⟩
    have e : d * u ^ (n' + 1) = u ^ n' * a := by linear_combination (u ^ n') * hu
    have hdx : d • x = 0 := by
      rw [← hu1 x, ← mul_smul, e, mul_smul, hax, smul_zero]
    rw [← hv, mul_smul, hdx, smul_zero]

theorem p534_least (R : Type) [CommRing R] [Finite R] [IsPrincipalIdealRing R] (M : Type) [AddCommGroup M] [Module R M]
    [Finite M] (hB : ∀ e : R, e * e = e → (∀ m : M, e • m = 0) ∨ (∀ m : M, e • m = m)) :
    ∃ x : M, ∀ y : M, Ideal.torsionOf R M x ≤ Ideal.torsionOf R M y := by
  obtain ⟨x, hx⟩ := Finite.exists_min (fun z : M => Nat.card (Ideal.torsionOf R M z))
  refine ⟨x, fun y => ?_⟩
  rcases p534_chain R M hB x y with h | h
  · exact h
  · have h3 : Nat.card (Ideal.torsionOf R M x) ≤ Nat.card (Ideal.torsionOf R M y) := hx y
    exact (p534_seteq R _ _ h h3).ge

-- MODULE 7: an element with least annihilator spans a direct summand, and that summand is self-dual
theorem p534_split (R : Type) [CommRing R] [Finite R] [IsPrincipalIdealRing R] (M : Type) [AddCommGroup M] [Module R M]
    (x : M) (hx : ∀ y : M, Ideal.torsionOf R M x ≤ Ideal.torsionOf R M y) :
    (∃ N : Submodule R M, IsCompl (Submodule.span R {x}) N) ∧
      Nonempty ((Submodule.span R {x} →ₗ[R] R) ≃ₗ[R] Submodule.span R {x}) := by
  obtain ⟨e1⟩ := p534_annq R (Ideal.torsionOf R M x)
  obtain ⟨e2⟩ := p534_dualq R (Ideal.torsionOf R M x)
  have e3 : (R ⧸ Ideal.torsionOf R M x) ≃ₗ[R] Submodule.span R {x} := Ideal.quotTorsionOfEquivSpanSingleton R M x
  have κ : Submodule.span R {x} ≃ₗ[R] Submodule.annihilator (Ideal.torsionOf R M x) := e3.symm.trans e1.symm
  constructor
  · obtain ⟨φ, hφ⟩ := (p534_baer R).extension_property (Submodule.span R {x}).subtype
      (Submodule.injective_subtype _)
      ((Submodule.annihilator (Ideal.torsionOf R M x)).subtype.comp κ.toLinearMap)
    have hmem : ∀ m : M, φ m ∈ Submodule.annihilator (Ideal.torsionOf R M x) := by
      intro m
      rw [Submodule.mem_annihilator]
      intro i hi
      have h0 : i • m = 0 := (Ideal.mem_torsionOf_iff m i).1 (hx m hi)
      rw [smul_eq_mul, mul_comm, ← smul_eq_mul, ← LinearMap.map_smul, h0, map_zero]
    obtain ⟨ρ, hρ⟩ : ∃ ρ : M →ₗ[R] Submodule.span R {x}, ∀ c : Submodule.span R {x}, ρ c = c := by
      refine ⟨κ.symm.toLinearMap.comp (LinearMap.codRestrict _ φ hmem), fun c => ?_⟩
      have h1 : LinearMap.codRestrict _ φ hmem (c : M) = κ c := Subtype.ext (LinearMap.congr_fun hφ c)
      show κ.symm (LinearMap.codRestrict _ φ hmem (c : M)) = c
      rw [h1, LinearEquiv.symm_apply_apply]
    exact ⟨LinearMap.ker ρ, LinearMap.isCompl_of_proj hρ⟩
  · exact ⟨(LinearEquiv.dualMap e3).trans (e2.trans (e1.trans e3))⟩

-- MODULE 8: induction on the cardinality of M
theorem p534_ind (R : Type) [CommRing R] [Finite R] [IsPrincipalIdealRing R] :
    ∀ n : ℕ, ∀ (M : Type) [AddCommGroup M] [Module R M] [Finite M],
      Nat.card M ≤ n → Nonempty ((M →ₗ[R] R) ≃ₗ[R] M) := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _ h
    have hpos : 0 < Nat.card M := Nat.card_pos
    omega
  | succ n ih =>
    intro M _ _ _ hM
    by_cases hsub : Subsingleton M
    · have hsd : Subsingleton (M →ₗ[R] R) :=
        ⟨fun f g => LinearMap.ext fun m => by rw [Subsingleton.elim m 0, map_zero, map_zero]⟩
      exact ⟨LinearEquiv.ofSubsingleton (M →ₗ[R] R) M⟩
    · have hnt : Nontrivial M := not_subsingleton_iff_nontrivial.1 hsub
      by_cases hA : ∃ e : R, e * e = e ∧ (∃ m : M, e • m ≠ 0) ∧ (∃ m : M, e • m ≠ m)
      · obtain ⟨e, he, ⟨m1, hm1⟩, ⟨m2, hm2⟩⟩ := hA
        obtain ⟨P, hPm⟩ : ∃ P : Submodule R M, ∀ m : M, m ∈ P ↔ e • m = 0 :=
          ⟨LinearMap.ker (e • (LinearMap.id : M →ₗ[R] M)), fun m => Iff.rfl⟩
        obtain ⟨Q, hQm⟩ : ∃ Q : Submodule R M, ∀ m : M, m ∈ Q ↔ (1 - e) • m = 0 :=
          ⟨LinearMap.ker ((1 - e) • (LinearMap.id : M →ₗ[R] M)), fun m => Iff.rfl⟩
        have he1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
        have he2 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
        have hc : IsCompl P Q := by
          constructor
          · rw [Submodule.disjoint_def]
            intro m hp hq
            rw [hPm] at hp
            rw [hQm, sub_smul, one_smul, hp, sub_zero] at hq
            exact hq
          · rw [codisjoint_iff_le_sup]
            intro m _
            rw [Submodule.mem_sup]
            refine ⟨(1 - e) • m, ?_, e • m, ?_, ?_⟩
            · rw [hPm, ← mul_smul, he1, zero_smul]
            · rw [hQm, ← mul_smul, he2, zero_smul]
            · rw [sub_smul, one_smul, sub_add_cancel]
        have hPne : P ≠ ⊥ := by
          intro hbot
          have hmem : (1 - e) • m2 ∈ P := by rw [hPm, ← mul_smul, he1, zero_smul]
          rw [hbot, Submodule.mem_bot, sub_smul, one_smul, sub_eq_zero] at hmem
          exact hm2 hmem.symm
        have hQne : Q ≠ ⊥ := by
          intro hbot
          have hmem : e • m1 ∈ Q := by rw [hQm, ← mul_smul, he2, zero_smul]
          rw [hbot, Submodule.mem_bot] at hmem
          exact hm1 hmem
        have hcQ := p534_cardlt R M P Q hc hPne
        have hcP := p534_cardlt R M Q P hc.symm hQne
        exact p534_prod R M P Q hc (ih P (by omega)) (ih Q (by omega))
      · have hB : ∀ e : R, e * e = e → (∀ m : M, e • m = 0) ∨ (∀ m : M, e • m = m) := by
          intro e he
          by_contra hcon
          rw [not_or] at hcon
          exact hA ⟨e, he, not_forall.1 hcon.1, not_forall.1 hcon.2⟩
        obtain ⟨x, hx⟩ := p534_least R M hB
        obtain ⟨⟨N, hN⟩, hC⟩ := p534_split R M x hx
        have hx0 : x ≠ 0 := by
          intro h0
          obtain ⟨y, hy⟩ := exists_ne (0 : M)
          have h1 : (1 : R) ∈ Ideal.torsionOf R M y := hx y (by rw [h0, Ideal.torsionOf_zero]; exact Submodule.mem_top)
          rw [Ideal.mem_torsionOf_iff, one_smul] at h1
          exact hy h1
        have hCne : Submodule.span R {x} ≠ ⊥ := by
          rw [Ne, Submodule.span_singleton_eq_bot]
          exact hx0
        have hcN := p534_cardlt R M (Submodule.span R {x}) N hN hCne
        exact p534_prod R M (Submodule.span R {x}) N hN hC (ih N (by omega))

end Mo463508Corrected

open OMA.S_mo_463508 Mo463508Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_463508.main := by
  have h2 : ∀ (R : Type) [CommRing R] [Finite R] [IsPrincipalIdealRing R]
      (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
      Nonempty ((M →ₗ[R] R) ≃ₗ[R] M) := by
    intro R _ _ _ M _ _ _
    have hf : Finite M := Module.finite_of_finite R
    exact p534_ind R (Nat.card M) M le_rfl
  refine ⟨?_, h2⟩
  intro R _ _ _ M _ _ _
  obtain ⟨e⟩ := h2 R M
  exact LinearEquiv.length_eq e
