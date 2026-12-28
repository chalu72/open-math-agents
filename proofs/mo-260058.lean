import OMAStatements.S_mo_260058

import Mathlib

/-!
# mo-260058: the set uᵀBᵏv = 0 (k < n) has codimension n

Lower bound: sending v to 0 maps the coordinate ring onto a polynomial ring in n² + n variables. Upper bound: modulo the
n² + n linear forms B_ab (a ≠ b), B_aa − u_a, v_a − u_a the equations become the power sums p_2, …, p_(n+1) of the u_a, which in
characteristic 0 vanish together only at 0; so every variable is nilpotent modulo the ideal and the forms, and since the ideal
is homogeneous the coordinate ring is a finite module over the polynomial ring in the linear forms (induction on the degree).
An integral ring map does not raise the Krull dimension.
-/

namespace Mo260058Corrected
open OMA.S_mo_260058

theorem p518_dim_le_of_integral {P A : Type*} [CommRing P] [CommRing A] (φ : P →+* A)
    (h : φ.IsIntegral) : ringKrullDim A ≤ ringKrullDim P := by
  let _ : Algebra P A := φ.toAlgebra
  have _ : Algebra.IsIntegral P A := ⟨h⟩
  refine Order.krullDim_le_of_strictMono
    (fun p : PrimeSpectrum A =>
      (⟨p.asIdeal.comap (algebraMap P A), inferInstance⟩ : PrimeSpectrum P)) ?_
  intro p q hpq
  exact Ideal.IsIntegral.comap_lt_comap (R := P) hpq

theorem p518_dim_mv (K : Type*) [Field K] (τ : Type*) [Finite τ] :
    ringKrullDim (MvPolynomial τ K) = (Nat.card τ : WithBot ℕ∞) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

theorem p518_psum {D : Type*} [CommRing D] [IsDomain D] [CharZero D] (n : ℕ) (x : Fin n → D)
    (h : ∀ k : Fin n, ∑ i, x i ^ ((k : ℕ) + 2) = 0) : ∀ i, x i = 0 := by
  classical
  let T : Finset D := Finset.image x Finset.univ
  have hcard : T.card ≤ n :=
    le_trans Finset.card_image_le (le_of_eq (by rw [Finset.card_univ, Fintype.card_fin]))
  let e : T ≃ Fin T.card := T.equivFin
  let f : Fin T.card → D := fun j => ((e.symm j : T) : D)
  have hf : Function.Injective f := fun a b hab => e.symm.injective (Subtype.ext hab)
  let g : D → ℕ := fun t => (Finset.filter (fun i => x i = t) Finset.univ).card
  let v : Fin T.card → D := fun j => (g (f j) : D) * f j ^ 2
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro k
    have hk := h ⟨k, lt_of_lt_of_le k.isLt hcard⟩
    have h1 : ∑ j : Fin T.card, v j * f j ^ (k : ℕ)
        = ∑ t : T, ((g (t : D) : D) * (t : D) ^ 2) * (t : D) ^ (k : ℕ) :=
      Equiv.sum_comp e.symm (fun t : T => ((g (t : D) : D) * (t : D) ^ 2) * (t : D) ^ (k : ℕ))
    have h2 : ∑ t : T, ((g (t : D) : D) * (t : D) ^ 2) * (t : D) ^ (k : ℕ)
        = ∑ t ∈ T, ((g t : D) * t ^ 2) * t ^ (k : ℕ) :=
      Finset.sum_coe_sort T (fun t => ((g t : D) * t ^ 2) * t ^ (k : ℕ))
    have h3 : ∑ i : Fin n, x i ^ ((k : ℕ) + 2) = ∑ t ∈ T, g t • t ^ ((k : ℕ) + 2) :=
      Finset.sum_comp (fun t : D => t ^ ((k : ℕ) + 2)) x
    rw [h1, h2]
    rw [h3] at hk
    rw [← hk]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [nsmul_eq_mul]
    ring
  intro i
  have hi : x i ∈ T := Finset.mem_image_of_mem x (Finset.mem_univ i)
  have hfj : f (e ⟨x i, hi⟩) = x i := by
    show ((e.symm (e ⟨x i, hi⟩) : T) : D) = x i
    rw [Equiv.symm_apply_apply]
  have hvj : (g (f (e ⟨x i, hi⟩)) : D) * f (e ⟨x i, hi⟩) ^ 2 = 0 := congrFun hv (e ⟨x i, hi⟩)
  rw [hfj] at hvj
  have hg : (g (x i) : D) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
  rcases mul_eq_zero.mp hvj with h0 | h0
  · exact absurd h0 hg
  · exact pow_eq_zero_iff (two_ne_zero) |>.mp h0

theorem p518_pow_hom (K : Type) [Field K] (n k : ℕ) (i j : Fin n) :
    (((Matrix.of fun a b : Fin n =>
      (MvPolynomial.X (Sum.inl (a, b)) : MvPolynomial (Coord n) K)) ^ k) i j).IsHomogeneous k := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact MvPolynomial.isHomogeneous_one _ _
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact MvPolynomial.IsHomogeneous.sum _ _ _
      (fun c _ => (ih i c).mul (MvPolynomial.isHomogeneous_X K _))

theorem p518_eqn_hom (K : Type) [Field K] (n k : ℕ) : (eqn K n k).IsHomogeneous (k + 2) := by
  unfold eqn
  refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => ?_)
  have h1 : (∑ j : Fin n,
      ((Matrix.of fun a b : Fin n =>
          (MvPolynomial.X (Sum.inl (a, b)) : MvPolynomial (Coord n) K)) ^ k) i j *
        MvPolynomial.X (Sum.inr (Sum.inr j))).IsHomogeneous (k + 1) :=
    MvPolynomial.IsHomogeneous.sum _ _ _
      (fun j _ => (p518_pow_hom K n k i j).mul (MvPolynomial.isHomogeneous_X K _))
  have h2 := (MvPolynomial.isHomogeneous_X K (Sum.inr (Sum.inl i) : Coord n)).mul h1
  rwa [show 1 + (k + 1) = k + 2 by omega] at h2

theorem p518_idealF_comp (K : Type) [Field K] (n : ℕ) (p : MvPolynomial (Coord n) K)
    (hp : p ∈ idealF K n) (e : ℕ) : MvPolynomial.homogeneousComponent e p ∈ idealF K n := by
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Coord n) K) := MvPolynomial.gradedAlgebra
  refine MvPolynomial.homogeneousComponent_mem_of_mem (Ideal.homogeneous_span _ _ ?_) hp e
  rintro _ ⟨k, rfl⟩
  exact ⟨(k : ℕ) + 2, p518_eqn_hom K n k⟩

theorem p518_eqn_map (K : Type) [Field K] (n k : ℕ) {S : Type*} [CommRing S]
    (f : MvPolynomial (Coord n) K →+* S) :
    f (eqn K n k) = ∑ i : Fin n, f (MvPolynomial.X (Sum.inr (Sum.inl i))) *
      (∑ j : Fin n, ((Matrix.of fun a b : Fin n => f (MvPolynomial.X (Sum.inl (a, b)))) ^ k) i j *
        f (MvPolynomial.X (Sum.inr (Sum.inr j)))) := by
  have hM : ∀ i j : Fin n, f (((Matrix.of fun a b : Fin n =>
      (MvPolynomial.X (Sum.inl (a, b)) : MvPolynomial (Coord n) K)) ^ k) i j)
      = ((Matrix.of fun a b : Fin n => f (MvPolynomial.X (Sum.inl (a, b)))) ^ k) i j := by
    intro i j
    have h := map_pow f.mapMatrix (Matrix.of fun a b : Fin n =>
      (MvPolynomial.X (Sum.inl (a, b)) : MvPolynomial (Coord n) K)) k
    exact congrFun (congrFun h i) j
  unfold eqn
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_mul, hM]

noncomputable def p518_l (K : Type) [Field K] (n : ℕ) :
    (Fin n × Fin n) ⊕ Fin n → MvPolynomial (Coord n) K
  | Sum.inl p => if p.1 = p.2 then
      MvPolynomial.X (Sum.inl (p.1, p.1)) - MvPolynomial.X (Sum.inr (Sum.inl p.1))
    else MvPolynomial.X (Sum.inl p)
  | Sum.inr a => MvPolynomial.X (Sum.inr (Sum.inr a)) - MvPolynomial.X (Sum.inr (Sum.inl a))

theorem p518_l_hom (K : Type) [Field K] (n : ℕ) (t : (Fin n × Fin n) ⊕ Fin n) :
    (p518_l K n t).IsHomogeneous 1 := by
  rcases t with p | a
  · show (if p.1 = p.2 then
      MvPolynomial.X (Sum.inl (p.1, p.1)) - MvPolynomial.X (Sum.inr (Sum.inl p.1))
      else (MvPolynomial.X (Sum.inl p) : MvPolynomial (Coord n) K)).IsHomogeneous 1
    split_ifs
    · exact (MvPolynomial.isHomogeneous_X K _).sub (MvPolynomial.isHomogeneous_X K _)
    · exact MvPolynomial.isHomogeneous_X K _
  · exact (MvPolynomial.isHomogeneous_X K _).sub (MvPolynomial.isHomogeneous_X K _)

theorem p518_prime (K : Type) [Field K] [CharZero K] (n : ℕ)
    (Q : Ideal (MvPolynomial (Coord n) K)) [Q.IsPrime] (hI : idealF K n ≤ Q)
    (hL : Ideal.span (Set.range (p518_l K n)) ≤ Q) (c : Coord n) :
    (MvPolynomial.X c : MvPolynomial (Coord n) K) ∈ Q := by
  have hch : CharZero (MvPolynomial (Coord n) K ⧸ Q) :=
    charZero_of_injective_algebraMap (algebraMap K (MvPolynomial (Coord n) K ⧸ Q)).injective
  have hlm : ∀ t, p518_l K n t ∈ Q := fun t => hL (Ideal.subset_span ⟨t, rfl⟩)
  have hv : ∀ a : Fin n, Ideal.Quotient.mk Q (MvPolynomial.X (Sum.inr (Sum.inr a)))
      = Ideal.Quotient.mk Q (MvPolynomial.X (Sum.inr (Sum.inl a))) :=
    fun a => Ideal.Quotient.eq.mpr (hlm (Sum.inr a))
  have hd : ∀ a : Fin n, Ideal.Quotient.mk Q (MvPolynomial.X (Sum.inl (a, a)))
      = Ideal.Quotient.mk Q (MvPolynomial.X (Sum.inr (Sum.inl a))) := by
    intro a
    refine Ideal.Quotient.eq.mpr ?_
    have h := hlm (Sum.inl (a, a))
    have h2 : p518_l K n (Sum.inl (a, a)) = MvPolynomial.X (Sum.inl (a, a)) -
        MvPolynomial.X (Sum.inr (Sum.inl a)) := if_pos rfl
    rwa [h2] at h
  have ho : ∀ a b : Fin n, a ≠ b →
      Ideal.Quotient.mk Q (MvPolynomial.X (Sum.inl (a, b)) : MvPolynomial (Coord n) K) = 0 := by
    intro a b hab
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    have h := hlm (Sum.inl (a, b))
    have h2 : p518_l K n (Sum.inl (a, b)) = MvPolynomial.X (Sum.inl (a, b)) := if_neg hab
    rwa [h2] at h
  have hmat : (Matrix.of fun a b : Fin n =>
      Ideal.Quotient.mk Q (MvPolynomial.X (Sum.inl (a, b)) : MvPolynomial (Coord n) K))
      = Matrix.diagonal (fun a : Fin n => Ideal.Quotient.mk Q (MvPolynomial.X (Sum.inr (Sum.inl a)))) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq, Matrix.of_apply, hd]
    · rw [Matrix.diagonal_apply_ne _ hab, Matrix.of_apply, ho a b hab]
  have hps : ∀ k : Fin n, ∑ i : Fin n,
      (Ideal.Quotient.mk Q (MvPolynomial.X (Sum.inr (Sum.inl i)) : MvPolynomial (Coord n) K))
        ^ ((k : ℕ) + 2) = 0 := by
    intro k
    have h0 : Ideal.Quotient.mk Q (eqn K n k) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hI (Ideal.subset_span ⟨k, rfl⟩))
    rw [p518_eqn_map, hmat, Matrix.diagonal_pow] at h0
    rw [← h0]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single i]
    · rw [Matrix.diagonal_apply_eq, hv]
      simp only [Pi.pow_apply]
      ring
    · intro j _ hji
      rw [Matrix.diagonal_apply_ne _ (Ne.symm hji), zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hx := p518_psum n
    (fun i : Fin n => Ideal.Quotient.mk Q (MvPolynomial.X (Sum.inr (Sum.inl i)) : MvPolynomial (Coord n) K)) hps
  refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
  rcases c with ⟨a, b⟩ | a | a
  · by_cases hab : a = b
    · subst hab
      rw [hd]
      exact hx a
    · exact ho a b hab
  · exact hx a
  · rw [hv]
    exact hx a

theorem p518_monomial_mem {K σ : Type} [Field K] (c : K) (s : σ →₀ ℕ) :
    MvPolynomial.monomial s c ∈
      Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ K)) ^ s.degree := by
  induction s using Finsupp.induction with
  | zero =>
    rw [map_zero, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | single_add a b f _ _ h =>
    rw [map_add, Finsupp.degree_single, MvPolynomial.monomial_single_add, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self a)) _) h

theorem p518_pow_le (K : Type) [Field K] [CharZero K] (n : ℕ) :
    ∃ D : ℕ, ∀ e, D + 1 ≤ e → ∀ f : MvPolynomial (Coord n) K, f.IsHomogeneous e →
      f ∈ idealF K n ⊔ Ideal.span (Set.range (p518_l K n)) := by
  have hrad : Ideal.span (Set.range (MvPolynomial.X : Coord n → MvPolynomial (Coord n) K))
      ≤ (idealF K n ⊔ Ideal.span (Set.range (p518_l K n))).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.span_le]
    rintro _ ⟨c, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_sInf]
    rintro Q ⟨hle, hQ⟩
    have _ := hQ
    exact p518_prime K n Q (le_trans le_sup_left hle) (le_trans le_sup_right hle) c
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
    (Submodule.fg_span (Set.finite_range _))
  refine ⟨m, fun e he f hf => ?_⟩
  rw [f.as_sum]
  refine Ideal.sum_mem _ (fun s hs => ?_)
  have hdeg : s.degree = e := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp hs) (hf.coeff_eq_zero hne)
  exact hm (Ideal.pow_le_pow_right (by omega) (p518_monomial_mem _ s))

theorem p518_comp_mul {K σ : Type} [Field K] (c l : MvPolynomial σ K) (hl : l.IsHomogeneous 1)
    (e : ℕ) : MvPolynomial.homogeneousComponent (e + 1) (c * l)
      = MvPolynomial.homogeneousComponent e c * l := by
  have h1 : c * l = ∑ i ∈ Finset.range (c.totalDegree + 1),
      MvPolynomial.homogeneousComponent i c * l := by
    rw [← Finset.sum_mul, MvPolynomial.sum_homogeneousComponent]
  have h2 : ∀ i ∈ Finset.range (c.totalDegree + 1),
      MvPolynomial.homogeneousComponent (e + 1) (MvPolynomial.homogeneousComponent i c * l)
        = if i = e then MvPolynomial.homogeneousComponent e c * l else 0 := by
    intro i _
    rw [MvPolynomial.homogeneousComponent_of_mem
      ((MvPolynomial.homogeneousComponent_isHomogeneous i c).mul hl)]
    by_cases h : i = e
    · subst h
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg h, if_neg (by omega)]
  have h3 : MvPolynomial.homogeneousComponent (e + 1) (c * l)
      = ∑ i ∈ Finset.range (c.totalDegree + 1),
        if i = e then MvPolynomial.homogeneousComponent e c * l else 0 := by
    conv_lhs => rw [h1]
    rw [map_sum]
    exact Finset.sum_congr rfl h2
  rw [h3, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [Finset.mem_range] at hmem
    rw [MvPolynomial.homogeneousComponent_eq_zero, zero_mul]
    omega

theorem p518_graded_finite {K σ τ : Type} [Field K] [Finite σ] [Fintype τ]
    (J : Ideal (MvPolynomial σ K))
    (hJ : ∀ p ∈ J, ∀ e : ℕ, MvPolynomial.homogeneousComponent e p ∈ J)
    (l : τ → MvPolynomial σ K) (hl : ∀ t, (l t).IsHomogeneous 1) (D : ℕ)
    (hD : ∀ e, D + 1 ≤ e → ∀ f : MvPolynomial σ K, f.IsHomogeneous e →
      f ∈ J ⊔ Ideal.span (Set.range l)) :
    ((Ideal.Quotient.mk J).comp
      (MvPolynomial.aeval l : MvPolynomial τ K →ₐ[K] MvPolynomial σ K).toRingHom).IsIntegral := by
  classical
  have hφC : ∀ c : K, ((Ideal.Quotient.mk J).comp
      (MvPolynomial.aeval l : MvPolynomial τ K →ₐ[K] MvPolynomial σ K).toRingHom) (MvPolynomial.C c)
      = Ideal.Quotient.mk J (MvPolynomial.C c) := by
    intro c
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq]
  have hφX : ∀ t : τ, ((Ideal.Quotient.mk J).comp
      (MvPolynomial.aeval l : MvPolynomial τ K →ₐ[K] MvPolynomial σ K).toRingHom) (MvPolynomial.X t)
      = Ideal.Quotient.mk J (l t) := by
    intro t
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
  let _ : Algebra (MvPolynomial τ K) (MvPolynomial σ K ⧸ J) := ((Ideal.Quotient.mk J).comp
      (MvPolynomial.aeval l : MvPolynomial τ K →ₐ[K] MvPolynomial σ K).toRingHom).toAlgebra
  let _ : Module (MvPolynomial τ K) (MvPolynomial σ K ⧸ J) := Algebra.toModule
  have hsmul : ∀ (p : MvPolynomial τ K) (a : MvPolynomial σ K ⧸ J), p • a = ((Ideal.Quotient.mk J).comp
      (MvPolynomial.aeval l : MvPolynomial τ K →ₐ[K] MvPolynomial σ K).toRingHom) p * a :=
    fun p a => rfl
  choose s hs using fun e : ℕ => MvPolynomial.homogeneousSubmodule_fg σ K e
  let G : Finset (MvPolynomial σ K) := (Finset.range (D + 1)).biUnion s
  let W : Submodule (MvPolynomial τ K) (MvPolynomial σ K ⧸ J) :=
    Submodule.span (MvPolynomial τ K) ((Ideal.Quotient.mk J) '' (G : Set (MvPolynomial σ K)))
  have hC : ∀ (c : K) (a : MvPolynomial σ K ⧸ J), a ∈ W →
      Ideal.Quotient.mk J (MvPolynomial.C c) * a ∈ W := by
    intro c a ha
    have h := W.smul_mem (MvPolynomial.C c : MvPolynomial τ K) ha
    rwa [hsmul, hφC] at h
  have hX : ∀ (t : τ) (a : MvPolynomial σ K ⧸ J), a ∈ W →
      a * Ideal.Quotient.mk J (l t) ∈ W := by
    intro t a ha
    have h := W.smul_mem (MvPolynomial.X t : MvPolynomial τ K) ha
    rwa [hsmul, hφX, mul_comm] at h
  have hsmall : ∀ e, e ≤ D → ∀ f : MvPolynomial σ K, f.IsHomogeneous e →
      Ideal.Quotient.mk J f ∈ W := by
    intro e he f hf
    have hfmem : f ∈ Submodule.span K (s e : Set (MvPolynomial σ K)) := by
      rw [hs e]
      exact hf
    clear hf
    induction hfmem using Submodule.span_induction with
    | mem x hx =>
      exact Submodule.subset_span ⟨x, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨e, Finset.mem_range.mpr (by omega), Finset.mem_coe.mp hx⟩), rfl⟩
    | zero =>
      rw [map_zero]
      exact W.zero_mem
    | add x y _ _ hx hy =>
      rw [map_add]
      exact W.add_mem hx hy
    | smul c x _ hx =>
      rw [MvPolynomial.smul_eq_C_mul, map_mul]
      exact hC c _ hx
  have key : ∀ e (f : MvPolynomial σ K), f.IsHomogeneous e → Ideal.Quotient.mk J f ∈ W := by
    intro e
    induction e with
    | zero =>
      intro f hf
      exact hsmall 0 (Nat.zero_le D) f hf
    | succ e ih =>
      intro f hf
      by_cases hle : e + 1 ≤ D
      · exact hsmall (e + 1) hle f hf
      · have hmem := hD (e + 1) (by omega) f hf
        obtain ⟨j, hj, y, hy, hsum⟩ := Submodule.mem_sup.mp hmem
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hy
        have hf' : f = MvPolynomial.homogeneousComponent (e + 1) j
            + ∑ t, MvPolynomial.homogeneousComponent e (c t) * l t := by
          have e1 : f = MvPolynomial.homogeneousComponent (e + 1) (j + ∑ t, c t • l t) := by
            rw [hc, hsum]
            exact (MvPolynomial.homogeneousComponent_eq_self hf).symm
          rw [e1, map_add, map_sum]
          congr 1
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rw [smul_eq_mul]
          exact p518_comp_mul (c t) (l t) (hl t) e
        rw [hf', map_add, map_sum]
        refine W.add_mem ?_ (W.sum_mem (fun t _ => ?_))
        · rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hJ j hj (e + 1))]
          exact W.zero_mem
        · rw [map_mul]
          exact hX t _ (ih _ (MvPolynomial.homogeneousComponent_isHomogeneous e (c t)))
  have htop : W = ⊤ := by
    rw [eq_top_iff]
    rintro a -
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hsumf := MvPolynomial.sum_homogeneousComponent (φ := f)
    rw [← hsumf, map_sum]
    exact W.sum_mem (fun i _ => key i _ (MvPolynomial.homogeneousComponent_isHomogeneous i f))
  have hfin : Module.Finite (MvPolynomial τ K) (MvPolynomial σ K ⧸ J) := by
    refine ⟨?_⟩
    rw [← htop]
    exact Submodule.fg_span ((Finset.finite_toSet G).image _)
  intro x
  exact IsIntegral.of_finite (MvPolynomial τ K) x

noncomputable def p518_g (K : Type) [Field K] (n : ℕ) :
    Coord n → MvPolynomial ((Fin n × Fin n) ⊕ Fin n) K
  | Sum.inl p => MvPolynomial.X (Sum.inl p)
  | Sum.inr (Sum.inl i) => MvPolynomial.X (Sum.inr i)
  | Sum.inr (Sum.inr _) => 0

theorem p518_card (n : ℕ) : Nat.card ((Fin n × Fin n) ⊕ Fin n) = n ^ 2 + n := by
  rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin]
  ring

theorem p518_lower (K : Type) [Field K] (n : ℕ) :
    ((n ^ 2 + n : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Coord n) K ⧸ idealF K n) := by
  have hkill : ∀ a ∈ idealF K n,
      (MvPolynomial.aeval (p518_g K n) : MvPolynomial (Coord n) K →ₐ[K] _).toRingHom a = 0 := by
    have hle : idealF K n ≤ RingHom.ker
        (MvPolynomial.aeval (p518_g K n) : MvPolynomial (Coord n) K →ₐ[K] _).toRingHom := by
      unfold idealF
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, p518_eqn_map]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [Finset.sum_eq_zero, mul_zero]
      intro j _
      have h0 : (MvPolynomial.aeval (p518_g K n) : MvPolynomial (Coord n) K →ₐ[K] _).toRingHom
          (MvPolynomial.X (Sum.inr (Sum.inr j))) = 0 := by
        show MvPolynomial.aeval (p518_g K n) (MvPolynomial.X (Sum.inr (Sum.inr j))) = 0
        rw [MvPolynomial.aeval_X]
        rfl
      rw [h0, mul_zero]
    exact fun a ha => hle ha
  have hsurj : Function.Surjective
      (MvPolynomial.aeval (p518_g K n) : MvPolynomial (Coord n) K →ₐ[K] _).toRingHom := by
    intro p
    refine ⟨MvPolynomial.rename
      (Sum.elim (fun q => Sum.inl q) (fun i => Sum.inr (Sum.inl i)) :
        (Fin n × Fin n) ⊕ Fin n → Coord n) p, ?_⟩
    show MvPolynomial.aeval (p518_g K n) (MvPolynomial.rename _ p) = p
    rw [MvPolynomial.aeval_rename]
    have hcomp : (p518_g K n ∘ (Sum.elim (fun q => Sum.inl q) (fun i => Sum.inr (Sum.inl i)) :
        (Fin n × Fin n) ⊕ Fin n → Coord n)) = MvPolynomial.X := by
      funext t
      rcases t with q | i <;> rfl
    rw [hcomp, MvPolynomial.aeval_X_left_apply]
  have h1 := ringKrullDim_le_of_surjective (Ideal.Quotient.lift (idealF K n) _ hkill)
    (Ideal.Quotient.lift_surjective_of_surjective _ hkill hsurj)
  rw [p518_dim_mv, p518_card] at h1
  exact h1

theorem p518_upper (K : Type) [Field K] [CharZero K] (n : ℕ) :
    ringKrullDim (MvPolynomial (Coord n) K ⧸ idealF K n) ≤ ((n ^ 2 + n : ℕ) : WithBot ℕ∞) := by
  obtain ⟨D, hD⟩ := p518_pow_le K n
  have h := p518_dim_le_of_integral _ (p518_graded_finite (idealF K n) (p518_idealF_comp K n)
    (p518_l K n) (p518_l_hom K n) D hD)
  rw [p518_dim_mv, p518_card] at h
  exact h

end Mo260058Corrected

open OMA.S_mo_260058 Mo260058Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_260058.main := by
  refine ⟨?_, ?_⟩
  · intro n k B u v
    unfold Matrix.trace
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.vecMulVec_apply]
    ring
  · intro K _ _ _ n
    exact le_antisymm (p518_upper K n) (p518_lower K n)
