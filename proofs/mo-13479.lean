import OMAStatements.S_mo_13479

import Mathlib

/-!
# A surjective local diffeomorphism from a connected smooth manifold onto the plane that is not a covering

X is the plane without the points 1 and -1 (as an open subset of `EuclideanSpace ℝ (Fin 2)`, identified with ℂ),
and f is g(z) = z ^ 3 - 3 z restricted to X.

1. Local diffeomorphism: g has complex derivative 3 z ^ 2 - 3, which is nonzero on X; the inverse function theorem
   gives local inverses, which are smooth (`p392_*` lemmas building a `PartialDiffeomorph`), and the inclusion of
   the open subset and the identification with ℂ are local diffeomorphisms.
2. Surjective: the cubic z ^ 3 - 3 z - c has a root; if the root is 1 then c = -2 = g(-2), if it is -1 then
   c = 2 = g(2).
3. Connected: the complement of a countable set in a real vector space of dimension at least 2 is connected.
4. Not a covering (`p392_fiber_subsingleton`): for a covering map over a preconnected base the set of points whose
   fibre has at most one point is open and closed, so if one fibre has at most one point then all do. The fibre
   over 2 is the single point 2, because g(z) - 2 = (z + 1) ^ 2 (z - 2); the fibre over 286/343 contains the two
   points -2/7 and 13/7.
5. The first conjunct (the original statement) follows from the same example, since a local diffeomorphism is a
   local homeomorphism.
-/

namespace Mo13479Corrected
open OMA.S_mo_13479

/-- The cubic `z ^ 3 - 3 z` on the complex plane. -/
noncomputable def p392_g (z : ℂ) : ℂ := z ^ 3 - 3 * z

/-- A linear identification of the Euclidean plane with the complex plane. -/
noncomputable def p392_phi : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

/-- The plane minus the two critical points of the cubic. -/
noncomputable def p392_U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{p | p392_phi p ≠ 1 ∧ p392_phi p ≠ -1},
    (isOpen_ne.inter isOpen_ne).preimage p392_phi.continuous⟩

/-- The map: the cubic in the coordinates given by `p392_phi`, on the twice punctured plane. -/
noncomputable def p392_f (u : p392_U) : EuclideanSpace ℝ (Fin 2) :=
  p392_phi.symm (p392_g (p392_phi u.1))

theorem p392_g_hasStrictDerivAt (z : ℂ) : HasStrictDerivAt p392_g (3 * z ^ 2 - 3) z :=
  ((hasStrictDerivAt_pow 3 z).sub ((hasStrictDerivAt_id z).const_mul (3 : ℂ))).congr_deriv
    (by norm_num)

theorem p392_g_contDiff (n : WithTop ℕ∞) : ContDiff ℂ n p392_g := by
  unfold p392_g
  fun_prop

theorem p392_deriv_ne (w : ℂ) (h1 : w ≠ 1) (h2 : w ≠ -1) : (3 * w ^ 2 - 3 : ℂ) ≠ 0 := by
  intro h
  have h3 : (w - 1) * (w + 1) = 0 := by linear_combination h / 3
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact h1 (sub_eq_zero.mp h4)
  · exact h2 (eq_neg_of_add_eq_zero_left h4)

/-- A holomorphic map which coincides with an open partial homeomorphism whose source contains
no critical point is a smooth local diffeomorphism at every point of that source. -/
theorem p392_local_of_homeo (g : ℂ → ℂ) (g' : ℂ → ℂ)
    (e : OpenPartialHomeomorph ℂ ℂ) (he : ⇑e = g)
    (hg : ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hg' : ∀ w, HasDerivAt g (g' w) w)
    (hne : ∀ w ∈ e.source, g' w ≠ 0) (z : ℂ) (hz : z ∈ e.source) :
    IsLocalDiffeomorphAt (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ)
      ((⊤ : ℕ∞) : WithTop ℕ∞) g z := by
  subst he
  have h1 : ContMDiffOn (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ)
      ((⊤ : ℕ∞) : WithTop ℕ∞) e.toPartialEquiv.toFun e.toPartialEquiv.source :=
    (hg.restrict_scalars ℝ).contMDiff.contMDiffOn
  have h2 : ContMDiffOn (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ)
      ((⊤ : ℕ∞) : WithTop ℕ∞) e.toPartialEquiv.invFun e.toPartialEquiv.target := by
    refine ContDiffOn.contMDiffOn ?_
    intro y hy
    exact ((e.contDiffAt_symm_deriv (hne _ (e.map_target hy)) hy (hg' _)
      hg.contDiffAt).restrict_scalars ℝ).contDiffWithinAt
  exact PartialDiffeomorph.isLocalDiffeomorphAt _ _ _
    ((⟨e.toPartialEquiv, e.open_source, e.open_target, h1, h2⟩ :
      PartialDiffeomorph (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ℂ ℂ
        ((⊤ : ℕ∞) : WithTop ℕ∞))) hz

theorem p392_g_local (z : ℂ) (hz1 : z ≠ 1) (hz2 : z ≠ -1) :
    IsLocalDiffeomorphAt (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ)
      ((⊤ : ℕ∞) : WithTop ℕ∞) p392_g z := by
  have hW : IsOpen {w : ℂ | w ≠ 1 ∧ w ≠ -1} := isOpen_ne.inter isOpen_ne
  refine p392_local_of_homeo p392_g (fun w => 3 * w ^ 2 - 3)
    ((((p392_g_hasStrictDerivAt z).hasStrictFDerivAt_equiv
      (p392_deriv_ne z hz1 hz2)).toOpenPartialHomeomorph p392_g).restrOpen _ hW) rfl
    (p392_g_contDiff _) (fun w => (p392_g_hasStrictDerivAt w).hasDerivAt) ?_ z ?_
  · intro w hw
    exact p392_deriv_ne w hw.2.1 hw.2.2
  · exact ⟨HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _, hz1, hz2⟩

/-- The inclusion of an open subset of a normed space is a smooth local diffeomorphism. -/
theorem p392_val_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : TopologicalSpace.Opens E) (x : U) :
    IsLocalDiffeomorphAt (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E)
      ((⊤ : ℕ∞) : WithTop ℕ∞) (Subtype.val : U → E) x := by
  have h1 : ContMDiffOn (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E)
      ((⊤ : ℕ∞) : WithTop ℕ∞) (U.openPartialHomeomorphSubtypeCoe ⟨x⟩).toPartialEquiv.toFun
      (U.openPartialHomeomorphSubtypeCoe ⟨x⟩).toPartialEquiv.source :=
    contMDiff_subtype_val.contMDiffOn
  have h2 : ContMDiffOn (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E)
      ((⊤ : ℕ∞) : WithTop ℕ∞) (U.openPartialHomeomorphSubtypeCoe ⟨x⟩).toPartialEquiv.invFun
      (U.openPartialHomeomorphSubtypeCoe ⟨x⟩).toPartialEquiv.target := by
    intro y hy
    refine (ContMDiffWithinAt.subtypeVal_comp_iff U _ _ _).mp ?_
    refine contMDiffWithinAt_id.congr (fun w hw => ?_) ?_
    · exact (U.openPartialHomeomorphSubtypeCoe ⟨x⟩).right_inv hw
    · exact (U.openPartialHomeomorphSubtypeCoe ⟨x⟩).right_inv hy
  exact PartialDiffeomorph.isLocalDiffeomorphAt _ _ _
    ((⟨(U.openPartialHomeomorphSubtypeCoe ⟨x⟩).toPartialEquiv,
      (U.openPartialHomeomorphSubtypeCoe ⟨x⟩).open_source,
      (U.openPartialHomeomorphSubtypeCoe ⟨x⟩).open_target, h1, h2⟩ :
      PartialDiffeomorph (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) U E
        ((⊤ : ℕ∞) : WithTop ℕ∞))) (Set.mem_univ x)

theorem p392_isLocalDiffeomorph :
    IsLocalDiffeomorph (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) ((⊤ : ℕ∞) : WithTop ℕ∞) p392_f := by
  intro u
  have h1 := p392_val_local p392_U u
  have h2 : IsLocalDiffeomorphAt (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) p392_phi u.1 :=
    Diffeomorph.isLocalDiffeomorph (Φ := p392_phi.toDiffeomorph) u.1
  have h3 := p392_g_local (p392_phi u.1) u.2.1 u.2.2
  have h4 : IsLocalDiffeomorphAt (modelWithCornersSelf ℝ ℂ)
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) ((⊤ : ℕ∞) : WithTop ℕ∞)
      p392_phi.symm (p392_g (p392_phi u.1)) :=
    Diffeomorph.isLocalDiffeomorph (Φ := p392_phi.symm.toDiffeomorph) _
  have h12 := IsLocalDiffeomorphAt.comp (hf := h1) (hg := h2)
  have h123 := IsLocalDiffeomorphAt.comp (hf := h12) (hg := h3)
  exact IsLocalDiffeomorphAt.comp (hf := h123) (hg := h4)

/-- A point of the punctured plane given by its complex coordinate. -/
noncomputable def p392_pt (q : ℂ) (h1 : q ≠ 1) (h2 : q ≠ -1) : p392_U :=
  ⟨p392_phi.symm q, by
    show p392_phi (p392_phi.symm q) ≠ 1 ∧ p392_phi (p392_phi.symm q) ≠ -1
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨h1, h2⟩⟩

theorem p392_f_pt (q : ℂ) (h1 : q ≠ 1) (h2 : q ≠ -1) :
    p392_f (p392_pt q h1 h2) = p392_phi.symm (p392_g q) := by
  show p392_phi.symm (p392_g (p392_phi (p392_phi.symm q))) = p392_phi.symm (p392_g q)
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem p392_g_surj (c : ℂ) : ∃ z : ℂ, p392_g z = c ∧ z ≠ 1 ∧ z ≠ -1 := by
  have hdeg : (Polynomial.C (1 : ℂ) * Polynomial.X ^ 3 + Polynomial.C (0 : ℂ) * Polynomial.X ^ 2
      + Polynomial.C (-3 : ℂ) * Polynomial.X + Polynomial.C (-c)).degree ≠ 0 := by
    rw [Polynomial.degree_cubic one_ne_zero]
    norm_num
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
  have hz' : z ^ 3 - 3 * z = c := by
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hz
    linear_combination hz
  by_cases h1 : z = 1
  · refine ⟨-2, ?_, by norm_num, by norm_num⟩
    rw [h1] at hz'
    unfold p392_g
    rw [← hz']
    norm_num
  by_cases h2 : z = -1
  · refine ⟨2, ?_, by norm_num, by norm_num⟩
    rw [h2] at hz'
    unfold p392_g
    rw [← hz']
    norm_num
  exact ⟨z, hz', h1, h2⟩

theorem p392_surj : Function.Surjective p392_f := by
  intro w
  obtain ⟨z, hz, hz1, hz2⟩ := p392_g_surj (p392_phi w)
  refine ⟨p392_pt z hz1 hz2, ?_⟩
  rw [p392_f_pt, hz, ContinuousLinearEquiv.symm_apply_apply]

theorem p392_connected : ConnectedSpace p392_U := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact Nat.one_lt_cast.mpr (by norm_num)
  have hs : ({p392_phi.symm 1, p392_phi.symm (-1)} : Set (EuclideanSpace ℝ (Fin 2))).Countable :=
    (Set.toFinite _).countable
  have hc := Set.Countable.isConnected_compl_of_one_lt_rank hrank hs
  have heq : (p392_U : Set (EuclideanSpace ℝ (Fin 2))) =
      ({p392_phi.symm 1, p392_phi.symm (-1)} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩ (h | h)
      · exact h1 (by rw [h, ContinuousLinearEquiv.apply_symm_apply])
      · exact h2 (by rw [Set.mem_singleton_iff.mp h, ContinuousLinearEquiv.apply_symm_apply])
    · intro h
      refine ⟨fun h1 => h (Or.inl ?_), fun h2 => h (Or.inr ?_)⟩
      · rw [← h1, ContinuousLinearEquiv.symm_apply_apply]
      · rw [Set.mem_singleton_iff, ← h2, ContinuousLinearEquiv.symm_apply_apply]
  rw [← heq] at hc
  exact isConnected_iff_connectedSpace.mp hc

/-- Over a preconnected base, if one fibre of a covering map has at most one point then
every fibre has at most one point. -/
theorem p392_fiber_subsingleton {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PreconnectedSpace Y] {f : X → Y} (hf : IsCoveringMap f) (y0 y1 : Y)
    (h0 : (f ⁻¹' {y0}).Subsingleton) : (f ⁻¹' {y1}).Subsingleton := by
  have key : ∀ y : Y, ∃ V : Set Y, y ∈ V ∧ IsOpen V ∧
      ∀ y' ∈ V, Nonempty ((f ⁻¹' {y} : Set X) ≃ (f ⁻¹' {y'} : Set X)) := by
    intro y
    obtain ⟨hd, V, hyV, hV, hfV, H, hH⟩ := hf y
    refine ⟨V, hyV, hV, fun y' hy' => ?_⟩
    have h' : IsEvenlyCovered f y' (f ⁻¹' {y}) := by
      unfold IsEvenlyCovered
      exact ⟨hd, V, hy', hV, hfV, H, hH⟩
    exact ⟨h'.fiberHomeomorph.toEquiv⟩
  have hS : IsClopen {y : Y | (f ⁻¹' {y}).Subsingleton} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro y hy
      obtain ⟨V, hyV, hV, hV'⟩ := key y
      refine ⟨V, fun y' hy' hs => hy ?_, hV, hyV⟩
      obtain ⟨eq⟩ := hV' y' hy'
      intro a ha b hb
      have h2 : eq ⟨a, ha⟩ = eq ⟨b, hb⟩ := Subtype.ext (hs (eq ⟨a, ha⟩).2 (eq ⟨b, hb⟩).2)
      exact congrArg Subtype.val (eq.injective h2)
    · rw [isOpen_iff_forall_mem_open]
      intro y hy
      obtain ⟨V, hyV, hV, hV'⟩ := key y
      refine ⟨V, fun y' hy' => ?_, hV, hyV⟩
      obtain ⟨eq⟩ := hV' y' hy'
      intro a ha b hb
      have h2 : eq.symm ⟨a, ha⟩ = eq.symm ⟨b, hb⟩ :=
        Subtype.ext (hy (eq.symm ⟨a, ha⟩).2 (eq.symm ⟨b, hb⟩).2)
      exact congrArg Subtype.val (eq.symm.injective h2)
  have hu : {y : Y | (f ⁻¹' {y}).Subsingleton} = Set.univ := IsClopen.eq_univ hS ⟨y0, h0⟩
  have h1 : y1 ∈ {y : Y | (f ⁻¹' {y}).Subsingleton} := by
    rw [hu]
    exact Set.mem_univ y1
  exact h1

theorem p392_not_covering : ¬ IsCoveringMap p392_f := by
  intro hcov
  have key : ∀ z : ℂ, z ≠ -1 → p392_g z = 2 → z = 2 := by
    intro z hz h
    unfold p392_g at h
    have h3 : (z + 1) * ((z + 1) * (z - 2)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd (eq_neg_of_add_eq_zero_left h4) hz
    · rcases mul_eq_zero.mp h4 with h5 | h5
      · exact absurd (eq_neg_of_add_eq_zero_left h5) hz
      · exact sub_eq_zero.mp h5
  have h0 : (p392_f ⁻¹' {p392_phi.symm 2}).Subsingleton := by
    intro a ha b hb
    have ha' : p392_g (p392_phi a.1) = 2 := p392_phi.symm.injective ha
    have hb' : p392_g (p392_phi b.1) = 2 := p392_phi.symm.injective hb
    apply Subtype.ext
    apply p392_phi.injective
    rw [key _ a.2.2 ha', key _ b.2.2 hb']
  have h1 := p392_fiber_subsingleton hcov (p392_phi.symm 2) (p392_phi.symm (286 / 343)) h0
  have ha : p392_pt (-2 / 7) (by norm_num) (by norm_num) ∈
      p392_f ⁻¹' {p392_phi.symm (286 / 343)} := by
    show p392_f (p392_pt (-2 / 7) (by norm_num) (by norm_num)) = p392_phi.symm (286 / 343)
    rw [p392_f_pt]
    congr 1
    unfold p392_g
    norm_num
  have hb : p392_pt (13 / 7) (by norm_num) (by norm_num) ∈
      p392_f ⁻¹' {p392_phi.symm (286 / 343)} := by
    show p392_f (p392_pt (13 / 7) (by norm_num) (by norm_num)) = p392_phi.symm (286 / 343)
    rw [p392_f_pt]
    congr 1
    unfold p392_g
    norm_num
  have h2 := congrArg (fun u : p392_U => p392_phi u.1) (h1 ha hb)
  have h3 : (-2 / 7 : ℂ) = 13 / 7 := by
    have e1 : p392_phi (p392_pt (-2 / 7) (by norm_num) (by norm_num)).1 = (-2 / 7 : ℂ) :=
      ContinuousLinearEquiv.apply_symm_apply _ _
    have e2 : p392_phi (p392_pt (13 / 7) (by norm_num) (by norm_num)).1 = (13 / 7 : ℂ) :=
      ContinuousLinearEquiv.apply_symm_apply _ _
    rw [← e1, ← e2]
    exact h2
  norm_num at h3

end Mo13479Corrected

open OMA.S_mo_13479 Mo13479Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_13479.main := by
  have hconn : ConnectedSpace p392_U := p392_connected
  constructor
  · intro h
    exact p392_not_covering (h 2 p392_U p392_f
      (IsLocalDiffeomorph.isLocalHomeomorph (hf := p392_isLocalDiffeomorph)) p392_surj)
  · intro h
    exact p392_not_covering (h 2 p392_U p392_f p392_isLocalDiffeomorph p392_surj)
