import OMAStatements.S_mo_294278

import Mathlib

/-!
# Minuscule weights of parabolic sub-root systems are not far from dominant

B is the invariant form `P.RootForm`, positive definite on the span of the roots; θ = α_j with j ∉ I (for
j ∈ I the claim is the hypothesis).
1. B(α_k, α_k)·⟨x, α_k^∨⟩ = 2·B(α_k, x).
2. For i ∈ I let R_i be the set of roots in the ℕ-span of the α_l, l ∈ I, whose α_i-coordinate is positive, and
   σ_i = Σ_{k ∈ R_i} (2/B(α_k, α_k))·α_k, so that B(σ_i, x) = Σ_{k ∈ R_i} ⟨x, α_k^∨⟩.
3. The simple reflections s_l (l ∈ I, l ≠ i) permute R_i, hence B(σ_i, α_l) = 0 for these l; and
   B(σ_i, α_i) > 0.
4. If B(θ, α_i) < 0 then ⟨θ, α_k^∨⟩ ≤ −1 for every k ∈ R_i (a negative integer), while the hypothesis gives
   B(u, σ_i) ≤ |R_i|.
5. With μ = Σ_i (−B(θ, α_i)/B(σ_i, α_i))·σ_i the vector μ + θ is orthogonal to the span of the α_i, i ∈ I, and
   nonzero, so B(μ, θ) > −B(θ, θ); and B(μ, θ) + B(μ, u) ≤ 0. Hence B(θ, u) > −B(θ, θ), i.e. ⟨u, α_j^∨⟩ > −2.
`p353_encoding` (not used by the main proof) is the equivalence of the two descriptions of the positive roots
of `Φ_I`.
-/

namespace Mo294278Corrected
open OMA.S_mo_294278

/-- (A) `B(α_k, α_k) * ⟨x, α_k^∨⟩ = 2 * B(α_k, x)` for the invariant form `B = P.RootForm`. -/
theorem p353_formA {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (P : RootPairing ι ℝ M N) (k : ι) (x : M) :
    P.RootForm (P.root k) (P.root k) * P.coroot' k x = 2 * P.RootForm (P.root k) x := by
  have h := congrArg (fun n => P.toLinearMap x n) (P.rootForm_self_smul_coroot k)
  simp only [map_smul, map_nsmul, RootPairing.toLinearMap_apply_apply_Polarization, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat] at h
  exact h

theorem p353_symm {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (P : RootPairing ι ℝ M N) (x y : M) :
    P.RootForm x y = P.RootForm y x := by
  rw [P.rootForm_apply_apply, P.rootForm_apply_apply]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem p353_qpos {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (P : RootPairing ι ℝ M N) (k : ι) :
    0 < P.RootForm (P.root k) (P.root k) :=
  P.rootForm_pos_of_ne_zero (Submodule.subset_span (Set.mem_range_self k)) (P.ne_zero k)

theorem p353_pair_cast {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (P : RootPairing ι ℝ M N) [P.IsCrystallographic] (j k : ι) :
    P.coroot' k (P.root j) = ((P.pairingIn ℤ j k : ℤ) : ℝ) := by
  rw [RootPairing.root_coroot'_eq_pairing, ← RootPairing.algebraMap_pairingIn P ℤ j k, eq_intCast]

/-- Distinct simple roots are at an obtuse angle. -/
theorem p353_base_nonpos {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) [P.IsCrystallographic] (b : P.Base)
    (j l : ι) (hj : j ∈ b.support) (hl : l ∈ b.support) (hjl : j ≠ l) :
    P.RootForm (P.root j) (P.root l) ≤ 0 := by
  have hA := p353_formA P l (P.root j)
  have hq := p353_qpos P l
  have hc : P.coroot' l (P.root j) ≤ 0 := by
    rw [p353_pair_cast P j l]
    exact_mod_cast b.pairingIn_le_zero_of_ne hjl hj hl
  rw [p353_symm P (P.root j) (P.root l)]
  have h := mul_nonpos_of_nonneg_of_nonpos hq.le hc
  linarith

/-- (B) coordinate functional of a simple root. -/
theorem p353_coord {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ M N) (b : P.Base) (i : ι) (hi : i ∈ b.support) :
    ∃ f : M →ₗ[ℝ] ℝ, f (P.root i) = 1 ∧ ∀ l ∈ b.support, l ≠ i → f (P.root l) = 0 := by
  classical
  have hv : LinearIndependent ℝ (fun l : (b.support : Set ι) => P.root l) := b.linearIndepOn_root
  have hi' : i ∈ (b.support : Set ι) := Finset.mem_coe.mpr hi
  obtain ⟨g, hg⟩ := LinearMap.exists_extend
    ((Finsupp.lapply (⟨i, hi'⟩ : (b.support : Set ι))).comp hv.repr)
  have key : ∀ l (hl : l ∈ (b.support : Set ι)),
      g (P.root l) = (Finsupp.single (⟨l, hl⟩ : (b.support : Set ι)) (1 : ℝ)) ⟨i, hi'⟩ := by
    intro l hl
    have hmem : P.root l ∈
        Submodule.span ℝ (Set.range (fun l : (b.support : Set ι) => P.root l)) :=
      Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩
    have h1 := LinearMap.congr_fun hg ⟨P.root l, hmem⟩
    have h2 := hv.repr_eq_single ⟨l, hl⟩ ⟨P.root l, hmem⟩ rfl
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Finsupp.lapply_apply] at h1
    rw [h1, h2]
  refine ⟨g, ?_, ?_⟩
  · rw [key i hi', Finsupp.single_eq_same]
  · intro l hl hli
    rw [key l (Finset.mem_coe.mpr hl), Finsupp.single_apply, if_neg]
    intro h
    exact hli (congrArg Subtype.val h)

theorem p353_coords {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ M N) (b : P.Base) :
    ∃ f : ι → M →ₗ[ℝ] ℝ, (∀ i ∈ b.support, f i (P.root i) = 1) ∧
      (∀ i ∈ b.support, ∀ l ∈ b.support, l ≠ i → f i (P.root l) = 0) := by
  classical
  have h : ∀ i : ι, ∃ f : M →ₗ[ℝ] ℝ, i ∈ b.support →
      (f (P.root i) = 1 ∧ ∀ l ∈ b.support, l ≠ i → f (P.root l) = 0) := by
    intro i
    by_cases hi : i ∈ b.support
    · obtain ⟨f, hf⟩ := p353_coord P b i hi
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose f hf using h
  exact ⟨f, fun i hi => (hf i hi).1, fun i hi => (hf i hi).2⟩

theorem p353_clos_span {M : Type*} [AddCommGroup M] [Module ℝ M] (s : Set M) (y : M)
    (hy : y ∈ AddSubmonoid.closure s) : y ∈ Submodule.span ℝ s := by
  have h : AddSubmonoid.closure s ≤ (Submodule.span ℝ s).toAddSubmonoid :=
    (AddSubmonoid.closure_le).mpr Submodule.subset_span
  exact h hy

theorem p353_span_zero {M : Type*} [AddCommGroup M] [Module ℝ M] (s : Set M) (g : M →ₗ[ℝ] ℝ)
    (hg : ∀ x ∈ s, g x = 0) (y : M) (hy : y ∈ Submodule.span ℝ s) : g y = 0 := by
  have h : Submodule.span ℝ s ≤ LinearMap.ker g :=
    Submodule.span_le.mpr (fun x hx => LinearMap.mem_ker.mpr (hg x hx))
  exact LinearMap.mem_ker.mp (h hy)

/-- (D) sign propagation along the additive closure. -/
theorem p353_clos_sign {M : Type*} [AddCommGroup M] [Module ℝ M] (s : Set M) (g h : M →ₗ[ℝ] ℝ)
    (hg : ∀ x ∈ s, 0 ≤ g x) (hh : ∀ x ∈ s, h x ≤ 0) (hgh : ∀ x ∈ s, 0 < g x → h x < 0)
    (y : M) (hy : y ∈ AddSubmonoid.closure s) :
    0 ≤ g y ∧ h y ≤ 0 ∧ (0 < g y → h y < 0) := by
  refine AddSubmonoid.closure_induction
    (motive := fun y _ => 0 ≤ g y ∧ h y ≤ 0 ∧ (0 < g y → h y < 0)) ?_ ?_ ?_ hy
  · intro x hx
    exact ⟨hg x hx, hh x hx, hgh x hx⟩
  · rw [map_zero, map_zero]
    exact ⟨le_refl _, le_refl _, fun h0 => absurd h0 (lt_irrefl _)⟩
  · intro x z _ _ ihx ihz
    obtain ⟨a1, a2, a3⟩ := ihx
    obtain ⟨b1, b2, b3⟩ := ihz
    rw [map_add, map_add]
    refine ⟨add_nonneg a1 b1, by linarith, fun hpos => ?_⟩
    rcases lt_or_eq_of_le a1 with h1 | h1
    · linarith [a3 h1]
    · have h2 : 0 < g z := by linarith
      linarith [b3 h2]

theorem p353_coord_sum {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (P : RootPairing ι ℝ M N) (b : P.Base) (f : ι → M →ₗ[ℝ] ℝ)
    (hf1 : ∀ i ∈ b.support, f i (P.root i) = 1)
    (hf0 : ∀ i ∈ b.support, ∀ l ∈ b.support, l ≠ i → f i (P.root l) = 0)
    (n : ι → ℕ) (m : ι) (hm : m ∈ b.support) :
    f m (∑ j ∈ b.support, n j • P.root j) = (n m : ℝ) := by
  rw [map_sum, Finset.sum_eq_single m]
  · rw [map_nsmul, hf1 m hm, nsmul_eq_mul, mul_one]
  · intro j hj hjm
    rw [map_nsmul, hf0 m hm j hj hjm, smul_zero]
  · intro h
    exact absurd hm h

/-- A vector `Σ_{m ∈ b.support} n_m α_m` (`n_m ∈ ℕ`) whose coordinates outside `I` vanish lies
in the `ℕ`-span of the `α_m`, `m ∈ I`. -/
theorem p353_nat_mem {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (P : RootPairing ι ℝ M N) (b : P.Base) (I : Finset ι) (hI : I ⊆ b.support)
    (f : ι → M →ₗ[ℝ] ℝ) (hf1 : ∀ i ∈ b.support, f i (P.root i) = 1)
    (hf0 : ∀ i ∈ b.support, ∀ l ∈ b.support, l ≠ i → f i (P.root l) = 0)
    (n : ι → ℕ) (x : M) (h : x = ∑ j ∈ b.support, n j • P.root j)
    (hout : ∀ m ∈ b.support, m ∉ I → f m x = 0) :
    x ∈ AddSubmonoid.closure ((fun i => P.root i) '' (I : Set ι)) := by
  have hn : ∀ m ∈ b.support, m ∉ I → n m = 0 := by
    intro m hm hmI
    have h1 := hout m hm hmI
    rw [h, p353_coord_sum P b f hf1 hf0 n m hm] at h1
    exact_mod_cast h1
  have hs : ∑ j ∈ b.support, n j • P.root j = ∑ j ∈ I, n j • P.root j :=
    (Finset.sum_subset hI (fun x hx hxI => by rw [hn x hx hxI, zero_smul])).symm
  rw [h, hs]
  refine AddSubmonoid.sum_mem _ (fun j hj => ?_)
  have hj' : P.root j ∈ AddSubmonoid.closure ((fun i => P.root i) '' (I : Set ι)) :=
    AddSubmonoid.subset_closure ⟨j, hj, rfl⟩
  exact AddSubmonoid.nsmul_mem _ hj' _

/-- (E) a simple reflection `s_l` (`l ∈ I`, `l ≠ i`) preserves the set of roots in the `ℕ`-span
of the `α_m`, `m ∈ I`, that have a positive `α_i`-coordinate. -/
theorem p353_refl_mem {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (P : RootPairing ι ℝ M N) (b : P.Base) (I : Finset ι) (hI : I ⊆ b.support)
    (f : ι → M →ₗ[ℝ] ℝ) (hf1 : ∀ i ∈ b.support, f i (P.root i) = 1)
    (hf0 : ∀ i ∈ b.support, ∀ l ∈ b.support, l ≠ i → f i (P.root l) = 0)
    (i l k : ι) (hi : i ∈ I) (hl : l ∈ I) (hli : l ≠ i)
    (hk : P.root k ∈ AddSubmonoid.closure ((fun i => P.root i) '' (I : Set ι)))
    (hkpos : 0 < f i (P.root k)) :
    P.root (P.reflectionPerm l k) ∈ AddSubmonoid.closure ((fun i => P.root i) '' (I : Set ι)) ∧
      0 < f i (P.root (P.reflectionPerm l k)) := by
  have hr : P.root (P.reflectionPerm l k) = P.root k - P.coroot' l (P.root k) • P.root l := by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply]
  have hfi : f i (P.root (P.reflectionPerm l k)) = f i (P.root k) := by
    rw [hr, map_sub, map_smul, hf0 i (hI hi) l (hI hl) hli, smul_zero, sub_zero]
  have hout : ∀ m ∈ b.support, m ∉ I → f m (P.root (P.reflectionPerm l k)) = 0 := by
    intro m hm hmI
    have hlm : l ≠ m := fun h => hmI (h ▸ hl)
    rw [hr, map_sub, map_smul, hf0 m hm l (hI hl) hlm, smul_zero, sub_zero]
    refine p353_span_zero _ (f m) ?_ _ (p353_clos_span _ _ hk)
    rintro _ ⟨x, hx, rfl⟩
    exact hf0 m hm x (hI hx) (fun h => hmI (h ▸ hx))
  refine ⟨?_, by rw [hfi]; exact hkpos⟩
  obtain ⟨n, -, h | h⟩ := b.exists_root_eq_sum_nat_or_neg (P.reflectionPerm l k)
  · exact p353_nat_mem P b I hI f hf1 hf0 n _ h hout
  · exfalso
    have h1 : f i (P.root (P.reflectionPerm l k)) = -(n i : ℝ) := by
      rw [h, map_neg, p353_coord_sum P b f hf1 hf0 n i (hI hi)]
    have h2 : (0 : ℝ) ≤ n i := Nat.cast_nonneg _
    rw [hfi] at h1
    linarith

/-- (F) the pairings of `α_l` with the coroots of that set sum to zero. -/
theorem p353_sum_zero {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (P : RootPairing ι ℝ M N) (b : P.Base) (I : Finset ι) (hI : I ⊆ b.support)
    (f : ι → M →ₗ[ℝ] ℝ) (hf1 : ∀ i ∈ b.support, f i (P.root i) = 1)
    (hf0 : ∀ i ∈ b.support, ∀ l ∈ b.support, l ≠ i → f i (P.root l) = 0)
    (i l : ι) (hi : i ∈ I) (hl : l ∈ I) (hli : l ≠ i) (R : Finset ι)
    (hR : ∀ k, k ∈ R ↔ (P.root k ∈ AddSubmonoid.closure ((fun i => P.root i) '' (I : Set ι)) ∧
      0 < f i (P.root k))) :
    ∑ k ∈ R, P.coroot' k (P.root l) = 0 := by
  have hneg : ∀ k, P.coroot' (P.reflectionPerm l k) (P.root l) = -P.coroot' k (P.root l) := by
    intro k
    rw [← RootPairing.coroot'_reflection, RootPairing.reflection_apply_self, map_neg]
  refine Finset.sum_involution (fun k _ => P.reflectionPerm l k) ?_ ?_ ?_ ?_
  · intro k _
    rw [hneg k, add_neg_cancel]
  · intro k _ hne heq
    have heq' : P.reflectionPerm l k = k := heq
    have h := hneg k
    rw [heq'] at h
    apply hne
    linarith
  · intro k hk
    exact (hR _).mpr (p353_refl_mem P b I hI f hf1 hf0 i l k hi hl hli ((hR k).mp hk).1
      ((hR k).mp hk).2)
  · intro k _
    exact P.reflectionPerm_self l k

/-- (C) the vector `σ = Σ_{k ∈ R} (2 / B(α_k, α_k)) α_k`. -/
noncomputable def p353_sigma {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) (R : Finset ι) : M :=
  ∑ k ∈ R, (2 / P.RootForm (P.root k) (P.root k)) • P.root k

theorem p353_sigma_form {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) (R : Finset ι) (x : M) :
    P.RootForm (p353_sigma P R) x = ∑ k ∈ R, P.coroot' k x := by
  unfold p353_sigma
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hA := p353_formA P k x
  have hq := p353_qpos P k
  rw [div_mul_eq_mul_div, div_eq_iff hq.ne']
  linarith

/-- (G) for a simple root `θ = α_j` outside `I` with `B(θ, α_i) < 0`, the pairing of `θ` with the
coroot of every root of the set is a negative integer. -/
theorem p353_pair_le {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) [P.IsCrystallographic] (b : P.Base)
    (I : Finset ι) (hI : I ⊆ b.support) (f : M →ₗ[ℝ] ℝ) (i j : ι)
    (hf1 : f (P.root i) = 1) (hf0 : ∀ l ∈ I, l ≠ i → f (P.root l) = 0)
    (hj : j ∈ b.support) (hjI : j ∉ I)
    (hneg : P.RootForm (P.root j) (P.root i) < 0) (k : ι)
    (hk : P.root k ∈ AddSubmonoid.closure ((fun i => P.root i) '' (I : Set ι)))
    (hkpos : 0 < f (P.root k)) :
    P.coroot' k (P.root j) ≤ -1 := by
  have hD := p353_clos_sign ((fun i => P.root i) '' (I : Set ι)) f (P.RootForm (P.root j))
    ?_ ?_ ?_ (P.root k) hk
  · have h3 := hD.2.2 hkpos
    have hA := p353_formA P k (P.root j)
    have hq := p353_qpos P k
    rw [p353_symm P (P.root k) (P.root j)] at hA
    have hc : P.coroot' k (P.root j) < 0 := by
      by_contra hcon
      have h := mul_nonneg hq.le (not_lt.mp hcon)
      linarith
    rw [p353_pair_cast P j k] at hc ⊢
    have hz : P.pairingIn ℤ j k < 0 := by exact_mod_cast hc
    have hz' : P.pairingIn ℤ j k ≤ -1 := by omega
    exact_mod_cast hz'
  · rintro _ ⟨m, hm, rfl⟩
    by_cases hmi : m = i
    · rw [hmi, hf1]
      exact zero_le_one
    · rw [hf0 m hm hmi]
  · rintro _ ⟨m, hm, rfl⟩
    exact p353_base_nonpos P b j m hj (hI hm) (fun h => hjI (h ▸ hm))
  · rintro _ ⟨m, hm, rfl⟩ hpos
    by_cases hmi : m = i
    · rw [hmi]
      exact hneg
    · rw [hf0 m hm hmi] at hpos
      exact absurd hpos (lt_irrefl _)

/-- (I) `κ = B(σ, α_i) > 0`. -/
theorem p353_kappa_pos {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) (I : Finset ι) (f : M →ₗ[ℝ] ℝ)
    (i : ι) (hf1 : f (P.root i) = 1) (hf0 : ∀ l ∈ I, l ≠ i → f (P.root l) = 0)
    (R : Finset ι)
    (hRspan : ∀ k ∈ R, P.root k ∈ Submodule.span ℝ ((fun i => P.root i) '' (I : Set ι)))
    (hRf : ∀ k ∈ R, 0 ≤ f (P.root k))
    (hz : ∀ l ∈ I, l ≠ i → P.RootForm (p353_sigma P R) (P.root l) = 0)
    (θ : M) (hθ : P.RootForm (p353_sigma P R) θ < 0) :
    0 < P.RootForm (p353_sigma P R) (P.root i) := by
  have hσV : p353_sigma P R ∈ Submodule.span ℝ ((fun i => P.root i) '' (I : Set ι)) :=
    Submodule.sum_mem _ (fun k hk => Submodule.smul_mem _ _ (hRspan k hk))
  have key : ∀ x ∈ Submodule.span ℝ ((fun i => P.root i) '' (I : Set ι)),
      P.RootForm (p353_sigma P R) x = P.RootForm (p353_sigma P R) (P.root i) * f x := by
    intro x hx
    have h := p353_span_zero ((fun i => P.root i) '' (I : Set ι))
      (P.RootForm (p353_sigma P R) - (P.RootForm (p353_sigma P R) (P.root i)) • f) ?_ x hx
    · rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h
      linarith
    · rintro _ ⟨l, hl, rfl⟩
      rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      by_cases hli : l = i
      · rw [hli, hf1, mul_one, sub_self]
      · rw [hz l hl hli, hf0 l hl hli, mul_zero, sub_zero]
  have hne : p353_sigma P R ≠ 0 := by
    intro h0
    rw [h0, map_zero, LinearMap.zero_apply] at hθ
    exact lt_irrefl _ hθ
  have hsub : Submodule.span ℝ ((fun i => P.root i) '' (I : Set ι)) ≤ P.rootSpan ℝ :=
    Submodule.span_mono (Set.image_subset_range _ _)
  have hpos : 0 < P.RootForm (p353_sigma P R) (p353_sigma P R) :=
    P.rootForm_pos_of_ne_zero (hsub hσV) hne
  have hfσ : 0 ≤ f (p353_sigma P R) := by
    unfold p353_sigma
    rw [map_sum]
    refine Finset.sum_nonneg (fun k hk => ?_)
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (div_nonneg zero_le_two (p353_qpos P k).le) (hRf k hk)
  rw [key _ hσV] at hpos
  by_contra hcon
  have h := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hcon) hfσ
  linarith

/-- The vector `σ_i` (a positive multiple of the `i`-th fundamental weight of `Φ_I`). -/
theorem p353_weight {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) [P.IsCrystallographic] (b : P.Base)
    (I : Finset ι) (hI : I ⊆ b.support) (u : M)
    (hmin : ∀ k : ι, P.root k ∈ AddSubmonoid.closure ((fun i => P.root i) '' (I : Set ι)) →
      P.coroot' k u ≤ 1)
    (i j : ι) (hi : i ∈ I) (hj : j ∈ b.support) (hjI : j ∉ I) :
    ∃ σ : M, σ ∈ Submodule.span ℝ ((fun i => P.root i) '' (I : Set ι)) ∧
      (∀ l ∈ I, l ≠ i → P.RootForm σ (P.root l) = 0) ∧
      (P.RootForm (P.root j) (P.root i) < 0 →
        0 < P.RootForm σ (P.root i) ∧ P.RootForm σ (P.root j) + P.RootForm σ u ≤ 0) := by
  classical
  obtain ⟨f, hf1, hf0⟩ := p353_coords P b
  have hR : ∃ R : Finset ι, ∀ k, k ∈ R ↔
      (P.root k ∈ AddSubmonoid.closure ((fun i => P.root i) '' (I : Set ι)) ∧
        0 < f i (P.root k)) :=
    ⟨Finset.univ.filter (fun k =>
      P.root k ∈ AddSubmonoid.closure ((fun i => P.root i) '' (I : Set ι)) ∧ 0 < f i (P.root k)),
      fun k => by rw [Finset.mem_filter, and_iff_right (Finset.mem_univ k)]⟩
  obtain ⟨R, hR⟩ := hR
  have hfi0 : ∀ l ∈ I, l ≠ i → f i (P.root l) = 0 := fun l hl hli => hf0 i (hI hi) l (hI hl) hli
  have hspan : ∀ k ∈ R, P.root k ∈ Submodule.span ℝ ((fun i => P.root i) '' (I : Set ι)) :=
    fun k hk => p353_clos_span _ _ ((hR k).mp hk).1
  have hz : ∀ l ∈ I, l ≠ i → P.RootForm (p353_sigma P R) (P.root l) = 0 := by
    intro l hl hli
    rw [p353_sigma_form]
    exact p353_sum_zero P b I hI f hf1 hf0 i l hi hl hli R hR
  refine ⟨p353_sigma P R, ?_, hz, ?_⟩
  · exact Submodule.sum_mem _ (fun k hk => Submodule.smul_mem _ _ (hspan k hk))
  · intro hneg
    have hle : ∀ k ∈ R, P.coroot' k (P.root j) ≤ -1 := fun k hk =>
      p353_pair_le P b I hI (f i) i j (hf1 i (hI hi)) hfi0 hj hjI hneg k ((hR k).mp hk).1
        ((hR k).mp hk).2
    have hiC : P.root i ∈ AddSubmonoid.closure ((fun i => P.root i) '' (I : Set ι)) :=
      AddSubmonoid.subset_closure ⟨i, hi, rfl⟩
    have hiR : i ∈ R := (hR i).mpr ⟨hiC, by rw [hf1 i (hI hi)]; exact one_pos⟩
    have hθ : P.RootForm (p353_sigma P R) (P.root j) < 0 := by
      rw [p353_sigma_form]
      exact Finset.sum_neg (fun k hk => by linarith [hle k hk]) ⟨i, hiR⟩
    refine ⟨?_, ?_⟩
    · exact p353_kappa_pos P I (f i) i (hf1 i (hI hi)) hfi0 R hspan
        (fun k hk => le_of_lt ((hR k).mp hk).2) hz (P.root j) hθ
    · rw [p353_sigma_form, p353_sigma_form, ← Finset.sum_add_distrib]
      exact Finset.sum_nonpos (fun k hk => by linarith [hle k hk, hmin k ((hR k).mp hk).1])

/-- (J) the linear-algebra core: with `μ = Σ_i a_i σ_i` the projection of `-θ` to `V_I`. -/
theorem p353_core {ι M : Type*} [AddCommGroup M] [Module ℝ M] (B : LinearMap.BilinForm ℝ M)
    (I : Finset ι) (α σ : ι → M) (θ u : M)
    (hθα : ∀ l ∈ I, B θ (α l) ≤ 0)
    (hσV : ∀ i ∈ I, σ i ∈ Submodule.span ℝ (α '' (I : Set ι)))
    (hσ0 : ∀ i ∈ I, ∀ l ∈ I, l ≠ i → B (σ i) (α l) = 0)
    (hσ1 : ∀ i ∈ I, B θ (α i) < 0 → 0 < B (σ i) (α i) ∧ B (σ i) θ + B (σ i) u ≤ 0)
    (hu : u ∈ Submodule.span ℝ (α '' (I : Set ι)))
    (hpos : ∀ x ∈ Submodule.span ℝ (α '' (I : Set ι)), 0 < B (x + θ) (x + θ)) :
    -B θ θ < B θ u := by
  have hμ : ∃ μ : M, μ ∈ Submodule.span ℝ (α '' (I : Set ι)) ∧
      (∀ x : M, B μ x = ∑ i ∈ I, (-B θ (α i) / B (σ i) (α i)) * B (σ i) x) := by
    refine ⟨∑ i ∈ I, (-B θ (α i) / B (σ i) (α i)) • σ i, ?_, ?_⟩
    · exact Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _ (hσV i hi))
    · intro x
      rw [map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl (fun i _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul])
  obtain ⟨μ, hμV, hμB⟩ := hμ
  have J1 : ∀ l ∈ I, B μ (α l) = -B θ (α l) := by
    intro l hl
    rw [hμB, Finset.sum_eq_single l]
    · by_cases h : B θ (α l) < 0
      · exact div_mul_cancel₀ _ (hσ1 l hl h).1.ne'
      · have h0 : B θ (α l) = 0 := le_antisymm (hθα l hl) (not_lt.mp h)
        rw [h0, neg_zero, zero_div, zero_mul]
    · intro i hi hil
      rw [hσ0 i hi l hl (Ne.symm hil), mul_zero]
    · intro h
      exact absurd hl h
  have J2 : ∀ x ∈ Submodule.span ℝ (α '' (I : Set ι)), B (μ + θ) x = 0 := by
    intro x hx
    refine p353_span_zero (α '' (I : Set ι)) (B (μ + θ)) ?_ x hx
    rintro _ ⟨l, hl, rfl⟩
    rw [map_add, LinearMap.add_apply, J1 l hl, neg_add_cancel]
  have J3 := hpos μ hμV
  have e1 : B (μ + θ) (μ + θ) = B (μ + θ) μ + (B μ θ + B θ θ) := by
    rw [map_add (B (μ + θ)) μ θ]
    congr 1
    rw [map_add B μ θ, LinearMap.add_apply]
  have e2 : B (μ + θ) u = B μ u + B θ u := by
    rw [map_add B μ θ, LinearMap.add_apply]
  rw [e1, J2 μ hμV] at J3
  rw [J2 u hu] at e2
  have J4 : B μ θ + B μ u ≤ 0 := by
    rw [hμB, hμB, ← Finset.sum_add_distrib]
    refine Finset.sum_nonpos (fun i hi => ?_)
    rw [← mul_add]
    by_cases h : B θ (α i) < 0
    · exact mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (by linarith) (hσ1 i hi h).1.le) (hσ1 i hi h).2
    · have h0 : B θ (α i) = 0 := le_antisymm (hθα i hi) (not_lt.mp h)
      rw [h0, neg_zero, zero_div, zero_mul]
  linarith

theorem p353_final {ι M N : Type*} [Finite ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) [P.IsCrystallographic] (b : P.Base)
    (I : Finset ι) (u : M) (hI : I ⊆ b.support)
    (hu : u ∈ Submodule.span ℝ ((fun i => P.root i) '' (I : Set ι)))
    (hmin : ∀ k : ι, P.root k ∈ AddSubmonoid.closure ((fun i => P.root i) '' (I : Set ι)) →
      P.coroot' k u = 0 ∨ P.coroot' k u = 1)
    (j : ι) (hj : j ∈ b.support) : (-2 : ℝ) < P.coroot' j u := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  by_cases hjI : j ∈ I
  · have hjC : P.root j ∈ AddSubmonoid.closure ((fun i => P.root i) '' (I : Set ι)) :=
      AddSubmonoid.subset_closure ⟨j, hjI, rfl⟩
    rcases hmin j hjC with h | h
    · rw [h]
      norm_num
    · rw [h]
      norm_num
  · have hmin' : ∀ k : ι, P.root k ∈ AddSubmonoid.closure ((fun i => P.root i) '' (I : Set ι)) →
        P.coroot' k u ≤ 1 := by
      intro k hk
      rcases hmin k hk with h | h
      · rw [h]
        exact zero_le_one
      · rw [h]
    have hw : ∀ i : ι, ∃ σ : M, i ∈ I →
        (σ ∈ Submodule.span ℝ ((fun i => P.root i) '' (I : Set ι)) ∧
        (∀ l ∈ I, l ≠ i → P.RootForm σ (P.root l) = 0) ∧
        (P.RootForm (P.root j) (P.root i) < 0 →
          0 < P.RootForm σ (P.root i) ∧ P.RootForm σ (P.root j) + P.RootForm σ u ≤ 0)) := by
      intro i
      by_cases hi : i ∈ I
      · obtain ⟨σ, h⟩ := p353_weight P b I hI u hmin' i j hi hj hjI
        exact ⟨σ, fun _ => h⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose σ hσ using hw
    obtain ⟨f, hf1, hf0⟩ := p353_coords P b
    have hsub : Submodule.span ℝ ((fun i => P.root i) '' (I : Set ι)) ≤ P.rootSpan ℝ :=
      Submodule.span_mono (Set.image_subset_range _ _)
    have hpos : ∀ x ∈ Submodule.span ℝ ((fun i => P.root i) '' (I : Set ι)),
        0 < P.RootForm (x + P.root j) (x + P.root j) := by
      intro x hx
      have hjm : P.root j ∈ P.rootSpan ℝ := Submodule.subset_span (Set.mem_range_self j)
      refine P.rootForm_pos_of_ne_zero (Submodule.add_mem _ (hsub hx) hjm) ?_
      intro h0
      have h1 : f j x = 0 := by
        refine p353_span_zero _ (f j) ?_ x hx
        rintro _ ⟨m, hm, rfl⟩
        exact hf0 j hj m (hI hm) (fun h => hjI (h ▸ hm))
      have h2 := congrArg (f j) h0
      rw [map_add, map_zero, h1, hf1 j hj, zero_add] at h2
      exact one_ne_zero h2
    have hcore := p353_core P.RootForm I (fun i => P.root i) σ (P.root j) u
      (fun l hl => p353_base_nonpos P b j l hj (hI hl) (fun h => hjI (h ▸ hl)))
      (fun i hi => (hσ i hi).1) (fun i hi => (hσ i hi).2.1) (fun i hi => (hσ i hi).2.2) hu hpos
    have hA := p353_formA P j u
    have hq := p353_qpos P j
    by_contra hcon
    have h := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hq.le
    linarith

theorem p353_clos_nonneg {M : Type*} [AddCommGroup M] [Module ℝ M] (s : Set M)
    (g : M →ₗ[ℝ] ℝ) (hg : ∀ x ∈ s, 0 ≤ g x) (y : M) (hy : y ∈ AddSubmonoid.closure s) :
    0 ≤ g y := by
  refine AddSubmonoid.closure_induction (motive := fun y _ => 0 ≤ g y) ?_ ?_ ?_ hy
  · exact hg
  · rw [map_zero]
  · intro x z _ _ hx hz
    rw [map_add]
    exact add_nonneg hx hz

/-- Side lemma (not used by `main`): the encoding of `α_k ∈ Φ_I^+` used in the statement, the root
`α_k` lies in the `ℕ`-span of the simple roots `α_i`, `i ∈ I`, is equivalent to: `k` is positive
with respect to the base `b` and `α_k` lies in the real span of the `α_i`, `i ∈ I`. -/
theorem p353_encoding {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (P : RootPairing ι ℝ M N) (b : P.Base) (I : Finset ι) (hI : I ⊆ b.support)
    (k : ι) :
    P.root k ∈ AddSubmonoid.closure ((fun i => P.root i) '' (I : Set ι)) ↔
      (b.IsPos k ∧ P.root k ∈ Submodule.span ℝ ((fun i => P.root i) '' (I : Set ι))) := by
  classical
  obtain ⟨f, hf1, hf0⟩ := p353_coords P b
  obtain ⟨n, -, h | h⟩ := b.exists_root_eq_sum_nat_or_neg k
  · have hz : P.root k = ∑ j ∈ b.support, ((n j : ℕ) : ℤ) • P.root j := by
      rw [h]
      exact Finset.sum_congr rfl (fun j _ => (natCast_zsmul _ _).symm)
    have hpos : b.IsPos k := by
      rw [RootPairing.Base.isPos_iff', RootPairing.Base.height_eq_sum hz]
      exact Finset.sum_nonneg (fun j _ => Int.natCast_nonneg _)
    constructor
    · intro hk
      exact ⟨hpos, p353_clos_span _ _ hk⟩
    · rintro ⟨-, hspan⟩
      refine p353_nat_mem P b I hI f hf1 hf0 n (P.root k) h ?_
      intro m hm hmI
      refine p353_span_zero _ (f m) ?_ _ hspan
      rintro _ ⟨x, hx, rfl⟩
      exact hf0 m hm x (hI hx) (fun h => hmI (h ▸ hx))
  · have hz : P.root k = ∑ j ∈ b.support, (-((n j : ℕ) : ℤ)) • P.root j := by
      rw [h, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => by rw [neg_smul, natCast_zsmul])
    have hnpos : ¬ b.IsPos k := by
      rw [RootPairing.Base.isPos_iff, RootPairing.Base.height_eq_sum hz, not_lt]
      exact Finset.sum_nonpos (fun j _ => neg_nonpos.mpr (Int.natCast_nonneg _))
    constructor
    · intro hk
      exfalso
      have hn : ∀ m ∈ b.support, n m = 0 := by
        intro m hm
        have h1 : 0 ≤ f m (P.root k) := by
          refine p353_clos_nonneg _ (f m) ?_ _ hk
          rintro _ ⟨x, hx, rfl⟩
          by_cases hxm : x = m
          · rw [hxm, hf1 m hm]
            exact zero_le_one
          · rw [hf0 m hm x (hI hx) hxm]
        rw [h, map_neg, p353_coord_sum P b f hf1 hf0 n m hm] at h1
        have h2 : (0 : ℝ) ≤ n m := Nat.cast_nonneg _
        have h3 : (n m : ℝ) = 0 := by linarith
        exact_mod_cast h3
      apply P.ne_zero k
      rw [h, neg_eq_zero]
      exact Finset.sum_eq_zero (fun j hj => by rw [hn j hj, zero_smul])
    · rintro ⟨hp, -⟩
      exact absurd hp hnpos

end Mo294278Corrected

open OMA.S_mo_294278 Mo294278Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_294278.main := by
  intro ι _ _ M N _ _ _ _ P _ _ b I u hI hu hmin j hj
  exact p353_final P b I u hI hu hmin j hj
