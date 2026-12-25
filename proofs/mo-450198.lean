import OMAStatements.S_mo_450198

import Mathlib

/-!
# An exact functor preserving injectives need not preserve K-injective complexes

The counterexample is the one proposed in issue 355211 (by its author): R = ZMod 4 (here `ULift.{v} (ZMod 4)`,
so that it exists in every universe), A = B = R-modules, F(M) = ℕ →₀ M (countable direct sum), and
L = ∏_n E[n], where E = (R --2--> R --2--> …) in degrees ≥ 0; concretely L^k = functions {n : ℕ // -n ≤ k} → R
with differential 'multiply by 2, extend by zero'.
- F preserves injectives: over R a module M is injective iff every element killed by 2 is a multiple of 2
  (Baer's criterion with the three ideals of R), and this property passes to ℕ →₀ M.
- F is exact: it maps exact short complexes to exact ones.
- L is K-injective: each coordinate is a bounded-below complex of injectives (Mathlib's
  `isKInjective_of_injective`), and the homotopies are assembled coordinatewise.
- F(L) is not K-injective (this argument differs from the sketch in the issue): K = (… --2--> R --2--> R --2--> …)
  is acyclic, and the chain map ψ : K → F(L) that sends r in degree -m to 2r in the lowest degree of the m-th
  factor of the m-th copy of L is not null-homotopic. For a homotopy H put c(i, j, m) = (H_{i,j}(1))(m)(m); the
  homotopy identity gives [m = -i]·2 = 2c(i+1, i, m) + 2c(i, i-1, m), and induction from i = -m to i = 0 shows
  2c(1, 0, m) ≠ 0 for every m, which contradicts the finite support of H_{1,0}(1).
Main lemma: `p340_final`.
-/

namespace Mo450198Corrected
open OMA.S_mo_450198 CategoryTheory CategoryTheory.Limits CochainComplex
universe v

abbrev p340_R : Type v := ULift.{v} (ZMod 4)

def p340_t : p340_R.{v} := ULift.up 2

theorem p340_tt : p340_t.{v} * p340_t.{v} = 0 :=
  congrArg ULift.up (by decide : (2 : ZMod 4) * 2 = 0)

theorem p340_t_ne : p340_t.{v} ≠ 0 := by
  intro h
  have h2 : (2 : ZMod 4) = 0 := congrArg ULift.down h
  exact absurd h2 (by decide)

theorem p340_cases (x : p340_R.{v}) :
    x = 0 ∨ x = 1 ∨ x = p340_t.{v} ∨ x = p340_t.{v} + 1 := by
  have h : ∀ y : ZMod 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 2 + 1 := by decide
  obtain ⟨y⟩ := x
  rcases h y with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem p340_ker (x : p340_R.{v}) (h : p340_t.{v} * x = 0) : ∃ y, x = p340_t.{v} * y := by
  rcases p340_cases x with rfl | rfl | rfl | rfl
  · exact ⟨0, (mul_zero _).symm⟩
  · rw [mul_one] at h
    exact absurd h p340_t_ne
  · exact ⟨1, (mul_one _).symm⟩
  · rw [mul_add, p340_tt, zero_add, mul_one] at h
    exact absurd h p340_t_ne

theorem p340_ideal (I : Ideal p340_R.{v}) :
    (1 : p340_R.{v}) ∈ I ∨ ∀ x ∈ I, x = 0 ∨ x = p340_t.{v} := by
  by_cases h1 : (1 : p340_R.{v}) ∈ I
  · exact Or.inl h1
  · refine Or.inr (fun x hx => ?_)
    rcases p340_cases x with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hx h1
    · exact Or.inr rfl
    · exfalso
      apply h1
      have h3 := I.mul_mem_left (p340_t.{v} + 1) hx
      have e : (p340_t.{v} + 1) * (p340_t.{v} + 1) = 1 :=
        congrArg ULift.up (by decide : ((2 : ZMod 4) + 1) * (2 + 1) = 1)
      rwa [e] at h3

/-- `t`-divisibility: the kernel of `t` is contained in the image of `t`. -/
def p340_Div (M : Type v) [AddCommGroup M] [Module p340_R.{v} M] : Prop :=
  ∀ m : M, p340_t.{v} • m = 0 → ∃ m' : M, m = p340_t.{v} • m'

theorem p340_baer (M : Type v) [AddCommGroup M] [Module p340_R.{v} M] (hD : p340_Div M) :
    Module.Baer p340_R.{v} M := by
  intro I g
  rcases p340_ideal I with h1 | h0
  · refine ⟨LinearMap.toSpanSingleton p340_R.{v} M (g ⟨1, h1⟩), fun x mem => ?_⟩
    rw [LinearMap.toSpanSingleton_apply, ← map_smul]
    congr 1
    exact Subtype.ext (mul_one x)
  · by_cases ht : p340_t.{v} ∈ I
    · have h2 : p340_t.{v} • g ⟨p340_t.{v}, ht⟩ = 0 := by
        rw [← map_smul]
        have e : p340_t.{v} • (⟨p340_t.{v}, ht⟩ : I) = 0 := Subtype.ext p340_tt
        rw [e, map_zero]
      obtain ⟨m', hm'⟩ := hD _ h2
      refine ⟨LinearMap.toSpanSingleton p340_R.{v} M m', fun x mem => ?_⟩
      rcases h0 x mem with rfl | rfl
      · rw [map_zero]
        exact (map_zero g).symm
      · rw [LinearMap.toSpanSingleton_apply, ← hm']
    · refine ⟨0, fun x mem => ?_⟩
      rcases h0 x mem with rfl | rfl
      · rw [map_zero]
        exact (map_zero g).symm
      · exact absurd mem ht

theorem p340_inj_of_div (M : Type v) [AddCommGroup M] [Module p340_R.{v} M] (hD : p340_Div M) :
    CategoryTheory.Injective (ModuleCat.of p340_R.{v} M) :=
  @Module.injective_object_of_injective_module p340_R.{v} M _ _ _ (p340_baer M hD).injective

theorem p340_div_of_inj (X : ModuleCat.{v} p340_R.{v}) (hX : CategoryTheory.Injective X) :
    p340_Div X := by
  intro m hm
  have inj : Module.Injective p340_R.{v} X :=
    @Module.injective_module_of_injective_object p340_R.{v} X _ _ _ hX
  let mu : p340_R.{v} →ₗ[p340_R.{v}] p340_R.{v} :=
    LinearMap.toSpanSingleton p340_R.{v} p340_R.{v} p340_t.{v}
  let nu : p340_R.{v} →ₗ[p340_R.{v}] X := LinearMap.toSpanSingleton p340_R.{v} X m
  have hle : LinearMap.ker mu ≤ LinearMap.ker nu := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hx ⊢
    rw [smul_eq_mul, mul_comm] at hx
    obtain ⟨y, rfl⟩ := p340_ker x hx
    rw [mul_comm, mul_smul, hm, smul_zero]
  have hinj : Function.Injective ((LinearMap.ker mu).liftQ mu le_rfl) :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  obtain ⟨h, hh⟩ := inj.out ((LinearMap.ker mu).liftQ mu le_rfl) hinj
    ((LinearMap.ker mu).liftQ nu hle)
  refine ⟨h 1, ?_⟩
  have h3 := hh (Submodule.Quotient.mk 1)
  rw [Submodule.liftQ_apply, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply,
    LinearMap.toSpanSingleton_apply, one_smul, one_smul] at h3
  rw [← map_smul, smul_eq_mul, mul_one]
  exact h3.symm

theorem p340_div_pi (ι : Type) : p340_Div (ι → p340_R.{v}) := by
  intro f hf
  have h : ∀ i, ∃ y, f i = p340_t.{v} * y := fun i => p340_ker (f i) (congrFun hf i)
  choose y hy using h
  exact ⟨y, funext fun i => hy i⟩

theorem p340_div_finsupp (M : Type v) [AddCommGroup M] [Module p340_R.{v} M] (hD : p340_Div M) :
    p340_Div (ℕ →₀ M) := by
  intro f hf
  have h : ∀ x : M, ∃ y : M, (x = 0 → y = 0) ∧ (p340_t.{v} • x = 0 → x = p340_t.{v} • y) := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, fun _ => rfl, fun _ => by rw [hx, smul_zero]⟩
    · by_cases h2 : p340_t.{v} • x = 0
      · obtain ⟨y, hy⟩ := hD x h2
        exact ⟨y, fun h => absurd h hx, fun _ => hy⟩
      · exact ⟨0, fun h => absurd h hx, fun h => absurd h h2⟩
  choose s hs0 hs using h
  refine ⟨f.mapRange s (hs0 0 rfl), ?_⟩
  ext n
  rw [Finsupp.smul_apply, Finsupp.mapRange_apply]
  exact hs (f n) (by rw [← Finsupp.smul_apply, hf]; rfl)

noncomputable def p340_F : ModuleCat.{v} p340_R.{v} ⥤ ModuleCat.{v} p340_R.{v} where
  obj M := ModuleCat.of p340_R.{v} (ℕ →₀ M)
  map f := ModuleCat.ofHom (Finsupp.mapRange.linearMap f.hom)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => Finsupp.ext fun _ => rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => Finsupp.ext fun _ => rfl)

instance p340_F_additive : CategoryTheory.Functor.Additive p340_F.{v} where
  map_add := ModuleCat.hom_ext (LinearMap.ext fun _ => Finsupp.ext fun _ => rfl)

theorem p340_F_exact (S : CategoryTheory.ShortComplex (ModuleCat.{v} p340_R.{v})) (hS : S.Exact) :
    (S.map p340_F.{v}).Exact := by
  rw [CategoryTheory.ShortComplex.moduleCat_exact_iff] at hS ⊢
  intro y hy
  have hy1 : Finsupp.mapRange.linearMap S.g.hom (y : ℕ →₀ S.X₂) = 0 := hy
  have h : ∀ x : S.X₂, ∃ z : S.X₁, (x = 0 → z = 0) ∧ (S.g x = 0 → S.f z = x) := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, fun _ => rfl, fun _ => by rw [hx, map_zero]⟩
    · by_cases h2 : S.g x = 0
      · obtain ⟨z, hz⟩ := hS x h2
        exact ⟨z, fun h => absurd h hx, fun _ => hz⟩
      · exact ⟨0, fun h => absurd h hx, fun h => absurd h h2⟩
  choose s hs0 hs using h
  refine ⟨Finsupp.mapRange s (hs0 0 rfl) (y : ℕ →₀ S.X₂), ?_⟩
  show Finsupp.mapRange.linearMap S.f.hom (Finsupp.mapRange s (hs0 0 rfl) (y : ℕ →₀ S.X₂)) = y
  apply Finsupp.ext
  intro n
  exact hs (DFunLike.coe (F := ℕ →₀ S.X₂) y n) (DFunLike.congr_fun hy1 n)

theorem p340_F_lim : CategoryTheory.Limits.PreservesFiniteLimits p340_F.{v} :=
  (((CategoryTheory.Functor.exact_tfae p340_F.{v}).out 1 3 rfl rfl).mp p340_F_exact).1

theorem p340_F_colim : CategoryTheory.Limits.PreservesFiniteColimits p340_F.{v} :=
  (((CategoryTheory.Functor.exact_tfae p340_F.{v}).out 1 3 rfl rfl).mp p340_F_exact).2

theorem p340_F_inj (X : ModuleCat.{v} p340_R.{v}) (h : CategoryTheory.Injective X) :
    CategoryTheory.Injective (p340_F.{v}.obj X) :=
  p340_inj_of_div (ℕ →₀ X) (p340_div_finsupp X (p340_div_of_inj X h))

noncomputable def p340_dG (ι : Type) (wt : ι → ℤ) (i j : ℤ) :
    ({a : ι // wt a ≤ i} → p340_R.{v}) →ₗ[p340_R.{v}] ({a : ι // wt a ≤ j} → p340_R.{v}) where
  toFun x := fun s => if h : i + 1 = j ∧ wt s.1 ≤ i then p340_t.{v} * x ⟨s.1, h.2⟩ else 0
  map_add' x y := by
    funext s
    by_cases h : i + 1 = j ∧ wt s.1 ≤ i
    · simp only [dif_pos h, _root_.Pi.add_apply, mul_add]
    · simp only [dif_neg h, _root_.Pi.add_apply, add_zero]
  map_smul' r x := by
    funext s
    by_cases h : i + 1 = j ∧ wt s.1 ≤ i
    · simp only [dif_pos h, _root_.Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]
    · simp only [dif_neg h, _root_.Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_zero]

theorem p340_dG_apply (ι : Type) (wt : ι → ℤ) (i j : ℤ) (x : {a : ι // wt a ≤ i} → p340_R.{v})
    (s : {a : ι // wt a ≤ j}) :
    p340_dG ι wt i j x s =
      if h : i + 1 = j ∧ wt s.1 ≤ i then p340_t.{v} * x ⟨s.1, h.2⟩ else 0 := rfl

noncomputable def p340_G (ι : Type) (wt : ι → ℤ) : CochainComplex (ModuleCat.{v} p340_R.{v}) ℤ where
  X k := ModuleCat.of p340_R.{v} ({a : ι // wt a ≤ k} → p340_R.{v})
  d i j := ModuleCat.ofHom (p340_dG ι wt i j)
  shape i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext s
    have h : ¬ (i + 1 = j ∧ wt s.1 ≤ i) := fun h => hij h.1
    exact dif_neg h
  d_comp_d' i j k hij hjk := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext s
    show p340_dG ι wt j k (p340_dG ι wt i j x) s = 0
    rw [p340_dG_apply]
    by_cases h : j + 1 = k ∧ wt s.1 ≤ j
    · rw [dif_pos h, p340_dG_apply]
      by_cases h' : i + 1 = j ∧ wt s.1 ≤ i
      · rw [dif_pos h', ← mul_assoc, p340_tt, zero_mul]
      · rw [dif_neg h', mul_zero]
    · rw [dif_neg h]

noncomputable def p340_pr (ι : Type) (wt : ι → ℤ) (a : ι) :
    p340_G.{v} ι wt ⟶ p340_G.{v} Unit (fun _ => wt a) where
  f k := ModuleCat.ofHom
    { toFun := fun x s => x ⟨a, s.2⟩
      map_add' := fun x y => rfl
      map_smul' := fun r x => rfl }
  comm' i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext s
    rfl

theorem p340_E_kinj (c : ℤ) : CochainComplex.IsKInjective (p340_G.{v} Unit (fun _ => c)) := by
  have : (p340_G.{v} Unit (fun _ => c)).IsStrictlyGE c := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    have : IsEmpty {a : Unit // c ≤ i} := ⟨fun s => absurd s.2 (not_le.mpr hi)⟩
    have : Subsingleton ({a : Unit // c ≤ i} → p340_R.{v}) := inferInstance
    exact ModuleCat.isZero_of_subsingleton (ModuleCat.of p340_R.{v} ({a : Unit // c ≤ i} → p340_R.{v}))
  have : ∀ n, CategoryTheory.Injective ((p340_G.{v} Unit (fun _ => c)).X n) :=
    fun n => p340_inj_of_div _ (p340_div_pi _)
  exact CochainComplex.isKInjective_of_injective _ c

noncomputable def p340_Hhom (ι : Type) (wt : ι → ℤ) (K : CochainComplex (ModuleCat.{v} p340_R.{v}) ℤ)
    (h : ∀ (a : ι) (i j : ℤ), K.X i ⟶ (p340_G.{v} Unit (fun _ => wt a)).X j) (i j : ℤ) :
    K.X i ⟶ (p340_G.{v} ι wt).X j :=
  ModuleCat.ofHom
    { toFun := fun x s => (h s.1 i j).hom x ⟨(), s.2⟩
      map_add' := fun x y => by
        funext s
        rw [map_add]
        rfl
      map_smul' := fun r x => by
        funext s
        rw [map_smul]
        rfl }

theorem p340_G_kinj (ι : Type) (wt : ι → ℤ) : CochainComplex.IsKInjective (p340_G.{v} ι wt) := by
  refine ⟨fun {K} f hK => ?_⟩
  have hh : ∀ a : ι, Nonempty (_root_.Homotopy (f ≫ p340_pr.{v} ι wt a) 0) := fun a =>
    (p340_E_kinj (wt a)).nonempty_homotopy_zero _ hK
  let h := fun a => (hh a).some
  refine ⟨{ hom := fun i j => p340_Hhom ι wt K (fun a => (h a).hom) i j
            zero := ?_
            comm := ?_ }⟩
  · intro i j hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext s
    show (((h s.1).hom i j).hom x) ⟨(), s.2⟩ = 0
    rw [(h s.1).zero i j hij]
    rfl
  · intro i
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1)]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext s
    have e := (h s.1).comm i
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1)] at e
    exact congrArg (fun φ => φ.hom x ⟨(), s.2⟩) e

noncomputable def p340_L : CochainComplex (ModuleCat.{v} p340_R.{v}) ℤ :=
  p340_G.{v} ℕ (fun n => -(n : ℤ))

theorem p340_L_kinj : CochainComplex.IsKInjective p340_L.{v} := p340_G_kinj _ _

noncomputable def p340_dK (i j : ℤ) : p340_R.{v} →ₗ[p340_R.{v}] p340_R.{v} where
  toFun x := if i + 1 = j then p340_t.{v} * x else 0
  map_add' x y := by
    by_cases h : i + 1 = j
    · simp only [if_pos h, mul_add]
    · simp only [if_neg h, add_zero]
  map_smul' r x := by
    by_cases h : i + 1 = j
    · simp only [if_pos h, smul_eq_mul, RingHom.id_apply, mul_left_comm]
    · simp only [if_neg h, smul_eq_mul, RingHom.id_apply, mul_zero]

theorem p340_dK_apply (i j : ℤ) (x : p340_R.{v}) :
    p340_dK i j x = if i + 1 = j then p340_t.{v} * x else 0 := rfl

noncomputable def p340_K : CochainComplex (ModuleCat.{v} p340_R.{v}) ℤ where
  X _ := ModuleCat.of p340_R.{v} p340_R.{v}
  d i j := ModuleCat.ofHom (p340_dK i j)
  shape i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact if_neg hij
  d_comp_d' i j k hij hjk := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h1 : i + 1 = j := hij
    have h2 : j + 1 = k := hjk
    show p340_dK j k (p340_dK i j x) = 0
    rw [p340_dK_apply, p340_dK_apply, if_pos h2, if_pos h1, ← mul_assoc, p340_tt, zero_mul]

theorem p340_K_acyclic : (p340_K.{v}).Acyclic := by
  intro j
  rw [HomologicalComplex.exactAt_iff' _ (j - 1) j (j + 1) (CochainComplex.prev ℤ j)
      (CochainComplex.next ℤ j),
    CategoryTheory.ShortComplex.moduleCat_exact_iff]
  intro (x : p340_R.{v}) hx
  have hx1 : (if j + 1 = j + 1 then p340_t.{v} * x else 0) = 0 := hx
  rw [if_pos rfl] at hx1
  obtain ⟨y, hy⟩ := p340_ker x hx1
  refine ⟨y, ?_⟩
  show (if j - 1 + 1 = j then p340_t.{v} * y else 0) = x
  rw [if_pos (sub_add_cancel j 1)]
  exact hy.symm

noncomputable def p340_psi (k : ℤ) :
    p340_R.{v} →ₗ[p340_R.{v}] (ℕ →₀ ({n : ℕ // -(n : ℤ) ≤ k} → p340_R.{v})) where
  toFun r := Finsupp.single (-k).toNat (fun s => if (s.1 : ℤ) = -k then p340_t.{v} * r else 0)
  map_add' r r' := by
    rw [← Finsupp.single_add]
    congr 1
    funext s
    by_cases h : (s.1 : ℤ) = -k
    · simp only [if_pos h, _root_.Pi.add_apply, mul_add]
    · simp only [if_neg h, _root_.Pi.add_apply, add_zero]
  map_smul' c r := by
    rw [RingHom.id_apply, Finsupp.smul_single]
    congr 1
    funext s
    by_cases h : (s.1 : ℤ) = -k
    · simp only [if_pos h, _root_.Pi.smul_apply, smul_eq_mul, mul_left_comm]
    · simp only [if_neg h, _root_.Pi.smul_apply, smul_eq_mul, mul_zero]

theorem p340_psi_apply (k : ℤ) (r : p340_R.{v}) :
    p340_psi k r =
      Finsupp.single (-k).toNat
        (fun s : {n : ℕ // -(n : ℤ) ≤ k} => if (s.1 : ℤ) = -k then p340_t.{v} * r else 0) := rfl

theorem p340_psi_t (k : ℤ) (r : p340_R.{v}) : p340_psi k (p340_t.{v} * r) = 0 := by
  rw [p340_psi_apply]
  have e : (fun s : {n : ℕ // -(n : ℤ) ≤ k} =>
      if (s.1 : ℤ) = -k then p340_t.{v} * (p340_t.{v} * r) else 0) = 0 := by
    funext s
    rw [← mul_assoc, p340_tt, zero_mul, ite_self]
    rfl
  rw [e, Finsupp.single_zero]

theorem p340_psi_diag (k : ℤ) (r : p340_R.{v}) (m : ℕ) (hm : -(m : ℤ) ≤ k) :
    p340_psi k r m ⟨m, hm⟩ = if (m : ℤ) = -k then p340_t.{v} * r else 0 := by
  rw [p340_psi_apply, Finsupp.single_apply]
  by_cases h : (m : ℤ) = -k
  · have e : (-k).toNat = m := by omega
    rw [if_pos e]
  · rw [if_neg h]
    by_cases e : (-k).toNat = m
    · rw [if_pos e]
      exact if_neg h
    · rw [if_neg e]
      rfl

noncomputable def p340_psiHom :
    p340_K.{v} ⟶ ((p340_F.{v}).mapHomologicalComplex (ComplexShape.up ℤ)).obj p340_L.{v} where
  f k := ModuleCat.ofHom (p340_psi k)
  comm' i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (r : p340_R.{v})
    have h1 : i + 1 = j := hij
    show Finsupp.mapRange.linearMap (p340_dG ℕ (fun n => -(n : ℤ)) i j) (p340_psi i r) =
      p340_psi j (p340_dK i j r)
    rw [p340_dK_apply, if_pos h1, p340_psi_t, p340_psi_apply, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_single]
    have e : p340_dG ℕ (fun n => -(n : ℤ)) i j
        (fun s : {n : ℕ // -(n : ℤ) ≤ i} => if (s.1 : ℤ) = -i then p340_t.{v} * r else 0) = 0 := by
      funext s
      rw [p340_dG_apply]
      by_cases h : i + 1 = j ∧ -((s.1 : ℕ) : ℤ) ≤ i
      · rw [dif_pos h]
        by_cases h' : ((s.1 : ℕ) : ℤ) = -i
        · rw [if_pos h', ← mul_assoc, p340_tt, zero_mul]
          rfl
        · rw [if_neg h', mul_zero]
          rfl
      · rw [dif_neg h]
        rfl
    rw [e, Finsupp.single_zero]

/-- An element of a term of `F(L)`, read as a finitely supported function. -/
noncomputable def p340_ev (j : ℤ)
    (y : (((p340_F.{v}).mapHomologicalComplex (ComplexShape.up ℤ)).obj p340_L.{v}).X j) :
    ℕ →₀ ({n : ℕ // -(n : ℤ) ≤ j} → p340_R.{v}) := y

/-- The diagonal coordinate of a homotopy applied to `1`. -/
noncomputable def p340_c (H : _root_.Homotopy p340_psiHom.{v} 0) (i j : ℤ) (m : ℕ) : p340_R.{v} :=
  if h : -(m : ℤ) ≤ j then p340_ev j ((H.hom i j).hom (1 : p340_R.{v})) m ⟨m, h⟩ else 0

theorem p340_key (H : _root_.Homotopy p340_psiHom.{v} 0) (i : ℤ) (m : ℕ) (hm : -(m : ℤ) ≤ i) :
    (if (m : ℤ) = -i then p340_t.{v} else 0) =
      p340_t.{v} * p340_c H (i + 1) i m + p340_t.{v} * p340_c H i (i - 1) m := by
  have e := H.comm i
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1)] at e
  have e2 : p340_ev i (p340_psi i (1 : p340_R.{v})) m ⟨m, hm⟩ =
      p340_ev i ((H.hom (i + 1) i).hom (p340_dK i (i + 1) (1 : p340_R.{v}))) m ⟨m, hm⟩ +
      p340_dG ℕ (fun n => -(n : ℤ)) (i - 1) i
        (p340_ev (i - 1) ((H.hom i (i - 1)).hom (1 : p340_R.{v})) m) ⟨m, hm⟩ + 0 :=
    congrArg (fun φ => p340_ev i (φ.hom (1 : p340_R.{v})) m ⟨m, hm⟩) e
  have l1 : p340_ev i (p340_psi i (1 : p340_R.{v})) m ⟨m, hm⟩ =
      if (m : ℤ) = -i then p340_t.{v} else 0 := by
    have l0 := p340_psi_diag i (1 : p340_R.{v}) m hm
    rw [mul_one] at l0
    exact l0
  have l2 : p340_ev i ((H.hom (i + 1) i).hom (p340_dK i (i + 1) (1 : p340_R.{v}))) m ⟨m, hm⟩ =
      p340_t.{v} * p340_c H (i + 1) i m := by
    have a : p340_dK i (i + 1) (1 : p340_R.{v}) = p340_t.{v} • (1 : p340_R.{v}) := by
      rw [p340_dK_apply, if_pos rfl]
      rfl
    have b : (H.hom (i + 1) i).hom (p340_dK i (i + 1) (1 : p340_R.{v})) =
        p340_t.{v} • (H.hom (i + 1) i).hom (1 : p340_R.{v}) := by
      rw [a]
      exact map_smul _ _ _
    rw [b]
    unfold p340_c
    rw [dif_pos hm]
    rfl
  have l3 : p340_dG ℕ (fun n => -(n : ℤ)) (i - 1) i
        (p340_ev (i - 1) ((H.hom i (i - 1)).hom (1 : p340_R.{v})) m) ⟨m, hm⟩ =
      p340_t.{v} * p340_c H i (i - 1) m := by
    rw [p340_dG_apply]
    unfold p340_c
    by_cases h : -(m : ℤ) ≤ i - 1
    · rw [dif_pos ⟨sub_add_cancel i 1, h⟩, dif_pos h]
    · rw [dif_neg (fun hh => h hh.2), dif_neg h, mul_zero]
  rw [← l1, e2, l2, l3, add_zero]

theorem p340_ind (H : _root_.Homotopy p340_psiHom.{v} 0) (m : ℕ) (j : ℕ) :
    p340_t.{v} * p340_c H (-(m : ℤ) + j + 1) (-(m : ℤ) + j) m ≠ 0 := by
  induction j with
  | zero =>
    have e := p340_key H (-(m : ℤ)) m le_rfl
    rw [if_pos (neg_neg _).symm] at e
    have hc : p340_c H (-(m : ℤ)) (-(m : ℤ) - 1) m = 0 := dif_neg (by omega)
    rw [hc, mul_zero, add_zero] at e
    rw [Nat.cast_zero, add_zero, ← e]
    exact p340_t_ne
  | succ j ih =>
    have e := p340_key H (-(m : ℤ) + j + 1) m (by omega)
    rw [if_neg (by omega)] at e
    have e1 : (-(m : ℤ) + j + 1 - 1) = -(m : ℤ) + j := by ring
    rw [e1] at e
    intro h0
    have e2 : (-(m : ℤ) + ((j + 1 : ℕ) : ℤ)) = -(m : ℤ) + j + 1 := by
      push_cast
      ring
    rw [e2] at h0
    rw [h0, zero_add] at e
    exact ih e.symm

theorem p340_no_homotopy (H : _root_.Homotopy p340_psiHom.{v} 0) : False := by
  have hne : ∀ m : ℕ, p340_ev 0 ((H.hom 1 0).hom (1 : p340_R.{v})) m ≠ 0 := by
    intro m h0
    have e := p340_ind H m m
    rw [show -(m : ℤ) + m + 1 = 1 by ring, show -(m : ℤ) + m = 0 by ring] at e
    apply e
    unfold p340_c
    rw [dif_pos (by omega), h0]
    exact mul_zero _
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset
    (p340_ev 0 ((H.hom 1 0).hom (1 : p340_R.{v}))).support
  exact hne m (Finsupp.notMem_support_iff.mp hm)

theorem p340_not_kinj :
    ¬ CochainComplex.IsKInjective
      (((p340_F.{v}).mapHomologicalComplex (ComplexShape.up ℤ)).obj p340_L.{v}) :=
  fun h => (h.nonempty_homotopy_zero p340_psiHom p340_K_acyclic).elim p340_no_homotopy

/-- The repaired statement is false: `p340_F` and `p340_L` are a counterexample. -/
theorem p340_final : ¬ (
    ∀ {A : Type (v+1)} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{v} A]
      {B : Type (v+1)} [Category.{v} B] [Abelian B] [IsGrothendieckAbelian.{v} B]
      (F : A ⥤ B) [PreservesFiniteLimits F] [PreservesFiniteColimits F],
      (∀ (X : A), Injective X → Injective (F.obj X)) →
        ∀ (L : CochainComplex A ℤ),
          IsKInjective L →
            IsKInjective ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)) := by
  intro h
  exact p340_not_kinj.{v} (@h (ModuleCat.{v} p340_R.{v}) _ _ _ (ModuleCat.{v} p340_R.{v}) _ _ _
    p340_F.{v} p340_F_lim p340_F_colim p340_F_inj p340_L p340_L_kinj)

end Mo450198Corrected

open OMA.S_mo_450198 Mo450198Corrected CategoryTheory CategoryTheory.Limits CochainComplex in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450198.main) := by
  exact p340_final
