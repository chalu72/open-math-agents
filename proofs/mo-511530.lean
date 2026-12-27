import OMAStatements.S_mo_511530

import Mathlib

/-!
# The correspondence fails for standard Radon measures

Counterexample from a comment by ckpxgfnksd-max in issue 233668: G the affine group of the real line, here
ℝ × ℝ with (b, t)(b', t') = (b + exp t * b', t + t'), A = G, B the dilations {b = 0}.
The map gB ↦ b identifies G ⧸ B with ℝ, and (b, t) acts by x ↦ b + exp t * x. For an invariant regular μ the
preimage of [0, 1) has finite measure, equal to that of [1, 2) (translation) and to that of [0, 2) (dilation
by 2); hence it is 0 and μ = 0. So there is exactly one invariant measure on G ⧸ B, while on the one-point
space G ⧸ ⊤ both 0 and the point mass are regular and invariant. No bijection exists.
-/

namespace Mo511530Corrected
open OMA.S_mo_511530 MeasureTheory

-- MODULE 1: the real affine group on ℝ × ℝ, (b, t) = (x ↦ exp t * x + b), and the subgroup of dilations
def p449_G : Type := ℝ × ℝ

def p449_mkG (b t : ℝ) : p449_G := (b, t)

instance p449_instTop : TopologicalSpace p449_G := inferInstanceAs (TopologicalSpace (ℝ × ℝ))

instance p449_instT2 : T2Space p449_G := inferInstanceAs (T2Space (ℝ × ℝ))

instance p449_instLC : LocallyCompactSpace p449_G := inferInstanceAs (LocallyCompactSpace (ℝ × ℝ))

noncomputable instance p449_instGroup : Group p449_G where
  mul x y := p449_mkG (x.1 + Real.exp x.2 * y.1) (x.2 + y.2)
  one := p449_mkG 0 0
  inv x := p449_mkG (-(Real.exp (-x.2) * x.1)) (-x.2)
  mul_assoc x y z := Prod.ext
    (show x.1 + Real.exp x.2 * y.1 + Real.exp (x.2 + y.2) * z.1 = x.1 + Real.exp x.2 * (y.1 + Real.exp y.2 * z.1) by
      rw [Real.exp_add]; ring)
    (show x.2 + y.2 + z.2 = x.2 + (y.2 + z.2) from add_assoc _ _ _)
  one_mul x := Prod.ext
    (show 0 + Real.exp 0 * x.1 = x.1 by rw [Real.exp_zero, one_mul, zero_add])
    (show 0 + x.2 = x.2 from zero_add _)
  mul_one x := Prod.ext
    (show x.1 + Real.exp x.2 * 0 = x.1 by rw [mul_zero, add_zero])
    (show x.2 + 0 = x.2 from add_zero _)
  inv_mul_cancel x := Prod.ext
    (show -(Real.exp (-x.2) * x.1) + Real.exp (-x.2) * x.1 = 0 from neg_add_cancel _)
    (show -x.2 + x.2 = 0 from neg_add_cancel _)

theorem p449_mul_fst (x y : p449_G) : (x * y).1 = x.1 + Real.exp x.2 * y.1 := rfl

theorem p449_inv_fst (x : p449_G) : (x⁻¹).1 = -(Real.exp (-x.2) * x.1) := rfl

theorem p449_inv_snd (x : p449_G) : (x⁻¹).2 = -x.2 := rfl

instance p449_instTG : IsTopologicalGroup p449_G where
  continuous_mul := by
    show Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ((p.1.1 + Real.exp p.1.2 * p.2.1, p.1.2 + p.2.2) : ℝ × ℝ))
    fun_prop
  continuous_inv := by
    show Continuous (fun x : ℝ × ℝ => ((-(Real.exp (-x.2) * x.1), -x.2) : ℝ × ℝ))
    fun_prop

def p449_B : Subgroup p449_G where
  carrier := {g | g.1 = 0}
  mul_mem' := by
    intro x y hx hy
    show x.1 + Real.exp x.2 * y.1 = 0
    rw [show x.1 = 0 from hx, show y.1 = 0 from hy, mul_zero, add_zero]
  one_mem' := rfl
  inv_mem' := by
    intro x hx
    show -(Real.exp (-x.2) * x.1) = 0
    rw [show x.1 = 0 from hx, mul_zero, neg_zero]

theorem p449_closed_B : IsClosed (p449_B : Set p449_G) := by
  show IsClosed {g : ℝ × ℝ | g.1 = 0}
  exact isClosed_eq continuous_fst continuous_const

theorem p449_closed_top : IsClosed ((⊤ : Subgroup p449_G) : Set p449_G) := by
  rw [Subgroup.coe_top]
  exact isClosed_univ

-- MODULE 2: the coordinate on the coset space G ⧸ B
noncomputable def p449_phi (x : p449_G ⧸ p449_B) : ℝ :=
  Quotient.liftOn' x (fun g : p449_G => g.1) (by
    intro g h hr
    have h1 : g⁻¹ * h ∈ p449_B := QuotientGroup.leftRel_apply.mp hr
    have h2 : (g⁻¹ * h).1 = 0 := h1
    rw [p449_mul_fst, p449_inv_fst, p449_inv_snd] at h2
    have h3 : Real.exp (-g.2) * (h.1 - g.1) = 0 := by linarith only [h2]
    have h4 := (mul_eq_zero.mp h3).resolve_left (Real.exp_pos _).ne'
    show g.1 = h.1
    linarith only [h4])

theorem p449_phi_mk (g : p449_G) : p449_phi (QuotientGroup.mk g) = g.1 := rfl

theorem p449_phi_cont : Continuous p449_phi := by
  rw [(QuotientGroup.isQuotientMap_mk p449_B).continuous_iff]
  show Continuous (fun g : ℝ × ℝ => g.1)
  exact continuous_fst

theorem p449_phi_smul (a : p449_G) (x : p449_G ⧸ p449_B) :
    p449_phi (a • x) = a.1 + Real.exp a.2 * p449_phi x := by
  induction x using QuotientGroup.induction_on with
  | H g => rfl

theorem p449_mk_eq (g : p449_G) :
    (QuotientGroup.mk g : p449_G ⧸ p449_B) = QuotientGroup.mk (p449_mkG g.1 0) := by
  rw [QuotientGroup.eq]
  show -(Real.exp (-g.2) * g.1) + Real.exp (-g.2) * g.1 = 0
  exact neg_add_cancel _

theorem p449_compact : ∃ K : Set (p449_G ⧸ p449_B), IsCompact K ∧ p449_phi ⁻¹' Set.Icc 0 1 ⊆ K := by
  refine ⟨(fun b : ℝ => (QuotientGroup.mk (p449_mkG b 0) : p449_G ⧸ p449_B)) '' Set.Icc 0 1,
    isCompact_Icc.image ?_, ?_⟩
  · refine QuotientGroup.continuous_mk.comp ?_
    show Continuous (fun b : ℝ => ((b, 0) : ℝ × ℝ))
    fun_prop
  · intro x hx
    induction x using QuotientGroup.induction_on with
    | H g => exact ⟨g.1, hx, (p449_mk_eq g).symm⟩

-- MODULE 3: a G-invariant measure on G ⧸ B that is finite on compact sets is zero
theorem p449_zero [MeasurableSpace (p449_G ⧸ p449_B)] [BorelSpace (p449_G ⧸ p449_B)]
    (μ : MeasureTheory.Measure (p449_G ⧸ p449_B)) (hreg : MeasureTheory.Measure.Regular μ)
    (hinv : ∀ a : p449_G, ∀ s : Set (p449_G ⧸ p449_B), MeasurableSet s →
      μ ((fun x : p449_G ⧸ p449_B => a • x) ⁻¹' s) = μ s) : μ = 0 := by
  have hm : ∀ I : Set ℝ, MeasurableSet I → MeasurableSet (p449_phi ⁻¹' I) :=
    fun I hI => p449_phi_cont.measurable hI
  have key : ∀ (a : p449_G) (I J : Set ℝ), MeasurableSet I →
      (∀ u : ℝ, u ∈ J ↔ a.1 + Real.exp a.2 * u ∈ I) → μ (p449_phi ⁻¹' J) = μ (p449_phi ⁻¹' I) := by
    intro a I J hI hJ
    rw [← hinv a _ (hm I hI)]
    apply congrArg
    ext x
    show p449_phi x ∈ J ↔ p449_phi (a • x) ∈ I
    rw [p449_phi_smul]
    exact hJ _
  have e1 : μ (p449_phi ⁻¹' Set.Ico 0 1) = μ (p449_phi ⁻¹' Set.Ico 1 2) := by
    refine key (p449_mkG 1 0) (Set.Ico 1 2) (Set.Ico 0 1) measurableSet_Ico ?_
    intro u
    show u ∈ Set.Ico (0 : ℝ) 1 ↔ (1 : ℝ) + Real.exp 0 * u ∈ Set.Ico (1 : ℝ) 2
    rw [Real.exp_zero, one_mul, Set.mem_Ico, Set.mem_Ico]
    constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]
  have e2 : μ (p449_phi ⁻¹' Set.Ico 0 1) = μ (p449_phi ⁻¹' Set.Ico 0 2) := by
    refine key (p449_mkG 0 (Real.log 2)) (Set.Ico 0 2) (Set.Ico 0 1) measurableSet_Ico ?_
    intro u
    show u ∈ Set.Ico (0 : ℝ) 1 ↔ (0 : ℝ) + Real.exp (Real.log 2) * u ∈ Set.Ico (0 : ℝ) 2
    rw [Real.exp_log (by norm_num), zero_add, Set.mem_Ico, Set.mem_Ico]
    constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]
  have en : ∀ n : ℤ, μ (p449_phi ⁻¹' Set.Ico (n : ℝ) (n + 1)) = μ (p449_phi ⁻¹' Set.Ico 0 1) := by
    intro n
    refine key (p449_mkG (-(n : ℝ)) 0) (Set.Ico 0 1) (Set.Ico (n : ℝ) (n + 1)) measurableSet_Ico ?_
    intro u
    show u ∈ Set.Ico (n : ℝ) (n + 1) ↔ -(n : ℝ) + Real.exp 0 * u ∈ Set.Ico (0 : ℝ) 1
    rw [Real.exp_zero, one_mul, Set.mem_Ico, Set.mem_Ico]
    constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]
  have hdis : Disjoint (p449_phi ⁻¹' Set.Ico 0 1) (p449_phi ⁻¹' Set.Ico 1 2) := by
    refine Disjoint.preimage _ (Set.disjoint_left.mpr ?_)
    intro u h1 h2
    exact absurd h2.1 (not_le.mpr h1.2)
  have hsplit : μ (p449_phi ⁻¹' Set.Ico 0 2) = μ (p449_phi ⁻¹' Set.Ico 0 1) + μ (p449_phi ⁻¹' Set.Ico 1 2) := by
    rw [← MeasureTheory.measure_union hdis (hm _ measurableSet_Ico), ← Set.preimage_union,
      Set.Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)]
  have hfin : μ (p449_phi ⁻¹' Set.Ico 0 1) ≠ ⊤ := by
    obtain ⟨K, hK, hsub⟩ := p449_compact
    have _ := hreg
    exact (lt_of_le_of_lt (MeasureTheory.measure_mono ((Set.preimage_mono Set.Ico_subset_Icc_self).trans hsub))
      hK.measure_lt_top).ne
  have h0 : μ (p449_phi ⁻¹' Set.Ico 0 1) = 0 := by
    rw [← e2, ← e1] at hsplit
    exact (ENNReal.add_right_inj hfin).mp (hsplit.symm.trans (add_zero _).symm)
  have hcov : (Set.univ : Set (p449_G ⧸ p449_B)) = ⋃ n : ℤ, p449_phi ⁻¹' Set.Ico (n : ℝ) (n + 1) := by
    rw [← Set.preimage_iUnion, iUnion_Ico_intCast ℝ, Set.preimage_univ]
  rw [← MeasureTheory.Measure.measure_univ_eq_zero, hcov]
  refine MeasureTheory.measure_iUnion_null_iff.mpr ?_
  intro n
  rw [en n]
  exact h0

-- MODULE 4: the one-point quotient carries two invariant regular measures; conclusion
theorem p449_reg_sub {X : Type} [TopologicalSpace X] [Subsingleton X] [MeasurableSpace X]
    (ν : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure ν] : MeasureTheory.Measure.Regular ν := by
  refine { lt_top_of_isCompact := fun K _ => MeasureTheory.measure_lt_top ν K, outerRegular := ?_, innerRegular := ?_ }
  · intro A _ r hr
    exact ⟨A, Set.Subset.refl A, isOpen_discrete A, hr⟩
  · intro U _ r hr
    exact ⟨U, Set.Subset.refl U, Set.Subsingleton.isCompact Set.subsingleton_of_subsingleton, hr⟩

theorem p449_two : ∃ x y : OMA.S_mo_511530.InvariantRadon p449_G p449_B ⊤, x ≠ y := by
  let _ : MeasurableSpace (p449_G ⧸ (⊤ : Subgroup p449_G)) := borel _
  have _ : Subsingleton (p449_G ⧸ (⊤ : Subgroup p449_G)) := QuotientGroup.subsingleton_quotient_top
  have hinv : ∀ ν : MeasureTheory.Measure (p449_G ⧸ (⊤ : Subgroup p449_G)), ∀ a ∈ p449_B,
      ∀ s : Set (p449_G ⧸ (⊤ : Subgroup p449_G)), MeasurableSet s →
        ν ((fun x : p449_G ⧸ (⊤ : Subgroup p449_G) => a • x) ⁻¹' s) = ν s := by
    intro ν a _ s _
    apply congrArg
    ext x
    show a • x ∈ s ↔ x ∈ s
    rw [Subsingleton.elim (a • x) x]
  refine ⟨(Subtype.mk 0 ⟨p449_reg_sub 0, hinv 0⟩ : OMA.S_mo_511530.InvariantRadon p449_G p449_B ⊤),
    (Subtype.mk (MeasureTheory.Measure.dirac (QuotientGroup.mk 1)) ⟨p449_reg_sub _, hinv _⟩ :
      OMA.S_mo_511530.InvariantRadon p449_G p449_B ⊤), ?_⟩
  intro h
  have h2 : (0 : MeasureTheory.Measure (p449_G ⧸ (⊤ : Subgroup p449_G))) =
      MeasureTheory.Measure.dirac (QuotientGroup.mk 1) := congrArg Subtype.val h
  have h3 : (0 : MeasureTheory.Measure (p449_G ⧸ (⊤ : Subgroup p449_G))) Set.univ =
      MeasureTheory.Measure.dirac (QuotientGroup.mk (1 : p449_G) : p449_G ⧸ (⊤ : Subgroup p449_G)) Set.univ :=
    congrFun (congrArg DFunLike.coe h2) Set.univ
  rw [MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _), MeasureTheory.Measure.coe_zero, Pi.zero_apply] at h3
  exact zero_ne_one h3

theorem p449_one : ∀ x y : OMA.S_mo_511530.InvariantRadon p449_G ⊤ p449_B, x = y := by
  let _ : MeasurableSpace (p449_G ⧸ p449_B) := borel _
  have _ : BorelSpace (p449_G ⧸ p449_B) := ⟨rfl⟩
  have hz : ∀ x : OMA.S_mo_511530.InvariantRadon p449_G ⊤ p449_B, x.1 = 0 := by
    intro x
    exact p449_zero x.1 x.2.1 (fun a s hs => x.2.2 a (Subgroup.mem_top a) s hs)
  intro x y
  exact Subtype.ext ((hz x).trans (hz y).symm)

end Mo511530Corrected

open OMA.S_mo_511530 Mo511530Corrected MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511530.main) := by
  intro h
  obtain ⟨e⟩ := h p449_G ⊤ p449_B p449_closed_top p449_closed_B
  obtain ⟨x, y, hxy⟩ := p449_two
  exact hxy (e.symm.injective (p449_one _ _))
