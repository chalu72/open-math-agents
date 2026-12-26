import OMAStatements.S_mo_495234

import Mathlib

/-!
# W∞ ≤ D_W, with a strict gap on the circle for an atomless reference measure

First conjunct: a homeomorphism h with μ.map h = ν gives the coupling μ.map (x ↦ (x, h x)).

Strictness: φ(t) = (1 + t i)/√(1 + t²) parametrises a short arc at 1; ρ0 is Lebesgue measure on [0, 1/12] pushed
by φ, and ρ1, ρ2, ρ3 are its images under multiplication by i, -1, -i. γ = μ = 5ρ0 + ρ1 + 2ρ2 + 4ρ3 (a
probability measure without atoms) and ν is the image of μ under z ↦ -z, i.e. ν = 2ρ0 + 4ρ1 + 5ρ2 + ρ3.
W∞ ≤ 3/2: keep 2ρ0 + ρ1 + 2ρ2 + ρ3 in place, move 3ρ0 by i and 3ρ3 by -i (distance √2). D_W ≥ 8/5: a
homeomorphism g with μ.map g = ν maps the arc of ρ0 into the union of the four closed caps
C0 = {re ≥ 4/5}, C1 = {im ≥ 4/5}, C2 = {re ≤ -4/5}, C3 = {im ≤ -4/5}; the image is connected, so it lies in one
cap, and the mass 5/12 fits only into C2; a point of C0 moved into C2 moves by at least 8/5.
-/

namespace Mo495234Corrected
open OMA.S_mo_495234 MeasureTheory

/-- Any coupling (for the Borel sigma algebra of the product) bounds the infinity-Wasserstein distance. -/
theorem p400_winf_le {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ ν : MeasureTheory.Measure X)
    (π : @MeasureTheory.Measure (X × X) (borel (X × X)))
    (h1 : @MeasureTheory.Measure.map _ _ (borel (X × X)) _ Prod.fst π = μ)
    (h2 : @MeasureTheory.Measure.map _ _ (borel (X × X)) _ Prod.snd π = ν) :
    wassersteinInfinity μ ν ≤
      @essSup (X × X) ENNReal _ (borel (X × X)) (fun p : X × X => edist p.1 p.2) π := by
  unfold OMA.S_mo_495234.wassersteinInfinity
  exact iInf₂_le π ⟨h1, h2⟩

/-- The same for the product sigma algebra on a second countable Borel space. -/
theorem p400_winf_le' {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ ν : MeasureTheory.Measure X) (π : MeasureTheory.Measure (X × X))
    (h1 : π.map Prod.fst = μ) (h2 : π.map Prod.snd = ν) :
    wassersteinInfinity μ ν ≤ essSup (fun p : X × X => edist p.1 p.2) π := by
  have key : ∀ (m : MeasurableSpace (X × X)), m = borel (X × X) →
      ∀ π : @MeasureTheory.Measure (X × X) m,
      @MeasureTheory.Measure.map _ _ m _ Prod.fst π = μ →
      @MeasureTheory.Measure.map _ _ m _ Prod.snd π = ν →
      wassersteinInfinity μ ν ≤ @essSup _ ENNReal _ m (fun p : X × X => edist p.1 p.2) π := by
    intro m hm
    subst hm
    intro π h1 h2
    exact p400_winf_le μ ν π h1 h2
  exact key _ BorelSpace.measurable_eq π h1 h2

/-- First conjunct. -/
theorem p400_first (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : MeasureTheory.Measure X) : wassersteinInfinity μ ν ≤ homeomorphismDistance μ ν := by
  unfold OMA.S_mo_495234.homeomorphismDistance
  refine le_iInf fun h => le_iInf fun hh => ?_
  obtain ⟨-, hmap⟩ := hh
  let _ : MeasurableSpace (X × X) := borel (X × X)
  have _ : BorelSpace (X × X) := ⟨rfl⟩
  have hf : Measurable (fun x : X => (x, h x)) :=
    (continuous_id.prodMk h.continuous).measurable
  have h1 : (μ.map (fun x : X => (x, h x))).map Prod.fst = μ := by
    rw [MeasureTheory.Measure.map_map continuous_fst.measurable hf]
    exact MeasureTheory.Measure.map_id
  have h2 : (μ.map (fun x : X => (x, h x))).map Prod.snd = ν := by
    rw [MeasureTheory.Measure.map_map continuous_snd.measurable hf]
    exact hmap
  refine (p400_winf_le μ ν _ h1 h2).trans ?_
  refine essSup_le_of_ae_le _ ?_
  have hc : MeasurableSet {p : X × X | edist p.1 p.2 ≤ ⨆ x, edist (h x) x} :=
    (isClosed_le (continuous_fst.edist continuous_snd) continuous_const).measurableSet
  have : Filter.Eventually (fun p : X × X => edist p.1 p.2 ≤ ⨆ x, edist (h x) x)
      (MeasureTheory.ae (μ.map (fun x : X => (x, h x)))) := by
    rw [MeasureTheory.ae_map_iff hf.aemeasurable hc]
    refine Filter.Eventually.of_forall fun x => ?_
    show edist x (h x) ≤ ⨆ x, edist (h x) x
    rw [edist_comm]
    exact le_iSup (fun x => edist (h x) x) x
  exact this

/-! ### Geometry of the unit circle -/

theorem p400_normsq (z : UnitCircle) :
    (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
  have h := z.2
  rw [mem_sphere_zero_iff_norm] at h
  have h2 := Complex.sq_norm (z : ℂ)
  rw [h, Complex.normSq_apply] at h2
  linarith

theorem p400_mem (w : ℂ) (h : w.re * w.re + w.im * w.im = 1) : w ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h2 := Complex.sq_norm w
  rw [Complex.normSq_apply, h] at h2
  have h0 := norm_nonneg w
  have h3 : (‖w‖ - 1) * (‖w‖ + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 h3 with h4 | h4 <;> linarith

/-- Rotation by a quarter turn. -/
noncomputable def p400_rot : UnitCircle ≃ₜ UnitCircle where
  toFun z := ⟨Complex.I * z, p400_mem _ (by
    have := p400_normsq z
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, zero_add]
    linarith)⟩
  invFun z := ⟨-Complex.I * z, p400_mem _ (by
    have := p400_normsq z
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_sub, zero_add, neg_mul, neg_neg]
    linarith)⟩
  left_inv z := by
    apply Subtype.ext
    show -Complex.I * (Complex.I * (z : ℂ)) = z
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  right_inv z := by
    apply Subtype.ext
    show Complex.I * (-Complex.I * (z : ℂ)) = z
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _

/-- The antipodal map. -/
noncomputable def p400_neg : UnitCircle ≃ₜ UnitCircle where
  toFun z := ⟨-z, p400_mem _ (by
    have := p400_normsq z
    simp only [Complex.neg_re, Complex.neg_im, neg_mul_neg]
    linarith)⟩
  invFun z := ⟨-z, p400_mem _ (by
    have := p400_normsq z
    simp only [Complex.neg_re, Complex.neg_im, neg_mul_neg]
    linarith)⟩
  left_inv z := by
    apply Subtype.ext
    show - -(z : ℂ) = z
    rw [neg_neg]
  right_inv z := by
    apply Subtype.ext
    show - -(z : ℂ) = z
    rw [neg_neg]
  continuous_toFun := (continuous_subtype_val.neg).subtype_mk _
  continuous_invFun := (continuous_subtype_val.neg).subtype_mk _

theorem p400_rot_coe (z : UnitCircle) : ((p400_rot z : UnitCircle) : ℂ) = Complex.I * z := rfl
theorem p400_rot_symm_coe (z : UnitCircle) :
    ((p400_rot.symm z : UnitCircle) : ℂ) = -Complex.I * z := rfl
theorem p400_neg_coe (z : UnitCircle) : ((p400_neg z : UnitCircle) : ℂ) = -z := rfl

/-- The scaling factor of the parametrisation. -/
noncomputable def p400_c (t : ℝ) : ℝ := (Real.sqrt (1 + t ^ 2))⁻¹

theorem p400_c_pos (t : ℝ) : 0 < p400_c t :=
  inv_pos.2 (Real.sqrt_pos.2 (by positivity))

theorem p400_c_sq (t : ℝ) : p400_c t * p400_c t * (1 + t ^ 2) = 1 := by
  have h1 : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  unfold p400_c
  generalize Real.sqrt (1 + t ^ 2) = s at h1 h2
  rw [← h1]
  field_simp

theorem p400_c_cont : Continuous p400_c :=
  (Real.continuous_sqrt.comp (by fun_prop)).inv₀
    (fun t => (Real.sqrt_pos.2 (by positivity)).ne')

/-- The parametrisation `t ↦ (1 + t i) / sqrt (1 + t ^ 2)` of the right half of the circle. -/
noncomputable def p400_phi (t : ℝ) : UnitCircle :=
  ⟨(p400_c t : ℂ) * (1 + (t : ℂ) * Complex.I), p400_mem _ (by
    have := p400_c_sq t
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]
    linarith)⟩

theorem p400_phi_re (t : ℝ) : ((p400_phi t : UnitCircle) : ℂ).re = p400_c t := by
  show ((p400_c t : ℂ) * (1 + (t : ℂ) * Complex.I)).re = p400_c t
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]

theorem p400_phi_im (t : ℝ) : ((p400_phi t : UnitCircle) : ℂ).im = p400_c t * t := by
  show ((p400_c t : ℂ) * (1 + (t : ℂ) * Complex.I)).im = p400_c t * t
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add]

theorem p400_phi_cont : Continuous p400_phi := by
  refine Continuous.subtype_mk ?_ _
  exact (Complex.continuous_ofReal.comp p400_c_cont).mul
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))

theorem p400_phi_inj : Function.Injective p400_phi := by
  intro t s h
  have h1 : p400_c t = p400_c s := by rw [← p400_phi_re t, ← p400_phi_re s, h]
  have h2 : p400_c t * t = p400_c s * s := by rw [← p400_phi_im t, ← p400_phi_im s, h]
  rw [← h1] at h2
  exact mul_left_cancel₀ (p400_c_pos t).ne' h2

theorem p400_phi_re_ge (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1 / 12)) :
    4 / 5 ≤ ((p400_phi t : UnitCircle) : ℂ).re := by
  rw [p400_phi_re]
  have h1 := p400_c_sq t
  have h2 := p400_c_pos t
  obtain ⟨h3, h4⟩ := ht
  by_contra hlt
  rw [not_le] at hlt
  have h5 : p400_c t * p400_c t < 16 / 25 := by nlinarith
  have h6 : t ^ 2 ≤ 1 / 144 := by nlinarith
  nlinarith

/-! ### The measures -/

noncomputable def p400_lam : MeasureTheory.Measure ℝ :=
  (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc (0 : ℝ) (1 / 12))

noncomputable def p400_m : ENNReal := ENNReal.ofReal (1 / 12)

noncomputable def p400_rho0 : MeasureTheory.Measure UnitCircle := p400_lam.map p400_phi
noncomputable def p400_rho1 : MeasureTheory.Measure UnitCircle := p400_rho0.map p400_rot
noncomputable def p400_rho2 : MeasureTheory.Measure UnitCircle := p400_rho0.map p400_neg
noncomputable def p400_rho3 : MeasureTheory.Measure UnitCircle := p400_rho1.map p400_neg

noncomputable def p400_mu : MeasureTheory.Measure UnitCircle :=
  (5 : ENNReal) • p400_rho0 + p400_rho1 + (2 : ENNReal) • p400_rho2 + (4 : ENNReal) • p400_rho3

noncomputable def p400_nu : MeasureTheory.Measure UnitCircle :=
  (2 : ENNReal) • p400_rho0 + (4 : ENNReal) • p400_rho1 + (5 : ENNReal) • p400_rho2 + p400_rho3

theorem p400_m_ne_zero : p400_m ≠ 0 := by
  unfold p400_m
  exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'

theorem p400_m_ne_top : p400_m ≠ ⊤ := ENNReal.ofReal_ne_top

theorem p400_m_twelve : 12 * p400_m = 1 := by
  unfold p400_m
  rw [← ENNReal.ofReal_ofNat 12, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem p400_lam_univ : p400_lam Set.univ = p400_m := by
  unfold p400_lam p400_m
  rw [MeasureTheory.Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num

theorem p400_map_univ (ρ : MeasureTheory.Measure UnitCircle) (f : UnitCircle ≃ₜ UnitCircle) :
    (ρ.map f) Set.univ = ρ Set.univ := by
  rw [MeasureTheory.Measure.map_apply f.continuous.measurable MeasurableSet.univ, Set.preimage_univ]

theorem p400_rho0_univ : p400_rho0 Set.univ = p400_m := by
  unfold p400_rho0
  rw [MeasureTheory.Measure.map_apply p400_phi_cont.measurable MeasurableSet.univ,
    Set.preimage_univ, p400_lam_univ]

theorem p400_rho1_univ : p400_rho1 Set.univ = p400_m := by
  unfold p400_rho1
  rw [p400_map_univ, p400_rho0_univ]

theorem p400_rho2_univ : p400_rho2 Set.univ = p400_m := by
  unfold p400_rho2
  rw [p400_map_univ, p400_rho0_univ]

theorem p400_rho3_univ : p400_rho3 Set.univ = p400_m := by
  unfold p400_rho3
  rw [p400_map_univ, p400_rho1_univ]

theorem p400_rho_le (ρ : MeasureTheory.Measure UnitCircle) (h : ρ Set.univ = p400_m)
    (s : Set UnitCircle) : ρ s ≤ p400_m :=
  h ▸ MeasureTheory.measure_mono (Set.subset_univ s)

/-! ### No atoms -/

theorem p400_rho0_atom (x : UnitCircle) : p400_rho0 {x} = 0 := by
  unfold p400_rho0
  rw [MeasureTheory.Measure.map_apply p400_phi_cont.measurable (MeasurableSet.singleton x)]
  unfold p400_lam
  exact Set.Subsingleton.measure_zero (Set.subsingleton_singleton.preimage p400_phi_inj) _

theorem p400_map_atom (ρ : MeasureTheory.Measure UnitCircle) (h : ∀ x, ρ {x} = 0)
    (f : UnitCircle ≃ₜ UnitCircle) (x : UnitCircle) : (ρ.map f) {x} = 0 := by
  rw [MeasureTheory.Measure.map_apply f.continuous.measurable (MeasurableSet.singleton x)]
  have hs : (f ⁻¹' {x}) = {f.symm x} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hz
      rw [← hz, Homeomorph.symm_apply_apply]
    · intro hz
      rw [hz, Homeomorph.apply_symm_apply]
  rw [hs]
  exact h _

theorem p400_rho1_atom (x : UnitCircle) : p400_rho1 {x} = 0 :=
  p400_map_atom _ p400_rho0_atom _ x

theorem p400_rho2_atom (x : UnitCircle) : p400_rho2 {x} = 0 :=
  p400_map_atom _ p400_rho0_atom _ x

theorem p400_rho3_atom (x : UnitCircle) : p400_rho3 {x} = 0 :=
  p400_map_atom _ p400_rho1_atom _ x

theorem p400_mu_atom (x : UnitCircle) : p400_mu {x} = 0 := by
  unfold p400_mu
  rw [MeasureTheory.Measure.add_apply, MeasureTheory.Measure.add_apply,
    MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply,
    MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.smul_apply,
    p400_rho0_atom, p400_rho1_atom, p400_rho2_atom, p400_rho3_atom]
  simp only [smul_zero, add_zero]

theorem p400_mu_univ : p400_mu Set.univ = 1 := by
  unfold p400_mu
  rw [MeasureTheory.Measure.add_apply, MeasureTheory.Measure.add_apply,
    MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply,
    MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.smul_apply,
    p400_rho0_univ, p400_rho1_univ, p400_rho2_univ, p400_rho3_univ, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, ← p400_m_twelve]
  ring

/-! ### Push-forwards -/

theorem p400_neg_neg (ρ : MeasureTheory.Measure UnitCircle) :
    (ρ.map p400_neg).map p400_neg = ρ := by
  rw [MeasureTheory.Measure.map_map p400_neg.continuous.measurable p400_neg.continuous.measurable]
  have h : ((p400_neg : UnitCircle → UnitCircle) ∘ (p400_neg : UnitCircle → UnitCircle)) = id := by
    funext z
    exact p400_neg.left_inv z
  rw [h]
  exact MeasureTheory.Measure.map_id

theorem p400_rho3_rot : p400_rho3.map p400_rot.symm = p400_rho2 := by
  unfold p400_rho3 p400_rho2 p400_rho1
  rw [MeasureTheory.Measure.map_map p400_neg.continuous.measurable
      p400_rot.continuous.measurable,
    MeasureTheory.Measure.map_map p400_rot.symm.continuous.measurable
      (p400_neg.continuous.comp p400_rot.continuous).measurable]
  have h : ((p400_rot.symm : UnitCircle → UnitCircle) ∘
      ((p400_neg : UnitCircle → UnitCircle) ∘ (p400_rot : UnitCircle → UnitCircle))) = p400_neg := by
    funext z
    apply Subtype.ext
    show -Complex.I * (-(Complex.I * (z : ℂ))) = -(z : ℂ)
    linear_combination (z : ℂ) * Complex.I_mul_I
  rw [h]

theorem p400_mu_map : p400_mu.map p400_neg = p400_nu := by
  have hm : Measurable (p400_neg : UnitCircle → UnitCircle) := p400_neg.continuous.measurable
  have h0 : p400_rho0.map p400_neg = p400_rho2 := rfl
  have h1 : p400_rho1.map p400_neg = p400_rho3 := rfl
  have h2 : p400_rho2.map p400_neg = p400_rho0 := p400_neg_neg _
  have h3 : p400_rho3.map p400_neg = p400_rho1 := p400_neg_neg _
  unfold p400_mu p400_nu
  rw [MeasureTheory.Measure.map_add _ _ hm, MeasureTheory.Measure.map_add _ _ hm,
    MeasureTheory.Measure.map_add _ _ hm, MeasureTheory.Measure.map_smul,
    MeasureTheory.Measure.map_smul, MeasureTheory.Measure.map_smul, h0, h1, h2, h3]
  abel

theorem p400_ac1 : 
    MeasureTheory.Measure.AbsolutelyContinuous p400_mu p400_nu := by
  intro s hs
  unfold p400_nu at hs
  unfold p400_mu
  simp only [MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply, smul_eq_mul,
    add_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hs ⊢
  exact ⟨⟨⟨hs.1.1.1, hs.1.1.2⟩, hs.1.2⟩, hs.2⟩

theorem p400_ac2 : 
    MeasureTheory.Measure.AbsolutelyContinuous p400_nu p400_mu := by
  intro s hs
  unfold p400_mu at hs
  unfold p400_nu
  simp only [MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply, smul_eq_mul,
    add_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hs ⊢
  exact ⟨⟨⟨hs.1.1.1, hs.1.1.2⟩, hs.1.2⟩, hs.2⟩

/-! ### Four disjoint closed sets carrying the four pieces -/

def p400_C0 : Set UnitCircle := {z | 4 / 5 ≤ (z : ℂ).re}
def p400_C1 : Set UnitCircle := {z | 4 / 5 ≤ (z : ℂ).im}
def p400_C2 : Set UnitCircle := {z | (z : ℂ).re ≤ -(4 / 5)}
def p400_C3 : Set UnitCircle := {z | (z : ℂ).im ≤ -(4 / 5)}
def p400_S : Set UnitCircle := p400_C0 ∪ p400_C1 ∪ p400_C2 ∪ p400_C3

theorem p400_closed0 : IsClosed p400_C0 :=
  isClosed_le continuous_const (Complex.continuous_re.comp continuous_subtype_val)
theorem p400_closed1 : IsClosed p400_C1 :=
  isClosed_le continuous_const (Complex.continuous_im.comp continuous_subtype_val)
theorem p400_closed2 : IsClosed p400_C2 :=
  isClosed_le (Complex.continuous_re.comp continuous_subtype_val) continuous_const
theorem p400_closed3 : IsClosed p400_C3 :=
  isClosed_le (Complex.continuous_im.comp continuous_subtype_val) continuous_const
theorem p400_closedS : IsClosed p400_S :=
  ((p400_closed0.union p400_closed1).union p400_closed2).union p400_closed3

theorem p400_d01 (z : UnitCircle) (h0 : z ∈ p400_C0) : z ∉ p400_C1 := by
  intro h1
  have h := p400_normsq z
  have a : 4 / 5 ≤ (z : ℂ).re := h0
  have b : 4 / 5 ≤ (z : ℂ).im := h1
  nlinarith

theorem p400_d02 (z : UnitCircle) (h0 : z ∈ p400_C0) : z ∉ p400_C2 := by
  intro h1
  have a : 4 / 5 ≤ (z : ℂ).re := h0
  have b : (z : ℂ).re ≤ -(4 / 5) := h1
  linarith

theorem p400_d13 (z : UnitCircle) (h0 : z ∈ p400_C1) : z ∉ p400_C3 := by
  intro h1
  have a : 4 / 5 ≤ (z : ℂ).im := h0
  have b : (z : ℂ).im ≤ -(4 / 5) := h1
  linarith

theorem p400_d12 (z : UnitCircle) (h0 : z ∈ p400_C1) : z ∉ p400_C2 := by
  intro h1
  have h := p400_normsq z
  have a : 4 / 5 ≤ (z : ℂ).im := h0
  have b : (z : ℂ).re ≤ -(4 / 5) := h1
  have c : 16 / 25 ≤ (z : ℂ).re * (z : ℂ).re := by nlinarith
  nlinarith

theorem p400_d23 (z : UnitCircle) (h0 : z ∈ p400_C2) : z ∉ p400_C3 := by
  intro h1
  have h := p400_normsq z
  have a : (z : ℂ).re ≤ -(4 / 5) := h0
  have b : (z : ℂ).im ≤ -(4 / 5) := h1
  have c : 16 / 25 ≤ (z : ℂ).re * (z : ℂ).re := by nlinarith
  have d : 16 / 25 ≤ (z : ℂ).im * (z : ℂ).im := by nlinarith
  linarith

theorem p400_null_of (ρ : MeasureTheory.Measure UnitCircle) (C E : Set UnitCircle)
    (h : ρ Cᶜ = 0) (hE : ∀ z ∈ E, z ∉ C) : ρ E = 0 :=
  MeasureTheory.measure_mono_null (fun z hz => hE z hz) h

theorem p400_map_supp (ρ : MeasureTheory.Measure UnitCircle) (f : UnitCircle ≃ₜ UnitCircle)
    (A B : Set UnitCircle) (h : ρ Aᶜ = 0) (hB : IsClosed B) (hf : ∀ z ∈ A, f z ∈ B) :
    (ρ.map f) Bᶜ = 0 := by
  rw [MeasureTheory.Measure.map_apply f.continuous.measurable hB.isOpen_compl.measurableSet]
  exact MeasureTheory.measure_mono_null (fun z hz hzA => hz (hf z hzA)) h

theorem p400_supp0 : p400_rho0 p400_C0ᶜ = 0 := by
  unfold p400_rho0 p400_lam
  rw [MeasureTheory.Measure.map_apply p400_phi_cont.measurable
      p400_closed0.isOpen_compl.measurableSet,
    MeasureTheory.Measure.restrict_apply
      (p400_closed0.isOpen_compl.preimage p400_phi_cont).measurableSet]
  exact MeasureTheory.measure_mono_null (t := (∅ : Set ℝ))
    (fun t ht => (ht.1 (p400_phi_re_ge t ht.2)).elim) MeasureTheory.measure_empty

theorem p400_supp1 : p400_rho1 p400_C1ᶜ = 0 := by
  refine p400_map_supp _ p400_rot p400_C0 p400_C1 p400_supp0 p400_closed1 (fun z hz => ?_)
  have a : 4 / 5 ≤ (z : ℂ).re := hz
  show 4 / 5 ≤ ((p400_rot z : UnitCircle) : ℂ).im
  rw [p400_rot_coe]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  exact a

theorem p400_supp2 : p400_rho2 p400_C2ᶜ = 0 := by
  refine p400_map_supp _ p400_neg p400_C0 p400_C2 p400_supp0 p400_closed2 (fun z hz => ?_)
  have a : 4 / 5 ≤ (z : ℂ).re := hz
  show ((p400_neg z : UnitCircle) : ℂ).re ≤ -(4 / 5)
  rw [p400_neg_coe, Complex.neg_re]
  linarith

theorem p400_supp3 : p400_rho3 p400_C3ᶜ = 0 := by
  refine p400_map_supp _ p400_neg p400_C1 p400_C3 p400_supp1 p400_closed3 (fun z hz => ?_)
  have a : 4 / 5 ≤ (z : ℂ).im := hz
  show ((p400_neg z : UnitCircle) : ℂ).im ≤ -(4 / 5)
  rw [p400_neg_coe, Complex.neg_im]
  linarith

theorem p400_nu_S : p400_nu p400_Sᶜ = 0 := by
  have h0 : p400_rho0 p400_Sᶜ = 0 := MeasureTheory.measure_mono_null
    (Set.compl_subset_compl.2 (fun z hz => Or.inl (Or.inl (Or.inl hz)))) p400_supp0
  have h1 : p400_rho1 p400_Sᶜ = 0 := MeasureTheory.measure_mono_null
    (Set.compl_subset_compl.2 (fun z hz => Or.inl (Or.inl (Or.inr hz)))) p400_supp1
  have h2 : p400_rho2 p400_Sᶜ = 0 := MeasureTheory.measure_mono_null
    (Set.compl_subset_compl.2 (fun z hz => Or.inl (Or.inr hz))) p400_supp2
  have h3 : p400_rho3 p400_Sᶜ = 0 := MeasureTheory.measure_mono_null
    (Set.compl_subset_compl.2 (fun z hz => Or.inr hz)) p400_supp3
  unfold p400_nu
  rw [MeasureTheory.Measure.add_apply, MeasureTheory.Measure.add_apply,
    MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply,
    MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.smul_apply, h0, h1, h2, h3]
  simp only [smul_zero, add_zero]

theorem p400_nu_A : p400_nu (p400_C0 ∪ p400_C3) ≤ 3 * p400_m := by
  have h1 : p400_rho1 (p400_C0 ∪ p400_C3) = 0 := by
    refine p400_null_of _ p400_C1 _ p400_supp1 ?_
    rintro z (h | h) h'
    · exact p400_d01 z h h'
    · exact p400_d13 z h' h
  have h2 : p400_rho2 (p400_C0 ∪ p400_C3) = 0 := by
    refine p400_null_of _ p400_C2 _ p400_supp2 ?_
    rintro z (h | h) h'
    · exact p400_d02 z h h'
    · exact p400_d23 z h' h
  have h0 := p400_rho_le _ p400_rho0_univ (p400_C0 ∪ p400_C3)
  have h3 := p400_rho_le _ p400_rho3_univ (p400_C0 ∪ p400_C3)
  unfold p400_nu
  rw [MeasureTheory.Measure.add_apply, MeasureTheory.Measure.add_apply,
    MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply,
    MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.smul_apply, h1, h2, smul_zero,
    smul_zero, add_zero, add_zero, smul_eq_mul]
  calc 2 * p400_rho0 (p400_C0 ∪ p400_C3) + p400_rho3 (p400_C0 ∪ p400_C3)
      ≤ 2 * p400_m + p400_m := by gcongr
    _ = 3 * p400_m := by ring

theorem p400_nu_C1 : p400_nu p400_C1 ≤ 4 * p400_m := by
  have h0 : p400_rho0 p400_C1 = 0 :=
    p400_null_of _ p400_C0 _ p400_supp0 (fun z h h' => p400_d01 z h' h)
  have h2 : p400_rho2 p400_C1 = 0 :=
    p400_null_of _ p400_C2 _ p400_supp2 (fun z h h' => p400_d12 z h h')
  have h3 : p400_rho3 p400_C1 = 0 :=
    p400_null_of _ p400_C3 _ p400_supp3 (fun z h h' => p400_d13 z h h')
  have h1 := p400_rho_le _ p400_rho1_univ p400_C1
  unfold p400_nu
  rw [MeasureTheory.Measure.add_apply, MeasureTheory.Measure.add_apply,
    MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply,
    MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.smul_apply, h0, h2, h3, smul_zero,
    smul_zero, add_zero, add_zero, zero_add, smul_eq_mul]
  gcongr

/-! ### The coupling -/

theorem p400_graph_meas (f : UnitCircle → UnitCircle) (hf : Measurable f) :
    Measurable (fun z : UnitCircle => (z, f z)) :=
  measurable_id.prodMk hf

theorem p400_graph_fst (ρ : MeasureTheory.Measure UnitCircle) (f : UnitCircle → UnitCircle)
    (hf : Measurable f) : (ρ.map (fun z => (z, f z))).map Prod.fst = ρ := by
  rw [MeasureTheory.Measure.map_map measurable_fst (p400_graph_meas f hf)]
  exact MeasureTheory.Measure.map_id

theorem p400_graph_snd (ρ : MeasureTheory.Measure UnitCircle) (f : UnitCircle → UnitCircle)
    (hf : Measurable f) : (ρ.map (fun z => (z, f z))).map Prod.snd = ρ.map f := by
  rw [MeasureTheory.Measure.map_map measurable_snd (p400_graph_meas f hf)]
  rfl

theorem p400_diag_meas : Measurable (fun z : UnitCircle => (z, z)) :=
  measurable_id.prodMk measurable_id

theorem p400_diag_fst (ρ : MeasureTheory.Measure UnitCircle) :
    (ρ.map (fun z => (z, z))).map Prod.fst = ρ := by
  rw [MeasureTheory.Measure.map_map measurable_fst p400_diag_meas]
  exact MeasureTheory.Measure.map_id

theorem p400_diag_snd (ρ : MeasureTheory.Measure UnitCircle) :
    (ρ.map (fun z => (z, z))).map Prod.snd = ρ := by
  rw [MeasureTheory.Measure.map_map measurable_snd p400_diag_meas]
  exact MeasureTheory.Measure.map_id

noncomputable def p400_pi : MeasureTheory.Measure (UnitCircle × UnitCircle) :=
  ((2 : ENNReal) • p400_rho0 + p400_rho1 + (2 : ENNReal) • p400_rho2 + p400_rho3).map
      (fun z => (z, z))
    + (3 : ENNReal) • p400_rho0.map (fun z => (z, p400_rot z))
    + (3 : ENNReal) • p400_rho3.map (fun z => (z, p400_rot.symm z))

theorem p400_pi_fst : p400_pi.map Prod.fst = p400_mu := by
  unfold p400_pi p400_mu
  rw [MeasureTheory.Measure.map_add _ _ measurable_fst,
    MeasureTheory.Measure.map_add _ _ measurable_fst, MeasureTheory.Measure.map_smul,
    MeasureTheory.Measure.map_smul, p400_diag_fst,
    p400_graph_fst _ _ p400_rot.continuous.measurable,
    p400_graph_fst _ _ p400_rot.symm.continuous.measurable,
    show (5 : ENNReal) = 2 + 3 by norm_num, show (4 : ENNReal) = 1 + 3 by norm_num,
    add_smul, add_smul, one_smul]
  abel

theorem p400_pi_snd : p400_pi.map Prod.snd = p400_nu := by
  have h1 : p400_rho0.map p400_rot = p400_rho1 := rfl
  unfold p400_pi p400_nu
  rw [MeasureTheory.Measure.map_add _ _ measurable_snd,
    MeasureTheory.Measure.map_add _ _ measurable_snd, MeasureTheory.Measure.map_smul,
    MeasureTheory.Measure.map_smul, p400_diag_snd,
    p400_graph_snd _ _ p400_rot.continuous.measurable,
    p400_graph_snd _ _ p400_rot.symm.continuous.measurable, h1, p400_rho3_rot,
    show (5 : ENNReal) = 2 + 3 by norm_num, show (4 : ENNReal) = 1 + 3 by norm_num,
    add_smul, add_smul, one_smul]
  abel

theorem p400_dist_le (z w : UnitCircle) (h : ‖(z : ℂ) - (w : ℂ)‖ ≤ 3 / 2) :
    edist z w ≤ ENNReal.ofReal (3 / 2) := by
  rw [Subtype.edist_eq, edist_dist, Complex.dist_eq]
  exact ENNReal.ofReal_le_ofReal h

theorem p400_norm_rot (z : UnitCircle) : ‖(z : ℂ) - Complex.I * (z : ℂ)‖ ≤ 3 / 2 := by
  have h := Complex.sq_norm ((z : ℂ) - Complex.I * (z : ℂ))
  rw [Complex.normSq_apply] at h
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_sub, zero_add] at h
  have h1 := p400_normsq z
  have h2 := norm_nonneg ((z : ℂ) - Complex.I * (z : ℂ))
  by_contra hc
  rw [not_le] at hc
  nlinarith

theorem p400_norm_rot_symm (z : UnitCircle) : ‖(z : ℂ) - -Complex.I * (z : ℂ)‖ ≤ 3 / 2 := by
  rw [neg_mul]
  have h := Complex.sq_norm ((z : ℂ) - -(Complex.I * (z : ℂ)))
  rw [Complex.normSq_apply] at h
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add,
    neg_neg] at h
  have h1 := p400_normsq z
  have h2 := norm_nonneg ((z : ℂ) - -(Complex.I * (z : ℂ)))
  by_contra hc
  rw [not_le] at hc
  nlinarith

theorem p400_pi_cost :
    essSup (fun p : UnitCircle × UnitCircle => edist p.1 p.2) p400_pi ≤ ENNReal.ofReal (3 / 2) := by
  refine essSup_le_of_ae_le _ ?_
  have hD : MeasurableSet
      {p : UnitCircle × UnitCircle | edist p.1 p.2 ≤ ENNReal.ofReal (3 / 2)} :=
    (isClosed_le (continuous_fst.edist continuous_snd) continuous_const).measurableSet
  have key : Filter.Eventually
      (fun p : UnitCircle × UnitCircle => edist p.1 p.2 ≤ ENNReal.ofReal (3 / 2))
      (MeasureTheory.ae p400_pi) := by
    unfold p400_pi
    rw [MeasureTheory.ae_add_measure_iff, MeasureTheory.ae_add_measure_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [MeasureTheory.ae_map_iff p400_diag_meas.aemeasurable hD]
      refine Filter.Eventually.of_forall fun z => ?_
      show edist z z ≤ ENNReal.ofReal (3 / 2)
      rw [edist_self]
      exact bot_le
    · refine MeasureTheory.Measure.ae_smul_measure ?_ _
      rw [MeasureTheory.ae_map_iff
        (p400_graph_meas _ p400_rot.continuous.measurable).aemeasurable hD]
      exact Filter.Eventually.of_forall fun z => p400_dist_le z (p400_rot z) (p400_norm_rot z)
    · refine MeasureTheory.Measure.ae_smul_measure ?_ _
      rw [MeasureTheory.ae_map_iff
        (p400_graph_meas _ p400_rot.symm.continuous.measurable).aemeasurable hD]
      exact Filter.Eventually.of_forall fun z =>
        p400_dist_le z (p400_rot.symm z) (p400_norm_rot_symm z)
  exact key

/-! ### Homeomorphisms cannot split the first arc -/

theorem p400_split {K A B : Set UnitCircle} (hK : IsPreconnected K) (hsub : K ⊆ A ∪ B)
    (hA : IsClosed A) (hB : IsClosed B) (hAB : ∀ z ∈ A, z ∉ B) : K ⊆ A ∨ K ⊆ B := by
  by_contra h
  rw [not_or, Set.not_subset, Set.not_subset] at h
  obtain ⟨⟨x, hxK, hxA⟩, ⟨y, hyK, hyB⟩⟩ := h
  have hxB : x ∈ B := (hsub hxK).resolve_left hxA
  have hyA : y ∈ A := (hsub hyK).resolve_right hyB
  obtain ⟨z, -, hzA, hzB⟩ :=
    isPreconnected_closed_iff.1 hK A B hA hB hsub ⟨y, hyK, hyA⟩ ⟨x, hxK, hxB⟩
  exact hAB z hzA hzB

theorem p400_mu_ge (s : Set UnitCircle) : 5 * p400_rho0 s ≤ p400_mu s := by
  unfold p400_mu
  rw [MeasureTheory.Measure.add_apply, MeasureTheory.Measure.add_apply,
    MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply, smul_eq_mul]
  exact le_add_right (le_add_right le_self_add)

theorem p400_pos (U : Set UnitCircle) (hU : IsOpen U) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 12)) (htU : p400_phi t ∈ U) : 0 < p400_mu U := by
  have h1 : 0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ)
      (p400_phi ⁻¹' U ∩ Set.Ioo (0 : ℝ) (1 / 12)) := by
    refine IsOpen.measure_pos _ ((hU.preimage p400_phi_cont).inter isOpen_Ioo) ?_
    have hcl : t ∈ closure (Set.Ioo (0 : ℝ) (1 / 12)) := by
      rw [closure_Ioo (by norm_num)]
      exact ht
    obtain ⟨s, hs1, hs2⟩ := mem_closure_iff.1 hcl _ (hU.preimage p400_phi_cont) htU
    exact ⟨s, hs1, hs2⟩
  have h2 : (MeasureTheory.volume : MeasureTheory.Measure ℝ)
      (p400_phi ⁻¹' U ∩ Set.Ioo (0 : ℝ) (1 / 12)) ≤ p400_rho0 U := by
    unfold p400_rho0 p400_lam
    rw [MeasureTheory.Measure.map_apply p400_phi_cont.measurable hU.measurableSet,
      MeasureTheory.Measure.restrict_apply (hU.preimage p400_phi_cont).measurableSet]
    exact MeasureTheory.measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Icc_self)
  have h3 := p400_mu_ge U
  have h4 : p400_rho0 U ≤ 5 * p400_rho0 U := le_mul_of_one_le_left bot_le (by norm_num)
  exact lt_of_lt_of_le h1 (h2.trans (h4.trans h3))

theorem p400_inS (g : UnitCircle ≃ₜ UnitCircle) (hg : p400_mu.map g = p400_nu) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 12)) : g (p400_phi t) ∈ p400_S := by
  by_contra hx
  have hSc : IsOpen p400_Sᶜ := p400_closedS.isOpen_compl
  have h0 : p400_mu (g ⁻¹' p400_Sᶜ) = 0 := by
    rw [← MeasureTheory.Measure.map_apply g.continuous.measurable hSc.measurableSet, hg]
    exact p400_nu_S
  exact (p400_pos _ (hSc.preimage g.continuous) t ht hx).ne' h0

theorem p400_mass (g : UnitCircle ≃ₜ UnitCircle) (hg : p400_mu.map g = p400_nu)
    (C : Set UnitCircle) (hC : IsClosed C)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 12), g (p400_phi t) ∈ C) : 5 * p400_m ≤ p400_nu C := by
  rw [← hg, MeasureTheory.Measure.map_apply g.continuous.measurable hC.measurableSet]
  refine le_trans ?_ (p400_mu_ge _)
  have hv : (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.Icc (0 : ℝ) (1 / 12))
      = ENNReal.ofReal (1 / 12) := by
    rw [Real.volume_Icc]
    norm_num
  have hle : p400_m ≤ p400_rho0 (g ⁻¹' C) := by
    unfold p400_rho0 p400_lam p400_m
    rw [MeasureTheory.Measure.map_apply p400_phi_cont.measurable
        (hC.preimage g.continuous).measurableSet,
      MeasureTheory.Measure.restrict_apply
        ((hC.preimage g.continuous).preimage p400_phi_cont).measurableSet, ← hv]
    exact MeasureTheory.measure_mono (fun t ht => ⟨h t ht, ht⟩)
  gcongr

theorem p400_no {a b : ENNReal} (h : a * p400_m ≤ b * p400_m) (hab : b < a) : False :=
  absurd ((ENNReal.mul_le_mul_iff_left p400_m_ne_zero p400_m_ne_top).1 h) (not_le.2 hab)

theorem p400_far (g : UnitCircle ≃ₜ UnitCircle) (hg : p400_mu.map g = p400_nu) :
    g (p400_phi 0) ∈ p400_C2 := by
  have hK : IsPreconnected (g '' (p400_phi '' Set.Icc (0 : ℝ) (1 / 12))) :=
    (isPreconnected_Icc.image _ p400_phi_cont.continuousOn).image _ g.continuous.continuousOn
  have hsub : g '' (p400_phi '' Set.Icc (0 : ℝ) (1 / 12)) ⊆
      (p400_C0 ∪ p400_C3) ∪ (p400_C1 ∪ p400_C2) := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rcases p400_inS g hg t ht with ((h | h) | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inr h)
  have hall : ∀ C : Set UnitCircle, g '' (p400_phi '' Set.Icc (0 : ℝ) (1 / 12)) ⊆ C →
      ∀ t ∈ Set.Icc (0 : ℝ) (1 / 12), g (p400_phi t) ∈ C :=
    fun C hC t ht => hC ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  have hAB : ∀ z ∈ p400_C0 ∪ p400_C3, z ∉ p400_C1 ∪ p400_C2 := by
    rintro z (h | h) (h' | h')
    · exact p400_d01 z h h'
    · exact p400_d02 z h h'
    · exact p400_d13 z h' h
    · exact p400_d23 z h' h
  rcases p400_split hK hsub (p400_closed0.union p400_closed3)
    (p400_closed1.union p400_closed2) hAB with h | h
  · exfalso
    exact p400_no ((p400_mass g hg _ (p400_closed0.union p400_closed3) (hall _ h)).trans
      p400_nu_A) (by norm_num)
  · rcases p400_split hK h p400_closed1 p400_closed2 p400_d12 with h' | h'
    · exfalso
      exact p400_no ((p400_mass g hg _ p400_closed1 (hall _ h')).trans p400_nu_C1)
        (by norm_num)
    · exact hall _ h' 0 ⟨le_refl _, by norm_num⟩

theorem p400_lower : ENNReal.ofReal (8 / 5) ≤ homeomorphismDistance p400_mu p400_nu := by
  unfold OMA.S_mo_495234.homeomorphismDistance
  refine le_iInf fun g => le_iInf fun hg => ?_
  have h2 : ((g (p400_phi 0) : UnitCircle) : ℂ).re ≤ -(4 / 5) := p400_far g hg.2
  have h0 := p400_phi_re_ge 0 ⟨le_refl _, by norm_num⟩
  refine le_trans ?_ (le_iSup (fun x => edist (g x) x) (p400_phi 0))
  rw [Subtype.edist_eq, edist_dist, Complex.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  have h3 := Complex.abs_re_le_norm
    (((g (p400_phi 0) : UnitCircle) : ℂ) - ((p400_phi 0 : UnitCircle) : ℂ))
  rw [Complex.sub_re] at h3
  have h4 := neg_le_abs
    (((g (p400_phi 0) : UnitCircle) : ℂ).re - ((p400_phi 0 : UnitCircle) : ℂ).re)
  linarith

end Mo495234Corrected

open OMA.S_mo_495234 Mo495234Corrected MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_495234.main := by
  refine ⟨fun X _ _ _ γ μ ν _ _ _ => p400_first X μ ν, p400_mu, p400_mu, p400_nu,
    ⟨p400_mu_univ⟩, ⟨p400_mu_atom⟩,
    ⟨Homeomorph.refl _, ⟨Set.univ, isCompact_univ, fun x hx => absurd trivial hx⟩,
      MeasureTheory.Measure.map_id⟩,
    ⟨p400_neg, ⟨Set.univ, isCompact_univ, fun x hx => absurd trivial hx⟩, p400_mu_map⟩,
    p400_ac1, p400_ac2, ?_⟩
  calc wassersteinInfinity p400_mu p400_nu
      ≤ essSup (fun p : UnitCircle × UnitCircle => edist p.1 p.2) p400_pi :=
        p400_winf_le' _ _ p400_pi p400_pi_fst p400_pi_snd
    _ ≤ ENNReal.ofReal (3 / 2) := p400_pi_cost
    _ < ENNReal.ofReal (8 / 5) := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
    _ ≤ homeomorphismDistance p400_mu p400_nu := p400_lower
