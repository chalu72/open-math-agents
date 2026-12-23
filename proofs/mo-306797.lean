import OMAStatements.S_mo_306797

import Mathlib

/-!
# MathOverflow 306797 in positive weight: an oldform with a_p = 0 for all odd primes

Level N = 2, weight k = 4, f(z) = 8·E₄(2z), that is E₄ slashed by diag(2,1) (the factor 8 is Mathlib's normalisation of the
slash action). `ModularForm.translate` makes it a modular form for the conjugate of SL₂(ℤ) by diag(2,1), which contains
Γ₁(2). By the q-expansion of E₄ and the uniqueness of q-expansions, a_0 = 8, a_n = 0 for odd n and a_n = 1920·σ₃(n/2) for
even n > 0. So f ≠ 0 and p | a_p for every prime p ≥ 3.
-/

namespace Mo306797Changed
open OMA.S_mo_306797 CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups ModularForm Pointwise

open scoped MatrixGroups ModularForm Pointwise

/-- The matrix diag(2, 1). -/
noncomputable def oldMat : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 1] (by simp [Matrix.det_fin_two])

lemma oldMat_det : (oldMat.det : ℝ) = 2 := by
  simp [oldMat, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two]

lemma gamma1_two_le : ((Gamma1 2 : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) ≤
    ConjAct.toConjAct oldMat⁻¹ • (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) := by
  rintro _ ⟨γ, hγ, rfl⟩
  have hγ' := (Gamma1_mem 2 γ).1 hγ
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 2).1 hγ'.2.2
  have hdet := Matrix.det_fin_two γ.1
  rw [γ.2] at hdet
  push_cast at hc
  have hc' : ((γ 1 0 : ℤ) : ℝ) = 2 * (c : ℝ) := by exact_mod_cast hc
  have hS : (!![γ 0 0, 2 * γ 0 1; c, γ 1 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    rw [Matrix.det_fin_two_of]
    linear_combination -hdet + γ 0 1 * hc
  have key : ∀ (S : SL(2, ℤ)) (i j : Fin 2),
      (Matrix.SpecialLinearGroup.mapGL ℝ S : GL (Fin 2) ℝ) i j = ((S i j : ℤ) : ℝ) := by
    intro S i j
    simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  obtain ⟨S, h00, h01, h10, h11⟩ : ∃ S : SL(2, ℤ), S 0 0 = γ 0 0 ∧ S 0 1 = 2 * γ 0 1 ∧
      S 1 0 = c ∧ S 1 1 = γ 1 1 := ⟨⟨_, hS⟩, rfl, rfl, rfl, rfl⟩
  rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul]
  refine ⟨S, ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  change (Matrix.SpecialLinearGroup.mapGL ℝ S : GL (Fin 2) ℝ) * oldMat =
    oldMat * (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ)
  ext i j
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [key]
  fin_cases i <;> fin_cases j <;>
    simp [oldMat, Matrix.GeneralLinearGroup.mkOfDetNeZero, hc', h00, h01, h10, h11, mul_comm]

/-- The oldform 8 * E₄(2z) of weight 4 for Γ₁(2). -/
noncomputable def oldE : ModularForm (Gamma1 2) ((4 : ℕ) : ℤ) where
  toFun := ⇑(ModularForm.E (k := 4) (by norm_num)) ∣[((4 : ℕ) : ℤ)] oldMat
  slash_action_eq' γ hγ :=
    (ModularForm.translate (ModularForm.E (k := 4) (by norm_num)) oldMat).slash_action_eq' γ
      (gamma1_two_le hγ)
  holo' := (ModularForm.translate (ModularForm.E (k := 4) (by norm_num)) oldMat).holo'
  bdd_at_cusps' hc :=
    (ModularForm.translate (ModularForm.E (k := 4) (by norm_num)) oldMat).bdd_at_cusps'
      (hc.mono gamma1_two_le)

lemma oldMat_smul (τ : ℍ) : ((oldMat • τ : ℍ) : ℂ) = 2 * (τ : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [oldMat_det]; norm_num)]
  simp [oldMat, Matrix.GeneralLinearGroup.mkOfDetNeZero, UpperHalfPlane.num,
    UpperHalfPlane.denom]

lemma oldE_apply (τ : ℍ) :
    oldE τ = 8 * ModularForm.E (k := 4) (by norm_num) (oldMat • τ) := by
  change (⇑(ModularForm.E (k := 4) (by norm_num)) ∣[((4 : ℕ) : ℤ)] oldMat) τ = _
  have hd : UpperHalfPlane.denom oldMat τ = 1 := by
    simp [oldMat, Matrix.GeneralLinearGroup.mkOfDetNeZero, UpperHalfPlane.denom]
  have hs : UpperHalfPlane.σ oldMat = ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, if_pos (by rw [oldMat_det]; norm_num)]
  rw [ModularForm.slash_apply, hd, hs, oldMat_det]
  norm_num
  ring

/-- The coefficients of 8 * E₄(2z). -/
def oldA (n : ℕ) : ℤ :=
  if n % 2 = 1 then 0 else if n = 0 then 8 else 1920 * (ArithmeticFunction.sigma 3 (n / 2) : ℤ)

lemma oldA_two_mul (m : ℕ) : ((oldA (2 * m) : ℤ) : ℂ) =
    8 * (qExpansion 1 (ModularForm.E (k := 4) (by norm_num))).coeff m := by
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num) ⟨2, rfl⟩]
  have hb : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
  rw [oldA, if_neg (by omega), Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), hb]
  by_cases hm : m = 0
  · simp [hm]
  · rw [if_neg (by omega), if_neg hm]
    push_cast
    ring

lemma oldE_hasCoefficients : HasCoefficients oldE oldA := by
  intro n
  refine (ModularFormClass.qExpansion_coeff_unique (c := fun n => (oldA n : ℂ)) one_pos
    (by rw [CongruenceSubgroup.strictPeriods_Gamma1]; exact AddSubgroup.mem_zmultiples 1)
    (fun τ => ?_) n).symm
  have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun a b h => by
    simpa using h
  rw [← hinj.hasSum_iff]
  · have h := (ModularForm.hasSum_qExpansion (ModularForm.E (k := 4) (by norm_num)) one_pos
      one_mem_strictPeriods_SL (oldMat • τ)).mul_left 8
    rw [oldE_apply]
    refine h.congr_fun ?_
    intro m
    simp only [Function.comp_apply, smul_eq_mul, oldA_two_mul, pow_mul, oldMat_smul]
    rw [← mul_assoc]
    congr 2
    rw [Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  · intro x hx
    have : x % 2 = 1 := by
      by_contra h
      exact hx ⟨x / 2, by dsimp only; omega⟩
    simp [oldA, this]

lemma oldE_ne_zero : oldE ≠ 0 := by
  intro h
  have h0 := oldE_hasCoefficients 0
  rw [h, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero] at h0
  simp [oldA] at h0

end Mo306797Changed

open scoped MatrixGroups ModularForm Pointwise in
open OMA.S_mo_306797 Mo306797Changed CongruenceSubgroup UpperHalfPlane in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306797.main) := by
  intro h
  refine h 2 ((4 : ℕ) : ℤ) (by norm_num) (by norm_num)
    ⟨oldE, oldA, oldE_ne_zero, oldE_hasCoefficients, 3, fun p hp hpp => ?_⟩
  have h2 : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left (by omega)
  rw [oldA, if_pos h2]
  exact dvd_zero _
