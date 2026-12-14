import OMAStatements.S_mo_310937

import Mathlib

/-!
# MathOverflow 310937: ℂ[X₀, X₁] ⧸ (I + J) is the dual number algebra for the closed moment slice of ℂP¹

The map Xᵢ ↦ ε onto the dual numbers is surjective and its kernel is linearIdeal ⊔ monomialIdeal: X₀ - X₁ lies in
linearIdeal and X₀X₁ in monomialIdeal, and conversely both ideals are killed.
-/

namespace MO310937Corrected
open OMA.S_mo_310937

noncomputable def p76phi : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] DualNumber ℂ :=
  MvPolynomial.aeval fun _ => DualNumber.eps

noncomputable def p76psi : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval fun _ => Polynomial.X

theorem p76_phi_eq :
    p76phi = (Polynomial.aeval (DualNumber.eps : DualNumber ℂ)).comp p76psi := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [p76phi, p76psi]

theorem p76_eval_eq (z : ℂ) (f : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.eval (fun _ : Fin 2 => z) f = (p76psi f).eval z := by
  have h : (Polynomial.aeval z).comp p76psi = MvPolynomial.aeval (fun _ : Fin 2 => z) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [p76psi]
  have h2 := congrArg (fun F => F f) h
  simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at h2
  exact h2.symm

theorem p76_lin_le : linearIdeal ≤ RingHom.ker p76phi := by
  intro f hf
  rw [linearIdeal, Ideal.mem_iInf] at hf
  have h0 : p76psi f = 0 := by
    have : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
    apply Polynomial.funext
    intro z
    rw [← p76_eval_eq, Polynomial.eval_zero]
    exact RingHom.mem_ker.mp (hf z)
  rw [RingHom.mem_ker, p76_phi_eq, AlgHom.comp_apply, h0, map_zero]

theorem p76_mono_le : monomialIdeal ≤ RingHom.ker p76phi := by
  rw [monomialIdeal, Ideal.span_le]
  rintro f ⟨e, he, rfl⟩
  have h0 : 0 < e 0 := by
    have hm : (![1, 0] : Fin 2 → ℝ) ∈ positiveMomentSlice := by
      refine ⟨by simp, fun i => ?_⟩
      fin_cases i <;> simp
    have := he _ hm
    simp [Fin.sum_univ_two] at this
    exact_mod_cast this
  have h1 : 0 < e 1 := by
    have hm : (![0, 1] : Fin 2 → ℝ) ∈ positiveMomentSlice := by
      refine ⟨by simp, fun i => ?_⟩
      fin_cases i <;> simp
    have := he _ hm
    simp [Fin.sum_univ_two] at this
    exact_mod_cast this
  rw [SetLike.mem_coe, RingHom.mem_ker, p76phi, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, map_one, one_mul, ← pow_add]
  exact pow_eq_zero_of_le (by omega : 2 ≤ e 0 + e 1) (by rw [sq]; exact DualNumber.eps_mul_eps)

theorem p76_X_sub :
    (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ∈ linearIdeal := by
  rw [linearIdeal, Ideal.mem_iInf]
  intro z
  rw [RingHom.mem_ker]
  simp

theorem p76_X_mul :
    (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ∈ monomialIdeal := by
  apply Ideal.subset_span
  refine ⟨Finsupp.single 0 1 + Finsupp.single 1 1, ?_, ?_⟩
  · intro x hx
    have hx' : x 0 + x 1 = 1 ∧ ∀ i, 0 ≤ x i := hx
    simp [Fin.sum_univ_two]
    linarith [hx'.1]
  · rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]

theorem p76_ker : RingHom.ker p76phi = linearIdeal ⊔ monomialIdeal := by
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    have hX : Ideal.Quotient.mkₐ ℂ (linearIdeal ⊔ monomialIdeal) (MvPolynomial.X 0) =
        Ideal.Quotient.mkₐ ℂ (linearIdeal ⊔ monomialIdeal) (MvPolynomial.X 1) := by
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
      exact Ideal.mem_sup_left p76_X_sub
    have ht : Ideal.Quotient.mkₐ ℂ (linearIdeal ⊔ monomialIdeal) (MvPolynomial.X 0) *
        Ideal.Quotient.mkₐ ℂ (linearIdeal ⊔ monomialIdeal) (MvPolynomial.X 0) = 0 := by
      calc Ideal.Quotient.mkₐ ℂ (linearIdeal ⊔ monomialIdeal) (MvPolynomial.X 0) *
            Ideal.Quotient.mkₐ ℂ (linearIdeal ⊔ monomialIdeal) (MvPolynomial.X 0) =
          Ideal.Quotient.mkₐ ℂ (linearIdeal ⊔ monomialIdeal) (MvPolynomial.X 0) *
            Ideal.Quotient.mkₐ ℂ (linearIdeal ⊔ monomialIdeal) (MvPolynomial.X 1) := by
            rw [hX]
        _ = Ideal.Quotient.mkₐ ℂ (linearIdeal ⊔ monomialIdeal)
            (MvPolynomial.X 0 * MvPolynomial.X 1) := (map_mul _ _ _).symm
        _ = 0 := by
            rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.mem_sup_right p76_X_mul
    have hcomp : (DualNumber.lift ⟨(Algebra.ofId ℂ _,
        Ideal.Quotient.mkₐ ℂ (linearIdeal ⊔ monomialIdeal) (MvPolynomial.X 0)), ht,
        fun _ => Commute.all _ _⟩).comp p76phi =
        Ideal.Quotient.mkₐ ℂ (linearIdeal ⊔ monomialIdeal) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, p76phi, MvPolynomial.aeval_X, DualNumber.lift_apply_eps]
      fin_cases i
      · rfl
      · exact hX
    have hz : Ideal.Quotient.mkₐ ℂ (linearIdeal ⊔ monomialIdeal) f = 0 := by
      rw [← hcomp, AlgHom.comp_apply, hf, map_zero]
    rwa [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
  · exact sup_le p76_lin_le p76_mono_le

theorem p76_surj : Function.Surjective p76phi := by
  intro d
  refine ⟨MvPolynomial.C d.fst + MvPolynomial.C d.snd * MvPolynomial.X 0, ?_⟩
  simp only [p76phi, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
  ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

end MO310937Corrected

open OMA.S_mo_310937 MO310937Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_310937.main := by
  exact ⟨(Ideal.quotientEquivAlgOfEq ℂ p76_ker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective p76_surj)⟩
