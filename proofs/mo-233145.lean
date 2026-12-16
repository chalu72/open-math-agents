import OMAStatements.S_mo_233145

import Mathlib

/-!
# MathOverflow 233145: in characteristic zero the tensor square of a representation of a finite group is semisimple

Maschke's theorem by averaging a linear projection.
-/

namespace MO233145Corrected
open OMA.S_mo_233145

theorem p116_maschke (k G M : Type) [Field k] [CharZero k] [Group G] [Fintype G]
    [AddCommGroup M] [Module k M] (ρ : G →* (M →ₗ[k] M)) (W : Submodule k M)
    (hW : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W) :
    ∃ U : Submodule k M, (∀ g : G, ∀ v ∈ U, ρ g v ∈ U) ∧ IsCompl W U := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype W)
  have hπ' : ∀ w : W, π (w : M) = w := fun w => LinearMap.congr_fun hπ w
  have hρ : ∀ g h : G, ∀ x : M, ρ g (ρ h x) = ρ (g * h) x := fun g h x => by
    rw [map_mul, Module.End.mul_apply]
  let q : M →ₗ[k] M := W.subtype ∘ₗ π
  have hqW : ∀ x, q x ∈ W := fun x => (π x).2
  have hqid : ∀ x ∈ W, q x = x := fun x hx => by
    show ((π x : W) : M) = x
    rw [show x = ((⟨x, hx⟩ : W) : M) from rfl, hπ']
  let T : M →ₗ[k] M := ∑ g : G, (ρ g) ∘ₗ q ∘ₗ (ρ g⁻¹)
  have hT : ∀ x, T x = ∑ g : G, ρ g (q (ρ g⁻¹ x)) := fun x => by
    simp only [T, LinearMap.sum_apply, LinearMap.comp_apply]
  have hcard : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let P : M →ₗ[k] M := (Fintype.card G : k)⁻¹ • T
  have hPW : ∀ x, P x ∈ W := fun x => by
    show (Fintype.card G : k)⁻¹ • T x ∈ W
    rw [hT]
    exact W.smul_mem _ (W.sum_mem fun g _ => hW g _ (hqW _))
  have hPid : ∀ x ∈ W, P x = x := fun x hx => by
    show (Fintype.card G : k)⁻¹ • T x = x
    have h1 : ∀ g : G, ρ g (q (ρ g⁻¹ x)) = x := fun g => by
      rw [hqid _ (hW _ _ hx), hρ, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [hT, Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  have hPeq : ∀ h : G, ∀ x, P (ρ h x) = ρ h (P x) := fun h x => by
    show (Fintype.card G : k)⁻¹ • T (ρ h x) = ρ h ((Fintype.card G : k)⁻¹ • T x)
    rw [map_smul, hT, hT, map_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft h)]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Equiv.coe_mulLeft]
    rw [hρ (h * g)⁻¹ h x, show (h * g)⁻¹ * h = g⁻¹ by group, ← hρ h g]
  let f : M →ₗ[k] W := P.codRestrict W hPW
  have hf : ∀ w : W, f w = w := fun w => Subtype.ext (hPid w w.2)
  refine ⟨LinearMap.ker f, fun g v hv => ?_, LinearMap.isCompl_of_proj hf⟩
  rw [LinearMap.mem_ker] at hv ⊢
  have hv' : P v = 0 := congrArg Subtype.val hv
  apply Subtype.ext
  show P (ρ g v) = 0
  rw [hPeq, hv', map_zero]

end MO233145Corrected

open OMA.S_mo_233145 MO233145Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_233145.main := by
  intro k _ _ G _ _ V _ _ _ ρ _ W hW
  exact p116_maschke k G (TensorProduct k V V) (tensorRep k G V V ρ ρ) W hW
