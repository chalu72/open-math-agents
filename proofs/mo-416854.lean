import OMAStatements.S_mo_416854

import Mathlib

/-!
# MathOverflow 416854 with a nontrivial γ

k = ℚ and A = the monoid algebra of the two-element monoid {1, z} with z·z = z (`MonoidAlgebra ℚ (ZMod 2)`, multiplicative
monoid of ZMod 2, z = 0), a bialgebra in which 1 and z are group-like; it is not a Hopf algebra. γ is the algebra character
with γ(1) = 1, γ(z) = 0, and D(a) = a − γ(a)·1. Then slice γ a = γ(a)·1, the twisted Leibniz rule is the identity
ab − γ(a)γ(b) = (a − γ(a))b + γ(a)(b − γ(b)), and both sides of P_γ are 0 because γ∘D = 0.
-/

namespace Mo416854Corrected
open OMA.S_mo_416854

/-- The character of the monoid algebra of the two-element monoid `(ZMod 2, *)`
sending the unit to 1 and the idempotent to 0. -/
noncomputable def p174Char : MonoidAlgebra ℚ (ZMod 2) →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ (ZMod 2)
    { toFun := fun m => if m = 1 then 1 else 0
      map_one' := by simp
      map_mul' := by
        intro x y
        have h : ∀ x y : ZMod 2, x * y = 1 ↔ (x = 1 ∧ y = 1) := by decide
        by_cases hx : x = 1 <;> by_cases hy : y = 1 <;> simp [h, hx, hy] }

theorem p174Char_single (m : ZMod 2) (r : ℚ) :
    p174Char (MonoidAlgebra.single m r) = if m = 1 then r else 0 := by
  unfold p174Char
  rw [MonoidAlgebra.lift_single]
  simp

theorem p174_slice_single (g : MonoidAlgebra ℚ (ZMod 2) →ₗ[ℚ] ℚ) (m : ZMod 2) (r : ℚ) :
    slice g (MonoidAlgebra.single m r)
      = g (MonoidAlgebra.single m r) • MonoidAlgebra.single m (1 : ℚ) := by
  have h1 : MonoidAlgebra.single m r = r • MonoidAlgebra.single m (1 : ℚ) := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have h2 : slice g (MonoidAlgebra.single m 1)
      = g (MonoidAlgebra.single m 1) • MonoidAlgebra.single m (1 : ℚ) := by
    change TensorProduct.lid ℚ (MonoidAlgebra ℚ (ZMod 2))
      (TensorProduct.map g LinearMap.id (Coalgebra.comul (MonoidAlgebra.single m (1 : ℚ)))) = _
    rw [(MonoidAlgebra.isGroupLikeElem_single_one (R := ℚ) (A := ℚ) m).comul_eq_tmul_self,
      TensorProduct.map_tmul, TensorProduct.lid_tmul, LinearMap.id_apply]
  rw [h1, map_smul, map_smul, h2, smul_assoc]

/-- The slice of the character is the scalar projection `a ↦ γ(a) 1`. -/
theorem p174_slice_char (a : MonoidAlgebra ℚ (ZMod 2)) :
    slice p174Char.toLinearMap a
      = algebraMap ℚ (MonoidAlgebra ℚ (ZMod 2)) (p174Char a) := by
  have h : slice p174Char.toLinearMap
      = (Algebra.linearMap ℚ (MonoidAlgebra ℚ (ZMod 2))).comp p174Char.toLinearMap := by
    refine MonoidAlgebra.lhom_ext' fun m => LinearMap.ext fun r => ?_
    change slice p174Char.toLinearMap (MonoidAlgebra.single m r)
      = algebraMap ℚ (MonoidAlgebra ℚ (ZMod 2)) (p174Char (MonoidAlgebra.single m r))
    rw [p174_slice_single, AlgHom.toLinearMap_apply, p174Char_single, Algebra.algebraMap_eq_smul_one]
    by_cases hm : m = 1
    · subst hm
      rfl
    · rw [if_neg hm, zero_smul, zero_smul]
  exact LinearMap.congr_fun h a

/-- The twisted derivation `D(a) = a - γ(a) 1`. -/
noncomputable def p174D : MonoidAlgebra ℚ (ZMod 2) →ₗ[ℚ] MonoidAlgebra ℚ (ZMod 2) :=
  LinearMap.id - (Algebra.linearMap ℚ (MonoidAlgebra ℚ (ZMod 2))).comp p174Char.toLinearMap

theorem p174D_apply (a : MonoidAlgebra ℚ (ZMod 2)) :
    p174D a = a - algebraMap ℚ (MonoidAlgebra ℚ (ZMod 2)) (p174Char a) := rfl

theorem p174Char_algebraMap (r : ℚ) :
    p174Char (algebraMap ℚ (MonoidAlgebra ℚ (ZMod 2)) r) = r := p174Char.commutes r

theorem p174Char_comp_D : p174Char.toLinearMap.comp p174D = 0 := by
  refine LinearMap.ext fun a => ?_
  change p174Char (p174D a) = 0
  rw [p174D_apply, map_sub, p174Char_algebraMap, sub_self]

theorem p174_slice_zero (a : MonoidAlgebra ℚ (ZMod 2)) :
    slice (0 : MonoidAlgebra ℚ (ZMod 2) →ₗ[ℚ] ℚ) a = 0 := by
  unfold slice
  simp

end Mo416854Corrected

open OMA.S_mo_416854 Mo416854Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_416854.main := by
  refine ⟨ℚ, MonoidAlgebra ℚ (ZMod 2), inferInstance, inferInstance,
    MonoidAlgebra.instBialgebra ℚ ℚ (ZMod 2), p174Char.toLinearMap, p174D, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 : p174Char (MonoidAlgebra.single 1 1) = 0 := LinearMap.congr_fun h _
    rw [p174Char_single, if_pos rfl] at h1
    exact one_ne_zero h1
  · intro h
    have h1 : p174Char (MonoidAlgebra.single 0 1)
        = Coalgebra.counit (R := ℚ) (MonoidAlgebra.single (0 : ZMod 2) (1 : ℚ)) :=
      LinearMap.congr_fun h _
    rw [p174Char_single, if_neg (by decide), MonoidAlgebra.counit_single] at h1
    simp at h1
  · intro a
    change p174Char (slice p174Char.toLinearMap a) = p174Char a
    rw [p174_slice_char, p174Char_algebraMap]
  · intro a b
    rw [p174_slice_char, p174D_apply, p174D_apply, p174D_apply, map_mul, map_mul]
    noncomm_ring
  · intro a
    rw [p174Char_comp_D, p174_slice_zero, map_zero, p174_slice_char, p174D_apply,
      p174Char_algebraMap, sub_self]
  · intro h
    have h1 : p174D (MonoidAlgebra.single 0 1) = 0 := by rw [h]; rfl
    rw [p174D_apply, p174Char_single, if_neg (by decide), map_zero, sub_zero] at h1
    have h2 := congrArg (Coalgebra.counit (R := ℚ)) h1
    rw [MonoidAlgebra.counit_single, map_zero] at h2
    simp at h2
