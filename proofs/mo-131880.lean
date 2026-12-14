import OMAStatements.S_mo_131880

import Mathlib

/-!
# MathOverflow 131880: the abelianization of ⟨s, t | (st)² = s³ = t⁴⟩ has 2 elements

An explicit bijection with `Multiplicative (ZMod 2)`.
-/

namespace MO131880Corrected
open OMA.S_mo_131880

/-- The generators of the presentation: s goes to 1 and t to the generator of Z/2. -/
def p107f (i : Fin 2) : Multiplicative (ZMod 2) :=
  if i = 0 then 1 else Multiplicative.ofAdd 1

theorem p107f_rels : ∀ r ∈ rels, FreeGroup.lift p107f r = 1 := by
  intro r hr
  rcases hr with rfl | rfl
  · simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of]
    decide
  · simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of]
    decide

/-- The map from the abelianization to Z/2. -/
def p107psi : Abelianization BinOct →* Multiplicative (ZMod 2) :=
  Abelianization.lift (PresentedGroup.toGroup p107f_rels)

theorem p107_rel (r : FreeGroup (Fin 2)) (hr : r ∈ rels) :
    Abelianization.of (PresentedGroup.mk rels r) = 1 := by
  rw [PresentedGroup.one_of_mem hr, map_one]

theorem p107_AB :
    Abelianization.of (PresentedGroup.of 0 : BinOct) = 1 ∧
      Abelianization.of (PresentedGroup.of 1 : BinOct) *
        Abelianization.of (PresentedGroup.of 1 : BinOct) = 1 := by
  have h1 := p107_rel _ (Set.mem_insert _ _)
  have h2 := p107_rel _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  simp only [map_mul, map_pow, map_inv] at h1 h2
  set A := Abelianization.of (PresentedGroup.of 0 : BinOct)
  set B := Abelianization.of (PresentedGroup.of 1 : BinOct)
  change (A * B) ^ 2 * (A ^ 3)⁻¹ = 1 at h1
  change A ^ 3 * (B ^ 4)⁻¹ = 1 at h2
  rw [mul_inv_eq_one] at h1 h2
  have e1 : B * B = A := by
    have h : A * A * (B * B) = A * A * A := by
      calc A * A * (B * B) = (A * B) ^ 2 := by rw [pow_two]; ac_rfl
        _ = A ^ 3 := h1
        _ = A * A * A := by rw [pow_three, mul_assoc]
    exact mul_left_cancel h
  have e2 : A = 1 := by
    have h : A * A * A = A * A * 1 := by
      calc A * A * A = A ^ 3 := by rw [pow_three, mul_assoc]
        _ = B ^ 4 := h2
        _ = (B * B) * (B * B) := by rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]
        _ = A * A * 1 := by rw [e1, mul_one]
    exact mul_left_cancel h
  exact ⟨e2, e1.trans e2⟩

/-- The subgroup {1, t} of the abelianization. -/
def p107H : Subgroup (Abelianization BinOct) where
  carrier := {x | x = 1 ∨ x = Abelianization.of (PresentedGroup.of 1 : BinOct)}
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl p107_AB.2
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro x (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right p107_AB.2)

theorem p107_key (x : Abelianization BinOct) :
    x = 1 ∨ x = Abelianization.of (PresentedGroup.of 1 : BinOct) := by
  refine QuotientGroup.induction_on x fun y => ?_
  have hy : y ∈ p107H.comap Abelianization.of := by
    refine PresentedGroup.generated_by rels _ (fun j => ?_) y
    fin_cases j
    · exact Or.inl p107_AB.1
    · exact Or.inr rfl
  exact hy

theorem p107_psi_t :
    p107psi (Abelianization.of (PresentedGroup.of 1 : BinOct)) = Multiplicative.ofAdd 1 := by
  rw [p107psi, Abelianization.lift_apply_of, PresentedGroup.toGroup.of]
  rfl

theorem p107_bij : Function.Bijective p107psi := by
  constructor
  · intro x y hxy
    rcases p107_key x with rfl | rfl <;> rcases p107_key y with rfl | rfl
    · rfl
    · rw [map_one, p107_psi_t] at hxy
      exact absurd hxy (by decide)
    · rw [map_one, p107_psi_t] at hxy
      exact absurd hxy (by decide)
    · rfl
  · intro z
    have hz : z = 1 ∨ z = Multiplicative.ofAdd 1 := by
      revert z
      decide
    rcases hz with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨_, p107_psi_t⟩

end MO131880Corrected

open OMA.S_mo_131880 MO131880Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_131880.main := by
  rw [Nat.card_congr (Equiv.ofBijective _ p107_bij), Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]
