import Mathlib

/-!
# Connected Cayley graphs of PSL(2,q) from (2,3,n)-triples

Source: https://mathoverflow.net/questions/180011
Credit: @jaredwilder

READING CHOICES:
- Finite fields F represent prime-power parameters q.
- G is Mathlib projective special linear group PSL(2,F).
- Elements A and B have exact orders two and three.
- Generation is represented by subgroup closure equal to top.
- The three conjugate involutions are used in their specified order.
- This claim is the generation equivalence explicitly stated by the question author.
- Small finite fields are not silently excluded from the source.

Corrected statement: the field is assumed to have at least 4 elements (`4 ≤ Nat.card F`), so that PSL(2,F) is
simple. Without it the equivalence fails for the field with 3 elements: PSL(2,3) has a normal subgroup of order 4
containing all involutions.
-/

namespace OMA.S_mo_180011

theorem main :
    ∀ (F : Type) [Field F] [Finite F], 4 ≤ Nat.card F →
      ∀ (A B : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F),
      orderOf A = 2 → orderOf B = 3 →
      (Subgroup.closure ({A, B * A * B⁻¹, B⁻¹ * A * B} : Set _) = ⊤ ↔
        Subgroup.closure ({A, B} : Set _) = ⊤) := by
  sorry

end OMA.S_mo_180011
