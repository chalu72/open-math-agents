import Mathlib
/-! # Different definitions of p-fusion and Mislin's theorem
https://mathoverflow.net/questions/420398

Compare the centralizer condition on p-subgroups with control of conjugation
of single elements of a fixed Sylow subgroup.

Corrected statement, following issue 185814: the right-hand side is the element-wise Definition 2 of the
question (every element of P that g conjugates into P is conjugated in the same way by some h in H), in place
of simultaneous conjugation of subsets. With this correction the equivalence is false. See the proof file.
-/
namespace OMA.S_mo_420398

theorem main : ∀ {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
  (H : Subgroup G) (P : Sylow p G) (_hp : P.toSubgroup ≤ H),
 (∀ (K : Subgroup G), IsPGroup p K → K ≤ H → ∀ g : G,
    (∀ x ∈ K, g*x*g⁻¹ ∈ H) → ∃ h ∈ H, h⁻¹*g ∈ Subgroup.centralizer (K : Set G)) ↔
 (∀ x ∈ P.toSubgroup, ∀ g : G, g*x*g⁻¹ ∈ P.toSubgroup → ∃ h ∈ H, g*x*g⁻¹ = h*x*h⁻¹) := by sorry
end OMA.S_mo_420398
