import OMAStatements.S_mo_211522

import Mathlib

/-!
# MathOverflow 211522 with the graph made of relator cycles: four parallel edges

The counterexample is the one from the discussion under the question (recalled in a comment in issue 199179): generators
x₀, x₁, x₂, x₃, relators x₀x₁⁻¹, x₁x₂⁻¹, x₂x₃⁻¹, and Γ with two vertices and four parallel edges labelled x₀..x₃. Each relator
is read by a two-edge cycle and every edge lies on such a cycle. The two cycles reading x₀x₁⁻¹ and x₂x₃⁻¹ cover all four
edges, but the homomorphism to ℤ with x₀, x₁ ↦ 0 and x₂, x₃ ↦ 1 kills both of their labels and does not kill x₁x₂⁻¹. So the
normal closure of the labels of this cover is strictly smaller than the normal closure of the relators.
-/

namespace Mo211522Changed
open OMA.S_mo_211522 OMA.S_mo_211522

/-- Four parallel edges `0, 1, 2, 3` from vertex `0` to vertex `1`, edge `i` labelled `i`. -/
def fourPar : LGraph 4 where
  V := Fin 2
  E := Fin 4
  src := fun _ => 0
  tgt := fun _ => 1
  lab := fun i => i

/-- Forward along edge `i`, back along edge `j`. -/
def twoCyc (i j : Fin 4) : List (fourPar.E × Bool) := [(i, true), (j, false)]

theorem twoCyc_isCycle (i j : Fin 4) (h : i ≠ j) : fourPar.IsCycle (twoCyc i j) := by
  refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_, rfl⟩
  · show ([i, j] : List (Fin 4)).Nodup
    exact List.nodup_cons.mpr ⟨by simpa only [List.mem_singleton] using h, List.nodup_singleton j⟩
  · show ([0, 1] : List (Fin 2)).Nodup
    decide
  · exact List.IsChain.cons_cons rfl (List.IsChain.singleton _)

theorem twoCyc_label (i j : Fin 4) :
    fourPar.label (twoCyc i j) = FreeGroup.of i * (FreeGroup.of j)⁻¹ := by
  show ([FreeGroup.of i, (FreeGroup.of j)⁻¹] : List (FreeGroup (Fin 4))).prod = _
  simp only [List.prod_cons, List.prod_nil, mul_one]

theorem twoCyc_edges (i j : Fin 4) : (twoCyc i j).map Prod.fst = ([i, j] : List (Fin 4)) := rfl

/-- The three relators `x₀x₁⁻¹, x₁x₂⁻¹, x₂x₃⁻¹`. -/
def relFour (i : Fin 3) : FreeGroup (Fin 4) :=
  FreeGroup.of i.castSucc * (FreeGroup.of i.succ)⁻¹

/-- `x₀, x₁ ↦ 0` and `x₂, x₃ ↦ 1`. -/
def sepHom : FreeGroup (Fin 4) →* Multiplicative ℤ :=
  FreeGroup.lift (fun i : Fin 4 => Multiplicative.ofAdd (if i.val < 2 then (0 : ℤ) else 1))

theorem sepHom_diff (i j : Fin 4) : sepHom (FreeGroup.of i * (FreeGroup.of j)⁻¹) =
    Multiplicative.ofAdd (if i.val < 2 then (0 : ℤ) else 1) *
      (Multiplicative.ofAdd (if j.val < 2 then (0 : ℤ) else 1))⁻¹ := by
  unfold sepHom
  rw [map_mul, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]

end Mo211522Changed

open OMA.S_mo_211522 Mo211522Changed OMA.S_mo_211522 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211522.main) := by
  intro H
  have hne : ∀ i : Fin 3, i.castSucc ≠ i.succ := by decide
  have h := H 4 3 relFour fourPar (by decide)
    (fun i => ⟨twoCyc i.castSucc i.succ, twoCyc_isCycle _ _ (hne i), twoCyc_label _ _⟩)
    (fun e => by
      have key : ∀ e : Fin 4, ∃ i : Fin 3, e ∈ ([i.castSucc, i.succ] : List (Fin 4)) := by decide
      obtain ⟨i, hi⟩ := key e
      exact ⟨i, twoCyc i.castSucc i.succ, twoCyc_isCycle _ _ (hne i), twoCyc_label _ _, hi⟩)
    {twoCyc 0 1, twoCyc 2 3}
    (by
      rintro c (rfl | rfl)
      · exact twoCyc_isCycle 0 1 (by decide)
      · exact twoCyc_isCycle 2 3 (by decide))
    (fun e => by
      have key : ∀ e : Fin 4, e ∈ ([0, 1] : List (Fin 4)) ∨ e ∈ ([2, 3] : List (Fin 4)) := by decide
      rcases key e with he | he
      · exact ⟨twoCyc 0 1, Or.inl rfl, he⟩
      · exact ⟨twoCyc 2 3, Or.inr rfl, he⟩)
  have h1 : relFour 1 ∈ Subgroup.normalClosure (Set.range relFour) :=
    Subgroup.subset_normalClosure ⟨1, rfl⟩
  rw [← h] at h1
  have hle : Subgroup.normalClosure
      (fourPar.label '' {twoCyc 0 1, twoCyc 2 3}) ≤ sepHom.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro x ⟨c, (rfl | rfl), rfl⟩
    · show sepHom (fourPar.label (twoCyc 0 1)) = 1
      rw [twoCyc_label, sepHom_diff]
      decide
    · show sepHom (fourPar.label (twoCyc 2 3)) = 1
      rw [twoCyc_label, sepHom_diff]
      decide
  have h2 : sepHom (FreeGroup.of (1 : Fin 4) * (FreeGroup.of (2 : Fin 4))⁻¹) = 1 := hle h1
  rw [sepHom_diff] at h2
  revert h2
  decide
