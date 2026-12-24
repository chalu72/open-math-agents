import OMAStatements.S_mo_368178

import Mathlib

/-!
# MathOverflow 368178 with the corrected degree count: a path on five vertices

G is the path 4 - 0 - 2 - 1 - 3. The order (2, 0, 1, 3, 4) is greedy (vertex 2 has degree 2, the maximum; then 0 and 1
have degree 1, the maximum) and its profile is (2, 1, 1, 0, 0). The identity order has profile (2, 2, 0, 0, 0), which
majorizes the greedy profile; but the greedy profile does not majorize it: no two entries of (2, 1, 1, 0, 0) sum to 4.
-/

namespace Mo368178Changed
open OMA.S_mo_368178
open scoped BigOperators

-- Adjacency table of the path 4 - 0 - 2 - 1 - 3 on Fin 5.
def p196adj (a b : Fin 5) : Bool :=
  (![![false, false, true, false, true],
     ![false, false, true, true, false],
     ![true, true, false, false, false],
     ![false, true, false, false, false],
     ![true, false, false, false, false]] a) b

def p196G : SimpleGraph (Fin 5) where
  Adj a b := p196adj a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance p196dec : DecidableRel p196G.Adj :=
  fun a b => inferInstanceAs (Decidable (p196adj a b = true))

-- The removal order 2, 0, 1, 3, 4 (the centre of the path first).
def p196order : Equiv.Perm (Fin 5) where
  toFun := ![2, 0, 1, 3, 4]
  invFun := ![1, 2, 0, 3, 4]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

theorem p196_prof_order :
    (fun i => remainingDegree p196G p196order i i) = ![2, 1, 1, 0, 0] := by
  funext i
  fin_cases i <;> decide

theorem p196_prof_other :
    (fun i => remainingDegree p196G (Equiv.refl (Fin 5)) i i) = ![2, 2, 0, 0, 0] := by
  funext i
  fin_cases i <;> decide

theorem p196_greedy : greedy p196G p196order := by
  unfold greedy
  decide

theorem p196_maj :
    majorizes (fun i => remainingDegree p196G (Equiv.refl (Fin 5)) i i)
      (fun i => remainingDegree p196G p196order i i) := by
  rw [p196_prof_other, p196_prof_order]
  unfold majorizes
  decide

theorem p196_no : ∀ t : Finset (Fin 5), t.card = ({0, 1} : Finset (Fin 5)).card →
    ¬ ((∑ i ∈ ({0, 1} : Finset (Fin 5)), (![2, 2, 0, 0, 0] : Fin 5 → ℕ) i)
      ≤ ∑ i ∈ t, (![2, 1, 1, 0, 0] : Fin 5 → ℕ) i) := by
  decide

theorem p196_not_maj :
    ¬ majorizes (fun i => remainingDegree p196G p196order i i)
      (fun i => remainingDegree p196G (Equiv.refl (Fin 5)) i i) := by
  rw [p196_prof_other, p196_prof_order]
  intro h
  obtain ⟨t, ht, hs⟩ := h {0, 1}
  exact p196_no t ht hs

end Mo368178Changed

open scoped BigOperators in
open OMA.S_mo_368178 Mo368178Changed in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368178.main) := by
  intro h
  exact p196_not_maj (h 5 p196G p196order p196_greedy (Equiv.refl (Fin 5)) p196_maj)
