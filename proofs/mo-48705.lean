import OMAStatements.S_mo_48705

import Mathlib

/-!
# MathOverflow 48705: every x^6 + a x + b over F_7 with a ≠ 0 is reducible

For b ≠ 6 the polynomial has a root in F_7; for b = 6 it is a product of a quadratic and a quartic.
-/

namespace MO48705Corrected
open OMA.S_mo_48705 Polynomial

theorem p96_root_exists : ∀ a b : ZMod 7, a ≠ 0 → b ≠ 6 → ∃ r : ZMod 7, r ^ 6 + a * r + b = 0 := by
  decide

theorem p96_deg (a b : ZMod 7) : (Polynomial.X ^ 6 + Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial (ZMod 7)).degree = 6 := by
  compute_degree!

theorem p96_seven : (7 : Polynomial (ZMod 7)) = 0 := by
  simpa using (CharP.cast_eq_zero (Polynomial (ZMod 7)) 7)

theorem p96_not_irr_of_fac (p f g : Polynomial (ZMod 7)) (h : p = f * g)
    (hf : f.natDegree = 2) (hg : g.natDegree = 4) : ¬ Irreducible p := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  intro hp
  rcases hp.isUnit_or_isUnit h with hu | hu
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega

theorem p96_cases : ∀ a : ZMod 7, a ≠ 0 → a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by
  decide

theorem p96_b6 (a : ZMod 7) (ha : a ≠ 0) :
    ¬ Irreducible (Polynomial.X ^ 6 + Polynomial.C a * Polynomial.X + Polynomial.C 6 : Polynomial (ZMod 7)) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h7 := p96_seven
  have hc := p96_cases a ha
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · refine p96_not_irr_of_fac _ (Polynomial.X ^ 2 + 5 * Polynomial.X + 2)
      (Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 3) ?_ (by compute_degree!) (by compute_degree!)
    simp only [map_ofNat, Polynomial.C_1]
    linear_combination (-(Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2 * Polynomial.X)) * h7
  · refine p96_not_irr_of_fac _ (Polynomial.X ^ 2 + 6 * Polynomial.X + 4)
      (Polynomial.X ^ 4 + Polynomial.X ^ 3 + 4 * Polynomial.X ^ 2 + 5) ?_ (by compute_degree!) (by compute_degree!)
    simp only [map_ofNat]
    linear_combination (-(Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + 4 * Polynomial.X + 2)) * h7
  · refine p96_not_irr_of_fac _ (Polynomial.X ^ 2 + 4 * Polynomial.X + 1)
      (Polynomial.X ^ 4 + 3 * Polynomial.X ^ 3 + Polynomial.X ^ 2 + 6) ?_ (by compute_degree!) (by compute_degree!)
    simp only [map_ofNat]
    linear_combination (-(Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 3 * Polynomial.X)) * h7
  · refine p96_not_irr_of_fac _ (Polynomial.X ^ 2 + 3 * Polynomial.X + 1)
      (Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 + Polynomial.X ^ 2 + 6) ?_ (by compute_degree!) (by compute_degree!)
    simp only [map_ofNat]
    linear_combination (-(Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2 * Polynomial.X)) * h7
  · refine p96_not_irr_of_fac _ (Polynomial.X ^ 2 + Polynomial.X + 4)
      (Polynomial.X ^ 4 + 6 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 2 + 5) ?_ (by compute_degree!) (by compute_degree!)
    simp only [map_ofNat]
    linear_combination (-(Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + 2)) * h7
  · refine p96_not_irr_of_fac _ (Polynomial.X ^ 2 + 2 * Polynomial.X + 2)
      (Polynomial.X ^ 4 + 5 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 3) ?_ (by compute_degree!) (by compute_degree!)
    simp only [map_ofNat]
    linear_combination (-(Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2)) * h7

end MO48705Corrected

open OMA.S_mo_48705 MO48705Corrected Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_48705.main := by
  intro a b ha
  by_cases hb : b = 6
  · subst hb
    exact p96_b6 a ha
  · obtain ⟨r, hr⟩ := p96_root_exists a b ha hb
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    intro hp
    have h1 := Polynomial.degree_eq_one_of_irreducible_of_root hp (x := r)
      (by simp [Polynomial.IsRoot, hr])
    rw [p96_deg] at h1
    exact absurd h1 (by decide)
