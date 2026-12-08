import OMAStatements.S_mo_107600

import Mathlib

/-!
# MathOverflow 107600: the density of pairwise noncommuting matrices does not tend to 1 (n ≥ 2)

If S is pairwise noncommuting, then S and S + 1 are disjoint (A and A + 1 are distinct and commute), hence
2 |S| ≤ p ^ (n * n). The disproof uses n = 2 and ε = 1/2.
-/

namespace MO107600Corrected
open OMA.S_mo_107600

-- The matrix ring M_2(Z/p) has p^4 elements.
theorem p25_card (p : ℕ) [NeZero p] :
    Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod p)) = p ^ 4 := by
  change Fintype.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]

-- A pairwise noncommuting set S is disjoint from its translate S + 1, because A and A + 1 are
-- distinct and commute. Hence 2 * |S| is at most p^4.
theorem p25_two_card (p : ℕ) [Fact p.Prime] (S : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (hS : (S : Set (Matrix (Fin 2) (Fin 2) (ZMod p))).Pairwise (fun A B => ¬ Commute A B)) :
    2 * S.card ≤ p ^ 4 := by
  classical
  have hinj : Function.Injective (fun A : Matrix (Fin 2) (Fin 2) (ZMod p) => A + 1) :=
    fun A B h => add_right_cancel h
  have hdisj : Disjoint S (S.image (fun A => A + 1)) := by
    rw [Finset.disjoint_left]
    intro B hB hB'
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB'
    have hne : A ≠ A + 1 := by
      intro h
      have h1 : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) = 0 := by
        have h2 : A + 1 = A + 0 := by rw [add_zero]; exact h.symm
        exact add_left_cancel h2
      exact one_ne_zero h1
    have hc : Commute A (A + 1) := (Commute.refl A).add_right (Commute.one_right A)
    exact hS (Finset.mem_coe.mpr hA) (Finset.mem_coe.mpr hB) hne hc
  have hcard : (S ∪ S.image (fun A => A + 1)).card = S.card + S.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective S hinj]
  have hle := Finset.card_le_univ (S ∪ S.image (fun A => A + 1))
  rw [hcard, p25_card p] at hle
  omega

theorem p25_bound (p : ℕ) (hp : p.Prime) : 2 * maxNoncommuting 2 p ≤ p ^ 4 := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : (attainableSizes 2 p).Nonempty := ⟨0, ∅, by simp, by simp⟩
  have hpos : 0 < p ^ 4 := pow_pos hp.pos 4
  have h : maxNoncommuting 2 p ≤ p ^ 4 / 2 := by
    unfold maxNoncommuting
    refine csSup_le hne ?_
    intro k hk
    obtain ⟨S, hS, rfl⟩ := hk
    have := p25_two_card p S hS
    omega
  omega

end MO107600Corrected

open OMA.S_mo_107600 MO107600Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107600.main) := by
  intro proposed
  obtain ⟨N, approx⟩ := proposed 2 le_rfl (1 / 2 : ℝ) (by norm_num)
  obtain ⟨p, ge, prime⟩ := Nat.exists_infinite_primes N
  have hb : (2 : ℝ) * (maxNoncommuting 2 p : ℝ) ≤ (p : ℝ) ^ 4 := by
    exact_mod_cast p25_bound p prime
  have hp : (0 : ℝ) < (p : ℝ) ^ 4 := by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast prime.pos
    positivity
  have hr : (maxNoncommuting 2 p : ℝ) / (p : ℝ) ^ 4 ≤ 1 / 2 := by
    rw [div_le_iff₀ hp]
    linarith
  have herror := approx p prime ge
  have h22 : (2 * 2 : ℕ) = 4 := by norm_num
  rw [h22] at herror
  have hlow := (abs_lt.mp herror).1
  linarith
