import OMAStatements.S_mo_337658

import Mathlib

/-!
# MO 337658 with 1 ≤ k ≤ n added: still false (n = k = 3, the form x₀x₁x₂)

If x₀x₁x₂ = ∑_j w_j (Lx)_j^m with three terms, then m = 3 (compare x and 2x at (1,1,1)). If det L = 0, the form is
invariant under a translation d ≠ 0, which three evaluation points exclude. If det L ≠ 0, the second difference of the
form in each coordinate direction vanishes, which gives w_j ((L e_i)_j)² = 0 for all i, j, so the right-hand side
vanishes at (1,1,1), where the form is 1.
-/

namespace Mo337658Changed
open OMA.S_mo_337658

/-- With all coefficients 1, the square-free form of degree 3 in 3 variables is `x₀ x₁ x₂`. -/
theorem mo337658_form (x : Fin 3 → ℝ) :
    squareFreeForm 3 (fun _ => (1 : ℝ)) x = x 0 * x 1 * x 2 := by
  have h : (Finset.univ : Finset (Fin 3)).powersetCard 3 = {Finset.univ} := by
    have h0 := Finset.powersetCard_self (Finset.univ : Finset (Fin 3))
    rwa [Finset.card_univ, Fintype.card_fin] at h0
  unfold squareFreeForm
  rw [h, Finset.sum_singleton, one_mul, Fin.prod_univ_three]

/-- Comparing `x = (1,1,1)` and `x = (2,2,2)` forces the exponent to be 3. -/
theorem mo337658_exp (m : ℕ) (w : Fin 3 → ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (H : ∀ x : Fin 3 → ℝ, x 0 * x 1 * x 2 = ∑ j, w j * (Matrix.mulVec L x j) ^ m) : m = 3 := by
  have h1 := H (fun _ => (1 : ℝ))
  have h2 := H ((2 : ℝ) • fun _ => (1 : ℝ))
  rw [Matrix.mulVec_smul] at h2
  simp only [Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, mul_pow] at h1 h2
  have h3 : (2 : ℝ) ^ m = 2 ^ 3 := by linear_combination ((2 : ℝ) ^ m) * h1 - h2
  have h4 : (2 : ℕ) ^ m = 2 ^ 3 := by exact_mod_cast h3
  exact Nat.pow_right_injective (le_refl 2) h4

/-- `x₀ x₁ x₂` is affine in each variable: its second difference along a basis vector is 0. -/
theorem mo337658_affine (i : Fin 3) (y : Fin 3 → ℝ) :
    (y + (Pi.single i 1 : Fin 3 → ℝ)) 0 * (y + (Pi.single i 1 : Fin 3 → ℝ)) 1
        * (y + (Pi.single i 1 : Fin 3 → ℝ)) 2
      + (y - (Pi.single i 1 : Fin 3 → ℝ)) 0 * (y - (Pi.single i 1 : Fin 3 → ℝ)) 1
        * (y - (Pi.single i 1 : Fin 3 → ℝ)) 2
      - 2 * (y 0 * y 1 * y 2) = 0 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hi : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  rcases hi i with rfl | rfl | rfl
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne h10,
      Pi.single_eq_of_ne h20]
    ring
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01,
      Pi.single_eq_of_ne h21]
    ring
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne h02,
      Pi.single_eq_of_ne h12]
    ring

/-- Second differences of the sum of cubes: `Σ_j w_j (ℓ_j e_i)² ℓ_j(y) = 0`. -/
theorem mo337658_sd (w : Fin 3 → ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (H : ∀ x : Fin 3 → ℝ, x 0 * x 1 * x 2 = ∑ j, w j * (Matrix.mulVec L x j) ^ 3)
    (i : Fin 3) (y : Fin 3 → ℝ) :
    ∑ j, w j * (Matrix.mulVec L (Pi.single i 1) j) ^ 2 * Matrix.mulVec L y j = 0 := by
  have h0 := mo337658_affine i y
  rw [H (y + Pi.single i 1), H (y - Pi.single i 1), H y, Matrix.mulVec_add, Matrix.mulVec_sub] at h0
  simp only [Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply] at h0 ⊢
  linear_combination (1 / 6 : ℝ) * h0

/-- `x₀ x₁ x₂` is not a sum of three `m`-th powers of real linear forms. -/
theorem mo337658_core (m : ℕ) (w : Fin 3 → ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (H : ∀ x : Fin 3 → ℝ, x 0 * x 1 * x 2 = ∑ j, w j * (Matrix.mulVec L x j) ^ m) : False := by
  have hm := mo337658_exp m w L H
  subst hm
  by_cases hdet : L.det = 0
  · obtain ⟨d, hd0, hd⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hper : ∀ x : Fin 3 → ℝ, (x + d) 0 * (x + d) 1 * (x + d) 2 = x 0 * x 1 * x 2 := by
      intro x
      rw [H (x + d), H x, Matrix.mulVec_add, hd, add_zero]
    have e0 : (0 + d 0) * (1 - d 1 + d 1) * (1 - d 2 + d 2) = 0 * (1 - d 1) * (1 - d 2) :=
      hper ![0, 1 - d 1, 1 - d 2]
    have e1 : (1 - d 0 + d 0) * (0 + d 1) * (1 - d 2 + d 2) = (1 - d 0) * 0 * (1 - d 2) :=
      hper ![1 - d 0, 0, 1 - d 2]
    have e2 : (1 - d 0 + d 0) * (1 - d 1 + d 1) * (0 + d 2) = (1 - d 0) * (1 - d 1) * 0 :=
      hper ![1 - d 0, 1 - d 1, 0]
    have z0 : d 0 = 0 := by linear_combination e0
    have z1 : d 1 = 0 := by linear_combination e1
    have z2 : d 2 = 0 := by linear_combination e2
    apply hd0
    funext i
    fin_cases i
    · exact z0
    · exact z1
    · exact z2
  · have hu : IsUnit L.det := isUnit_iff_ne_zero.mpr hdet
    have key : ∀ i j : Fin 3, w j * (Matrix.mulVec L (Pi.single i 1) j) ^ 2 = 0 := by
      intro i j
      have h := mo337658_sd w L H i (Matrix.mulVec L⁻¹ (Pi.single j 1))
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L hu, Matrix.one_mulVec] at h
      rw [Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, mul_zero])
        (fun hj => absurd (Finset.mem_univ j) hj)] at h
      rwa [Pi.single_eq_same, mul_one] at h
    have hz : ∀ j : Fin 3, w j * ((Matrix.mulVec L (Pi.single 0 1)
        + Matrix.mulVec L (Pi.single 1 1) + Matrix.mulVec L (Pi.single 2 1)) j) ^ 3 = 0 := by
      intro j
      by_cases hw : w j = 0
      · rw [hw, zero_mul]
      · have a0 : Matrix.mulVec L (Pi.single 0 1) j = 0 := by
          have h := key 0 j
          exact pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp h).resolve_left hw)
        have a1 : Matrix.mulVec L (Pi.single 1 1) j = 0 := by
          have h := key 1 j
          exact pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp h).resolve_left hw)
        have a2 : Matrix.mulVec L (Pi.single 2 1) j = 0 := by
          have h := key 2 j
          exact pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp h).resolve_left hw)
        rw [Pi.add_apply, Pi.add_apply, a0, a1, a2]
        ring
    have h1 := H (Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1)
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Finset.sum_eq_zero (fun j _ => hz j)] at h1
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h02,
      Pi.single_eq_of_ne h10, Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h20,
      Pi.single_eq_of_ne h21] at h1
    norm_num at h1

end Mo337658Changed

open OMA.S_mo_337658 Mo337658Changed in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337658.main) := by
  intro h
  obtain ⟨m, w, L, H⟩ := h 3 3 (by norm_num) (le_refl 3) (fun _ => (1 : ℝ))
  exact mo337658_core m w L (fun x => by rw [← H x, mo337658_form])
