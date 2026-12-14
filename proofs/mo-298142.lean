import OMAStatements.S_mo_298142

import Mathlib

/-!
# MathOverflow 298142: f mod ∏ (x − x_i) = −Σ_i f(x_i) (∂_i g)(x) / g'(x_i)

`partialG x i = -∏_{j ≠ i} (X - x_j)`; both sides have degree < n and agree at the n points.
-/

namespace MO298142Corrected
open OMA.S_mo_298142 Polynomial

lemma p112_pd_zero (n : ℕ) (i : Fin n) (s : Finset (Fin n)) (hi : i ∉ s) :
    MvPolynomial.pderiv (some i)
      (∏ j ∈ s, (MvPolynomial.X none - MvPolynomial.X (some j)) :
        MvPolynomial (Option (Fin n)) ℚ) = 0 := by
  revert hi
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty]
    exact Derivation.map_one_eq_zero _
  · intro a t ha ih hi
    have hai : (some a : Option (Fin n)) ≠ some i := fun h =>
      hi (by rw [← Option.some_injective _ h]; exact Finset.mem_insert_self a t)
    rw [Finset.prod_insert ha, Derivation.leibniz,
      ih (fun h => hi (Finset.mem_insert_of_mem h)), map_sub,
      MvPolynomial.pderiv_X_of_ne (Option.some_ne_none i).symm,
      MvPolynomial.pderiv_X_of_ne hai, sub_zero, smul_zero, smul_zero, add_zero]

lemma p112_partialG {n : ℕ} (x : Fin n → ℚ) (i : Fin n) :
    partialG x i = -Lagrange.nodal (Finset.univ.erase i) x := by
  unfold partialG G
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j => (MvPolynomial.X none - MvPolynomial.X (some j) : MvPolynomial (Option (Fin n)) ℚ))
    (Finset.mem_univ i)]
  rw [Derivation.leibniz, p112_pd_zero n i _ (Finset.notMem_erase i _), map_sub,
    MvPolynomial.pderiv_X_of_ne (Option.some_ne_none i).symm, MvPolynomial.pderiv_X_self,
    smul_zero, zero_add, zero_sub, smul_eq_mul, mul_neg, mul_one, map_neg, map_prod]
  simp only [map_sub, MvPolynomial.aeval_X, Option.elim_none, Option.elim_some, Lagrange.nodal]

end MO298142Corrected

open OMA.S_mo_298142 MO298142Corrected Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_298142.main := by
  intro n x hn hx f
  have hform : -formula x f = ∑ i, Polynomial.C (f.eval (x i) /
      (Polynomial.derivative (g x)).eval (x i)) * Lagrange.nodal (Finset.univ.erase i) x := by
    unfold formula
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [p112_partialG, mul_neg, neg_neg]
  have hg : g x = Lagrange.nodal Finset.univ x := rfl
  rw [hform, hg]
  have hs : (Finset.univ.image x).card = n := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  apply Polynomial.eq_of_degrees_lt_of_eval_finset_eq (Finset.univ.image x)
  · have h := Polynomial.degree_modByMonic_lt f (Lagrange.nodal_monic (s := Finset.univ) (v := x))
    rw [Lagrange.degree_nodal, Finset.card_univ, Fintype.card_fin] at h
    rw [hs]
    exact h
  · rw [hs, ← Polynomial.mem_degreeLT]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    rw [Polynomial.C_mul']
    refine Submodule.smul_mem _ _ ?_
    rw [Polynomial.mem_degreeLT, Lagrange.degree_nodal, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (by omega : n - 1 < n)
  · intro y hy
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
    rw [Polynomial.modByMonic_eq_sub_mul_div f (Lagrange.nodal Finset.univ x), Polynomial.eval_sub,
      Polynomial.eval_mul, Lagrange.eval_nodal_at_node (Finset.mem_univ k), zero_mul, sub_zero,
      Polynomial.eval_finsetSum, Finset.sum_eq_single k]
    · rw [Polynomial.eval_mul, Polynomial.eval_C,
        Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ k), div_mul_cancel₀]
      exact Lagrange.eval_nodal_not_at_node
        (fun j hj h => (Finset.ne_of_mem_erase hj) (hx h).symm)
    · intro i _ hik
      rw [Polynomial.eval_mul,
        Lagrange.eval_nodal_at_node (Finset.mem_erase.mpr ⟨fun h => hik h.symm, Finset.mem_univ k⟩),
        mul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
