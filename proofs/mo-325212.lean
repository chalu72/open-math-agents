import OMAStatements.S_mo_325212

import Mathlib

/-!
# MO 325212 with the class-size factor: Proposition 2.9 of Eskin and Okounkov

In the coordinates l_i = x_i + k apply to the Vandermonde product, once for every nontrivial cycle of length c, the
operator F ↦ Σ_i l_i(l_i − 1)⋯(l_i − c + 1) · F(l_i := l_i − c). The result is alternating, hence divisible by the
Vandermonde product; the quotient divided by z (product of the cycle lengths and of the factorials of their
multiplicities) is the polynomial p_k. The Frobenius coefficient is computed by expanding the Vandermonde product
into signed monomials and using the multinomial theorem; the determinant of falling factorials is the Vandermonde
product. Stability under appending a zero part follows because the summand of the last variable vanishes.
-/

namespace Mo325212Corrected
open OMA.S_mo_325212 MvPolynomial
open scoped BigOperators

noncomputable def vdm (k : ℕ) : MvPolynomial (Fin k) ℂ :=
  ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
    (MvPolynomial.X i - MvPolynomial.X j)

noncomputable def shiftFun (k : ℕ) (i : Fin k) (c : ℕ) : Fin k → MvPolynomial (Fin k) ℂ :=
  fun j => if j = i then MvPolynomial.X j - MvPolynomial.C (c : ℂ) else MvPolynomial.X j

noncomputable def fallP (k : ℕ) (i : Fin k) (c : ℕ) : MvPolynomial (Fin k) ℂ :=
  ∏ u ∈ Finset.range c, (MvPolynomial.X i + MvPolynomial.C ((k : ℂ) - (u : ℂ)))

noncomputable def stepOp (k c : ℕ) (F : MvPolynomial (Fin k) ℂ) : MvPolynomial (Fin k) ℂ :=
  ∑ i : Fin k, fallP k i c * MvPolynomial.bind₁ (shiftFun k i c) F

noncomputable def numPoly (k : ℕ) (cs : List ℕ) : MvPolynomial (Fin k) ℂ :=
  List.foldr (stepOp k) (vdm k) cs

theorem numPoly_cons (k c : ℕ) (cs : List ℕ) :
    numPoly k (c :: cs) = stepOp k c (numPoly k cs) := rfl

theorem vdm_ne (k : ℕ) : vdm k ≠ 0 := by
  unfold vdm
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  rw [sub_ne_zero]
  exact fun h => (ne_of_lt (Finset.mem_filter.mp hj).2) (MvPolynomial.X_injective h)

theorem vdm_eq_det (k : ℕ) :
    vdm k = (Matrix.projVandermonde (fun _ : Fin k => (1 : MvPolynomial (Fin k) ℂ))
      MvPolynomial.X).det := by
  rw [Matrix.det_projVandermonde]
  unfold vdm
  refine Finset.prod_congr rfl fun i _ => ?_
  refine Finset.prod_congr ?_ fun j _ => ?_
  · ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
  · ring

theorem vdm_rename (k : ℕ) (τ : Equiv.Perm (Fin k)) :
    MvPolynomial.rename τ (vdm k) =
      MvPolynomial.C (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ) * vdm k := by
  rw [vdm_eq_det]
  have h1 : MvPolynomial.rename τ (Matrix.projVandermonde
      (fun _ : Fin k => (1 : MvPolynomial (Fin k) ℂ)) MvPolynomial.X).det =
      ((Matrix.projVandermonde (fun _ : Fin k => (1 : MvPolynomial (Fin k) ℂ))
        MvPolynomial.X).submatrix τ id).det := by
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.projVandermonde_apply, one_pow,
      Fin.val_rev, one_mul, map_pow, MvPolynomial.rename_X, Matrix.submatrix_apply, id_eq]
  rw [h1, Matrix.det_permute, map_intCast]

theorem fallP_rename (k : ℕ) (τ : Equiv.Perm (Fin k)) (i : Fin k) (c : ℕ) :
    MvPolynomial.rename τ (fallP k i c) = fallP k (τ i) c := by
  unfold fallP
  rw [map_prod]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [map_add, MvPolynomial.rename_X, MvPolynomial.rename_C]

theorem shiftFun_rename (k : ℕ) (τ : Equiv.Perm (Fin k)) (i : Fin k) (c : ℕ) :
    (fun j => MvPolynomial.rename τ (shiftFun k i c j)) = shiftFun k (τ i) c ∘ τ := by
  funext j
  simp only [Function.comp_apply]
  unfold shiftFun
  by_cases h : j = i
  · rw [if_pos h, if_pos (congrArg τ h), map_sub, MvPolynomial.rename_X, MvPolynomial.rename_C]
  · rw [if_neg h, if_neg (fun h' => h (τ.injective h')), MvPolynomial.rename_X]

theorem stepOp_rename (k c : ℕ) (τ : Equiv.Perm (Fin k)) (F : MvPolynomial (Fin k) ℂ) :
    MvPolynomial.rename τ (stepOp k c F) = stepOp k c (MvPolynomial.rename τ F) := by
  unfold stepOp
  rw [map_sum, ← Equiv.sum_comp τ
    (fun i => fallP k i c * MvPolynomial.bind₁ (shiftFun k i c) (MvPolynomial.rename τ F))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, fallP_rename, MvPolynomial.rename_bind₁, MvPolynomial.bind₁_rename, shiftFun_rename]

theorem stepOp_C_mul (k c : ℕ) (a : ℂ) (F : MvPolynomial (Fin k) ℂ) :
    stepOp k c (MvPolynomial.C a * F) = MvPolynomial.C a * stepOp k c F := by
  unfold stepOp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, MvPolynomial.bind₁_C_right]
  ring

theorem numPoly_rename (k : ℕ) (cs : List ℕ) (τ : Equiv.Perm (Fin k)) :
    MvPolynomial.rename τ (numPoly k cs) =
      MvPolynomial.C (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ) * numPoly k cs := by
  induction cs with
  | nil => exact vdm_rename k τ
  | cons c cs ih => rw [numPoly_cons, stepOp_rename, ih, stepOp_C_mul]

noncomputable def collapseFun (k : ℕ) (a b : Fin k) : Fin k → MvPolynomial (Fin k) ℂ :=
  fun j => if j = a then MvPolynomial.X b else MvPolynomial.X j

theorem dvd_sub_collapse (k : ℕ) (a b : Fin k) (F : MvPolynomial (Fin k) ℂ) :
    (MvPolynomial.X a - MvPolynomial.X b : MvPolynomial (Fin k) ℂ) ∣
      F - MvPolynomial.bind₁ (collapseFun k a b) F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.bind₁_C_right, sub_self]
    exact dvd_zero _
  | add p q hp hq =>
    have h : p + q - MvPolynomial.bind₁ (collapseFun k a b) (p + q) =
        (p - MvPolynomial.bind₁ (collapseFun k a b) p) +
          (q - MvPolynomial.bind₁ (collapseFun k a b) q) := by
      rw [map_add]
      ring
    rw [h]
    exact dvd_add hp hq
  | mul_X p n hp =>
    have h : p * MvPolynomial.X n - MvPolynomial.bind₁ (collapseFun k a b) (p * MvPolynomial.X n) =
        (p - MvPolynomial.bind₁ (collapseFun k a b) p) * MvPolynomial.X n +
          MvPolynomial.bind₁ (collapseFun k a b) p * (MvPolynomial.X n - collapseFun k a b n) := by
      rw [map_mul, MvPolynomial.bind₁_X_right]
      ring
    rw [h]
    refine dvd_add (Dvd.dvd.mul_right hp _) (Dvd.dvd.mul_left ?_ _)
    unfold collapseFun
    by_cases hn : n = a
    · rw [if_pos hn, hn]
    · rw [if_neg hn, sub_self]
      exact dvd_zero _

theorem collapse_rename_swap (k : ℕ) (a b : Fin k) (F : MvPolynomial (Fin k) ℂ) :
    MvPolynomial.bind₁ (collapseFun k a b) (MvPolynomial.rename (Equiv.swap a b) F) =
      MvPolynomial.bind₁ (collapseFun k a b) F := by
  rw [MvPolynomial.bind₁_rename]
  have h : collapseFun k a b ∘ (Equiv.swap a b) = collapseFun k a b := by
    funext j
    simp only [Function.comp_apply]
    by_cases hja : j = a
    · subst hja
      simp only [collapseFun, Equiv.swap_apply_left, ite_self, ↓reduceIte]
    · by_cases hjb : j = b
      · subst hjb
        simp only [collapseFun, Equiv.swap_apply_right, ↓reduceIte, hja]
      · rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
  rw [h]

theorem collapse_numPoly (k : ℕ) (cs : List ℕ) (a b : Fin k) (hab : a ≠ b) :
    MvPolynomial.bind₁ (collapseFun k a b) (numPoly k cs) = 0 := by
  have h := numPoly_rename k cs (Equiv.swap a b)
  rw [Equiv.Perm.sign_swap hab] at h
  have h2 := collapse_rename_swap k a b (numPoly k cs)
  rw [h, map_mul, MvPolynomial.bind₁_C_right] at h2
  have hc : (MvPolynomial.C (((-1 : ℤˣ) : ℤ) : ℂ) : MvPolynomial (Fin k) ℂ) = -1 := by
    simp only [Units.val_neg, Units.val_one, Int.reduceNeg, Int.cast_neg, Int.cast_one,
      MvPolynomial.C_neg, MvPolynomial.C_1]
  rw [hc] at h2
  have h3 : (2 : ℂ) • MvPolynomial.bind₁ (collapseFun k a b) (numPoly k cs) = 0 := by
    rw [two_smul]
    linear_combination -h2
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

theorem pairs_dvd (k : ℕ) (F : MvPolynomial (Fin k) ℂ)
    (hF : ∀ a b : Fin k, a < b → MvPolynomial.bind₁ (collapseFun k a b) F = 0)
    (S : Finset (Fin k × Fin k)) (hS : ∀ p ∈ S, p.1 < p.2) :
    (∏ p ∈ S, (MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial (Fin k) ℂ)) ∣ F := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, isUnit_one, IsUnit.dvd]
  | insert p S hp ih =>
    obtain ⟨M, hM⟩ := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
    have hp' : p.1 < p.2 := hS p (Finset.mem_insert_self p S)
    have h0 : MvPolynomial.bind₁ (collapseFun k p.1 p.2)
        (∏ q ∈ S, (MvPolynomial.X q.1 - MvPolynomial.X q.2 : MvPolynomial (Fin k) ℂ)) *
        MvPolynomial.bind₁ (collapseFun k p.1 p.2) M = 0 := by
      rw [← map_mul, ← hM]
      exact hF _ _ hp'
    have h1 : MvPolynomial.bind₁ (collapseFun k p.1 p.2)
        (∏ q ∈ S, (MvPolynomial.X q.1 - MvPolynomial.X q.2 : MvPolynomial (Fin k) ℂ)) ≠ 0 := by
      rw [map_prod]
      refine Finset.prod_ne_zero_iff.mpr fun q hq => ?_
      have hq' : q.1 < q.2 := hS q (Finset.mem_insert_of_mem hq)
      have hne : q ≠ p := fun h => hp (h ▸ hq)
      rw [map_sub, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right, sub_ne_zero]
      unfold collapseFun
      by_cases h1 : q.1 = p.1
      · by_cases h2 : q.2 = p.1
        · exact absurd (h1.trans h2.symm) (ne_of_lt hq')
        · rw [if_pos h1, if_neg h2]
          intro h
          exact hne (Prod.ext h1 (MvPolynomial.X_injective h).symm)
      · by_cases h2 : q.2 = p.1
        · rw [if_neg h1, if_pos h2]
          intro h
          have h3 : q.1 = p.2 := MvPolynomial.X_injective h
          rw [h3, h2] at hq'
          exact lt_asymm hp' hq'
        · rw [if_neg h1, if_neg h2]
          intro h
          exact (ne_of_lt hq') (MvPolynomial.X_injective h)
    have h2 : MvPolynomial.bind₁ (collapseFun k p.1 p.2) M = 0 :=
      (mul_eq_zero.mp h0).resolve_left h1
    obtain ⟨M', hM'⟩ : (MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial (Fin k) ℂ) ∣ M := by
      have h3 := dvd_sub_collapse k p.1 p.2 M
      rwa [h2, sub_zero] at h3
    rw [Finset.prod_insert hp]
    refine ⟨M', ?_⟩
    rw [hM, hM']
    ring

theorem vdm_eq_pairs (k : ℕ) :
    vdm k = ∏ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2),
      (MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial (Fin k) ℂ) := by
  unfold vdm
  rw [Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_filter]

theorem vdm_dvd_numPoly (k : ℕ) (cs : List ℕ) : vdm k ∣ numPoly k cs := by
  rw [vdm_eq_pairs]
  exact pairs_dvd k _ (fun a b hab => collapse_numPoly k cs a b (ne_of_lt hab)) _
    (fun p hp => (Finset.mem_filter.mp hp).2)

noncomputable def quotPoly (k : ℕ) (cs : List ℕ) : MvPolynomial (Fin k) ℂ :=
  Classical.choose (vdm_dvd_numPoly k cs)

theorem numPoly_eq (k : ℕ) (cs : List ℕ) : numPoly k cs = vdm k * quotPoly k cs :=
  Classical.choose_spec (vdm_dvd_numPoly k cs)

theorem quotPoly_symm (k : ℕ) (cs : List ℕ) (τ : Equiv.Perm (Fin k)) :
    MvPolynomial.rename τ (quotPoly k cs) = quotPoly k cs := by
  have h := numPoly_rename k cs τ
  rw [numPoly_eq, map_mul, vdm_rename] at h
  have hs : (MvPolynomial.C (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ) : MvPolynomial (Fin k) ℂ) ≠ 0 := by
    rw [Ne, MvPolynomial.C_eq_zero]
    exact_mod_cast Units.ne_zero _
  have h2 : (MvPolynomial.C (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ) * vdm k) *
      MvPolynomial.rename τ (quotPoly k cs) =
      (MvPolynomial.C (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ) * vdm k) * quotPoly k cs := by
    rw [h]
    ring
  exact mul_left_cancel₀ (mul_ne_zero hs (vdm_ne k)) h2

theorem totalDegree_bind₁_le (k : ℕ) (g : Fin k → MvPolynomial (Fin k) ℂ)
    (hg : ∀ j, (g j).totalDegree ≤ 1) (F : MvPolynomial (Fin k) ℂ) :
    (MvPolynomial.bind₁ g F).totalDegree ≤ F.totalDegree := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ =>
    (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i))) ?_
  simp only [mul_one]
  exact MvPolynomial.le_totalDegree hs

theorem fallP_deg (k : ℕ) (i : Fin k) (c : ℕ) : (fallP k i c).totalDegree ≤ c := by
  unfold fallP
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 1) fun u _ => ?_).trans ?_
  · refine (MvPolynomial.totalDegree_add _ _).trans ?_
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
    simp only [zero_le, sup_of_le_left, Std.le_refl]
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, Std.le_refl]

theorem shiftFun_deg (k : ℕ) (i : Fin k) (c : ℕ) (j : Fin k) :
    (shiftFun k i c j).totalDegree ≤ 1 := by
  unfold shiftFun
  by_cases h : j = i
  · rw [if_pos h]
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
    simp only [zero_le, sup_of_le_left, Std.le_refl]
  · rw [if_neg h, MvPolynomial.totalDegree_X]

theorem stepOp_deg (k c : ℕ) (F : MvPolynomial (Fin k) ℂ) :
    (stepOp k c F).totalDegree ≤ c + F.totalDegree := by
  unfold stepOp
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add (fallP_deg k i c) (totalDegree_bind₁_le k _ (shiftFun_deg k i c) F))

theorem numPoly_deg (k : ℕ) (cs : List ℕ) :
    (numPoly k cs).totalDegree ≤ cs.sum + (vdm k).totalDegree := by
  induction cs with
  | nil =>
    show (vdm k).totalDegree ≤ 0 + (vdm k).totalDegree
    omega
  | cons c cs ih =>
    rw [numPoly_cons, List.sum_cons]
    exact (stepOp_deg k c _).trans (by omega)

theorem quotPoly_deg (k : ℕ) (cs : List ℕ) : (quotPoly k cs).totalDegree ≤ cs.sum := by
  by_cases hQ : quotPoly k cs = 0
  · rw [hQ, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _
  · have h := numPoly_deg k cs
    rw [numPoly_eq, MvPolynomial.totalDegree_mul_of_isDomain (vdm_ne k) hQ] at h
    omega

noncomputable def resHom (k : ℕ) : MvPolynomial (Fin (k + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin k) ℂ :=
  MvPolynomial.bind₁ (Fin.lastCases (MvPolynomial.C (-((k : ℂ) + 1))) MvPolynomial.X)

theorem resHom_castSucc (k : ℕ) (i : Fin k) :
    resHom k (MvPolynomial.X i.castSucc) = MvPolynomial.X i := by
  unfold resHom
  rw [MvPolynomial.bind₁_X_right, Fin.lastCases_castSucc]

theorem resHom_last (k : ℕ) :
    resHom k (MvPolynomial.X (Fin.last k)) = MvPolynomial.C (-((k : ℂ) + 1)) := by
  unfold resHom
  rw [MvPolynomial.bind₁_X_right, Fin.lastCases_last]

theorem resHom_C (k : ℕ) (a : ℂ) : resHom k (MvPolynomial.C a) = MvPolynomial.C a := by
  unfold resHom
  exact MvPolynomial.bind₁_C_right _ _

noncomputable def padP (k : ℕ) : MvPolynomial (Fin k) ℂ :=
  ∏ i : Fin k, (MvPolynomial.X i + MvPolynomial.C ((k : ℂ) + 1))

theorem lin_ne (k : ℕ) (j : Fin k) (a : ℂ) :
    (MvPolynomial.X j + MvPolynomial.C a : MvPolynomial (Fin k) ℂ) ≠ 0 := by
  intro h
  have h2 := congrArg (MvPolynomial.eval (fun _ : Fin k => (1 : ℂ) - a)) h
  simp only [map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_add_cancel, map_zero,
    one_ne_zero] at h2

theorem padP_ne (k : ℕ) : padP k ≠ 0 := by
  unfold padP
  exact Finset.prod_ne_zero_iff.mpr fun j _ => lin_ne k j _

theorem resHom_vdm (k : ℕ) : resHom k (vdm (k + 1)) = padP k * vdm k := by
  unfold vdm padP
  rw [Fin.prod_univ_castSucc, map_mul, map_prod]
  have hlast : (∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => Fin.last k < j),
      (MvPolynomial.X (Fin.last k) - MvPolynomial.X j : MvPolynomial (Fin (k + 1)) ℂ)) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    exact absurd (Finset.mem_filter.mp hj).2 (not_lt_of_ge (Fin.le_last j))
  rw [hlast, map_one, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_filter, Fin.prod_univ_castSucc, map_mul, map_prod, Finset.prod_filter,
    if_pos (Fin.castSucc_lt_last i), map_sub, resHom_castSucc, resHom_last, mul_comm]
  congr 1
  · rw [map_neg, sub_neg_eq_add]
  · refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h : i < j
    · rw [if_pos h, if_pos (Fin.castSucc_lt_castSucc_iff.mpr h), map_sub, resHom_castSucc,
        resHom_castSucc]
    · rw [if_neg h, if_neg (fun h' => h (Fin.castSucc_lt_castSucc_iff.mp h')), map_one]

theorem resHom_fallP (k : ℕ) (i : Fin k) (c : ℕ) :
    resHom k (fallP (k + 1) i.castSucc c) =
      ∏ u ∈ Finset.range c, (MvPolynomial.X i + MvPolynomial.C (((k + 1 : ℕ) : ℂ) - (u : ℂ))) := by
  unfold fallP
  rw [map_prod]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [map_add, resHom_castSucc, resHom_C]

theorem resHom_fallP_last (k c : ℕ) (hc : 1 ≤ c) : resHom k (fallP (k + 1) (Fin.last k) c) = 0 := by
  unfold fallP
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hc) ?_
  have h0 : -((k : ℂ) + 1) + (((k + 1 : ℕ) : ℂ) - ((0 : ℕ) : ℂ)) = 0 := by
    push_cast
    ring
  rw [map_add, resHom_last, resHom_C, ← map_add, h0, map_zero]

theorem resHom_comm_shift (k : ℕ) (i : Fin k) (c : ℕ) (F : MvPolynomial (Fin (k + 1)) ℂ) :
    resHom k (MvPolynomial.bind₁ (shiftFun (k + 1) i.castSucc c) F) =
      MvPolynomial.bind₁ (shiftFun k i c) (resHom k F) := by
  have h : (fun j => resHom k (shiftFun (k + 1) i.castSucc c j)) =
      fun j => MvPolynomial.bind₁ (shiftFun k i c)
        (Fin.lastCases (MvPolynomial.C (-((k : ℂ) + 1))) MvPolynomial.X j) := by
    funext j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [Fin.lastCases_last, MvPolynomial.bind₁_C_right]
      unfold shiftFun
      rw [if_neg (Fin.castSucc_lt_last i).ne', resHom_last]
    · rw [Fin.lastCases_castSucc, MvPolynomial.bind₁_X_right]
      unfold shiftFun
      by_cases hj : j' = i
      · rw [if_pos hj, if_pos (congrArg Fin.castSucc hj), map_sub, resHom_castSucc, resHom_C]
      · rw [if_neg hj, if_neg (fun h' => hj (Fin.castSucc_injective k h')), resHom_castSucc]
  have h1 : resHom k (MvPolynomial.bind₁ (shiftFun (k + 1) i.castSucc c) F) =
      MvPolynomial.bind₁ (fun j => resHom k (shiftFun (k + 1) i.castSucc c j)) F := by
    unfold resHom
    exact MvPolynomial.bind₁_bind₁ _ _ F
  have h2 : MvPolynomial.bind₁ (shiftFun k i c) (resHom k F) =
      MvPolynomial.bind₁ (fun j => MvPolynomial.bind₁ (shiftFun k i c)
        (Fin.lastCases (MvPolynomial.C (-((k : ℂ) + 1))) MvPolynomial.X j)) F := by
    unfold resHom
    exact MvPolynomial.bind₁_bind₁ _ _ F
  rw [h1, h2, h]

theorem bind_shift_padP (k : ℕ) (i : Fin k) (c : ℕ) :
    MvPolynomial.bind₁ (shiftFun k i c) (padP k) =
      (MvPolynomial.X i - MvPolynomial.C (c : ℂ) + MvPolynomial.C ((k : ℂ) + 1)) *
        ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X j + MvPolynomial.C ((k : ℂ) + 1)) := by
  unfold padP
  rw [map_prod, ← Finset.mul_prod_erase Finset.univ
    (fun j => MvPolynomial.bind₁ (shiftFun k i c)
      (MvPolynomial.X j + MvPolynomial.C ((k : ℂ) + 1))) (Finset.mem_univ i)]
  congr 1
  · rw [map_add, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_C_right]
    unfold shiftFun
    rw [if_pos rfl]
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [map_add, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_C_right]
    unfold shiftFun
    rw [if_neg (Finset.ne_of_mem_erase hj)]

theorem padP_split (k : ℕ) (i : Fin k) :
    padP k = (MvPolynomial.X i + MvPolynomial.C ((k : ℂ) + 1)) *
      ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X j + MvPolynomial.C ((k : ℂ) + 1)) := by
  unfold padP
  rw [Finset.mul_prod_erase Finset.univ
    (fun j => (MvPolynomial.X j + MvPolynomial.C ((k : ℂ) + 1) : MvPolynomial (Fin k) ℂ))
    (Finset.mem_univ i)]

theorem fall_shift (k : ℕ) (i : Fin k) (c : ℕ) :
    (∏ u ∈ Finset.range c, (MvPolynomial.X i + MvPolynomial.C (((k + 1 : ℕ) : ℂ) - (u : ℂ)) :
        MvPolynomial (Fin k) ℂ)) *
      (MvPolynomial.X i - MvPolynomial.C (c : ℂ) + MvPolynomial.C ((k : ℂ) + 1)) =
      (MvPolynomial.X i + MvPolynomial.C ((k : ℂ) + 1)) * fallP k i c := by
  have h1 : (MvPolynomial.X i - MvPolynomial.C (c : ℂ) + MvPolynomial.C ((k : ℂ) + 1) :
      MvPolynomial (Fin k) ℂ) = MvPolynomial.X i + MvPolynomial.C (((k + 1 : ℕ) : ℂ) - (c : ℂ)) := by
    rw [map_sub]
    push_cast
    ring
  rw [h1, ← Finset.prod_range_succ
    (fun u => (MvPolynomial.X i + MvPolynomial.C (((k + 1 : ℕ) : ℂ) - (u : ℂ)) :
      MvPolynomial (Fin k) ℂ)) c, Finset.prod_range_succ']
  unfold fallP
  rw [mul_comm]
  congr 1
  · congr 2
    push_cast
    ring
  · refine Finset.prod_congr rfl fun u _ => ?_
    congr 2
    push_cast
    ring

theorem resHom_step (k c : ℕ) (hc : 1 ≤ c) (F : MvPolynomial (Fin (k + 1)) ℂ)
    (H : MvPolynomial (Fin k) ℂ) (hF : resHom k F = padP k * H) :
    resHom k (stepOp (k + 1) c F) = padP k * stepOp k c H := by
  unfold stepOp
  rw [map_sum, Fin.sum_univ_castSucc, map_mul (resHom k) (fallP (k + 1) (Fin.last k) c),
    resHom_fallP_last k c hc, zero_mul, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, resHom_comm_shift, hF, map_mul, bind_shift_padP, resHom_fallP, padP_split k i]
  have h := fall_shift k i c
  linear_combination (∏ j ∈ Finset.univ.erase i,
    (MvPolynomial.X j + MvPolynomial.C ((k : ℂ) + 1) : MvPolynomial (Fin k) ℂ)) *
    MvPolynomial.bind₁ (shiftFun k i c) H * h

theorem resHom_numPoly (k : ℕ) (cs : List ℕ) (h : ∀ c ∈ cs, 1 ≤ c) :
    resHom k (numPoly (k + 1) cs) = padP k * numPoly k cs := by
  induction cs with
  | nil => exact resHom_vdm k
  | cons c cs ih =>
    rw [numPoly_cons, numPoly_cons]
    exact resHom_step k c (h c List.mem_cons_self) _ _
      (ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')))

theorem quotPoly_restrict (k : ℕ) (cs : List ℕ) (h : ∀ c ∈ cs, 1 ≤ c) :
    restrictShifted (quotPoly (k + 1) cs) = quotPoly k cs := by
  have h1 := resHom_numPoly k cs h
  rw [numPoly_eq (k + 1) cs, numPoly_eq k cs, map_mul, resHom_vdm] at h1
  have h2 : (padP k * vdm k) * resHom k (quotPoly (k + 1) cs) =
      (padP k * vdm k) * quotPoly k cs := by
    rw [h1]
    ring
  exact mul_left_cancel₀ (mul_ne_zero (padP_ne k) (vdm_ne k)) h2

theorem sum_delta (k : ℕ) : ∑ i : Fin k, (k - 1 - i.val) = k * (k - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => k - 1 - i) k, Finset.sum_range_reflect (fun i => i) k,
    Finset.sum_range_id]

theorem eval_bind_eq (k : ℕ) (g : Fin k → ℂ) (h : Fin k → MvPolynomial (Fin k) ℂ)
    (F : MvPolynomial (Fin k) ℂ) :
    MvPolynomial.eval g (MvPolynomial.bind₁ h F) =
      MvPolynomial.eval (fun j => MvPolynomial.eval g (h j)) F :=
  MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℂ) g h F

theorem fact_split (n c : ℕ) (hc : c ≤ n) :
    (n.factorial : ℂ) =
      (∏ u ∈ Finset.range c, ((n : ℂ) - (u : ℂ))) * ((n - c).factorial : ℂ) := by
  rw [← Nat.factorial_mul_descFactorial hc, Nat.descFactorial_eq_prod_range]
  push_cast
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun u hu => ?_
  rw [Nat.cast_sub (by have := Finset.mem_range.mp hu; omega)]

theorem fall_zero (n c : ℕ) (hc : ¬ c ≤ n) :
    (∏ u ∈ Finset.range c, ((n : ℂ) - (u : ℂ))) = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr (not_le.mp hc)) (sub_self _)

theorem step_term (k : ℕ) (m : Fin k →₀ ℕ) (i : Fin k) (c r : ℕ) (G N : MvPolynomial (Fin k) ℂ)
    (ih : ∀ m' : Fin k →₀ ℕ, (∑ j, m' j) + c = ∑ j, m j →
      MvPolynomial.coeff m' G * ∏ j, ((m' j).factorial : ℂ) =
        (r.factorial : ℂ) * MvPolynomial.eval (fun j => (m' j : ℂ) - (k : ℂ)) N) :
    MvPolynomial.coeff m (MvPolynomial.X i ^ c * G) * ∏ j, ((m j).factorial : ℂ) =
      (r.factorial : ℂ) * (MvPolynomial.eval (fun j => (m j : ℂ) - (k : ℂ)) (fallP k i c) *
        MvPolynomial.eval (fun j => (m j : ℂ) - (k : ℂ))
          (MvPolynomial.bind₁ (shiftFun k i c) N)) := by
  have hfall : MvPolynomial.eval (fun j => (m j : ℂ) - (k : ℂ)) (fallP k i c) =
      ∏ u ∈ Finset.range c, ((m i : ℂ) - (u : ℂ)) := by
    unfold fallP
    rw [map_prod]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [map_add, MvPolynomial.eval_X, MvPolynomial.eval_C]
    ring
  rw [hfall, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
  by_cases hc : c ≤ m i
  · have hle : Finsupp.single i c ≤ m := Finsupp.single_le_iff.mpr hc
    rw [if_pos hle, one_mul]
    have hmi : (m - Finsupp.single i c) i = m i - c := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
    have hmj : ∀ j, j ≠ i → (m - Finsupp.single i c) j = m j := by
      intro j hj
      rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm hj), Nat.sub_zero]
    have hsum : (∑ j, (m - Finsupp.single i c) j) + c = ∑ j, m j := by
      have h1 : ∀ j, m j = (m - Finsupp.single i c) j + Finsupp.single i c j := by
        intro j
        rw [← Finsupp.add_apply, tsub_add_cancel_of_le hle]
      rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib]
      congr 1
      simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h := ih (m - Finsupp.single i c) hsum
    have hfun : (fun j => MvPolynomial.eval (fun j => (m j : ℂ) - (k : ℂ)) (shiftFun k i c j)) =
        fun j => ((m - Finsupp.single i c) j : ℂ) - (k : ℂ) := by
      funext j
      unfold shiftFun
      by_cases hj : j = i
      · rw [if_pos hj, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, hj, hmi, Nat.cast_sub hc]
        ring
      · rw [if_neg hj, MvPolynomial.eval_X, hmj j hj]
    have hfac : ∏ j, ((m j).factorial : ℂ) = (∏ u ∈ Finset.range c, ((m i : ℂ) - (u : ℂ))) *
        ∏ j, (((m - Finsupp.single i c) j).factorial : ℂ) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => ((m j).factorial : ℂ)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ
          (fun j => (((m - Finsupp.single i c) j).factorial : ℂ)) (Finset.mem_univ i),
        hmi, fact_split (m i) c hc]
      have he : ∏ j ∈ Finset.univ.erase i, (((m - Finsupp.single i c) j).factorial : ℂ) =
          ∏ j ∈ Finset.univ.erase i, ((m j).factorial : ℂ) :=
        Finset.prod_congr rfl fun j hj => by rw [hmj j (Finset.ne_of_mem_erase hj)]
      rw [he]
      ring
    rw [eval_bind_eq, hfun, hfac]
    linear_combination (∏ u ∈ Finset.range c, ((m i : ℂ) - (u : ℂ))) * h
  · have hle : ¬ Finsupp.single i c ≤ m := fun h => hc (Finsupp.single_le_iff.mp h)
    rw [if_neg hle, fall_zero (m i) c hc]
    ring

noncomputable def dexp (k : ℕ) (σ : Equiv.Perm (Fin k)) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => ((σ.symm j).rev : ℕ))

theorem dexp_apply (k : ℕ) (σ : Equiv.Perm (Fin k)) (j : Fin k) :
    dexp k σ j = ((σ.symm j).rev : ℕ) := rfl

theorem vdm_expand (k : ℕ) :
    vdm k = ∑ σ : Equiv.Perm (Fin k), MvPolynomial.C (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
      MvPolynomial.monomial (dexp k σ) (1 : ℂ) := by
  rw [vdm_eq_det, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_intCast]
  congr 1
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    ← Equiv.prod_comp σ (fun j => (MvPolynomial.X j : MvPolynomial (Fin k) ℂ) ^ (dexp k σ j))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Matrix.projVandermonde_apply, one_pow, one_mul, dexp_apply, Equiv.symm_apply_apply]

theorem vdm_eval_det (k : ℕ) (v : Fin k → ℂ) :
    ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (v i - v j) =
      ∑ σ : Equiv.Perm (Fin k), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
        ∏ i : Fin k, ∏ u ∈ Finset.range (i.rev : ℕ), (v (σ i) - (u : ℂ)) := by
  have h1 : (Matrix.vandermonde v).det =
      (Matrix.of fun i j : Fin k => Polynomial.eval (v i) (descPochhammer ℂ (j : ℕ))).det :=
    Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v (fun j => descPochhammer ℂ (j : ℕ))
      (fun j => descPochhammer_natDegree ℂ j) (fun j => monic_descPochhammer ℂ j)
  have h2 : ((Matrix.of fun i j : Fin k =>
      Polynomial.eval (v i) (descPochhammer ℂ (j : ℕ))).submatrix id Fin.revPerm).det =
      ((Matrix.vandermonde v).submatrix id Fin.revPerm).det := by
    rw [Matrix.det_permute', Matrix.det_permute', h1]
  have h3 : (Matrix.vandermonde v).submatrix id Fin.revPerm =
      Matrix.projVandermonde (fun _ : Fin k => (1 : ℂ)) v := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, Matrix.vandermonde_apply,
      Fin.val_rev, Matrix.projVandermonde_apply, one_pow, one_mul]
  have h4 := Matrix.det_projVandermonde (fun _ : Fin k => (1 : ℂ)) v
  have h5 : ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (v i - v j) =
      (Matrix.projVandermonde (fun _ : Fin k => (1 : ℂ)) v).det := by
    rw [h4]
    refine Finset.prod_congr rfl fun i _ => ?_
    refine Finset.prod_congr ?_ fun j _ => ?_
    · ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
    · ring
  rw [h5, ← h3, ← h2, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Matrix.submatrix_apply, Matrix.of_apply, id, Fin.revPerm_apply,
    descPochhammer_eval_eq_prod_range]

theorem vdm_eval_m (k : ℕ) (m : Fin k →₀ ℕ) :
    MvPolynomial.eval (fun i => (m i : ℂ) - (k : ℂ)) (vdm k) =
      ∑ σ : Equiv.Perm (Fin k), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
        ∏ i : Fin k, ∏ u ∈ Finset.range (i.rev : ℕ), ((m (σ i) : ℂ) - (u : ℂ)) := by
  rw [← vdm_eval_det k (fun i => (m i : ℂ))]
  unfold vdm
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X]
  ring

theorem coeff_term (k r : ℕ) (m : Fin k →₀ ℕ) (hm : ∑ i, m i = r + k * (k - 1) / 2)
    (σ : Equiv.Perm (Fin k)) :
    MvPolynomial.coeff m (MvPolynomial.monomial (dexp k σ) (1 : ℂ) *
        (∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℂ)) ^ r) *
        ∏ j, ((m j).factorial : ℂ) =
      (r.factorial : ℂ) *
        ∏ i : Fin k, ∏ u ∈ Finset.range (i.rev : ℕ), ((m (σ i) : ℂ) - (u : ℂ)) := by
  have hprod : ∏ i : Fin k, ∏ u ∈ Finset.range (i.rev : ℕ), ((m (σ i) : ℂ) - (u : ℂ)) =
      ∏ j : Fin k, ∏ u ∈ Finset.range (dexp k σ j), ((m j : ℂ) - (u : ℂ)) := by
    rw [← Equiv.prod_comp σ (fun j => ∏ u ∈ Finset.range (dexp k σ j), ((m j : ℂ) - (u : ℂ)))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [dexp_apply, Equiv.symm_apply_apply]
  rw [hprod, MvPolynomial.coeff_monomial_mul']
  by_cases hle : dexp k σ ≤ m
  · have hle' : ∀ j, dexp k σ j ≤ m j := fun j => hle j
    have hd : ∑ j, dexp k σ j = k * (k - 1) / 2 := by
      rw [← sum_delta k, ← Equiv.sum_comp σ (fun j => dexp k σ j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dexp_apply, Equiv.symm_apply_apply, Fin.val_rev]
      omega
    have hadd : ∑ j, (m - dexp k σ) j + ∑ j, dexp k σ j = ∑ j, m j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finsupp.tsub_apply, Nat.sub_add_cancel (hle' j)]
    have hr : ∑ j, (m - dexp k σ) j = r := by omega
    have hsum : (m - dexp k σ).sum (fun _ e => e) = r := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact hr
    rw [if_pos hle, one_mul, MvPolynomial.coeff_sum_X_pow_of_fintype, if_pos hsum]
    have hfac : ∏ j, ((m j).factorial : ℂ) =
        (∏ j : Fin k, ∏ u ∈ Finset.range (dexp k σ j), ((m j : ℂ) - (u : ℂ))) *
          ∏ j, (((m - dexp k σ) j).factorial : ℂ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Finsupp.tsub_apply]
      exact fact_split (m j) (dexp k σ j) (hle' j)
    have hmult : ((m - dexp k σ).multinomial : ℂ) *
        ∏ j, (((m - dexp k σ) j).factorial : ℂ) = (r.factorial : ℂ) := by
      rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
      have hs := Nat.multinomial_spec Finset.univ (⇑(m - dexp k σ))
      rw [hr] at hs
      rw [← hs]
      push_cast
      ring
    rw [hfac]
    linear_combination (∏ j : Fin k, ∏ u ∈ Finset.range (dexp k σ j), ((m j : ℂ) - (u : ℂ))) * hmult
  · rw [if_neg hle]
    obtain ⟨j, hj⟩ : ∃ j, ¬ dexp k σ j ≤ m j := by
      by_contra h
      exact hle (fun j => not_not.mp (fun hj => h ⟨j, hj⟩))
    have hz : ∏ j : Fin k, ∏ u ∈ Finset.range (dexp k σ j), ((m j : ℂ) - (u : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (fall_zero (m j) (dexp k σ j) hj)
    rw [hz]
    ring

theorem base_link (k r : ℕ) (m : Fin k →₀ ℕ) (hm : ∑ i, m i = r + k * (k - 1) / 2) :
    MvPolynomial.coeff m (vdm k *
        (∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℂ) ^ 1) ^ r) *
        ∏ j, ((m j).factorial : ℂ) =
      (r.factorial : ℂ) * MvPolynomial.eval (fun i => (m i : ℂ) - (k : ℂ)) (vdm k) := by
  have hp : (∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℂ) ^ 1) =
      ∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℂ) := by
    simp only [pow_one]
  rw [hp, vdm_eval_m]
  conv_lhs => rw [vdm_expand]
  rw [Finset.sum_mul, MvPolynomial.coeff_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_assoc, MvPolynomial.coeff_C_mul, mul_assoc, coeff_term k r m hm σ]
  ring

theorem coeff_linkF (k : ℕ) (cs : List ℕ) (r : ℕ) :
    ∀ m : Fin k →₀ ℕ, ∑ i, m i = cs.sum + r + k * (k - 1) / 2 →
      MvPolynomial.coeff m (vdm k *
          ((cs.map fun c => ∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℂ) ^ c).prod *
            (∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℂ) ^ 1) ^ r)) *
          ∏ i, ((m i).factorial : ℂ) =
        (r.factorial : ℂ) * MvPolynomial.eval (fun i => (m i : ℂ) - (k : ℂ)) (numPoly k cs) := by
  induction cs with
  | nil =>
    intro m hm
    simp only [List.map_nil, List.prod_nil, one_mul]
    exact base_link k r m (by simpa only [List.sum_nil, zero_add] using hm)
  | cons c cs ih =>
    intro m hm
    have hG : vdm k * (((c :: cs).map fun c =>
          ∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℂ) ^ c).prod *
          (∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℂ) ^ 1) ^ r) =
        ∑ i : Fin k, MvPolynomial.X i ^ c * (vdm k *
          ((cs.map fun c => ∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℂ) ^ c).prod *
            (∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℂ) ^ 1) ^ r)) := by
      rw [List.map_cons, List.prod_cons, ← Finset.sum_mul]
      ring
    have hN : numPoly k (c :: cs) =
        ∑ i : Fin k, fallP k i c * MvPolynomial.bind₁ (shiftFun k i c) (numPoly k cs) := rfl
    rw [hG, hN, MvPolynomial.coeff_sum, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    refine step_term k m i c r _ _ (fun m' hm' => ih m' ?_)
    rw [List.sum_cons] at hm
    omega

theorem coeff_link (k : ℕ) (cs : List ℕ) (r : ℕ) (e : Fin k → ℕ)
    (he : ∑ i, e i = cs.sum + r + k * (k - 1) / 2) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm e)
        (vdm k * ((cs.map fun c => ∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℂ) ^ c).prod *
          (∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℂ) ^ 1) ^ r)) *
        ∏ i, ((e i).factorial : ℂ) =
      (r.factorial : ℂ) * MvPolynomial.eval (fun i => (e i : ℂ) - (k : ℂ)) (numPoly k cs) :=
  coeff_linkF k cs r (Finsupp.equivFunOnFinite.symm e) he

theorem list_sum_getD (l : List ℕ) :
    ∑ i ∈ Finset.range l.length, (l[i]?).getD 0 = l.sum := by
  induction l with
  | nil => simp only [List.length_nil, Finset.range_zero, not_lt_zero, not_false_eq_true,
    getElem?_neg, Option.getD_none, Finset.sum_const_zero, List.sum_nil]
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    rw [ih, add_comm]

theorem rowLength_sum {m : ℕ} (shape : Nat.Partition m) :
    ∑ i : Fin shape.parts.card, rowLength shape i = m := by
  unfold rowLength
  rw [Fin.sum_univ_eq_sum_range (fun i => ((shape.parts.sort (· ≥ ·))[i]?).getD 0)
    shape.parts.card]
  have h := list_sum_getD (shape.parts.sort (· ≥ ·))
  rw [Multiset.length_sort] at h
  rw [h]
  have h2 : ((shape.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ).sum = m := by
    rw [Multiset.sort_eq]
    exact shape.parts_sum
  rwa [Multiset.sum_coe] at h2

theorem list_anti (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) (i j : ℕ) (h : i ≤ j) :
    (l[j]?).getD 0 ≤ (l[i]?).getD 0 := by
  by_cases hj : j < l.length
  · have hi : i < l.length := lt_of_le_of_lt h hj
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hi, Option.getD_some,
      Option.getD_some]
    rcases Nat.lt_or_eq_of_le h with hlt | heq
    · exact List.pairwise_iff_getElem.mp hl i j hi hj hlt
    · subst heq
      exact le_rfl
  · rw [List.getElem?_eq_none (not_lt.mp hj)]
    exact Nat.zero_le _

theorem rowLength_anti {m : ℕ} (shape : Nat.Partition m) (i j : ℕ) (h : i ≤ j) :
    rowLength shape j ≤ rowLength shape i := by
  unfold rowLength
  exact list_anti _ (Multiset.pairwise_sort _ _) i j h

theorem rowLength_zero {m : ℕ} (shape : Nat.Partition m) (i : ℕ) (h : shape.parts.card ≤ i) :
    rowLength shape i = 0 := by
  unfold rowLength
  rw [List.getElem?_eq_none (by rw [Multiset.length_sort]; exact h)]
  rfl

theorem vdm_eval_ne (k : ℕ) (x : Fin k → ℂ) (hx : Function.Injective x) :
    MvPolynomial.eval x (vdm k) ≠ 0 := by
  unfold vdm
  rw [map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  rw [map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X, sub_ne_zero]
  exact fun h => (ne_of_lt (Finset.mem_filter.mp hj).2) (hx h)

theorem point_inj {m : ℕ} (shape : Nat.Partition m) (k : ℕ) :
    Function.Injective (fun i : Fin k => (rowLength shape i : ℂ) - ((i.val : ℂ) + 1)) := by
  intro i j h
  have h' : ((rowLength shape i + j.val : ℕ) : ℂ) = ((rowLength shape j + i.val : ℕ) : ℂ) := by
    push_cast
    linear_combination h
  have h'' : rowLength shape i + j.val = rowLength shape j + i.val := by exact_mod_cast h'
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · have := rowLength_anti shape i j hlt.le
    omega
  · exact Fin.ext heq
  · have := rowLength_anti shape j i hgt.le
    omega

theorem eval_restrictShifted (k : ℕ) (g : Fin (k + 1) → ℂ) (hg : g (Fin.last k) = -((k : ℂ) + 1))
    (p : MvPolynomial (Fin (k + 1)) ℂ) :
    MvPolynomial.eval (fun i : Fin k => g i.castSucc) (restrictShifted p) = MvPolynomial.eval g p := by
  unfold restrictShifted
  simp only [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
  congr 2
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [neg_add_rev, MvPolynomial.C_add, MvPolynomial.C_neg, MvPolynomial.C_1, map_natCast,
    Fin.lastCases_last, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_add, MvPolynomial.eval₂_neg,
    MvPolynomial.eval₂_one, MvPolynomial.eval₂_natCast, hg]
  · simp only [neg_add_rev, MvPolynomial.C_add, MvPolynomial.C_neg, MvPolynomial.C_1, map_natCast,
    Fin.lastCases_castSucc, MvPolynomial.eval₂Hom_X']

noncomputable def zfac {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℂ :=
  ((σ.cycleType.prod * ∏ c ∈ σ.cycleType.toFinset, (σ.cycleType.count c).factorial : ℕ) : ℂ)

theorem class_size {n : ℕ} (m : ℕ) (hm : n ≤ m) (σ : Equiv.Perm (Fin n)) :
    ((Finset.univ.filter fun τ : Equiv.Perm (Fin m) => τ.cycleType = σ.cycleType).card : ℂ) *
      (((m - σ.support.card).factorial : ℂ) * zfac σ) = (m.factorial : ℂ) := by
  have h : (Finset.univ.filter fun τ : Equiv.Perm (Fin m) => τ.cycleType = σ.cycleType).card *
      ((m - σ.support.card).factorial * σ.cycleType.prod *
        (∏ c ∈ σ.cycleType.toFinset, (σ.cycleType.count c).factorial)) = m.factorial := by
    have h := Equiv.Perm.card_of_cycleType_mul_eq (Fin m) σ.cycleType
    rw [if_pos] at h
    · simpa only [Fintype.card_fin, Equiv.Perm.sum_cycleType] using h
    · refine ⟨?_, fun a ha => Equiv.Perm.two_le_of_mem_cycleType ha⟩
      rw [Equiv.Perm.sum_cycleType, Fintype.card_fin]
      exact (Finset.card_le_univ _).trans (by simpa only [Fintype.card_fin] using hm)
  unfold zfac
  rw [← h]
  push_cast
  ring

theorem zfac_ne {n : ℕ} (σ : Equiv.Perm (Fin n)) : zfac σ ≠ 0 := by
  unfold zfac
  rw [Nat.cast_ne_zero]
  refine Nat.mul_ne_zero ?_ ?_
  · exact (Multiset.prod_pos fun a ha =>
      lt_of_lt_of_le zero_lt_two (Equiv.Perm.two_le_of_mem_cycleType ha)).ne'
  · exact Finset.prod_ne_zero_iff.mpr fun c _ => Nat.factorial_ne_zero _

theorem prod_map_toList (k : ℕ) (s : Multiset ℕ) (f : ℕ → MvPolynomial (Fin k) ℂ) :
    (s.map f).prod = (s.toList.map f).prod := by
  conv_lhs => rw [← Multiset.coe_toList s]
  rw [Multiset.map_coe, Multiset.prod_coe]

theorem ratio_algebra (A D E v q z cnt rf mf : ℂ) (h1 : A * E = rf * (v * q)) (h2 : D * E = mf * v)
    (h3 : cnt * (rf * z) = mf) (hE : E ≠ 0) (hv : v ≠ 0) (hmf : mf ≠ 0) :
    q = z * (cnt * A / D) := by
  have hD : D ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h2
    exact (mul_ne_zero hmf hv) h2.symm
  rw [mul_div_assoc', eq_div_iff hD]
  refine mul_right_cancel₀ hE ?_
  linear_combination q * h2 - z * cnt * h1 - v * q * h3

theorem character_eq {m : ℕ} (shape : Nat.Partition m) (cycles : Multiset ℕ) :
    character shape cycles =
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm
          (fun i : Fin shape.parts.card => rowLength shape i + (shape.parts.card - 1 - i.val)))
        (vdm shape.parts.card * (cycles.map fun r => ∑ i : Fin shape.parts.card,
          (MvPolynomial.X i : MvPolynomial (Fin shape.parts.card) ℂ) ^ r).prod) := rfl

theorem eval_card {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : ℕ) (hm : n ≤ m) (shape : Nat.Partition m) :
    MvPolynomial.eval (fun i : Fin shape.parts.card => (rowLength shape i : ℂ) - ((i.val : ℂ) + 1))
        (quotPoly shape.parts.card σ.cycleType.toList) =
      zfac σ * (((Finset.univ.filter fun τ : Equiv.Perm (Fin m) => τ.cycleType = σ.cycleType).card : ℂ) *
        character shape (extendedCycleType m σ) / character shape (Multiset.replicate m 1)) := by
  have hsupp : σ.cycleType.toList.sum = σ.support.card := by
    rw [Multiset.sum_toList, Equiv.Perm.sum_cycleType]
  have hle : σ.support.card ≤ m := (Finset.card_le_univ _).trans (by simpa only [Fintype.card_fin] using hm)
  have hsumE : ∑ i : Fin shape.parts.card, (rowLength shape i + (shape.parts.card - 1 - i.val)) =
      m + shape.parts.card * (shape.parts.card - 1) / 2 := by
    rw [Finset.sum_add_distrib, rowLength_sum, sum_delta]
  have hpt : (fun i : Fin shape.parts.card =>
      ((rowLength shape i + (shape.parts.card - 1 - i.val) : ℕ) : ℂ) - (shape.parts.card : ℂ)) =
      fun i : Fin shape.parts.card => (rowLength shape i : ℂ) - ((i.val : ℂ) + 1) := by
    funext i
    have hi : i.val + 1 ≤ shape.parts.card := i.isLt
    have h0 : shape.parts.card - 1 - i.val + (i.val + 1) = shape.parts.card := by omega
    have hc : ((shape.parts.card - 1 - i.val : ℕ) : ℂ) + ((i.val : ℂ) + 1) = (shape.parts.card : ℂ) := by
      exact_mod_cast h0
    push_cast
    linear_combination hc
  have h1 := coeff_link shape.parts.card σ.cycleType.toList (m - σ.support.card)
    (fun i => rowLength shape i + (shape.parts.card - 1 - i.val))
    (by simp only [hsupp, Nat.add_sub_cancel' hle]; exact hsumE)
  have h2 := coeff_link shape.parts.card [] m
    (fun i => rowLength shape i + (shape.parts.card - 1 - i.val))
    (by simp only [List.sum_nil, zero_add]; exact hsumE)
  rw [hpt, numPoly_eq, map_mul] at h1
  rw [hpt] at h2
  have hN : numPoly shape.parts.card [] = vdm shape.parts.card := rfl
  rw [hN] at h2
  simp only [List.map_nil, List.prod_nil, one_mul] at h2
  have hA : character shape (extendedCycleType m σ) =
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm
          (fun i : Fin shape.parts.card => rowLength shape i + (shape.parts.card - 1 - i.val)))
        (vdm shape.parts.card * ((σ.cycleType.toList.map fun c => ∑ i : Fin shape.parts.card,
          (MvPolynomial.X i : MvPolynomial (Fin shape.parts.card) ℂ) ^ c).prod *
          (∑ i : Fin shape.parts.card,
            (MvPolynomial.X i : MvPolynomial (Fin shape.parts.card) ℂ) ^ 1) ^ (m - σ.support.card))) := by
    rw [character_eq]
    unfold extendedCycleType
    rw [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate,
      prod_map_toList]
  have hD : character shape (Multiset.replicate m 1) =
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm
          (fun i : Fin shape.parts.card => rowLength shape i + (shape.parts.card - 1 - i.val)))
        (vdm shape.parts.card * (∑ i : Fin shape.parts.card,
            (MvPolynomial.X i : MvPolynomial (Fin shape.parts.card) ℂ) ^ 1) ^ m) := by
    rw [character_eq, Multiset.map_replicate, Multiset.prod_replicate]
  rw [← hA] at h1
  rw [← hD] at h2
  exact ratio_algebra _ _ _ _ _ _ _ _ _ h1 h2 (class_size m hm σ)
    (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (vdm_eval_ne _ _ (point_inj shape _)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))

theorem eval_ge {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : ℕ) (hm : n ≤ m) (shape : Nat.Partition m)
    (k : ℕ) (hk : shape.parts.card ≤ k) :
    MvPolynomial.eval (fun i : Fin k => (rowLength shape i : ℂ) - ((i.val : ℂ) + 1))
        (quotPoly k σ.cycleType.toList) =
      zfac σ * (((Finset.univ.filter fun τ : Equiv.Perm (Fin m) => τ.cycleType = σ.cycleType).card : ℂ) *
        character shape (extendedCycleType m σ) / character shape (Multiset.replicate m 1)) := by
  induction k, hk using Nat.le_induction with
  | base => exact eval_card σ m hm shape
  | succ k hk ih =>
    rw [← ih, ← quotPoly_restrict k σ.cycleType.toList (fun c hc =>
      le_trans (Nat.le_succ 1) (Equiv.Perm.two_le_of_mem_cycleType (Multiset.mem_toList.mp hc)))]
    have hg : ((rowLength shape (Fin.last k).val : ℕ) : ℂ) - (((Fin.last k).val : ℂ) + 1) =
        -((k : ℂ) + 1) := by
      rw [Fin.val_last, rowLength_zero shape k hk, Nat.cast_zero, zero_sub]
    exact (eval_restrictShifted k _ hg _).symm

end Mo325212Corrected

open scoped BigOperators in
open OMA.S_mo_325212 Mo325212Corrected MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_325212.main := by
  intro n σ
  refine ⟨σ.cycleType.toList.sum,
    fun k => MvPolynomial.C (zfac σ)⁻¹ * quotPoly k σ.cycleType.toList, ?_, ?_, ?_, ?_⟩
  · intro k
    beta_reduce
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact quotPoly_deg k _
  · intro k τ
    beta_reduce
    rw [map_mul, MvPolynomial.rename_C, quotPoly_symm]
  · intro k
    beta_reduce
    unfold restrictShifted
    rw [map_mul, MvPolynomial.bind₁_C_right]
    congr 1
    exact quotPoly_restrict k _ (fun c hc =>
      le_trans (Nat.le_succ 1) (Equiv.Perm.two_le_of_mem_cycleType (Multiset.mem_toList.mp hc)))
  · intro m hm shape k hk
    beta_reduce
    rw [map_mul, MvPolynomial.eval_C, eval_ge σ m hm shape k hk, ← mul_assoc,
      inv_mul_cancel₀ (zfac_ne σ), one_mul]
