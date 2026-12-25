import OMAStatements.S_mo_287724

import Mathlib

/-!
# The d-fold identity for expected characteristic polynomials under the row-sum hypothesis

Only `0 < n`, the row sums, `M.charpoly = (X - 1) * p` and `0 < d` are used. The two-matrix identity of Marcus,
Spielman and Srivastava is reproved here by a finite argument for arbitrary real matrices with constant row
sums (no orthogonal group, no minors):
- `p345_step1`: for Y with zero row sums and any N, the sum over permutations σ of det(N + P_σ Y P_σᵀ) depends on
  Y only through the coefficients of the characteristic polynomial of −Y. (Row expansion of the determinant;
  for rows that are basis vectors, induction on the number of rows leaving the chosen row set, by Cramer's rule
  adj(M)·M·1 = det(M)·1 and the sign change under a transposition.)
- `p345_step2`: the universal coefficients are identified with the test matrices Y = t(n·1 − J), J the all-ones
  matrix, where everything is explicit.
- `p345_two_matrix`: Σ_σ charpoly(A + P_σ B P_σᵀ) = n!·(X − (a+b))·boxplus (n−1) (χ_A/(X−a)) (χ_B/(X−b)) for row
  sums a, b.
- `p345_claim`: induction on d, by linearity of `boxplus` in its first argument.
-/

namespace Mo287724Corrected
open OMA.S_mo_287724 Polynomial

/-- Rows in `R` from `N`, the other rows from `Y`. -/
def p345_mix {n : ℕ} (R : Finset (Fin n)) (N Y : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun r => if r ∈ R then N r else Y r

/-- The 0/1 matrix whose row `r` is the basis vector `e_(f r)`. -/
def p345_E {n : ℕ} (f : Fin n → Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun r c => if c = f r then 1 else 0

theorem p345_mix_apply {n : ℕ} (R : Finset (Fin n)) (N Y : Matrix (Fin n) (Fin n) ℝ)
    (r c : Fin n) : p345_mix R N Y r c = if r ∈ R then N r c else Y r c := by
  unfold p345_mix
  split_ifs <;> rfl

/-- C1: the determinant of a sum, expanded by rows. -/
theorem p345_det_add {n : ℕ} (N Y : Matrix (Fin n) (Fin n) ℝ) :
    (N + Y).det = ∑ R : Finset (Fin n), (p345_mix R N Y).det := by
  have h := (Matrix.detRowAlternating (n := Fin n) (R := ℝ)).toMultilinearMap.map_add_univ N Y
  exact h

/-- C2 (Cramer): one row of the basis part may be redirected to any column `s`. -/
theorem p345_cramer {n : ℕ} (R : Finset (Fin n)) (f : Fin n → Fin n) (s : Fin n)
    (Y : Matrix (Fin n) (Fin n) ℝ) (hY : ∀ i, ∑ j, Y i j = 0) :
    (p345_mix R (p345_E f) Y).det =
      ∑ q ∈ R, (p345_mix R (p345_E (Function.update f q s)) Y).det := by
  have h1 : (p345_mix R (p345_E f) Y).mulVec (fun _ => (1 : ℝ)) =
      fun r => if r ∈ R then (1 : ℝ) else 0 := by
    funext r
    simp only [Matrix.mulVec, dotProduct, mul_one, p345_mix_apply]
    by_cases hr : r ∈ R
    · simp [hr, p345_E]
    · simp [hr, hY r]
  have h2 : ((p345_mix R (p345_E f) Y).adjugate.mulVec
      ((p345_mix R (p345_E f) Y).mulVec (fun _ => (1 : ℝ)))) s =
      (p345_mix R (p345_E f) Y).det := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp
  rw [h1] at h2
  rw [← h2]
  simp only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
    Finset.univ_inter, Matrix.adjugate_apply]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  congr 1
  ext r c
  by_cases hrq : r = q
  · subst hrq
    simp [p345_mix_apply, p345_E, hq, Pi.single_apply]
  · simp [p345_mix_apply, p345_E, Matrix.updateRow_ne hrq, Function.update_of_ne hrq]

/-- C3 (symmetry): composing `f` with a permutation that fixes the complement of `R`. -/
theorem p345_symm {n : ℕ} (R : Finset (Fin n)) (f : Fin n → Fin n)
    (ρ : Equiv.Perm (Fin n)) (hρ : ∀ x, x ∉ R → ρ x = x) (Y : Matrix (Fin n) (Fin n) ℝ) :
    ∑ σ : Equiv.Perm (Fin n),
        (p345_mix R (p345_E (ρ ∘ f)) (OMA.S_mo_287724.permConjugate σ Y)).det =
      ((Equiv.Perm.sign ρ : ℤ) : ℝ) * ∑ σ : Equiv.Perm (Fin n),
        (p345_mix R (p345_E f) (OMA.S_mo_287724.permConjugate σ Y)).det := by
  have key : ∀ σ : Equiv.Perm (Fin n),
      (p345_mix R (p345_E (ρ ∘ f)) (OMA.S_mo_287724.permConjugate σ Y)).det =
        ((Equiv.Perm.sign ρ : ℤ) : ℝ) *
          (p345_mix R (p345_E f) (OMA.S_mo_287724.permConjugate (ρ⁻¹ * σ) Y)).det := by
    intro σ
    have h : p345_mix R (p345_E (ρ ∘ f)) (OMA.S_mo_287724.permConjugate σ Y) =
        (p345_mix R (p345_E f) (OMA.S_mo_287724.permConjugate (ρ⁻¹ * σ) Y)).submatrix id
          (ρ⁻¹ : Equiv.Perm (Fin n)) := by
      ext r c
      by_cases hr : r ∈ R
      · simp only [p345_mix_apply, hr, if_true, Matrix.submatrix_apply, id, p345_E,
          Function.comp_apply]
        by_cases hc : c = ρ (f r)
        · simp [hc]
        · have : ¬ ρ.symm c = f r := by
            intro h'
            apply hc
            rw [← h']
            simp
          simp [hc, this]
      · simp only [p345_mix_apply, hr, if_false, Matrix.submatrix_apply, id,
          OMA.S_mo_287724.permConjugate]
        have e1 : (ρ⁻¹ * σ).symm r = σ.symm r := by
          have : (ρ⁻¹ * σ).symm r = σ.symm (ρ r) := rfl
          rw [this, hρ r hr]
        have e2 : (ρ⁻¹ * σ).symm (ρ⁻¹ c) = σ.symm c := by
          have : (ρ⁻¹ * σ).symm (ρ⁻¹ c) = σ.symm (ρ (ρ⁻¹ c)) := rfl
          rw [this]
          simp
        rw [e1, e2]
    rw [h, Matrix.det_permute']
    simp
  rw [Finset.sum_congr rfl (fun σ _ => key σ), ← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft ρ⁻¹)
    (fun σ => (p345_mix R (p345_E f) (OMA.S_mo_287724.permConjugate σ Y)).det)

/-- C4 (base): if `f` permutes `R`, the basis part is a row permutation of the identity. -/
theorem p345_base {n : ℕ} (R : Finset (Fin n)) (f : Fin n → Fin n)
    (hinj : ∀ x ∈ R, ∀ y ∈ R, f x = f y → x = y) (hmap : ∀ r ∈ R, f r ∈ R) :
    ∃ ε : ℝ, ∀ Y : Matrix (Fin n) (Fin n) ℝ,
      (p345_mix R (p345_E f) Y).det = ε * (p345_mix R 1 Y).det := by
  have hg : Function.Injective (fun x : Fin n => if x ∈ R then f x else x) := by
    intro x y hxy
    by_cases hx : x ∈ R <;> by_cases hy : y ∈ R
    · simp only [hx, hy, if_true] at hxy
      exact hinj x hx y hy hxy
    · simp only [hx, hy, if_true, if_false] at hxy
      exact absurd (hxy ▸ hmap x hx) hy
    · simp only [hx, hy, if_true, if_false] at hxy
      exact absurd (hxy ▸ hmap y hy) hx
    · simpa only [hx, hy, if_false] using hxy
  refine ⟨((Equiv.Perm.sign (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hg)) : ℤ) : ℝ),
    fun Y => ?_⟩
  have h : p345_mix R (p345_E f) Y =
      (p345_mix R 1 Y).submatrix (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hg))
        id := by
    ext r c
    by_cases hr : r ∈ R
    · simp [p345_mix_apply, p345_E, hr, hmap r hr, Matrix.one_apply, eq_comm]
    · simp [p345_mix_apply, hr]
  rw [h, Matrix.det_permute]

/-- The sum over all conjugates of `Y` of the determinant of the mixed matrix. -/
noncomputable def p345_T {n : ℕ} (R : Finset (Fin n)) (N Y : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), (p345_mix R N (OMA.S_mo_287724.permConjugate σ Y)).det

theorem p345_conj_rowsum {n : ℕ} (σ : Equiv.Perm (Fin n)) (Y : Matrix (Fin n) (Fin n) ℝ)
    (a : ℝ) (hY : ∀ i, ∑ j, Y i j = a) (i : Fin n) :
    ∑ j, OMA.S_mo_287724.permConjugate σ Y i j = a := by
  unfold OMA.S_mo_287724.permConjugate
  simp only [Matrix.submatrix_apply]
  rw [Equiv.sum_comp σ.symm (fun j => Y (σ.symm i) j)]
  exact hY _

theorem p345_noninj {n : ℕ} (R : Finset (Fin n)) (f : Fin n → Fin n)
    (h : ¬ ∀ x ∈ R, ∀ y ∈ R, f x = f y → x = y) (Y : Matrix (Fin n) (Fin n) ℝ) :
    (p345_mix R (p345_E f) Y).det = 0 := by
  push Not at h
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := h
  apply Matrix.det_zero_of_row_eq hne
  funext c
  simp [p345_mix_apply, p345_E, hx, hy, hxy]

/-- C5 (Lemma A'): for basis rows the averaged determinant is a universal multiple of the
one for the identity. -/
theorem p345_lemA' {n : ℕ} (R : Finset (Fin n)) :
    ∀ (k : ℕ) (f : Fin n → Fin n), (R.filter (fun r => f r ∉ R)).card = k →
      ∃ w : ℝ, ∀ Y : Matrix (Fin n) (Fin n) ℝ, (∀ i, ∑ j, Y i j = 0) →
        p345_T R (p345_E f) Y = w * p345_T R 1 Y := by
  intro k
  induction k with
  | zero =>
    intro f hk
    by_cases hinj : ∀ x ∈ R, ∀ y ∈ R, f x = f y → x = y
    · have hmap : ∀ r ∈ R, f r ∈ R := by
        intro r hr
        by_contra h
        have hmem : r ∈ R.filter (fun r => f r ∉ R) := Finset.mem_filter.mpr ⟨hr, h⟩
        rw [Finset.card_eq_zero] at hk
        rw [hk] at hmem
        exact absurd hmem (Finset.notMem_empty r)
      obtain ⟨ε, hε⟩ := p345_base R f hinj hmap
      refine ⟨ε, fun Y _ => ?_⟩
      unfold p345_T
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun σ _ => hε _)
    · refine ⟨0, fun Y _ => ?_⟩
      unfold p345_T
      rw [zero_mul]
      exact Finset.sum_eq_zero (fun σ _ => p345_noninj R f hinj _)
  | succ k ih =>
    intro f hk
    by_cases hinj : ∀ x ∈ R, ∀ y ∈ R, f x = f y → x = y
    · -- a row that leaves `R`
      have hne : (R.filter (fun r => f r ∉ R)).Nonempty := by
        rw [← Finset.card_pos, hk]
        exact Nat.succ_pos k
      obtain ⟨r0, hr0⟩ := hne
      rw [Finset.mem_filter] at hr0
      -- a point of `R` that is not hit
      have hs : ∃ s ∈ R, ∀ r ∈ R, f r ≠ s := by
        by_contra hcon
        push Not at hcon
        have hsub : R ⊆ R.image f := by
          intro s hs
          obtain ⟨r, hr, hrs⟩ := hcon s hs
          exact Finset.mem_image.mpr ⟨r, hr, hrs⟩
        have hcard : (R.image f).card = R.card :=
          Finset.card_image_of_injOn (fun x hx y hy hxy => hinj x hx y hy hxy)
        have heq : R = R.image f := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)
        have : f r0 ∈ R := by
          rw [heq]
          exact Finset.mem_image.mpr ⟨r0, hr0.1, rfl⟩
        exact hr0.2 this
      obtain ⟨s, hsR, hs⟩ := hs
      -- Cramer, summed over the conjugates
      have hcr : ∀ Y : Matrix (Fin n) (Fin n) ℝ, (∀ i, ∑ j, Y i j = 0) →
          p345_T R (p345_E f) Y = ∑ q ∈ R, p345_T R (p345_E (Function.update f q s)) Y := by
        intro Y hY
        unfold p345_T
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl
          (fun σ _ => p345_cramer R f s _ (p345_conj_rowsum σ Y 0 hY))
      -- rows that stay in `R`: sign change
      have hstay : ∀ q ∈ R, f q ∈ R → ∀ Y : Matrix (Fin n) (Fin n) ℝ,
          p345_T R (p345_E (Function.update f q s)) Y = - p345_T R (p345_E f) Y := by
        intro q hq hfq Y
        have hne' : s ≠ f q := fun h => hs q hq h.symm
        have hρ : ∀ x, x ∉ R → Equiv.swap s (f q) x = x := by
          intro x hx
          apply Equiv.swap_apply_of_ne_of_ne
          · exact fun h => hx (h ▸ hsR)
          · exact fun h => hx (h ▸ hfq)
        have h1 := p345_symm R (Function.update f q s) (Equiv.swap s (f q)) hρ Y
        have h2 : ∀ Y' : Matrix (Fin n) (Fin n) ℝ,
            p345_mix R (p345_E (Equiv.swap s (f q) ∘ Function.update f q s)) Y' =
              p345_mix R (p345_E f) Y' := by
          intro Y'
          ext r c
          by_cases hr : r ∈ R
          · simp only [p345_mix_apply, hr, if_true, p345_E, Function.comp_apply]
            by_cases hrq : r = q
            · subst hrq
              simp
            · have hsw : Equiv.swap s (f q) (f r) = f r :=
                Equiv.swap_apply_of_ne_of_ne (hs r hr) (fun h => hrq (hinj r hr q hq h))
              simp [Function.update_of_ne hrq, hsw]
          · simp [p345_mix_apply, hr]
        rw [Equiv.Perm.sign_swap hne'] at h1
        unfold p345_T
        rw [Finset.sum_congr rfl (fun σ _ => by rw [h2])] at h1
        rw [h1]
        simp
      -- rows that leave `R`: induction
      have hleave : ∀ q, ∃ w : ℝ, q ∈ R → f q ∉ R →
          ∀ Y : Matrix (Fin n) (Fin n) ℝ, (∀ i, ∑ j, Y i j = 0) →
            p345_T R (p345_E (Function.update f q s)) Y = w * p345_T R 1 Y := by
        intro q
        by_cases hq : q ∈ R ∧ f q ∉ R
        · have hcardq : (R.filter (fun r => Function.update f q s r ∉ R)).card = k := by
            have hset : R.filter (fun r => Function.update f q s r ∉ R) =
                (R.filter (fun r => f r ∉ R)).erase q := by
              ext r
              simp only [Finset.mem_filter, Finset.mem_erase]
              by_cases hrq : r = q
              · subst hrq
                simp [hsR]
              · simp [hrq]
            rw [hset, Finset.card_erase_of_mem (Finset.mem_filter.mpr hq), hk]
            rfl
          obtain ⟨w, hw⟩ := ih (Function.update f q s) hcardq
          exact ⟨w, fun _ _ => hw⟩
        · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hq⟩
      choose w hw using hleave
      refine ⟨(∑ q ∈ R.filter (fun q => f q ∉ R), w q) /
        (1 + ((R.filter (fun q => ¬ f q ∉ R)).card : ℝ)), fun Y hY => ?_⟩
      have hsplit : p345_T R (p345_E f) Y =
          (∑ q ∈ R.filter (fun q => f q ∉ R), w q) * p345_T R 1 Y -
            ((R.filter (fun q => ¬ f q ∉ R)).card : ℝ) * p345_T R (p345_E f) Y := by
        conv_lhs => rw [hcr Y hY, ← Finset.sum_filter_add_sum_filter_not R (fun q => f q ∉ R)]
        have e1 : ∑ q ∈ R.filter (fun q => f q ∉ R),
            p345_T R (p345_E (Function.update f q s)) Y =
            (∑ q ∈ R.filter (fun q => f q ∉ R), w q) * p345_T R 1 Y := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun q hq => ?_)
          rw [Finset.mem_filter] at hq
          exact hw q hq.1 hq.2 Y hY
        have e2 : ∑ q ∈ R.filter (fun q => ¬ f q ∉ R),
            p345_T R (p345_E (Function.update f q s)) Y =
            - (((R.filter (fun q => ¬ f q ∉ R)).card : ℝ) * p345_T R (p345_E f) Y) := by
          have hall : ∀ q ∈ R.filter (fun q => ¬ f q ∉ R),
              p345_T R (p345_E (Function.update f q s)) Y = - p345_T R (p345_E f) Y :=
            fun q hq => hstay q (Finset.mem_filter.mp hq).1
              (not_not.mp (Finset.mem_filter.mp hq).2) Y
          rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul]
          ring
        rw [e1, e2]
        ring
      have hpos : (0 : ℝ) < 1 + ((R.filter (fun q => ¬ f q ∉ R)).card : ℝ) := by positivity
      rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hpos)]
      linarith
    · refine ⟨0, fun Y _ => ?_⟩
      unfold p345_T
      rw [zero_mul]
      exact Finset.sum_eq_zero (fun σ _ => p345_noninj R f hinj _)

/-- Expansion of one row `r0 ∈ R` of the `N` part in the standard basis. -/
theorem p345_row_expand {n : ℕ} (R : Finset (Fin n)) (N Y : Matrix (Fin n) (Fin n) ℝ)
    (r0 : Fin n) (h : r0 ∈ R) :
    (p345_mix R N Y).det =
      ∑ c, N r0 c * (p345_mix R (N.updateRow r0 (Pi.single c 1)) Y).det := by
  have h1 : p345_mix R N Y = Matrix.updateRow (p345_mix R N Y) r0
      (∑ c, N r0 c • (Pi.single c 1 : Fin n → ℝ)) := by
    ext r j
    by_cases hr : r = r0
    · subst hr
      rw [Matrix.updateRow_self]
      simp [p345_mix_apply, h, Finset.sum_apply, Pi.single_apply]
    · rw [Matrix.updateRow_ne hr]
  have h2 : Matrix.det (Matrix.updateRow (p345_mix R N Y) r0
      (∑ c, N r0 c • (Pi.single c 1 : Fin n → ℝ))) =
      ∑ c, Matrix.det (Matrix.updateRow (p345_mix R N Y) r0
        (N r0 c • (Pi.single c 1 : Fin n → ℝ))) :=
    (Matrix.detRowAlternating (n := Fin n) (R := ℝ)).map_update_sum Finset.univ r0
      (fun c => N r0 c • (Pi.single c 1 : Fin n → ℝ)) (p345_mix R N Y)
  have h3 : ∀ c, Matrix.det (Matrix.updateRow (p345_mix R N Y) r0
      (N r0 c • (Pi.single c 1 : Fin n → ℝ))) =
      N r0 c * (p345_mix R (N.updateRow r0 (Pi.single c 1)) Y).det := by
    intro c
    have h5 : Matrix.updateRow (p345_mix R N Y) r0 (Pi.single c 1 : Fin n → ℝ) =
        p345_mix R (N.updateRow r0 (Pi.single c 1)) Y := by
      ext r j
      by_cases hr : r = r0
      · subst hr
        simp [p345_mix_apply, h]
      · simp [p345_mix_apply, Matrix.updateRow_ne hr]
    rw [Matrix.det_updateRow_smul, h5]
  calc (p345_mix R N Y).det
      = Matrix.det (Matrix.updateRow (p345_mix R N Y) r0
          (∑ c, N r0 c • (Pi.single c 1 : Fin n → ℝ))) := by rw [← h1]
    _ = ∑ c, Matrix.det (Matrix.updateRow (p345_mix R N Y) r0
          (N r0 c • (Pi.single c 1 : Fin n → ℝ))) := h2
    _ = _ := Finset.sum_congr rfl (fun c _ => h3 c)

/-- C6 (Lemma A): for every `N` the averaged determinant is a multiple (independent of `Y`)
of the one for the identity. -/
theorem p345_lemA_aux {n : ℕ} (R : Finset (Fin n)) :
    ∀ S : Finset (Fin n), S ⊆ R → ∀ N : Matrix (Fin n) (Fin n) ℝ,
      (∀ r ∈ R, r ∉ S → ∃ c, N r = Pi.single c 1) →
      ∃ κ : ℝ, ∀ Y : Matrix (Fin n) (Fin n) ℝ, (∀ i, ∑ j, Y i j = 0) →
        p345_T R N Y = κ * p345_T R 1 Y := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ N hN
    have hex : ∀ r, ∃ c, r ∈ R → N r = Pi.single c 1 := by
      intro r
      by_cases hr : r ∈ R
      · obtain ⟨c, hc⟩ := hN r hr (Finset.notMem_empty r)
        exact ⟨c, fun _ => hc⟩
      · exact ⟨r, fun h => absurd h hr⟩
    choose f hf using hex
    obtain ⟨w, hw⟩ := p345_lemA' R _ f rfl
    refine ⟨w, fun Y hY => ?_⟩
    rw [← hw Y hY]
    unfold p345_T
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    congr 1
    ext r c
    by_cases hr : r ∈ R
    · simp [p345_mix_apply, hr, hf r hr, p345_E, Pi.single_apply]
    · simp [p345_mix_apply, hr]
  | insert r0 S' hr0 ih =>
    intro hsub N hN
    have hr0R : r0 ∈ R := hsub (Finset.mem_insert_self r0 S')
    have hsub' : S' ⊆ R := fun x hx => hsub (Finset.mem_insert_of_mem hx)
    have hc : ∀ c : Fin n, ∃ κ : ℝ, ∀ Y : Matrix (Fin n) (Fin n) ℝ, (∀ i, ∑ j, Y i j = 0) →
        p345_T R (N.updateRow r0 (Pi.single c 1)) Y = κ * p345_T R 1 Y := by
      intro c
      apply ih hsub'
      intro r hr hrS
      by_cases hrr : r = r0
      · subst hrr
        exact ⟨c, by simp⟩
      · obtain ⟨c', hc'⟩ := hN r hr (by
          intro hmem
          rcases Finset.mem_insert.mp hmem with h | h
          · exact hrr h
          · exact hrS h)
        exact ⟨c', by rw [Matrix.updateRow_ne hrr]; exact hc'⟩
    choose κ hκ using hc
    refine ⟨∑ c, N r0 c * κ c, fun Y hY => ?_⟩
    have hexp : p345_T R N Y = ∑ c, N r0 c * p345_T R (N.updateRow r0 (Pi.single c 1)) Y := by
      unfold p345_T
      rw [Finset.sum_congr rfl (fun σ _ => p345_row_expand R N _ r0 hr0R), Finset.sum_comm]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Finset.mul_sum]
    rw [hexp, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [hκ c Y hY]
    ring

theorem p345_lemA {n : ℕ} (R : Finset (Fin n)) (N : Matrix (Fin n) (Fin n) ℝ) :
    ∃ κ : ℝ, ∀ Y : Matrix (Fin n) (Fin n) ℝ, (∀ i, ∑ j, Y i j = 0) →
      p345_T R N Y = κ * p345_T R 1 Y :=
  p345_lemA_aux R R (Finset.Subset.refl R) N (fun _ hr hr' => absurd hr hr')

/-- C7: the averaged determinant for the identity depends only on the size of `R`. -/
theorem p345_T_card {n : ℕ} (R R₂ : Finset (Fin n)) (h : R.card = R₂.card)
    (Y : Matrix (Fin n) (Fin n) ℝ) : p345_T R 1 Y = p345_T R₂ 1 Y := by
  have hρ : ∃ ρ : Equiv.Perm (Fin n), ∀ x, ρ x ∈ R₂ ↔ x ∈ R := by
    refine ⟨(Finset.equivOfCardEq h).extendSubtype, fun x => ?_⟩
    by_cases hx : x ∈ R
    · exact ⟨fun _ => hx, fun _ => Equiv.extendSubtype_mem _ x hx⟩
    · exact ⟨fun h' => absurd h' (Equiv.extendSubtype_not_mem _ x hx), fun h' => absurd h' hx⟩
  obtain ⟨ρ, hρ⟩ := hρ
  have key : ∀ σ : Equiv.Perm (Fin n),
      (p345_mix R₂ 1 (OMA.S_mo_287724.permConjugate (ρ * σ) Y)).det =
        (p345_mix R 1 (OMA.S_mo_287724.permConjugate σ Y)).det := by
    intro σ
    have h1 : p345_mix R₂ 1 (OMA.S_mo_287724.permConjugate (ρ * σ) Y) =
        (p345_mix R 1 (OMA.S_mo_287724.permConjugate σ Y)).submatrix ρ.symm ρ.symm := by
      ext r c
      have hr : r ∈ R₂ ↔ ρ.symm r ∈ R := by
        rw [← hρ (ρ.symm r)]
        simp
      by_cases hr2 : r ∈ R₂
      · have hr1 : ρ.symm r ∈ R := hr.mp hr2
        simp [p345_mix_apply, hr2, hr1, Matrix.one_apply]
      · have hr1 : ρ.symm r ∉ R := fun h' => hr2 (hr.mpr h')
        simp only [p345_mix_apply, hr2, hr1, if_false, Matrix.submatrix_apply,
          OMA.S_mo_287724.permConjugate]
        rfl
    rw [h1, Matrix.det_submatrix_equiv_self]
  unfold p345_T
  rw [← Equiv.sum_comp (Equiv.mulLeft ρ)
    (fun σ => (p345_mix R₂ 1 (OMA.S_mo_287724.permConjugate σ Y)).det)]
  exact (Finset.sum_congr rfl (fun σ _ => key σ)).symm

/-- C8: `det (z + Y)` as a polynomial in `z`. -/
theorem p345_det_scalar_add {n : ℕ} (z : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.scalar (Fin n) z + Y).det =
      ∑ R : Finset (Fin n), z ^ R.card * (p345_mix R 1 Y).det := by
  rw [p345_det_add]
  refine Finset.sum_congr rfl (fun R _ => ?_)
  have h1 : p345_mix R (Matrix.scalar (Fin n) z) Y =
      Matrix.diagonal (fun r => if r ∈ R then z else 1) * p345_mix R 1 Y := by
    ext r c
    rw [Matrix.diagonal_mul]
    by_cases hr : r ∈ R
    · simp [p345_mix_apply, hr, Matrix.one_apply, Matrix.diagonal_apply]
    · simp [p345_mix_apply, hr]
  rw [h1, Matrix.det_mul, Matrix.det_diagonal, Fintype.prod_ite_mem, Finset.prod_const]

theorem p345_powersetCard_univ {n : ℕ} (i : ℕ) :
    Finset.powersetCard i (Finset.univ : Finset (Fin n)) =
      Finset.univ.filter (fun R : Finset (Fin n) => R.card = i) := by
  ext R
  simp [Finset.mem_powersetCard]

/-- C9, pointwise: sums of the determinants `mix R 1 Y` are the coefficients of the
characteristic polynomial of `-Y`. -/
theorem p345_coeff_bridge {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    ∑ R ∈ Finset.powersetCard i (Finset.univ : Finset (Fin n)), (p345_mix R 1 Y).det =
      ((-Y).charpoly).coeff i := by
  have hQ : (∑ R : Finset (Fin n),
      Polynomial.C ((p345_mix R 1 Y).det) * Polynomial.X ^ R.card) = (-Y).charpoly := by
    apply Polynomial.funext
    intro z
    rw [Matrix.eval_charpoly, sub_neg_eq_add, p345_det_scalar_add, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl (fun R _ => ?_)
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  rw [← hQ, Polynomial.finsetSum_coeff, p345_powersetCard_univ, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun R _ => ?_)
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases h : R.card = i
  · simp [h]
  · have h' : ¬ i = R.card := fun h'' => h h''.symm
    simp [h, h']

theorem p345_charpoly_conj {n : ℕ} (σ : Equiv.Perm (Fin n)) (Y : Matrix (Fin n) (Fin n) ℝ) :
    (OMA.S_mo_287724.permConjugate σ Y).charpoly = Y.charpoly :=
  Matrix.charpoly_reindex σ Y

/-- C9: summed over the conjugates. -/
theorem p345_T_coeff {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    ∑ R ∈ Finset.powersetCard i (Finset.univ : Finset (Fin n)), p345_T R 1 Y =
      (n.factorial : ℝ) * ((-Y).charpoly).coeff i := by
  unfold p345_T
  rw [Finset.sum_comm]
  have h1 : ∀ σ : Equiv.Perm (Fin n),
      ∑ R ∈ Finset.powersetCard i (Finset.univ : Finset (Fin n)),
        (p345_mix R 1 (OMA.S_mo_287724.permConjugate σ Y)).det = ((-Y).charpoly).coeff i := by
    intro σ
    rw [p345_coeff_bridge]
    have h2 : -(OMA.S_mo_287724.permConjugate σ Y) = OMA.S_mo_287724.permConjugate σ (-Y) := rfl
    rw [h2, p345_charpoly_conj]
  rw [Finset.sum_congr rfl (fun σ _ => h1 σ), Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- C10 (Step 1): the average over the conjugates of a matrix `Y` with zero row sums
depends on `Y` only through the coefficients of the characteristic polynomial of `-Y`. -/
theorem p345_step1 {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) :
    ∃ K : ℕ → ℝ, ∀ Y : Matrix (Fin n) (Fin n) ℝ, (∀ i, ∑ j, Y i j = 0) →
      ∑ σ : Equiv.Perm (Fin n), (N + OMA.S_mo_287724.permConjugate σ Y).det =
        ∑ i ∈ Finset.range (n + 1), K i * ((-Y).charpoly).coeff i := by
  have hκ := fun R : Finset (Fin n) => p345_lemA R N
  choose κ hκ using hκ
  refine ⟨fun i => ∑ R ∈ Finset.powersetCard i (Finset.univ : Finset (Fin n)),
    κ R * ((n.factorial : ℝ) / (n.choose i : ℝ)), fun Y hY => ?_⟩
  have h1 : ∑ σ : Equiv.Perm (Fin n), (N + OMA.S_mo_287724.permConjugate σ Y).det =
      ∑ R : Finset (Fin n), κ R * p345_T R 1 Y := by
    rw [Finset.sum_congr rfl (fun σ _ => p345_det_add N _), Finset.sum_comm]
    exact Finset.sum_congr rfl (fun R _ => hκ R Y hY)
  have h2 : ∀ i, ∀ R ∈ Finset.powersetCard i (Finset.univ : Finset (Fin n)),
      p345_T R 1 Y = (n.factorial : ℝ) / (n.choose i : ℝ) * ((-Y).charpoly).coeff i := by
    intro i R hR
    have h3 := p345_T_coeff Y i
    have h4 : ∀ R' ∈ Finset.powersetCard i (Finset.univ : Finset (Fin n)),
        p345_T R' 1 Y = p345_T R 1 Y := by
      intro R' hR'
      apply p345_T_card
      rw [(Finset.mem_powersetCard.mp hR').2, (Finset.mem_powersetCard.mp hR).2]
    rw [Finset.sum_congr rfl h4, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h3
    have hi : i ≤ n := by
      have := Finset.card_le_univ R
      rw [(Finset.mem_powersetCard.mp hR).2, Fintype.card_fin] at this
      exact this
    have hpos : (0 : ℝ) < (n.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
    rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hpos), mul_comm]
    exact h3
  rw [h1]
  have h5 : ∑ R : Finset (Fin n), κ R * p345_T R 1 Y =
      ∑ i ∈ Finset.range (n + 1), ∑ R ∈ (Finset.univ : Finset (Finset (Fin n))).filter
        (fun R => R.card = i), κ R * p345_T R 1 Y := by
    refine (Finset.sum_fiberwise_of_maps_to (fun R _ => ?_) _).symm
    rw [Finset.mem_range]
    have := Finset.card_le_univ R
    rw [Fintype.card_fin] at this
    omega
  rw [h5]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← p345_powersetCard_univ, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun R hR => ?_)
  rw [h2 i R hR]
  ring

/-! ### boxplus algebra -/

theorem p345_boxplus_coeff (m r : ℕ) (p q : ℝ[X]) :
    (OMA.S_mo_287724.boxplus m p q).coeff r =
      ∑ k ∈ Finset.range (m + 1),
        q.coeff (m - k) * ((m - k).factorial : ℝ) / (m.factorial : ℝ) *
          (((r + k).descFactorial k : ℝ) * p.coeff (r + k)) := by
  unfold OMA.S_mo_287724.boxplus
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Polynomial.coeff_smul, Polynomial.coeff_iterate_derivative, smul_eq_mul, nsmul_eq_mul]

theorem p345_boxplus_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (m : ℕ) (q : ℝ[X]) :
    OMA.S_mo_287724.boxplus m (∑ i ∈ s, f i) q =
      ∑ i ∈ s, OMA.S_mo_287724.boxplus m (f i) q := by
  unfold OMA.S_mo_287724.boxplus
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Polynomial.iterate_derivative_sum, Finset.smul_sum]

theorem p345_boxplus_smul (c : ℝ) (m : ℕ) (p q : ℝ[X]) :
    OMA.S_mo_287724.boxplus m (c • p) q = c • OMA.S_mo_287724.boxplus m p q := by
  unfold OMA.S_mo_287724.boxplus
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Polynomial.iterate_derivative_smul, smul_comm]

theorem p345_iter_deriv_shift (a : ℝ) (k : ℕ) (p : ℝ[X]) :
    (Polynomial.derivative^[k]) (p.comp (Polynomial.X + Polynomial.C a)) =
      ((Polynomial.derivative^[k]) p).comp (Polynomial.X + Polynomial.C a) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Polynomial.derivative_comp,
      Polynomial.derivative_X_add_C, one_mul, ih]

/-- B3: shift in the first argument. -/
theorem p345_boxplus_shift_left (a : ℝ) (m : ℕ) (p q : ℝ[X]) :
    OMA.S_mo_287724.boxplus m (p.comp (Polynomial.X + Polynomial.C a)) q =
      (OMA.S_mo_287724.boxplus m p q).comp (Polynomial.X + Polynomial.C a) := by
  unfold OMA.S_mo_287724.boxplus
  rw [Polynomial.sum_comp]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [p345_iter_deriv_shift, Polynomial.smul_comp]

theorem p345_descFactorial (r k : ℕ) :
    ((r + k).descFactorial k : ℝ) = ((r + k).factorial : ℝ) / (r.factorial : ℝ) := by
  have h := Nat.factorial_mul_descFactorial (Nat.le_add_left k r)
  rw [Nat.add_sub_cancel] at h
  rw [eq_div_iff (by positivity)]
  have h' : ((r.factorial * (r + k).descFactorial k : ℕ) : ℝ) = ((r + k).factorial : ℝ) := by
    rw [h]
  push_cast at h'
  linarith

/-- B4: boxplus is symmetric on polynomials of degree at most `m`. -/
theorem p345_boxplus_symm (m : ℕ) (p q : ℝ[X]) (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ m) :
    OMA.S_mo_287724.boxplus m p q = OMA.S_mo_287724.boxplus m q p := by
  ext r
  rw [p345_boxplus_coeff, p345_boxplus_coeff]
  by_cases hr : m < r
  · have h1 : ∀ k, p.coeff (r + k) = 0 := fun k =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : ∀ k, q.coeff (r + k) = 0 := fun k =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [Finset.sum_eq_zero (fun k _ => by rw [h1 k]; ring),
      Finset.sum_eq_zero (fun k _ => by rw [h2 k]; ring)]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hr)
    have hsub : Finset.range (t + 1) ⊆ Finset.range (r + t + 1) :=
      Finset.range_subset_range.mpr (by omega)
    rw [← Finset.sum_subset hsub (fun k _ hk => by
        have hk' : t < k := by
          have := Finset.mem_range.not.mp hk
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < r + k by omega)]
        ring),
      ← Finset.sum_subset hsub (fun k _ hk => by
        have hk' : t < k := by
          have := Finset.mem_range.not.mp hk
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show q.natDegree < r + k by omega)]
        ring)]
    rw [← Finset.sum_range_reflect _ (t + 1)]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' : k ≤ t := by
      have := Finset.mem_range.mp hk
      omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk'
    have e1 : k + j + 1 - 1 - k = j := by omega
    have e2 : r + (k + j) - j = r + k := by omega
    have e3 : r + (k + j) - k = r + j := by omega
    rw [e1, e2, e3, p345_descFactorial, p345_descFactorial]
    have hr0 : (r.factorial : ℝ) ≠ 0 := by positivity
    have hm0 : ((r + (k + j)).factorial : ℝ) ≠ 0 := by positivity
    field_simp

/-- B5: shift in the second argument (degrees at most `m`). -/
theorem p345_boxplus_shift_right (b : ℝ) (m : ℕ) (p q : ℝ[X]) (hp : p.natDegree ≤ m)
    (hq : q.natDegree ≤ m) :
    OMA.S_mo_287724.boxplus m p (q.comp (Polynomial.X + Polynomial.C b)) =
      (OMA.S_mo_287724.boxplus m p q).comp (Polynomial.X + Polynomial.C b) := by
  have hq' : (q.comp (Polynomial.X + Polynomial.C b)).natDegree ≤ m := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
    exact hq
  rw [p345_boxplus_symm m p _ hp hq', p345_boxplus_shift_left, p345_boxplus_symm m q p hq hp]

/-- B6: evaluation. -/
theorem p345_boxplus_eval (y : ℝ) (m : ℕ) (p h : ℝ[X]) :
    (OMA.S_mo_287724.boxplus m p h).eval y =
      ∑ k ∈ Finset.range (m + 1),
        h.coeff (m - k) * ((m - k).factorial : ℝ) / (m.factorial : ℝ) *
          ((Polynomial.derivative^[k]) p).eval y := by
  unfold OMA.S_mo_287724.boxplus
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Polynomial.eval_smul, smul_eq_mul]

/-! ### test matrices -/

/-- The all-ones matrix. -/
def p345_J (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun _ _ => 1

theorem p345_J_apply (n : ℕ) (i j : Fin n) : p345_J n i j = 1 := rfl

/-- D1: rank-one update by the all-ones matrix for a matrix with constant row sums. -/
theorem p345_rank_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a t : ℝ)
    (hA : ∀ i, ∑ j, A i j = a) (c : Fin n) :
    (A + t • p345_J n).charpoly =
      (Polynomial.X - Polynomial.C (a + t * n)) *
        ((Matrix.charmatrix A).updateCol c (fun _ => 1)).det := by
  have hmv : (Matrix.charmatrix (A + t • p345_J n)).mulVec
      (fun _ => (1 : ℝ[X])) = fun _ => Polynomial.X - Polynomial.C (a + t * n) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.charmatrix_apply]
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ j, (Matrix.diagonal fun _ : Fin n => (Polynomial.X : ℝ[X])) i j =
        Polynomial.X := by
      simp [Matrix.diagonal_apply]
    have h2 : ∑ j, Polynomial.C ((A + t • p345_J n) i j) =
        Polynomial.C (a + t * n) := by
      rw [← map_sum]
      congr 1
      simp only [Matrix.add_apply, Matrix.smul_apply, p345_J_apply, smul_eq_mul, mul_one]
      rw [Finset.sum_add_distrib, hA i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [h1, h2]
  have hdet : (Matrix.charmatrix (A + t • p345_J n)).det =
      ((Matrix.charmatrix (A + t • p345_J n)).updateCol c
        ((Matrix.charmatrix (A + t • p345_J n)).mulVec
          (fun _ => (1 : ℝ[X])))).det := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp
  have hsm : (fun _ : Fin n => Polynomial.X - Polynomial.C (a + t * n)) =
      (Polynomial.X - Polynomial.C (a + t * n)) • (fun _ : Fin n => (1 : ℝ[X])) := by
    funext i
    simp
  have hcol : ((Matrix.charmatrix (A + t • p345_J n)).updateCol c
      (fun _ => (1 : ℝ[X]))).det = ((Matrix.charmatrix A).updateCol c (fun _ => 1)).det := by
    rw [← Matrix.det_transpose,
      ← Matrix.det_transpose ((Matrix.charmatrix A).updateCol c (fun _ => 1))]
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const
      (fun i => if i = c then 0 else - Polynomial.C t) c (by simp)
    intro i j
    simp only [Matrix.transpose_apply, Matrix.updateCol_apply]
    by_cases hi : i = c
    · simp [hi]
    · simp only [hi, if_false, if_true, Matrix.charmatrix_apply, Matrix.add_apply,
        Matrix.smul_apply, p345_J_apply, smul_eq_mul, mul_one, map_add]
      ring
  unfold Matrix.charpoly
  rw [hdet, hmv, hsm, Matrix.det_updateCol_smul, hcol]

theorem p345_charpoly_factor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a : ℝ)
    (hA : ∀ i, ∑ j, A i j = a) (c : Fin n) :
    A.charpoly = (Polynomial.X - Polynomial.C a) *
      ((Matrix.charmatrix A).updateCol c (fun _ => 1)).det := by
  have h := p345_rank_one A a 0 hA c
  rw [zero_smul, add_zero, zero_mul, add_zero] at h
  exact h

theorem p345_rank_one' {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (a t : ℝ)
    (hA : ∀ i, ∑ j, A i j = a) (pA : ℝ[X])
    (hpA : A.charpoly = (Polynomial.X - Polynomial.C a) * pA) :
    (A + t • p345_J n).charpoly =
      (Polynomial.X - Polynomial.C (a + t * n)) * pA := by
  have h1 := p345_charpoly_factor A a hA ⟨0, hn⟩
  rw [hpA] at h1
  have h2 := mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero a) h1
  rw [p345_rank_one A a t hA ⟨0, hn⟩, ← h2]

/-- D2: the characteristic polynomial of minus the test matrix `t (n - J)`. -/
theorem p345_test_charpoly {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (-(Matrix.scalar (Fin n) (t * n) - t • p345_J n)).charpoly =
      Polynomial.X * (Polynomial.X + Polynomial.C (t * n)) ^ (n - 1) := by
  have h0 : (0 : Matrix (Fin n) (Fin n) ℝ).charpoly =
      (Polynomial.X - Polynomial.C 0) * Polynomial.X ^ (n - 1) := by
    rw [Matrix.charpoly_zero, Fintype.card_fin, map_zero, sub_zero, ← pow_succ']
    congr 1
    omega
  have h1 := p345_rank_one' hn (0 : Matrix (Fin n) (Fin n) ℝ) 0 t (by simp) _ h0
  have h2 : -(Matrix.scalar (Fin n) (t * n) - t • p345_J n) =
      (0 + t • p345_J n) - Matrix.scalar (Fin n) (t * n) := by
    rw [neg_sub, zero_add]
  rw [h2, Matrix.charpoly_sub_scalar, h1, zero_add]
  simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
    Polynomial.pow_comp, add_sub_cancel_right]

theorem p345_eval_iter_deriv (k : ℕ) (p : ℝ[X]) (y : ℝ) :
    ((Polynomial.derivative^[k]) p).eval y =
      (k.factorial : ℝ) * ((Polynomial.hasseDeriv k) p).eval y := by
  have h := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) k) p
  rw [← h, LinearMap.smul_apply, nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast]

/-- Coefficient extraction in the test parameter `t`. -/
theorem p345_K_formula (m : ℕ) (K' : ℕ → ℝ) (c0 y ν : ℝ) (hν : ν ≠ 0) (pA : ℝ[X])
    (h : ∀ t : ℝ, ∑ i ∈ Finset.range (m + 1),
      K' i * ((t * ν) ^ (m - i) * (m.choose i : ℝ)) = c0 * pA.eval (y + t * ν)) :
    ∀ j, j ≤ m → K' (m - j) * (m.choose j : ℝ) = c0 * ((Polynomial.hasseDeriv j) pA).eval y := by
  have hP : (∑ i ∈ Finset.range (m + 1),
      Polynomial.C (K' i * (ν ^ (m - i) * (m.choose i : ℝ))) * Polynomial.X ^ (m - i)) =
      Polynomial.C c0 * (Polynomial.taylor y pA).comp (Polynomial.C ν * Polynomial.X) := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.taylor_eval,
      show ν * t + y = y + t * ν by ring, ← h t]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_pow]
    ring
  intro j hj
  have hc := congrArg (fun P : ℝ[X] => P.coeff j) hP
  beta_reduce at hc
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff,
    Polynomial.taylor_coeff] at hc
  rw [Finset.sum_eq_single (m - j)] at hc
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos (by omega), Nat.sub_sub_self hj,
      Nat.choose_symm hj] at hc
    have hν' : ν ^ j ≠ 0 := pow_ne_zero j hν
    apply mul_right_cancel₀ hν'
    linear_combination hc
  · intro i hi hne
    have hi' := Finset.mem_range.mp hi
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_range]
    omega

/-- D3 (Step 2): the average for `N = y - A`. -/
theorem p345_step2 {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (a : ℝ)
    (hA : ∀ i, ∑ j, A i j = a) (pA : ℝ[X])
    (hpA : A.charpoly = (Polynomial.X - Polynomial.C a) * pA)
    (Y : Matrix (Fin n) (Fin n) ℝ) (hY : ∀ i, ∑ j, Y i j = 0) (h : ℝ[X])
    (hh : (-Y).charpoly = Polynomial.X * h) (y : ℝ) :
    ∑ σ : Equiv.Perm (Fin n),
        (Matrix.scalar (Fin n) y - A + OMA.S_mo_287724.permConjugate σ Y).det =
      (n.factorial : ℝ) * (y - a) * (OMA.S_mo_287724.boxplus (n - 1) pA h).eval y := by
  obtain ⟨K, hK⟩ := p345_step1 (Matrix.scalar (Fin n) y - A)
  have hn1 : n - 1 + 1 = n := by omega
  have hL : ∀ t : ℝ, ∀ i, ∑ j, (Matrix.scalar (Fin n) (t * n) - t • p345_J n) i j = 0 := by
    intro t i
    simp only [Matrix.sub_apply, Matrix.smul_apply, p345_J_apply, smul_eq_mul, mul_one,
      Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ i), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hconj : ∀ (t : ℝ) (σ : Equiv.Perm (Fin n)),
      OMA.S_mo_287724.permConjugate σ (Matrix.scalar (Fin n) (t * n) - t • p345_J n) =
        Matrix.scalar (Fin n) (t * n) - t • p345_J n := by
    intro t σ
    ext i j
    simp [OMA.S_mo_287724.permConjugate, Matrix.sub_apply, Matrix.smul_apply, p345_J_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply]
  have htest : ∀ t : ℝ, ∑ i ∈ Finset.range (n - 1 + 1),
      K (i + 1) * ((t * n) ^ (n - 1 - i) * ((n - 1).choose i : ℝ)) =
      ((n.factorial : ℝ) * (y - a)) * pA.eval (y + t * n) := by
    intro t
    have h1 := hK _ (hL t)
    rw [p345_test_charpoly hn t] at h1
    have h2 : ∑ σ : Equiv.Perm (Fin n), (Matrix.scalar (Fin n) y - A +
        OMA.S_mo_287724.permConjugate σ (Matrix.scalar (Fin n) (t * n) - t • p345_J n)).det =
        ((n.factorial : ℝ) * (y - a)) * pA.eval (y + t * n) := by
      rw [Finset.sum_congr rfl (fun σ _ => by rw [hconj t σ]), Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      congr 1
      have h3 : Matrix.scalar (Fin n) y - A + (Matrix.scalar (Fin n) (t * n) - t • p345_J n) =
          Matrix.scalar (Fin n) (y + t * n) - (A + t • p345_J n) := by
        rw [map_add]
        abel
      rw [h3, ← Matrix.eval_charpoly, p345_rank_one' hn A a t hA pA hpA, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      ring
    rw [h2, Finset.sum_range_succ', Polynomial.coeff_X_mul_zero, mul_zero, add_zero] at h1
    rw [hn1, h1]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_add_C_pow]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
  have hKf := p345_K_formula (n - 1) (fun i => K (i + 1)) ((n.factorial : ℝ) * (y - a)) y n hn0
    pA htest
  rw [hK Y hY, hh, Finset.sum_range_succ', Polynomial.coeff_X_mul_zero, mul_zero, add_zero,
    p345_boxplus_eval, Finset.mul_sum, hn1]
  conv_lhs => rw [← Finset.sum_range_reflect _ n]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ n - 1 := by
    have := Finset.mem_range.mp hk
    omega
  have hKk := hKf k hk'
  beta_reduce at hKk
  have hc : (((n - 1).choose k : ℕ) : ℝ) * (k.factorial : ℝ) * ((n - 1 - k).factorial : ℝ) =
      ((n - 1).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  have hc0 : (((n - 1).choose k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk').ne'
  have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
  have hnk0 : ((n - 1 - k).factorial : ℝ) ≠ 0 := by positivity
  have key : K (n - 1 - k + 1) = (n.factorial : ℝ) * (y - a) *
      (((n - 1 - k).factorial : ℝ) / ((n - 1).factorial : ℝ) *
        ((k.factorial : ℝ) * ((Polynomial.hasseDeriv k) pA).eval y)) := by
    rw [← hc]
    field_simp
    linear_combination hKk
  rw [Polynomial.coeff_X_mul, key, p345_eval_iter_deriv]
  ring

/-! ### the two-matrix theorem and the induction on `d` -/

theorem p345_natDegree_quot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (pA : ℝ[X])
    (hpA : A.charpoly = (Polynomial.X - Polynomial.C a) * pA) : pA.natDegree ≤ n - 1 := by
  have hne : pA ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hpA
    exact (Matrix.charpoly_monic A).ne_zero hpA
  have h := congrArg Polynomial.natDegree hpA
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
    Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hne, Polynomial.natDegree_X_sub_C] at h
  omega

/-- E1: the two-matrix theorem for matrices with constant row sums. -/
theorem p345_two_matrix {n : ℕ} (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (hA : ∀ i, ∑ j, A i j = a) (hB : ∀ i, ∑ j, B i j = b) (pA pB : ℝ[X])
    (hpA : A.charpoly = (Polynomial.X - Polynomial.C a) * pA)
    (hpB : B.charpoly = (Polynomial.X - Polynomial.C b) * pB) :
    ∑ σ : Equiv.Perm (Fin n), (A + OMA.S_mo_287724.permConjugate σ B).charpoly =
      (n.factorial : ℝ) • ((Polynomial.X - Polynomial.C (a + b)) *
        OMA.S_mo_287724.boxplus (n - 1) pA pB) := by
  apply Polynomial.funext
  intro y
  have hdegA := p345_natDegree_quot A a pA hpA
  have hdegB := p345_natDegree_quot B b pB hpB
  have hY : ∀ i, ∑ j, (Matrix.scalar (Fin n) b - B) i j = 0 := by
    intro i
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ i), hB i, sub_self]
  have hh : (-(Matrix.scalar (Fin n) b - B)).charpoly =
      Polynomial.X * pB.comp (Polynomial.X + Polynomial.C b) := by
    rw [neg_sub, Matrix.charpoly_sub_scalar, hpB, Polynomial.mul_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ((A + OMA.S_mo_287724.permConjugate σ B).charpoly).eval y =
        (Matrix.scalar (Fin n) (y - b) - A +
          OMA.S_mo_287724.permConjugate σ (Matrix.scalar (Fin n) b - B)).det := by
    intro σ
    rw [Matrix.eval_charpoly]
    congr 1
    have hc : OMA.S_mo_287724.permConjugate σ (Matrix.scalar (Fin n) b - B) =
        Matrix.scalar (Fin n) b - OMA.S_mo_287724.permConjugate σ B := by
      ext i j
      simp [OMA.S_mo_287724.permConjugate, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply]
    rw [hc, map_sub]
    abel
  rw [Polynomial.eval_finsetSum, Finset.sum_congr rfl (fun σ _ => hterm σ),
    p345_step2 hn A a hA pA hpA _ hY _ hh (y - b),
    p345_boxplus_shift_right b (n - 1) pA pB hdegA hdegB, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, sub_add_cancel,
    Polynomial.eval_smul, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, smul_eq_mul]
  ring

theorem p345_sum_rowsum {n d : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i, ∑ j, M i j = 1)
    (σ : Fin d → Equiv.Perm (Fin n)) (i : Fin n) :
    ∑ j, (∑ k, OMA.S_mo_287724.permConjugate (σ k) M) i j = (d : ℝ) := by
  simp only [Matrix.sum_apply]
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun k _ => p345_conj_rowsum (σ k) M 1 hM i),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The d-fold identity, as a sum over all tuples. -/
theorem p345_claim {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i, ∑ j, M i j = 1) (p : ℝ[X])
    (hp : M.charpoly = (Polynomial.X - Polynomial.C 1) * p) :
    ∀ d : ℕ, ∑ σ : Fin (d + 1) → Equiv.Perm (Fin n),
        (∑ i, OMA.S_mo_287724.permConjugate (σ i) M).charpoly =
      ((n.factorial : ℝ) ^ (d + 1)) • ((Polynomial.X - Polynomial.C ((d + 1 : ℕ) : ℝ)) *
        (fun q => OMA.S_mo_287724.boxplus (n - 1) q p)^[d] p) := by
  intro d
  induction d with
  | zero =>
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Equiv.Perm (Fin n))).symm]
    have h1 : ∀ τ : Equiv.Perm (Fin n),
        (∑ i, OMA.S_mo_287724.permConjugate
          (((Equiv.funUnique (Fin 1) (Equiv.Perm (Fin n))).symm τ) i) M).charpoly =
          (Polynomial.X - Polynomial.C 1) * p := by
      intro τ
      rw [Fin.sum_univ_one, ← hp]
      exact p345_charpoly_conj τ M
    rw [Finset.sum_congr rfl (fun τ _ => h1 τ), Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, Function.iterate_zero, id, zero_add, pow_one,
      Nat.cast_one, ← Nat.cast_smul_eq_nsmul ℝ]
  | succ d ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d + 1 + 1) => Equiv.Perm (Fin n))),
      Fintype.sum_prod_type, Finset.sum_comm]
    have hrow : ∀ σ' : Fin (d + 1) → Equiv.Perm (Fin n), ∀ i,
        ∑ j, (∑ k, OMA.S_mo_287724.permConjugate (σ' k) M) i j = ((d + 1 : ℕ) : ℝ) :=
      fun σ' i => p345_sum_rowsum M hM σ' i
    have hfac : ∀ σ' : Fin (d + 1) → Equiv.Perm (Fin n),
        (∑ k, OMA.S_mo_287724.permConjugate (σ' k) M).charpoly =
          (Polynomial.X - Polynomial.C ((d + 1 : ℕ) : ℝ)) *
            ((Matrix.charmatrix (∑ k, OMA.S_mo_287724.permConjugate (σ' k) M)).updateCol
              ⟨0, hn⟩ (fun _ => 1)).det :=
      fun σ' => p345_charpoly_factor _ _ (hrow σ') ⟨0, hn⟩
    have hstep : ∀ σ' : Fin (d + 1) → Equiv.Perm (Fin n),
        ∑ τ : Equiv.Perm (Fin n), (∑ i, OMA.S_mo_287724.permConjugate
          ((Fin.consEquiv (fun _ : Fin (d + 1 + 1) => Equiv.Perm (Fin n)) (τ, σ')) i) M).charpoly =
          (n.factorial : ℝ) • ((Polynomial.X - Polynomial.C (((d + 1 : ℕ) : ℝ) + 1)) *
            OMA.S_mo_287724.boxplus (n - 1)
              ((Matrix.charmatrix (∑ k, OMA.S_mo_287724.permConjugate (σ' k) M)).updateCol
                ⟨0, hn⟩ (fun _ => 1)).det p) := by
      intro σ'
      rw [← p345_two_matrix hn _ M _ 1 (hrow σ') hM _ p (hfac σ') hp]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      congr 1
      rw [Fin.sum_univ_succ, add_comm]
      rfl
    rw [Finset.sum_congr rfl (fun σ' _ => hstep σ'), ← Finset.smul_sum, ← Finset.mul_sum,
      ← p345_boxplus_sum]
    have hsum : ∑ σ' : Fin (d + 1) → Equiv.Perm (Fin n),
        ((Matrix.charmatrix (∑ k, OMA.S_mo_287724.permConjugate (σ' k) M)).updateCol
          ⟨0, hn⟩ (fun _ => 1)).det =
        ((n.factorial : ℝ) ^ (d + 1)) •
          (fun q => OMA.S_mo_287724.boxplus (n - 1) q p)^[d] p := by
      apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero ((d + 1 : ℕ) : ℝ))
      rw [Finset.mul_sum, ← Finset.sum_congr rfl (fun σ' _ => hfac σ'), ih, mul_smul_comm]
    rw [hsum, p345_boxplus_smul, Function.iterate_succ_apply', mul_smul_comm, smul_smul,
      ← pow_succ']
    congr 3
    push_cast
    ring

end Mo287724Corrected

open OMA.S_mo_287724 Mo287724Corrected Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_287724.main := by
  intro n hn _ M _ hM _ p hp d hd
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hp' : M.charpoly = (Polynomial.X - Polynomial.C 1) * p := by
    rw [hp, map_one]
  have hcard : (Fintype.card (Fin (d' + 1) → Equiv.Perm (Fin n)) : ℝ) =
      (n.factorial : ℝ) ^ (d' + 1) := by
    rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rfl
  have hne : ((n.factorial : ℝ) ^ (d' + 1)) ≠ 0 := by positivity
  unfold OMA.S_mo_287724.expectedCharpoly
  rw [hcard, p345_claim hn M hM p hp' d', inv_smul_smul₀ hne, Nat.add_sub_cancel]
