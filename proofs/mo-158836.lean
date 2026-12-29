import OMAStatements.S_mo_158836

import Mathlib

/-!
# mo-158836: two trace equations over finite fields: degree 2, and the exponent 2 in every degree

Degree 2: Tr x = x + x^q, so Tr x = 0 gives x^q = −x and Tr(x^k) = (1 + (−1)^k) x^k.
Exponent 2: q²·N = Σ over α, β in K and x in L of ψ(β Tr x + α Tr x²) for a primitive additive character ψ; in an
orthogonal basis of the trace form the inner sum is a product of one-dimensional quadratic sums, each a multiple of
the quadratic Gauss sum G (G² = χ(−1) q); the discriminant of the trace form has character (−1)^(n−1) because the
Frobenius map rotates the rows of the conjugate matrix; Σ Tr(v_i)²/Tr(v_i²) = Tr 1 = n.
-/

namespace Mo158836Corrected
open OMA.S_mo_158836

theorem p550_sqsum {K : Type*} [Field K] [Fintype K] [DecidableEq K] {R : Type*} [Field R] [CharZero R]
    (hK : ringChar K ≠ 2) (ψ : AddChar K R) (hψ : ψ.IsPrimitive) (α : K) (hα : α ≠ 0) :
    ∑ t : K, ψ (α * t ^ 2) = ((quadraticChar K α : ℤ) : R) *
      gaussSum ((quadraticChar K).ringHomComp (Int.castRingHom R)) ψ := by
  have h1 : ∑ t : K, ψ (α * t ^ 2) = ∑ y : K, (((quadraticChar K y : ℤ) : R) + 1) * ψ (α * y) := by
    rw [← Finset.sum_fiberwise Finset.univ (fun t : K => t ^ 2) (fun t => ψ (α * t ^ 2))]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2] : ∀ t ∈
      Finset.univ.filter (fun t : K => t ^ 2 = y), ψ (α * t ^ 2) = ψ (α * y)), Finset.sum_const, nsmul_eq_mul]
    have h3 := quadraticChar_card_sqrts hK y
    have h4 : ((Finset.univ.filter (fun t : K => t ^ 2 = y)).card : ℤ) = quadraticChar K y + 1 := by
      rw [← h3]
      congr 2
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset, Set.mem_ofPred_eq]
    have h5 := congrArg (Int.cast : ℤ → R) h4
    rw [Int.cast_natCast, Int.cast_add, Int.cast_one] at h5
    rw [h5]
  rw [h1]
  simp only [add_mul, one_mul, Finset.sum_add_distrib]
  have h6 : ∑ y : K, ψ (α * y) = 0 := by
    have h := AddChar.sum_mulShift (R' := R) α hψ
    rw [if_neg hα] at h
    exact (Finset.sum_congr rfl (fun y _ => by rw [mul_comm])).trans (h.trans Nat.cast_zero)
  rw [h6, add_zero]
  have h7 := gaussSum_mulShift ((quadraticChar K).ringHomComp (Int.castRingHom R)) ψ (Units.mk0 α hα)
  rw [← h7, ← mul_assoc]
  have h8 : ((quadraticChar K α : ℤ) : R) *
      ((quadraticChar K).ringHomComp (Int.castRingHom R)) (Units.mk0 α hα : K) = 1 := by
    rw [MulChar.ringHomComp_apply, Units.val_mk0, eq_intCast, ← Int.cast_mul, ← pow_two,
      quadraticChar_sq_one hα, Int.cast_one]
  rw [h8, one_mul]
  unfold gaussSum
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [MulChar.ringHomComp_apply, AddChar.mulShift_apply, eq_intCast, Units.val_mk0]

theorem p550_quad {K : Type*} [Field K] [Fintype K] [DecidableEq K] {R : Type*} [Field R] [CharZero R]
    (hK : ringChar K ≠ 2) (ψ : AddChar K R) (hψ : ψ.IsPrimitive) (α β : K) (hα : α ≠ 0) :
    ∑ t : K, ψ (α * t ^ 2 + β * t) = ψ (-(β ^ 2 / (4 * α))) * (((quadraticChar K α : ℤ) : R) *
      gaussSum ((quadraticChar K).ringHomComp (Int.castRingHom R)) ψ) := by
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  have h4 : (4 : K) ≠ 0 := by
    have h : (4 : K) = 2 * 2 := by norm_num
    rw [h]
    exact mul_ne_zero h2 h2
  rw [← p550_sqsum hK ψ hψ α hα, Finset.mul_sum]
  refine (Equiv.sum_comp (Equiv.addRight (-(β / (2 * α)))) _).symm.trans ?_
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [← AddChar.map_add_eq_mul]
  congr 1
  rw [Equiv.coe_addRight]
  field_simp
  ring

theorem p550_disc {K L : Type*} [Field K] [Field L] [Fintype K] [DecidableEq K] [Fintype L] [Algebra K L]
    (hK : ringChar K ≠ 2) (m : ℕ) (hn : Module.finrank K L = m + 1) (v : Fin (m + 1) → L)
    (a : Fin (m + 1) → K)
    (hdiag : ∀ i j, Algebra.trace K L (v i * v j) = if i = j then a i else 0) (hne : ∀ i, a i ≠ 0) :
    quadraticChar K (∏ i, a i) = (-1) ^ m := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin (m + 1)) (Fin (m + 1)) L, ∀ i j, M i j = v j ^ (Fintype.card K ^ (i : ℕ)) :=
    ⟨Matrix.of (fun i j => v j ^ (Fintype.card K ^ (i : ℕ))), fun i j => rfl⟩
  have hMM : M.transpose * M = Matrix.diagonal (fun i => algebraMap K L (a i)) := by
    ext j k
    rw [Matrix.mul_apply]
    have h := FiniteField.algebraMap_trace_eq_sum_pow K L (v j * v k)
    rw [hn, Nat.card_eq_fintype_card, Finset.sum_range, hdiag] at h
    rw [Matrix.diagonal_apply]
    simp only [Matrix.transpose_apply, hM]
    rw [Finset.sum_congr rfl (fun i _ => (mul_pow _ _ _).symm), ← h]
    by_cases hjk : j = k
    · rw [if_pos hjk, if_pos hjk]
    · rw [if_neg hjk, if_neg hjk, map_zero]
  have hdet : M.det ^ 2 = algebraMap K L (∏ i, a i) := by
    have h := congrArg Matrix.det hMM
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at h
    rw [pow_two, h, map_prod]
  have hcard : Fintype.card K ^ (m + 1) = Fintype.card L := by
    rw [Module.card_eq_pow_finrank (K := K) (V := L), hn]
  have hfrob : M.det ^ Fintype.card K = (-1) ^ m * M.det := by
    have h1 := RingHom.map_det (FiniteField.frobeniusAlgHom K L : L →+* L) M
    have h2 : (FiniteField.frobeniusAlgHom K L : L →+* L).mapMatrix M =
        M.submatrix (finRotate (m + 1)) id := by
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, hM, hM]
      show (v j ^ (Fintype.card K ^ (i : ℕ))) ^ Fintype.card K =
        v j ^ (Fintype.card K ^ ((finRotate (m + 1) i : Fin (m + 1)) : ℕ))
      rw [← pow_mul, ← pow_succ, finRotate_apply]
      by_cases hi : i = Fin.last m
      · subst hi
        rw [Fin.last_add_one, Fin.val_last, hcard, FiniteField.pow_card, Fin.val_zero, pow_zero, pow_one]
      · rw [Fin.val_add_one_of_lt (lt_of_le_of_ne (Fin.le_last i) hi)]
    rw [h2, Matrix.det_permute, sign_finRotate] at h1
    simp only [Nat.add_sub_cancel, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
      Int.cast_neg, Int.cast_one] at h1
    exact h1
  have hD : (∏ i, a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hne i)
  have hδ : M.det ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hdet
    exact hD ((map_eq_zero (algebraMap K L)).mp hdet.symm)
  have hodd := FiniteField.odd_card_of_char_ne_two hK
  have hδ' : M.det ^ (Fintype.card K - 1) = (-1) ^ m := by
    have h1 : M.det ^ (Fintype.card K - 1) * M.det = (-1) ^ m * M.det := by
      rw [← pow_succ, ← hfrob]
      congr 1
      omega
    exact mul_right_cancel₀ hδ h1
  have hpow : (∏ i, a i) ^ (Fintype.card K / 2) = (-1) ^ m := by
    apply (algebraMap K L).injective
    rw [map_pow, ← hdet, ← pow_mul, (by omega : 2 * (Fintype.card K / 2) = Fintype.card K - 1), hδ', map_pow,
      map_neg, map_one]
  rw [quadraticChar_eq_pow_of_char_ne_two hK hD, hpow]
  rcases Nat.even_or_odd m with he | ho
  · rw [he.neg_one_pow, he.neg_one_pow, if_pos rfl]
  · rw [ho.neg_one_pow, ho.neg_one_pow, if_neg (Ring.neg_one_ne_one_of_char_ne_two hK)]

theorem p550_psi_sum {A R ι : Type*} [AddCommMonoid A] [CommMonoid R] (ψ : AddChar A R) (s : Finset ι)
    (f : ι → A) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, AddChar.map_zero_eq_one]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem p550_tr_mul {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ} (v : Fin n → L) (a : Fin n → K)
    (hdiag : ∀ i j, Algebra.trace K L (v i * v j) = if i = j then a i else 0) (c : Fin n → K) (i : Fin n) :
    Algebra.trace K L (v i * ∑ j, c j • v j) = c i * a i := by
  rw [Finset.mul_sum, map_sum]
  simp only [mul_smul_comm, map_smul, hdiag, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ i (fun j => c j * a i), if_pos (Finset.mem_univ i)]

theorem p550_tr_sq {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ} (v : Fin n → L) (a : Fin n → K)
    (hdiag : ∀ i j, Algebra.trace K L (v i * v j) = if i = j then a i else 0) (c : Fin n → K) :
    Algebra.trace K L ((∑ j, c j • v j) ^ 2) = ∑ i, a i * c i ^ 2 := by
  rw [pow_two, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_mul_assoc, map_smul, p550_tr_mul v a hdiag c i, smul_eq_mul]
  ring

theorem p550_a_ne {K L : Type*} [Field K] [Field L] [Fintype K] [Fintype L] [Algebra K L] {n : ℕ}
    (v : Module.Basis (Fin n) K L) (a : Fin n → K)
    (hdiag : ∀ i j, Algebra.trace K L (v i * v j) = if i = j then a i else 0) (i : Fin n) : a i ≠ 0 := by
  intro h
  obtain ⟨y, hy⟩ := Algebra.trace_surjective K L (1 : K)
  have h1 := p550_tr_mul (fun j => v j) a hdiag (fun j => v.repr ((v i)⁻¹ * y) j) i
  rw [Module.Basis.sum_repr, ← mul_assoc, mul_inv_cancel₀ (v.ne_zero i), one_mul, hy, h, mul_zero] at h1
  exact one_ne_zero h1

theorem p550_sum_t {K L : Type*} [Field K] [Field L] [Fintype K] [Fintype L] [Algebra K L] {n : ℕ}
    (hn : Module.finrank K L = n) (v : Module.Basis (Fin n) K L) (a : Fin n → K)
    (hdiag : ∀ i j, Algebra.trace K L (v i * v j) = if i = j then a i else 0) :
    ∑ i, Algebra.trace K L (v i) ^ 2 / a i = (n : K) := by
  have ht : ∀ i, Algebra.trace K L (v i) = v.repr 1 i * a i := by
    intro i
    have h1 := p550_tr_mul (fun j => v j) a hdiag (fun j => v.repr 1 j) i
    rw [Module.Basis.sum_repr, mul_one] at h1
    exact h1
  have h1 : Algebra.trace K L (1 : L) = (n : K) := by
    have h := Algebra.trace_algebraMap (S := L) (1 : K)
    rw [map_one, hn, nsmul_eq_mul, mul_one] at h
    exact h
  rw [← h1]
  conv_rhs => rw [← Module.Basis.sum_repr v 1, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, smul_eq_mul, ht i]
  have ha := p550_a_ne v a hdiag i
  field_simp

theorem p550_prod {K L : Type*} [Field K] [Field L] [Fintype K] [Fintype L] [Algebra K L]
    {R : Type*} [Field R] (ψ : AddChar K R) {n : ℕ}
    (v : Module.Basis (Fin n) K L) (a : Fin n → K)
    (hdiag : ∀ i j, Algebra.trace K L (v i * v j) = if i = j then a i else 0) (α β : K) :
    ∑ x : L, ψ (β * Algebra.trace K L x + α * Algebra.trace K L (x ^ 2)) =
      ∏ i, ∑ s : K, ψ (α * a i * s ^ 2 + β * Algebra.trace K L (v i) * s) := by
  rw [← Equiv.sum_comp v.equivFun.symm.toEquiv, Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [← p550_psi_sum]
  congr 1
  rw [LinearEquiv.coe_toEquiv, Module.Basis.equivFun_symm_apply, p550_tr_sq (fun j => v j) a hdiag c, map_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, smul_eq_mul]
  ring

theorem p550_S {K L : Type*} [Field K] [Field L] [Fintype K] [DecidableEq K] [Fintype L] [Algebra K L]
    {R : Type*} [Field R] [CharZero R]
    (hK : ringChar K ≠ 2) (ψ : AddChar K R) (hψ : ψ.IsPrimitive) (m : ℕ) (hn : Module.finrank K L = m + 1)
    (α β : K) (hα : α ≠ 0) :
    ∑ x : L, ψ (β * Algebra.trace K L x + α * Algebra.trace K L (x ^ 2)) =
      ψ (-(((m + 1 : ℕ) : K) * β ^ 2 / (4 * α))) * (((quadraticChar K α : ℤ) : R) ^ (m + 1) * (-1) ^ m *
        gaussSum ((quadraticChar K).ringHomComp (Int.castRingHom R)) ψ ^ (m + 1)) := by
  have hinv : Invertible (2 : K) := invertibleOfNonzero (Ring.two_ne_zero hK)
  obtain ⟨v, hv⟩ : ∃ v : Module.Basis (Fin (m + 1)) K L, ∀ i j, i ≠ j → Algebra.trace K L (v i * v j) = 0 := by
    rw [← hn]
    obtain ⟨v0, hv0⟩ := LinearMap.BilinForm.exists_orthogonal_basis
      (LinearMap.BilinForm.isSymm_iff.mp (Algebra.traceForm_isSymm K (S := L)))
    exact ⟨v0, fun i j hij => hv0 hij⟩
  have hdiag : ∀ i j, Algebra.trace K L (v i * v j) = if i = j then Algebra.trace K L (v i * v i) else 0 := by
    intro i j
    by_cases hij : i = j
    · rw [if_pos hij, hij]
    · rw [if_neg hij, hv i j hij]
  have hne := p550_a_ne v (fun i => Algebra.trace K L (v i * v i)) hdiag
  have hsum := p550_sum_t hn v (fun i => Algebra.trace K L (v i * v i)) hdiag
  have hdisc := p550_disc hK m hn (fun i => v i) (fun i => Algebra.trace K L (v i * v i)) hdiag hne
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  have h4 : (4 : K) ≠ 0 := by
    have h : (4 : K) = 2 * 2 := by norm_num
    rw [h]
    exact mul_ne_zero h2 h2
  rw [p550_prod ψ v (fun i => Algebra.trace K L (v i * v i)) hdiag α β]
  rw [Finset.prod_congr rfl (fun i _ => p550_quad hK ψ hψ (α * Algebra.trace K L (v i * v i))
    (β * Algebra.trace K L (v i)) (mul_ne_zero hα (hne i)))]
  rw [Finset.prod_mul_distrib, ← p550_psi_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 2
  · rw [← hsum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have ha := hne i
    field_simp
  · have h5 : ∀ i : Fin (m + 1), ((quadraticChar K (α * Algebra.trace K L (v i * v i)) : ℤ) : R) =
        ((quadraticChar K α : ℤ) : R) * ((quadraticChar K (Algebra.trace K L (v i * v i)) : ℤ) : R) := by
      intro i
      rw [map_mul, Int.cast_mul]
    rw [Finset.prod_congr rfl (fun i _ => h5 i), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Int.cast_prod, ← map_prod, hdisc, Int.cast_pow, Int.cast_neg, Int.cast_one]

theorem p550_card_ker {K L : Type*} [Field K] [Field L] [Fintype K] [Fintype L] [Algebra K L] (m : ℕ)
    (hn : Module.finrank K L = m + 1) :
    Nat.card {x : L // Algebra.trace K L x = 0} = Fintype.card K ^ m := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Algebra.trace K L)
  rw [LinearMap.range_eq_top.mpr (Algebra.trace_surjective K L), finrank_top, Module.finrank_self, hn] at h1
  have h2 : Module.finrank K (LinearMap.ker (Algebra.trace K L)) = m := by omega
  have h3 := Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker (Algebra.trace K L))
  rw [h2, Nat.card_eq_fintype_card (α := K)] at h3
  rw [← h3]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => LinearMap.mem_ker.symm))

theorem p550_count {K L : Type*} [Field K] [Field L] [Fintype K] [DecidableEq K] [Fintype L] [Algebra K L]
    {R : Type*} [Field R] (ψ : AddChar K R) (hψ : ψ.IsPrimitive) :
    ∑ α : K, ∑ β : K, ∑ x : L, ψ (β * Algebra.trace K L x + α * Algebra.trace K L (x ^ 2)) =
      (Fintype.card K : R) ^ 2 *
        (Nat.card {x : L // Algebra.trace K L x = 0 ∧ Algebra.trace K L (x ^ 2) = 0} : R) := by
  classical
  have h : ∀ x : L, ∑ α : K, ∑ β : K, ψ (β * Algebra.trace K L x + α * Algebra.trace K L (x ^ 2)) =
      if (Algebra.trace K L x = 0 ∧ Algebra.trace K L (x ^ 2) = 0) then (Fintype.card K : R) ^ 2 else 0 := by
    intro x
    simp only [AddChar.map_add_eq_mul]
    rw [Finset.sum_comm, ← Finset.sum_mul_sum, AddChar.sum_mulShift _ hψ, AddChar.sum_mulShift _ hψ]
    by_cases h1 : Algebra.trace K L x = 0
    · by_cases h2 : Algebra.trace K L (x ^ 2) = 0
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, pow_two]
      · rw [if_neg h2, if_neg (fun h : Algebra.trace K L x = 0 ∧ Algebra.trace K L (x ^ 2) = 0 => h2 h.2), Nat.cast_zero, mul_zero]
    · rw [if_neg h1, if_neg (fun h : Algebra.trace K L x = 0 ∧ Algebra.trace K L (x ^ 2) = 0 => h1 h.1), Nat.cast_zero, zero_mul]
  rw [Finset.sum_congr rfl (fun α _ => Finset.sum_comm), Finset.sum_comm, Finset.sum_congr rfl (fun x _ => h x),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

theorem p550_T {K L : Type*} [Field K] [Field L] [Fintype K] [DecidableEq K] [Fintype L] [Algebra K L]
    {R : Type*} [Field R] [CharZero R]
    (hK : ringChar K ≠ 2) (ψ : AddChar K R) (hψ : ψ.IsPrimitive) (m : ℕ) (hn : Module.finrank K L = m + 1) :
    (Fintype.card K : R) ^ 2 *
        (Nat.card {x : L // Algebra.trace K L x = 0 ∧ Algebra.trace K L (x ^ 2) = 0} : R) =
      (Fintype.card K : R) ^ (m + 1) + ∑ α ∈ Finset.univ.erase (0 : K),
        (∑ β : K, ψ (-(((m + 1 : ℕ) : K) * β ^ 2 / (4 * α)))) * (((quadraticChar K α : ℤ) : R) ^ (m + 1) *
          (-1) ^ m * gaussSum ((quadraticChar K).ringHomComp (Int.castRingHom R)) ψ ^ (m + 1)) := by
  classical
  rw [← p550_count ψ hψ, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : K))]
  congr 1
  · simp only [zero_mul, add_zero]
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun x _ => AddChar.sum_mulShift (Algebra.trace K L x) hψ)]
    simp only [Nat.cast_ite, Nat.cast_zero]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      p550_card_ker m hn, Nat.cast_pow, pow_succ]
  · refine Finset.sum_congr rfl (fun α hα => ?_)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun β _ => p550_S hK ψ hψ m hn α β (Finset.ne_of_mem_erase hα))

theorem p550_chi_pow_sum {K : Type*} [Field K] [Fintype K] [DecidableEq K] (hK : ringChar K ≠ 2) (j : ℕ) :
    ∑ α ∈ Finset.univ.erase (0 : K), (quadraticChar K α) ^ j = if Even j then (Fintype.card K : ℤ) - 1 else 0 := by
  rcases Nat.even_or_odd j with he | ho
  · rw [if_pos he]
    obtain ⟨i, rfl⟩ := he
    have h : ∀ α ∈ Finset.univ.erase (0 : K), (quadraticChar K α) ^ (i + i) = 1 := by
      intro α hα
      rw [← two_mul, pow_mul, quadraticChar_sq_one (Finset.ne_of_mem_erase hα), one_pow]
    rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
      nsmul_eq_mul, mul_one, Nat.cast_pred Fintype.card_pos]
  · rw [if_neg (Nat.not_even_iff_odd.mpr ho)]
    obtain ⟨i, rfl⟩ := ho
    have h : ∀ α ∈ Finset.univ.erase (0 : K), (quadraticChar K α) ^ (2 * i + 1) = quadraticChar K α := by
      intro α hα
      rw [pow_succ, pow_mul, quadraticChar_sq_one (Finset.ne_of_mem_erase hα), one_pow, one_mul]
    rw [Finset.sum_congr rfl h, Finset.sum_erase Finset.univ (MulChar.map_zero (quadraticChar K)),
      quadraticChar_sum_zero hK]

theorem p550_TA {K L : Type*} [Field K] [Field L] [Fintype K] [DecidableEq K] [Fintype L] [Algebra K L]
    {R : Type*} [Field R] [CharZero R]
    (hK : ringChar K ≠ 2) (ψ : AddChar K R) (hψ : ψ.IsPrimitive) (m : ℕ) (hn : Module.finrank K L = m + 1)
    (h0 : ((m + 1 : ℕ) : K) = 0) :
    (Fintype.card K : R) ^ 2 *
        (Nat.card {x : L // Algebra.trace K L x = 0 ∧ Algebra.trace K L (x ^ 2) = 0} : R) =
      (Fintype.card K : R) ^ (m + 1) + (Fintype.card K : R) * (-1) ^ m *
        gaussSum ((quadraticChar K).ringHomComp (Int.castRingHom R)) ψ ^ (m + 1) *
        (((if Even (m + 1) then (Fintype.card K : ℤ) - 1 else 0 : ℤ)) : R) := by
  rw [p550_T hK ψ hψ m hn, ← p550_chi_pow_sum hK (m + 1), Int.cast_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun α _ => ?_)
  have h : ∀ β ∈ (Finset.univ : Finset K), ψ (-(((m + 1 : ℕ) : K) * β ^ 2 / (4 * α))) = 1 := by
    intro β _
    rw [h0, zero_mul, zero_div, neg_zero, AddChar.map_zero_eq_one]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Int.cast_pow]
  ring

theorem p550_TB {K L : Type*} [Field K] [Field L] [Fintype K] [DecidableEq K] [Fintype L] [Algebra K L]
    {R : Type*} [Field R] [CharZero R]
    (hK : ringChar K ≠ 2) (ψ : AddChar K R) (hψ : ψ.IsPrimitive) (m : ℕ) (hn : Module.finrank K L = m + 1)
    (h0 : ((m + 1 : ℕ) : K) ≠ 0) :
    (Fintype.card K : R) ^ 2 *
        (Nat.card {x : L // Algebra.trace K L x = 0 ∧ Algebra.trace K L (x ^ 2) = 0} : R) =
      (Fintype.card K : R) ^ (m + 1) + ((quadraticChar K (-((m + 1 : ℕ) : K)) : ℤ) : R) * (-1) ^ m *
        gaussSum ((quadraticChar K).ringHomComp (Int.castRingHom R)) ψ ^ (m + 2) *
        (((if Even (m + 2) then (Fintype.card K : ℤ) - 1 else 0 : ℤ)) : R) := by
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  rw [p550_T hK ψ hψ m hn, ← p550_chi_pow_sum hK (m + 2), Int.cast_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun α hα => ?_)
  have hα0 : α ≠ 0 := Finset.ne_of_mem_erase hα
  have h4 : (4 : K) ≠ 0 := by
    have h : (4 : K) = 2 * 2 := by norm_num
    rw [h]
    exact mul_ne_zero h2 h2
  have hc : -((m + 1 : ℕ) : K) / (4 * α) ≠ 0 := div_ne_zero (neg_ne_zero.mpr h0) (mul_ne_zero h4 hα0)
  have h : ∀ β ∈ (Finset.univ : Finset K), ψ (-(((m + 1 : ℕ) : K) * β ^ 2 / (4 * α))) =
      ψ (-((m + 1 : ℕ) : K) / (4 * α) * β ^ 2) := by
    intro β _
    congr 1
    ring
  have hchi : quadraticChar K (-((m + 1 : ℕ) : K) / (4 * α)) =
      quadraticChar K (-((m + 1 : ℕ) : K)) * quadraticChar K α := by
    have h5 : -((m + 1 : ℕ) : K) / (4 * α) = -((m + 1 : ℕ) : K) * α * ((2 * α)⁻¹) ^ 2 := by
      field_simp
      ring
    rw [h5, map_mul, map_mul, map_pow, quadraticChar_sq_one (inv_ne_zero (mul_ne_zero h2 hα0)), mul_one]
  rw [Finset.sum_congr rfl h, p550_sqsum hK ψ hψ _ hc, hchi, Int.cast_mul, Int.cast_pow]
  ring

theorem p550_lift {R : Type*} [Field R] [CharZero R] (q N F : ℤ) (hq : q ≠ 0)
    (h : (q : R) ^ 2 * (N : R) = (q : R) ^ 2 * (F : R)) : N = F := by
  have hq' : (q : R) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.mpr hq)
  exact Int.cast_injective (α := R) (mul_left_cancel₀ hq' h)

theorem p550_c3 (K L : Type) [Field K] [Field L] [Fintype K] [DecidableEq K] [Fintype L] [Algebra K L]
    (hK : ringChar K ≠ 2) (n : ℕ) (h2 : 2 ≤ n) (hn : Module.finrank K L = n) :
    (Nat.card {x : L // Algebra.trace K L x = 0 ∧ Algebra.trace K L (x ^ 2) = 0} : ℤ) =
          if (n : K) ≠ 0 then
            (if Even n then (Fintype.card K : ℤ) ^ (n - 2)
             else (Fintype.card K : ℤ) ^ (n - 2) + ((Fintype.card K : ℤ) - 1) *
               (Fintype.card K : ℤ) ^ ((n - 3) / 2) * quadraticChar K ((-1) ^ ((n - 1) / 2) * (n : K)))
          else
            (if Even n then (Fintype.card K : ℤ) ^ (n - 2) - ((Fintype.card K : ℤ) - 1) *
               (Fintype.card K : ℤ) ^ ((n - 2) / 2) * quadraticChar K ((-1) ^ (n / 2))
             else (Fintype.card K : ℤ) ^ (n - 2)) := by
  have hchar : ringChar ℚ ≠ ringChar K := by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm
  obtain ⟨N, ψ, hψ⟩ := AddChar.FiniteField.primitiveChar K ℚ hchar
  have hG := gaussSum_sq (χ := (quadraticChar K).ringHomComp (Int.castRingHom (CyclotomicField N ℚ)))
    ((MulChar.ringHomComp_ne_one_iff (RingHom.injective_int _)).mpr (quadraticChar_ne_one hK))
    ((quadraticChar_isQuadratic K).comp _) hψ
  rw [MulChar.ringHomComp_apply, eq_intCast] at hG
  generalize hGd : gaussSum ((quadraticChar K).ringHomComp (Int.castRingHom (CyclotomicField N ℚ))) ψ = G at hG
  have hGe : ∀ j : ℕ, G ^ (2 * j) =
      (((quadraticChar K (-1) : ℤ) : CyclotomicField N ℚ) * (Fintype.card K : CyclotomicField N ℚ)) ^ j :=
    fun j => by rw [pow_mul, hG]
  have hs : ((quadraticChar K (-1) : ℤ) : CyclotomicField N ℚ) ^ 2 = 1 := by
    rw [← Int.cast_pow, quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero), Int.cast_one]
  have hq : (Fintype.card K : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_cases h0 : ((m + 1 : ℕ) : K) = 0
  · rw [if_neg (not_not.mpr h0)]
    have hT := p550_TA hK ψ hψ m hn h0
    rw [hGd] at hT
    rcases Nat.even_or_odd (m + 1) with he | ho
    · rw [if_pos he] at hT ⊢
      obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i + 1 := by
        obtain ⟨j, hj⟩ := he
        exact ⟨j - 1, by omega⟩
      rw [(by omega : 2 * i + 1 + 1 - 2 = 2 * i), (by omega : (2 * i) / 2 = i),
        (by omega : (2 * i + 1 + 1) / 2 = i + 1), map_pow]
      rw [(by ring : G ^ (2 * i + 1 + 1) = G ^ (2 * (i + 1))), hGe, (odd_two_mul_add_one i).neg_one_pow] at hT
      refine p550_lift (R := CyclotomicField N ℚ) (Fintype.card K : ℤ) _ _ hq ?_
      rw [Int.cast_natCast, Int.cast_natCast, hT]
      push_cast
      ring
    · rw [if_neg (Nat.not_even_iff_odd.mpr ho)] at hT ⊢
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      rw [(by omega : j + 1 + 1 - 2 = j)]
      refine p550_lift (R := CyclotomicField N ℚ) (Fintype.card K : ℤ) _ _ hq ?_
      rw [Int.cast_natCast, Int.cast_natCast, hT]
      push_cast
      ring
  · rw [if_pos h0]
    have hT := p550_TB hK ψ hψ m hn h0
    rw [hGd] at hT
    rcases Nat.even_or_odd (m + 1) with he | ho
    · rw [if_pos he]
      rw [if_neg (by rw [Nat.not_even_iff_odd]; exact he.add_one)] at hT
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      rw [(by omega : j + 1 + 1 - 2 = j)]
      refine p550_lift (R := CyclotomicField N ℚ) (Fintype.card K : ℤ) _ _ hq ?_
      rw [Int.cast_natCast, Int.cast_natCast, hT]
      push_cast
      ring
    · rw [if_neg (Nat.not_even_iff_odd.mpr ho)]
      rw [if_pos (by exact ho.add_one)] at hT
      obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i + 2 := by
        obtain ⟨j, hj⟩ := ho
        exact ⟨j - 1, by omega⟩
      rw [(by omega : 2 * i + 2 + 1 - 2 = 2 * i + 1), (by omega : (2 * i + 2 + 1 - 3) / 2 = i),
        (by omega : (2 * i + 2 + 1 - 1) / 2 = i + 1), map_mul, map_pow]
      rw [(by ring : G ^ (2 * i + 2 + 2) = G ^ (2 * (i + 2))), hGe,
        Even.neg_one_pow (⟨i + 1, by ring⟩ : Even (2 * i + 2)), neg_eq_neg_one_mul, map_mul] at hT
      refine p550_lift (R := CyclotomicField N ℚ) (Fintype.card K : ℤ) _ _ hq ?_
      rw [Int.cast_natCast, Int.cast_natCast, hT]
      generalize ((2 * i + 2 + 1 : ℕ) : K) = c
      push_cast
      linear_combination ((quadraticChar K c : ℤ) : CyclotomicField N ℚ) *
        ((quadraticChar K (-1) : ℤ) : CyclotomicField N ℚ) ^ (i + 1) *
        (Fintype.card K : CyclotomicField N ℚ) ^ (i + 2) * ((Fintype.card K : CyclotomicField N ℚ) - 1) * hs

theorem p550_c2 (K L : Type) [Field K] [Field L] [Fintype K] [Fintype L] [Algebra K L]
    (hn : Module.finrank K L = 2) (k : ℕ) (hk : 0 < k) :
    Nat.card {x : L // Algebra.trace K L x = 0 ∧ Algebra.trace K L (x ^ k) = 0} =
      if ringChar K ≠ 2 ∧ Even k then 1 else Fintype.card K := by
  have htr : ∀ x : L, algebraMap K L (Algebra.trace K L x) = x + x ^ Fintype.card K := by
    intro x
    have h := FiniteField.algebraMap_trace_eq_sum_pow K L x
    rw [hn, Nat.card_eq_fintype_card, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pow_one] at h
    exact h
  have hk0 : ∀ x : L, Algebra.trace K L x = 0 →
      algebraMap K L (Algebra.trace K L (x ^ k)) = x ^ k + (-1) ^ k * x ^ k := by
    intro x hx
    have h1 := htr x
    rw [hx, map_zero] at h1
    have h2 : x ^ Fintype.card K = -x := by linear_combination -h1
    rw [htr (x ^ k), ← pow_mul, mul_comm, pow_mul, h2, neg_pow]
  by_cases hc : ringChar K ≠ 2 ∧ Even k
  · rw [if_pos hc]
    have hiff : ∀ x : L, (Algebra.trace K L x = 0 ∧ Algebra.trace K L (x ^ k) = 0) ↔ x = 0 := by
      intro x
      constructor
      · rintro ⟨h1, h2⟩
        have h3 := hk0 x h1
        rw [h2, map_zero, hc.2.neg_one_pow, one_mul] at h3
        have h4 : (2 : L) * x ^ k = 0 := by linear_combination -h3
        have h2L : (2 : L) ≠ 0 := by
          intro h
          apply Ring.two_ne_zero hc.1
          apply (algebraMap K L).injective
          rw [map_ofNat, h, map_zero]
        exact (pow_eq_zero_iff hk.ne').mp ((mul_eq_zero.mp h4).resolve_left h2L)
      · rintro rfl
        rw [map_zero, zero_pow hk.ne', map_zero]
        exact ⟨rfl, rfl⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
    exact Nat.card_unique
  · rw [if_neg hc]
    have hiff : ∀ x : L, (Algebra.trace K L x = 0 ∧ Algebra.trace K L (x ^ k) = 0) ↔
        Algebra.trace K L x = 0 := by
      intro x
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      apply (algebraMap K L).injective
      rw [hk0 x h, map_zero]
      by_cases h2 : ringChar K = 2
      · have h2K : (2 : K) = 0 := by
          have h5 := CharP.cast_eq_zero K (ringChar K)
          rw [h2] at h5
          exact_mod_cast h5
        have h2L : (2 : L) = 0 := by rw [← map_ofNat (algebraMap K L) 2, h2K, map_zero]
        have h1 : (-1 : L) = 1 := by linear_combination -h2L
        rw [h1, one_pow, one_mul]
        linear_combination x ^ k * h2L
      · have ho : Odd k := Nat.not_even_iff_odd.mp (fun he => hc ⟨h2, he⟩)
        rw [ho.neg_one_pow]
        ring
    rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), p550_card_ker 1 hn, pow_one]

end Mo158836Corrected

open OMA.S_mo_158836 Mo158836Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_158836.main := by
  refine ⟨?_, fun K L _ _ _ _ _ hn k hk => p550_c2 K L hn k hk,
    fun K L _ _ _ _ _ _ hK n h2 hn => p550_c3 K L hK n h2 hn⟩
  intro p k hp hk x
  rw [Algebra.trace_self_apply, Algebra.trace_self_apply]
  have hf : Fact p.Prime := Fact.mk hp
  constructor
  · exact fun h => h.1
  · rintro rfl
    exact ⟨rfl, zero_pow hk.ne'⟩
