import OMAStatements.S_mo_336335

import Mathlib

/-!
# MathOverflow 336335 with bounded matrix entries

Key lemma (induction on the size, over arbitrary finite index types): there is D = D(n, K) such that for every integer
matrix A with entries bounded by K and trivial kernel and all moduli p there is a bijection σ from columns to rows with:
if p_i divides (A z)_i for all i and D·|z_j| < p_σ(j) for all j, then z = 0. Step: take the row i0 with the largest
modulus and a nonzero entry a = A i0 j0, put σ(j0) = i0; then |(A z)_i0| < p_i0, so (A z)_i0 = 0; eliminate z_j0 (the new
matrix a·A i j − A i j0·A i0 j has entries at most 2K²). Counting: the map x ↦ (⌊x_j·D / p_σ(j)⌋)_j is injective on the
counted points, so their number is at most ∏ (N_j·D/p_σ(j) + 1) ≤ D^n · ∏ (N_j/p_σ(j) + 1).
-/

namespace Mo336335Corrected
open OMA.S_mo_336335 Matrix

/-- The integer constant `D (m, K)` playing the role of `1 / ε`. -/
def mo336335_D : ℕ → ℕ → ℕ
  | 0, _ => 1
  | (m + 1), K => (m + 1) * (K + 1) + mo336335_D m (2 * K * K)

theorem mo336335_D_pos : ∀ m K : ℕ, 0 < mo336335_D m K := by
  intro m
  induction m with
  | zero => intro K; simp only [mo336335_D]; exact Nat.one_pos
  | succ m ih =>
    intro K
    have h := ih (2 * K * K)
    simp only [mo336335_D]
    omega

/-- Key lemma: a matrix with bounded entries and trivial integer kernel admits an injective assignment
`σ` of rows to columns such that the only vector `z` with `p i ∣ (A z) i` and
`D * |z j| < p (σ j)` is zero. -/
theorem mo336335_key : ∀ (m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ],
    Fintype.card ι = m → Fintype.card κ = m →
    ∀ (K : ℕ) (A : ι → κ → ℤ) (p : ι → ℤ), (∀ i j, |A i j| ≤ (K : ℤ)) →
    (∀ z : κ → ℤ, (∀ i, ∑ j, A i j * z j = 0) → ∀ j, z j = 0) →
    ∃ σ : κ → ι, Function.Injective σ ∧ ∀ z : κ → ℤ, (∀ i, p i ∣ ∑ j, A i j * z j) →
      (∀ j, (mo336335_D m K : ℤ) * |z j| < p (σ j)) → ∀ j, z j = 0 := by
  intro m
  induction m with
  | zero =>
    intro ι κ _ _ _ _ hι hκ K A p hA hker
    have hemp : IsEmpty κ := Fintype.card_eq_zero_iff.mp hκ
    exact ⟨fun j => isEmptyElim j, fun j => isEmptyElim j, fun z _ _ j => isEmptyElim j⟩
  | succ m ih =>
    intro ι κ _ _ _ _ hι hκ K A p hA hker
    have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hneκ : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i0, hi0⟩ := Finite.exists_max p
    -- a nonzero entry in the row `i0`
    have hex : ∃ j0, A i0 j0 ≠ 0 := by
      by_contra hcon0
      have hcon : ∀ j, A i0 j = 0 := fun j => by
        by_contra hj
        exact hcon0 ⟨j, hj⟩
      have e : κ ≃ ι := Fintype.equivOfCardEq (by omega)
      have hdet : (Matrix.of (fun i i' => A i (e.symm i'))).det = 0 :=
        Matrix.det_eq_zero_of_row_eq_zero i0 (fun j => hcon _)
      obtain ⟨v, hv, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      apply hv
      have h0 := hker (fun j => v (e j)) (fun i => by
        have h1 := congrFun hBv i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.of_apply] at h1
        rw [← h1]
        refine Fintype.sum_equiv e _ _ (fun j => ?_)
        simp only [Equiv.symm_apply_apply])
      funext i
      have h2 := h0 (e.symm i)
      simpa only [Equiv.apply_symm_apply, Pi.zero_apply] using h2
    obtain ⟨j0, hj0⟩ := hex
    have hι' : Fintype.card {i : ι // i ≠ i0} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    have hκ' : Fintype.card {j : κ // j ≠ j0} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    -- bound for the eliminated matrix
    have hA' : ∀ (i : {i : ι // i ≠ i0}) (j : {j : κ // j ≠ j0}),
        |A i0 j0 * A i.1 j.1 - A i.1 j0 * A i0 j.1| ≤ ((2 * K * K : ℕ) : ℤ) := by
      intro i j
      have h1 := abs_sub (A i0 j0 * A i.1 j.1) (A i.1 j0 * A i0 j.1)
      have h2 : |A i0 j0 * A i.1 j.1| ≤ (K : ℤ) * K := by
        rw [abs_mul]
        exact mul_le_mul (hA _ _) (hA _ _) (abs_nonneg _) (Int.natCast_nonneg K)
      have h3 : |A i.1 j0 * A i0 j.1| ≤ (K : ℤ) * K := by
        rw [abs_mul]
        exact mul_le_mul (hA _ _) (hA _ _) (abs_nonneg _) (Int.natCast_nonneg K)
      push_cast
      linarith
    -- trivial kernel of the eliminated matrix
    have hker' : ∀ z' : {j : κ // j ≠ j0} → ℤ,
        (∀ i : {i : ι // i ≠ i0}, ∑ j : {j : κ // j ≠ j0},
          (A i0 j0 * A i.1 j.1 - A i.1 j0 * A i0 j.1) * z' j = 0) → ∀ j, z' j = 0 := by
      intro z' hz'
      obtain ⟨zf, hzf0, hzf⟩ : ∃ zf : κ → ℤ,
          zf j0 = -∑ j' : {j : κ // j ≠ j0}, A i0 j'.1 * z' j' ∧
          ∀ j' : {j : κ // j ≠ j0}, zf j'.1 = A i0 j0 * z' j' :=
        ⟨fun j => if h : j = j0 then -∑ j' : {j : κ // j ≠ j0}, A i0 j'.1 * z' j'
          else A i0 j0 * z' ⟨j, h⟩, dif_pos rfl, fun j' => dif_neg j'.2⟩
      have hz := hker zf (fun i => by
        rw [Fintype.sum_eq_add_sum_subtype_ne _ j0, hzf0]
        have h0 : ∑ j' : {j : κ // j ≠ j0}, A i j'.1 * zf j'.1
            = ∑ j' : {j : κ // j ≠ j0}, A i j'.1 * (A i0 j0 * z' j') :=
          Finset.sum_congr rfl (fun j' _ => by rw [hzf j'])
        rw [h0]
        by_cases hi : i = i0
        · subst hi
          have h1 : ∑ j' : {j : κ // j ≠ j0}, A i j'.1 * (A i j0 * z' j')
              = A i j0 * ∑ j' : {j : κ // j ≠ j0}, A i j'.1 * z' j' := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun j' _ => by ring)
          rw [h1]; ring
        · have h1 := hz' ⟨i, hi⟩
          have h2 : ∑ j : {j : κ // j ≠ j0}, (A i0 j0 * A i j.1 - A i j0 * A i0 j.1) * z' j
              = ∑ j' : {j : κ // j ≠ j0}, A i j'.1 * (A i0 j0 * z' j')
                - A i j0 * ∑ j' : {j : κ // j ≠ j0}, A i0 j'.1 * z' j' := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun j' _ => by ring)
          simp only at h1
          rw [h2] at h1
          linarith)
      intro j
      have h3 := hz j.1
      rw [hzf j] at h3
      exact (mul_eq_zero.mp h3).resolve_left hj0
    obtain ⟨σ', hσ', hmain'⟩ := ih {i : ι // i ≠ i0} {j : κ // j ≠ j0} hι' hκ' (2 * K * K)
      (fun i j => A i0 j0 * A i.1 j.1 - A i.1 j0 * A i0 j.1) (fun i => p i.1) hA' hker'
    refine ⟨fun j => if h : j = j0 then i0 else (σ' ⟨j, h⟩).1, ?_, ?_⟩
    · -- injectivity
      intro j1 j2 h
      by_cases h1 : j1 = j0
      · by_cases h2 : j2 = j0
        · rw [h1, h2]
        · exfalso
          simp only [dif_pos h1, dif_neg h2] at h
          exact (σ' ⟨j2, h2⟩).2 h.symm
      · by_cases h2 : j2 = j0
        · exfalso
          simp only [dif_pos h2, dif_neg h1] at h
          exact (σ' ⟨j1, h1⟩).2 h
        · simp only [dif_neg h1, dif_neg h2] at h
          have h3 := hσ' (Subtype.ext h)
          exact congrArg Subtype.val h3
    · intro z hdiv hsmall
      have hD : ((mo336335_D (m + 1) K : ℕ) : ℤ)
          = ((m : ℤ) + 1) * ((K : ℤ) + 1) + (mo336335_D m (2 * K * K) : ℤ) := by
        simp only [mo336335_D]; push_cast; ring
      have hDnn : (0 : ℤ) ≤ (mo336335_D m (2 * K * K) : ℤ) := Int.natCast_nonneg _
      have hK0 : (0 : ℤ) ≤ (K : ℤ) := Int.natCast_nonneg _
      have hm0 : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg _
      -- every coordinate is small relative to `p i0`
      have hs0 : ∀ j, ((m : ℤ) + 1) * ((K : ℤ) * |z j|) + 1 ≤ p i0 := by
        intro j
        have h1 := hsmall j
        have h2 : p (if h : j = j0 then i0 else (σ' ⟨j, h⟩).1) ≤ p i0 := hi0 _
        rw [hD] at h1
        have h3 : (0 : ℤ) ≤ (mo336335_D m (2 * K * K) : ℤ) * |z j| := mul_nonneg hDnn (abs_nonneg _)
        have h4 : (0 : ℤ) ≤ ((m : ℤ) + 1) * |z j| := mul_nonneg (by linarith) (abs_nonneg _)
        have h5 : (((m : ℤ) + 1) * ((K : ℤ) + 1) + (mo336335_D m (2 * K * K) : ℤ)) * |z j|
            = ((m : ℤ) + 1) * ((K : ℤ) * |z j|) + ((m : ℤ) + 1) * |z j|
              + (mo336335_D m (2 * K * K) : ℤ) * |z j| := by ring
        linarith
      -- the row `i0` vanishes on `z`
      have hrow : ∑ j, A i0 j * z j = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd (hdiv i0)
        have h1 : |∑ j, A i0 j * z j| ≤ ∑ j, (K : ℤ) * |z j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hA _ _) (abs_nonneg _)
        have h2 : ∑ j : κ, (((m : ℤ) + 1) * ((K : ℤ) * |z j|) + 1) ≤ ∑ _j : κ, p i0 :=
          Finset.sum_le_sum (fun j _ => hs0 j)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.sum_const,
          Finset.card_univ, hκ] at h2
        simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one] at h2
        have h3 : ((m : ℤ) + 1) * (∑ j, (K : ℤ) * |z j| + 1) ≤ ((m : ℤ) + 1) * p i0 := by
          linarith
        have h4 : ∑ j, (K : ℤ) * |z j| + 1 ≤ p i0 := le_of_mul_le_mul_left h3 (by linarith)
        linarith
      have hsplit : ∀ i, ∑ j, A i j * z j
          = A i j0 * z j0 + ∑ j' : {j : κ // j ≠ j0}, A i j'.1 * z j'.1 :=
        fun i => Fintype.sum_eq_add_sum_subtype_ne (fun j => A i j * z j) j0
      -- induction hypothesis for the restriction of `z`
      have hz' := hmain' (fun j' => z j'.1) (fun i => by
        have h1 : ∑ j : {j : κ // j ≠ j0}, (A i0 j0 * A i.1 j.1 - A i.1 j0 * A i0 j.1) * z j.1
            = A i0 j0 * ∑ j, A i.1 j * z j - A i.1 j0 * ∑ j, A i0 j * z j := by
          rw [hsplit i.1, hsplit i0]
          have h2 : ∑ j : {j : κ // j ≠ j0}, (A i0 j0 * A i.1 j.1 - A i.1 j0 * A i0 j.1) * z j.1
              = A i0 j0 * ∑ j' : {j : κ // j ≠ j0}, A i.1 j'.1 * z j'.1
                - A i.1 j0 * ∑ j' : {j : κ // j ≠ j0}, A i0 j'.1 * z j'.1 := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun j' _ => by ring)
          rw [h2]; ring
        rw [h1, hrow, mul_zero, sub_zero]
        exact Dvd.dvd.mul_left (hdiv i.1) _) (fun j' => by
        have h1 := hsmall j'.1
        simp only [dif_neg j'.2, Subtype.coe_eta] at h1
        rw [hD] at h1
        have h3 : (0 : ℤ) ≤ (((m : ℤ) + 1) * ((K : ℤ) + 1)) * |z j'.1| :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (abs_nonneg _)
        have h5 : (((m : ℤ) + 1) * ((K : ℤ) + 1) + (mo336335_D m (2 * K * K) : ℤ)) * |z j'.1|
            = (((m : ℤ) + 1) * ((K : ℤ) + 1)) * |z j'.1|
              + (mo336335_D m (2 * K * K) : ℤ) * |z j'.1| := by ring
        linarith)
      have hzj0 : z j0 = 0 := by
        have h1 := hsplit i0
        rw [hrow] at h1
        have h2 : ∑ j' : {j : κ // j ≠ j0}, A i0 j'.1 * z j'.1 = 0 :=
          Finset.sum_eq_zero (fun j' _ => by rw [hz' j', mul_zero])
        rw [h2, add_zero] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left hj0
      intro j
      by_cases h : j = j0
      · rw [h]; exact hzj0
      · exact hz' ⟨j, h⟩

/-- Two naturals with the same quotient by `q > 0` differ by less than `q`. -/
theorem mo336335_div_eq {a b q : ℕ} (hq : 0 < q) (h : a / q = b / q) :
    |(a : ℤ) - (b : ℤ)| < (q : ℤ) := by
  have ha := Nat.div_add_mod a q
  have hb := Nat.div_add_mod b q
  have ha' := Nat.mod_lt a hq
  have hb' := Nat.mod_lt b hq
  rw [h] at ha
  rw [abs_lt]
  constructor <;> omega

/-- Counting: the cell map is injective on the points. -/
theorem mo336335_count {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (p N : Fin n → ℕ) (D : ℕ)
    (σ : Fin n → Fin n) (hp : ∀ i, 0 < p i)
    (hmain : ∀ z : Fin n → ℤ, (∀ i, (p i : ℤ) ∣ ∑ j, A i j * z j) →
      (∀ j, (D : ℤ) * |z j| < (p (σ j) : ℤ)) → ∀ j, z j = 0) :
    Nat.card (Points A p N) ≤ ∏ j, (N j * D / p (σ j) + 1) := by
  have hinj : Function.Injective (fun (x : Points A p N) (j : Fin n) =>
      (⟨(x.1 j).val * D / p (σ j), Nat.lt_succ_of_le (Nat.div_le_div_right
        (Nat.mul_le_mul_right D (Nat.le_of_lt_succ (x.1 j).isLt)))⟩ : Fin (N j * D / p (σ j) + 1))) := by
    intro x y hxy
    have hz := hmain (fun j => ((x.1 j).val : ℤ) - ((y.1 j).val : ℤ)) (fun i => by
      have h1 : ∑ j, A i j * (((x.1 j).val : ℤ) - ((y.1 j).val : ℤ))
          = ∑ j, A i j * ((x.1 j).val : ℤ) - ∑ j, A i j * ((y.1 j).val : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [h1]
      exact dvd_sub (x.2 i) (y.2 i)) (fun j => by
      have h1 := congrArg Fin.val (congrFun hxy j)
      simp only at h1
      have h2 := mo336335_div_eq (hp (σ j)) h1
      have h3 : (D : ℤ) * |((x.1 j).val : ℤ) - ((y.1 j).val : ℤ)|
          = |(((x.1 j).val * D : ℕ) : ℤ) - (((y.1 j).val * D : ℕ) : ℤ)| := by
        push_cast
        rw [← sub_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg D), mul_comm]
      rw [h3]
      exact h2)
    apply Subtype.ext
    funext j
    apply Fin.ext
    have h4 : ((x.1 j).val : ℤ) - ((y.1 j).val : ℤ) = 0 := hz j
    omega
  have h := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_pi] at h
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using h

end Mo336335Corrected

open OMA.S_mo_336335 Mo336335Corrected Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_336335.main := by
  intro n K
  have hDpos : 0 < mo336335_D n K := mo336335_D_pos n K
  refine ⟨(mo336335_D n K : ℝ) ^ n, 0, by positivity, ?_⟩
  intro A p N hdet hK hp _
  have hppos : ∀ i, 0 < p i := fun i => (hp i).1.pos
  obtain ⟨σ0, hσ0, hmain⟩ := mo336335_key n (Fin n) (Fin n) (Fintype.card_fin n) (Fintype.card_fin n)
    K A (fun i => (p i : ℤ)) hK (fun z hz => by
      have h1 : A.mulVec z = 0 := by
        funext i
        exact hz i
      have h2 := Matrix.eq_zero_of_mulVec_eq_zero hdet h1
      intro j
      rw [h2]; rfl)
  refine ⟨Equiv.ofBijective σ0 (Finite.injective_iff_bijective.mp hσ0), ?_⟩
  have hcount := mo336335_count A p N (mo336335_D n K) σ0 hppos hmain
  have hcountR : (Nat.card (Points A p N) : ℝ)
      ≤ ((∏ j, (N j * mo336335_D n K / p (σ0 j) + 1) : ℕ) : ℝ) := by
    exact_mod_cast hcount
  have hD1 : (1 : ℝ) ≤ (mo336335_D n K : ℝ) := by exact_mod_cast hDpos
  have hprod : ((∏ j, (N j * mo336335_D n K / p (σ0 j) + 1) : ℕ) : ℝ)
      ≤ (mo336335_D n K : ℝ) ^ n * ∏ i, ((N i : ℝ) / (p (σ0 i) : ℝ) + 1) := by
    have h1 : (mo336335_D n K : ℝ) ^ n * ∏ i, ((N i : ℝ) / (p (σ0 i) : ℝ) + 1)
        = ∏ i : Fin n, ((mo336335_D n K : ℝ) * ((N i : ℝ) / (p (σ0 i) : ℝ) + 1)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, Nat.cast_prod]
    refine Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => ?_)
    have hpj : (0 : ℝ) < (p (σ0 j) : ℝ) := by exact_mod_cast hppos (σ0 j)
    have h2 : ((N j * mo336335_D n K / p (σ0 j) : ℕ) : ℝ)
        ≤ ((N j * mo336335_D n K : ℕ) : ℝ) / (p (σ0 j) : ℝ) := Nat.cast_div_le
    have h3 : (0 : ℝ) ≤ (N j : ℝ) / (p (σ0 j) : ℝ) := by positivity
    have h4 : ((N j * mo336335_D n K : ℕ) : ℝ) / (p (σ0 j) : ℝ)
        = (mo336335_D n K : ℝ) * ((N j : ℝ) / (p (σ0 j) : ℝ)) := by
      push_cast; ring
    have h5 : (mo336335_D n K : ℝ) * ((N j : ℝ) / (p (σ0 j) : ℝ) + 1)
        = (mo336335_D n K : ℝ) * ((N j : ℝ) / (p (σ0 j) : ℝ)) + (mo336335_D n K : ℝ) := by ring
    rw [Nat.cast_add, Nat.cast_one, h5]
    linarith
  have hdet1 : (1 : ℝ) ≤ (A.det.natAbs : ℝ) := by
    have h1 : 0 < A.det.natAbs := Int.natAbs_pos.mpr hdet
    exact_mod_cast h1
  have hprod0 : (0 : ℝ) ≤ ∏ i, ((N i : ℝ) / (p (σ0 i) : ℝ) + 1) :=
    Finset.prod_nonneg (fun i _ => by positivity)
  have hC0 : (0 : ℝ) ≤ (mo336335_D n K : ℝ) ^ n := by positivity
  have hfin : (mo336335_D n K : ℝ) ^ n * ∏ i, ((N i : ℝ) / (p (σ0 i) : ℝ) + 1)
      ≤ (mo336335_D n K : ℝ) ^ n * (A.det.natAbs : ℝ) * ∏ i, ((N i : ℝ) / (p (σ0 i) : ℝ) + 1) := by
    have h1 : (mo336335_D n K : ℝ) ^ n * 1 ≤ (mo336335_D n K : ℝ) ^ n * (A.det.natAbs : ℝ) :=
      mul_le_mul_of_nonneg_left hdet1 hC0
    rw [mul_one] at h1
    exact mul_le_mul_of_nonneg_right h1 hprod0
  simp only [Equiv.ofBijective_apply]
  exact (hcountR.trans hprod).trans hfin
