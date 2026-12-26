import OMAStatements.S_mo_150906

import Mathlib

/-!
# The expected number of local maxima is at most (3/4)·N for connected graphs on N ≥ 2 vertices

Let t = N / 2 (so t ≥ 1) and choose for every vertex v a neighbour w(v).
1. Pointwise bound: for every labelling σ the number of distinct local-maximum values is at most
   (N - t) + #{v : σ v < t and σ (w v) < t}: at most N - t values exceed t, and a value ≤ t at v forces the
   labels of v and of w(v) below t.
2. Pair count: the number F of labellings with two given distinct vertices both below t does not depend on
   the pair, and double counting gives (N² - N) · F = N! · (t² - t).
3. Summing over σ and dividing by N!: E ≤ (N - t) + t(t-1)/(N-1) ≤ 3N/4.
-/

namespace Mo150906Corrected
open OMA.S_mo_150906

/-! ### Counting labellings with two given vertices both below a threshold -/

/-- Number of labellings in which the labels of `a` and of `b` are both below `t`. -/
def p383_F (N t : ℕ) (a b : Fin N) : ℕ :=
  (Finset.univ.filter
    (fun σ : Equiv.Perm (Fin N) => (σ a).val < t ∧ (σ b).val < t)).card

/-- A permutation moving a given pair of distinct points to another one. -/
theorem p383_exists_perm {α : Type*} [DecidableEq α] (v w a b : α) (hvw : v ≠ w)
    (hab : a ≠ b) : ∃ τ : Equiv.Perm α, τ v = a ∧ τ w = b := by
  refine ⟨Equiv.swap (Equiv.swap v a w) b * Equiv.swap v a, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne ?_ hab
    intro h
    have h2 := congrArg (Equiv.swap v a) h
    rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at h2
    exact hvw h2
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- The count does not depend on the pair of distinct vertices. -/
theorem p383_F_eq {N : ℕ} (t : ℕ) (v w a b : Fin N) (hvw : v ≠ w) (hab : a ≠ b) :
    p383_F N t a b = p383_F N t v w := by
  obtain ⟨τ, h1, h2⟩ := p383_exists_perm v w a b hvw hab
  unfold p383_F
  refine Finset.card_equiv (Equiv.mulRight τ) (fun σ => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulRight,
    Equiv.Perm.mul_apply, h1, h2]

theorem p383_card_lt {N : ℕ} (t : ℕ) (ht : t ≤ N) (σ : Equiv.Perm (Fin N)) :
    (Finset.univ.filter (fun a : Fin N => (σ a).val < t)).card = t := by
  rw [Finset.card_equiv σ (t := Finset.univ.filter (fun a : Fin N => a.val < t))
    (fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
  rw [Fin.card_filter_val_lt]
  exact min_eq_right ht

/-- In every labelling exactly `t * t - t` ordered pairs of distinct vertices have both labels
below `t`. -/
theorem p383_offDiag_card {N : ℕ} (t : ℕ) (ht : t ≤ N) (σ : Equiv.Perm (Fin N)) :
    ((Finset.univ : Finset (Fin N)).offDiag.filter
      (fun p : Fin N × Fin N => (σ p.1).val < t ∧ (σ p.2).val < t)).card = t * t - t := by
  have h : (Finset.univ : Finset (Fin N)).offDiag.filter
      (fun p : Fin N × Fin N => (σ p.1).val < t ∧ (σ p.2).val < t)
      = (Finset.univ.filter (fun a : Fin N => (σ a).val < t)).offDiag := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
    tauto
  rw [h, Finset.offDiag_card, p383_card_lt t ht σ]

/-- Double counting: `(N * N - N) * F = N! * (t * t - t)`. -/
theorem p383_count {N : ℕ} (t : ℕ) (ht : t ≤ N) (v w : Fin N) (hvw : v ≠ w) :
    (N * N - N) * p383_F N t v w
      = Fintype.card (Equiv.Perm (Fin N)) * (t * t - t) := by
  have h1 : ∑ σ : Equiv.Perm (Fin N), ((Finset.univ : Finset (Fin N)).offDiag.filter
      (fun p : Fin N × Fin N => (σ p.1).val < t ∧ (σ p.2).val < t)).card
      = Fintype.card (Equiv.Perm (Fin N)) * (t * t - t) := by
    rw [Finset.sum_congr rfl (fun σ _ => p383_offDiag_card t ht σ), Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
  have h2 : ∑ σ : Equiv.Perm (Fin N), ((Finset.univ : Finset (Fin N)).offDiag.filter
      (fun p : Fin N × Fin N => (σ p.1).val < t ∧ (σ p.2).val < t)).card
      = ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag, p383_F N t p.1 p.2 := by
    simp only [Finset.card_filter, p383_F]
    exact Finset.sum_comm
  have h3 : ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag, p383_F N t p.1 p.2
      = (N * N - N) * p383_F N t v w := by
    rw [Finset.sum_congr rfl
      (fun p hp => p383_F_eq t v w p.1 p.2 hvw (Finset.mem_offDiag.mp hp).2.2),
      Finset.sum_const, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← h3, ← h2, h1]

/-! ### The pointwise bound -/

theorem p383_mem_cn {N : ℕ} (G : SimpleGraph (Fin N)) (i j : Fin N) :
    j ∈ OMA.S_mo_150906.closedNeighborhood G i ↔ (j = i ∨ G.Adj i j) := by
  classical
  unfold OMA.S_mo_150906.closedNeighborhood
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem p383_le_lm {N : ℕ} (G : SimpleGraph (Fin N)) (σ : Equiv.Perm (Fin N)) (i j : Fin N)
    (h : j = i ∨ G.Adj i j) : (σ j).val + 1 ≤ OMA.S_mo_150906.localMaximum G σ i := by
  unfold OMA.S_mo_150906.localMaximum
  exact Finset.le_sup (f := fun j => (σ j).val + 1) ((p383_mem_cn G i j).mpr h)

theorem p383_lm_le {N : ℕ} (G : SimpleGraph (Fin N)) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    OMA.S_mo_150906.localMaximum G σ i ≤ N := by
  unfold OMA.S_mo_150906.localMaximum
  exact Finset.sup_le (fun j _ => Nat.succ_le_of_lt (σ j).isLt)

/-- At most `N - t` local-maximum values exceed `t`; a value at most `t` at the vertex `v`
forces the labels of `v` and of its neighbour `w v` below `t`. -/
theorem p383_pointwise {N : ℕ} (G : SimpleGraph (Fin N)) (σ : Equiv.Perm (Fin N)) (t : ℕ)
    (w : Fin N → Fin N) (hw : ∀ v, G.Adj v (w v)) :
    OMA.S_mo_150906.localMaximaCard G σ ≤ (N - t) +
      (Finset.univ.filter (fun v : Fin N => (σ v).val < t ∧ (σ (w v)).val < t)).card := by
  have hsub : OMA.S_mo_150906.localMaximaValues G σ ⊆ Finset.Ioc t N ∪
      (Finset.univ.filter (fun v : Fin N => (σ v).val < t ∧ (σ (w v)).val < t)).image
        (fun i => OMA.S_mo_150906.localMaximum G σ i) := by
    intro x hx
    unfold OMA.S_mo_150906.localMaximaValues at hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    by_cases hi : t < OMA.S_mo_150906.localMaximum G σ i
    · exact Finset.mem_union_left _ (Finset.mem_Ioc.mpr ⟨hi, p383_lm_le G σ i⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩)
      · have h1 := p383_le_lm G σ i i (Or.inl rfl)
        omega
      · have h1 := p383_le_lm G σ i (w i) (Or.inr (hw i))
        omega
  unfold OMA.S_mo_150906.localMaximaCard
  calc (OMA.S_mo_150906.localMaximaValues G σ).card
      ≤ (Finset.Ioc t N ∪
          (Finset.univ.filter (fun v : Fin N => (σ v).val < t ∧ (σ (w v)).val < t)).image
            (fun i => OMA.S_mo_150906.localMaximum G σ i)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Ioc t N).card +
          ((Finset.univ.filter (fun v : Fin N => (σ v).val < t ∧ (σ (w v)).val < t)).image
            (fun i => OMA.S_mo_150906.localMaximum G σ i)).card := Finset.card_union_le _ _
    _ ≤ (N - t) +
          (Finset.univ.filter (fun v : Fin N => (σ v).val < t ∧ (σ (w v)).val < t)).card := by
        rw [Nat.card_Ioc]
        exact Nat.add_le_add_left Finset.card_image_le _

/-- Summing the pointwise bound over all labellings. -/
theorem p383_sum {N : ℕ} (G : SimpleGraph (Fin N)) (t : ℕ) (w : Fin N → Fin N)
    (hw : ∀ v, G.Adj v (w v)) :
    ∑ σ : Equiv.Perm (Fin N), OMA.S_mo_150906.localMaximaCard G σ ≤
      Fintype.card (Equiv.Perm (Fin N)) * (N - t) + ∑ v : Fin N, p383_F N t v (w v) := by
  calc ∑ σ : Equiv.Perm (Fin N), OMA.S_mo_150906.localMaximaCard G σ
      ≤ ∑ σ : Equiv.Perm (Fin N), ((N - t) +
          (Finset.univ.filter (fun v : Fin N => (σ v).val < t ∧ (σ (w v)).val < t)).card) :=
        Finset.sum_le_sum (fun σ _ => p383_pointwise G σ t w hw)
    _ = Fintype.card (Equiv.Perm (Fin N)) * (N - t) + ∑ v : Fin N, p383_F N t v (w v) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        congr 1
        simp only [Finset.card_filter, p383_F]
        exact Finset.sum_comm

/-! ### The final arithmetic -/

theorem p383_arith (t N S f F : ℝ) (ht : 1 ≤ t) (hN : N = 2 * t ∨ N = 2 * t + 1)
    (hf : 0 < f) (hS : S ≤ f * (N - t) + N * F)
    (hF : (N * N - N) * F = f * (t * t - t)) : S / f ≤ 3 / 4 * N := by
  rw [div_le_iff₀ hf]
  have hK : 0 < N * N - N := by
    rcases hN with h | h <;> subst h <;> nlinarith
  have hpoly : (N * N - N) * (N - t) + N * (t * t - t) ≤ 3 / 4 * N * (N * N - N) := by
    rcases hN with h | h <;> subst h <;>
      nlinarith [mul_nonneg (le_trans zero_le_one ht) (le_trans zero_le_one ht)]
  have h1 : (N * N - N) * S ≤ (N * N - N) * (3 / 4 * N * f) := by
    calc (N * N - N) * S ≤ (N * N - N) * (f * (N - t) + N * F) :=
          mul_le_mul_of_nonneg_left hS hK.le
      _ = f * ((N * N - N) * (N - t) + N * (t * t - t)) := by linear_combination N * hF
      _ ≤ f * (3 / 4 * N * (N * N - N)) := mul_le_mul_of_nonneg_left hpoly hf.le
      _ = (N * N - N) * (3 / 4 * N * f) := by ring
  exact le_of_mul_le_mul_left h1 hK

end Mo150906Corrected

open OMA.S_mo_150906 Mo150906Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_150906.main := by
  refine ⟨3 / 4, by norm_num, by norm_num, fun N G hN hG => ?_⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  choose w hw using hG.preconnected.exists_adj_of_nontrivial
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, 1 ≤ t ∧ (N = 2 * t ∨ N = 2 * t + 1) :=
    ⟨N / 2, by omega, by omega⟩
  have htN : t ≤ N := by omega
  have v0 : Fin N := ⟨0, by omega⟩
  have hsum := p383_sum G t w hw
  rw [Finset.sum_congr rfl
    (fun v _ => p383_F_eq t v0 (w v0) v (w v) (hw v0).ne (hw v).ne), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hcnt := p383_count t htN v0 (w v0) (hw v0).ne
  have hsumR : (∑ σ : Equiv.Perm (Fin N), (OMA.S_mo_150906.localMaximaCard G σ : ℝ)) ≤
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * ((N : ℝ) - (t : ℝ))
        + (N : ℝ) * (p383_F N t v0 (w v0) : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hsum
    rw [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub htN] at h
    exact h
  have hcntR : ((N : ℝ) * (N : ℝ) - (N : ℝ)) * (p383_F N t v0 (w v0) : ℝ)
      = (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * ((t : ℝ) * (t : ℝ) - (t : ℝ)) := by
    have h := congrArg (Nat.cast (R := ℝ)) hcnt
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Nat.le_mul_self N),
      Nat.cast_sub (Nat.le_mul_self t), Nat.cast_mul, Nat.cast_mul] at h
    exact h
  have hfpos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hNR : (N : ℝ) = 2 * (t : ℝ) ∨ (N : ℝ) = 2 * (t : ℝ) + 1 := by
    rcases ht2 with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  unfold OMA.S_mo_150906.expectedLocalMaxima
  exact p383_arith (t : ℝ) (N : ℝ) _ _ _ (by exact_mod_cast ht1) hNR hfpos hsumR hcntR
