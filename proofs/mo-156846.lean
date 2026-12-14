import OMAStatements.S_mo_156846

import Mathlib

/-!
# MathOverflow 156846: the linear system has a solution when the constant uses H_(n+1)

After multiplying row i by i + 1 the system is a symmetric difference operator whose kernel is the constants; adding
the weighted normalisation to every row gives an injective, hence surjective, endomorphism, and the right-hand side has
sum zero exactly for the constant with H_(n+1).
-/

namespace MO156846Corrected
open OMA.S_mo_156846

/-- The scaled row operator: row `i` is the sum of `v i - v k` over the `k` with `n ≤ i + k + 1`. -/
noncomputable def p83T (n : ℕ) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k : Fin n, (if n ≤ (i : ℕ) + (k : ℕ) + 1 then v i - v k else 0)

/-- The weighted normalisation functional. -/
noncomputable def p83phi (n : ℕ) (v : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, (((k : ℕ) : ℝ) + 1) * v k

theorem p83_sumT (n : ℕ) (v : Fin n → ℝ) : ∑ i : Fin n, p83T n v i = 0 := by
  unfold p83T
  have h : ∑ i : Fin n, ∑ k : Fin n, (if n ≤ (i : ℕ) + (k : ℕ) + 1 then v i - v k else 0)
      = ∑ i : Fin n, ∑ k : Fin n, (if n ≤ (i : ℕ) + (k : ℕ) + 1 then v k - v i else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.add_comm (k : ℕ) (i : ℕ)]
  have h3 : ∑ i : Fin n, ∑ k : Fin n, (if n ≤ (i : ℕ) + (k : ℕ) + 1 then v k - v i else 0)
      = - ∑ i : Fin n, ∑ k : Fin n, (if n ≤ (i : ℕ) + (k : ℕ) + 1 then v i - v k else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  linarith

theorem p83_quad (n : ℕ) (v : Fin n → ℝ) :
    2 * ∑ i : Fin n, v i * p83T n v i
      = ∑ i : Fin n, ∑ k : Fin n, (if n ≤ (i : ℕ) + (k : ℕ) + 1 then (v i - v k) ^ 2 else 0) := by
  have h1 : ∑ i : Fin n, v i * p83T n v i
      = ∑ i : Fin n, ∑ k : Fin n, (if n ≤ (i : ℕ) + (k : ℕ) + 1 then v i * (v i - v k) else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold p83T
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  have h2 : ∑ i : Fin n, ∑ k : Fin n, (if n ≤ (i : ℕ) + (k : ℕ) + 1 then v i * (v i - v k) else 0)
      = ∑ i : Fin n, ∑ k : Fin n, (if n ≤ (i : ℕ) + (k : ℕ) + 1 then v k * (v k - v i) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.add_comm (k : ℕ) (i : ℕ)]
  have h3 : ∑ i : Fin n, ∑ k : Fin n, (if n ≤ (i : ℕ) + (k : ℕ) + 1 then (v i - v k) ^ 2 else 0)
      = ∑ i : Fin n, ∑ k : Fin n, (if n ≤ (i : ℕ) + (k : ℕ) + 1 then v i * (v i - v k) else 0)
        + ∑ i : Fin n, ∑ k : Fin n, (if n ≤ (i : ℕ) + (k : ℕ) + 1 then v k * (v k - v i) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [h3, ← h2, ← h1]
  ring

theorem p83_ker (n : ℕ) (hn : 0 < n) (v : Fin n → ℝ) (h : ∀ i : Fin n, p83T n v i = 0) :
    ∀ i : Fin n, v i = v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  have hq := p83_quad n v
  have h0 : ∑ i : Fin n, v i * p83T n v i = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [h i, mul_zero]
  rw [h0, mul_zero] at hq
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ ∑ k : Fin n, (if n ≤ (i : ℕ) + (k : ℕ) + 1 then (v i - v k) ^ 2 else 0) := by
    intro i _
    refine Finset.sum_nonneg fun k _ => ?_
    split_ifs
    · exact sq_nonneg _
    · exact le_refl _
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hq.symm i (Finset.mem_univ i)
  have hnn2 : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (if n ≤ (i : ℕ) + (k : ℕ) + 1 then (v i - v k) ^ 2 else 0) := by
    intro k _
    split_ifs
    · exact sq_nonneg _
    · exact le_refl _
  have hk := (Finset.sum_eq_zero_iff_of_nonneg hnn2).mp hi ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    (Finset.mem_univ _)
  have hc : n ≤ (i : ℕ) + (n - 1) + 1 := by omega
  rw [if_pos hc] at hk
  have := pow_eq_zero_iff (two_ne_zero) |>.mp hk
  linarith

theorem p83_sum_weights (n : ℕ) :
    ∑ i ∈ Finset.range n, ((i : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem p83_sum_frac (n : ℕ) :
    ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * (1 / ((i : ℝ) + 2))
      = (n : ℝ) + 1 - ∑ j ∈ Finset.range (n + 1), 1 / ((j : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (m + 1)]
    have h2 : ((m : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem p83_sum_rhs (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * forcing n i = 0 := by
  unfold forcing
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, p83_sum_frac, p83_sum_weights]
  unfold constant
  have h1 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

theorem p83_window (n i : ℕ) (hi : i < n) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range n, (if n ≤ i + k + 1 then f k else 0)
      = ∑ j ∈ Finset.range (i + 1), f (n - (i + 1) + j) := by
  have hn : n = (n - (i + 1)) + (i + 1) := by omega
  conv_lhs => rw [hn, Finset.sum_range_add]
  have hz : ∑ k ∈ Finset.range (n - (i + 1)),
      (if n - (i + 1) + (i + 1) ≤ i + k + 1 then f k else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [if_neg (by omega)]
  rw [hz, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [if_pos (by omega)]

/-- The auxiliary endomorphism `v ↦ T v + phi v`. -/
noncomputable def p83S (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v := fun i => p83T n v i + p83phi n v
  map_add' v w := by
    funext i
    simp only [p83T, p83phi, Pi.add_apply]
    have e1 : ∑ k : Fin n, (if n ≤ (i : ℕ) + (k : ℕ) + 1 then v i + w i - (v k + w k) else 0)
        = ∑ k : Fin n, (if n ≤ (i : ℕ) + (k : ℕ) + 1 then v i - v k else 0)
          + ∑ k : Fin n, (if n ≤ (i : ℕ) + (k : ℕ) + 1 then w i - w k else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    have e2 : ∑ k : Fin n, (((k : ℕ) : ℝ) + 1) * (v k + w k)
        = ∑ k : Fin n, (((k : ℕ) : ℝ) + 1) * v k + ∑ k : Fin n, (((k : ℕ) : ℝ) + 1) * w k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e1, e2]
    ring
  map_smul' c v := by
    funext i
    simp only [p83T, p83phi, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have e1 : ∑ k : Fin n, (if n ≤ (i : ℕ) + (k : ℕ) + 1 then c * v i - c * v k else 0)
        = c * ∑ k : Fin n, (if n ≤ (i : ℕ) + (k : ℕ) + 1 then v i - v k else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    have e2 : ∑ k : Fin n, (((k : ℕ) : ℝ) + 1) * (c * v k)
        = c * ∑ k : Fin n, (((k : ℕ) : ℝ) + 1) * v k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e1, e2]
    ring

theorem p83S_apply (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    p83S n v i = p83T n v i + p83phi n v := rfl

theorem p83_phi_zero (n : ℕ) (v : Fin n → ℝ) (c : ℝ)
    (h : ∑ i : Fin n, p83S n v i = c) : (n : ℝ) * p83phi n v = c := by
  simp only [p83S_apply] at h
  rw [Finset.sum_add_distrib, p83_sumT, zero_add, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  exact h

theorem p83S_injective (n : ℕ) (hn : 0 < n) : Function.Injective (p83S n) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsum : ∑ i : Fin n, p83S n v i = 0 := by rw [hv]; simp
  have hphi : p83phi n v = 0 := by
    have := p83_phi_zero n v 0 hsum
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hn'
    · exact h
  have hT : ∀ i : Fin n, p83T n v i = 0 := by
    intro i
    have := congrFun hv i
    rw [p83S_apply, hphi, add_zero] at this
    exact this
  have hk := p83_ker n hn v hT
  have hphi2 : p83phi n v = v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ * ((n : ℝ) * ((n : ℝ) + 1) / 2) := by
    unfold p83phi
    rw [← p83_sum_weights, ← Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 1)) n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hk k]
    ring
  rw [hphi] at hphi2
  have hpos : (n : ℝ) * ((n : ℝ) + 1) / 2 ≠ 0 := by positivity
  have hc : v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0 := by
    rcases mul_eq_zero.mp hphi2.symm with h | h
    · exact h
    · exact absurd h hpos
  funext i
  rw [hk i, hc]
  rfl

end MO156846Corrected

open OMA.S_mo_156846 MO156846Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_156846.main := by
  intro n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsurj : Function.Surjective (p83S n) :=
    LinearMap.injective_iff_surjective.mp (p83S_injective n hn)
  obtain ⟨v, hv⟩ := hsurj (fun i : Fin n => (((i : ℕ) : ℝ) + 1) * forcing n (i : ℕ))
  have hsum : ∑ i : Fin n, p83S n v i = 0 := by
    rw [hv, Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 1) * forcing n i) n]
    exact p83_sum_rhs n hn
  have hphi : p83phi n v = 0 := by
    have := p83_phi_zero n v 0 hsum
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hn'
    · exact h
  let w : ℕ → ℝ := fun k => if h : k < n then v ⟨k, h⟩ else 0
  have hw : ∀ k : Fin n, w (k : ℕ) = v k := by
    intro k
    simp only [w]
    rw [dif_pos k.2]
  refine ⟨w, ?_, ?_⟩
  · intro i hi
    have hrow := congrFun hv ⟨i, hi⟩
    rw [p83S_apply, hphi, add_zero] at hrow
    unfold p83T at hrow
    have e1 : ∑ k : Fin n, (if n ≤ i + (k : ℕ) + 1 then v ⟨i, hi⟩ - v k else 0)
        = ∑ k ∈ Finset.range n, (if n ≤ i + k + 1 then w i - w k else 0) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => if n ≤ i + k + 1 then w i - w k else 0) n]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hw k, ← hw ⟨i, hi⟩]
    rw [e1, p83_window n i hi (fun k => w i - w k)] at hrow
    simp only at hrow
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hrow
    have hi1 : ((i : ℝ) + 1) ≠ 0 := by positivity
    push_cast at hrow
    field_simp
    linarith
  · have e2 : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * w i = p83phi n v := by
      unfold p83phi
      rw [← Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 1) * w i) n]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hw k]
    rw [e2, hphi]
