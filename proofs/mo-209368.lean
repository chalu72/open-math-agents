import OMAStatements.S_mo_209368

import Mathlib

/-!
# MathOverflow 209368: R'(n) = 2(n-1)(n-1)! for the path, for every n

Double counting. For a function g of two vertices and a ≠ b, the sum over all permutations σ of g (σ a) (σ b) does
not depend on the pair (a, b) (`p293_indep`), and n(n-1) times it equals n! times the sum of g over all ordered
pairs of distinct vertices (`p293_val`). With g = 1 on adjacent vertices of the path this sum is 2(n-1)
(`p293_count`), so each of the n-1 edges is mapped onto an edge by 2(n-1)·(n-2)! permutations (n ≥ 2), in total
2(n-1)(n-1)!.
-/

namespace Mo209368Corrected
open OMA.S_mo_209368

/-- A permutation sending an ordered pair of distinct points to another one (two swaps). -/
theorem p293_exists_perm {α : Type*} [DecidableEq α] {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ τ : Equiv.Perm α, τ a = c ∧ τ b = d := by
  have h1 : c ≠ Equiv.swap a c b := by
    intro h
    apply hab
    have h2 : Equiv.swap a c a = Equiv.swap a c b := by
      rw [Equiv.swap_apply_left]
      exact h
    exact (Equiv.swap a c).injective h2
  refine ⟨Equiv.swap (Equiv.swap a c b) d * Equiv.swap a c, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1 hcd]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- The sum over all permutations of `g (σ a) (σ b)` does not depend on the pair `a ≠ b`. -/
theorem p293_indep {α : Type*} [DecidableEq α] [Fintype α] (g : α → α → ℕ) {a b c d : α}
    (hab : a ≠ b) (hcd : c ≠ d) :
    ∑ σ : Equiv.Perm α, g (σ c) (σ d) = ∑ σ : Equiv.Perm α, g (σ a) (σ b) := by
  obtain ⟨τ, h1, h2⟩ := p293_exists_perm hab hcd
  have h3 : ∑ σ : Equiv.Perm α, g ((Equiv.mulRight τ σ) a) ((Equiv.mulRight τ σ) b)
      = ∑ σ : Equiv.Perm α, g (σ a) (σ b) :=
    Equiv.sum_comp (Equiv.mulRight τ) (fun σ : Equiv.Perm α => g (σ a) (σ b))
  rw [← h3]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, h2]

/-- Double counting over all ordered pairs of distinct points. -/
theorem p293_total {α : Type*} [DecidableEq α] [Fintype α] (g : α → α → ℕ) :
    ∑ p ∈ (Finset.univ : Finset α).offDiag, ∑ σ : Equiv.Perm α, g (σ p.1) (σ p.2)
      = (Fintype.card α).factorial * ∑ p ∈ (Finset.univ : Finset α).offDiag, g p.1 p.2 := by
  have h : ∀ σ : Equiv.Perm α, ∑ p ∈ (Finset.univ : Finset α).offDiag, g (σ p.1) (σ p.2)
      = ∑ p ∈ (Finset.univ : Finset α).offDiag, g p.1 p.2 := by
    intro σ
    refine Finset.sum_equiv (Equiv.prodCongr σ σ) ?_ ?_
    · intro p
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Equiv.prodCongr_apply,
        Prod.map_fst, Prod.map_snd, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    · intro p _
      rfl
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun σ _ => h σ), Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, smul_eq_mul]

/-- The value of the sum for one pair, up to the factor `card α * (card α - 1)`. -/
theorem p293_val {α : Type*} [DecidableEq α] [Fintype α] (g : α → α → ℕ) {a b : α}
    (hab : a ≠ b) :
    Fintype.card α * (Fintype.card α - 1) * ∑ σ : Equiv.Perm α, g (σ a) (σ b)
      = (Fintype.card α).factorial * ∑ p ∈ (Finset.univ : Finset α).offDiag, g p.1 p.2 := by
  have h : ∑ p ∈ (Finset.univ : Finset α).offDiag, ∑ σ : Equiv.Perm α, g (σ p.1) (σ p.2)
      = ∑ _p ∈ (Finset.univ : Finset α).offDiag, ∑ σ : Equiv.Perm α, g (σ a) (σ b) :=
    Finset.sum_congr rfl (fun p hp => p293_indep g hab (Finset.mem_offDiag.mp hp).2.2)
  rw [← p293_total g, h, Finset.sum_const, Finset.offDiag_card, Finset.card_univ, smul_eq_mul,
    Nat.mul_sub_one]

/-- Adjacency in the path, as a 0/1 value. -/
def p293_adj {k : ℕ} (x y : Fin k) : ℕ :=
  if (x.val + 1 = y.val ∨ y.val + 1 = x.val) then 1 else 0

/-- The path on `m + 1` vertices has `m` edges `(i, i + 1)`. -/
theorem p293_cardE (m : ℕ) :
    ((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
      (fun p => p.1.val + 1 = p.2.val)).card = m := by
  have h : (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
      (fun p => p.1.val + 1 = p.2.val)
      = (Finset.univ : Finset (Fin m)).image (fun k => (Fin.castSucc k, Fin.succ k)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro hxy
      have hy := y.isLt
      refine ⟨⟨x.val, by omega⟩, Fin.ext rfl, Fin.ext ?_⟩
      rw [Fin.val_succ]
      exact hxy
    · rintro ⟨k, rfl, rfl⟩
      rw [Fin.val_succ, Fin.val_castSucc]
  rw [h, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro k k' hk
  exact Fin.castSucc_injective _ (Prod.mk.inj hk).1

/-- The path on `m + 1` vertices has `2 * m` ordered pairs of adjacent vertices. -/
theorem p293_count (m : ℕ) :
    ∑ p ∈ (Finset.univ : Finset (Fin (m + 1))).offDiag, p293_adj p.1 p.2 = 2 * m := by
  have h1 : ∑ p ∈ (Finset.univ : Finset (Fin (m + 1))).offDiag, p293_adj p.1 p.2
      = ∑ p : Fin (m + 1) × Fin (m + 1), p293_adj p.1 p.2 := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro p _ hp
    have h2 : p.1 = p.2 := by
      by_contra hne
      exact hp (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩)
    unfold p293_adj
    rw [h2, if_neg]
    omega
  have h3 : ((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
      (fun p => p.2.val + 1 = p.1.val)).card
      = ((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
      (fun p => p.1.val + 1 = p.2.val)).card := by
    refine Finset.card_equiv (Equiv.prodComm _ _) ?_
    intro p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.prodComm_apply,
      Prod.fst_swap, Prod.snd_swap]
  have h4 : Disjoint
      ((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
        (fun p => p.1.val + 1 = p.2.val))
      ((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
        (fun p => p.2.val + 1 = p.1.val)) := by
    refine Finset.disjoint_filter.mpr ?_
    intro p _ h5 h6
    omega
  unfold p293_adj at h1
  unfold p293_adj
  rw [h1, ← Finset.card_filter, Finset.filter_or, Finset.card_union_of_disjoint h4, h3,
    p293_cardE]
  omega

/-- `preserved` as a sum of adjacency values over the edges. -/
theorem p293_preserved {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    preserved σ = ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1.val + 1 = p.2.val), p293_adj (σ p.1) (σ p.2) := by
  unfold preserved p293_adj
  rw [← Finset.filter_filter, Finset.card_filter]

theorem p293_main (m : ℕ) :
    ∑ σ : Equiv.Perm (Fin (m + 1)), preserved σ = 2 * m * Nat.factorial m := by
  rw [Finset.sum_congr rfl (fun σ _ => p293_preserved σ), Finset.sum_comm]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [Finset.card_eq_zero.mp (p293_cardE 0), Finset.sum_empty, Nat.mul_zero, Nat.zero_mul]
  · have h : ∀ p ∈ (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
        (fun p => p.1.val + 1 = p.2.val),
        ∑ σ : Equiv.Perm (Fin (m + 1)), p293_adj (σ p.1) (σ p.2)
          = ∑ σ : Equiv.Perm (Fin (m + 1)), p293_adj (σ (0 : Fin (m + 1))) (σ (Fin.last m)) := by
      intro p hp
      have h1 : p.1.val + 1 = p.2.val := (Finset.mem_filter.mp hp).2
      have h2 : p.1 ≠ p.2 := by
        intro h3
        rw [h3] at h1
        omega
      have h4 : (0 : Fin (m + 1)) ≠ Fin.last m := by
        intro h5
        have h6 := congrArg Fin.val h5
        rw [Fin.val_zero, Fin.val_last] at h6
        omega
      exact p293_indep p293_adj h4 h2
    have h7 : (0 : Fin (m + 1)) ≠ Fin.last m := by
      intro h5
      have h6 := congrArg Fin.val h5
      rw [Fin.val_zero, Fin.val_last] at h6
      omega
    have h8 := p293_val (p293_adj (k := m + 1)) h7
    rw [Fintype.card_fin, Nat.add_sub_cancel, p293_count, Nat.factorial_succ] at h8
    rw [Finset.sum_congr rfl h, Finset.sum_const, p293_cardE, smul_eq_mul]
    have h9 : 0 < (m + 1) * m := Nat.mul_pos (Nat.succ_pos m) hm
    refine Nat.eq_of_mul_eq_mul_left h9 ?_
    calc (m + 1) * m * (m * ∑ σ : Equiv.Perm (Fin (m + 1)),
            p293_adj (σ (0 : Fin (m + 1))) (σ (Fin.last m)))
        = m * ((m + 1) * m * ∑ σ : Equiv.Perm (Fin (m + 1)),
            p293_adj (σ (0 : Fin (m + 1))) (σ (Fin.last m))) := by ring
      _ = m * ((m + 1) * Nat.factorial m * (2 * m)) := by rw [h8]
      _ = (m + 1) * m * (2 * m * Nat.factorial m) := by ring

end Mo209368Corrected

open OMA.S_mo_209368 Mo209368Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_209368.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact p293_main m
