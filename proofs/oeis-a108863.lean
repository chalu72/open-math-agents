import OMAStatements.S_oeis_a108863

import Mathlib

/-!
# A108863 (Dyck paths with exactly one UUUD) is the Motzkin transform of 0, 0, 0, A001651

A. Words and trees. No occurrence of UUUD crosses a D it does not end with. On binary trees put
   G k nil = [3 ≤ k] and G k (node l r) = G (k+1) l + G 0 r. With Mathlib's first-return decomposition of
   Dyck words (`DyckWord.ofTree`), the number of occurrences in U^k w(T) D is G k T, and in w(T) it is G 0 T.
   Also G k = G 3 for k ≥ 3.
B. Counting. Let P k j be the series counting trees with n nodes and G k = j. Splitting at the root gives
   P k 0 = [k < 3] + X · P (k+1) 0 · P 0 0 and P k 1 = [k ≥ 3] + X · (P (k+1) 1 · P 0 0 + P (k+1) 0 · P 0 1),
   and A = P 0 1.
C. Algebra in ℤ[[X]]. P 3 0 = 0, P 2 0 = 1, P 1 0 = 1 + X · P 0 0, so P 0 0 satisfies the Motzkin equation,
   as does M; hence P 0 0 = M (no zero divisors). The four equations for P k 1 then give `main` by a linear
   combination.
-/

namespace OeisA108863Corrected
open OMA.S_oeis_a108863

/-! ### Module A: occurrences of UUUD in words, and the statistic on binary trees -/

theorem p384_occ_nil : OMA.S_oeis_a108863.occ [] = 0 := rfl

theorem p384_occ_cons (x : DyckStep) (l : List DyckStep) :
    OMA.S_oeis_a108863.occ (x :: l)
      = OMA.S_oeis_a108863.occ l
        + (if (x :: l).take 4 = [DyckStep.U, DyckStep.U, DyckStep.U, DyckStep.D] then 1 else 0) := by
  unfold OMA.S_oeis_a108863.occ
  rw [List.tails_cons, List.countP_cons]
  simp only [decide_eq_true_eq]

/-- No occurrence crosses a `D` unless it ends with it. -/
theorem p384_occ_append_D (X Y : List DyckStep) :
    OMA.S_oeis_a108863.occ (X ++ DyckStep.D :: Y)
      = OMA.S_oeis_a108863.occ (X ++ [DyckStep.D]) + OMA.S_oeis_a108863.occ Y := by
  induction X with
  | nil =>
    rw [List.nil_append, List.nil_append, p384_occ_cons, p384_occ_cons, p384_occ_nil]
    simp only [List.take_succ_cons, List.cons.injEq, reduceCtorEq, false_and, ↓reduceIte, add_zero,
      List.take_nil, List.nil_eq, and_self, zero_add]
  | cons x X ih =>
    rw [List.cons_append, List.cons_append, p384_occ_cons, p384_occ_cons, ih]
    have h : ((x :: (X ++ DyckStep.D :: Y)).take 4
          = [DyckStep.U, DyckStep.U, DyckStep.U, DyckStep.D])
        ↔ ((x :: (X ++ [DyckStep.D])).take 4
          = [DyckStep.U, DyckStep.U, DyckStep.U, DyckStep.D]) := by
      rcases X with _ | ⟨y, _ | ⟨z, _ | ⟨w, X⟩⟩⟩ <;>
        simp only [List.nil_append, List.cons_append, List.take_succ_cons, List.take_zero,
          List.cons.injEq, reduceCtorEq, false_and, and_false, and_true, List.take_nil, List.nil_eq,
          and_self, List.ne_cons_self]
    simp only [h]
    exact Nat.add_right_comm _ _ _

theorem p384_occ_UUUU (l : List DyckStep) :
    OMA.S_oeis_a108863.occ (DyckStep.U :: DyckStep.U :: DyckStep.U :: DyckStep.U :: l)
      = OMA.S_oeis_a108863.occ (DyckStep.U :: DyckStep.U :: DyckStep.U :: l) := by
  rw [p384_occ_cons (l := DyckStep.U :: DyckStep.U :: DyckStep.U :: l)]
  simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, reduceCtorEq, and_true, and_false,
    ↓reduceIte, add_zero]

theorem p384_occ_replicate (k : ℕ) :
    OMA.S_oeis_a108863.occ (List.replicate (k + 3) DyckStep.U ++ [DyckStep.D]) = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have e : List.replicate (k + 1 + 3) DyckStep.U ++ [DyckStep.D]
        = DyckStep.U :: DyckStep.U :: DyckStep.U :: DyckStep.U ::
            (List.replicate k DyckStep.U ++ [DyckStep.D]) := rfl
    have e2 : List.replicate (k + 3) DyckStep.U ++ [DyckStep.D]
        = DyckStep.U :: DyckStep.U :: DyckStep.U ::
            (List.replicate k DyckStep.U ++ [DyckStep.D]) := rfl
    rw [e, p384_occ_UUUU, ← e2, ih]

/-- The statistic on binary trees: `p384_G k T` is the number of occurrences of `UUUD` in
`U^k w D`, where `w` is the Dyck word of `T`. -/
def p384_G : ℕ → BinaryTree Unit → ℕ
  | k, BinaryTree.nil => if 3 ≤ k then 1 else 0
  | k, BinaryTree.node _ l r => p384_G (k + 1) l + p384_G 0 r

theorem p384_G_nil (k : ℕ) : p384_G k BinaryTree.nil = if 3 ≤ k then 1 else 0 := rfl

theorem p384_G_node (k : ℕ) (v : Unit) (l r : BinaryTree Unit) :
    p384_G k (BinaryTree.node v l r) = p384_G (k + 1) l + p384_G 0 r := rfl

theorem p384_occ_replicate_nil (k : ℕ) :
    OMA.S_oeis_a108863.occ (List.replicate k DyckStep.U ++ [DyckStep.D])
      = p384_G k BinaryTree.nil := by
  rw [p384_G_nil]
  by_cases h : 3 ≤ k
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    rw [if_pos h, p384_occ_replicate]
  · rw [if_neg h]
    have h3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases h3 with rfl | rfl | rfl <;> decide

theorem p384_toList_node (v : Unit) (l r : BinaryTree Unit) :
    (DyckWord.ofTree (BinaryTree.node v l r)).toList
      = DyckStep.U :: ((DyckWord.ofTree l).toList ++ DyckStep.D :: (DyckWord.ofTree r).toList) := by
  have h : (DyckWord.ofTree (BinaryTree.node v l r)).toList
      = [DyckStep.U] ++ (DyckWord.ofTree l).toList ++ [DyckStep.D]
          ++ (DyckWord.ofTree r).toList := rfl
  rw [h]
  simp only [List.cons_append, List.append_assoc, List.nil_append]

theorem p384_occ_G (T : BinaryTree Unit) :
    (∀ k : ℕ, OMA.S_oeis_a108863.occ
        (List.replicate k DyckStep.U ++ (DyckWord.ofTree T).toList ++ [DyckStep.D])
        = p384_G k T)
    ∧ OMA.S_oeis_a108863.occ (DyckWord.ofTree T).toList = p384_G 0 T := by
  induction T with
  | nil =>
    have h : (DyckWord.ofTree BinaryTree.nil).toList = [] := rfl
    refine ⟨fun k => ?_, ?_⟩
    · rw [h, List.append_nil]
      exact p384_occ_replicate_nil k
    · rw [h, p384_G_nil, if_neg (show ¬ 3 ≤ 0 by norm_num)]
      exact p384_occ_nil
  | node v l r ihl ihr =>
    refine ⟨fun k => ?_, ?_⟩
    · have e : List.replicate k DyckStep.U ++ (DyckWord.ofTree (BinaryTree.node v l r)).toList
            ++ [DyckStep.D]
          = (List.replicate (k + 1) DyckStep.U ++ (DyckWord.ofTree l).toList)
            ++ DyckStep.D :: ((DyckWord.ofTree r).toList ++ [DyckStep.D]) := by
        rw [p384_toList_node, List.replicate_succ']
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have h0 := ihr.1 0
      rw [List.replicate_zero, List.nil_append] at h0
      rw [e, p384_occ_append_D, ihl.1 (k + 1), h0, p384_G_node]
    · have e : (DyckWord.ofTree (BinaryTree.node v l r)).toList
          = (List.replicate (0 + 1) DyckStep.U ++ (DyckWord.ofTree l).toList)
            ++ DyckStep.D :: (DyckWord.ofTree r).toList := by
        rw [p384_toList_node]
        rfl
      rw [e, p384_occ_append_D, ihl.1 (0 + 1), ihr.2, p384_G_node]

theorem p384_G_cap (T : BinaryTree Unit) : ∀ k : ℕ, 3 ≤ k → p384_G k T = p384_G 3 T := by
  induction T with
  | nil =>
    intro k hk
    rw [p384_G_nil, p384_G_nil, if_pos hk, if_pos (le_refl 3)]
  | node v l r ihl ihr =>
    intro k hk
    rw [p384_G_node, p384_G_node, ihl (k + 1) (by omega), ihl (3 + 1) (by omega)]

/-! ### Module B: counting trees by the statistic; the series equations -/

/-- Number of trees with `n` nodes on which the statistic `p384_G k` takes the value `j`. -/
def p384_cnt (k j n : ℕ) : ℤ :=
  ∑ T ∈ BinaryTree.treesOfNumNodesEq n, if p384_G k T = j then 1 else 0

noncomputable def p384_P (k j : ℕ) : PowerSeries ℤ := PowerSeries.mk (p384_cnt k j)

/-- A sum over the trees with `n + 1` nodes, split at the root. -/
theorem p384_sum_succ (f : BinaryTree Unit → ℤ) (n : ℕ) :
    ∑ T ∈ BinaryTree.treesOfNumNodesEq (n + 1), f T
      = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          ∑ l ∈ BinaryTree.treesOfNumNodesEq ij.1,
            ∑ r ∈ BinaryTree.treesOfNumNodesEq ij.2, f (BinaryTree.node () l r) := by
  rw [BinaryTree.treesOfNumNodesEq_succ, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl (fun ij _ => ?_)
    rw [Finset.sum_map, Finset.sum_product]
    rfl
  · intro x _ y _ hxy
    refine Finset.disjoint_left.mpr (fun T hT hT' => hxy ?_)
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hT
    obtain ⟨q, hq, hqp⟩ := Finset.mem_map.mp hT'
    rw [Finset.mem_product] at hp hq
    have h1 := BinaryTree.mem_treesOfNumNodesEq.mp hp.1
    have h2 := BinaryTree.mem_treesOfNumNodesEq.mp hp.2
    have h3 := BinaryTree.mem_treesOfNumNodesEq.mp hq.1
    have h4 := BinaryTree.mem_treesOfNumNodesEq.mp hq.2
    have h5 : BinaryTree.node () q.1 q.2 = BinaryTree.node () p.1 p.2 := hqp
    obtain ⟨-, h6, h7⟩ := BinaryTree.node.inj h5
    exact Prod.ext (by rw [← h1, ← h3, h6]) (by rw [← h2, ← h4, h7])

theorem p384_ind0 (x y : ℕ) : (if x + y = 0 then (1 : ℤ) else 0)
    = (if x = 0 then 1 else 0) * (if y = 0 then 1 else 0) := by
  split_ifs <;> omega

theorem p384_ind1 (x y : ℕ) : (if x + y = 1 then (1 : ℤ) else 0)
    = (if x = 1 then 1 else 0) * (if y = 0 then 1 else 0)
      + (if x = 0 then 1 else 0) * (if y = 1 then 1 else 0) := by
  split_ifs <;> omega

theorem p384_cnt_zero (k j : ℕ) :
    p384_cnt k j 0 = if (if 3 ≤ k then 1 else 0) = j then 1 else 0 := by
  unfold p384_cnt
  rw [BinaryTree.treesOfNumNodesEq_zero, Finset.sum_singleton, p384_G_nil]

theorem p384_cnt_succ0 (k n : ℕ) :
    p384_cnt k 0 (n + 1) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      p384_cnt (k + 1) 0 ij.1 * p384_cnt 0 0 ij.2 := by
  unfold p384_cnt
  rw [p384_sum_succ]
  refine Finset.sum_congr rfl (fun ij _ => ?_)
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun r _ => ?_))
  rw [p384_G_node, p384_ind0]

theorem p384_cnt_succ1 (k n : ℕ) :
    p384_cnt k 1 (n + 1) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      (p384_cnt (k + 1) 1 ij.1 * p384_cnt 0 0 ij.2
        + p384_cnt (k + 1) 0 ij.1 * p384_cnt 0 1 ij.2) := by
  unfold p384_cnt
  rw [p384_sum_succ]
  refine Finset.sum_congr rfl (fun ij _ => ?_)
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [p384_G_node, p384_ind1]

theorem p384_P_zero (k k' : ℕ) (c : ℤ) (hk : k' = k + 1)
    (hc : c = if 3 ≤ k then 0 else 1) :
    p384_P k 0 = PowerSeries.C c + PowerSeries.X * (p384_P k' 0 * p384_P 0 0) := by
  subst hk
  ext n
  rcases n with _ | n
  · rw [map_add, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_C, add_zero, p384_P,
      PowerSeries.coeff_mk, p384_cnt_zero, hc]
    by_cases h : 3 ≤ k <;> simp only [h, ↓reduceIte, one_ne_zero]
  · rw [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_C, zero_add,
      PowerSeries.coeff_mul]
    simp only [p384_P, PowerSeries.coeff_mk]
    exact p384_cnt_succ0 k n

theorem p384_P_one (k k' : ℕ) (c : ℤ) (hk : k' = k + 1)
    (hc : c = if 3 ≤ k then 1 else 0) :
    p384_P k 1 = PowerSeries.C c
      + PowerSeries.X * (p384_P k' 1 * p384_P 0 0 + p384_P k' 0 * p384_P 0 1) := by
  subst hk
  ext n
  rcases n with _ | n
  · rw [map_add, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_C, add_zero, p384_P,
      PowerSeries.coeff_mk, p384_cnt_zero, hc]
    by_cases h : 3 ≤ k <;> simp only [h, ↓reduceIte, zero_ne_one]
  · rw [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_C, zero_add, map_add,
      PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_add_distrib]
    simp only [p384_P, PowerSeries.coeff_mk]
    exact p384_cnt_succ1 k n

theorem p384_P_cap (j : ℕ) : p384_P 4 j = p384_P 3 j := by
  unfold p384_P
  congr 1
  funext n
  unfold p384_cnt
  exact Finset.sum_congr rfl (fun T _ => by rw [p384_G_cap T 4 (by norm_num)])

/-- Bridge: the combinatorial definition of `a` counts the trees with statistic `1`. -/
theorem p384_a_eq (n : ℕ) : OMA.S_oeis_a108863.a n = p384_cnt 0 1 n := by
  unfold OMA.S_oeis_a108863.a p384_cnt
  rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum,
    ← Finset.sum_coe_sort (BinaryTree.treesOfNumNodesEq n)]
  refine Fintype.sum_equiv (DyckWord.equivTreesOfNumNodesEq n) _ _ (fun p => ?_)
  have h1 : DyckWord.ofTree ((DyckWord.equivTreesOfNumNodesEq n p : BinaryTree Unit)) = p.1 :=
    DyckWord.ofTree_toTree p.1
  rw [← (p384_occ_G _).2, h1, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-! ### Module C: algebra of the generating functions -/

theorem p384_short_succ (n : ℕ) : OMA.S_oeis_a108863.short (n + 1)
    = OMA.S_oeis_a108863.short n
      + ∑ i : Fin n, OMA.S_oeis_a108863.short i.val * OMA.S_oeis_a108863.short (n - 1 - i.val) := by
  rw [OMA.S_oeis_a108863.short]

theorem p384_short_zero : OMA.S_oeis_a108863.short 0 = 1 := by
  rw [OMA.S_oeis_a108863.short]

/-- The Motzkin equation for the series of `short`. -/
theorem p384_M_eq : OMA.S_oeis_a108863.M = 1 + PowerSeries.X * OMA.S_oeis_a108863.M
    + PowerSeries.X ^ 2 * (OMA.S_oeis_a108863.M * OMA.S_oeis_a108863.M) := by
  ext n
  rw [map_add, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  rcases n with _ | n
  · rw [PowerSeries.coeff_zero_X_mul, if_pos rfl, if_neg (show ¬ 2 ≤ 0 by norm_num),
      OMA.S_oeis_a108863.M, PowerSeries.coeff_mk, p384_short_zero]
    norm_num
  · rw [PowerSeries.coeff_succ_X_mul, if_neg (Nat.succ_ne_zero n), zero_add]
    rcases n with _ | m
    · rw [if_neg (show ¬ 2 ≤ 0 + 1 by norm_num), add_zero]
      simp only [OMA.S_oeis_a108863.M, PowerSeries.coeff_mk]
      rw [p384_short_succ]
      simp only [Finset.univ_eq_empty, zero_tsub, Finset.sum_empty, add_zero]
    · have e : m + 1 + 1 - 2 = m := by omega
      rw [if_pos (show 2 ≤ m + 1 + 1 by omega), e, PowerSeries.coeff_mul]
      simp only [OMA.S_oeis_a108863.M, PowerSeries.coeff_mk]
      rw [p384_short_succ (m + 1),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => OMA.S_oeis_a108863.short i * OMA.S_oeis_a108863.short j) m,
        Finset.sum_range]
      simp only [Nat.add_sub_cancel]

theorem p384_P30 : p384_P 3 0 = 0 := by
  have h := p384_P_zero 3 4 0 rfl (by norm_num)
  rw [p384_P_cap, map_zero, zero_add] at h
  have h2 : p384_P 3 0 * (1 - PowerSeries.X * p384_P 0 0) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact h3
  · exfalso
    have h4 := congrArg PowerSeries.constantCoeff h3
    simp only [map_sub, PowerSeries.constantCoeff_one, map_mul, PowerSeries.constantCoeff_X,
      zero_mul, sub_zero, PowerSeries.constantCoeff_zero, one_ne_zero] at h4

theorem p384_P20 : p384_P 2 0 = 1 := by
  have h := p384_P_zero 2 3 1 rfl (by norm_num)
  rw [p384_P30, zero_mul, mul_zero, add_zero, map_one] at h
  exact h

theorem p384_P10 : p384_P 1 0 = 1 + PowerSeries.X * p384_P 0 0 := by
  have h := p384_P_zero 1 2 1 rfl (by norm_num)
  rw [p384_P20, one_mul, map_one] at h
  exact h

theorem p384_P00 : p384_P 0 0 = OMA.S_oeis_a108863.M := by
  have h := p384_P_zero 0 1 1 rfl (by norm_num)
  rw [p384_P10, map_one] at h
  have hM := p384_M_eq
  have h2 : (p384_P 0 0 - OMA.S_oeis_a108863.M)
      * (1 - PowerSeries.X - PowerSeries.X ^ 2 * (p384_P 0 0 + OMA.S_oeis_a108863.M)) = 0 := by
    linear_combination h - hM
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact sub_eq_zero.mp h3
  · exfalso
    have h4 := congrArg PowerSeries.constantCoeff h3
    simp only [map_sub, PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X, sub_zero,
      map_mul, map_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, map_add, zero_mul,
      PowerSeries.constantCoeff_zero, one_ne_zero] at h4

theorem p384_alg {R : Type*} [CommRing R] (X M W a1 a2 a3 : R)
    (hM : M = 1 + X * M + X ^ 2 * (M * M))
    (h5 : W = X * (a1 * M + (1 + X * M) * W))
    (h6 : a1 = X * (a2 * M + 1 * W))
    (h7 : a2 = X * (a3 * M + 0 * W))
    (h8 : a3 = 1 + X * (a3 * M + 0 * W)) :
    W * (1 - M * X) ^ 2 * (1 + M * X) = (M * X) ^ 3 * (1 + M * X + (M * X) ^ 2) := by
  linear_combination (M * (1 - M * X)) * h5 + (M * (1 - M * X) * (M * X)) * h6
    + (M * (1 - M * X) * (M * X) ^ 2) * h7 + (M * (M * X) ^ 3) * h8
    + ((M * X) ^ 3 - W * (1 - M * X)) * hM

theorem p384_A_eq : OMA.S_oeis_a108863.A = p384_P 0 1 := by
  unfold OMA.S_oeis_a108863.A p384_P
  congr 1
  funext n
  exact p384_a_eq n

end OeisA108863Corrected

open OMA.S_oeis_a108863 OeisA108863Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a108863.main := by
  have h5 := p384_P_one 0 1 0 rfl (by norm_num)
  have h6 := p384_P_one 1 2 0 rfl (by norm_num)
  have h7 := p384_P_one 2 3 0 rfl (by norm_num)
  have h8 := p384_P_one 3 4 1 rfl (by norm_num)
  rw [p384_P_cap, p384_P_cap, p384_P30, p384_P00, map_one] at h8
  rw [p384_P30, p384_P00, map_zero, zero_add] at h7
  rw [p384_P20, p384_P00, map_zero, zero_add] at h6
  rw [p384_P10, p384_P00, map_zero, zero_add] at h5
  rw [p384_A_eq]
  unfold OMA.S_oeis_a108863.t
  exact p384_alg PowerSeries.X OMA.S_oeis_a108863.M (p384_P 0 1) (p384_P 1 1) (p384_P 2 1)
    (p384_P 3 1) p384_M_eq h5 h6 h7 h8
