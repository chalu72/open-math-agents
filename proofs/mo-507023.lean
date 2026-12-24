import OMAStatements.S_mo_507023

import Mathlib

/-!
# MathOverflow 507023 for independent uniform targets: the expected score stays below 1 − 1/(2q²)

Take b = 1 − 1/(2q²), C = 4, ρ = 1/2, M = 2. For n ≤ 1 the right-hand side is at least 1 and the score is at most 1.
Let n, m ≥ 2, let U be the set of contexts u with u 0 = 0 and u 1 = 1, and s(u) the context after the first emission
from u along its target word. Then s(u) starts with the letter 1, so s(u) ∉ U, and s is injective on U. The success
probability from u is at most the kernel entry at s(u) for the second target letter of u, and the success probability
from s(u) is at most the kernel entry at s(u) for the first target letter of s(u). If these two letters differ (a
conflict at u), the two probabilities sum to at most 1. Hence for every kernel the sum of the success probabilities is
at most q^m − #conflicts. Under the uniform law on assignments a conflict at u has probability at least 1/2 (changing
the first target letter of s(u) maps assignments without a conflict injectively to assignments with one), and
q^m ≤ q²·|U|, which gives the bound.
-/

namespace Mo507023Corrected
open OMA.S_mo_507023
open scoped BigOperators

-- Every entry of a kernel row is at most one.
theorem p255_prob_le_one {q m : ℕ} (P : Kernel q m) (x : Word q m) (a : Fin q) :
    P.prob x a ≤ 1 :=
  calc P.prob x a ≤ ∑ b, P.prob x b :=
        Finset.single_le_sum (fun b _ => P.nonneg x b) (Finset.mem_univ a)
    _ = 1 := P.row_sum x

-- Two different entries of one kernel row sum to at most one.
theorem p255_prob_add_le {q m : ℕ} (P : Kernel q m) (x : Word q m) (a b : Fin q) (hab : a ≠ b) :
    P.prob x a + P.prob x b ≤ 1 :=
  calc P.prob x a + P.prob x b = ∑ c ∈ ({a, b} : Finset (Fin q)), P.prob x c :=
        (Finset.sum_pair hab).symm
    _ ≤ ∑ c, P.prob x c :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun c _ _ => P.nonneg x c)
    _ = 1 := P.row_sum x

-- A product of numbers from [0, 1] is at most any one of its factors.
theorem p255_prod_le_factor {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (i : ι) : ∏ j, f j ≤ f i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
  exact mul_le_of_le_one_right (h0 i) (Finset.prod_le_one (fun j _ => h0 j) (fun j _ => h1 j))

theorem p255_pathProb_le_one {q m n : ℕ} (P : Kernel q m) (x : Word q m) (y : Word q n) :
    pathProb P x y ≤ 1 :=
  Finset.prod_le_one (fun _ _ => P.nonneg _ _) (fun _ _ => p255_prob_le_one P _ _)

theorem p255_pathProb_le {q m n : ℕ} (P : Kernel q m) (x : Word q m) (y : Word q n) (i : Fin n) :
    pathProb P x y ≤ P.prob (context x y i) (y i) :=
  p255_prod_le_factor (fun j : Fin n => P.prob (context x y j) (y j))
    (fun _ => P.nonneg _ _) (fun _ => p255_prob_le_one P _ _) i

-- The first factor: the kernel row of the starting context.
theorem p255_pathProb_le_first {q m n : ℕ} (P : Kernel q m) (x : Word q m) (y : Word q n)
    (h0 : 0 < n) : pathProb P x y ≤ P.prob x (y ⟨0, h0⟩) :=
  p255_pathProb_le P x y ⟨0, h0⟩

theorem p255_context_one {q m n : ℕ} (x : Word q m) (y : Word q n) (h0 : 0 < n) :
    context x y (0 + 1) = shift x (y ⟨0, h0⟩) := by
  rw [context, dif_pos h0, context]

-- The second factor: the kernel row of the context after the first emission.
theorem p255_pathProb_le_second {q m n : ℕ} (P : Kernel q m) (x : Word q m) (y : Word q n)
    (h1 : 1 < n) :
    pathProb P x y ≤ P.prob (shift x (y ⟨0, Nat.zero_lt_of_lt h1⟩)) (y ⟨1, h1⟩) := by
  have h := p255_pathProb_le P x y ⟨1, h1⟩
  rw [← p255_context_one x y (Nat.zero_lt_of_lt h1)]
  exact h

-- The contexts that start with the letters 0, 1.
def p255_U (q m : ℕ) (hq : 1 < q) (hm : 1 < m) : Finset (Word q m) :=
  Finset.univ.filter (fun u : Word q m =>
    u ⟨0, Nat.zero_lt_of_lt hm⟩ = ⟨0, Nat.zero_lt_of_lt hq⟩ ∧ u ⟨1, hm⟩ = ⟨1, hq⟩)

-- The context reached from u after the first emission of the target word of u.
def p255_s {q m n : ℕ} (hn : 1 < n) (Y : Targets q m n) (u : Word q m) : Word q m :=
  shift u (Y u ⟨0, Nat.zero_lt_of_lt hn⟩)

-- Indicator of a conflict at u: the second target letter of u differs from the first target
-- letter of the context reached from u.
noncomputable def p255_ind {q m n : ℕ} (hn : 1 < n) (Y : Targets q m n) (u : Word q m) : ℝ :=
  if Y u ⟨1, hn⟩ ≠ Y (p255_s hn Y u) ⟨0, Nat.zero_lt_of_lt hn⟩ then 1 else 0

theorem p255_shift_first {q m : ℕ} (hm : 1 < m) (u : Word q m) (a : Fin q) :
    shift u a ⟨0, Nat.zero_lt_of_lt hm⟩ = u ⟨1, hm⟩ := by
  have h : (⟨0, Nat.zero_lt_of_lt hm⟩ : Fin m).val + 1 < m := by
    show 0 + 1 < m
    omega
  show (if h : (⟨0, Nat.zero_lt_of_lt hm⟩ : Fin m).val + 1 < m
    then u ⟨(⟨0, Nat.zero_lt_of_lt hm⟩ : Fin m).val + 1, h⟩ else a) = u ⟨1, hm⟩
  rw [dif_pos h]

theorem p255_shift_not_mem {q m : ℕ} (hq : 1 < q) (hm : 1 < m) (u : Word q m)
    (hu : u ∈ p255_U q m hq hm) (a : Fin q) : shift u a ∉ p255_U q m hq hm := by
  intro h
  have h1 := (Finset.mem_filter.mp hu).2.2
  have h2 := (Finset.mem_filter.mp h).2.1
  rw [p255_shift_first hm, h1] at h2
  exact absurd (congrArg Fin.val h2) Nat.one_ne_zero

theorem p255_shift_inj {q m : ℕ} (hq : 1 < q) (hm : 1 < m) (u u' : Word q m)
    (hu : u ∈ p255_U q m hq hm) (hu' : u' ∈ p255_U q m hq hm) (a a' : Fin q)
    (h : shift u a = shift u' a') : u = u' := by
  funext i
  rcases Nat.eq_zero_or_pos i.val with h0 | h0
  · have hi : i = ⟨0, Nat.zero_lt_of_lt hm⟩ := Fin.ext h0
    rw [hi, (Finset.mem_filter.mp hu).2.1, (Finset.mem_filter.mp hu').2.1]
  · have hk : (i.val - 1) + 1 < m := by have := i.isLt; omega
    have hk' : i.val - 1 < m := by omega
    have h2 : shift u a ⟨i.val - 1, hk'⟩ = shift u' a' ⟨i.val - 1, hk'⟩ := by rw [h]
    have e : ∀ (v : Word q m) (b : Fin q), shift v b ⟨i.val - 1, hk'⟩ = v i := by
      intro v b
      show (if h : (⟨i.val - 1, hk'⟩ : Fin m).val + 1 < m
        then v ⟨(⟨i.val - 1, hk'⟩ : Fin m).val + 1, h⟩ else b) = v i
      rw [dif_pos hk]
      exact congrArg v (Fin.ext (by show i.val - 1 + 1 = i.val; omega))
    rw [e, e] at h2
    exact h2

-- A conflict at u costs one unit in the pair (u, context reached from u).
theorem p255_pair {q m n : ℕ} (hn : 1 < n) (P : Kernel q m) (Y : Targets q m n) (u : Word q m) :
    p255_ind hn Y u ≤ (1 - pathProb P u (Y u))
      + (1 - pathProb P (p255_s hn Y u) (Y (p255_s hn Y u))) := by
  have a1 := p255_pathProb_le_one P u (Y u)
  have a2 := p255_pathProb_le_one P (p255_s hn Y u) (Y (p255_s hn Y u))
  unfold p255_ind
  split_ifs with hc
  · have h1 : pathProb P u (Y u) ≤ P.prob (p255_s hn Y u) (Y u ⟨1, hn⟩) :=
      p255_pathProb_le_second P u (Y u) hn
    have h2 : pathProb P (p255_s hn Y u) (Y (p255_s hn Y u))
        ≤ P.prob (p255_s hn Y u) (Y (p255_s hn Y u) ⟨0, Nat.zero_lt_of_lt hn⟩) :=
      p255_pathProb_le_first P (p255_s hn Y u) (Y (p255_s hn Y u)) (Nat.zero_lt_of_lt hn)
    have h3 := p255_prob_add_le P (p255_s hn Y u) _ _ hc
    linarith
  · linarith

-- For every kernel: the number of conflicts is at most the total deficit of the path probabilities.
theorem p255_sum_bound {q m n : ℕ} (hq : 1 < q) (hm : 1 < m) (hn : 1 < n) (P : Kernel q m)
    (Y : Targets q m n) :
    ∑ u ∈ p255_U q m hq hm, p255_ind hn Y u ≤ ∑ x : Word q m, (1 - pathProb P x (Y x)) := by
  have hg0 : ∀ x : Word q m, 0 ≤ 1 - pathProb P x (Y x) :=
    fun x => sub_nonneg.mpr (p255_pathProb_le_one P x (Y x))
  have hinj : Set.InjOn (p255_s hn Y) (p255_U q m hq hm : Set (Word q m)) := by
    intro u hu u' hu' h
    exact p255_shift_inj hq hm u u' (Finset.mem_coe.mp hu) (Finset.mem_coe.mp hu') _ _ h
  have hdisj : Disjoint (p255_U q m hq hm) ((p255_U q m hq hm).image (p255_s hn Y)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx'
    exact p255_shift_not_mem hq hm u hu _ hx
  calc ∑ u ∈ p255_U q m hq hm, p255_ind hn Y u
      ≤ ∑ u ∈ p255_U q m hq hm, ((1 - pathProb P u (Y u))
          + (1 - pathProb P (p255_s hn Y u) (Y (p255_s hn Y u)))) :=
        Finset.sum_le_sum (fun u _ => p255_pair hn P Y u)
    _ = ∑ u ∈ p255_U q m hq hm, (1 - pathProb P u (Y u))
          + ∑ x ∈ (p255_U q m hq hm).image (p255_s hn Y), (1 - pathProb P x (Y x)) := by
        rw [Finset.sum_add_distrib, Finset.sum_image hinj]
    _ = ∑ x ∈ p255_U q m hq hm ∪ (p255_U q m hq hm).image (p255_s hn Y),
          (1 - pathProb P x (Y x)) := (Finset.sum_union hdisj).symm
    _ ≤ ∑ x : Word q m, (1 - pathProb P x (Y x)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hg0 x)

theorem p255_card_pos {q m : ℕ} (hq : 0 < q) : (0 : ℝ) < (Fintype.card (Word q m) : ℝ) := by
  have : Nonempty (Word q m) := ⟨fun _ => ⟨0, hq⟩⟩
  exact Nat.cast_pos.mpr Fintype.card_pos

theorem p255_kernel_nonempty {q m : ℕ} (hq : 0 < q) : Nonempty (Kernel q m) :=
  ⟨{ prob := fun _ b => if b = ⟨0, hq⟩ then 1 else 0
     nonneg := fun _ b => by split_ifs <;> norm_num
     row_sum := fun _ => by rw [Finset.sum_ite_eq' Finset.univ (⟨0, hq⟩ : Fin q) (fun _ => (1 : ℝ))]
                            exact if_pos (Finset.mem_univ _) }⟩

theorem p255_kernelScore_le {q m n : ℕ} (hq : 1 < q) (hm : 1 < m) (hn : 1 < n) (P : Kernel q m)
    (Y : Targets q m n) :
    kernelScore P Y ≤
      1 - (∑ u ∈ p255_U q m hq hm, p255_ind hn Y u) / (Fintype.card (Word q m) : ℝ) := by
  have hQ := p255_card_pos (m := m) (Nat.zero_lt_of_lt hq)
  have h := p255_sum_bound hq hm hn P Y
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  unfold kernelScore
  rw [le_sub_iff_add_le, ← add_div, div_le_one hQ]
  linarith

theorem p255_optimalScore_le {q m n : ℕ} (hq : 1 < q) (hm : 1 < m) (hn : 1 < n)
    (Y : Targets q m n) :
    optimalScore Y ≤
      1 - (∑ u ∈ p255_U q m hq hm, p255_ind hn Y u) / (Fintype.card (Word q m) : ℝ) := by
  have := p255_kernel_nonempty (m := m) (Nat.zero_lt_of_lt hq)
  exact ciSup_le (fun P => p255_kernelScore_le hq hm hn P Y)

theorem p255_kernelScore_le_one {q m n : ℕ} (P : Kernel q m) (Y : Targets q m n) :
    kernelScore P Y ≤ 1 := by
  unfold kernelScore
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  calc ∑ x, pathProb P x (Y x) ≤ ∑ _x : Word q m, (1 : ℝ) :=
        Finset.sum_le_sum (fun x _ => p255_pathProb_le_one P x (Y x))
    _ = (Fintype.card (Word q m) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

theorem p255_optimalScore_le_one {q m n : ℕ} (hq : 0 < q) (Y : Targets q m n) :
    optimalScore Y ≤ 1 := by
  have := p255_kernel_nonempty (m := m) hq
  exact ciSup_le (fun P => p255_kernelScore_le_one P Y)

-- The trivial bound, used for n < 2.
theorem p255_expected_le_one {q m n : ℕ} (hq : 0 < q) (law : TargetLaw q m n) :
    expectedScore law ≤ 1 := by
  unfold expectedScore
  calc ∑ Y, law.weight Y * optimalScore Y ≤ ∑ Y, law.weight Y * 1 :=
        Finset.sum_le_sum (fun Y _ =>
          mul_le_mul_of_nonneg_left (p255_optimalScore_le_one hq Y) (law.nonneg Y))
    _ = 1 := by simp only [mul_one]; exact law.total

-- A letter different from the given one.
def p255_t {q : ℕ} (hq : 1 < q) (a : Fin q) : Fin q :=
  if a = ⟨0, Nat.zero_lt_of_lt hq⟩ then ⟨1, hq⟩ else ⟨0, Nat.zero_lt_of_lt hq⟩

theorem p255_t_ne {q : ℕ} (hq : 1 < q) (a : Fin q) : a ≠ p255_t hq a := by
  unfold p255_t
  split_ifs with h
  · rw [h]
    intro h'
    exact absurd (congrArg Fin.val h') Nat.zero_ne_one
  · exact h

-- Change the first target letter of the context reached from u, so that a conflict at u arises.
def p255_phi {q m n : ℕ} (hq : 1 < q) (hn : 1 < n) (u : Word q m) (Y : Targets q m n) :
    Targets q m n :=
  Function.update Y (p255_s hn Y u)
    (Function.update (Y (p255_s hn Y u)) ⟨0, Nat.zero_lt_of_lt hn⟩ (p255_t hq (Y u ⟨1, hn⟩)))

-- Restore agreement at u.
def p255_psi {q m n : ℕ} (hn : 1 < n) (u : Word q m) (Z : Targets q m n) : Targets q m n :=
  Function.update Z (p255_s hn Z u)
    (Function.update (Z (p255_s hn Z u)) ⟨0, Nat.zero_lt_of_lt hn⟩ (Z u ⟨1, hn⟩))

theorem p255_phi_u {q m n : ℕ} (hq : 1 < q) (hm : 1 < m) (hn : 1 < n) (u : Word q m)
    (hu : u ∈ p255_U q m hq hm) (Y : Targets q m n) : p255_phi hq hn u Y u = Y u := by
  have hne : u ≠ p255_s hn Y u := by
    intro h
    have := p255_shift_not_mem hq hm u hu (Y u ⟨0, Nat.zero_lt_of_lt hn⟩)
    exact this (by rw [show shift u (Y u ⟨0, Nat.zero_lt_of_lt hn⟩) = u from h.symm]; exact hu)
  unfold p255_phi
  exact Function.update_of_ne hne _ _

theorem p255_s_phi {q m n : ℕ} (hq : 1 < q) (hm : 1 < m) (hn : 1 < n) (u : Word q m)
    (hu : u ∈ p255_U q m hq hm) (Y : Targets q m n) :
    p255_s hn (p255_phi hq hn u Y) u = p255_s hn Y u := by
  unfold p255_s
  rw [p255_phi_u hq hm hn u hu Y]

theorem p255_phi_conf {q m n : ℕ} (hq : 1 < q) (hm : 1 < m) (hn : 1 < n) (u : Word q m)
    (hu : u ∈ p255_U q m hq hm) (Y : Targets q m n) :
    p255_phi hq hn u Y u ⟨1, hn⟩ ≠
      p255_phi hq hn u Y (p255_s hn (p255_phi hq hn u Y) u) ⟨0, Nat.zero_lt_of_lt hn⟩ := by
  rw [p255_s_phi hq hm hn u hu Y, p255_phi_u hq hm hn u hu Y]
  unfold p255_phi
  rw [Function.update_self, Function.update_self]
  exact p255_t_ne hq _

theorem p255_psi_phi {q m n : ℕ} (hq : 1 < q) (hm : 1 < m) (hn : 1 < n) (u : Word q m)
    (hu : u ∈ p255_U q m hq hm) (Y : Targets q m n)
    (hY : Y u ⟨1, hn⟩ = Y (p255_s hn Y u) ⟨0, Nat.zero_lt_of_lt hn⟩) :
    p255_psi hn u (p255_phi hq hn u Y) = Y := by
  unfold p255_psi
  rw [p255_s_phi hq hm hn u hu Y, p255_phi_u hq hm hn u hu Y]
  unfold p255_phi
  rw [Function.update_self, Function.update_idem, Function.update_idem, hY,
    Function.update_eq_self, Function.update_eq_self]

-- For a fixed u in U at least half of all assignments have a conflict at u.
theorem p255_count {q m n : ℕ} (hq : 1 < q) (hm : 1 < m) (hn : 1 < n) (u : Word q m)
    (hu : u ∈ p255_U q m hq hm) :
    (Finset.univ.filter (fun Y : Targets q m n =>
        ¬ (Y u ⟨1, hn⟩ ≠ Y (p255_s hn Y u) ⟨0, Nat.zero_lt_of_lt hn⟩))).card
      ≤ (Finset.univ.filter (fun Y : Targets q m n =>
        Y u ⟨1, hn⟩ ≠ Y (p255_s hn Y u) ⟨0, Nat.zero_lt_of_lt hn⟩)).card := by
  refine Finset.card_le_card_of_injOn (p255_phi hq hn u) ?_ ?_
  · intro Y _
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, p255_phi_conf hq hm hn u hu Y⟩)
  · intro Y1 h1 Y2 h2 h
    have e1 := p255_psi_phi hq hm hn u hu Y1
      (not_not.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2)
    have e2 := p255_psi_phi hq hm hn u hu Y2
      (not_not.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2)
    rw [← e1, ← e2, h]

-- Under the uniform law on assignments a conflict at u has probability at least 1/2.
theorem p255_half {q m n : ℕ} (hq : 1 < q) (hm : 1 < m) (hn : 1 < n) (law : TargetLaw q m n)
    (hw : ∀ Y : Targets q m n, law.weight Y = (Fintype.card (Targets q m n) : ℝ)⁻¹)
    (u : Word q m) (hu : u ∈ p255_U q m hq hm) :
    1 / 2 ≤ ∑ Y, law.weight Y * p255_ind hn Y u := by
  have hw0 : (0 : ℝ) ≤ (Fintype.card (Targets q m n) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have htot : (Fintype.card (Targets q m n) : ℝ) * (Fintype.card (Targets q m n) : ℝ)⁻¹ = 1 := by
    have h := law.total
    simp only [hw] at h
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    exact h
  have hsum : ∑ Y, law.weight Y * p255_ind hn Y u
      = (Fintype.card (Targets q m n) : ℝ)⁻¹ *
        ((Finset.univ.filter (fun Y : Targets q m n =>
          Y u ⟨1, hn⟩ ≠ Y (p255_s hn Y u) ⟨0, Nat.zero_lt_of_lt hn⟩)).card : ℝ) := by
    simp only [hw]
    rw [← Finset.mul_sum]
    unfold p255_ind
    rw [Finset.sum_boole]
  have hAB := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Targets q m n)))
    (fun Y : Targets q m n => Y u ⟨1, hn⟩ ≠ Y (p255_s hn Y u) ⟨0, Nat.zero_lt_of_lt hn⟩)
  rw [Finset.card_univ] at hAB
  have hle := p255_count hq hm hn u hu
  have hAB' : (((Finset.univ.filter (fun Y : Targets q m n =>
        Y u ⟨1, hn⟩ ≠ Y (p255_s hn Y u) ⟨0, Nat.zero_lt_of_lt hn⟩)).card : ℕ) : ℝ)
      + (((Finset.univ.filter (fun Y : Targets q m n =>
        ¬ (Y u ⟨1, hn⟩ ≠ Y (p255_s hn Y u) ⟨0, Nat.zero_lt_of_lt hn⟩))).card : ℕ) : ℝ)
      = (Fintype.card (Targets q m n) : ℝ) := by exact_mod_cast hAB
  have hle' : (((Finset.univ.filter (fun Y : Targets q m n =>
        ¬ (Y u ⟨1, hn⟩ ≠ Y (p255_s hn Y u) ⟨0, Nat.zero_lt_of_lt hn⟩))).card : ℕ) : ℝ)
      ≤ (((Finset.univ.filter (fun Y : Targets q m n =>
        Y u ⟨1, hn⟩ ≠ Y (p255_s hn Y u) ⟨0, Nat.zero_lt_of_lt hn⟩)).card : ℕ) : ℝ) := by
    exact_mod_cast hle
  rw [hsum]
  have h5 := mul_le_mul_of_nonneg_left hle' hw0
  have h6 : (Fintype.card (Targets q m n) : ℝ)⁻¹ *
      ((((Finset.univ.filter (fun Y : Targets q m n =>
        Y u ⟨1, hn⟩ ≠ Y (p255_s hn Y u) ⟨0, Nat.zero_lt_of_lt hn⟩)).card : ℕ) : ℝ)
      + (((Finset.univ.filter (fun Y : Targets q m n =>
        ¬ (Y u ⟨1, hn⟩ ≠ Y (p255_s hn Y u) ⟨0, Nat.zero_lt_of_lt hn⟩))).card : ℕ) : ℝ)) = 1 := by
    rw [hAB', mul_comm]
    exact htot
  rw [mul_add] at h6
  linarith

-- The expected number of conflicts is at least half of the size of U.
theorem p255_avg {q m n : ℕ} (hq : 1 < q) (hm : 1 < m) (hn : 1 < n) (law : TargetLaw q m n)
    (hw : ∀ Y : Targets q m n, law.weight Y = (Fintype.card (Targets q m n) : ℝ)⁻¹) :
    ((p255_U q m hq hm).card : ℝ) / 2
      ≤ ∑ Y, law.weight Y * ∑ u ∈ p255_U q m hq hm, p255_ind hn Y u := by
  calc ((p255_U q m hq hm).card : ℝ) / 2 = ∑ _u ∈ p255_U q m hq hm, (1 / 2 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ u ∈ p255_U q m hq hm, ∑ Y, law.weight Y * p255_ind hn Y u :=
        Finset.sum_le_sum (fun u hu => p255_half hq hm hn law hw u hu)
    _ = ∑ Y, law.weight Y * ∑ u ∈ p255_U q m hq hm, p255_ind hn Y u := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun Y _ => (Finset.mul_sum _ _ _).symm)

-- U has at least a 1/q^2 share of all contexts.
theorem p255_card {q m : ℕ} (hq : 1 < q) (hm : 1 < m) :
    (Fintype.card (Word q m) : ℝ) ≤ (q : ℝ) ^ 2 * ((p255_U q m hq hm).card : ℝ) := by
  have hne : (⟨0, Nat.zero_lt_of_lt hm⟩ : Fin m) ≠ ⟨1, hm⟩ := by
    intro h
    exact absurd (congrArg Fin.val h) Nat.zero_ne_one
  have hmem : ∀ x : Word q m,
      Function.update (Function.update x ⟨0, Nat.zero_lt_of_lt hm⟩ ⟨0, Nat.zero_lt_of_lt hq⟩)
        ⟨1, hm⟩ ⟨1, hq⟩ ∈ p255_U q m hq hm := by
    intro x
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [Function.update_of_ne hne, Function.update_self]
    · rw [Function.update_self]
  have hinj : Function.Injective (fun x : Word q m =>
      (((x ⟨0, Nat.zero_lt_of_lt hm⟩, x ⟨1, hm⟩),
        (⟨_, hmem x⟩ : {u : Word q m // u ∈ p255_U q m hq hm})) :
        (Fin q × Fin q) × {u : Word q m // u ∈ p255_U q m hq hm})) := by
    intro x x' h
    have h1 : x ⟨0, Nat.zero_lt_of_lt hm⟩ = x' ⟨0, Nat.zero_lt_of_lt hm⟩ :=
      congrArg (fun p => p.1.1) h
    have h2 : x ⟨1, hm⟩ = x' ⟨1, hm⟩ := congrArg (fun p => p.1.2) h
    have h3 : Function.update (Function.update x ⟨0, Nat.zero_lt_of_lt hm⟩
          ⟨0, Nat.zero_lt_of_lt hq⟩) ⟨1, hm⟩ ⟨1, hq⟩
        = Function.update (Function.update x' ⟨0, Nat.zero_lt_of_lt hm⟩
          ⟨0, Nat.zero_lt_of_lt hq⟩) ⟨1, hm⟩ ⟨1, hq⟩ :=
      congrArg (fun p => p.2.1) h
    funext i
    by_cases hi1 : i = ⟨1, hm⟩
    · rw [hi1]; exact h2
    · by_cases hi0 : i = ⟨0, Nat.zero_lt_of_lt hm⟩
      · rw [hi0]; exact h1
      · have h4 := congrFun h3 i
        rw [Function.update_of_ne hi1, Function.update_of_ne hi0, Function.update_of_ne hi1,
          Function.update_of_ne hi0] at h4
        exact h4
  have hc := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hc
  have hc' : ((Fintype.card (Word q m) : ℕ) : ℝ) ≤ ((q * q * (p255_U q m hq hm).card : ℕ) : ℝ) :=
    Nat.cast_le.mpr hc
  rw [Nat.cast_mul, Nat.cast_mul] at hc'
  rw [pow_two]
  exact hc'

-- The bound for n, m >= 2.
theorem p255_main_bound {q m n : ℕ} (hq : 1 < q) (hm : 1 < m) (hn : 1 < n)
    (law : TargetLaw q m n)
    (hw : ∀ Y : Targets q m n, law.weight Y = (Fintype.card (Targets q m n) : ℝ)⁻¹) :
    expectedScore law ≤ 1 - 1 / (2 * (q : ℝ) ^ 2) := by
  have hQ := p255_card_pos (m := m) (Nat.zero_lt_of_lt hq)
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hq)
  have hq2 : (0 : ℝ) < 2 * (q : ℝ) ^ 2 := mul_pos two_pos (pow_pos hq0 2)
  have h1 : expectedScore law ≤ ∑ Y, law.weight Y *
      (1 - (∑ u ∈ p255_U q m hq hm, p255_ind hn Y u) / (Fintype.card (Word q m) : ℝ)) :=
    Finset.sum_le_sum (fun Y _ =>
      mul_le_mul_of_nonneg_left (p255_optimalScore_le hq hm hn Y) (law.nonneg Y))
  have h2 : ∑ Y, law.weight Y *
      (1 - (∑ u ∈ p255_U q m hq hm, p255_ind hn Y u) / (Fintype.card (Word q m) : ℝ))
      = 1 - (∑ Y, law.weight Y * ∑ u ∈ p255_U q m hq hm, p255_ind hn Y u)
          / (Fintype.card (Word q m) : ℝ) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, law.total, ← mul_div_assoc,
      ← Finset.sum_div]
  have h3 := p255_avg hq hm hn law hw
  have h4 := p255_card hq hm
  have h5 : 1 / (2 * (q : ℝ) ^ 2)
      ≤ (((p255_U q m hq hm).card : ℝ) / 2) / (Fintype.card (Word q m) : ℝ) := by
    rw [div_le_div_iff₀ hq2 hQ]
    linarith
  have h6 := div_le_div_of_nonneg_right h3 hQ.le
  linarith

end Mo507023Corrected

open scoped BigOperators in
open OMA.S_mo_507023 Mo507023Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_507023.main := by
  intro q hq
  have hq1 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hq2 : (0 : ℝ) < 2 * (q : ℝ) ^ 2 := mul_pos two_pos (pow_pos hq0 2)
  have hb0 : 1 / (2 * (q : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one hq2]
    nlinarith
  have hb1 : 0 < 1 / (2 * (q : ℝ) ^ 2) := div_pos one_pos hq2
  refine ⟨1 - 1 / (2 * (q : ℝ) ^ 2), 4, 1 / 2, by linarith, by linarith, by norm_num,
    by norm_num, by norm_num, ?_⟩
  intro n ε hε
  refine ⟨2, fun m hm law hw => ?_⟩
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h1 := p255_expected_le_one (Nat.zero_lt_of_lt hq) law
    have h2 : (1 : ℝ) ≤ 4 * (1 / 2) ^ n := by
      interval_cases n <;> norm_num
    linarith
  · have h1 := p255_main_bound hq hm hn law hw
    have h2 : (0 : ℝ) ≤ 4 * (1 / 2) ^ n := by positivity
    linarith
