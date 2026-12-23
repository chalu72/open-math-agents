import OMAStatements.S_mo_220321

import Mathlib

/-!
# MathOverflow 220321 with a nonempty family: the statement is still false

Take c = 1/4. Given M, let Y be a set of 2M+2 points and let the coordinates be all subsets x of Y with |x| ≥ M+1. For y in Y
the block H_y is the set of coordinates x containing y, and S is the family of all 0/1 vectors supported inside some block.
Each coordinate lies in at least half of the blocks, so by averaging every nonempty A has a block with |A ∩ H_y| ≥ |A|/2, and
|P_A(S)| ≥ 2^(|A|/2) > 2^(|A|/4). A shattered part realises the all-ones pattern, so it lies inside a single block. If M
shattered parts in blocks y_1, …, y_M covered all coordinates, the coordinate Y minus {y_1, …, y_M}, which has at least M+2
points, would lie in none of them.
-/

namespace Mo220321Corrected
open OMA.S_mo_220321

/-- The family of all indicator vectors supported in one of the blocks `{j | y ∈ f j}`. -/
def mo220321Fam {n q : ℕ} (f : Fin n → Finset (Fin q)) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun s => ∃ y : Fin q, ∀ j, s j = true → y ∈ f j)

/-- A block meeting `A` in `k` coordinates gives at least `2 ^ k` projections. -/
theorem mo220321_card_ge {n q : ℕ} (f : Fin n → Finset (Fin q)) (A : Finset (Fin n)) (y : Fin q) :
    2 ^ (A.filter (fun j => y ∈ f j)).card ≤ (proj (mo220321Fam f) A).card := by
  classical
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun t => fun j : A => decide (j.1 ∈ t)) ?_ ?_
  · intro t ht
    have ht' : t ⊆ A.filter (fun j => y ∈ f j) := Finset.mem_powerset.mp (Finset.mem_coe.mp ht)
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨fun j => decide (j ∈ t), ?_, rfl⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, fun j hj => ?_⟩
    exact (Finset.mem_filter.mp (ht' (of_decide_eq_true hj))).2
  · intro t ht u hu htu
    have ht' : t ⊆ A.filter (fun j => y ∈ f j) := Finset.mem_powerset.mp (Finset.mem_coe.mp ht)
    have hu' : u ⊆ A.filter (fun j => y ∈ f j) := Finset.mem_powerset.mp (Finset.mem_coe.mp hu)
    ext j
    constructor
    · intro hj
      have h := congrFun htu ⟨j, (Finset.mem_filter.mp (ht' hj)).1⟩
      exact of_decide_eq_true (h.symm.trans (decide_eq_true hj))
    · intro hj
      have h := congrFun htu ⟨j, (Finset.mem_filter.mp (hu' hj)).1⟩
      exact of_decide_eq_true (h.trans (decide_eq_true hj))

/-- Averaging: if each coordinate lies in at least half of the blocks, some block contains at
least half of `A`. -/
theorem mo220321_avg {n m : ℕ} (f : Fin n → Finset (Fin (2 * m + 2)))
    (hf : ∀ j, m + 1 ≤ (f j).card) (A : Finset (Fin n)) :
    ∃ y, A.card ≤ 2 * (A.filter (fun j => y ∈ f j)).card := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : ∑ y : Fin (2 * m + 2), (A.filter (fun j => y ∈ f j)).card = ∑ j ∈ A, (f j).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.card_filter, Finset.filter_univ_mem]
  have h2 : A.card * (m + 1) ≤ ∑ j ∈ A, (f j).card := by
    have h := Finset.card_nsmul_le_sum A (fun j => (f j).card) (m + 1) (fun j _ => hf j)
    rwa [smul_eq_mul] at h
  have h3 : ∑ y : Fin (2 * m + 2), 2 * (A.filter (fun j => y ∈ f j)).card
      < ∑ _y : Fin (2 * m + 2), A.card :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ _⟩ (fun y _ => hcon y)
  rw [← Finset.mul_sum, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h3
  nlinarith

/-- A shattered set of coordinates lies in a single block. -/
theorem mo220321_shattered {n q : ℕ} (f : Fin n → Finset (Fin q)) (B : Finset (Fin n))
    (hB : (proj (mo220321Fam f) B).card = 2 ^ B.card) : ∃ y, ∀ j ∈ B, y ∈ f j := by
  classical
  have hu : proj (mo220321Fam f) B = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hB, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hm : (fun _ : B => true) ∈ proj (mo220321Fam f) B := by
    rw [hu]; exact Finset.mem_univ _
  obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp hm
  obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hs).2
  exact ⟨y, fun j hj => hy j (congrFun hst ⟨j, hj⟩)⟩

end Mo220321Corrected

open OMA.S_mo_220321 Mo220321Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_220321.main) := by
  classical
  intro h
  obtain ⟨M, hM⟩ := h (1 / 4) (by norm_num)
  let X := {x : Finset (Fin (2 * M + 2)) // M + 1 ≤ x.card}
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let f : Fin (Fintype.card X) → Finset (Fin (2 * M + 2)) := fun j => (e.symm j).1
  have hf : ∀ j, M + 1 ≤ (f j).card := fun j => (e.symm j).2
  obtain ⟨g, hg⟩ := hM (Fintype.card X) (mo220321Fam f)
    ⟨fun _ => false, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, 0, fun _ hj => absurd hj Bool.false_ne_true⟩⟩ (by
    intro A hA
    obtain ⟨y, hy⟩ := mo220321_avg f hf A
    have hpos : 0 < A.card := Finset.card_pos.mpr hA
    have hk := mo220321_card_ge f A y
    generalize (A.filter (fun j => y ∈ f j)).card = k at hy hk
    have hy' : (A.card : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hy
    have hpos' : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hpos
    have hlt : (2 : ℝ) ^ (1 / 4 * (A.card : ℝ)) < (2 : ℝ) ^ (k : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_natCast] at hlt
    exact lt_of_lt_of_le hlt (by exact_mod_cast hk))
  choose y hy using fun i => mo220321_shattered f _ (hg i)
  have hcard : M + 1 ≤ ((Finset.univ.image y)ᶜ).card := by
    have h1 : (Finset.univ.image y).card ≤ M := by
      have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin M))) (f := y)
      rwa [Finset.card_univ, Fintype.card_fin] at h2
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  let x : X := ⟨(Finset.univ.image y)ᶜ, hcard⟩
  have hx := hy (g (e x)) (e x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  have hfx : f (e x) = (Finset.univ.image y)ᶜ := congrArg Subtype.val (e.symm_apply_apply x)
  rw [hfx] at hx
  exact Finset.mem_compl.mp hx (Finset.mem_image_of_mem y (Finset.mem_univ _))
