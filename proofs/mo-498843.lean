import OMAStatements.S_mo_498843

import Mathlib

/-!
# MathOverflow 498843: the cofactor distribution polynomial equals the overlap polynomial

The reduced Laplacian determinant counts spanning trees (matrix-tree theorem, proved here by expanding the determinant
over parent functions); then X^τ - 1 is expanded over nonempty families of spanning trees and the sums are swapped.
-/

namespace MO498843Corrected
open OMA.S_mo_498843

def p98_acyc {n : ℕ} (f : Fin n → Fin (n + 1)) : Prop :=
  ∃ d : Fin (n + 1) → ℕ, ∀ i : Fin n, d (f i) < d i.succ

def p98_P {n : ℕ} (f : Fin n → Fin (n + 1)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if f i = j.succ then 1 else 0

def p98_r {n : ℕ} (i : Fin n) (v : Fin (n + 1)) : Fin n → ℤ :=
  fun j => (if i = j then 1 else 0) - (if v = j.succ then 1 else 0)

def p98_F {n : ℕ} (f : Fin n → Fin (n + 1)) : Fin (n + 1) → Fin (n + 1) :=
  fun v => Fin.cases (motive := fun _ => Fin (n + 1)) 0 f v

def p98_R {n : ℕ} (f : Fin n → Fin (n + 1)) (v : Fin (n + 1)) : Prop :=
  ∃ k : ℕ, (p98_F f)^[k] v = 0

theorem p98_P_pow {n : ℕ} (f : Fin n → Fin (n + 1)) (d : Fin (n + 1) → ℕ)
    (hd : ∀ i : Fin n, d (f i) < d i.succ) :
    ∀ (k : ℕ) (i j : Fin n), (p98_P f ^ k) i j ≠ 0 → d j.succ + k ≤ d i.succ := by
  intro k
  induction k with
  | zero =>
    intro i j h
    rw [pow_zero, Matrix.one_apply] at h
    by_cases hij : i = j
    · rw [hij]; omega
    · rw [if_neg hij] at h; exact absurd rfl h
  | succ k ih =>
    intro i j h
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : p98_P f i l ≠ 0 := left_ne_zero_of_mul hl
    have h2 : (p98_P f ^ k) l j ≠ 0 := right_ne_zero_of_mul hl
    have h3 : f i = l.succ := by
      by_contra hne
      apply h1
      simp [p98_P, hne]
    have h4 := ih l j h2
    have h5 := hd i
    rw [h3] at h5
    omega

theorem p98_det_acyc {n : ℕ} (f : Fin n → Fin (n + 1)) (h : p98_acyc f) :
    (1 - p98_P f).det = 1 := by
  obtain ⟨d, hd⟩ := h
  have hnil : IsNilpotent (p98_P f) := by
    refine ⟨(∑ v, d v) + 1, ?_⟩
    ext i j
    by_contra hne
    rw [Matrix.zero_apply] at hne
    have h1 := p98_P_pow f d hd _ i j hne
    have h2 : d i.succ ≤ ∑ v, d v :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    omega
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil
  have h2 : (p98_P f).charpoly = Polynomial.X ^ Fintype.card (Fin n) :=
    sub_eq_zero.1 h1.eq_zero
  have h3 := Matrix.eval_charpoly (p98_P f) 1
  rw [h2, Polynomial.eval_pow, Polynomial.eval_X, one_pow, map_one] at h3
  exact h3.symm

theorem p98_F_succ {n : ℕ} (f : Fin n → Fin (n + 1)) (i : Fin n) :
    p98_F f i.succ = f i := by
  simp [p98_F]

theorem p98_R_zero {n : ℕ} (f : Fin n → Fin (n + 1)) : p98_R f 0 := ⟨0, rfl⟩

theorem p98_R_succ {n : ℕ} (f : Fin n → Fin (n + 1)) (i : Fin n) :
    p98_R f i.succ ↔ p98_R f (f i) := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact absurd hk (Fin.succ_ne_zero i)
    | succ k =>
      rw [Function.iterate_succ_apply, p98_F_succ] at hk
      exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply, p98_F_succ]
    exact hk

theorem p98_acyc_of_R {n : ℕ} (f : Fin n → Fin (n + 1)) (hall : ∀ v, p98_R f v) :
    p98_acyc f := by
  classical
  refine ⟨fun v => Nat.find (hall v), ?_⟩
  intro i
  have h1 := Nat.find_spec (hall i.succ)
  cases hk : Nat.find (hall i.succ) with
  | zero =>
    rw [hk] at h1
    exact absurd h1 (Fin.succ_ne_zero i)
  | succ k =>
    rw [hk, Function.iterate_succ_apply, p98_F_succ] at h1
    have h2 := Nat.find_min' (hall (f i)) h1
    show Nat.find (hall (f i)) < Nat.find (hall i.succ)
    omega

theorem p98_det_not_acyc {n : ℕ} (f : Fin n → Fin (n + 1)) (h : ¬ p98_acyc f) :
    (1 - p98_P f).det = 0 := by
  classical
  have hex : ∃ v, ¬ p98_R f v := by
    by_contra hall
    exact h (p98_acyc_of_R f (fun v => by
      by_contra hv
      exact hall ⟨v, hv⟩))
  obtain ⟨v0, hv0⟩ := hex
  apply Matrix.exists_mulVec_eq_zero_iff.1
  refine ⟨fun j => if p98_R f j.succ then 0 else 1, ?_, ?_⟩
  · intro hzero
    rcases Fin.eq_zero_or_eq_succ v0 with h0 | ⟨j, hj⟩
    · exact hv0 (h0 ▸ p98_R_zero f)
    · have h1 := congrFun hzero j
      rw [hj] at hv0
      simp [hv0] at h1
  · ext i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, p98_P, Matrix.of_apply]
    rcases Fin.eq_zero_or_eq_succ (f i) with h0 | ⟨j, hj⟩
    · have h1 : p98_R f i.succ := (p98_R_succ f i).2 (h0 ▸ p98_R_zero f)
      simp [h0, h1, (Fin.succ_ne_zero _).symm]
    · have h1 : p98_R f i.succ ↔ p98_R f j.succ := by rw [p98_R_succ f i, hj]
      have hs : (∑ x : Fin n, (if j.succ = x.succ then (1 : ℤ) else 0) *
          (if p98_R f x.succ then 0 else 1)) = if p98_R f j.succ then 0 else 1 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb
          have hne : ¬ j.succ = b.succ := fun h => hb (Fin.succ_inj.1 h).symm
          simp [hne]
        · intro h
          exact absurd (Finset.mem_univ j) h
      rw [hj, hs]
      simp [h1]

theorem p98_M_eq {n : ℕ} (f : Fin n → Fin (n + 1)) :
    (Matrix.of fun i => p98_r i (f i)) = 1 - p98_P f := by
  ext i j
  simp [p98_r, p98_P, Matrix.one_apply]

theorem p98_det_expand {n : ℕ} (c : Fin n → Fin (n + 1) → ℤ)
    (r : Fin n → Fin (n + 1) → Fin n → ℤ) :
    Matrix.det (Matrix.of fun i => ∑ v, c i v • r i v)
      = ∑ f : Fin n → Fin (n + 1),
          (∏ i, c i (f i)) * Matrix.det (Matrix.of fun i => r i (f i)) := by
  have h := MultilinearMap.map_sum
    (Matrix.detRowAlternating (n := Fin n) (R := ℤ)).toMultilinearMap
    (fun i v => c i v • r i v)
  have h2 : ∀ f : Fin n → Fin (n + 1),
      (Matrix.detRowAlternating (n := Fin n) (R := ℤ)).toMultilinearMap
        (fun i => c i (f i) • r i (f i))
      = (∏ i, c i (f i)) * Matrix.det (Matrix.of fun i => r i (f i)) := by
    intro f
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  rw [← Finset.sum_congr rfl (fun f _ => h2 f)]
  exact h

theorem p98_lap_rows {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] :
    (G.lapMatrix ℤ).submatrix Fin.succ Fin.succ
      = Matrix.of fun i => ∑ v, (if G.Adj i.succ v then (1 : ℤ) else 0) • p98_r i v := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, p98_r, mul_sub, Finset.sum_sub_distrib]
  rw [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply]
  congr 1
  · by_cases hij : i = j
    · subst hij
      simp only [if_true, mul_one]
      rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.neighborFinset_eq_filter]
    · simp [hij]
  · simp

theorem p98_cof {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (A : Finset (Fin n → Fin (n + 1)))
    (hA : ∀ f, f ∈ A ↔ p98_acyc f ∧ ∀ i : Fin n, G.Adj i.succ (f i)) :
    cofactor G = (A.card : ℤ) := by
  classical
  have hA2 : A = Finset.univ.filter
      (fun f : Fin n → Fin (n + 1) => p98_acyc f ∧ ∀ i : Fin n, G.Adj i.succ (f i)) := by
    ext f
    rw [hA, Finset.mem_filter]
    simp
  unfold cofactor
  rw [p98_lap_rows, p98_det_expand, hA2, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [p98_M_eq, Finset.prod_boole]
  by_cases h1 : p98_acyc f
  · rw [p98_det_acyc f h1]
    simp [h1]
  · rw [p98_det_not_acyc f h1]
    simp [h1]

def p98_T {n : ℕ} (f : Fin n → Fin (n + 1)) : SimpleGraph (Fin (n + 1)) :=
  SimpleGraph.fromEdgeSet {e | ∃ i : Fin n, e = s(i.succ, f i)}

theorem p98_T_adj {n : ℕ} (f : Fin n → Fin (n + 1)) (u v : Fin (n + 1)) :
    (p98_T f).Adj u v ↔ (∃ i : Fin n, s(u, v) = s(i.succ, f i)) ∧ u ≠ v := by
  unfold p98_T
  rw [SimpleGraph.fromEdgeSet_adj]
  rfl

theorem p98_T_adj_self {n : ℕ} (f : Fin n → Fin (n + 1)) (d : Fin (n + 1) → ℕ)
    (hd : ∀ i : Fin n, d (f i) < d i.succ) (i : Fin n) :
    (p98_T f).Adj i.succ (f i) := by
  rw [p98_T_adj]
  refine ⟨⟨i, rfl⟩, ?_⟩
  intro h
  have h1 := hd i
  rw [← h] at h1
  exact lt_irrefl _ h1

theorem p98_T_le {n : ℕ} (f : Fin n → Fin (n + 1)) (d : Fin (n + 1) → ℕ)
    (hd : ∀ i : Fin n, d (f i) < d i.succ) (G : SimpleGraph (Fin (n + 1))) :
    p98_T f ≤ G ↔ ∀ i : Fin n, G.Adj i.succ (f i) := by
  constructor
  · intro h i
    exact h (p98_T_adj_self f d hd i)
  · intro h u v huv
    rw [p98_T_adj] at huv
    obtain ⟨⟨i, hi⟩, -⟩ := huv
    rcases Sym2.eq_iff.1 hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact h i
    · rw [h1, h2]
      exact (h i).symm

theorem p98_T_conn {n : ℕ} (f : Fin n → Fin (n + 1)) (d : Fin (n + 1) → ℕ)
    (hd : ∀ i : Fin n, d (f i) < d i.succ) : (p98_T f).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, ?_⟩
  have key : ∀ (m : ℕ) (v : Fin (n + 1)), d v ≤ m → (p98_T f).Reachable 0 v := by
    intro m
    induction m with
    | zero =>
      intro v hv
      rcases Fin.eq_zero_or_eq_succ v with h0 | ⟨i, hi⟩
      · subst h0
        exact SimpleGraph.Reachable.refl _
      · subst hi
        have h1 := hd i
        omega
    | succ m ih =>
      intro v hv
      rcases Fin.eq_zero_or_eq_succ v with h0 | ⟨i, hi⟩
      · subst h0
        exact SimpleGraph.Reachable.refl _
      · subst hi
        have h1 := hd i
        exact (ih (f i) (by omega)).trans (p98_T_adj_self f d hd i).symm.reachable
  intro w
  exact key (d w) w le_rfl

theorem p98_T_tree {n : ℕ} (f : Fin n → Fin (n + 1)) (d : Fin (n + 1) → ℕ)
    (hd : ∀ i : Fin n, d (f i) < d i.succ) : (p98_T f).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hc := p98_T_conn f d hd
  refine ⟨hc, ?_⟩
  have h1 := hc.card_vert_le_card_edgeSet_add_one
  have h2 : Nat.card (p98_T f).edgeSet ≤ n := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    have h3 : (p98_T f).edgeFinset ⊆ Finset.univ.image (fun i : Fin n => s(i.succ, f i)) := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      unfold p98_T at he
      rw [SimpleGraph.edgeSet_fromEdgeSet] at he
      obtain ⟨i, hi⟩ := he.1
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi.symm⟩
    calc (p98_T f).edgeFinset.card
        ≤ (Finset.univ.image (fun i : Fin n => s(i.succ, f i))).card := Finset.card_le_card h3
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  have h0 : Nat.card (Fin (n + 1)) = n + 1 := by simp
  rw [h0] at h1 ⊢
  omega

theorem p98_T_inj {n : ℕ} (f g : Fin n → Fin (n + 1)) (d : Fin (n + 1) → ℕ)
    (hd : ∀ i : Fin n, d (g i) < d i.succ) (h : p98_T f = p98_T g) : f = g := by
  have key : ∀ (m : ℕ) (i : Fin n), d i.succ ≤ m → f i = g i := by
    intro m
    induction m with
    | zero =>
      intro i hi
      have h1 := hd i
      omega
    | succ m ih =>
      intro i hi
      by_contra hne
      have h1 := p98_T_adj_self g d hd i
      rw [← h, p98_T_adj] at h1
      obtain ⟨⟨j, hj⟩, -⟩ := h1
      rcases Sym2.eq_iff.1 hj with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · have hij : i = j := Fin.succ_inj.1 h2
        subst hij
        exact hne h3.symm
      · have h4 := hd i
        rw [h3] at h4
        have h5 := ih j (by omega)
        have h6 := hd j
        rw [← h5, ← h2] at h6
        omega
  funext i
  exact key (d i.succ) i le_rfl

theorem p98_walk_step {V : Type*} (T : SimpleGraph V) (hT : T.Connected) (u v : V)
    (huv : u ≠ v) : ∃ w, T.Adj u w ∧ T.dist w v < T.dist u v := by
  obtain ⟨p, hp⟩ := hT.exists_walk_length_eq_dist u v
  cases p with
  | nil => exact absurd rfl huv
  | cons hadj q =>
    refine ⟨_, hadj, ?_⟩
    rw [SimpleGraph.Walk.length_cons] at hp
    have h1 := SimpleGraph.dist_le q
    omega

theorem p98_surj {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree) :
    ∃ f : Fin n → Fin (n + 1),
      p98_acyc f ∧ (∀ i : Fin n, T.Adj i.succ (f i)) ∧ p98_T f = T := by
  classical
  have h1 : ∀ i : Fin n, ∃ w, T.Adj i.succ w ∧ T.dist w 0 < T.dist i.succ 0 :=
    fun i => p98_walk_step T hT.connected i.succ 0 (Fin.succ_ne_zero i)
  choose f hf using h1
  have hd : ∀ i : Fin n,
      (fun v => T.dist v 0) (f i) < (fun v => T.dist v 0) i.succ := fun i => (hf i).2
  refine ⟨f, ⟨fun v => T.dist v 0, hd⟩, fun i => (hf i).1, ?_⟩
  have hle : p98_T f ≤ T := (p98_T_le f (fun v => T.dist v 0) hd T).2 (fun i => (hf i).1)
  have ht := p98_T_tree f (fun v => T.dist v 0) hd
  have c1 := ht.card_edgeFinset
  have c2 := hT.card_edgeFinset
  have hsub : (p98_T f).edgeFinset ⊆ T.edgeFinset :=
    SimpleGraph.edgeFinset_subset_edgeFinset.2 hle
  have h2 := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact SimpleGraph.edgeFinset_inj.1 h2

theorem p98_MT {n : ℕ} (G : SimpleGraph (Fin (n + 1))) :
    ∃ S : Finset (SimpleGraph (Fin (n + 1))),
      (∀ T, T ∈ S ↔ T.IsTree ∧ T ≤ G) ∧ cofactor G = (S.card : ℤ) := by
  classical
  let A : Finset (Fin n → Fin (n + 1)) := Finset.univ.filter
    (fun f => p98_acyc f ∧ ∀ i : Fin n, G.Adj i.succ (f i))
  have hA : ∀ f, f ∈ A ↔ p98_acyc f ∧ ∀ i : Fin n, G.Adj i.succ (f i) := by
    intro f
    simp [A]
  refine ⟨A.image p98_T, ?_, ?_⟩
  · intro T
    rw [Finset.mem_image]
    constructor
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨⟨d, hd⟩, h2⟩ := (hA f).1 hf
      exact ⟨p98_T_tree f d hd, (p98_T_le f d hd G).2 h2⟩
    · rintro ⟨hT, hle⟩
      obtain ⟨f, h1, h2, h3⟩ := p98_surj T hT
      exact ⟨f, (hA f).2 ⟨h1, fun i => hle (h2 i)⟩, h3⟩
  · rw [Finset.card_image_of_injOn]
    · exact p98_cof G A hA
    · intro f _ g hg hfg
      obtain ⟨⟨d, hd⟩, -⟩ := (hA g).1 (Finset.mem_coe.1 hg)
      exact p98_T_inj f g d hd hfg

theorem p98_mem_conn {n : ℕ} (G : SimpleGraph (Fin (n + 1))) :
    G ∈ connectedGraphs n ↔ G.Connected := by
  unfold connectedGraphs; simp

theorem p98_mem_trees {n : ℕ} (G : SimpleGraph (Fin (n + 1))) :
    G ∈ spanningTrees n ↔ G.IsTree := by
  unfold spanningTrees; simp

theorem p98_mem_used {n : ℕ} (F : Finset (SimpleGraph (Fin (n + 1))))
    (e : Sym2 (Fin (n + 1))) :
    e ∈ usedEdges F ↔ ∃ T ∈ F, e ∈ T.edgeSet := by
  unfold usedEdges; simp

theorem p98_card_super {n : ℕ} (F : Finset (SimpleGraph (Fin (n + 1))))
    (S : Finset (SimpleGraph (Fin (n + 1)))) (hS : ∀ G, G ∈ S ↔ ∀ T ∈ F, T ≤ G) :
    S.card = 2 ^ ((n + 1).choose 2 - (usedEdges F).card) := by
  classical
  have hU : usedEdges F ⊆ (⊤ : SimpleGraph (Fin (n + 1))).edgeFinset := by
    intro e he
    obtain ⟨T, -, hT⟩ := (p98_mem_used F e).1 he
    rw [SimpleGraph.mem_edgeFinset]
    exact SimpleGraph.edgeSet_subset_edgeSet.2 le_top hT
  have h1 := Finset.card_Icc_finset hU
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at h1
  rw [← h1]
  refine Finset.card_bij (fun G _ => G.edgeFinset) ?_ ?_ ?_
  · intro G hG
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · intro e he
      obtain ⟨T, hT, heT⟩ := (p98_mem_used F e).1 he
      rw [SimpleGraph.mem_edgeFinset]
      exact SimpleGraph.edgeSet_subset_edgeSet.2 ((hS G).1 hG T hT) heT
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_subset_edgeSet.2 le_top he
  · intro G _ G' _ h
    exact SimpleGraph.edgeFinset_inj.1 h
  · intro s hs
    rw [Finset.mem_Icc] at hs
    have hG : (SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin (n + 1))))).edgeFinset = s := by
      ext e
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet]
      constructor
      · intro h
        exact Finset.mem_coe.1 h.1
      · intro h
        refine ⟨Finset.mem_coe.2 h, ?_⟩
        have h2 := hs.2 h
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_top] at h2
        exact h2
    refine ⟨SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin (n + 1)))), ?_, by convert hG⟩
    rw [hS]
    intro T hT
    rw [← SimpleGraph.edgeSet_subset_edgeSet]
    intro e he
    have h3 : e ∈ s := hs.1 ((p98_mem_used F e).2 ⟨T, hT, he⟩)
    rw [← hG] at h3
    exact SimpleGraph.mem_edgeFinset.1 h3

theorem p98_pow_sub_one {α : Type*} [DecidableEq (Finset α)] (S : Finset α) :
    (Polynomial.X : Polynomial ℤ) ^ S.card - 1
      = ∑ F ∈ S.powerset.erase ∅, (Polynomial.X - 1) ^ F.card := by
  rw [Finset.sum_erase_eq_sub (Finset.empty_mem_powerset S)]
  have h := Finset.sum_pow_mul_eq_add_pow (Polynomial.X - 1 : Polynomial ℤ) 1 S
  simp only [one_pow, mul_one, sub_add_cancel] at h
  rw [h]
  simp

theorem p98_pos {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (hG : G.Connected) :
    0 < cofactor G := by
  obtain ⟨S, hS, hc⟩ := p98_MT G
  obtain ⟨T, hle, hT⟩ := hG.exists_isTree_le
  rw [hc]
  exact_mod_cast Finset.card_pos.2 ⟨T, (hS T).2 ⟨hT, hle⟩⟩

theorem p98_main (n : ℕ) : distributionPolynomial n = overlapPolynomial n := by
  classical
  unfold distributionPolynomial overlapPolynomial
  have h1 : ∀ G ∈ connectedGraphs n,
      (Polynomial.X : Polynomial ℤ) ^ (cofactor G).toNat - 1
      = ∑ F ∈ ((spanningTrees n).filter (fun T => T ≤ G)).powerset.erase ∅,
          (Polynomial.X - 1) ^ F.card := by
    intro G _
    obtain ⟨S, hS, hc⟩ := p98_MT G
    have h2 : S = (spanningTrees n).filter (fun T => T ≤ G) := by
      ext T
      rw [hS, Finset.mem_filter, p98_mem_trees]
    rw [hc, Int.toNat_natCast, h2]
    exact p98_pow_sub_one _
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm' (s' := fun F => Finset.univ.filter (fun G => ∀ T ∈ F, T ≤ G))
    (t' := (spanningTrees n).powerset.erase ∅)]
  · refine Finset.sum_congr rfl ?_
    intro F hF
    rw [Finset.sum_const, p98_card_super F _ (by intro G; simp)]
    simp
  · intro G F
    simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ,
      true_and, p98_mem_conn]
    constructor
    · rintro ⟨_, hne, hsub⟩
      exact ⟨fun T hT => (Finset.mem_filter.1 (hsub hT)).2, hne,
        fun T hT => (Finset.mem_filter.1 (hsub hT)).1⟩
    · rintro ⟨hle, hne, hsub⟩
      obtain ⟨T, hT⟩ := Finset.nonempty_iff_ne_empty.2 hne
      refine ⟨?_, hne, fun T hT => Finset.mem_filter.2 ⟨hsub hT, hle T hT⟩⟩
      exact ((p98_mem_trees T).1 (hsub hT)).connected.mono (hle T hT)

end MO498843Corrected

open OMA.S_mo_498843 MO498843Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_498843.main := by
  intro n
  exact ⟨fun G hG => p98_pos G ((p98_mem_conn G).1 hG), p98_main n⟩
