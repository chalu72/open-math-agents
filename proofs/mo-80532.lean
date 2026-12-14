import OMAStatements.S_mo_80532

import Mathlib

/-!
# MathOverflow 80532: the gadget reduction with the offset Σ_v (out v − 1)

Combinatorics: per-vertex accounting of the pendant arcs, compensated s + e(s) = offset + |s|. Planarity: every leaf is
placed at p v + r·(1, c + μ) with pairwise non-parallel directions, parallel to no difference p u − p v, and r small.
-/

namespace MO80532Corrected
open OMA.S_mo_80532

theorem p106_out_le {n : ℕ} (A : Finset (Fin n × Fin n)) (v : Fin n) : out A v ≤ n := by
  unfold out
  calc (A.filter fun e => e.1 = v).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card_of_injOn Prod.snd (by intro x _; simp) (by
          intro x hx y hy hxy
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
          exact Prod.ext (hx.2.trans hy.2.symm) hxy)
    _ = n := by simp

theorem p106_sum_out {n : ℕ} (A : Finset (Fin n × Fin n)) : ∑ v, out A v = A.card := by
  unfold out
  exact (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (by intro x _; simp)).symm

theorem p106_sum_lt {n m : ℕ} (h : m ≤ n) :
    ∑ k : Fin n, (if k.val < m then 1 else 0) = m := by
  have := Fin.card_filter_val_lt (n := n) (m := m)
  rw [Finset.card_filter, min_eq_right h] at this
  exact this

theorem p106_card {n : ℕ} (A : Finset (Fin n × Fin n)) : (gadget A).card ≤ 2*A.card+n := by
  have h1 : (A.image fun e => ((Sum.inl e.1 : LeafVertex n), (Sum.inl e.2 : LeafVertex n))).card
      ≤ A.card := Finset.card_image_le
  have h2 : ((Finset.univ.filter fun v : Fin n => out A v = 0).image
      fun v => ((Sum.inl v : LeafVertex n), (Sum.inr (v, none) : LeafVertex n))).card ≤ n :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
  have h3 : ((Finset.univ.filter fun vk : Fin n × Fin n => vk.2.val < out A vk.1 - 1).image
      fun vk => ((Sum.inr (vk.1, some vk.2) : LeafVertex n), (Sum.inl vk.1 : LeafVertex n))).card
      ≤ A.card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_filter, Fintype.sum_prod_type, ← p106_sum_out A]
    apply Finset.sum_le_sum
    intro v _
    exact (p106_sum_lt (le_trans (Nat.sub_le _ _) (p106_out_le A v))).le.trans (Nat.sub_le _ _)
  unfold gadget
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
  omega

theorem p106_sum_mem {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℕ) :
    ∑ v ∈ s, f v = ∑ v, if v ∈ s then f v else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext; simp

theorem p106_sum_nmem {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℕ) :
    ∑ v ∈ Finset.univ \ s, f v = ∑ v, if v ∉ s then f v else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext; simp

theorem p106_c2max {n : ℕ} (A : Finset (Fin n × Fin n)) (s : Finset (Fin n)) :
    (∑ v ∈ Finset.univ.filter (fun v : Fin n => out A v = 0), if v ∈ s then 1 else 0)
      = ∑ v ∈ s, (1 - out A v) := by
  rw [Finset.sum_filter, p106_sum_mem s]
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> omega

theorem p106_c3max {n : ℕ} (A : Finset (Fin n × Fin n)) (s : Finset (Fin n)) :
    (∑ vk ∈ Finset.univ.filter (fun vk : Fin n × Fin n => vk.2.val < out A vk.1 - 1),
        if vk.1 ∉ s then 1 else 0)
      = ∑ v ∈ Finset.univ \ s, (out A v - 1) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, p106_sum_nmem]
  apply Finset.sum_congr rfl
  intro v _
  have hle := p106_out_le A v
  by_cases hv : v ∈ s
  · simp [hv]
  · simp only [hv, not_false_eq_true, if_true]
    exact p106_sum_lt (by omega)

theorem p106_cut_eq {n : ℕ} (A : Finset (Fin n × Fin n)) (t : Finset (LeafVertex n)) :
    cut (gadget A) t =
      (∑ e ∈ A, if (Sum.inl e.1 : LeafVertex n) ∈ t ∧ (Sum.inl e.2 : LeafVertex n) ∉ t
        then 1 else 0) +
      (∑ v ∈ Finset.univ.filter (fun v : Fin n => out A v = 0),
        if (Sum.inl v : LeafVertex n) ∈ t ∧ (Sum.inr (v, none) : LeafVertex n) ∉ t
        then 1 else 0) +
      (∑ vk ∈ Finset.univ.filter (fun vk : Fin n × Fin n => vk.2.val < out A vk.1 - 1),
        if (Sum.inr (vk.1, some vk.2) : LeafVertex n) ∈ t ∧ (Sum.inl vk.1 : LeafVertex n) ∉ t
        then 1 else 0) := by
  unfold cut gadget
  rw [Finset.card_filter, Finset.sum_union, Finset.sum_union, Finset.sum_image,
    Finset.sum_image, Finset.sum_image]
  all_goals first
    | rfl
    | (rw [Finset.disjoint_left]; intro x hx1 hx2; simp at hx1 hx2; aesop)
    | (intro x _ y _ h; simp at h
       first | exact h | exact Prod.ext h.1 h.2 | exact Prod.ext h.1.1 h.1.2)

theorem p106_le {n : ℕ} (A : Finset (Fin n × Fin n)) (s : Finset (Fin n))
    (t : Finset (LeafVertex n)) (hst : projects s t) : cut (gadget A) t ≤ compensated A s := by
  have hst' : ∀ v, (Sum.inl v : LeafVertex n) ∈ t ↔ v ∈ s := hst
  rw [p106_cut_eq]; unfold compensated
  rw [← p106_c2max, ← p106_c3max]
  refine Nat.add_le_add (Nat.add_le_add (le_of_eq ?_) ?_) ?_
  · rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro e _; simp only [hst']
  · apply Finset.sum_le_sum; intro v _; simp only [hst']; split_ifs <;> simp_all
  · apply Finset.sum_le_sum; intro vk _; simp only [hst']; split_ifs <;> simp_all

theorem p106_exists {n : ℕ} (A : Finset (Fin n × Fin n)) (s : Finset (Fin n)) :
    ∃ t : Finset (LeafVertex n), projects s t ∧ cut (gadget A) t = compensated A s := by
  refine ⟨s.image Sum.inl ∪ ((Finset.univ \ s) ×ˢ (Finset.univ : Finset (Fin n))).image
    (fun vk => (Sum.inr (vk.1, some vk.2) : LeafVertex n)), ?_, ?_⟩
  · intro v; simp
  · rw [p106_cut_eq]; unfold compensated
    rw [← p106_c2max, ← p106_c3max]
    congr 1; congr 1
    · rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro e _; simp
    · apply Finset.sum_congr rfl; intro v _; simp
    · apply Finset.sum_congr rfl; intro vk _; simp

theorem p106_comp_id {n : ℕ} (A : Finset (Fin n × Fin n)) (s : Finset (Fin n)) :
    compensated A s + (A.filter fun e => e.1 ∈ s ∧ e.2 ∈ s).card
      = (∑ v : Fin n, (out A v - 1)) + s.card := by
  have hX : ∑ v ∈ s, out A v = (A.filter fun e => e.1 ∈ s ∧ e.2 ∉ s).card
      + (A.filter fun e => e.1 ∈ s ∧ e.2 ∈ s).card := by
    have h1 : ∑ v ∈ s, out A v = (A.filter fun e => e.1 ∈ s).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := s)
        (by intro x hx; simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx; exact hx.2)]
      apply Finset.sum_congr rfl
      intro v hv
      unfold out
      rw [Finset.filter_filter]
      congr 1
      apply Finset.filter_congr
      intro e _
      constructor
      · intro h; exact ⟨by rw [h]; exact hv, h⟩
      · intro h; exact h.2
    rw [h1, Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h1 : e.1 ∈ s <;> by_cases h2 : e.2 ∈ s <;> simp [h1, h2]
  have hY : ∑ v ∈ s, out A v + ∑ v ∈ s, (1 - out A v) = ∑ v ∈ s, (out A v - 1) + s.card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _; omega
  have hZ : ∑ v ∈ Finset.univ \ s, (out A v - 1) + ∑ v ∈ s, (out A v - 1)
      = ∑ v : Fin n, (out A v - 1) := Finset.sum_sdiff (Finset.subset_univ s)
  unfold compensated
  omega

theorem p106_thr {n : ℕ} (A : Finset (Fin n × Fin n)) (k : ℕ) :
    (∃ t : Finset (LeafVertex n), k + ∑ v : Fin n, (out A v - 1) ≤ cut (gadget A) t) ↔
    (∃ s : Finset (Fin n), k ≤ s.card ∧ ∀ e ∈ A, e.1 ∉ s ∨ e.2 ∉ s) := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨s, hs⟩ : ∃ s : Finset (Fin n),
        s = Finset.univ.filter (fun v => (Sum.inl v : LeafVertex n) ∈ t) := ⟨_, rfl⟩
    have hst : projects s t := by intro v; rw [hs]; simp
    have hle := p106_le A s t hst
    have hid := p106_comp_id A s
    refine ⟨s \ (A.filter fun e => e.1 ∈ s ∧ e.2 ∈ s).image Prod.fst, ?_, ?_⟩
    · have h1 := Finset.le_card_sdiff ((A.filter fun e => e.1 ∈ s ∧ e.2 ∈ s).image Prod.fst) s
      have h2 := Finset.card_image_le (s := A.filter fun e => e.1 ∈ s ∧ e.2 ∈ s) (f := Prod.fst)
      omega
    · intro e he
      by_cases h1 : e.1 ∈ s
      · by_cases h2 : e.2 ∈ s
        · left; intro h
          exact (Finset.mem_sdiff.1 h).2
            (Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨he, h1, h2⟩, rfl⟩)
        · right; intro h; exact h2 (Finset.mem_sdiff.1 h).1
      · left; intro h; exact h1 (Finset.mem_sdiff.1 h).1
  · rintro ⟨s, hk, hind⟩
    obtain ⟨t, -, ht⟩ := p106_exists A s
    refine ⟨t, ?_⟩
    have hid := p106_comp_id A s
    have h0 : (A.filter fun e => e.1 ∈ s ∧ e.2 ∈ s).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he h
      rcases hind e he with h' | h'
      · exact h' h.1
      · exact h' h.2
    omega

def p106det (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

theorem p106_det_smul (x y : Plane) (r : ℝ) : p106det x (r • y) = -(r * p106det y x) := by
  simp only [p106det, PiLp.smul_apply, smul_eq_mul]; ring

theorem p106_det_smul2 (x y : Plane) (r : ℝ) :
    p106det (r • x) (r • y) = r * r * p106det x y := by
  simp only [p106det, PiLp.smul_apply, smul_eq_mul]; ring

theorem p106_common {P Q R x : Plane} (h1 : x ∈ segment ℝ P Q) (h2 : x ∈ segment ℝ P R)
    (hd : p106det (Q - P) (R - P) ≠ 0) : x = P := by
  rw [segment_eq_image'] at h1 h2
  obtain ⟨s, -, rfl⟩ := h1
  obtain ⟨t, -, ht⟩ := h2
  have e0 := congrArg (fun z : Plane => z 0) ht
  have e1 := congrArg (fun z : Plane => z 1) ht
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_right_inj] at e0 e1
  have hs : s = 0 := by
    by_contra hs
    apply hd
    have key : s * p106det (Q - P) (R - P) = 0 := by
      unfold p106det
      linear_combination (R - P) 0 * e1 - (R - P) 1 * e0
    exact (mul_eq_zero.1 key).resolve_left hs
  subst hs
  simp

theorem p106_segball {P z x : Plane} {ε : ℝ} (hz : ‖z‖ < ε) (hx : x ∈ segment ℝ P (P + z)) :
    dist x P < ε := by
  have hP : P ∈ Metric.ball P ε := Metric.mem_ball_self ((norm_nonneg z).trans_lt hz)
  have hPz : P + z ∈ Metric.ball P ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hz
  exact Metric.mem_ball.1 ((convex_ball P ε).segment_subset hP hPz hx)

theorem p106_closed (a b : Plane) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image']
  exact (isCompact_Icc.image (by fun_prop)).isClosed

structure P106Cfg {n : ℕ} (A : Finset (Fin n × Fin n)) where
  p : Fin n → Plane
  w : Option (Fin n) → Plane
  r : ℝ
  ε : ℝ
  hA : ∀ e ∈ A, e.1 ≠ e.2
  hinj : Function.Injective p
  hP1 : ∀ a b c, (a,b) ∈ A → c ≠ a → c ≠ b → p c ∉ segment ℝ (p a) (p b)
  hP2 : ∀ a b c d, (a,b) ∈ A → (c,d) ∈ A → (a ≠ c ∨ b ≠ d) → (a ≠ d ∨ b ≠ c) →
      ∀ x, x ∈ segment ℝ (p a) (p b) → x ∈ segment ℝ (p c) (p d) →
        (x = p a ∨ x = p b) ∧ (x = p c ∨ x = p d)
  hr : 0 < r
  hε : 0 < ε
  hrw : ∀ o, ‖r • w o‖ < ε
  hw0 : ∀ o, w o ≠ 0
  hww : ∀ o o', o ≠ o' → p106det (w o) (w o') ≠ 0
  hwp : ∀ o u v, u ≠ v → p106det (w o) (p u - p v) ≠ 0
  hE1 : ∀ v a b, (a,b) ∈ A → a ≠ v → b ≠ v → ∀ y, dist y (p v) < ε → y ∉ segment ℝ (p a) (p b)
  hE2 : ∀ u v, u ≠ v → 2 * ε ≤ dist (p u) (p v)

def P106Cfg.q {n : ℕ} {A : Finset (Fin n × Fin n)} (C : P106Cfg A) : LeafVertex n → Plane :=
  Sum.elim C.p (fun vo => C.p vo.1 + C.r • C.w vo.2)

theorem P106Cfg.leafpt {n : ℕ} {A : Finset (Fin n × Fin n)} (C : P106Cfg A) (v : Fin n)
    (o : Option (Fin n)) : dist (C.p v + C.r • C.w o) (C.p v) < C.ε := by
  rw [dist_eq_norm, add_sub_cancel_left]; exact C.hrw o

theorem P106Cfg.leafball {n : ℕ} {A : Finset (Fin n × Fin n)} (C : P106Cfg A) {v : Fin n}
    {o : Option (Fin n)} {x : Plane} (hx : x ∈ segment ℝ (C.p v) (C.p v + C.r • C.w o)) :
    dist x (C.p v) < C.ε := p106_segball (C.hrw o) hx

theorem P106Cfg.sep {n : ℕ} {A : Finset (Fin n × Fin n)} (C : P106Cfg A) {u v : Fin n}
    {y : Plane} (hu : dist y (C.p u) < C.ε) (hv : dist y (C.p v) < C.ε) : u = v := by
  by_contra h
  have h1 := C.hE2 u v h
  have h2 := dist_triangle_left (C.p u) (C.p v) y
  linarith

theorem P106Cfg.far {n : ℕ} {A : Finset (Fin n × Fin n)} (C : P106Cfg A) {u v : Fin n}
    (h : u ≠ v) : ¬ dist (C.p u) (C.p v) < C.ε := by
  have h1 := C.hE2 u v h
  have h2 := C.hε
  intro h'
  linarith

theorem P106Cfg.leaf_ne {n : ℕ} {A : Finset (Fin n × Fin n)} (C : P106Cfg A) (v : Fin n)
    (o : Option (Fin n)) : C.p v + C.r • C.w o ≠ C.p v := by
  intro h
  have h' : C.r • C.w o = 0 := by
    rw [← add_sub_cancel_left (C.p v) (C.r • C.w o), h, sub_self]
  rcases smul_eq_zero.1 h' with h1 | h1
  · exact C.hr.ne' h1
  · exact C.hw0 o h1

theorem P106Cfg.meet {n : ℕ} {A : Finset (Fin n × Fin n)} (C : P106Cfg A) {u v : Fin n}
    {o : Option (Fin n)} {x : Plane} (huv : u ≠ v) (h1 : x ∈ segment ℝ (C.p v) (C.p u))
    (h2 : x ∈ segment ℝ (C.p v) (C.p v + C.r • C.w o)) : x = C.p v := by
  refine p106_common h1 h2 ?_
  rw [add_sub_cancel_left, p106_det_smul]
  exact neg_ne_zero.2 (mul_ne_zero C.hr.ne' (C.hwp o u v huv))

theorem P106Cfg.meet2 {n : ℕ} {A : Finset (Fin n × Fin n)} (C : P106Cfg A) {v : Fin n}
    {o o' : Option (Fin n)} {x : Plane} (h : o ≠ o')
    (h1 : x ∈ segment ℝ (C.p v) (C.p v + C.r • C.w o))
    (h2 : x ∈ segment ℝ (C.p v) (C.p v + C.r • C.w o')) : x = C.p v := by
  refine p106_common h1 h2 ?_
  rw [add_sub_cancel_left, add_sub_cancel_left, p106_det_smul2]
  exact mul_ne_zero (mul_ne_zero C.hr.ne' C.hr.ne') (C.hww o o' h)

theorem P106Cfg.q_inj {n : ℕ} {A : Finset (Fin n × Fin n)} (C : P106Cfg A) :
    Function.Injective C.q := by
  intro x y hxy
  rcases x with u | ⟨u, o⟩ <;> rcases y with v | ⟨v, o'⟩
  · exact congrArg Sum.inl (C.hinj hxy)
  · change C.p u = C.p v + C.r • C.w o' at hxy
    exfalso
    by_cases h : u = v
    · rw [h] at hxy; exact C.leaf_ne v o' hxy.symm
    · have h1 := C.leafpt v o'
      rw [← hxy] at h1
      exact C.far h h1
  · change C.p u + C.r • C.w o = C.p v at hxy
    exfalso
    by_cases h : v = u
    · rw [h] at hxy; exact C.leaf_ne u o hxy
    · have h1 := C.leafpt u o
      rw [hxy] at h1
      exact C.far h h1
  · change C.p u + C.r • C.w o = C.p v + C.r • C.w o' at hxy
    have h1 := C.leafpt u o
    rw [hxy] at h1
    have huv : u = v := C.sep h1 (C.leafpt v o')
    subst huv
    have h2 : C.r • C.w o = C.r • C.w o' := add_left_cancel hxy
    have h3 : C.w o = C.w o' := smul_right_injective Plane C.hr.ne' h2
    by_contra hne
    have hne' : o ≠ o' := fun h => hne (by rw [h])
    apply C.hww o o' hne'
    rw [h3]; unfold p106det; ring

def P106Ed {n : ℕ} (A : Finset (Fin n × Fin n)) (x y : LeafVertex n) : Prop :=
  (∃ a b, (a,b) ∈ A ∧ x = Sum.inl a ∧ y = Sum.inl b) ∨
  (∃ v o, x = Sum.inl v ∧ y = Sum.inr (v,o))

theorem p106_gadget_ed {n : ℕ} {A : Finset (Fin n × Fin n)} {a b : LeafVertex n}
    (h : (a,b) ∈ gadget A) : P106Ed A a b ∨ P106Ed A b a := by
  unfold gadget at h
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.mk.injEq] at h
  rcases h with (⟨⟨x, y⟩, hxy, h1, h2⟩ | ⟨v, -, h1, h2⟩) | ⟨⟨v, k⟩, -, h1, h2⟩
  · exact Or.inl (Or.inl ⟨x, y, hxy, h1.symm, h2.symm⟩)
  · exact Or.inl (Or.inr ⟨v, none, h1.symm, h2.symm⟩)
  · exact Or.inr (Or.inr ⟨v, some k, h2.symm, h1.symm⟩)

theorem P106Cfg.c1 {n : ℕ} {A : Finset (Fin n × Fin n)} (C : P106Cfg A) {a b c : LeafVertex n}
    (h : P106Ed A a b) (hca : c ≠ a) (hcb : c ≠ b) :
    C.q c ∉ segment ℝ (C.q a) (C.q b) := by
  rcases h with ⟨a, b, hab, rfl, rfl⟩ | ⟨v, o, rfl, rfl⟩
  · rcases c with u | ⟨v, o⟩
    · simp only [P106Cfg.q, Sum.elim_inl]
      exact C.hP1 a b u hab (fun h => hca (by rw [h])) (fun h => hcb (by rw [h]))
    · simp only [P106Cfg.q, Sum.elim_inl, Sum.elim_inr]
      intro hx
      have hab' : a ≠ b := C.hA _ hab
      by_cases hva : v = a
      · rw [hva] at hx
        exact C.leaf_ne a o (C.meet (Ne.symm hab') hx (right_mem_segment ℝ _ _))
      · by_cases hvb : v = b
        · rw [hvb, segment_symm] at hx
          exact C.leaf_ne b o (C.meet hab' hx (right_mem_segment ℝ _ _))
        · exact C.hE1 v a b hab (Ne.symm hva) (Ne.symm hvb) _ (C.leafpt v o) hx
  · rcases c with u | ⟨v', o'⟩
    · have huv : u ≠ v := fun h => hca (by rw [h])
      simp only [P106Cfg.q, Sum.elim_inl, Sum.elim_inr]
      intro hx
      exact C.far huv (C.leafball hx)
    · simp only [P106Cfg.q, Sum.elim_inl, Sum.elim_inr]
      intro hx
      have hv : v' = v := C.sep (C.leafpt v' o') (C.leafball hx)
      have ho : o' ≠ o := fun h => hcb (by rw [hv, h])
      rw [hv] at hx
      exact C.leaf_ne v o' (C.meet2 (Ne.symm ho) hx (right_mem_segment ℝ _ _))

theorem P106Cfg.al {n : ℕ} {A : Finset (Fin n × Fin n)} (C : P106Cfg A) {a b v : Fin n}
    {o : Option (Fin n)} {x : Plane} (hab : (a,b) ∈ A) (hx1 : x ∈ segment ℝ (C.p a) (C.p b))
    (hx2 : x ∈ segment ℝ (C.p v) (C.p v + C.r • C.w o)) :
    x = C.p v ∧ (x = C.p a ∨ x = C.p b) := by
  have hab' : a ≠ b := C.hA _ hab
  by_cases hva : v = a
  · rw [hva] at hx2 ⊢
    have h := C.meet (Ne.symm hab') hx1 hx2
    exact ⟨h, Or.inl h⟩
  · by_cases hvb : v = b
    · rw [hvb] at hx2 ⊢
      rw [segment_symm] at hx1
      have h := C.meet hab' hx1 hx2
      exact ⟨h, Or.inr h⟩
    · exact absurd hx1 (C.hE1 v a b hab (Ne.symm hva) (Ne.symm hvb) x (C.leafball hx2))

theorem P106Cfg.c2 {n : ℕ} {A : Finset (Fin n × Fin n)} (C : P106Cfg A)
    {a b c d : LeafVertex n} (h1 : P106Ed A a b) (h2 : P106Ed A c d)
    (hne1 : a ≠ c ∨ b ≠ d) (hne2 : a ≠ d ∨ b ≠ c) (x : Plane)
    (hx1 : x ∈ segment ℝ (C.q a) (C.q b)) (hx2 : x ∈ segment ℝ (C.q c) (C.q d)) :
    (x = C.q a ∨ x = C.q b) ∧ (x = C.q c ∨ x = C.q d) := by
  rcases h1 with ⟨a, b, hab, rfl, rfl⟩ | ⟨v, o, rfl, rfl⟩ <;>
    rcases h2 with ⟨c, d, hcd, rfl, rfl⟩ | ⟨v', o', rfl, rfl⟩ <;>
    simp only [P106Cfg.q, Sum.elim_inl, Sum.elim_inr] at hx1 hx2 ⊢
  · exact C.hP2 a b c d hab hcd (by simpa using hne1) (by simpa using hne2) x hx1 hx2
  · have h := C.al hab hx1 hx2
    exact ⟨h.2, Or.inl h.1⟩
  · have h := C.al hcd hx2 hx1
    exact ⟨Or.inl h.1, h.2⟩
  · have hv : v = v' := C.sep (C.leafball hx1) (C.leafball hx2)
    subst hv
    have ho : o ≠ o' := by rintro rfl; simp at hne1
    have h := C.meet2 ho hx1 hx2
    exact ⟨Or.inl h, Or.inl h⟩

theorem P106Cfg.planar {n : ℕ} {A : Finset (Fin n × Fin n)} (C : P106Cfg A) :
    Planar (gadget A) := by
  refine ⟨⟨C.q, C.q_inj⟩, ?_, ?_⟩
  · intro a b c hab hca hcb
    rcases p106_gadget_ed hab with h | h
    · exact C.c1 h hca hcb
    · rw [segment_symm]; exact C.c1 h hcb hca
  · intro a b c d hab hcd hne1 hne2 x hx1 hx2
    rcases p106_gadget_ed hab with h1 | h1 <;> rcases p106_gadget_ed hcd with h2 | h2
    · exact C.c2 h1 h2 hne1 hne2 x hx1 hx2
    · rw [segment_symm] at hx2
      have h := C.c2 h1 h2 hne2 hne1 x hx1 hx2
      exact ⟨h.1, h.2.symm⟩
    · rw [segment_symm] at hx1
      have h := C.c2 h1 h2 hne2.symm hne1.symm x hx1 hx2
      exact ⟨h.1.symm, h.2⟩
    · rw [segment_symm] at hx1 hx2
      have h := C.c2 h1 h2 hne1.symm hne2.symm x hx1 hx2
      exact ⟨h.1.symm, h.2.symm⟩

theorem p106_eps {n : ℕ} (A : Finset (Fin n × Fin n)) (p : Fin n → Plane)
    (hinj : Function.Injective p)
    (hP1 : ∀ a b c, (a,b) ∈ A → c ≠ a → c ≠ b → p c ∉ segment ℝ (p a) (p b)) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ v a b, (a,b) ∈ A → a ≠ v → b ≠ v → ∀ y, dist y (p v) < ε →
        y ∉ segment ℝ (p a) (p b)) ∧
      (∀ u v, u ≠ v → 2 * ε ≤ dist (p u) (p v)) := by
  have h1 : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ v a b, (a,b) ∈ A → a ≠ v → b ≠ v →
      ∀ y, dist y (p v) < ε → y ∉ segment ℝ (p a) (p b) := by
    refine Filter.eventually_all.2 fun v => Filter.eventually_all.2 fun a =>
      Filter.eventually_all.2 fun b => ?_
    by_cases h : (a,b) ∈ A ∧ a ≠ v ∧ b ≠ v
    · have hv : p v ∈ (segment ℝ (p a) (p b))ᶜ := hP1 a b v h.1 (Ne.symm h.2.1) (Ne.symm h.2.2)
      obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 (p106_closed (p a) (p b)).isOpen_compl (p v) hv
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hη)] with ε hε
      intro _ _ _ y hy
      exact hball (Metric.mem_ball.2 (hy.trans hε))
    · exact Filter.Eventually.of_forall fun ε h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  have h2 : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ u v, u ≠ v → 2 * ε ≤ dist (p u) (p v) := by
    refine Filter.eventually_all.2 fun u => Filter.eventually_all.2 fun v => ?_
    by_cases h : u = v
    · exact Filter.Eventually.of_forall fun ε h' => absurd h h'
    · have hd : 0 < dist (p u) (p v) / 2 := half_pos (dist_pos.2 (hinj.ne h))
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hd)] with ε hε
      intro _
      linarith
  obtain ⟨ε, hε0, hε1, hε2⟩ := (eventually_mem_nhdsWithin.and (h1.and h2)).exists
  exact ⟨ε, hε0, hε1, hε2⟩

def p106mu {n : ℕ} (o : Option (Fin n)) : ℝ := Option.elim o 0 (fun k => ((k : ℕ) : ℝ) + 1)

theorem p106mu_inj {n : ℕ} : Function.Injective (p106mu : Option (Fin n) → ℝ) := by
  intro o o' h
  rcases o with _ | k <;> rcases o' with _ | k'
  · rfl
  · exfalso
    change (0:ℝ) = ((k' : ℕ) : ℝ) + 1 at h
    have := (Nat.cast_nonneg (k' : ℕ) : (0:ℝ) ≤ ((k' : ℕ) : ℝ))
    linarith
  · exfalso
    change ((k : ℕ) : ℝ) + 1 = 0 at h
    have := (Nat.cast_nonneg (k : ℕ) : (0:ℝ) ≤ ((k : ℕ) : ℝ))
    linarith
  · change ((k : ℕ) : ℝ) + 1 = ((k' : ℕ) : ℝ) + 1 at h
    have : (k : ℕ) = k' := by exact_mod_cast add_right_cancel h
    rw [Fin.ext this]

def p106w {n : ℕ} (c : ℝ) (o : Option (Fin n)) : Plane := WithLp.toLp 2 ![1, c + p106mu o]

theorem p106w_0 {n : ℕ} (c : ℝ) (o : Option (Fin n)) : p106w c o 0 = 1 := by
  simp [p106w, PiLp.toLp_apply]

theorem p106w_1 {n : ℕ} (c : ℝ) (o : Option (Fin n)) : p106w c o 1 = c + p106mu o := by
  simp [p106w, PiLp.toLp_apply]

theorem p106_planar {n : ℕ} (A : Finset (Fin n × Fin n)) (hA : ∀ e ∈ A, e.1 ≠ e.2)
    (hP : Planar A) : Planar (gadget A) := by
  obtain ⟨p, hP1, hP2⟩ := hP
  obtain ⟨ε, hε, hE1, hE2⟩ := p106_eps A p p.injective hP1
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
    ((Finset.univ : Finset (Fin n × Fin n × Option (Fin n))).image
      fun t => (p t.1 1 - p t.2.1 1) / (p t.1 0 - p t.2.1 0) - p106mu t.2.2)
  have hww : ∀ o o' : Option (Fin n), o ≠ o' → p106det (p106w c o) (p106w c o') ≠ 0 := by
    intro o o' h h'
    simp only [p106det, p106w_0, p106w_1] at h'
    exact h (p106mu_inj (by linarith))
  have hwp : ∀ (o : Option (Fin n)) (u v : Fin n), u ≠ v →
      p106det (p106w c o) (p u - p v) ≠ 0 := by
    intro o u v huv h'
    simp only [p106det, p106w_0, p106w_1, PiLp.sub_apply] at h'
    by_cases h0 : p u 0 - p v 0 = 0
    · have h1 : p u 1 - p v 1 = 0 := by
        rw [h0, mul_zero, sub_zero, one_mul] at h'; exact h'
      exact huv (p.injective (PiLp.ext (Fin.forall_fin_two.2
        ⟨by show p u 0 = p v 0; linarith, by show p u 1 = p v 1; linarith⟩)))
    · have h2 : p u 1 - p v 1 = (c + p106mu o) * (p u 0 - p v 0) := by linarith
      apply hc
      refine Finset.mem_image.2 ⟨(u, v, o), Finset.mem_univ _, ?_⟩
      show (p u 1 - p v 1) / (p u 0 - p v 0) - p106mu o = c
      rw [h2, mul_div_assoc, div_self h0, mul_one]; ring
  have hw0 : ∀ o : Option (Fin n), p106w c o ≠ 0 := by
    intro o h
    have := congrArg (fun z : Plane => z 0) h
    simp [p106w_0] at this
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ∑ o : Option (Fin n), ‖p106w c o‖ := ⟨_, rfl⟩
  have hle : ∀ o : Option (Fin n), ‖p106w c o‖ ≤ M := by
    intro o; rw [hMdef]
    exact Finset.single_le_sum (f := fun o => ‖p106w c o‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ o)
  have hM : 0 ≤ M := by rw [hMdef]; exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = ε / (M + 1) := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; exact div_pos hε (by linarith)
  have hrM : r * (M + 1) = ε := by
    rw [hrdef]; exact div_mul_cancel₀ ε (ne_of_gt (by linarith))
  have hrw : ∀ o : Option (Fin n), ‖r • p106w c o‖ < ε := by
    intro o
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith [mul_le_mul_of_nonneg_left (hle o) hr.le]
  exact P106Cfg.planar ⟨p, p106w c, r, ε, hA, p.injective, hP1, hP2, hr, hε, hrw, hw0, hww,
    hwp, hE1, hE2⟩

end MO80532Corrected

open OMA.S_mo_80532 MO80532Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_80532.main := by
  intro n A hA
  refine ⟨p106_planar A (fun e he => (hA e he).1), p106_card A, ?_⟩
  intro offset k
  exact ⟨p106_thr A k, fun s => ⟨p106_exists A s, fun t ht => p106_le A s t ht⟩⟩
