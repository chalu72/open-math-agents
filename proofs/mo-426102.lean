import OMAStatements.S_mo_426102

import Mathlib

/-!
# mo-426102: exponent pairs from (0,1) by the A and B processes, Q1 and Q2

The orbit lies in the box 0 ≤ k ≤ 1/2 ≤ l ≤ 1 and is a chain for the order k up, l down (A preserves the order,
B reverses it). Q1: 3|Δk| + 2|Δl| shrinks by 5/6 under A and under B∘A on the box, which gives orbit paths from
(0,1) to (1/2,1/2) with arbitrarily small steps; a discrete intermediate value step for l - r k. Q2: a point of all
closures lies on the line l = r k, two comparable points on that line coincide; existence by nested compact sets.
-/

namespace Mo426102Corrected
open OMA.S_mo_426102

-- MODULE 0: definitions, algebra of the two maps on the triangle box T
def p548_T (p : ℝ × ℝ) : Prop := 0 ≤ p.1 ∧ p.1 ≤ 1 / 2 ∧ 1 / 2 ≤ p.2 ∧ p.2 ≤ 1

def p548_G (p : ℝ × ℝ) : Prop := 0 ≤ p.1 ∧ p.1 ≤ 1 / 6 ∧ 2 / 3 ≤ p.2 ∧ p.2 ≤ 1

def p548_Orb (p : ℝ × ℝ) : Prop :=
  Relation.ReflTransGen (fun x y : ℝ × ℝ => y = aProcess x ∨ y = bProcess x) (0, 1) p

theorem p548_a1 (p : ℝ × ℝ) : (aProcess p).1 = p.1 / (2 * (1 + p.1)) := rfl

theorem p548_a2 (p : ℝ × ℝ) : (aProcess p).2 = 1 / 2 + p.2 / (2 * (1 + p.1)) := rfl

theorem p548_b1 (p : ℝ × ℝ) : (bProcess p).1 = p.2 - 1 / 2 := rfl

theorem p548_b2 (p : ℝ × ℝ) : (bProcess p).2 = p.1 + 1 / 2 := rfl

theorem p548_bb (x : ℝ × ℝ) : bProcess (bProcess x) = x := by
  have h1 : (bProcess (bProcess x)).1 = x.1 := by
    rw [p548_b1, p548_b2]; ring
  have h2 : (bProcess (bProcess x)).2 = x.2 := by
    rw [p548_b2, p548_b1]; ring
  exact Prod.ext h1 h2

theorem p548_Orb_A (x : ℝ × ℝ) (h : p548_Orb x) : p548_Orb (aProcess x) := by
  unfold p548_Orb at h ⊢
  exact Relation.ReflTransGen.tail h (Or.inl rfl)

theorem p548_Orb_B (x : ℝ × ℝ) (h : p548_Orb x) : p548_Orb (bProcess x) := by
  unfold p548_Orb at h ⊢
  exact Relation.ReflTransGen.tail h (Or.inr rfl)

theorem p548_Orb_0 : p548_Orb ((0 : ℝ), (1 : ℝ)) := by
  unfold p548_Orb
  exact Relation.ReflTransGen.refl

theorem p548_G_T (p : ℝ × ℝ) (h : p548_G p) : p548_T p := by
  obtain ⟨g1, g2, g3, g4⟩ := h
  exact ⟨g1, by linarith, by linarith, g4⟩

theorem p548_A_G (p : ℝ × ℝ) (h : p548_T p) : p548_G (aProcess p) := by
  obtain ⟨t1, t2, t3, t4⟩ := h
  have hd : 0 < 2 * (1 + p.1) := by linarith
  have k1 : 0 ≤ p.1 / (2 * (1 + p.1)) := div_nonneg t1 hd.le
  have k2 : p.1 / (2 * (1 + p.1)) ≤ 1 / 6 := by
    rw [div_le_iff₀ hd]; linarith
  have k3 : 1 / 6 ≤ p.2 / (2 * (1 + p.1)) := by
    rw [le_div_iff₀ hd]; linarith
  have k4 : p.2 / (2 * (1 + p.1)) ≤ 1 / 2 := by
    rw [div_le_iff₀ hd]; linarith
  have e1 := p548_a1 p
  have e2 := p548_a2 p
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem p548_BG (p : ℝ × ℝ) (h : p548_G p) :
    p548_T (bProcess p) ∧ 1 / 6 ≤ (bProcess p).1 ∧ (bProcess p).2 ≤ 2 / 3 := by
  obtain ⟨g1, g2, g3, g4⟩ := h
  have e1 := p548_b1 p
  have e2 := p548_b2 p
  exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith, by linarith⟩

theorem p548_A_mono (p q : ℝ × ℝ) (hp : p548_T p) (hq : p548_T q) (h1 : p.1 ≤ q.1) (h2 : q.2 ≤ p.2) :
    (aProcess p).1 ≤ (aProcess q).1 ∧ (aProcess q).2 ≤ (aProcess p).2 := by
  obtain ⟨t1, t2, t3, t4⟩ := hp
  obtain ⟨u1, u2, u3, u4⟩ := hq
  have hdp : 0 < 2 * (1 + p.1) := by linarith
  have hdq : 0 < 2 * (1 + q.1) := by linarith
  have k1 : p.1 / (2 * (1 + p.1)) ≤ q.1 / (2 * (1 + q.1)) := by
    rw [div_le_div_iff₀ hdp hdq]; nlinarith
  have hm : q.2 * p.1 ≤ p.2 * q.1 := mul_le_mul h2 h1 t1 (by linarith)
  have k2 : q.2 / (2 * (1 + q.1)) ≤ p.2 / (2 * (1 + p.1)) := by
    rw [div_le_div_iff₀ hdq hdp]; nlinarith
  have e1 := p548_a1 p
  have e2 := p548_a2 p
  have e3 := p548_a1 q
  have e4 := p548_a2 q
  exact ⟨by linarith, by linarith⟩

theorem p548_absdiv (u d : ℝ) (hd : 1 ≤ d) : |u / (2 * d)| ≤ |u| / 2 := by
  have hpos : 0 < 2 * d := by linarith
  have h1 := le_abs_self u
  have h2 := neg_abs_le u
  have h3 : 0 ≤ |u| * (d - 1) := mul_nonneg (abs_nonneg u) (by linarith)
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem p548_Acontr (p q : ℝ × ℝ) (hp : p548_T p) (hq : p548_T q) :
    |(aProcess p).1 - (aProcess q).1| ≤ |p.1 - q.1| / 2 ∧
    |(aProcess p).2 - (aProcess q).2| ≤ (|p.1 - q.1| + |p.2 - q.2|) / 2 := by
  obtain ⟨t1, t2, t3, t4⟩ := hp
  obtain ⟨u1, u2, u3, u4⟩ := hq
  have ha : (1 + p.1) ≠ 0 := by linarith
  have hb : (1 + q.1) ≠ 0 := by linarith
  have hab : 1 ≤ (1 + p.1) * (1 + q.1) := by nlinarith [mul_nonneg t1 u1]
  have e1 : (aProcess p).1 - (aProcess q).1 = (p.1 - q.1) / (2 * ((1 + p.1) * (1 + q.1))) := by
    rw [p548_a1, p548_a1]
    field_simp
    ring
  have e2 : (aProcess p).2 - (aProcess q).2 =
      (p.2 - q.2) / (2 * (1 + p.1)) + (-(q.2 * (p.1 - q.1))) / (2 * ((1 + p.1) * (1 + q.1))) := by
    rw [p548_a2, p548_a2]
    field_simp
    ring
  have c1 := p548_absdiv (p.1 - q.1) ((1 + p.1) * (1 + q.1)) hab
  have c2 := p548_absdiv (p.2 - q.2) (1 + p.1) (by linarith)
  have c3 := p548_absdiv (-(q.2 * (p.1 - q.1))) ((1 + p.1) * (1 + q.1)) hab
  have c4 : |(-(q.2 * (p.1 - q.1)))| ≤ |p.1 - q.1| := by
    rw [abs_neg, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ q.2)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - q.2) (abs_nonneg (p.1 - q.1))]
  constructor
  · rw [e1]; exact c1
  · rw [e2]
    have d2 := abs_le.mp c2
    have d3 := abs_le.mp c3
    rw [abs_le]
    constructor
    · linarith [d2.1, d3.1]
    · linarith [d2.2, d3.2]

theorem p548_aE0 : aProcess ((0 : ℝ), (1 : ℝ)) = ((0 : ℝ), (1 : ℝ)) := by
  have h1 : (aProcess ((0 : ℝ), (1 : ℝ))).1 = 0 := by
    rw [p548_a1]; norm_num
  have h2 : (aProcess ((0 : ℝ), (1 : ℝ))).2 = 1 := by
    rw [p548_a2]; norm_num
  exact Prod.ext h1 h2

theorem p548_bE0 : bProcess ((0 : ℝ), (1 : ℝ)) = ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
  have h1 : (bProcess ((0 : ℝ), (1 : ℝ))).1 = 1 / 2 := by
    rw [p548_b1]; norm_num
  have h2 : (bProcess ((0 : ℝ), (1 : ℝ))).2 = 1 / 2 := by
    rw [p548_b2]; norm_num
  exact Prod.ext h1 h2

theorem p548_baE1 : bProcess (aProcess ((1 / 2 : ℝ), (1 / 2 : ℝ))) = aProcess ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
  have h1 : (bProcess (aProcess ((1 / 2 : ℝ), (1 / 2 : ℝ)))).1 = (aProcess ((1 / 2 : ℝ), (1 / 2 : ℝ))).1 := by
    rw [p548_b1, p548_a2, p548_a1]; norm_num
  have h2 : (bProcess (aProcess ((1 / 2 : ℝ), (1 / 2 : ℝ)))).2 = (aProcess ((1 / 2 : ℝ), (1 / 2 : ℝ))).2 := by
    rw [p548_b2, p548_a1, p548_a2]; norm_num
  exact Prod.ext h1 h2

-- MODULE 1: normal form of orbit points, the orbit lies in T and is a chain for the order (k up, l down)
noncomputable def p548_W : List Bool → ℝ × ℝ
  | [] => ((0 : ℝ), (1 : ℝ))
  | true :: w => aProcess (p548_W w)
  | false :: w => aProcess (bProcess (p548_W w))

theorem p548_W_nil : p548_W [] = ((0 : ℝ), (1 : ℝ)) := rfl

theorem p548_W_t (w : List Bool) : p548_W (true :: w) = aProcess (p548_W w) := rfl

theorem p548_W_f (w : List Bool) : p548_W (false :: w) = aProcess (bProcess (p548_W w)) := rfl

theorem p548_G0 : p548_G ((0 : ℝ), (1 : ℝ)) := by
  show (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 / 6 ∧ (2 / 3 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1
  norm_num

theorem p548_W_G (w : List Bool) : p548_G (p548_W w) := by
  induction w with
  | nil => rw [p548_W_nil]; exact p548_G0
  | cons b u ih =>
    cases b with
    | true => rw [p548_W_t]; exact p548_A_G _ (p548_G_T _ ih)
    | false => rw [p548_W_f]; exact p548_A_G _ (p548_BG _ ih).1

theorem p548_W_chain : ∀ w1 w2 : List Bool,
    ((p548_W w1).1 ≤ (p548_W w2).1 ∧ (p548_W w2).2 ≤ (p548_W w1).2) ∨
    ((p548_W w2).1 ≤ (p548_W w1).1 ∧ (p548_W w1).2 ≤ (p548_W w2).2) := by
  intro w1
  induction w1 with
  | nil =>
    intro w2
    obtain ⟨g1, g2, g3, g4⟩ := p548_W_G w2
    rw [p548_W_nil]
    exact Or.inl ⟨g1, g4⟩
  | cons b u ih =>
    intro w2
    cases w2 with
    | nil =>
      obtain ⟨g1, g2, g3, g4⟩ := p548_W_G (b :: u)
      rw [p548_W_nil]
      exact Or.inr ⟨g1, g4⟩
    | cons c v =>
      have gu := p548_W_G u
      have gv := p548_W_G v
      have tu := p548_G_T _ gu
      have tv := p548_G_T _ gv
      obtain ⟨bu, bu1, bu2⟩ := p548_BG _ gu
      obtain ⟨bv, bv1, bv2⟩ := p548_BG _ gv
      obtain ⟨u1, u2, u3, u4⟩ := gu
      obtain ⟨v1, v2, v3, v4⟩ := gv
      have eu1 := p548_b1 (p548_W u)
      have eu2 := p548_b2 (p548_W u)
      have ev1 := p548_b1 (p548_W v)
      have ev2 := p548_b2 (p548_W v)
      cases b with
      | true =>
        cases c with
        | true =>
          rw [p548_W_t u, p548_W_t v]
          rcases ih v with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (p548_A_mono (p548_W u) (p548_W v) tu tv h1 h2)
          · exact Or.inr (p548_A_mono (p548_W v) (p548_W u) tv tu h1 h2)
        | false =>
          rw [p548_W_t u, p548_W_f v]
          exact Or.inl (p548_A_mono (p548_W u) (bProcess (p548_W v)) tu bv (by linarith) (by linarith))
      | false =>
        cases c with
        | true =>
          rw [p548_W_f u, p548_W_t v]
          exact Or.inr (p548_A_mono (p548_W v) (bProcess (p548_W u)) tv bu (by linarith) (by linarith))
        | false =>
          rw [p548_W_f u, p548_W_f v]
          rcases ih v with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (p548_A_mono (bProcess (p548_W v)) (bProcess (p548_W u)) bv bu
              (by linarith) (by linarith))
          · exact Or.inl (p548_A_mono (bProcess (p548_W u)) (bProcess (p548_W v)) bu bv
              (by linarith) (by linarith))

theorem p548_orbit_form (p : ℝ × ℝ) (h : p548_Orb p) :
    ∃ w : List Bool, p = p548_W w ∨ p = bProcess (p548_W w) := by
  unfold p548_Orb at h
  induction h with
  | refl => exact ⟨[], Or.inl p548_W_nil.symm⟩
  | tail hab hbc ih =>
    obtain ⟨w, hw | hw⟩ := ih
    · rcases hbc with hc | hc
      · exact ⟨true :: w, Or.inl (by rw [hc, hw, p548_W_t])⟩
      · exact ⟨w, Or.inr (by rw [hc, hw])⟩
    · rcases hbc with hc | hc
      · exact ⟨false :: w, Or.inl (by rw [hc, hw, p548_W_f])⟩
      · exact ⟨w, Or.inl (by rw [hc, hw, p548_bb])⟩

theorem p548_orbit_T (p : ℝ × ℝ) (h : p548_Orb p) : p548_T p := by
  obtain ⟨w, hw | hw⟩ := p548_orbit_form p h
  · rw [hw]; exact p548_G_T _ (p548_W_G w)
  · rw [hw]; exact (p548_BG _ (p548_W_G w)).1

theorem p548_orbit_comp (p q : ℝ × ℝ) (hp : p548_Orb p) (hq : p548_Orb q) :
    (p.1 ≤ q.1 ∧ q.2 ≤ p.2) ∨ (q.1 ≤ p.1 ∧ p.2 ≤ q.2) := by
  obtain ⟨w1, h1⟩ := p548_orbit_form p hp
  obtain ⟨w2, h2⟩ := p548_orbit_form q hq
  obtain ⟨a1, a2, a3, a4⟩ := p548_W_G w1
  obtain ⟨c1, c2, c3, c4⟩ := p548_W_G w2
  have e11 := p548_b1 (p548_W w1)
  have e12 := p548_b2 (p548_W w1)
  have e21 := p548_b1 (p548_W w2)
  have e22 := p548_b2 (p548_W w2)
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · rw [h1, h2]; exact p548_W_chain w1 w2
    · rw [h1, h2]; exact Or.inl ⟨by linarith, by linarith⟩
  · rcases h2 with h2 | h2
    · rw [h1, h2]; exact Or.inr ⟨by linarith, by linarith⟩
    · rw [h1, h2]
      rcases p548_W_chain w1 w2 with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩

-- MODULE 2: Q1 by small-step chains inside the orbit and a discrete intermediate value step
def p548_St (δ : ℝ) (x y : ℝ × ℝ) : Prop :=
  p548_Orb x ∧ p548_Orb y ∧ 3 * |x.1 - y.1| + 2 * |x.2 - y.2| ≤ δ

theorem p548_lift (f : ℝ × ℝ → ℝ × ℝ) (r s : ℝ × ℝ → ℝ × ℝ → Prop)
    (h : ∀ a b : ℝ × ℝ, r a b → s (f a) (f b)) (a b : ℝ × ℝ)
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen s (f a) (f b) := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (h _ _ hbc)

theorem p548_symm (r : ℝ × ℝ → ℝ × ℝ → Prop) (hr : ∀ a b : ℝ × ℝ, r a b → r b a) (a b : ℝ × ℝ)
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hr _ _ hbc) ih

theorem p548_St_symm (δ : ℝ) (x y : ℝ × ℝ) (h : p548_St δ x y) : p548_St δ y x := by
  obtain ⟨hx, hy, hd⟩ := h
  refine ⟨hy, hx, ?_⟩
  rw [abs_sub_comm y.1 x.1, abs_sub_comm y.2 x.2]
  exact hd

theorem p548_St_A (δ : ℝ) (x y : ℝ × ℝ) (h : p548_St δ x y) :
    p548_St (5 / 6 * δ) (aProcess x) (aProcess y) := by
  obtain ⟨hx, hy, hd⟩ := h
  obtain ⟨c1, c2⟩ := p548_Acontr x y (p548_orbit_T x hx) (p548_orbit_T y hy)
  have n1 := abs_nonneg (x.1 - y.1)
  have n2 := abs_nonneg (x.2 - y.2)
  exact ⟨p548_Orb_A x hx, p548_Orb_A y hy, by linarith⟩

theorem p548_St_BA (δ : ℝ) (x y : ℝ × ℝ) (h : p548_St δ x y) :
    p548_St (5 / 6 * δ) (bProcess (aProcess x)) (bProcess (aProcess y)) := by
  obtain ⟨hx, hy, hd⟩ := h
  obtain ⟨c1, c2⟩ := p548_Acontr x y (p548_orbit_T x hx) (p548_orbit_T y hy)
  have n1 := abs_nonneg (x.1 - y.1)
  have n2 := abs_nonneg (x.2 - y.2)
  have e1 : (bProcess (aProcess x)).1 - (bProcess (aProcess y)).1 = (aProcess x).2 - (aProcess y).2 := by
    rw [p548_b1, p548_b1]; ring
  have e2 : (bProcess (aProcess x)).2 - (bProcess (aProcess y)).2 = (aProcess x).1 - (aProcess y).1 := by
    rw [p548_b2, p548_b2]; ring
  refine ⟨p548_Orb_B _ (p548_Orb_A x hx), p548_Orb_B _ (p548_Orb_A y hy), ?_⟩
  rw [e1, e2]
  linarith

theorem p548_St0 : p548_St (5 / 2) ((0 : ℝ), (1 : ℝ)) ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
  have h1 : |(0 : ℝ) - 1 / 2| = 1 / 2 := by
    rw [abs_of_nonpos (by norm_num : (0 : ℝ) - 1 / 2 ≤ 0)]; norm_num
  have h2 : |(1 : ℝ) - 1 / 2| = 1 / 2 := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)]; norm_num
  have ho : p548_Orb ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
    rw [← p548_bE0]; exact p548_Orb_B _ p548_Orb_0
  refine ⟨p548_Orb_0, ho, ?_⟩
  show 3 * |(0 : ℝ) - 1 / 2| + 2 * |(1 : ℝ) - 1 / 2| ≤ 5 / 2
  rw [h1, h2]; norm_num

theorem p548_chain (n : ℕ) :
    Relation.ReflTransGen (p548_St ((5 / 6 : ℝ) ^ n * (5 / 2))) ((0 : ℝ), (1 : ℝ)) ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
  induction n with
  | zero =>
    have h := Relation.ReflTransGen.single p548_St0
    have h0 : (5 / 2 : ℝ) = (5 / 6 : ℝ) ^ 0 * (5 / 2) := by norm_num
    rw [h0] at h
    exact h
  | succ n ih =>
    have hA : Relation.ReflTransGen (p548_St (5 / 6 * ((5 / 6 : ℝ) ^ n * (5 / 2))))
        (aProcess ((0 : ℝ), (1 : ℝ))) (aProcess ((1 / 2 : ℝ), (1 / 2 : ℝ))) :=
      p548_lift aProcess _ _ (fun a b h => p548_St_A _ a b h) _ _ ih
    have hB : Relation.ReflTransGen (p548_St (5 / 6 * ((5 / 6 : ℝ) ^ n * (5 / 2))))
        (bProcess (aProcess ((0 : ℝ), (1 : ℝ)))) (bProcess (aProcess ((1 / 2 : ℝ), (1 / 2 : ℝ)))) :=
      p548_lift (fun z => bProcess (aProcess z)) _ _ (fun a b h => p548_St_BA _ a b h) _ _ ih
    rw [p548_aE0] at hA
    rw [p548_aE0, p548_bE0, p548_baE1] at hB
    have hδ : (5 / 6 : ℝ) ^ (n + 1) * (5 / 2) = 5 / 6 * ((5 / 6 : ℝ) ^ n * (5 / 2)) := by
      rw [pow_succ]; ring
    have key := Relation.ReflTransGen.trans hA (p548_symm _ (fun a b h => p548_St_symm _ a b h) _ _ hB)
    rw [← hδ] at key
    exact key

theorem p548_ivt (ρ δ : ℝ) (hρ : 0 ≤ ρ) (p q : ℝ × ℝ) (h : Relation.ReflTransGen (p548_St δ) p q) :
    0 < p.2 - ρ * p.1 → q.2 - ρ * q.1 ≤ 0 →
    ∃ y : ℝ × ℝ, p548_Orb y ∧ -((ρ + 1) * δ) ≤ y.2 - ρ * y.1 ∧ y.2 - ρ * y.1 ≤ 0 := by
  induction h with
  | refl =>
    intro h1 h2
    exact absurd h1 (not_lt.mpr h2)
  | @tail b c hab hbc ih =>
    intro h1 h2
    by_cases hb : 0 < b.2 - ρ * b.1
    · obtain ⟨hob, hoc, hd⟩ := hbc
      refine ⟨c, hoc, ?_, h2⟩
      have k1 := neg_abs_le (b.1 - c.1)
      have k2 := le_abs_self (b.2 - c.2)
      have n1 := abs_nonneg (b.1 - c.1)
      have n2 := abs_nonneg (b.2 - c.2)
      have m1 : ρ * (-|b.1 - c.1|) ≤ ρ * (b.1 - c.1) := mul_le_mul_of_nonneg_left k1 hρ
      have m2 : ρ * |b.1 - c.1| ≤ ρ * δ := mul_le_mul_of_nonneg_left (by linarith) hρ
      linarith
    · exact ih h1 (not_lt.mp hb)

theorem p548_Q1r (ρ : ℝ) (hρ : 1 ≤ ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : ℝ × ℝ, p548_Orb p ∧ p.1 ≠ 0 ∧ |p.2 / p.1 - ρ| < ε := by
  have hρ0 : 0 < ρ := by linarith
  have hD : 0 < 5 * ρ * (ρ + 1) := mul_pos (mul_pos (by norm_num) hρ0) (by linarith)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hD) (by norm_num : (5 / 6 : ℝ) < 1)
  have hn' : (5 / 6 : ℝ) ^ n * (5 * ρ * (ρ + 1)) < ε := (lt_div_iff₀ hD).mp hn
  have hg : 0 ≤ (5 / 6 : ℝ) ^ n := pow_nonneg (by norm_num) n
  obtain ⟨y, hy, hlo, hhi⟩ := p548_ivt ρ ((5 / 6 : ℝ) ^ n * (5 / 2)) hρ0.le _ _ (p548_chain n)
    (by show (0 : ℝ) < (1 : ℝ) - ρ * (0 : ℝ); norm_num)
    (by show (1 / 2 : ℝ) - ρ * (1 / 2 : ℝ) ≤ 0; linarith)
  obtain ⟨t1, t2, t3, t4⟩ := p548_orbit_T y hy
  have hy1 : 0 < y.1 := by
    by_contra hc
    have h0 : y.1 = 0 := le_antisymm (not_lt.mp hc) t1
    rw [h0] at hhi
    linarith
  refine ⟨y, hy, ne_of_gt hy1, ?_⟩
  have hη0 : 0 ≤ (ρ + 1) * ((5 / 6 : ℝ) ^ n * (5 / 2)) := mul_nonneg (by linarith) (mul_nonneg hg (by norm_num))
  have e1 : (ρ + 1) * ((5 / 6 : ℝ) ^ n * (5 / 2)) * (2 * ρ) < ε := by linarith
  have h1y : 1 ≤ 2 * ρ * y.1 := by linarith
  have e2 : (ρ + 1) * ((5 / 6 : ℝ) ^ n * (5 / 2)) * 1 ≤ (ρ + 1) * ((5 / 6 : ℝ) ^ n * (5 / 2)) * (2 * ρ * y.1) :=
    mul_le_mul_of_nonneg_left h1y hη0
  have e3 : (ρ + 1) * ((5 / 6 : ℝ) ^ n * (5 / 2)) * (2 * ρ) * y.1 < ε * y.1 := mul_lt_mul_of_pos_right e1 hy1
  have e4 : (ρ + 1) * ((5 / 6 : ℝ) ^ n * (5 / 2)) < ε * y.1 := by linarith
  have u1 : ρ - ε < y.2 / y.1 := by
    rw [lt_div_iff₀ hy1]; linarith
  have u2 : y.2 / y.1 ≤ ρ := by
    rw [div_le_iff₀ hy1]; linarith
  rw [abs_lt]
  constructor
  · linarith
  · linarith

theorem p548_Q1 : ∀ r : ℕ, 0 < r → ∀ ε : ℝ, 0 < ε →
      ∃ p : ℝ × ℝ,
        Relation.ReflTransGen
          (fun x y : ℝ × ℝ => y = aProcess x ∨ y = bProcess x)
          (0, 1) p ∧
        p.1 ≠ 0 ∧ |p.2 / p.1 - (r : ℝ)| < ε := by
  intro r hr ε hε
  have hr1 : 1 ≤ r := hr
  have hρ : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  exact p548_Q1r (r : ℝ) hρ ε hε

-- MODULE 3: Q2 - closures of the ε-sets: inside a compact box, on the line l = ρ k, pairwise comparable
def p548_Se (ρ ε : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | p548_Orb p ∧ p.1 ≠ 0 ∧ |p.2 / p.1 - ρ| < ε}

def p548_K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 2 : ℝ) 1

theorem p548_K_compact : IsCompact p548_K := by
  unfold p548_K
  exact IsCompact.prod isCompact_Icc isCompact_Icc

theorem p548_K_closed : IsClosed p548_K := by
  unfold p548_K
  exact IsClosed.prod isClosed_Icc isClosed_Icc

theorem p548_Se_orb (ρ ε : ℝ) (p : ℝ × ℝ) (hp : p ∈ p548_Se ρ ε) : p548_Orb p := by
  obtain ⟨ho, _, _⟩ := hp
  exact ho

theorem p548_Se_mono (ρ ε ε' : ℝ) (h : ε ≤ ε') : p548_Se ρ ε ⊆ p548_Se ρ ε' := by
  intro p hp
  obtain ⟨ho, hne, ha⟩ := hp
  exact ⟨ho, hne, lt_of_lt_of_le ha h⟩

theorem p548_Se_sub_K (ρ ε : ℝ) : p548_Se ρ ε ⊆ p548_K := by
  intro p hp
  obtain ⟨t1, t2, t3, t4⟩ := p548_orbit_T p (p548_Se_orb ρ ε p hp)
  unfold p548_K
  exact Set.mem_prod.mpr ⟨Set.mem_Icc.mpr ⟨t1, t2⟩, Set.mem_Icc.mpr ⟨t3, t4⟩⟩

theorem p548_cl_sub_K (ρ ε : ℝ) : closure (p548_Se ρ ε) ⊆ p548_K :=
  closure_minimal (p548_Se_sub_K ρ ε) p548_K_closed

theorem p548_Se_line (ρ ε : ℝ) (hε : 0 < ε) (p : ℝ × ℝ) (hp : p ∈ p548_Se ρ ε) :
    p.2 - ρ * p.1 ≤ ε ∧ -ε ≤ p.2 - ρ * p.1 := by
  obtain ⟨ho, hne, ha⟩ := hp
  obtain ⟨t1, t2, t3, t4⟩ := p548_orbit_T p ho
  have hp1 : 0 < p.1 := lt_of_le_of_ne t1 (Ne.symm hne)
  obtain ⟨ha1, ha2⟩ := abs_lt.mp ha
  have u1 : p.2 / p.1 < ρ + ε := by linarith
  have u2 : ρ - ε < p.2 / p.1 := by linarith
  rw [div_lt_iff₀ hp1] at u1
  rw [lt_div_iff₀ hp1] at u2
  have u3 : ε * p.1 ≤ ε * 1 := mul_le_mul_of_nonneg_left (by linarith) hε.le
  constructor
  · linarith
  · linarith

theorem p548_cl_line (ρ ε : ℝ) (hε : 0 < ε) (q : ℝ × ℝ) (hq : q ∈ closure (p548_Se ρ ε)) :
    q.2 - ρ * q.1 ≤ ε ∧ -ε ≤ q.2 - ρ * q.1 := by
  have cf : Continuous (fun x : ℝ × ℝ => x.2 - ρ * x.1) := by
    fun_prop
  have hc1 : IsClosed {x : ℝ × ℝ | x.2 - ρ * x.1 ≤ ε} := isClosed_le cf continuous_const
  have hc2 : IsClosed {x : ℝ × ℝ | -ε ≤ x.2 - ρ * x.1} := isClosed_le continuous_const cf
  have s1 : p548_Se ρ ε ⊆ {x : ℝ × ℝ | x.2 - ρ * x.1 ≤ ε} := fun p hp => (p548_Se_line ρ ε hε p hp).1
  have s2 : p548_Se ρ ε ⊆ {x : ℝ × ℝ | -ε ≤ x.2 - ρ * x.1} := fun p hp => (p548_Se_line ρ ε hε p hp).2
  have m1 : q ∈ {x : ℝ × ℝ | x.2 - ρ * x.1 ≤ ε} := closure_minimal s1 hc1 hq
  have m2 : q ∈ {x : ℝ × ℝ | -ε ≤ x.2 - ρ * x.1} := closure_minimal s2 hc2 hq
  exact ⟨m1, m2⟩

theorem p548_cl_eq (ρ : ℝ) (q : ℝ × ℝ) (h : ∀ ε : ℝ, 0 < ε → q ∈ closure (p548_Se ρ ε)) :
    q.2 = ρ * q.1 := by
  rcases lt_trichotomy q.2 (ρ * q.1) with hlt | heq | hgt
  · have k := (p548_cl_line ρ ((ρ * q.1 - q.2) / 2) (by linarith) q (h _ (by linarith))).2
    linarith
  · exact heq
  · have k := (p548_cl_line ρ ((q.2 - ρ * q.1) / 2) (by linarith) q (h _ (by linarith))).1
    linarith

theorem p548_cl_comp (s t : Set (ℝ × ℝ)) (hs : ∀ p : ℝ × ℝ, p ∈ s → p548_Orb p)
    (ht : ∀ p : ℝ × ℝ, p ∈ t → p548_Orb p) (q q' : ℝ × ℝ) (hq : q ∈ closure s) (hq' : q' ∈ closure t) :
    (q.1 ≤ q'.1 ∧ q'.2 ≤ q.2) ∨ (q'.1 ≤ q.1 ∧ q.2 ≤ q'.2) := by
  have hmem : (q, q') ∈ closure (s ×ˢ t) := by
    rw [closure_prod_eq]
    exact Set.mk_mem_prod hq hq'
  have f11 : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1.1) := by
    fun_prop
  have f12 : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1.2) := by
    fun_prop
  have f21 : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.1) := by
    fun_prop
  have f22 : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.2) := by
    fun_prop
  have hA : IsClosed {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.1 ≤ z.2.1} := isClosed_le f11 f21
  have hB : IsClosed {z : (ℝ × ℝ) × (ℝ × ℝ) | z.2.2 ≤ z.1.2} := isClosed_le f22 f12
  have hC : IsClosed {z : (ℝ × ℝ) × (ℝ × ℝ) | z.2.1 ≤ z.1.1} := isClosed_le f21 f11
  have hD : IsClosed {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.2 ≤ z.2.2} := isClosed_le f12 f22
  have hcl : IsClosed (({z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.1 ≤ z.2.1} ∩ {z : (ℝ × ℝ) × (ℝ × ℝ) | z.2.2 ≤ z.1.2}) ∪
      ({z : (ℝ × ℝ) × (ℝ × ℝ) | z.2.1 ≤ z.1.1} ∩ {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.2 ≤ z.2.2})) :=
    IsClosed.union (IsClosed.inter hA hB) (IsClosed.inter hC hD)
  have hsub : s ×ˢ t ⊆ (({z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.1 ≤ z.2.1} ∩ {z : (ℝ × ℝ) × (ℝ × ℝ) | z.2.2 ≤ z.1.2}) ∪
      ({z : (ℝ × ℝ) × (ℝ × ℝ) | z.2.1 ≤ z.1.1} ∩ {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.2 ≤ z.2.2})) := by
    intro z hz
    obtain ⟨h1, h2⟩ := Set.mem_prod.mp hz
    rcases p548_orbit_comp z.1 z.2 (hs _ h1) (ht _ h2) with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact Set.mem_union_left _ (Set.mem_inter k1 k2)
    · exact Set.mem_union_right _ (Set.mem_inter k1 k2)
  have hfin := closure_minimal hsub hcl hmem
  rcases hfin with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact Or.inl ⟨k1, k2⟩
  · exact Or.inr ⟨k1, k2⟩

theorem p548_unique (ρ : ℝ) (hρ : 1 ≤ ρ) (q q' : ℝ × ℝ)
    (h : ∀ ε : ℝ, 0 < ε → q ∈ closure (p548_Se ρ ε))
    (h' : ∀ ε : ℝ, 0 < ε → q' ∈ closure (p548_Se ρ ε)) : q' = q := by
  have e := p548_cl_eq ρ q h
  have e' := p548_cl_eq ρ q' h'
  have c := p548_cl_comp (p548_Se ρ 1) (p548_Se ρ 1) (p548_Se_orb ρ 1) (p548_Se_orb ρ 1) q q'
    (h 1 one_pos) (h' 1 one_pos)
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hk : q'.1 = q.1 := by
    rcases c with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · have c3 : ρ * q'.1 ≤ ρ * q.1 := by linarith
      have c4 := le_of_mul_le_mul_left c3 hρ0
      linarith
    · have c3 : ρ * q.1 ≤ ρ * q'.1 := by linarith
      have c4 := le_of_mul_le_mul_left c3 hρ0
      linarith
  have hl : q'.2 = q.2 := by
    rw [e', e, hk]
  exact Prod.ext hk hl

theorem p548_exist (ρ : ℝ) (hQ : ∀ ε : ℝ, 0 < ε → (p548_Se ρ ε).Nonempty) :
    ∃ q : ℝ × ℝ, ∀ ε : ℝ, 0 < ε → q ∈ closure (p548_Se ρ ε) := by
  have htd : ∀ i : ℕ, closure (p548_Se ρ (1 / (((i + 1 : ℕ) : ℝ) + 1))) ⊆ closure (p548_Se ρ (1 / ((i : ℝ) + 1))) := by
    intro i
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hle : (1 : ℝ) / (((i + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
      apply one_div_le_one_div_of_le
      · linarith
      · push_cast; linarith
    exact closure_mono (p548_Se_mono ρ _ _ hle)
  have htn : ∀ i : ℕ, (closure (p548_Se ρ (1 / ((i : ℝ) + 1)))).Nonempty := by
    intro i
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hpos : (0 : ℝ) < 1 / ((i : ℝ) + 1) := one_div_pos.mpr (by linarith)
    exact Set.Nonempty.mono subset_closure (hQ _ hpos)
  have ht0 : IsCompact (closure (p548_Se ρ (1 / (((0 : ℕ) : ℝ) + 1)))) :=
    IsCompact.of_isClosed_subset p548_K_compact isClosed_closure (p548_cl_sub_K ρ _)
  have hne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i : ℕ => closure (p548_Se ρ (1 / ((i : ℝ) + 1)))) htd htn ht0 (fun i => isClosed_closure)
  obtain ⟨q, hq⟩ := hne
  refine ⟨q, fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hqn : q ∈ closure (p548_Se ρ (1 / ((n : ℝ) + 1))) := Set.mem_iInter.mp hq n
  exact closure_mono (p548_Se_mono ρ _ _ hn.le) hqn

theorem p548_Q2 (r : ℕ) (hr : 0 < r) : ∃! q : ℝ × ℝ, ∀ ε : ℝ, 0 < ε →
      q ∈ closure {p : ℝ × ℝ |
        Relation.ReflTransGen
          (fun x y : ℝ × ℝ => y = aProcess x ∨ y = bProcess x)
          (0, 1) p ∧
        p.1 ≠ 0 ∧ |p.2 / p.1 - (r : ℝ)| < ε} := by
  have hr1 : 1 ≤ r := hr
  have hρ : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hQ : ∀ ε : ℝ, 0 < ε → (p548_Se (r : ℝ) ε).Nonempty := by
    intro ε hε
    obtain ⟨p, h1, h2, h3⟩ := p548_Q1r (r : ℝ) hρ ε hε
    exact ⟨p, h1, h2, h3⟩
  obtain ⟨q, hq⟩ := p548_exist (r : ℝ) hQ
  exact ExistsUnique.intro q hq (fun y hy => p548_unique (r : ℝ) hρ q y hq hy)

end Mo426102Corrected

open OMA.S_mo_426102 Mo426102Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_426102.main := by
  exact ⟨p548_Q1, fun r hr => p548_Q2 r hr⟩
