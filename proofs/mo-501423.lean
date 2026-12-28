import OMAStatements.S_mo_501423

import Mathlib

/-!
# MO 501423: stacked regular tetrahedra - distinct barycenters, dense barycenters

Stacking over a face replaces the opposite vertex a by (2/3)(a+b+c+d) − (5/3)a, and conversely; so the reachable tetrahedra
are the images of T₀ under words in four such moves, and an affine bijection carries everything to the model tetrahedron
(1,0,0), (0,1,0), (0,0,1), (1,1,1). Conjecture 1: along a reduced word of length k the coordinates times 3^k are integers
with coordinate sum not divisible by 3, so the barycenter of T₀ does not recur. Conjecture 2: the closure C of the model
barycenters is invariant under the four face reflections; a product of two of them is a rotation about an edge by an
angle with cosine −7/9, of infinite order (Niven), so C is invariant under the half-turn about each edge; half-turns about
opposite edges give a translation, and the closed group of translations preserving C is then all of ℝ³.
-/

namespace Mo501423Corrected
open OMA.S_mo_501423

noncomputable def p507_mv {V : Type*} [AddCommGroup V] [Module ℝ V] (i : Fin 4) (t : Fin 4 → V) : Fin 4 → V :=
  fun j => if j = i then (2 / 3 : ℝ) • (t 0 + t 1 + t 2 + t 3) - (5 / 3 : ℝ) • t i else t j

noncomputable def p507_run {V : Type*} [AddCommGroup V] [Module ℝ V] : List (Fin 4) → (Fin 4 → V) → Fin 4 → V
  | [], t => t
  | i :: w, t => p507_mv i (p507_run w t)

def p507_red : List (Fin 4) → Prop
  | [] => True
  | [_] => True
  | i :: l :: r => i ≠ l ∧ p507_red (l :: r)

def p507_aff {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] (f : V → W) : Prop :=
  ∀ a b c d e : V, f ((2 / 3 : ℝ) • (a + b + c + d) - (5 / 3 : ℝ) • e) =
    (2 / 3 : ℝ) • (f a + f b + f c + f d) - (5 / 3 : ℝ) • f e

def p507_m0 : Fin 4 → ℝ × ℝ × ℝ := ![(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]

def p507_c0 : Fin 4 → ℝ := fun j => (p507_m0 j).1

theorem p507_m0_0 : p507_m0 0 = (1, 0, 0) := rfl

theorem p507_m0_1 : p507_m0 1 = (0, 1, 0) := rfl

theorem p507_m0_2 : p507_m0 2 = (0, 0, 1) := rfl

theorem p507_m0_3 : p507_m0 3 = (1, 1, 1) := rfl

theorem p507_fin4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

theorem p507_mv_0_0 {V : Type*} [AddCommGroup V] [Module ℝ V] (t : Fin 4 → V) :
    p507_mv 0 t 0 = (2 / 3 : ℝ) • (t 0 + t 1 + t 2 + t 3) - (5 / 3 : ℝ) • t 0 := rfl

theorem p507_mv_0_1 {V : Type*} [AddCommGroup V] [Module ℝ V] (t : Fin 4 → V) :
    p507_mv 0 t 1 = t 1 := rfl

theorem p507_mv_0_2 {V : Type*} [AddCommGroup V] [Module ℝ V] (t : Fin 4 → V) :
    p507_mv 0 t 2 = t 2 := rfl

theorem p507_mv_0_3 {V : Type*} [AddCommGroup V] [Module ℝ V] (t : Fin 4 → V) :
    p507_mv 0 t 3 = t 3 := rfl

theorem p507_mv_1_0 {V : Type*} [AddCommGroup V] [Module ℝ V] (t : Fin 4 → V) :
    p507_mv 1 t 0 = t 0 := rfl

theorem p507_mv_1_1 {V : Type*} [AddCommGroup V] [Module ℝ V] (t : Fin 4 → V) :
    p507_mv 1 t 1 = (2 / 3 : ℝ) • (t 0 + t 1 + t 2 + t 3) - (5 / 3 : ℝ) • t 1 := rfl

theorem p507_mv_1_2 {V : Type*} [AddCommGroup V] [Module ℝ V] (t : Fin 4 → V) :
    p507_mv 1 t 2 = t 2 := rfl

theorem p507_mv_1_3 {V : Type*} [AddCommGroup V] [Module ℝ V] (t : Fin 4 → V) :
    p507_mv 1 t 3 = t 3 := rfl

theorem p507_mv_2_0 {V : Type*} [AddCommGroup V] [Module ℝ V] (t : Fin 4 → V) :
    p507_mv 2 t 0 = t 0 := rfl

theorem p507_mv_2_1 {V : Type*} [AddCommGroup V] [Module ℝ V] (t : Fin 4 → V) :
    p507_mv 2 t 1 = t 1 := rfl

theorem p507_mv_2_2 {V : Type*} [AddCommGroup V] [Module ℝ V] (t : Fin 4 → V) :
    p507_mv 2 t 2 = (2 / 3 : ℝ) • (t 0 + t 1 + t 2 + t 3) - (5 / 3 : ℝ) • t 2 := rfl

theorem p507_mv_2_3 {V : Type*} [AddCommGroup V] [Module ℝ V] (t : Fin 4 → V) :
    p507_mv 2 t 3 = t 3 := rfl

theorem p507_mv_3_0 {V : Type*} [AddCommGroup V] [Module ℝ V] (t : Fin 4 → V) :
    p507_mv 3 t 0 = t 0 := rfl

theorem p507_mv_3_1 {V : Type*} [AddCommGroup V] [Module ℝ V] (t : Fin 4 → V) :
    p507_mv 3 t 1 = t 1 := rfl

theorem p507_mv_3_2 {V : Type*} [AddCommGroup V] [Module ℝ V] (t : Fin 4 → V) :
    p507_mv 3 t 2 = t 2 := rfl

theorem p507_mv_3_3 {V : Type*} [AddCommGroup V] [Module ℝ V] (t : Fin 4 → V) :
    p507_mv 3 t 3 = (2 / 3 : ℝ) • (t 0 + t 1 + t 2 + t 3) - (5 / 3 : ℝ) • t 3 := rfl

theorem p507_mv_same {V : Type*} [AddCommGroup V] [Module ℝ V] (i : Fin 4) (t : Fin 4 → V) :
    p507_mv i t i = (2 / 3 : ℝ) • (t 0 + t 1 + t 2 + t 3) - (5 / 3 : ℝ) • t i := by
  unfold p507_mv
  exact if_pos rfl

theorem p507_mv_other {V : Type*} [AddCommGroup V] [Module ℝ V] (i j : Fin 4) (t : Fin 4 → V) (h : j ≠ i) :
    p507_mv i t j = t j := by
  unfold p507_mv
  exact if_neg h

theorem p507_mv_nat {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] (f : V → W)
    (hf : p507_aff f) (i : Fin 4) (t : Fin 4 → V) :
    p507_mv i (fun j => f (t j)) = fun j => f (p507_mv i t j) := by
  funext j
  by_cases h : j = i
  · subst h
    rw [p507_mv_same, p507_mv_same]
    exact (hf _ _ _ _ _).symm
  · rw [p507_mv_other _ _ _ h, p507_mv_other _ _ _ h]

theorem p507_run_nat {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] (f : V → W)
    (hf : p507_aff f) (w : List (Fin 4)) (t : Fin 4 → V) :
    p507_run w (fun j => f (t j)) = fun j => f (p507_run w t j) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    show p507_mv i (p507_run w (fun j => f (t j))) = fun j => f (p507_mv i (p507_run w t) j)
    rw [ih, p507_mv_nat f hf]

theorem p507_run_append {V : Type*} [AddCommGroup V] [Module ℝ V] (w v : List (Fin 4)) (t : Fin 4 → V) :
    p507_run (w ++ v) t = p507_run w (p507_run v t) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    show p507_mv i (p507_run (w ++ v) t) = p507_mv i (p507_run w (p507_run v t))
    rw [ih]

theorem p507_mv_mv {V : Type*} [AddCommGroup V] [Module ℝ V] (i : Fin 4) (t : Fin 4 → V) :
    p507_mv i (p507_mv i t) = t := by
  funext j
  rcases p507_fin4 i with rfl | rfl | rfl | rfl <;> rcases p507_fin4 j with rfl | rfl | rfl | rfl <;>
    simp only [p507_mv_0_0, p507_mv_0_1, p507_mv_0_2, p507_mv_0_3,
      p507_mv_1_0, p507_mv_1_1, p507_mv_1_2, p507_mv_1_3,
      p507_mv_2_0, p507_mv_2_1, p507_mv_2_2, p507_mv_2_3,
      p507_mv_3_0, p507_mv_3_1, p507_mv_3_2, p507_mv_3_3] <;> module

theorem p507_red_tail (i : Fin 4) (r : List (Fin 4)) (h : p507_red (i :: r)) : p507_red r := by
  cases r with
  | nil => trivial
  | cons l r => exact h.2

theorem p507_reduce {V : Type*} [AddCommGroup V] [Module ℝ V] (w : List (Fin 4)) :
    ∃ r, p507_red r ∧ ∀ t : Fin 4 → V, p507_run r t = p507_run w t := by
  induction w with
  | nil => exact ⟨[], trivial, fun t => rfl⟩
  | cons i w ih =>
    obtain ⟨r, hr, hrw⟩ := ih
    cases r with
    | nil =>
      refine ⟨[i], trivial, fun t => ?_⟩
      show p507_mv i (p507_run [] t) = p507_mv i (p507_run w t)
      rw [hrw t]
    | cons l r =>
      by_cases h : i = l
      · subst h
        refine ⟨r, p507_red_tail i r hr, fun t => ?_⟩
        show p507_run r t = p507_mv i (p507_run w t)
        rw [← hrw t]
        show p507_run r t = p507_mv i (p507_mv i (p507_run r t))
        rw [p507_mv_mv]
      · refine ⟨i :: l :: r, ⟨h, hr⟩, fun t => ?_⟩
        show p507_mv i (p507_run (l :: r) t) = p507_mv i (p507_run w t)
        rw [hrw t]

theorem p507_val (r : List (Fin 4)) : p507_red r → ∃ a b c d : ℤ,
    (p507_run r p507_c0 0 * 3 ^ r.length = (a : ℝ) ∧ p507_run r p507_c0 1 * 3 ^ r.length = (b : ℝ) ∧
      p507_run r p507_c0 2 * 3 ^ r.length = (c : ℝ) ∧ p507_run r p507_c0 3 * 3 ^ r.length = (d : ℝ)) ∧
    ((p507_red (0 :: r) → ¬ (3 ∣ 2 * (a + b + c + d) - 5 * a)) ∧ (p507_red (1 :: r) → ¬ (3 ∣ 2 * (a + b + c + d) - 5 * b)) ∧
      (p507_red (2 :: r) → ¬ (3 ∣ 2 * (a + b + c + d) - 5 * c)) ∧ (p507_red (3 :: r) → ¬ (3 ∣ 2 * (a + b + c + d) - 5 * d))) ∧
    (r ≠ [] → ¬ (3 ∣ a + b + c + d)) := by
  induction r with
  | nil =>
    intro _
    refine ⟨1, 0, 0, 1, ⟨?_, ?_, ?_, ?_⟩, ⟨fun _ => by decide, fun _ => by decide, fun _ => by decide, fun _ => by decide⟩,
      fun h => absurd rfl h⟩
    · show (p507_m0 0).1 * 3 ^ 0 = ((1 : ℤ) : ℝ)
      rw [p507_m0_0]; norm_num
    · show (p507_m0 1).1 * 3 ^ 0 = ((0 : ℤ) : ℝ)
      rw [p507_m0_1]; norm_num
    · show (p507_m0 2).1 * 3 ^ 0 = ((0 : ℤ) : ℝ)
      rw [p507_m0_2]; norm_num
    · show (p507_m0 3).1 * 3 ^ 0 = ((1 : ℤ) : ℝ)
      rw [p507_m0_3]; norm_num
  | cons i r ih =>
    intro hred
    obtain ⟨a, b, c, d, ⟨ha, hb, hc, hd⟩, ⟨h0, h1, h2, h3⟩, _⟩ := ih (p507_red_tail i r hred)
    have hrun : p507_run (i :: r) p507_c0 = p507_mv i (p507_run r p507_c0) := rfl
    rw [hrun, List.length_cons, pow_succ]
    rcases p507_fin4 i with rfl | rfl | rfl | rfl
    · have hx := h0 hred
      refine ⟨2 * (a + b + c + d) - 5 * a, 3 * b, 3 * c, 3 * d, ⟨?_, ?_, ?_, ?_⟩,
        ⟨fun h => absurd rfl h.1, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩, fun _ => by omega⟩
      · rw [p507_mv_0_0, smul_eq_mul, smul_eq_mul]; push_cast; linear_combination 2 * (ha + hb + hc + hd) - 5 * ha
      · rw [p507_mv_0_1]; push_cast; linear_combination 3 * hb
      · rw [p507_mv_0_2]; push_cast; linear_combination 3 * hc
      · rw [p507_mv_0_3]; push_cast; linear_combination 3 * hd
    · have hx := h1 hred
      refine ⟨3 * a, 2 * (a + b + c + d) - 5 * b, 3 * c, 3 * d, ⟨?_, ?_, ?_, ?_⟩,
        ⟨fun _ => by omega, fun h => absurd rfl h.1, fun _ => by omega, fun _ => by omega⟩, fun _ => by omega⟩
      · rw [p507_mv_1_0]; push_cast; linear_combination 3 * ha
      · rw [p507_mv_1_1, smul_eq_mul, smul_eq_mul]; push_cast; linear_combination 2 * (ha + hb + hc + hd) - 5 * hb
      · rw [p507_mv_1_2]; push_cast; linear_combination 3 * hc
      · rw [p507_mv_1_3]; push_cast; linear_combination 3 * hd
    · have hx := h2 hred
      refine ⟨3 * a, 3 * b, 2 * (a + b + c + d) - 5 * c, 3 * d, ⟨?_, ?_, ?_, ?_⟩,
        ⟨fun _ => by omega, fun _ => by omega, fun h => absurd rfl h.1, fun _ => by omega⟩, fun _ => by omega⟩
      · rw [p507_mv_2_0]; push_cast; linear_combination 3 * ha
      · rw [p507_mv_2_1]; push_cast; linear_combination 3 * hb
      · rw [p507_mv_2_2, smul_eq_mul, smul_eq_mul]; push_cast; linear_combination 2 * (ha + hb + hc + hd) - 5 * hc
      · rw [p507_mv_2_3]; push_cast; linear_combination 3 * hd
    · have hx := h3 hred
      refine ⟨3 * a, 3 * b, 3 * c, 2 * (a + b + c + d) - 5 * d, ⟨?_, ?_, ?_, ?_⟩,
        ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun h => absurd rfl h.1⟩, fun _ => by omega⟩
      · rw [p507_mv_3_0]; push_cast; linear_combination 3 * ha
      · rw [p507_mv_3_1]; push_cast; linear_combination 3 * hb
      · rw [p507_mv_3_2]; push_cast; linear_combination 3 * hc
      · rw [p507_mv_3_3, smul_eq_mul, smul_eq_mul]; push_cast; linear_combination 2 * (ha + hb + hc + hd) - 5 * hd

theorem p507_sum_ne (i : Fin 4) (r : List (Fin 4)) (h : p507_red (i :: r)) :
    p507_run (i :: r) p507_c0 0 + p507_run (i :: r) p507_c0 1 + p507_run (i :: r) p507_c0 2
      + p507_run (i :: r) p507_c0 3 ≠ 2 := by
  obtain ⟨a, b, c, d, ⟨ha, hb, hc, hd⟩, _, hN⟩ := p507_val (i :: r) h
  intro hsum
  apply hN (List.cons_ne_nil i r)
  rw [List.length_cons] at ha hb hc hd
  have e : ((a + b + c + d : ℤ) : ℝ) = ((2 * 3 ^ (r.length + 1) : ℤ) : ℝ) := by
    push_cast
    rw [← ha, ← hb, ← hc, ← hd, ← add_mul, ← add_mul, ← add_mul, hsum]
  have e' : a + b + c + d = 2 * 3 ^ (r.length + 1) := by exact_mod_cast e
  exact ⟨2 * 3 ^ r.length, by rw [e']; ring⟩

theorem p507_inn (u v : P3) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ‖u - v‖ = 1) : inner ℝ u v = 1 / 2 := by
  have h := norm_sub_sq_real u v
  rw [hu, hv, huv] at h
  linarith

theorem p507_frame (o p q r : P3) (h1 : dist p o = 1) (h2 : dist q o = 1) (h3 : dist r o = 1)
    (h4 : dist p q = 1) (h5 : dist p r = 1) (h6 : dist q r = 1) (a b c : ℝ) :
    ‖a • (p - o) + b • (q - o) + c • (r - o)‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + a * b + a * c + b * c := by
  have hu : ‖p - o‖ = 1 := by rw [← dist_eq_norm]; exact h1
  have hv : ‖q - o‖ = 1 := by rw [← dist_eq_norm]; exact h2
  have hw : ‖r - o‖ = 1 := by rw [← dist_eq_norm]; exact h3
  have huv : inner ℝ (p - o) (q - o) = 1 / 2 :=
    p507_inn _ _ hu hv (by rw [sub_sub_sub_cancel_right, ← dist_eq_norm]; exact h4)
  have huw : inner ℝ (p - o) (r - o) = 1 / 2 :=
    p507_inn _ _ hu hw (by rw [sub_sub_sub_cancel_right, ← dist_eq_norm]; exact h5)
  have hvw : inner ℝ (q - o) (r - o) = 1 / 2 :=
    p507_inn _ _ hv hw (by rw [sub_sub_sub_cancel_right, ← dist_eq_norm]; exact h6)
  have hvu : inner ℝ (q - o) (p - o) = 1 / 2 := by rw [real_inner_comm]; exact huv
  have hwu : inner ℝ (r - o) (p - o) = 1 / 2 := by rw [real_inner_comm]; exact huw
  have hwv : inner ℝ (r - o) (q - o) = 1 / 2 := by rw [real_inner_comm]; exact hvw
  have huu : inner ℝ (p - o) (p - o) = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvv : inner ℝ (q - o) (q - o) = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hww : inner ℝ (r - o) (r - o) = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, huv, huw, hvw, hvu, hwu, hwv,
    huu, hvv, hww]
  ring

theorem p507_span (o p q r : P3) (h1 : dist p o = 1) (h2 : dist q o = 1) (h3 : dist r o = 1)
    (h4 : dist p q = 1) (h5 : dist p r = 1) (h6 : dist q r = 1) (y : P3) :
    ∃ a b c : ℝ, y = o + a • (p - o) + b • (q - o) + c • (r - o) := by
  have hq := p507_frame o p q r h1 h2 h3 h4 h5 h6
  have hli : LinearIndependent ℝ ![p - o, q - o, r - o] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    change g 0 • (p - o) + g 1 • (q - o) + g 2 • (r - o) = 0 at hg
    have h := hq (g 0) (g 1) (g 2)
    rw [hg, norm_zero] at h
    have e0 : g 0 = 0 := by
      have : g 0 ^ 2 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2), sq_nonneg (g 0 + g 1 + g 2)]
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    have e1 : g 1 = 0 := by
      have : g 1 ^ 2 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2), sq_nonneg (g 0 + g 1 + g 2)]
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    have e2 : g 2 = 0 := by
      have : g 2 ^ 2 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2), sq_nonneg (g 0 + g 1 + g 2)]
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    intro i
    have h3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases h3 i with rfl | rfl | rfl
    · exact e0
    · exact e1
    · exact e2
  have hsp := hli.span_eq_top_of_card_eq_finrank' (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  have hy : y - o ∈ Submodule.span ℝ (Set.range ![p - o, q - o, r - o]) := by rw [hsp]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
  rw [Fin.sum_univ_three] at hc
  change c 0 • (p - o) + c 1 • (q - o) + c 2 • (r - o) = y - o at hc
  refine ⟨c 0, c 1, c 2, ?_⟩
  have e : y = o + (c 0 • (p - o) + c 1 • (q - o) + c 2 • (r - o)) := by rw [hc]; abel
  rw [e]; abel

theorem p507_norm_one (v : P3) (h : ‖v‖ ^ 2 = 1) : ‖v‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg v), h, Real.sqrt_one]

theorem p507_vertex (a b c d a' : P3) (hab : dist a b = 1) (hac : dist a c = 1) (had : dist a d = 1)
    (hbc : dist b c = 1) (hbd : dist b d = 1) (hcd : dist c d = 1) (h1 : dist a' b = 1) (h2 : dist a' c = 1)
    (h3 : dist a' d = 1) (hne : a' ≠ a) : a' = (2 / 3 : ℝ) • (a + b + c + d) - (5 / 3 : ℝ) • a := by
  have hcb : dist c b = 1 := by rw [dist_comm]; exact hbc
  have hdb : dist d b = 1 := by rw [dist_comm]; exact hbd
  obtain ⟨x, y, z, hx⟩ := p507_span b a c d hab hcb hdb hac had hcd a'
  have hq := p507_frame b a c d hab hcb hdb hac had hcd
  have E1 := hq x y z
  have E2 := hq x (y - 1) z
  have E3 := hq x y (z - 1)
  have f1 : x • (a - b) + y • (c - b) + z • (d - b) = a' - b := by rw [hx]; abel
  have f2 : x • (a - b) + (y - 1) • (c - b) + z • (d - b) = a' - c := by rw [hx]; module
  have f3 : x • (a - b) + y • (c - b) + (z - 1) • (d - b) = a' - d := by rw [hx]; module
  rw [f1, ← dist_eq_norm, h1] at E1
  rw [f2, ← dist_eq_norm, h2] at E2
  rw [f3, ← dist_eq_norm, h3] at E3
  have hyz : y = z := by linarith
  have hxy : x = 1 - 3 * y := by linarith
  subst hyz
  subst hxy
  have hy : y * (3 * y - 2) = 0 := by linarith
  rcases mul_eq_zero.mp hy with h0 | h0
  · exfalso
    apply hne
    rw [hx, h0]
    module
  · have hy' : y = 2 / 3 := by linarith
    rw [hx, hy']
    module

theorem p507_newdist (a b c d : P3) (hab : dist a b = 1) (hac : dist a c = 1) (had : dist a d = 1)
    (hbc : dist b c = 1) (hbd : dist b d = 1) (hcd : dist c d = 1) :
    dist ((2 / 3 : ℝ) • (a + b + c + d) - (5 / 3 : ℝ) • a) b = 1 := by
  have hcb : dist c b = 1 := by rw [dist_comm]; exact hbc
  have hdb : dist d b = 1 := by rw [dist_comm]; exact hbd
  have hq := p507_frame b a c d hab hcb hdb hac had hcd (-1) (2 / 3) (2 / 3)
  have f : (-1 : ℝ) • (a - b) + (2 / 3 : ℝ) • (c - b) + (2 / 3 : ℝ) • (d - b)
      = (2 / 3 : ℝ) • (a + b + c + d) - (5 / 3 : ℝ) • a - b := by module
  rw [f] at hq
  rw [dist_eq_norm]
  apply p507_norm_one
  rw [hq]; norm_num

theorem p507_newne (a b c d : P3) (hab : dist a b = 1) (hac : dist a c = 1) (had : dist a d = 1)
    (hbc : dist b c = 1) (hbd : dist b d = 1) (hcd : dist c d = 1) :
    (2 / 3 : ℝ) • (a + b + c + d) - (5 / 3 : ℝ) • a ≠ a := by
  have hba : dist b a = 1 := by rw [dist_comm]; exact hab
  have hca : dist c a = 1 := by rw [dist_comm]; exact hac
  have hda : dist d a = 1 := by rw [dist_comm]; exact had
  have hq := p507_frame a b c d hba hca hda hbc hbd hcd (2 / 3) (2 / 3) (2 / 3)
  have f : (2 / 3 : ℝ) • (b - a) + (2 / 3 : ℝ) • (c - a) + (2 / 3 : ℝ) • (d - a)
      = (2 / 3 : ℝ) • (a + b + c + d) - (5 / 3 : ℝ) • a - a := by module
  rw [f] at hq
  intro h
  rw [h, sub_self, norm_zero] at hq
  norm_num at hq

def p507_lab (s : Fin 4 → P3) : Prop := ∀ i j, i ≠ j → dist (s i) (s j) = 1

noncomputable def p507_img (s : Fin 4 → P3) : Finset P3 := {s 0, s 1, s 2, s 3}

theorem p507_mem (s : Fin 4 → P3) (x : P3) : x ∈ p507_img s ↔ ∃ j, x = s j := by
  unfold p507_img
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
  · rintro ⟨j, h⟩
    rcases p507_fin4 j with rfl | rfl | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

theorem p507_lab_ne (s : Fin 4 → P3) (hs : p507_lab s) (i j : Fin 4) (h : i ≠ j) : s i ≠ s j := by
  intro e
  have h1 := hs i j h
  rw [e, dist_self] at h1
  exact zero_ne_one h1

theorem p507_lab_inj (s : Fin 4 → P3) (hs : p507_lab s) (i j : Fin 4) (e : s i = s j) : i = j := by
  by_contra h
  exact p507_lab_ne s hs i j h e

theorem p507_card (s : Fin 4 → P3) (hs : p507_lab s) : (p507_img s).card = 4 :=
  Finset.card_eq_four.mpr ⟨s 0, s 1, s 2, s 3, p507_lab_ne s hs 0 1 (by decide), p507_lab_ne s hs 0 2 (by decide),
    p507_lab_ne s hs 0 3 (by decide), p507_lab_ne s hs 1 2 (by decide), p507_lab_ne s hs 1 3 (by decide),
    p507_lab_ne s hs 2 3 (by decide), rfl⟩

theorem p507_unit (s : Fin 4 → P3) (hs : p507_lab s) : IsUnitRegTet (p507_img s) := by
  refine ⟨p507_card s hs, fun x hx y hy hxy => ?_⟩
  obtain ⟨i, rfl⟩ := (p507_mem s x).mp hx
  obtain ⟨j, rfl⟩ := (p507_mem s y).mp hy
  exact hs i j (fun e => hxy (by rw [e]))

theorem p507_exists_lab (T : Finset P3) (hT : IsUnitRegTet T) : ∃ s, p507_lab s ∧ T = p507_img s := by
  obtain ⟨hc, hd⟩ := hT
  obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, rfl⟩ := Finset.card_eq_four.mp hc
  refine ⟨![x, y, z, w], ?_, rfl⟩
  intro i j hij
  have hm : ∀ k, ![x, y, z, w] k ∈ ({x, y, z, w} : Finset P3) := fun k => (p507_mem ![x, y, z, w] _).mpr ⟨k, rfl⟩
  apply hd _ (hm i) _ (hm j)
  rcases p507_fin4 i with rfl | rfl | rfl | rfl <;> rcases p507_fin4 j with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hij
    | exact hxy
    | exact hxz
    | exact hxw
    | exact hyz
    | exact hyw
    | exact hzw
    | exact hxy.symm
    | exact hxz.symm
    | exact hxw.symm
    | exact hyz.symm
    | exact hyw.symm
    | exact hzw.symm

theorem p507_sum (s : Fin 4 → P3) (hs : p507_lab s) : ∑ v ∈ p507_img s, v = s 0 + s 1 + s 2 + s 3 := by
  unfold p507_img
  have h23 : s 2 ∉ ({s 3} : Finset P3) := by
    rw [Finset.mem_singleton]; exact p507_lab_ne s hs 2 3 (by decide)
  have h1 : s 1 ∉ ({s 2, s 3} : Finset P3) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨p507_lab_ne s hs 1 2 (by decide), p507_lab_ne s hs 1 3 (by decide)⟩
  have h0 : s 0 ∉ ({s 1, s 2, s 3} : Finset P3) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨p507_lab_ne s hs 0 1 (by decide), p507_lab_ne s hs 0 2 (by decide), p507_lab_ne s hs 0 3 (by decide)⟩
  rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h23, Finset.sum_singleton]
  abel

theorem p507_new (s : Fin 4 → P3) (hs : p507_lab s) (i k : Fin 4) (h : i ≠ k) :
    dist ((2 / 3 : ℝ) • (s 0 + s 1 + s 2 + s 3) - (5 / 3 : ℝ) • s i) (s k) = 1 := by
  rcases p507_fin4 i with rfl | rfl | rfl | rfl <;> rcases p507_fin4 k with rfl | rfl | rfl | rfl
  · exact absurd rfl h
  · have h := p507_newdist (s 0) (s 1) (s 2) (s 3) (hs 0 1 (by decide)) (hs 0 2 (by decide)) (hs 0 3 (by decide)) (hs 1 2 (by decide)) (hs 1 3 (by decide)) (hs 2 3 (by decide))
    rw [show s 0 + s 1 + s 2 + s 3 = s 0 + s 1 + s 2 + s 3 by abel]
    exact h
  · have h := p507_newdist (s 0) (s 2) (s 1) (s 3) (hs 0 2 (by decide)) (hs 0 1 (by decide)) (hs 0 3 (by decide)) (hs 2 1 (by decide)) (hs 2 3 (by decide)) (hs 1 3 (by decide))
    rw [show s 0 + s 1 + s 2 + s 3 = s 0 + s 2 + s 1 + s 3 by abel]
    exact h
  · have h := p507_newdist (s 0) (s 3) (s 1) (s 2) (hs 0 3 (by decide)) (hs 0 1 (by decide)) (hs 0 2 (by decide)) (hs 3 1 (by decide)) (hs 3 2 (by decide)) (hs 1 2 (by decide))
    rw [show s 0 + s 1 + s 2 + s 3 = s 0 + s 3 + s 1 + s 2 by abel]
    exact h
  · have h := p507_newdist (s 1) (s 0) (s 2) (s 3) (hs 1 0 (by decide)) (hs 1 2 (by decide)) (hs 1 3 (by decide)) (hs 0 2 (by decide)) (hs 0 3 (by decide)) (hs 2 3 (by decide))
    rw [show s 0 + s 1 + s 2 + s 3 = s 1 + s 0 + s 2 + s 3 by abel]
    exact h
  · exact absurd rfl h
  · have h := p507_newdist (s 1) (s 2) (s 0) (s 3) (hs 1 2 (by decide)) (hs 1 0 (by decide)) (hs 1 3 (by decide)) (hs 2 0 (by decide)) (hs 2 3 (by decide)) (hs 0 3 (by decide))
    rw [show s 0 + s 1 + s 2 + s 3 = s 1 + s 2 + s 0 + s 3 by abel]
    exact h
  · have h := p507_newdist (s 1) (s 3) (s 0) (s 2) (hs 1 3 (by decide)) (hs 1 0 (by decide)) (hs 1 2 (by decide)) (hs 3 0 (by decide)) (hs 3 2 (by decide)) (hs 0 2 (by decide))
    rw [show s 0 + s 1 + s 2 + s 3 = s 1 + s 3 + s 0 + s 2 by abel]
    exact h
  · have h := p507_newdist (s 2) (s 0) (s 1) (s 3) (hs 2 0 (by decide)) (hs 2 1 (by decide)) (hs 2 3 (by decide)) (hs 0 1 (by decide)) (hs 0 3 (by decide)) (hs 1 3 (by decide))
    rw [show s 0 + s 1 + s 2 + s 3 = s 2 + s 0 + s 1 + s 3 by abel]
    exact h
  · have h := p507_newdist (s 2) (s 1) (s 0) (s 3) (hs 2 1 (by decide)) (hs 2 0 (by decide)) (hs 2 3 (by decide)) (hs 1 0 (by decide)) (hs 1 3 (by decide)) (hs 0 3 (by decide))
    rw [show s 0 + s 1 + s 2 + s 3 = s 2 + s 1 + s 0 + s 3 by abel]
    exact h
  · exact absurd rfl h
  · have h := p507_newdist (s 2) (s 3) (s 0) (s 1) (hs 2 3 (by decide)) (hs 2 0 (by decide)) (hs 2 1 (by decide)) (hs 3 0 (by decide)) (hs 3 1 (by decide)) (hs 0 1 (by decide))
    rw [show s 0 + s 1 + s 2 + s 3 = s 2 + s 3 + s 0 + s 1 by abel]
    exact h
  · have h := p507_newdist (s 3) (s 0) (s 1) (s 2) (hs 3 0 (by decide)) (hs 3 1 (by decide)) (hs 3 2 (by decide)) (hs 0 1 (by decide)) (hs 0 2 (by decide)) (hs 1 2 (by decide))
    rw [show s 0 + s 1 + s 2 + s 3 = s 3 + s 0 + s 1 + s 2 by abel]
    exact h
  · have h := p507_newdist (s 3) (s 1) (s 0) (s 2) (hs 3 1 (by decide)) (hs 3 0 (by decide)) (hs 3 2 (by decide)) (hs 1 0 (by decide)) (hs 1 2 (by decide)) (hs 0 2 (by decide))
    rw [show s 0 + s 1 + s 2 + s 3 = s 3 + s 1 + s 0 + s 2 by abel]
    exact h
  · have h := p507_newdist (s 3) (s 2) (s 0) (s 1) (hs 3 2 (by decide)) (hs 3 0 (by decide)) (hs 3 1 (by decide)) (hs 2 0 (by decide)) (hs 2 1 (by decide)) (hs 0 1 (by decide))
    rw [show s 0 + s 1 + s 2 + s 3 = s 3 + s 2 + s 0 + s 1 by abel]
    exact h
  · exact absurd rfl h

theorem p507_new_ne (s : Fin 4 → P3) (hs : p507_lab s) (i : Fin 4) :
    (2 / 3 : ℝ) • (s 0 + s 1 + s 2 + s 3) - (5 / 3 : ℝ) • s i ≠ s i := by
  rcases p507_fin4 i with rfl | rfl | rfl | rfl
  · have h := p507_newne (s 0) (s 1) (s 2) (s 3) (hs 0 1 (by decide)) (hs 0 2 (by decide)) (hs 0 3 (by decide)) (hs 1 2 (by decide)) (hs 1 3 (by decide)) (hs 2 3 (by decide))
    rw [show s 0 + s 1 + s 2 + s 3 = s 0 + s 1 + s 2 + s 3 by abel]
    exact h
  · have h := p507_newne (s 1) (s 0) (s 2) (s 3) (hs 1 0 (by decide)) (hs 1 2 (by decide)) (hs 1 3 (by decide)) (hs 0 2 (by decide)) (hs 0 3 (by decide)) (hs 2 3 (by decide))
    rw [show s 0 + s 1 + s 2 + s 3 = s 1 + s 0 + s 2 + s 3 by abel]
    exact h
  · have h := p507_newne (s 2) (s 0) (s 1) (s 3) (hs 2 0 (by decide)) (hs 2 1 (by decide)) (hs 2 3 (by decide)) (hs 0 1 (by decide)) (hs 0 3 (by decide)) (hs 1 3 (by decide))
    rw [show s 0 + s 1 + s 2 + s 3 = s 2 + s 0 + s 1 + s 3 by abel]
    exact h
  · have h := p507_newne (s 3) (s 0) (s 1) (s 2) (hs 3 0 (by decide)) (hs 3 1 (by decide)) (hs 3 2 (by decide)) (hs 0 1 (by decide)) (hs 0 2 (by decide)) (hs 1 2 (by decide))
    rw [show s 0 + s 1 + s 2 + s 3 = s 3 + s 0 + s 1 + s 2 by abel]
    exact h

theorem p507_vertex' (s : Fin 4 → P3) (hs : p507_lab s) (i : Fin 4) (a' : P3)
    (hd : ∀ k, k ≠ i → dist a' (s k) = 1) (hne : a' ≠ s i) :
    a' = (2 / 3 : ℝ) • (s 0 + s 1 + s 2 + s 3) - (5 / 3 : ℝ) • s i := by
  rcases p507_fin4 i with rfl | rfl | rfl | rfl
  · have h := p507_vertex (s 0) (s 1) (s 2) (s 3) a' (hs 0 1 (by decide)) (hs 0 2 (by decide)) (hs 0 3 (by decide))
      (hs 1 2 (by decide)) (hs 1 3 (by decide)) (hs 2 3 (by decide)) (hd 1 (by decide)) (hd 2 (by decide)) (hd 3 (by decide)) hne
    rw [show s 0 + s 1 + s 2 + s 3 = s 0 + s 1 + s 2 + s 3 by abel]
    exact h
  · have h := p507_vertex (s 1) (s 0) (s 2) (s 3) a' (hs 1 0 (by decide)) (hs 1 2 (by decide)) (hs 1 3 (by decide))
      (hs 0 2 (by decide)) (hs 0 3 (by decide)) (hs 2 3 (by decide)) (hd 0 (by decide)) (hd 2 (by decide)) (hd 3 (by decide)) hne
    rw [show s 0 + s 1 + s 2 + s 3 = s 1 + s 0 + s 2 + s 3 by abel]
    exact h
  · have h := p507_vertex (s 2) (s 0) (s 1) (s 3) a' (hs 2 0 (by decide)) (hs 2 1 (by decide)) (hs 2 3 (by decide))
      (hs 0 1 (by decide)) (hs 0 3 (by decide)) (hs 1 3 (by decide)) (hd 0 (by decide)) (hd 1 (by decide)) (hd 3 (by decide)) hne
    rw [show s 0 + s 1 + s 2 + s 3 = s 2 + s 0 + s 1 + s 3 by abel]
    exact h
  · have h := p507_vertex (s 3) (s 0) (s 1) (s 2) a' (hs 3 0 (by decide)) (hs 3 1 (by decide)) (hs 3 2 (by decide))
      (hs 0 1 (by decide)) (hs 0 2 (by decide)) (hs 1 2 (by decide)) (hd 0 (by decide)) (hd 1 (by decide)) (hd 2 (by decide)) hne
    rw [show s 0 + s 1 + s 2 + s 3 = s 3 + s 0 + s 1 + s 2 by abel]
    exact h

theorem p507_lab_mv (s : Fin 4 → P3) (hs : p507_lab s) (i : Fin 4) : p507_lab (p507_mv i s) := by
  intro j k hjk
  by_cases hj : j = i <;> by_cases hk : k = i
  · exact absurd (hj.trans hk.symm) hjk
  · subst hj
    rw [p507_mv_same, p507_mv_other _ _ _ hk]
    exact p507_new s hs j k hjk
  · subst hk
    rw [p507_mv_same, p507_mv_other _ _ _ hj, dist_comm]
    exact p507_new s hs k j (fun e => hjk e.symm)
  · rw [p507_mv_other _ _ _ hj, p507_mv_other _ _ _ hk]
    exact hs j k hjk

theorem p507_forward (s : Fin 4 → P3) (hs : p507_lab s) (i : Fin 4) :
    Stack (p507_img s) (p507_img (p507_mv i s)) := by
  have hl := p507_lab_mv s hs i
  refine ⟨p507_unit s hs, p507_unit _ hl, ?_⟩
  have e : p507_img s ∩ p507_img (p507_mv i s) = (p507_img s).erase (s i) := by
    ext x
    rw [Finset.mem_inter, Finset.mem_erase, p507_mem, p507_mem]
    constructor
    · rintro ⟨⟨j, rfl⟩, ⟨k, hk⟩⟩
      refine ⟨?_, j, rfl⟩
      intro hji
      have hj : j = i := p507_lab_inj s hs j i hji
      subst hj
      by_cases hkj : k = j
      · subst hkj
        rw [p507_mv_same] at hk
        exact p507_new_ne s hs k hk.symm
      · rw [p507_mv_other _ _ _ hkj] at hk
        exact hkj (p507_lab_inj s hs j k hk).symm
    · rintro ⟨hne, j, rfl⟩
      have hji : j ≠ i := fun e => hne (by rw [e])
      exact ⟨⟨j, rfl⟩, j, (p507_mv_other i j s hji).symm⟩
  rw [e, Finset.card_erase_of_mem ((p507_mem s (s i)).mpr ⟨i, rfl⟩), p507_card s hs]

theorem p507_decode (s : Fin 4 → P3) (hs : p507_lab s) (S₂ : Finset P3) (h : Stack (p507_img s) S₂) :
    ∃ i, S₂ = p507_img (p507_mv i s) := by
  obtain ⟨_, ⟨hc2, hd2⟩, hc⟩ := h
  have h1 : ∃ i, s i ∉ S₂ := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have e : p507_img s ∩ S₂ = p507_img s := Finset.inter_eq_left.mpr (fun x hx => by
      obtain ⟨j, rfl⟩ := (p507_mem s x).mp hx
      exact hcon j)
    rw [e, p507_card s hs] at hc
    exact absurd hc (by decide)
  obtain ⟨i, hi⟩ := h1
  have hmi : s i ∈ p507_img s := (p507_mem s (s i)).mpr ⟨i, rfl⟩
  have hsub : p507_img s ∩ S₂ ⊆ (p507_img s).erase (s i) := fun x hx => by
    rw [Finset.mem_inter] at hx
    exact Finset.mem_erase.mpr ⟨fun e => hi (e ▸ hx.2), hx.1⟩
  have he : p507_img s ∩ S₂ = (p507_img s).erase (s i) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hmi, p507_card s hs, hc])
  have hin : ∀ k, k ≠ i → s k ∈ S₂ := fun k hk => by
    have hk' : s k ∈ (p507_img s).erase (s i) :=
      Finset.mem_erase.mpr ⟨p507_lab_ne s hs k i hk, (p507_mem s _).mpr ⟨k, rfl⟩⟩
    rw [← he] at hk'
    exact (Finset.mem_inter.mp hk').2
  have h2 : ∃ a', a' ∈ S₂ ∧ a' ∉ p507_img s := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have e : p507_img s ∩ S₂ = S₂ := Finset.inter_eq_right.mpr hcon
    rw [e, hc2] at hc
    exact absurd hc (by decide)
  obtain ⟨a', ha, hna⟩ := h2
  have hd : ∀ k, k ≠ i → dist a' (s k) = 1 := fun k hk =>
    hd2 a' ha (s k) (hin k hk) (fun e => hna (by rw [e]; exact (p507_mem s _).mpr ⟨k, rfl⟩))
  have hne : a' ≠ s i := fun e => hna (by rw [e]; exact hmi)
  have hv := p507_vertex' s hs i a' hd hne
  refine ⟨i, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨k, rfl⟩ := (p507_mem _ x).mp hx
    by_cases hk : k = i
    · subst hk
      rw [p507_mv_same, ← hv]
      exact ha
    · rw [p507_mv_other _ _ _ hk]
      exact hin k hk
  · rw [hc2, p507_card _ (p507_lab_mv s hs i)]

theorem p507_reach (s : Fin 4 → P3) (hs : p507_lab s) (w : List (Fin 4)) :
    Relation.ReflTransGen Stack (p507_img s) (p507_img (p507_run w s)) ∧ p507_lab (p507_run w s) := by
  induction w with
  | nil => exact ⟨Relation.ReflTransGen.refl, hs⟩
  | cons i w ih =>
    exact ⟨Relation.ReflTransGen.tail ih.1 (p507_forward _ ih.2 i), p507_lab_mv _ ih.2 i⟩

theorem p507_walk (s : Fin 4 → P3) (hs : p507_lab s) (S' : Finset P3)
    (h : Relation.ReflTransGen Stack (p507_img s) S') : ∃ w, S' = p507_img (p507_run w s) := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | tail _ hbc ih =>
    obtain ⟨w, rfl⟩ := ih
    obtain ⟨i, hi⟩ := p507_decode _ (p507_reach s hs w).2 _ hbc
    exact ⟨i :: w, hi⟩

theorem p507_symm (A B : Finset P3) (h : Relation.ReflTransGen Stack A B) : Relation.ReflTransGen Stack B A := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, by rw [Finset.inter_comm]; exact hbc.2.2⟩ ih

theorem p507_reach_unit (T S : Finset P3) (hT : IsUnitRegTet T) (h : Relation.ReflTransGen Stack T S) :
    IsUnitRegTet S := by
  induction h with
  | refl => exact hT
  | tail _ hbc _ => exact hbc.2.1

noncomputable def p507_psi (s : Fin 4 → P3) (p : ℝ × ℝ × ℝ) : P3 :=
  s 0 + (p.2.1 - (p.1 + p.2.1 + p.2.2 - 1) / 2) • (s 1 - s 0) + (p.2.2 - (p.1 + p.2.1 + p.2.2 - 1) / 2) • (s 2 - s 0)
    + ((p.1 + p.2.1 + p.2.2 - 1) / 2) • (s 3 - s 0)

theorem p507_psi_aff (s : Fin 4 → P3) : p507_aff (p507_psi s) := by
  intro a b c d e
  simp only [p507_psi, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  module

theorem p507_psi_avg (s : Fin 4 → P3) (a b c d : ℝ × ℝ × ℝ) :
    (1 / 4 : ℝ) • (p507_psi s a + p507_psi s b + p507_psi s c + p507_psi s d)
      = p507_psi s ((1 / 4 : ℝ) • (a + b + c + d)) := by
  simp only [p507_psi, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  module

theorem p507_psi_m0 (s : Fin 4 → P3) : (fun j => p507_psi s (p507_m0 j)) = s := by
  funext j
  rcases p507_fin4 j with rfl | rfl | rfl | rfl
  · simp only [p507_psi, p507_m0_0]; module
  · simp only [p507_psi, p507_m0_1]; module
  · simp only [p507_psi, p507_m0_2]; module
  · simp only [p507_psi, p507_m0_3]; module

theorem p507_psi_cont (s : Fin 4 → P3) : Continuous (p507_psi s) := by
  unfold p507_psi
  fun_prop

theorem p507_psi_surj (s : Fin 4 → P3) (hs : p507_lab s) : Function.Surjective (p507_psi s) := by
  intro y
  obtain ⟨a, b, c, h⟩ := p507_span (s 0) (s 1) (s 2) (s 3) (hs 1 0 (by decide)) (hs 2 0 (by decide))
    (hs 3 0 (by decide)) (hs 1 2 (by decide)) (hs 1 3 (by decide)) (hs 2 3 (by decide)) y
  refine ⟨(1 - a - b, a + c, b + c), ?_⟩
  rw [h]
  simp only [p507_psi]
  module

theorem p507_psi_inj (s : Fin 4 → P3) (hs : p507_lab s) : Function.Injective (p507_psi s) := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  have hq := p507_frame (s 0) (s 1) (s 2) (s 3) (hs 1 0 (by decide)) (hs 2 0 (by decide))
    (hs 3 0 (by decide)) (hs 1 2 (by decide)) (hs 1 3 (by decide)) (hs 2 3 (by decide))
    ((y - (x + y + z - 1) / 2) - (y' - (x' + y' + z' - 1) / 2)) ((z - (x + y + z - 1) / 2) - (z' - (x' + y' + z' - 1) / 2))
    ((x + y + z - 1) / 2 - (x' + y' + z' - 1) / 2)
  have e : ((y - (x + y + z - 1) / 2) - (y' - (x' + y' + z' - 1) / 2)) • (s 1 - s 0)
      + ((z - (x + y + z - 1) / 2) - (z' - (x' + y' + z' - 1) / 2)) • (s 2 - s 0)
      + ((x + y + z - 1) / 2 - (x' + y' + z' - 1) / 2) • (s 3 - s 0) = p507_psi s (x, y, z) - p507_psi s (x', y', z') := by
    simp only [p507_psi]
    module
  rw [e, h, sub_self, norm_zero] at hq
  set d1 := (y - (x + y + z - 1) / 2) - (y' - (x' + y' + z' - 1) / 2) with hd1
  set d2 := (z - (x + y + z - 1) / 2) - (z' - (x' + y' + z' - 1) / 2) with hd2
  set d3 := (x + y + z - 1) / 2 - (x' + y' + z' - 1) / 2 with hd3
  have e1 : d1 = 0 := by
    have : d1 ^ 2 = 0 := by nlinarith [sq_nonneg d1, sq_nonneg d2, sq_nonneg d3, sq_nonneg (d1 + d2 + d3)]
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have e2 : d2 = 0 := by
    have : d2 ^ 2 = 0 := by nlinarith [sq_nonneg d1, sq_nonneg d2, sq_nonneg d3, sq_nonneg (d1 + d2 + d3)]
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have e3 : d3 = 0 := by
    have : d3 ^ 2 = 0 := by nlinarith [sq_nonneg d1, sq_nonneg d2, sq_nonneg d3, sq_nonneg (d1 + d2 + d3)]
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  rw [hd1] at e1
  rw [hd2] at e2
  rw [hd3] at e3
  rw [Prod.mk.injEq, Prod.mk.injEq]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem p507_half {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] (R P : E → E) (hP : ∀ p, P (R p) = P p)
    (hR : ∀ p, R (R p) = (-14 / 9 : ℝ) • R p - p + (32 / 9 : ℝ) • P p)
    (C : Set E) (hC : IsClosed C) (hRC : ∀ p ∈ C, R p ∈ C) : ∀ p ∈ C, (2 : ℝ) • P p - p ∈ C := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = Real.arccos (-7 / 9) := ⟨_, rfl⟩
  have hc : Real.cos φ = -7 / 9 := by rw [hφ]; exact Real.cos_arccos (by norm_num) (by norm_num)
  have hs2 : Real.sin φ ^ 2 = 32 / 81 := by
    have h := Real.sin_sq_add_cos_sq φ
    rw [hc] at h
    linarith
  have hs0 : Real.sin φ ≠ 0 := by
    intro h
    rw [h] at hs2
    norm_num at hs2
  have hiter : ∀ n : ℕ, ∀ p, R^[n] p = P p + (Real.cos (n * φ) - Real.cos φ * Real.sin (n * φ) / Real.sin φ) • (p - P p)
      + (Real.sin (n * φ) / Real.sin φ) • (R p - P p) := by
    intro n
    induction n with
    | zero =>
      intro p
      simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, mul_zero,
        zero_div, sub_zero, one_smul, zero_smul, add_zero]
      abel
    | succ n ih =>
      intro p
      rw [Function.iterate_succ_apply, ih (R p), hP, hR]
      have h3 : Real.sin (n * φ) * Real.sin φ ^ 2 = Real.sin (n * φ) * (32 / 81) := by rw [hs2]
      have e1 : Real.cos ((n + 1 : ℕ) * φ) - Real.cos φ * Real.sin ((n + 1 : ℕ) * φ) / Real.sin φ
          = -(Real.sin (n * φ) / Real.sin φ) := by
        rw [Nat.cast_succ, add_mul, one_mul, Real.cos_add, Real.sin_add, hc]
        field_simp
        linarith
      have e2 : Real.sin ((n + 1 : ℕ) * φ) / Real.sin φ
          = (Real.cos (n * φ) - Real.cos φ * Real.sin (n * φ) / Real.sin φ) + (-14 / 9) * (Real.sin (n * φ) / Real.sin φ) := by
        rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add, hc]
        field_simp
        ring
      rw [e1, e2]
      module
  have hCn : ∀ n : ℕ, ∀ p ∈ C, R^[n] p ∈ C := by
    intro n
    induction n with
    | zero => intro p hp; exact hp
    | succ n ih =>
      intro p hp
      rw [Function.iterate_succ_apply]
      exact ih (R p) (hRC p hp)
  intro p hp
  by_contra hcon
  obtain ⟨g, hgdef⟩ : ∃ g : Real.Angle → E, g = fun θ => P p + (Real.Angle.cos θ - Real.cos φ * Real.Angle.sin θ / Real.sin φ) • (p - P p)
      + (Real.Angle.sin θ / Real.sin φ) • (R p - P p) := ⟨_, rfl⟩
  have hg : Continuous g := by
    rw [hgdef]
    exact (continuous_const.add (((Real.Angle.continuous_cos).sub
      ((continuous_const.mul Real.Angle.continuous_sin).div_const _)).smul continuous_const)).add
      ((Real.Angle.continuous_sin.div_const _).smul continuous_const)
  have hgn : ∀ n : ℕ, g (((n : ℝ) * φ : ℝ) : Real.Angle) ∈ C := by
    intro n
    have h := hCn n p hp
    rw [hiter n p] at h
    rw [hgdef]
    simp only [Real.Angle.cos_coe, Real.Angle.sin_coe]
    exact h
  have hgpi : g (Real.pi : Real.Angle) = (2 : ℝ) • P p - p := by
    rw [hgdef]
    simp only [Real.Angle.cos_coe_pi, Real.Angle.sin_coe_pi, mul_zero, zero_div, sub_zero, zero_smul, add_zero]
    module
  have hirr : Irrational (φ / (2 * Real.pi)) := by
    rintro ⟨q, hq⟩
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hφq : φ = ((2 * q : ℚ) : ℝ) * Real.pi := by
      push_cast
      rw [hq]
      field_simp
    have hn := niven ⟨2 * q, hφq⟩ ⟨-7 / 9, by rw [hc]; push_cast; ring⟩
    rw [hc] at hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with h | h | h | h | h <;> norm_num at h
  have hdense : DenseRange (fun z : ℤ => ((z • φ : ℝ) : Real.Angle)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr hirr
  have hU : IsOpen (g ⁻¹' Cᶜ) := hC.isOpen_compl.preimage hg
  have hV : IsOpen (g ⁻¹' Cᶜ ∩ (fun θ : Real.Angle => -θ) ⁻¹' (g ⁻¹' Cᶜ)) := hU.inter (hU.preimage continuous_neg)
  have hpiU : (Real.pi : Real.Angle) ∈ g ⁻¹' Cᶜ := by
    show g _ ∈ Cᶜ
    rw [hgpi]
    exact hcon
  have hpiV : (Real.pi : Real.Angle) ∈ g ⁻¹' Cᶜ ∩ (fun θ : Real.Angle => -θ) ⁻¹' (g ⁻¹' Cᶜ) := by
    refine ⟨hpiU, ?_⟩
    show -(Real.pi : Real.Angle) ∈ g ⁻¹' Cᶜ
    rw [Real.Angle.neg_coe_pi]
    exact hpiU
  obtain ⟨z, hz1, hz2⟩ := hdense.exists_mem_open hV ⟨_, hpiV⟩
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg z
  · apply hz1
    have h := hgn n
    rw [hn]
    rw [show (((n : ℤ) • φ : ℝ)) = (n : ℝ) * φ by rw [zsmul_eq_mul]; push_cast; ring]
    exact h
  · apply hz2
    have h := hgn n
    show g (-((z • φ : ℝ) : Real.Angle)) ∈ C
    rw [← Real.Angle.coe_neg, hn]
    rw [show (-((-(n : ℤ)) • φ) : ℝ) = (n : ℝ) * φ by rw [zsmul_eq_mul]; push_cast; ring]
    exact h

noncomputable def p507_rho0 (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + 2 / 3 * (-p.1 + p.2.1 + p.2.2 - 1), p.2.1 - 2 / 3 * (-p.1 + p.2.1 + p.2.2 - 1),
    p.2.2 - 2 / 3 * (-p.1 + p.2.1 + p.2.2 - 1))

noncomputable def p507_rho1 (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 - 2 / 3 * (p.1 - p.2.1 + p.2.2 - 1), p.2.1 + 2 / 3 * (p.1 - p.2.1 + p.2.2 - 1),
    p.2.2 - 2 / 3 * (p.1 - p.2.1 + p.2.2 - 1))

noncomputable def p507_rho2 (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 - 2 / 3 * (p.1 + p.2.1 - p.2.2 - 1), p.2.1 - 2 / 3 * (p.1 + p.2.1 - p.2.2 - 1),
    p.2.2 + 2 / 3 * (p.1 + p.2.1 - p.2.2 - 1))

noncomputable def p507_rho3 (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 - 2 / 3 * (p.1 + p.2.1 + p.2.2 - 1), p.2.1 - 2 / 3 * (p.1 + p.2.1 + p.2.2 - 1),
    p.2.2 - 2 / 3 * (p.1 + p.2.1 + p.2.2 - 1))

noncomputable def p507_rl0 (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + 2 / 3 * (-p.1 + p.2.1 + p.2.2), p.2.1 - 2 / 3 * (-p.1 + p.2.1 + p.2.2),
    p.2.2 - 2 / 3 * (-p.1 + p.2.1 + p.2.2))

noncomputable def p507_rl1 (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 - 2 / 3 * (p.1 - p.2.1 + p.2.2), p.2.1 + 2 / 3 * (p.1 - p.2.1 + p.2.2),
    p.2.2 - 2 / 3 * (p.1 - p.2.1 + p.2.2))

noncomputable def p507_rl3 (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 - 2 / 3 * (p.1 + p.2.1 + p.2.2), p.2.1 - 2 / 3 * (p.1 + p.2.1 + p.2.2),
    p.2.2 - 2 / 3 * (p.1 + p.2.1 + p.2.2))

theorem p507_h1 (C : Set (ℝ × ℝ × ℝ)) (hC : IsClosed C) (h0 : ∀ p ∈ C, p507_rho0 p ∈ C)
    (h1 : ∀ p ∈ C, p507_rho1 p ∈ C) : ∀ p ∈ C, ((p.2.1, p.1, 2 - p.2.2) : ℝ × ℝ × ℝ) ∈ C := by
  intro p hp
  have h := p507_half (fun p => p507_rho0 (p507_rho1 p)) (fun p => ((p.1 + p.2.1) / 2, (p.1 + p.2.1) / 2, 1))
    (by
      rintro ⟨x, y, z⟩
      simp only [p507_rho0, p507_rho1, Prod.mk.injEq]
      exact ⟨by ring, by ring, trivial⟩)
    (by
      rintro ⟨x, y, z⟩
      simp only [p507_rho0, p507_rho1, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, smul_eq_mul, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring⟩)
    C hC (fun p hp => h0 _ (h1 p hp)) p hp
  obtain ⟨x, y, z⟩ := p
  simp only [Prod.smul_mk] at h
  rw [show ((2 : ℝ) • ((x + y) / 2), (2 : ℝ) • ((x + y) / 2), (2 : ℝ) • (1 : ℝ)) - ((x, y, z) : ℝ × ℝ × ℝ) = (y, x, 2 - z) by
    simp only [Prod.mk_sub_mk, smul_eq_mul, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩] at h
  exact h

theorem p507_h2 (C : Set (ℝ × ℝ × ℝ)) (hC : IsClosed C) (h2 : ∀ p ∈ C, p507_rho2 p ∈ C)
    (h3 : ∀ p ∈ C, p507_rho3 p ∈ C) : ∀ p ∈ C, ((1 - p.2.1, 1 - p.1, -p.2.2) : ℝ × ℝ × ℝ) ∈ C := by
  intro p hp
  have h := p507_half (fun p => p507_rho2 (p507_rho3 p)) (fun p => ((p.1 - p.2.1 + 1) / 2, (p.2.1 - p.1 + 1) / 2, 0))
    (by
      rintro ⟨x, y, z⟩
      simp only [p507_rho2, p507_rho3, Prod.mk.injEq]
      exact ⟨by ring, by ring, trivial⟩)
    (by
      rintro ⟨x, y, z⟩
      simp only [p507_rho2, p507_rho3, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, smul_eq_mul, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring⟩)
    C hC (fun p hp => h2 _ (h3 p hp)) p hp
  obtain ⟨x, y, z⟩ := p
  simp only [Prod.smul_mk] at h
  rw [show ((2 : ℝ) • ((x - y + 1) / 2), (2 : ℝ) • ((y - x + 1) / 2), (2 : ℝ) • (0 : ℝ)) - ((x, y, z) : ℝ × ℝ × ℝ) = (1 - y, 1 - x, -z) by
    simp only [Prod.mk_sub_mk, smul_eq_mul, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩] at h
  exact h

def p507_L (C : Set (ℝ × ℝ × ℝ)) : AddSubgroup (ℝ × ℝ × ℝ) where
  carrier := {w | ∀ p ∈ C, p + w ∈ C ∧ p - w ∈ C}
  add_mem' := fun {a b} ha hb p hp =>
    ⟨by rw [← add_assoc]; exact (hb _ (ha p hp).1).1, by rw [← sub_sub]; exact (hb _ (ha p hp).2).2⟩
  zero_mem' := fun p hp => ⟨by rw [add_zero]; exact hp, by rw [sub_zero]; exact hp⟩
  neg_mem' := fun {a} ha p hp =>
    ⟨by rw [← sub_eq_add_neg]; exact (ha p hp).2, by rw [sub_neg_eq_add]; exact (ha p hp).1⟩

theorem p507_mem_L (C : Set (ℝ × ℝ × ℝ)) (w : ℝ × ℝ × ℝ) :
    w ∈ p507_L C ↔ ∀ p ∈ C, p + w ∈ C ∧ p - w ∈ C := Iff.rfl

theorem p507_L_closed (C : Set (ℝ × ℝ × ℝ)) (hC : IsClosed C) : IsClosed {w | w ∈ p507_L C} := by
  have e : {w | w ∈ p507_L C} = ⋂ p ∈ C, ((fun w => p + w) ⁻¹' C ∩ (fun w => p - w) ⁻¹' C) := by
    ext w
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
    exact p507_mem_L C w
  rw [e]
  exact isClosed_biInter (fun p _ => (hC.preimage (continuous_const.add continuous_id)).inter
    (hC.preimage (continuous_const.sub continuous_id)))

theorem p507_L_rl0 (C : Set (ℝ × ℝ × ℝ)) (h0 : ∀ p ∈ C, p507_rho0 p ∈ C) (w : ℝ × ℝ × ℝ) (hw : w ∈ p507_L C) :
    p507_rl0 w ∈ p507_L C := by
  intro p hp
  have b := hw _ (h0 p hp)
  have c1 := h0 _ b.1
  have c2 := h0 _ b.2
  obtain ⟨x, y, z⟩ := p
  obtain ⟨u, v, t⟩ := w
  have e1 : p507_rho0 (p507_rho0 (x, y, z) + (u, v, t)) = (x, y, z) + p507_rl0 (u, v, t) := by
    simp only [p507_rho0, p507_rl0, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  have e2 : p507_rho0 (p507_rho0 (x, y, z) - (u, v, t)) = (x, y, z) - p507_rl0 (u, v, t) := by
    simp only [p507_rho0, p507_rl0, Prod.mk_sub_mk, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  rw [e1] at c1
  rw [e2] at c2
  exact ⟨c1, c2⟩

theorem p507_L_rl1 (C : Set (ℝ × ℝ × ℝ)) (h0 : ∀ p ∈ C, p507_rho1 p ∈ C) (w : ℝ × ℝ × ℝ) (hw : w ∈ p507_L C) :
    p507_rl1 w ∈ p507_L C := by
  intro p hp
  have b := hw _ (h0 p hp)
  have c1 := h0 _ b.1
  have c2 := h0 _ b.2
  obtain ⟨x, y, z⟩ := p
  obtain ⟨u, v, t⟩ := w
  have e1 : p507_rho1 (p507_rho1 (x, y, z) + (u, v, t)) = (x, y, z) + p507_rl1 (u, v, t) := by
    simp only [p507_rho1, p507_rl1, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  have e2 : p507_rho1 (p507_rho1 (x, y, z) - (u, v, t)) = (x, y, z) - p507_rl1 (u, v, t) := by
    simp only [p507_rho1, p507_rl1, Prod.mk_sub_mk, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  rw [e1] at c1
  rw [e2] at c2
  exact ⟨c1, c2⟩

theorem p507_L_rl3 (C : Set (ℝ × ℝ × ℝ)) (h0 : ∀ p ∈ C, p507_rho3 p ∈ C) (w : ℝ × ℝ × ℝ) (hw : w ∈ p507_L C) :
    p507_rl3 w ∈ p507_L C := by
  intro p hp
  have b := hw _ (h0 p hp)
  have c1 := h0 _ b.1
  have c2 := h0 _ b.2
  obtain ⟨x, y, z⟩ := p
  obtain ⟨u, v, t⟩ := w
  have e1 : p507_rho3 (p507_rho3 (x, y, z) + (u, v, t)) = (x, y, z) + p507_rl3 (u, v, t) := by
    simp only [p507_rho3, p507_rl3, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  have e2 : p507_rho3 (p507_rho3 (x, y, z) - (u, v, t)) = (x, y, z) - p507_rl3 (u, v, t) := by
    simp only [p507_rho3, p507_rl3, Prod.mk_sub_mk, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  rw [e1] at c1
  rw [e2] at c2
  exact ⟨c1, c2⟩

theorem p507_L_four (C : Set (ℝ × ℝ × ℝ)) (hC : IsClosed C) (h0 : ∀ p ∈ C, p507_rho0 p ∈ C)
    (h1 : ∀ p ∈ C, p507_rho1 p ∈ C) (h2 : ∀ p ∈ C, p507_rho2 p ∈ C) (h3 : ∀ p ∈ C, p507_rho3 p ∈ C) :
    ((0, 0, 4) : ℝ × ℝ × ℝ) ∈ p507_L C := by
  have H1 := p507_h1 C hC h0 h1
  have H2 := p507_h2 C hC h2 h3
  rintro ⟨x, y, z⟩ hp
  constructor
  · have d := H1 _ (H2 _ (H1 _ (H2 _ hp)))
    simp only [Prod.mk_add_mk] at d ⊢
    rw [show ((x + 0, y + 0, z + 4) : ℝ × ℝ × ℝ) = (1 - (1 - x), 1 - (1 - y), 2 - -(2 - -z)) by
      rw [Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring⟩]
    exact d
  · have d := H2 _ (H1 _ (H2 _ (H1 _ hp)))
    simp only [Prod.mk_sub_mk] at d ⊢
    rw [show ((x - 0, y - 0, z - 4) : ℝ × ℝ × ℝ) = (1 - (1 - x), 1 - (1 - y), -(2 - -(2 - z))) by
      rw [Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring⟩]
    exact d

theorem p507_L_ninth (C : Set (ℝ × ℝ × ℝ)) (h0 : ∀ p ∈ C, p507_rho0 p ∈ C) (h1 : ∀ p ∈ C, p507_rho1 p ∈ C)
    (c : ℝ) (hw : ((0, 0, c) : ℝ × ℝ × ℝ) ∈ p507_L C) : ((0, 0, c / 9) : ℝ × ℝ × ℝ) ∈ p507_L C := by
  have ha := p507_L_rl0 C h0 _ (p507_L_rl1 C h1 _ hw)
  have hb := p507_L_rl1 C h1 _ (p507_L_rl0 C h0 _ hw)
  have hu := (p507_L C).add_mem ha hb
  have ht := (p507_L C).sub_mem ((p507_L C).neg_mem ((p507_L C).add_mem hu hu))
    ((p507_L C).add_mem ((p507_L C).add_mem hw hw) hw)
  have e : -((p507_rl0 (p507_rl1 ((0, 0, c) : ℝ × ℝ × ℝ)) + p507_rl1 (p507_rl0 (0, 0, c)))
      + (p507_rl0 (p507_rl1 (0, 0, c)) + p507_rl1 (p507_rl0 (0, 0, c))))
      - (((0, 0, c) : ℝ × ℝ × ℝ) + (0, 0, c) + (0, 0, c)) = (0, 0, c / 9) := by
    simp only [p507_rl0, p507_rl1, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.neg_mk, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  rw [e] at ht
  exact ht

theorem p507_L_axis (C : Set (ℝ × ℝ × ℝ)) (hC : IsClosed C) (h0 : ∀ p ∈ C, p507_rho0 p ∈ C)
    (h1 : ∀ p ∈ C, p507_rho1 p ∈ C) (h2 : ∀ p ∈ C, p507_rho2 p ∈ C) (h3 : ∀ p ∈ C, p507_rho3 p ∈ C) (c : ℝ) :
    ((0, 0, c) : ℝ × ℝ × ℝ) ∈ p507_L C := by
  obtain ⟨Z, hZ⟩ : ∃ Z : AddSubgroup ℝ, ∀ c : ℝ, c ∈ Z ↔ ((0, 0, c) : ℝ × ℝ × ℝ) ∈ p507_L C := by
    refine ⟨{ carrier := {c | ((0, 0, c) : ℝ × ℝ × ℝ) ∈ p507_L C}, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ },
      fun c => Iff.rfl⟩
    · intro a b ha hb
      have h := (p507_L C).add_mem ha hb
      rw [Prod.mk_add_mk, Prod.mk_add_mk, add_zero] at h
      exact h
    · exact (p507_L C).zero_mem
    · intro a ha
      have h := (p507_L C).neg_mem ha
      rw [Prod.neg_mk, Prod.neg_mk, neg_zero] at h
      exact h
  have hk : ∀ k : ℕ, 4 * (1 / 9 : ℝ) ^ k ∈ Z := by
    intro k
    induction k with
    | zero =>
      rw [hZ, pow_zero, mul_one]
      exact p507_L_four C hC h0 h1 h2 h3
    | succ k ih =>
      rw [hZ] at ih ⊢
      have h := p507_L_ninth C h0 h1 _ ih
      rw [show 4 * (1 / 9 : ℝ) ^ (k + 1) = 4 * (1 / 9 : ℝ) ^ k / 9 by ring]
      exact h
  have hd : Dense (Z : Set ℝ) := by
    apply AddSubgroup.dense_of_not_isolated_zero
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 4 by linarith) (show (1 / 9 : ℝ) < 1 by norm_num)
    refine ⟨4 * (1 / 9 : ℝ) ^ n, hk n, ?_, ?_⟩
    · positivity
    · linarith
  have hcl : IsClosed (Z : Set ℝ) := by
    have e : (Z : Set ℝ) = (fun c : ℝ => ((0, 0, c) : ℝ × ℝ × ℝ)) ⁻¹' {w | w ∈ p507_L C} := by
      ext c
      exact hZ c
    rw [e]
    exact (p507_L_closed C hC).preimage (by fun_prop)
  have hu : (Z : Set ℝ) = Set.univ := by rw [← hcl.closure_eq]; exact hd.closure_eq
  have hc : c ∈ (Z : Set ℝ) := by rw [hu]; exact Set.mem_univ c
  exact (hZ c).mp hc

theorem p507_key (C : Set (ℝ × ℝ × ℝ)) (hC : IsClosed C) (hne : C.Nonempty) (h0 : ∀ p ∈ C, p507_rho0 p ∈ C)
    (h1 : ∀ p ∈ C, p507_rho1 p ∈ C) (h2 : ∀ p ∈ C, p507_rho2 p ∈ C) (h3 : ∀ p ∈ C, p507_rho3 p ∈ C) :
    C = Set.univ := by
  obtain ⟨⟨x0, y0, z0⟩, hp0⟩ := hne
  apply Set.eq_univ_of_forall
  rintro ⟨x, y, z⟩
  have hax := p507_L_axis C hC h0 h1 h2 h3
  have ha := hax ((z - z0) - ((-3 * ((x - x0) + (y - y0)) / 4) + (3 * ((x - x0) - (y - y0)) / 4)) / 3)
  have hb := p507_L_rl3 C h3 _ (hax (-3 * ((x - x0) + (y - y0)) / 4))
  have hc := p507_L_rl0 C h0 _ (hax (3 * ((x - x0) - (y - y0)) / 4))
  have hw := (p507_L C).add_mem ((p507_L C).add_mem ha hb) hc
  have h := (hw _ hp0).1
  rw [show ((x, y, z) : ℝ × ℝ × ℝ) = (x0, y0, z0) + (((0, 0, (z - z0) - ((-3 * ((x - x0) + (y - y0)) / 4) + (3 * ((x - x0) - (y - y0)) / 4)) / 3) : ℝ × ℝ × ℝ)
      + p507_rl3 (0, 0, -3 * ((x - x0) + (y - y0)) / 4) + p507_rl0 (0, 0, 3 * ((x - x0) - (y - y0)) / 4)) by
    simp only [p507_rl0, p507_rl3, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩]
  exact h

def p507_B : Set (ℝ × ℝ × ℝ) := {p | ∃ w : List (Fin 4), p = (1 / 4 : ℝ) •
    (p507_run w p507_m0 0 + p507_run w p507_m0 1 + p507_run w p507_m0 2 + p507_run w p507_m0 3)}

theorem p507_cl (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (hf : Continuous f) (B : Set (ℝ × ℝ × ℝ)) (h : ∀ p ∈ B, f p ∈ B) :
    ∀ p ∈ closure B, f p ∈ closure B := fun _ hp =>
  closure_mono (Set.image_subset_iff.mpr h) (image_closure_subset_closure_image hf (Set.mem_image_of_mem f hp))

theorem p507_rho0_m0 : (fun j => p507_rho0 (p507_m0 j)) = p507_mv 0 p507_m0 := by
  funext j
  rcases p507_fin4 j with rfl | rfl | rfl | rfl <;>
    simp only [p507_mv_0_0, p507_mv_0_1, p507_mv_0_2, p507_mv_0_3, p507_m0_0, p507_m0_1, p507_m0_2, p507_m0_3, p507_rho0,
      Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, Prod.mk.injEq] <;>
    norm_num

theorem p507_rho0_aff : p507_aff p507_rho0 := by
  rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ ⟨d1, d2, d3⟩ ⟨e1, e2, e3⟩
  simp only [p507_rho0, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem p507_rho0_avg (a b c d : ℝ × ℝ × ℝ) :
    p507_rho0 ((1 / 4 : ℝ) • (a + b + c + d))
      = (1 / 4 : ℝ) • (p507_rho0 a + p507_rho0 b + p507_rho0 c + p507_rho0 d) := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨d1, d2, d3⟩ := d
  simp only [p507_rho0, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem p507_B_inv0 : ∀ p ∈ p507_B, p507_rho0 p ∈ p507_B := by
  rintro _ ⟨w, rfl⟩
  refine ⟨w ++ [0], ?_⟩
  rw [p507_rho0_avg, p507_run_append]
  have e := p507_run_nat p507_rho0 p507_rho0_aff w p507_m0
  rw [p507_rho0_m0] at e
  show _ = (1 / 4 : ℝ) • (p507_run w (p507_mv 0 p507_m0) 0 + p507_run w (p507_mv 0 p507_m0) 1
    + p507_run w (p507_mv 0 p507_m0) 2 + p507_run w (p507_mv 0 p507_m0) 3)
  rw [e]

theorem p507_rho1_m0 : (fun j => p507_rho1 (p507_m0 j)) = p507_mv 1 p507_m0 := by
  funext j
  rcases p507_fin4 j with rfl | rfl | rfl | rfl <;>
    simp only [p507_mv_1_0, p507_mv_1_1, p507_mv_1_2, p507_mv_1_3, p507_m0_0, p507_m0_1, p507_m0_2, p507_m0_3, p507_rho1,
      Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, Prod.mk.injEq] <;>
    norm_num

theorem p507_rho1_aff : p507_aff p507_rho1 := by
  rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ ⟨d1, d2, d3⟩ ⟨e1, e2, e3⟩
  simp only [p507_rho1, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem p507_rho1_avg (a b c d : ℝ × ℝ × ℝ) :
    p507_rho1 ((1 / 4 : ℝ) • (a + b + c + d))
      = (1 / 4 : ℝ) • (p507_rho1 a + p507_rho1 b + p507_rho1 c + p507_rho1 d) := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨d1, d2, d3⟩ := d
  simp only [p507_rho1, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem p507_B_inv1 : ∀ p ∈ p507_B, p507_rho1 p ∈ p507_B := by
  rintro _ ⟨w, rfl⟩
  refine ⟨w ++ [1], ?_⟩
  rw [p507_rho1_avg, p507_run_append]
  have e := p507_run_nat p507_rho1 p507_rho1_aff w p507_m0
  rw [p507_rho1_m0] at e
  show _ = (1 / 4 : ℝ) • (p507_run w (p507_mv 1 p507_m0) 0 + p507_run w (p507_mv 1 p507_m0) 1
    + p507_run w (p507_mv 1 p507_m0) 2 + p507_run w (p507_mv 1 p507_m0) 3)
  rw [e]

theorem p507_rho2_m0 : (fun j => p507_rho2 (p507_m0 j)) = p507_mv 2 p507_m0 := by
  funext j
  rcases p507_fin4 j with rfl | rfl | rfl | rfl <;>
    simp only [p507_mv_2_0, p507_mv_2_1, p507_mv_2_2, p507_mv_2_3, p507_m0_0, p507_m0_1, p507_m0_2, p507_m0_3, p507_rho2,
      Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, Prod.mk.injEq] <;>
    norm_num

theorem p507_rho2_aff : p507_aff p507_rho2 := by
  rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ ⟨d1, d2, d3⟩ ⟨e1, e2, e3⟩
  simp only [p507_rho2, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem p507_rho2_avg (a b c d : ℝ × ℝ × ℝ) :
    p507_rho2 ((1 / 4 : ℝ) • (a + b + c + d))
      = (1 / 4 : ℝ) • (p507_rho2 a + p507_rho2 b + p507_rho2 c + p507_rho2 d) := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨d1, d2, d3⟩ := d
  simp only [p507_rho2, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem p507_B_inv2 : ∀ p ∈ p507_B, p507_rho2 p ∈ p507_B := by
  rintro _ ⟨w, rfl⟩
  refine ⟨w ++ [2], ?_⟩
  rw [p507_rho2_avg, p507_run_append]
  have e := p507_run_nat p507_rho2 p507_rho2_aff w p507_m0
  rw [p507_rho2_m0] at e
  show _ = (1 / 4 : ℝ) • (p507_run w (p507_mv 2 p507_m0) 0 + p507_run w (p507_mv 2 p507_m0) 1
    + p507_run w (p507_mv 2 p507_m0) 2 + p507_run w (p507_mv 2 p507_m0) 3)
  rw [e]

theorem p507_rho3_m0 : (fun j => p507_rho3 (p507_m0 j)) = p507_mv 3 p507_m0 := by
  funext j
  rcases p507_fin4 j with rfl | rfl | rfl | rfl <;>
    simp only [p507_mv_3_0, p507_mv_3_1, p507_mv_3_2, p507_mv_3_3, p507_m0_0, p507_m0_1, p507_m0_2, p507_m0_3, p507_rho3,
      Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, Prod.mk.injEq] <;>
    norm_num

theorem p507_rho3_aff : p507_aff p507_rho3 := by
  rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ ⟨d1, d2, d3⟩ ⟨e1, e2, e3⟩
  simp only [p507_rho3, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem p507_rho3_avg (a b c d : ℝ × ℝ × ℝ) :
    p507_rho3 ((1 / 4 : ℝ) • (a + b + c + d))
      = (1 / 4 : ℝ) • (p507_rho3 a + p507_rho3 b + p507_rho3 c + p507_rho3 d) := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨d1, d2, d3⟩ := d
  simp only [p507_rho3, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem p507_B_inv3 : ∀ p ∈ p507_B, p507_rho3 p ∈ p507_B := by
  rintro _ ⟨w, rfl⟩
  refine ⟨w ++ [3], ?_⟩
  rw [p507_rho3_avg, p507_run_append]
  have e := p507_run_nat p507_rho3 p507_rho3_aff w p507_m0
  rw [p507_rho3_m0] at e
  show _ = (1 / 4 : ℝ) • (p507_run w (p507_mv 3 p507_m0) 0 + p507_run w (p507_mv 3 p507_m0) 1
    + p507_run w (p507_mv 3 p507_m0) 2 + p507_run w (p507_mv 3 p507_m0) 3)
  rw [e]

theorem p507_model : Dense p507_B := by
  have hcl : closure p507_B = Set.univ := p507_key (closure p507_B) isClosed_closure
    ⟨_, subset_closure ⟨[], rfl⟩⟩
    (p507_cl p507_rho0 (by unfold p507_rho0; fun_prop) p507_B p507_B_inv0)
    (p507_cl p507_rho1 (by unfold p507_rho1; fun_prop) p507_B p507_B_inv1)
    (p507_cl p507_rho2 (by unfold p507_rho2; fun_prop) p507_B p507_B_inv2)
    (p507_cl p507_rho3 (by unfold p507_rho3; fun_prop) p507_B p507_B_inv3)
  exact dense_iff_closure_eq.mpr hcl

theorem p507_conj1 (s : Fin 4 → P3) (hs : p507_lab s) (w : List (Fin 4))
    (hb : barycenter (p507_img s) = barycenter (p507_img (p507_run w s))) :
    p507_img s = p507_img (p507_run w s) := by
  obtain ⟨r, hr, hrw⟩ := p507_reduce (V := P3) w
  rw [← hrw s] at hb ⊢
  cases r with
  | nil => rfl
  | cons i r =>
    exfalso
    have hl := (p507_reach s hs (i :: r)).2
    unfold barycenter at hb
    rw [p507_sum s hs, p507_sum _ hl] at hb
    have e := p507_run_nat (p507_psi s) (p507_psi_aff s) (i :: r) p507_m0
    rw [p507_psi_m0] at e
    have h0 := congrFun (p507_psi_m0 s) 0
    have h1 := congrFun (p507_psi_m0 s) 1
    have h2 := congrFun (p507_psi_m0 s) 2
    have h3 := congrFun (p507_psi_m0 s) 3
    rw [e] at hb
    rw [← h0, ← h1, ← h2, ← h3, p507_psi_avg, p507_psi_avg] at hb
    have hi := congrArg Prod.fst (p507_psi_inj s hs hb)
    have haff : p507_aff (Prod.fst : ℝ × ℝ × ℝ → ℝ) := by
      intro a b c d e
      simp only [Prod.fst_sub, Prod.smul_fst, Prod.fst_add]
    have e1 := p507_run_nat (Prod.fst : ℝ × ℝ × ℝ → ℝ) haff (i :: r) p507_m0
    have hne := p507_sum_ne i r hr
    have e2 : ∀ j, p507_run (i :: r) p507_c0 j = (p507_run (i :: r) p507_m0 j).1 := fun j => congrFun e1 j
    rw [e2 0, e2 1, e2 2, e2 3] at hne
    simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at hi
    rw [p507_m0_0, p507_m0_1, p507_m0_2, p507_m0_3] at hi
    apply hne
    linarith

theorem p507_conj2 (s : Fin 4 → P3) (hs : p507_lab s) :
    Dense {x : P3 | ∃ S : Finset P3, Relation.ReflTransGen Stack (p507_img s) S ∧ barycenter S = x} := by
  have hd := (p507_psi_surj s hs).denseRange.dense_image (p507_psi_cont s) p507_model
  refine hd.mono ?_
  rintro _ ⟨p, ⟨w, rfl⟩, rfl⟩
  refine ⟨p507_img (p507_run w s), (p507_reach s hs w).1, ?_⟩
  unfold barycenter
  rw [p507_sum _ (p507_reach s hs w).2, ← p507_psi_avg]
  have e := p507_run_nat (p507_psi s) (p507_psi_aff s) w p507_m0
  rw [p507_psi_m0] at e
  rw [e]

end Mo501423Corrected

open OMA.S_mo_501423 Mo501423Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_501423.main := by
  constructor
  · intro T₀ hT₀ S S' hS hS' hb
    have hSu : IsUnitRegTet S := p507_reach_unit T₀ S hT₀ hS
    obtain ⟨s, hs, rfl⟩ := p507_exists_lab S hSu
    have hSS' := Relation.ReflTransGen.trans (p507_symm _ _ hS) hS'
    obtain ⟨w, rfl⟩ := p507_walk s hs S' hSS'
    exact p507_conj1 s hs w hb
  · intro T₀ hT₀
    obtain ⟨s, hs, rfl⟩ := p507_exists_lab T₀ hT₀
    exact p507_conj2 s hs
