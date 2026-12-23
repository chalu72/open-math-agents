import OMAStatements.S_mo_284437

import Mathlib

/-!
# MathOverflow 284437 with a nonempty space

The witness is the one named in the header of the statement: S = ℕ, the product t-norm, the successor map, and
F p q x = (min p q + l x)/(max p q + l x) for x > 0 (0 for x ≤ 0), with l x = 1 + log(1 + x). The ratio (m + a)/(M + a) is
nondecreasing in a, so each F p q is monotone, and the Menger triangle inequality reduces to the sub-multiplicativity of
min/max for positive numbers. The successor map adds 1 to both points and l(x) ≤ 1 + l(x/2), so it is a probabilistic
contraction with k = 1/2. For p ≠ q, F p q x ≤ 1 − 1/(max p q + l x); a fundamental sequence is bounded and then eventually
constant, so the space is complete, while the successor map has no fixed point.
-/

namespace Mo284437Corrected
open OMA.S_mo_284437 Filter Topology

/-- The auxiliary function `1 + log (1 + x)`. -/
noncomputable def mgAux (x : ℝ) : ℝ := 1 + Real.log (1 + x)

/-- The distribution functions of the counterexample. -/
noncomputable def mgF (p q : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else (min (p : ℝ) (q : ℝ) + mgAux x) / (max (p : ℝ) (q : ℝ) + mgAux x)

theorem mgAux_one_le {x : ℝ} (hx : 0 ≤ x) : 1 ≤ mgAux x := by
  have h := Real.log_nonneg (show (1:ℝ) ≤ 1 + x by linarith)
  unfold mgAux
  linarith

theorem mgAux_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : mgAux x ≤ mgAux y := by
  have h := Real.log_le_log (show (0:ℝ) < 1 + x by linarith) (show 1 + x ≤ 1 + y by linarith)
  unfold mgAux
  linarith

theorem mgAux_half {x : ℝ} (hx : 0 < x) : mgAux x ≤ 1 + mgAux (1 / 2 * x) := by
  have h2 : (2:ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1:ℝ)
    linarith
  have hpos : (0:ℝ) < 1 + 1 / 2 * x := by linarith
  have h : Real.log (1 + x) ≤ Real.log (Real.exp 1 * (1 + 1 / 2 * x)) := by
    apply Real.log_le_log (by linarith)
    nlinarith
  rw [Real.log_mul (Real.exp_pos 1).ne' hpos.ne', Real.log_exp] at h
  unfold mgAux
  linarith

theorem mgF_nonpos (p q : ℕ) {x : ℝ} (hx : x ≤ 0) : mgF p q x = 0 := if_pos hx

theorem mgF_pos (p q : ℕ) {x : ℝ} (hx : 0 < x) :
    mgF p q x = (min (p : ℝ) (q : ℝ) + mgAux x) / (max (p : ℝ) (q : ℝ) + mgAux x) :=
  if_neg (not_le.mpr hx)

theorem mg_min_nonneg (p q : ℕ) : (0:ℝ) ≤ min (p : ℝ) (q : ℝ) :=
  le_min (Nat.cast_nonneg p) (Nat.cast_nonneg q)

theorem mg_max_nonneg (p q : ℕ) : (0:ℝ) ≤ max (p : ℝ) (q : ℝ) :=
  le_trans (Nat.cast_nonneg p) (le_max_left _ _)

theorem mg_ratio_mono {m M a b : ℝ} (hm : 0 ≤ m) (hmM : m ≤ M) (ha : 0 < a) (hab : a ≤ b) :
    (m + a) / (M + a) ≤ (m + b) / (M + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hmM) (sub_nonneg.mpr hab)]

theorem mgF_nonneg (p q : ℕ) (x : ℝ) : 0 ≤ mgF p q x := by
  rcases le_or_gt x 0 with hx | hx
  · exact (mgF_nonpos p q hx).ge
  · rw [mgF_pos p q hx]
    have h1 := mgAux_one_le hx.le
    exact div_nonneg (by linarith [mg_min_nonneg p q]) (by linarith [mg_max_nonneg p q])

theorem mgF_mono (p q : ℕ) : Monotone (mgF p q) := by
  intro x y hxy
  rcases le_or_gt x 0 with hx | hx
  · rw [mgF_nonpos p q hx]
    exact mgF_nonneg p q y
  · have hy : 0 < y := lt_of_lt_of_le hx hxy
    rw [mgF_pos p q hx, mgF_pos p q hy]
    exact mg_ratio_mono (mg_min_nonneg p q) min_le_max
      (by linarith [mgAux_one_le hx.le]) (mgAux_mono hx.le hxy)

theorem mgF_symm (p q : ℕ) : mgF p q = mgF q p := by
  funext x
  unfold mgF
  rw [min_comm, max_comm]

theorem mgF_leftCont (p q : ℕ) (x : ℝ) : ContinuousWithinAt (mgF p q) (Set.Iio x) x := by
  rcases le_or_gt x 0 with hx | hx
  · have hc : ContinuousWithinAt (fun _ : ℝ => (0:ℝ)) (Set.Iio x) x := continuousWithinAt_const
    refine hc.congr (fun y hy => ?_) (mgF_nonpos p q hx)
    exact mgF_nonpos p q (le_trans (le_of_lt hy) hx)
  · have h1 := mgAux_one_le hx.le
    have hl : ContinuousAt mgAux x := by
      have h0 : ContinuousAt (fun y : ℝ => 1 + y) x := continuousAt_const.add continuousAt_id
      exact continuousAt_const.add (h0.log (by linarith))
    have hc : ContinuousAt (fun y : ℝ =>
        (min (p : ℝ) (q : ℝ) + mgAux y) / (max (p : ℝ) (q : ℝ) + mgAux y)) x :=
      (continuousAt_const.add hl).div (continuousAt_const.add hl)
        (by linarith [mg_max_nonneg p q])
    refine ContinuousAt.continuousWithinAt (hc.congr ?_)
    filter_upwards [lt_mem_nhds hx] with y hy
    exact (mgF_pos p q hy).symm

theorem mgF_bot (p q : ℕ) : Filter.Tendsto (mgF p q) Filter.atBot (nhds 0) := by
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Filter.eventually_le_atBot (0:ℝ)] with y hy
  exact (mgF_nonpos p q hy).symm

theorem mgAux_top : Filter.Tendsto mgAux Filter.atTop Filter.atTop := by
  have h0 : Filter.Tendsto (fun y : ℝ => 1 + y) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ _ Filter.tendsto_id
  exact Filter.tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp h0)

theorem mgF_top (p q : ℕ) : Filter.Tendsto (mgF p q) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun y : ℝ => max (p : ℝ) (q : ℝ) + mgAux y)
      Filter.atTop Filter.atTop := Filter.tendsto_atTop_add_const_left _ _ mgAux_top
  have h2 : Filter.Tendsto (fun y : ℝ =>
      1 - (max (p : ℝ) (q : ℝ) - min (p : ℝ) (q : ℝ)) / (max (p : ℝ) (q : ℝ) + mgAux y))
      Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub (h1.const_div_atTop _)
  rw [sub_zero] at h2
  refine Filter.Tendsto.congr' ?_ h2
  filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with y hy
  have h3 := mgAux_one_le hy.le
  have h4 : max (p : ℝ) (q : ℝ) + mgAux y ≠ 0 := by linarith [mg_max_nonneg p q]
  rw [mgF_pos p q hy, eq_div_iff h4, sub_mul, div_mul_cancel₀ _ h4]
  ring

/-- For different points the distance from `1` is bounded below. -/
theorem mgF_ne_bound {p q : ℕ} (hpq : p ≠ q) {x : ℝ} (hx : 0 < x) :
    mgF p q x ≤ 1 - 1 / (max (p : ℝ) (q : ℝ) + mgAux x) := by
  have h3 := mgAux_one_le hx.le
  have h4 : 0 < max (p : ℝ) (q : ℝ) + mgAux x := by linarith [mg_max_nonneg p q]
  have h5 : min (p : ℝ) (q : ℝ) + 1 ≤ max (p : ℝ) (q : ℝ) := by
    rcases lt_or_gt_of_ne hpq with h | h
    · have h' : (p : ℝ) + 1 ≤ q := by exact_mod_cast h
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      exact h'
    · have h' : (q : ℝ) + 1 ≤ p := by exact_mod_cast h
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      exact h'
  rw [mgF_pos p q hx, div_le_iff₀ h4, sub_mul, div_mul_cancel₀ _ h4.ne']
  linarith

theorem mgF_eq_one_iff (p q : ℕ) : (∀ x, 0 < x → mgF p q x = 1) ↔ p = q := by
  constructor
  · intro h
    by_contra hpq
    have h1 := mgF_ne_bound hpq one_pos
    rw [h 1 one_pos] at h1
    have h3 := mgAux_one_le (zero_le_one (α := ℝ))
    have h4 : 0 < 1 / (max (p : ℝ) (q : ℝ) + mgAux 1) :=
      one_div_pos.mpr (by linarith [mg_max_nonneg p q])
    linarith
  · rintro rfl x hx
    rw [mgF_pos p p hx, min_self, max_self]
    have h3 := mgAux_one_le hx.le
    have h5 : (0:ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    exact div_self (by linarith)

theorem mg_minmax_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : min a b / max a b ≤ a / b :=
  div_le_div₀ ha.le (min_le_left a b) hb (le_max_right a b)

theorem mg_minmax_mul {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    min a b / max a b * (min b c / max b c) ≤ min a c / max a c := by
  have n2 : 0 ≤ min b c / max b c :=
    div_nonneg (le_min hb.le hc.le) (le_trans hb.le (le_max_left _ _))
  rcases le_total a c with h | h
  · rw [min_eq_left h, max_eq_right h]
    calc min a b / max a b * (min b c / max b c) ≤ a / b * (b / c) :=
          mul_le_mul (mg_minmax_le ha hb) (mg_minmax_le hb hc) n2 (div_pos ha hb).le
      _ = a / c := by field_simp
  · rw [min_eq_right h, max_eq_left h]
    have e1 : min a b / max a b ≤ b / a := by
      rw [min_comm, max_comm]
      exact mg_minmax_le hb ha
    have e2 : min b c / max b c ≤ c / b := by
      rw [min_comm, max_comm]
      exact mg_minmax_le hc hb
    calc min a b / max a b * (min b c / max b c) ≤ b / a * (c / b) :=
          mul_le_mul e1 e2 n2 (div_pos hb ha).le
      _ = c / a := by field_simp

theorem mgF_triangle (p q r : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    mgF p q x * mgF q r y ≤ mgF p r (x + y) := by
  rcases hx.eq_or_lt with h | hx'
  · rw [mgF_nonpos p q h.ge, zero_mul]
    exact mgF_nonneg _ _ _
  · have hs : 0 < x + y := by linarith
    have h1 : mgF p q x ≤ mgF p q (x + y) := mgF_mono p q (by linarith)
    have h2 : mgF q r y ≤ mgF q r (x + y) := mgF_mono q r (by linarith)
    refine le_trans (mul_le_mul h1 h2 (mgF_nonneg _ _ _) (mgF_nonneg _ _ _)) ?_
    have h3 := mgAux_one_le hs.le
    have hp : (0:ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hq : (0:ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hr : (0:ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    rw [mgF_pos p q hs, mgF_pos q r hs, mgF_pos p r hs]
    simp only [← min_add_add_right, ← max_add_add_right]
    exact mg_minmax_mul (by linarith) (by linarith) (by linarith)

theorem mgF_contr (p q : ℕ) (x : ℝ) (hx : 0 < x) :
    mgF p q x ≤ mgF (p + 1) (q + 1) (1 / 2 * x) := by
  have hx2 : 0 < 1 / 2 * x := by linarith
  have h := mg_ratio_mono (mg_min_nonneg p q) (min_le_max (a := (p : ℝ)) (b := (q : ℝ)))
    (show 0 < mgAux x by linarith [mgAux_one_le hx.le]) (mgAux_half hx)
  rw [mgF_pos p q hx, mgF_pos _ _ hx2]
  push_cast
  rw [min_add_add_right, max_add_add_right, add_assoc, add_assoc]
  exact h

/-- A fundamental sequence is bounded, hence eventually constant. -/
theorem mgF_complete (u : ℕ → ℕ)
    (hu : ∀ ε > 0, ∀ lam > 0, ∃ M : ℕ, ∀ n ≥ M, ∀ m ≥ M, mgF (u n) (u m) ε > 1 - lam) :
    ∃ p : ℕ, ∀ ε > 0, ∀ lam > 0, ∃ M : ℕ, ∀ n ≥ M, mgF (u n) p ε > 1 - lam := by
  have ha := mgAux_one_le (zero_le_one (α := ℝ))
  obtain ⟨M, hM⟩ := hu 1 one_pos (1 / 2) (by norm_num)
  have hB : ∀ m ≥ M, (u m : ℝ) ≤ 2 * (u M : ℝ) + mgAux 1 := by
    intro m hm
    have h := hM M le_rfl m hm
    have h4 : 0 < max (u M : ℝ) (u m : ℝ) + mgAux 1 := by linarith [mg_max_nonneg (u M) (u m)]
    rw [mgF_pos _ _ one_pos, gt_iff_lt, lt_div_iff₀ h4] at h
    have h5 := min_le_left (u M : ℝ) (u m : ℝ)
    have h6 := le_max_right (u M : ℝ) (u m : ℝ)
    linarith
  have h0 : (0:ℝ) ≤ (u M : ℝ) := Nat.cast_nonneg _
  have hC : 0 < 2 * (u M : ℝ) + mgAux 1 + mgAux 1 := by linarith
  obtain ⟨N, hN⟩ := hu 1 one_pos (1 / (2 * (u M : ℝ) + mgAux 1 + mgAux 1)) (one_div_pos.mpr hC)
  have hconst : ∀ n ≥ max M N, u n = u (max M N) := by
    intro n hn
    by_contra hne
    have h1 := hN n (le_trans (le_max_right _ _) hn) (max M N) (le_max_right _ _)
    have h2 := mgF_ne_bound hne one_pos
    have h3 : max (u n : ℝ) (u (max M N) : ℝ) ≤ 2 * (u M : ℝ) + mgAux 1 :=
      max_le (hB n (le_trans (le_max_left _ _) hn)) (hB _ (le_max_left _ _))
    have h4 : 1 / (2 * (u M : ℝ) + mgAux 1 + mgAux 1)
        ≤ 1 / (max (u n : ℝ) (u (max M N) : ℝ) + mgAux 1) :=
      one_div_le_one_div_of_le (by linarith [mg_max_nonneg (u n) (u (max M N))]) (by linarith)
    linarith
  refine ⟨u (max M N), fun ε hε lam hlam => ⟨max M N, fun n hn => ?_⟩⟩
  rw [hconst n hn, (mgF_eq_one_iff _ _).mpr rfl ε hε]
  linarith

end Mo284437Corrected

open OMA.S_mo_284437 Mo284437Corrected Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_284437.main := by
  refine ⟨ℕ, fun a b => a * b, mgF, fun n => n + 1, ⟨0⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_,
    ⟨fun p q => ⟨mgF_mono p q, mgF_leftCont p q, mgF_bot p q, mgF_top p q⟩,
      fun p q => mgF_nonpos p q le_rfl, mgF_eq_one_iff, mgF_symm, mgF_triangle⟩,
    mgF_complete, ⟨1 / 2, by norm_num, by norm_num, mgF_contr⟩, fun p => Nat.succ_ne_self p⟩
  · intro a ha b hb
    exact ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩
  · intro a _ b _
    exact mul_comm a b
  · intro a _ b hb c hc d _ hac hbd
    exact mul_le_mul hac hbd hb.1 hc.1
  · intro a _ b _ c _
    exact (mul_assoc a b c).symm
  · intro a _
    exact mul_one a
  · exact (continuous_fst.mul continuous_snd).continuousOn
