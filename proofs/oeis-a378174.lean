import OMAStatements.S_oeis_a378174

import Mathlib

/-!
# A378174: the explicit formula a(n) = 2n·floor((n+1)/5) for n ≡ 3 (mod 5)

Upper bound (`cw_upper`, every n): in one row two across starts are at least 5 apart (a word of length ≥ 4 and a
black square), so a row has at most floor((n+1)/5) starts; the same for columns; hence clues ≤ 2n·floor((n+1)/5).
Lower bound for n = 5m + 3, m ≥ 1 (`cwGrid`): give index k the class 3 for k ≤ 3, the class 4 for k ≥ 5m − 1 and
k mod 5 otherwise; the square (i, j) is black exactly when class(j) = τ(class(i)) for the involution τ swapping
0 ↔ 4 and 2 ↔ 3. Every row then has exactly m across words, each of length ≥ 4 (`cw_st`, `cw_run`,
`cw_across_count`); the grid is symmetric under transposition, so the same holds for columns, and under the
180° rotation (`cwCls_rev`, `cw_rho_tau`). Connectivity (`cw_conn`): every white square is joined to a white
square of the row above (`cw_up`) and every white square of row 0 to (0, 0) (`cw_row0`).
The grid has 2·(5m+3)·m clues (`cw_clues`), which equals the upper bound. For m = 0 (n = 3) both sides are 0.
-/

namespace OeisA378174Corrected
open OMA.S_oeis_a378174

/-! ### Stage A: the upper bound `clues g ≤ 2 * n * ((n + 1) / 5)` for every admissible grid -/

theorem cw_cellAt_lt {n : ℕ} (g : Fin n → Fin n → Bool) (i j : ℕ) (h : cellAt g i j = true) :
    i < n ∧ j < n := by
  unfold cellAt at h
  by_cases hh : i < n ∧ j < n
  · exact hh
  · rw [dif_neg hh] at h
    exact absurd h (by decide)

theorem cw_gap_across {n : ℕ} (g : Fin n → Fin n → Bool)
    (hA : ∀ i j : ℕ, i < n → j < n → acrossStart g i j → ∀ k < 4, cellAt g i (j + k) = true)
    (i j j' : ℕ) (hi : i < n) (hj : j < n) (h : acrossStart g i j) (h' : acrossStart g i j')
    (hlt : j < j') : j + 5 ≤ j' := by
  by_contra hc
  have h1 := hA i j hi hj h (j' - 1 - j) (by omega)
  rw [show j + (j' - 1 - j) = j' - 1 by omega] at h1
  rcases h'.2 with h0 | h0
  · omega
  · rw [h1] at h0
    exact absurd h0 (by decide)

theorem cw_gap_down {n : ℕ} (g : Fin n → Fin n → Bool)
    (hD : ∀ i j : ℕ, i < n → j < n → downStart g i j → ∀ k < 4, cellAt g (i + k) j = true)
    (i i' j : ℕ) (hi : i < n) (hj : j < n) (h : downStart g i j) (h' : downStart g i' j)
    (hlt : i < i') : i + 5 ≤ i' := by
  by_contra hc
  have h1 := hD i j hi hj h (i' - 1 - i) (by omega)
  rw [show i + (i' - 1 - i) = i' - 1 by omega] at h1
  rcases h'.2 with h0 | h0
  · omega
  · rw [h1] at h0
    exact absurd h0 (by decide)

theorem cw_across_le {n : ℕ} (g : Fin n → Fin n → Bool)
    (hA : ∀ i j : ℕ, i < n → j < n → acrossStart g i j → ∀ k < 4, cellAt g i (j + k) = true) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => acrossStart g p.1 p.2)).card ≤
      n * ((n + 1) / 5) := by
  have hc : n * ((n + 1) / 5) =
      ((Finset.univ : Finset (Fin n)) ×ˢ Finset.range ((n + 1) / 5)).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_range]
  rw [hc]
  apply Finset.card_le_card_of_injOn (fun p : Fin n × Fin n => (p.1, p.2.val / 5))
  · intro p hp
    have hp' : acrossStart g p.1.val p.2.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have h3 := (cw_cellAt_lt g _ _ (hA p.1.val p.2.val p.1.isLt p.2.isLt hp' 3 (by omega))).2
    refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩)
    show p.2.val / 5 < (n + 1) / 5
    omega
  · intro p hp q hq hpq
    have hp' : acrossStart g p.1.val p.2.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have hq' : acrossStart g q.1.val q.2.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨e1, e2⟩ := hpq
    rw [← e1] at hq'
    refine Prod.ext e1 (Fin.ext ?_)
    rcases Nat.lt_trichotomy p.2.val q.2.val with hl | he | hl
    · have := cw_gap_across g hA _ _ _ p.1.isLt p.2.isLt hp' hq' hl
      omega
    · exact he
    · have := cw_gap_across g hA _ _ _ p.1.isLt q.2.isLt hq' hp' hl
      omega

theorem cw_down_le {n : ℕ} (g : Fin n → Fin n → Bool)
    (hD : ∀ i j : ℕ, i < n → j < n → downStart g i j → ∀ k < 4, cellAt g (i + k) j = true) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => downStart g p.1 p.2)).card ≤
      n * ((n + 1) / 5) := by
  have hc : n * ((n + 1) / 5) =
      ((Finset.univ : Finset (Fin n)) ×ˢ Finset.range ((n + 1) / 5)).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_range]
  rw [hc]
  apply Finset.card_le_card_of_injOn (fun p : Fin n × Fin n => (p.2, p.1.val / 5))
  · intro p hp
    have hp' : downStart g p.1.val p.2.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have h3 := (cw_cellAt_lt g _ _ (hD p.1.val p.2.val p.1.isLt p.2.isLt hp' 3 (by omega))).1
    refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩)
    show p.1.val / 5 < (n + 1) / 5
    omega
  · intro p hp q hq hpq
    have hp' : downStart g p.1.val p.2.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have hq' : downStart g q.1.val q.2.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨e1, e2⟩ := hpq
    rw [← e1] at hq'
    refine Prod.ext (Fin.ext ?_) e1
    rcases Nat.lt_trichotomy p.1.val q.1.val with hl | he | hl
    · have := cw_gap_down g hD _ _ _ p.1.isLt p.2.isLt hp' hq' hl
      omega
    · exact he
    · have := cw_gap_down g hD _ _ _ q.1.isLt p.2.isLt hq' hp' hl
      omega

theorem cw_upper {n : ℕ} (g : Fin n → Fin n → Bool) (h : Admissible g) :
    clues g ≤ 2 * n * ((n + 1) / 5) := by
  obtain ⟨_, hA, hD, _⟩ := h
  have h1 := cw_across_le g hA
  have h2 := cw_down_le g hD
  have e : 2 * n * ((n + 1) / 5) = n * ((n + 1) / 5) + n * ((n + 1) / 5) := by ring
  unfold clues
  rw [e]
  exact Nat.add_le_add h1 h2

/-! ### Stage B: the grid family for `n = 5 * m + 3`, `m ≥ 1` -/

/-- Class of a row or column index: `3333 (40123)^(m-1) 4444`. -/
def cwCls (m k : ℕ) : ℕ := if k ≤ 3 then 3 else if 5 * m ≤ k + 1 then 4 else k % 5

/-- The involution `(0 4)(2 3)(1)` on classes. -/
def cwTau (c : ℕ) : ℕ :=
  if c = 0 then 4 else if c = 4 then 0 else if c = 2 then 3 else if c = 3 then 2 else c

/-- The permutation `(0 2)(3 4)(1)` on classes (effect of the 180-degree rotation). -/
def cwRho (c : ℕ) : ℕ :=
  if c = 0 then 2 else if c = 2 then 0 else if c = 3 then 4 else if c = 4 then 3 else c

/-- The grid: the square `(i, j)` is black iff `cls j = τ (cls i)`. -/
def cwGrid (m : ℕ) : Fin (5 * m + 3) → Fin (5 * m + 3) → Bool :=
  fun i j => decide (cwCls m j.val ≠ cwTau (cwCls m i.val))

/-- `(i, j)` is a white square of the grid (on natural numbers). -/
def cwWh (m i j : ℕ) : Prop :=
  i < 5 * m + 3 ∧ j < 5 * m + 3 ∧ cwCls m j ≠ cwTau (cwCls m i)

/-- The `t`-th across start of a row whose black squares are the columns of class `v`. -/
def cwSt (v t : ℕ) : ℕ := if t = 0 then (if v = 3 then 4 else 0) else 5 * t + (v + 1) % 5

theorem cwCls_cases (m k : ℕ) :
    (k ≤ 3 ∧ cwCls m k = 3) ∨ (3 < k ∧ 5 * m ≤ k + 1 ∧ cwCls m k = 4) ∨
      (3 < k ∧ k + 1 < 5 * m ∧ cwCls m k = k % 5) := by
  unfold cwCls
  split_ifs <;> omega

theorem cwTau_cases (c : ℕ) :
    (c = 0 ∧ cwTau c = 4) ∨ (c = 4 ∧ cwTau c = 0) ∨ (c = 2 ∧ cwTau c = 3) ∨
      (c = 3 ∧ cwTau c = 2) ∨ (c ≠ 0 ∧ c ≠ 4 ∧ c ≠ 2 ∧ c ≠ 3 ∧ cwTau c = c) := by
  unfold cwTau
  split_ifs <;> omega

theorem cwRho_cases (c : ℕ) :
    (c = 0 ∧ cwRho c = 2) ∨ (c = 2 ∧ cwRho c = 0) ∨ (c = 3 ∧ cwRho c = 4) ∨
      (c = 4 ∧ cwRho c = 3) ∨ (c ≠ 0 ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 4 ∧ cwRho c = c) := by
  unfold cwRho
  split_ifs <;> omega

theorem cwCls_lt (m k : ℕ) : cwCls m k < 5 := by
  have h := cwCls_cases m k
  omega

theorem cwTau_lt (c : ℕ) (h : c < 5) : cwTau c < 5 := by
  have h1 := cwTau_cases c
  omega

theorem cwCls_rev (m k : ℕ) (hm : 1 ≤ m) (hk : k < 5 * m + 3) :
    cwCls m (5 * m + 3 - (k + 1)) = cwRho (cwCls m k) := by
  have h1 := cwCls_cases m k
  have h2 := cwCls_cases m (5 * m + 3 - (k + 1))
  have h3 := cwRho_cases (cwCls m k)
  omega

theorem cw_rho_tau (x y : ℕ) (hx : x < 5) (hy : y < 5) :
    (cwRho y = cwTau (cwRho x)) ↔ (y = cwTau x) := by
  interval_cases x <;> interval_cases y <;> decide

theorem cw_sym_aux (m i j : ℕ) (hm : 1 ≤ m) (hi : i < 5 * m + 3) (hj : j < 5 * m + 3) :
    (cwCls m (5 * m + 3 - (j + 1)) = cwTau (cwCls m (5 * m + 3 - (i + 1)))) ↔
      (cwCls m j = cwTau (cwCls m i)) := by
  rw [cwCls_rev m j hm hj, cwCls_rev m i hm hi]
  exact cw_rho_tau _ _ (cwCls_lt m i) (cwCls_lt m j)

theorem cw_cell (m i j : ℕ) : cellAt (cwGrid m) i j = true ↔ cwWh m i j := by
  unfold cellAt cwWh
  by_cases h : i < 5 * m + 3 ∧ j < 5 * m + 3
  · rw [dif_pos h]
    simp only [cwGrid, decide_eq_true_eq]
    exact ⟨fun h' => ⟨h.1, h.2, h'⟩, fun h' => h'.2.2⟩
  · rw [dif_neg h]
    exact ⟨fun h' => absurd h' (by decide), fun h' => absurd ⟨h'.1, h'.2.1⟩ h⟩

theorem cw_cell_false (m i j : ℕ) : cellAt (cwGrid m) i j = false ↔ ¬ cwWh m i j := by
  rw [← cw_cell, Bool.not_eq_true]

theorem cw_wh_symm (m i j : ℕ) (h : cwWh m i j) : cwWh m j i := by
  unfold cwWh at h ⊢
  have h1 := cwTau_cases (cwCls m i)
  have h2 := cwTau_cases (cwCls m j)
  omega

theorem cw_cellAt_symm (m i j : ℕ) : cellAt (cwGrid m) i j = cellAt (cwGrid m) j i := by
  rw [Bool.eq_iff_iff, cw_cell, cw_cell]
  exact ⟨cw_wh_symm m i j, cw_wh_symm m j i⟩

theorem cw_down_iff (m i j : ℕ) :
    downStart (cwGrid m) i j ↔ acrossStart (cwGrid m) j i := by
  unfold downStart acrossStart
  rw [cw_cellAt_symm m i j, cw_cellAt_symm m (i - 1) j]

/-- One-dimensional fact: after a column of class `v` (or at the left edge) come at least four
columns of other classes inside the grid. -/
theorem cw_run (m v j : ℕ) (hm : 1 ≤ m) (hj : j < 5 * m + 3) (h1 : cwCls m j ≠ v)
    (h2 : j = 0 ∨ cwCls m (j - 1) = v) (k : ℕ) (hk : k < 4) :
    j + k < 5 * m + 3 ∧ cwCls m (j + k) ≠ v := by
  have c1 := cwCls_cases m j
  have c2 := cwCls_cases m (j - 1)
  have c3 := cwCls_cases m (j + k)
  omega

/-- The explicit across starts of a row whose black columns are those of class `v`. -/
theorem cw_st (m v t : ℕ) (hv : v < 5) (ht : t < m) :
    cwSt v t < 5 * m + 3 ∧ cwCls m (cwSt v t) ≠ v ∧
      (cwSt v t = 0 ∨ cwCls m (cwSt v t - 1) = v) := by
  obtain ⟨s, hs⟩ : ∃ s, s = cwSt v t := ⟨_, rfl⟩
  rw [← hs]
  have c1 := cwCls_cases m s
  have c2 := cwCls_cases m (s - 1)
  unfold cwSt at hs
  split_ifs at hs <;> omega

theorem cw_st_inj (v t t' : ℕ) (h : cwSt v t = cwSt v t') : t = t' := by
  unfold cwSt at h
  split_ifs at h <;> omega

theorem cw_across (m : ℕ) (hm : 1 ≤ m) (i j : ℕ) (hi : i < 5 * m + 3) (hj : j < 5 * m + 3)
    (hs : acrossStart (cwGrid m) i j) (k : ℕ) (hk : k < 4) :
    cellAt (cwGrid m) i (j + k) = true := by
  obtain ⟨h1, h2⟩ := hs
  rw [cw_cell] at h1
  rw [cw_cell_false] at h2
  rw [cw_cell]
  have h3 : j = 0 ∨ cwCls m (j - 1) = cwTau (cwCls m i) := by
    rcases h2 with h2 | h2
    · exact Or.inl h2
    · right
      by_contra hne
      exact h2 ⟨hi, by omega, hne⟩
  have h4 := cw_run m (cwTau (cwCls m i)) j hm hj h1.2.2 h3 k hk
  exact ⟨hi, h4.1, h4.2⟩

theorem cw_across_count (m : ℕ) :
    (5 * m + 3) * m ≤ ((Finset.univ : Finset (Fin (5 * m + 3) × Fin (5 * m + 3))).filter
      (fun p => acrossStart (cwGrid m) p.1 p.2)).card := by
  have hc : (5 * m + 3) * m =
      ((Finset.univ : Finset (Fin (5 * m + 3))) ×ˢ Finset.range m).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_range]
  rw [hc]
  apply Finset.card_le_card_of_injOn (fun p : Fin (5 * m + 3) × ℕ =>
    ((p.1, ⟨cwSt (cwTau (cwCls m p.1.val)) p.2 % (5 * m + 3), Nat.mod_lt _ (by omega)⟩) :
      Fin (5 * m + 3) × Fin (5 * m + 3)))
  · intro p hp
    have ht : p.2 < m := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp)).2
    obtain ⟨q1, q2, q3⟩ := cw_st m (cwTau (cwCls m p.1.val)) p.2
      (cwTau_lt _ (cwCls_lt m _)) ht
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    show acrossStart (cwGrid m) p.1.val (cwSt (cwTau (cwCls m p.1.val)) p.2 % (5 * m + 3))
    rw [Nat.mod_eq_of_lt q1]
    refine ⟨(cw_cell m _ _).mpr ⟨p.1.isLt, q1, q2⟩, ?_⟩
    rcases q3 with q3 | q3
    · exact Or.inl q3
    · right
      rw [cw_cell_false]
      intro hw
      exact hw.2.2 q3
  · intro p hp q hq hpq
    have htp : p.2 < m := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp)).2
    have htq : q.2 < m := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp hq)).2
    obtain ⟨b1, _, _⟩ := cw_st m (cwTau (cwCls m p.1.val)) p.2
      (cwTau_lt _ (cwCls_lt m _)) htp
    obtain ⟨b2, _, _⟩ := cw_st m (cwTau (cwCls m q.1.val)) q.2
      (cwTau_lt _ (cwCls_lt m _)) htq
    simp only [Prod.mk.injEq, Fin.mk.injEq] at hpq
    obtain ⟨e1, e2⟩ := hpq
    rw [Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2, ← e1] at e2
    exact Prod.ext e1 (cw_st_inj _ _ _ e2)

theorem cw_down_count (m : ℕ) :
    (5 * m + 3) * m ≤ ((Finset.univ : Finset (Fin (5 * m + 3) × Fin (5 * m + 3))).filter
      (fun p => downStart (cwGrid m) p.1 p.2)).card := by
  refine le_trans (cw_across_count m) ?_
  apply Finset.card_le_card_of_injOn
    (fun p : Fin (5 * m + 3) × Fin (5 * m + 3) => (p.2, p.1))
  · intro p hp
    have h : acrossStart (cwGrid m) p.1.val p.2.val :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    show downStart (cwGrid m) p.2.val p.1.val
    exact (cw_down_iff m _ _).mpr h
  · intro p _ q _ hpq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext hpq.2 hpq.1

/-! ### Stage C: connectivity of the white squares -/

/-- Two white squares of the grid sharing an edge (on natural numbers). -/
def cwStep (m : ℕ) (p q : ℕ × ℕ) : Prop :=
  cwWh m p.1 p.2 ∧ cwWh m q.1 q.2 ∧
    ((p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
      (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1)))

theorem cw_step_symm (m : ℕ) (p q : ℕ × ℕ) (h : cwStep m p q) : cwStep m q p := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2, h1, ?_⟩
  rcases h3 with ⟨e, d⟩ | ⟨e, d⟩
  · exact Or.inl ⟨e.symm, d.symm⟩
  · exact Or.inr ⟨e.symm, d.symm⟩

theorem cw_rtg_symm {α : Type} (r : α → α → Prop) (hr : ∀ x y, r x y → r y x) (x y : α)
    (h : Relation.ReflTransGen r x y) : Relation.ReflTransGen r y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hr _ _ hbc) ih

theorem cw_hrun (m i j1 j2 : ℕ) (hle : j1 ≤ j2) (h : ∀ x, j1 ≤ x → x ≤ j2 → cwWh m i x) :
    Relation.ReflTransGen (cwStep m) (i, j1) (i, j2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact Relation.ReflTransGen.refl
  | succ d ih =>
    refine Relation.ReflTransGen.tail (ih (fun x h1 h2 => h x h1 (by omega))) ?_
    exact ⟨h (j1 + d) (by omega) (by omega), h (j1 + (d + 1)) (by omega) (by omega),
      Or.inl ⟨rfl, Or.inl rfl⟩⟩

theorem cw_vrun (m j i1 i2 : ℕ) (hle : i1 ≤ i2) (h : ∀ x, i1 ≤ x → x ≤ i2 → cwWh m x j) :
    Relation.ReflTransGen (cwStep m) (i1, j) (i2, j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact Relation.ReflTransGen.refl
  | succ d ih =>
    refine Relation.ReflTransGen.tail (ih (fun x h1 h2 => h x h1 (by omega))) ?_
    exact ⟨h (i1 + d) (by omega) (by omega), h (i1 + (d + 1)) (by omega) (by omega),
      Or.inr ⟨rfl, Or.inl rfl⟩⟩

theorem cw_succ_cls (m r : ℕ) :
    (cwCls m r = 3 ∧ cwCls m (r + 1) = 3) ∨ (cwCls m r = 3 ∧ cwCls m (r + 1) = 4) ∨
    (cwCls m r = 4 ∧ cwCls m (r + 1) = 0) ∨ (cwCls m r = 0 ∧ cwCls m (r + 1) = 1) ∨
    (cwCls m r = 1 ∧ cwCls m (r + 1) = 2) ∨ (cwCls m r = 2 ∧ cwCls m (r + 1) = 3) ∨
    (cwCls m r = 4 ∧ cwCls m (r + 1) = 4) := by
  have h1 := cwCls_cases m r
  have h2 := cwCls_cases m (r + 1)
  omega

/-- A white square below a black one: step right and go up, or (under the left bar) walk right
to column 4, or (under the right bar) walk left to column `5 * m - 2`. -/
theorem cw_up_cover (m : ℕ) (hm : 1 ≤ m) (r j : ℕ) (h : cwWh m (r + 1) j) (h0 : ¬ cwWh m r j) :
    (cwWh m (r + 1) (j + 1) ∧ cwWh m r (j + 1)) ∨
    (j ≤ 3 ∧ (∀ x, x ≤ 4 → cwWh m (r + 1) x) ∧ cwWh m r 4) ∨
    (5 * m ≤ j + 1 ∧ (∀ x, 5 * m ≤ x + 2 → x < 5 * m + 3 → cwWh m (r + 1) x) ∧
      cwWh m r (5 * m - 2)) := by
  unfold cwWh at h h0 ⊢
  obtain ⟨hr, hj, hw⟩ := h
  have hb : cwCls m j = cwTau (cwCls m r) := by
    by_contra hne
    exact h0 ⟨by omega, hj, hne⟩
  have t0 : cwTau 0 = 4 := by decide
  have t1 : cwTau 1 = 1 := by decide
  have t2 : cwTau 2 = 3 := by decide
  have t3 : cwTau 3 = 2 := by decide
  have t4 : cwTau 4 = 0 := by decide
  have c1 := cwCls_cases m j
  have c2 := cwCls_cases m (j + 1)
  rcases cw_succ_cls m r with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ |
    ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1] at hb
    rw [e2] at hw
    exact absurd hb hw
  · rw [e1] at hb
    rw [e2] at hw
    rw [e1, e2]
    left
    omega
  · rw [e1] at hb
    rw [e2] at hw
    rw [e1, e2]
    left
    omega
  · rw [e1] at hb
    rw [e2] at hw
    rw [e1, e2]
    by_cases hj2 : j + 1 < 5 * m
    · left
      omega
    · right
      right
      refine ⟨by omega, fun x hx1 hx2 => ?_, ?_⟩
      · have c3 := cwCls_cases m x
        omega
      · have c3 := cwCls_cases m (5 * m - 2)
        omega
  · rw [e1] at hb
    rw [e2] at hw
    rw [e1, e2]
    left
    omega
  · rw [e1] at hb
    rw [e2] at hw
    rw [e1, e2]
    by_cases hj2 : j ≤ 3
    · right
      left
      refine ⟨hj2, fun x hx => ?_, ?_⟩
      · have c3 := cwCls_cases m x
        omega
      · have c3 := cwCls_cases m 4
        omega
    · left
      omega
  · rw [e1] at hb
    rw [e2] at hw
    exact absurd hb hw

theorem cw_up (m : ℕ) (hm : 1 ≤ m) (r j : ℕ) (h : cwWh m (r + 1) j) :
    ∃ j', cwWh m r j' ∧ Relation.ReflTransGen (cwStep m) (r + 1, j) (r, j') := by
  by_cases h0 : cwWh m r j
  · exact ⟨j, h0, Relation.ReflTransGen.single ⟨h, h0, Or.inr ⟨rfl, Or.inr rfl⟩⟩⟩
  · rcases cw_up_cover m hm r j h h0 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have s1 : cwStep m (r + 1, j) (r + 1, j + 1) := ⟨h, h1, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      have s2 : cwStep m (r + 1, j + 1) (r, j + 1) := ⟨h1, h2, Or.inr ⟨rfl, Or.inr rfl⟩⟩
      exact ⟨j + 1, h2, (Relation.ReflTransGen.single s1).tail s2⟩
    · have p1 := cw_hrun m (r + 1) j 4 (by omega) (fun x _ hx => h2 x hx)
      exact ⟨4, h3, p1.tail ⟨h2 4 (le_refl _), h3, Or.inr ⟨rfl, Or.inr rfl⟩⟩⟩
    · have hjn : j < 5 * m + 3 := h.2.1
      have p1 := cw_hrun m (r + 1) (5 * m - 2) j (by omega)
        (fun x hx1 hx2 => h2 x (by omega) (by omega))
      have p2 := cw_rtg_symm (cwStep m) (cw_step_symm m) _ _ p1
      exact ⟨5 * m - 2, h3, p2.tail ⟨h2 (5 * m - 2) (by omega) (by omega), h3,
        Or.inr ⟨rfl, Or.inr rfl⟩⟩⟩

/-- In row 0 a white square reaches a white square further left: directly, or around the
black bar of rows 0..3 (down to row 4, two steps left, up again). -/
theorem cw_row0 (m : ℕ) (hm : 1 ≤ m) (j : ℕ) (h : cwWh m 0 (j + 1)) :
    ∃ j', j' ≤ j ∧ cwWh m 0 j' ∧ Relation.ReflTransGen (cwStep m) (0, j + 1) (0, j') := by
  by_cases h0 : cwWh m 0 j
  · exact ⟨j, le_refl _, h0, Relation.ReflTransGen.single ⟨h, h0, Or.inl ⟨rfl, Or.inr rfl⟩⟩⟩
  · have c0 := cwCls_cases m 0
    have ct0 := cwTau_cases (cwCls m 0)
    have hb : cwCls m j = 2 := by
      unfold cwWh at h h0
      by_contra hne
      exact h0 ⟨by omega, by omega, by omega⟩
    have cj := cwCls_cases m j
    obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 1 := ⟨j - 1, by omega⟩
    have cj2 := cwCls_cases m (j0 + 1 + 1)
    have cj0 := cwCls_cases m j0
    have hA : ∀ x, x ≤ 4 → cwWh m x (j0 + 1 + 1) := by
      intro x hx
      have cx := cwCls_cases m x
      have ctx := cwTau_cases (cwCls m x)
      unfold cwWh
      omega
    have hB : ∀ x, x ≤ 4 → cwWh m x j0 := by
      intro x hx
      have cx := cwCls_cases m x
      have ctx := cwTau_cases (cwCls m x)
      unfold cwWh
      omega
    have hC : cwWh m 4 (j0 + 1) := by
      have cx := cwCls_cases m 4
      have ctx := cwTau_cases (cwCls m 4)
      unfold cwWh
      omega
    have p1 := cw_vrun m (j0 + 1 + 1) 0 4 (by omega) (fun x _ hx => hA x hx)
    have p4 := cw_rtg_symm (cwStep m) (cw_step_symm m) _ _
      (cw_vrun m j0 0 4 (by omega) (fun x _ hx => hB x hx))
    have s2 : cwStep m (4, j0 + 1 + 1) (4, j0 + 1) :=
      ⟨hA 4 (le_refl _), hC, Or.inl ⟨rfl, Or.inr rfl⟩⟩
    have s3 : cwStep m (4, j0 + 1) (4, j0) := ⟨hC, hB 4 (le_refl _), Or.inl ⟨rfl, Or.inr rfl⟩⟩
    exact ⟨j0, by omega, hB 0 (by omega), ((p1.tail s2).tail s3).trans p4⟩

theorem cw_to_row0 (m : ℕ) (hm : 1 ≤ m) (r : ℕ) : ∀ j : ℕ, cwWh m r j →
    ∃ j', cwWh m 0 j' ∧ Relation.ReflTransGen (cwStep m) (r, j) (0, j') := by
  induction r with
  | zero =>
    intro j h
    exact ⟨j, h, Relation.ReflTransGen.refl⟩
  | succ r ih =>
    intro j h
    obtain ⟨j1, h1, p1⟩ := cw_up m hm r j h
    obtain ⟨j2, h2, p2⟩ := ih j1 h1
    exact ⟨j2, h2, p1.trans p2⟩

theorem cw_row0_origin (m : ℕ) (hm : 1 ≤ m) (j : ℕ) : cwWh m 0 j →
    Relation.ReflTransGen (cwStep m) (0, j) (0, 0) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro h
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · exact Relation.ReflTransGen.refl
    · obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 1 := ⟨j - 1, by omega⟩
      obtain ⟨j1, hle, h1, p1⟩ := cw_row0 m hm j0 h
      exact p1.trans (ih j1 (by omega) h1)

/-- Transport from pairs of natural numbers to pairs of `Fin (5 * m + 3)`. -/
def cwFin (m : ℕ) (p : ℕ × ℕ) : Fin (5 * m + 3) × Fin (5 * m + 3) :=
  (⟨p.1 % (5 * m + 3), Nat.mod_lt _ (by omega)⟩, ⟨p.2 % (5 * m + 3), Nat.mod_lt _ (by omega)⟩)

theorem cw_fin_val (m : ℕ) (p : Fin (5 * m + 3) × Fin (5 * m + 3)) :
    cwFin m (p.1.val, p.2.val) = p := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · exact Nat.mod_eq_of_lt p.1.isLt
  · exact Nat.mod_eq_of_lt p.2.isLt

theorem cw_lift (m : ℕ) (p q : ℕ × ℕ) (h : cwStep m p q) :
    adj (cwGrid m) (cwFin m p) (cwFin m q) := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, hc⟩ := h
  have ep1 : (cwFin m p).1.val = p.1 := Nat.mod_eq_of_lt a1
  have ep2 : (cwFin m p).2.val = p.2 := Nat.mod_eq_of_lt a2
  have eq1 : (cwFin m q).1.val = q.1 := Nat.mod_eq_of_lt b1
  have eq2 : (cwFin m q).2.val = q.2 := Nat.mod_eq_of_lt b2
  refine ⟨?_, ?_, ?_⟩
  · show decide (cwCls m (cwFin m p).2.val ≠ cwTau (cwCls m (cwFin m p).1.val)) = true
    rw [ep1, ep2]
    exact decide_eq_true a3
  · show decide (cwCls m (cwFin m q).2.val ≠ cwTau (cwCls m (cwFin m q).1.val)) = true
    rw [eq1, eq2]
    exact decide_eq_true b3
  · rw [ep1, ep2, eq1, eq2]
    rcases hc with ⟨e, d⟩ | ⟨e, d⟩
    · exact Or.inl ⟨Fin.ext (by rw [ep1, eq1]; exact e), d⟩
    · exact Or.inr ⟨Fin.ext (by rw [ep2, eq2]; exact e), d⟩

theorem cw_lift_rtg (m : ℕ) (x y : ℕ × ℕ) (h : Relation.ReflTransGen (cwStep m) x y) :
    Relation.ReflTransGen (adj (cwGrid m)) (cwFin m x) (cwFin m y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (cw_lift m _ _ hbc)

theorem cw_adj_symm (m : ℕ) (p q : Fin (5 * m + 3) × Fin (5 * m + 3))
    (h : adj (cwGrid m) p q) : adj (cwGrid m) q p := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2, h1, ?_⟩
  rcases h3 with ⟨e, d⟩ | ⟨e, d⟩
  · exact Or.inl ⟨e.symm, d.symm⟩
  · exact Or.inr ⟨e.symm, d.symm⟩

theorem cw_conn0 (m : ℕ) (hm : 1 ≤ m) (p : Fin (5 * m + 3) × Fin (5 * m + 3))
    (hp : cwGrid m p.1 p.2 = true) :
    Relation.ReflTransGen (adj (cwGrid m)) p (cwFin m (0, 0)) := by
  have hw : cwWh m p.1.val p.2.val := ⟨p.1.isLt, p.2.isLt, of_decide_eq_true hp⟩
  obtain ⟨j1, h1, p1⟩ := cw_to_row0 m hm _ _ hw
  have p2 := p1.trans (cw_row0_origin m hm j1 h1)
  have p3 := cw_lift_rtg m _ _ p2
  rw [cw_fin_val] at p3
  exact p3

theorem cw_conn (m : ℕ) (hm : 1 ≤ m) (p q : Fin (5 * m + 3) × Fin (5 * m + 3))
    (hp : cwGrid m p.1 p.2 = true) (hq : cwGrid m q.1 q.2 = true) :
    Relation.ReflTransGen (adj (cwGrid m)) p q :=
  (cw_conn0 m hm p hp).trans
    (cw_rtg_symm (adj (cwGrid m)) (cw_adj_symm m) _ _ (cw_conn0 m hm q hq))

/-! ### Stage D: assembly -/

theorem cw_adm (m : ℕ) (hm : 1 ≤ m) : Admissible (cwGrid m) := by
  refine ⟨?_, cw_across m hm, ?_, cw_conn m hm⟩
  · intro i j
    show decide (cwCls m j.val ≠ cwTau (cwCls m i.val)) =
      decide (cwCls m j.rev.val ≠ cwTau (cwCls m i.rev.val))
    rw [decide_eq_decide, Fin.val_rev, Fin.val_rev]
    exact not_congr (cw_sym_aux m i.val j.val hm i.isLt j.isLt).symm
  · intro i j hi hj hs k hk
    rw [cw_cellAt_symm]
    exact cw_across m hm j i hj hi ((cw_down_iff m i j).mp hs) k hk

theorem cw_clues (m : ℕ) (hm : 1 ≤ m) :
    clues (cwGrid m) = 2 * (5 * m + 3) * ((5 * m + 3 + 1) / 5) := by
  have hdiv : (5 * m + 3 + 1) / 5 = m := by omega
  apply le_antisymm (cw_upper _ (cw_adm m hm))
  rw [hdiv]
  have h1 := cw_across_count m
  have h2 := cw_down_count m
  have e : 2 * (5 * m + 3) * m = (5 * m + 3) * m + (5 * m + 3) * m := by ring
  unfold clues
  rw [e]
  exact Nat.add_le_add h1 h2

theorem cw_bdd (n : ℕ) :
    BddAbove {c : ℕ | ∃ g : Fin n → Fin n → Bool, Admissible g ∧ clues g = c} := by
  refine ⟨2 * n * ((n + 1) / 5), ?_⟩
  rintro c ⟨g, hg, rfl⟩
  exact cw_upper g hg

end OeisA378174Corrected

open OMA.S_oeis_a378174 OeisA378174Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a378174.main := by
  intro n _ h3
  obtain ⟨m, rfl⟩ : ∃ m, n = 5 * m + 3 := ⟨n / 5, by omega⟩
  unfold a
  apply le_antisymm
  · apply csSup_le'
    rintro c ⟨g, hg, rfl⟩
    exact cw_upper g hg
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact le_trans (le_of_eq (by decide : 2 * (5 * 0 + 3) * ((5 * 0 + 3 + 1) / 5) = 0))
        (Nat.zero_le _)
    · exact le_csSup (cw_bdd (5 * m + 3)) ⟨cwGrid m, cw_adm m hm, cw_clues m hm⟩
