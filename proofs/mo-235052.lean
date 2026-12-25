import OMAStatements.S_mo_235052

import Mathlib

/-!
# Properties 3 and 4 of the operator alpha for every n

Nothing from the literature is used. For a row r and an integer function v on S_n let
(T r v)(w) = Σ over a < b with len(w·t_ab) + 1 = len(w) of (r_a − r_b)·v(w·t_ab) (a Monk-type operator).
- Bridge: the chain vector for the rows r_1, …, r_m is T r_m (… (T r_1 δ_id)), and `alpha` is the sum of its
  values for m = n(n−1)/2 (`p347_G_succ`, `p347_G_fold`, `p347_alpha_eq`).
- Inversion count: an explicit formula for len(z·t_ab) − len(z) and the cover criterion (`p347_len_swap`,
  `p347_cover`).
- Leibniz rule: for an adjacent transposition s = (a a+1) and (D v)(w) = [w(a) < w(a+1)]·v(w·s),
  D T(r) = T(r∘s) D + (r_a − r_{a+1})·id (`p347_core_aux`, `p347_L`).
- Rows: the commutator X = [T(r), T(r')] satisfies D X(r, r') = X(r∘s, r'∘s) D; every w ≠ 1 has a descent, so
  X = 0 by induction on len(w) (`p347_comm`). Hence the fold over the rows does not depend on their order.
- Columns: Σ = 1 − T(e_a − e_{a+1}) D satisfies Σ T(r) = T(r∘s) Σ and fixes δ_id; the chain vector lives on the
  unique permutation of maximal length, where T(e_a − e_{a+1}) D = 2, so Σ acts as −1 (`p347_top_TD`,
  `p347_cols_adj`). General transpositions: products of adjacent ones and the sign (`p347_cols`).
-/

namespace Mo235052Corrected
open OMA.S_mo_235052

theorem p347_len_sum {n : ℕ} (z : Equiv.Perm (Fin n)) :
    ((OMA.S_mo_235052.len z : ℕ) : ℤ) =
      ∑ x : Fin n, ∑ y : Fin n, (if x < y ∧ z y < z x then (1 : ℤ) else 0) := by
  unfold OMA.S_mo_235052.len
  rw [Finset.natCast_card_filter, Fintype.sum_prod_type]

theorem p347_len_mul_sum {n : ℕ} (z t : Equiv.Perm (Fin n)) :
    ((OMA.S_mo_235052.len (z * t) : ℕ) : ℤ) =
      ∑ x : Fin n, ∑ y : Fin n, (if t⁻¹ x < t⁻¹ y ∧ z y < z x then (1 : ℤ) else 0) := by
  rw [p347_len_sum, ← Equiv.sum_comp t
    (fun x => ∑ y : Fin n, (if t⁻¹ x < t⁻¹ y ∧ z y < z x then (1 : ℤ) else 0))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp t (fun y => (if t⁻¹ (t x) < t⁻¹ y ∧ z y < z (t x) then (1 : ℤ) else 0))]
  simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.Perm.mul_apply]
  rfl

def p347_sg {n : ℕ} (z : Equiv.Perm (Fin n)) (x y : Fin n) : ℤ :=
  (if z x < z y then 1 else 0) - (if z y < z x then 1 else 0)

theorem p347_len_diff_pt {n : ℕ} (z t : Equiv.Perm (Fin n)) (x y : Fin n) :
    ((if t x < t y ∧ z y < z x then (1 : ℤ) else 0) - (if x < y ∧ z y < z x then (1 : ℤ) else 0)) +
      ((if t y < t x ∧ z x < z y then (1 : ℤ) else 0) - (if y < x ∧ z x < z y then (1 : ℤ) else 0)) =
    (if x < y ∧ t y < t x then p347_sg z x y else 0) +
      (if y < x ∧ t x < t y then p347_sg z y x else 0) := by
  unfold p347_sg
  by_cases hxy : x = y
  · subst hxy; simp
  · have hz : z x ≠ z y := fun e => hxy (z.injective e)
    have ht : t x ≠ t y := fun e => hxy (t.injective e)
    rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hz with h2 | h2 <;>
      rcases lt_or_gt_of_ne ht with h3 | h3 <;>
      simp [h1, h2, h3, lt_asymm h1, lt_asymm h2, lt_asymm h3]

theorem p347_len_diff {n : ℕ} (z t : Equiv.Perm (Fin n)) :
    ((OMA.S_mo_235052.len (z * t) : ℕ) : ℤ) - ((OMA.S_mo_235052.len z : ℕ) : ℤ) =
      ∑ x : Fin n, ∑ y : Fin n, (if x < y ∧ t⁻¹ y < t⁻¹ x then p347_sg z x y else 0) := by
  rw [p347_len_mul_sum, p347_len_sum]
  have h1 : ∀ f : Fin n → Fin n → ℤ, (∑ x : Fin n, ∑ y : Fin n, f x y) + (∑ x : Fin n, ∑ y : Fin n, f x y)
      = ∑ x : Fin n, ∑ y : Fin n, (f x y + f y x) := by
    intro f
    conv_lhs => rhs; rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
  have h2 := h1 (fun x y => (if t⁻¹ x < t⁻¹ y ∧ z y < z x then (1 : ℤ) else 0) -
    (if x < y ∧ z y < z x then (1 : ℤ) else 0))
  have h3 := h1 (fun x y => (if x < y ∧ t⁻¹ y < t⁻¹ x then p347_sg z x y else 0))
  have h4 : ∑ x : Fin n, ∑ y : Fin n,
      (((if t⁻¹ x < t⁻¹ y ∧ z y < z x then (1 : ℤ) else 0) - (if x < y ∧ z y < z x then (1 : ℤ) else 0)) +
      ((if t⁻¹ y < t⁻¹ x ∧ z x < z y then (1 : ℤ) else 0) - (if y < x ∧ z x < z y then (1 : ℤ) else 0)))
      = ∑ x : Fin n, ∑ y : Fin n, ((if x < y ∧ t⁻¹ y < t⁻¹ x then p347_sg z x y else 0) +
      (if y < x ∧ t⁻¹ x < t⁻¹ y then p347_sg z y x else 0)) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => p347_len_diff_pt z t⁻¹ x y
  simp only [Finset.sum_sub_distrib] at h2
  linarith

theorem p347_swap_pos {n : ℕ} (a b x y : Fin n) (hab : a < b) :
    (x < y ∧ Equiv.swap a b y < Equiv.swap a b x) ↔
      ((x = a ∧ y = b) ∨ (x = a ∧ a < y ∧ y < b) ∨ (y = b ∧ a < x ∧ x < b)) := by
  simp only [Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff] at *
  split_ifs <;> omega

theorem p347_swap_pt {n : ℕ} (z : Equiv.Perm (Fin n)) (a b x y : Fin n) (hab : a < b) :
    (if x < y ∧ Equiv.swap a b y < Equiv.swap a b x then p347_sg z x y else 0) =
      (if x = a then (if y = b then p347_sg z a b else 0) else 0) +
      (if x = a then (if a < y ∧ y < b then p347_sg z a y else 0) else 0) +
      (if y = b then (if a < x ∧ x < b then p347_sg z x b else 0) else 0) := by
  rw [if_congr (p347_swap_pos a b x y hab) rfl rfl]
  by_cases hx : x = a <;> by_cases hy : y = b
  · subst hx; subst hy; simp
  · subst hx; simp [hy]
  · subst hy; simp [hx]
  · simp [hx, hy]

theorem p347_len_swap {n : ℕ} (z : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a < b) :
    ((OMA.S_mo_235052.len (z * Equiv.swap a b) : ℕ) : ℤ) - ((OMA.S_mo_235052.len z : ℕ) : ℤ) =
      p347_sg z a b +
        ∑ c : Fin n, (if a < c ∧ c < b then p347_sg z a c + p347_sg z c b else 0) := by
  rw [p347_len_diff, Equiv.swap_inv]
  simp only [p347_swap_pt z a b _ _ hab, Finset.sum_add_distrib]
  have e1 : ∑ x : Fin n, ∑ y : Fin n,
      (if x = a then (if y = b then p347_sg z a b else 0) else 0) = p347_sg z a b := by
    rw [Finset.sum_comm]; simp
  have e2 : ∑ x : Fin n, ∑ y : Fin n,
      (if x = a then (if a < y ∧ y < b then p347_sg z a y else 0) else 0) =
      ∑ c : Fin n, (if a < c ∧ c < b then p347_sg z a c else 0) := by
    rw [Finset.sum_comm]; simp
  have e3 : ∑ x : Fin n, ∑ y : Fin n,
      (if y = b then (if a < x ∧ x < b then p347_sg z x b else 0) else 0) =
      ∑ c : Fin n, (if a < c ∧ c < b then p347_sg z c b else 0) := by
    simp
  rw [e1, e2, e3, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

theorem p347_term {n : ℕ} (z : Equiv.Perm (Fin n)) (a b c : Fin n) (hac : a ≠ c) (hcb : c ≠ b)
    (h : z b < z a) :
    p347_sg z a c + p347_sg z c b ≤ 0 ∧
      (p347_sg z a c + p347_sg z c b = 0 ↔ ¬ (z b < z c ∧ z c < z a)) := by
  have h1 : z a ≠ z c := fun e => hac (z.injective e)
  have h2 : z c ≠ z b := fun e => hcb (z.injective e)
  unfold p347_sg
  simp only [Fin.lt_def, Fin.ext_iff, ne_eq] at *
  split_ifs <;> omega

theorem p347_term' {n : ℕ} (z : Equiv.Perm (Fin n)) (a b c : Fin n) (hac : a ≠ c) (hcb : c ≠ b)
    (h : z a < z b) : 0 ≤ p347_sg z a c + p347_sg z c b := by
  have h1 : z a ≠ z c := fun e => hac (z.injective e)
  have h2 : z c ≠ z b := fun e => hcb (z.injective e)
  unfold p347_sg
  simp only [Fin.lt_def, Fin.ext_iff, ne_eq] at *
  split_ifs <;> omega

theorem p347_cover {n : ℕ} (z : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a < b) :
    OMA.S_mo_235052.len (z * Equiv.swap a b) + 1 = OMA.S_mo_235052.len z ↔
      (z b < z a ∧ ∀ c : Fin n, a < c → c < b → ¬ (z b < z c ∧ z c < z a)) := by
  have hF := p347_len_swap z a b hab
  have hne : z a ≠ z b := fun e => (ne_of_lt hab) (z.injective e)
  generalize hS : (∑ c : Fin n, (if a < c ∧ c < b then p347_sg z a c + p347_sg z c b else 0)) = S
    at hF
  rcases lt_or_gt_of_ne hne with h | h
  · have hs : p347_sg z a b = 1 := by unfold p347_sg; simp [h, lt_asymm h]
    have hnn : 0 ≤ S := by
      rw [← hS]
      refine Finset.sum_nonneg fun c _ => ?_
      split_ifs with hc
      · exact p347_term' z a b c (ne_of_lt hc.1) (ne_of_lt hc.2) h
      · exact le_refl 0
    constructor
    · intro e; exfalso; omega
    · intro e; exact absurd e.1 (lt_asymm h)
  · have hs : p347_sg z a b = -1 := by unfold p347_sg; simp [h, lt_asymm h]
    have hnp : ∀ c ∈ (Finset.univ : Finset (Fin n)),
        (if a < c ∧ c < b then p347_sg z a c + p347_sg z c b else 0) ≤ 0 := by
      intro c _
      split_ifs with hc
      · exact (p347_term z a b c (ne_of_lt hc.1) (ne_of_lt hc.2) h).1
      · exact le_refl 0
    have hz := Finset.sum_eq_zero_iff_of_nonpos hnp
    rw [hS] at hz
    constructor
    · intro e
      have h0 : S = 0 := by omega
      refine ⟨h, fun c hc1 hc2 => ?_⟩
      have h3 := (hz.mp h0) c (Finset.mem_univ c)
      rw [if_pos ⟨hc1, hc2⟩] at h3
      exact ((p347_term z a b c (ne_of_lt hc1) (ne_of_lt hc2) h).2).mp h3
    · rintro ⟨-, hall⟩
      have h0 : S = 0 := hz.mpr fun c _ => by
        split_ifs with hc
        · exact ((p347_term z a b c (ne_of_lt hc.1) (ne_of_lt hc.2) h).2).mpr (hall c hc.1 hc.2)
        · rfl
      omega

theorem p347_adj {n : ℕ} (z : Equiv.Perm (Fin n)) (a b : Fin n) (h : b.val = a.val + 1) :
    OMA.S_mo_235052.len (z * Equiv.swap a b) + 1 = OMA.S_mo_235052.len z ↔ z b < z a := by
  have hab : a < b := by rw [Fin.lt_def]; omega
  rw [p347_cover z a b hab]
  constructor
  · exact fun e => e.1
  · intro e
    refine ⟨e, fun c h1 h2 => ?_⟩
    rw [Fin.lt_def] at h1 h2; omega

theorem p347_adj_up {n : ℕ} (z : Equiv.Perm (Fin n)) (a b : Fin n) (h : b.val = a.val + 1)
    (hz : z a < z b) :
    OMA.S_mo_235052.len (z * Equiv.swap a b) = OMA.S_mo_235052.len z + 1 := by
  have h1 := (p347_adj (z * Equiv.swap a b) a b h).mpr (by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_left]; exact hz)
  rw [mul_assoc, Equiv.swap_mul_self, mul_one] at h1
  omega

theorem p347_len_one {n : ℕ} : OMA.S_mo_235052.len (1 : Equiv.Perm (Fin n)) = 0 := by
  unfold OMA.S_mo_235052.len
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro p - ⟨h1, h2⟩
  rw [Equiv.Perm.one_apply, Equiv.Perm.one_apply] at h2
  exact lt_asymm h1 h2

theorem p347_strictMono_one {n : ℕ} (w : Equiv.Perm (Fin n)) (h : StrictMono w) : w = 1 := by
  have hinv : StrictMono (w⁻¹ : Equiv.Perm (Fin n)) := by
    intro x y hxy
    by_contra hc
    have h1 : w⁻¹ y ≤ w⁻¹ x := not_lt.mp hc
    have h2 := h.monotone h1
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
    exact absurd hxy (not_lt.mpr h2)
  refine Equiv.ext fun x => ?_
  have h1 : x ≤ w x := h.le_apply
  have h2 : w x ≤ w⁻¹ (w x) := hinv.le_apply
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h2
  rw [Equiv.Perm.one_apply]
  exact le_antisymm h2 h1

theorem p347_descent {n : ℕ} (w : Equiv.Perm (Fin n)) (hw : w ≠ 1) :
    ∃ a b : Fin n, b.val = a.val + 1 ∧ w b < w a := by
  by_contra hc
  apply hw
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ k =>
    apply p347_strictMono_one
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    have h1 : w i.castSucc ≤ w i.succ :=
      not_lt.mp fun hlt => hc ⟨i.castSucc, i.succ, by simp, hlt⟩
    have hlt : i.castSucc < i.succ := by rw [Fin.lt_def]; simp
    exact lt_of_le_of_ne h1 (fun e => (ne_of_lt hlt) (w.injective e))

theorem p347_card_pairs (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card = n * (n - 1) / 2 := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  have h : ∀ y : Fin n, ∑ x : Fin n, (if x < y then 1 else 0) = y.val := by
    intro y
    rw [← Finset.card_filter]
    have h1 : Finset.univ.filter (fun x : Fin n => x < y) = Finset.Iio y := by
      ext x; simp
    rw [h1, Fin.card_Iio]
  simp only [h]
  rw [← Finset.sum_range (fun i => i), Finset.sum_range_id]

theorem p347_top_inv {n : ℕ} (w : Equiv.Perm (Fin n))
    (hw : OMA.S_mo_235052.len w = n * (n - 1) / 2) (x y : Fin n) (hxy : x < y) : w y < w x := by
  unfold OMA.S_mo_235052.len at hw
  have hsub : Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1) ⊆
      Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [p347_card_pairs, hw])
  have hmem : (x, y) ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2) := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hxy⟩
  rw [← heq, Finset.mem_filter] at hmem
  exact hmem.2.2

theorem p347_top_unique {n : ℕ} (w w' : Equiv.Perm (Fin n))
    (hw : OMA.S_mo_235052.len w = n * (n - 1) / 2)
    (hw' : OMA.S_mo_235052.len w' = n * (n - 1) / 2) : w = w' := by
  have h : StrictMono (w'⁻¹ * w : Equiv.Perm (Fin n)) := by
    intro x y hxy
    have h1 := p347_top_inv w hw x y hxy
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    by_contra hc
    rcases lt_or_eq_of_le (not_lt.mp hc) with h2 | h2
    · have h3 := p347_top_inv w' hw' _ _ h2
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h3
      exact lt_asymm h1 h3
    · have h3 := (w'⁻¹).injective h2
      exact (ne_of_lt h1) h3
  have h1 := p347_strictMono_one _ h
  exact (inv_mul_eq_one.mp h1).symm

def p347_T {n : ℕ} (r : Fin n → ℤ) (v : Equiv.Perm (Fin n) → ℤ) (w : Equiv.Perm (Fin n)) : ℤ :=
  ∑ p : Fin n × Fin n,
    if p.1 < p.2 ∧
        OMA.S_mo_235052.len (w * Equiv.swap p.1 p.2) + 1 = OMA.S_mo_235052.len w then
      (r p.1 - r p.2) * v (w * Equiv.swap p.1 p.2) else 0

def p347_D {n : ℕ} (a b : Fin n) (v : Equiv.Perm (Fin n) → ℤ) (w : Equiv.Perm (Fin n)) : ℤ :=
  if w a < w b then v (w * Equiv.swap a b) else 0

theorem p347_core_aux {n : ℕ} (g : Fin n → ℕ) (hg : Function.Injective g) (a0 b0 : Fin n)
    (h : b0.val = a0.val + 1) (a b : Fin n) (hab : a.val < b.val) (h1 : ¬(a = a0 ∧ b = b0)) :
    (g b0 < g a0 ∧ g b < g a ∧
        ∀ c : Fin n, a.val < c.val → c.val < b.val → ¬(g b < g c ∧ g c < g a)) ↔
    (g b < g a ∧
      (∀ c : Fin n, (Equiv.swap a0 b0 a).val < c.val → c.val < (Equiv.swap a0 b0 b).val →
          ¬(g b < g (Equiv.swap a0 b0 c) ∧ g (Equiv.swap a0 b0 c) < g a)) ∧
      g (Equiv.swap a b b0) < g (Equiv.swap a b a0)) := by
  have gne : ∀ x y : Fin n, x.val ≠ y.val → g x ≠ g y :=
    fun x y k e => k (congrArg Fin.val (hg e))
  have hne : g a0 ≠ g b0 := gne a0 b0 (by omega)
  have sw : ∀ c : Fin n, c.val ≠ a0.val → c.val ≠ b0.val → Equiv.swap a0 b0 c = c :=
    fun c k1 k2 => Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne k1) (Fin.ne_of_val_ne k2)
  have sw2 : ∀ x y c : Fin n, c.val ≠ x.val → c.val ≠ y.val → Equiv.swap x y c = c :=
    fun x y c k1 k2 => Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne k1) (Fin.ne_of_val_ne k2)
  by_cases ha0 : a.val = a0.val
  · -- a = a0, b beyond b0
    obtain rfl : a0 = a := (Fin.ext ha0).symm
    have hb : b.val ≠ b0.val := fun e => h1 ⟨rfl, Fin.ext e⟩
    rw [Equiv.swap_apply_left, sw b (by omega) hb, sw2 a0 b b0 (by omega) (by omega),
      Equiv.swap_apply_left]
    have hnb := gne b0 b (by omega)
    constructor
    · rintro ⟨e1, e2, e3⟩
      have k := e3 b0 (by omega) (by omega)
      refine ⟨e2, fun c hc1 hc2 => ?_, by omega⟩
      rw [sw c (by omega) (by omega)]
      exact e3 c (by omega) hc2
    · rintro ⟨e1, e2, e3⟩
      refine ⟨by omega, e1, fun c hc1 hc2 => ?_⟩
      by_cases hc : c.val = b0.val
      · obtain rfl : b0 = c := (Fin.ext hc).symm
        omega
      · have k := e2 c (by omega) hc2
        rw [sw c (by omega) hc] at k
        exact k
  · by_cases hab0 : a.val = b0.val
    · -- a = b0
      obtain rfl : b0 = a := (Fin.ext hab0).symm
      rw [Equiv.swap_apply_right, sw b (by omega) (by omega), Equiv.swap_apply_left,
        sw2 b0 b a0 (by omega) (by omega)]
      constructor
      · rintro ⟨e1, e2, e3⟩
        refine ⟨e2, fun c hc1 hc2 => ?_, by omega⟩
        by_cases hc : c.val = b0.val
        · obtain rfl : b0 = c := (Fin.ext hc).symm
          rw [Equiv.swap_apply_right]; omega
        · rw [sw c (by omega) hc]
          exact e3 c (by omega) hc2
      · rintro ⟨e1, e2, e3⟩
        have k := e2 b0 (by omega) (by omega)
        rw [Equiv.swap_apply_right] at k
        refine ⟨by omega, e1, fun c hc1 hc2 => ?_⟩
        have k2 := e2 c (by omega) hc2
        rw [sw c (by omega) (by omega)] at k2
        exact k2
    · by_cases hba0 : b.val = a0.val
      · -- b = a0
        obtain rfl : a0 = b := (Fin.ext hba0).symm
        rw [sw a (by omega) (by omega), Equiv.swap_apply_left, sw2 a a0 b0 (by omega) (by omega),
          Equiv.swap_apply_right]
        constructor
        · rintro ⟨e1, e2, e3⟩
          refine ⟨e2, fun c hc1 hc2 => ?_, by omega⟩
          by_cases hc : c.val = a0.val
          · obtain rfl : a0 = c := (Fin.ext hc).symm
            rw [Equiv.swap_apply_left]; omega
          · rw [sw c hc (by omega)]
            exact e3 c hc1 (by omega)
        · rintro ⟨e1, e2, e3⟩
          have k := e2 a0 (by omega) (by omega)
          rw [Equiv.swap_apply_left] at k
          refine ⟨by omega, e1, fun c hc1 hc2 => ?_⟩
          have k2 := e2 c hc1 (by omega)
          rw [sw c (by omega) (by omega)] at k2
          exact k2
      · by_cases hbb0 : b.val = b0.val
        · -- b = b0
          obtain rfl : b0 = b := (Fin.ext hbb0).symm
          rw [sw a ha0 (by omega), Equiv.swap_apply_right, Equiv.swap_apply_right,
            sw2 a b0 a0 (by omega) (by omega)]
          have hna := gne a a0 ha0
          constructor
          · rintro ⟨e1, e2, e3⟩
            have k := e3 a0 (by omega) (by omega)
            refine ⟨e2, fun c hc1 hc2 => ?_, by omega⟩
            rw [sw c (by omega) (by omega)]
            exact e3 c hc1 (by omega)
          · rintro ⟨e1, e2, e3⟩
            refine ⟨by omega, e1, fun c hc1 hc2 => ?_⟩
            by_cases hc : c.val = a0.val
            · obtain rfl : a0 = c := (Fin.ext hc).symm
              omega
            · have k := e2 c hc1 (by omega)
              rw [sw c hc (by omega)] at k
              exact k
        · -- generic
          rw [sw a ha0 hab0, sw b hba0 hbb0, sw2 a b b0 (by omega) (by omega),
            sw2 a b a0 (by omega) (by omega)]
          constructor
          · rintro ⟨e1, e2, e3⟩
            refine ⟨e2, fun c hc1 hc2 => ?_, e1⟩
            by_cases hc : c.val = a0.val
            · obtain rfl : a0 = c := (Fin.ext hc).symm
              rw [Equiv.swap_apply_left]
              exact e3 b0 (by omega) (by omega)
            · by_cases hc' : c.val = b0.val
              · obtain rfl : b0 = c := (Fin.ext hc').symm
                rw [Equiv.swap_apply_right]
                exact e3 a0 (by omega) (by omega)
              · rw [sw c hc hc']
                exact e3 c hc1 hc2
          · rintro ⟨e1, e2, e3⟩
            refine ⟨e3, e1, fun c hc1 hc2 => ?_⟩
            by_cases hc : c.val = a0.val
            · obtain rfl : a0 = c := (Fin.ext hc).symm
              have k := e2 b0 (by omega) (by omega)
              rw [Equiv.swap_apply_right] at k
              exact k
            · by_cases hc' : c.val = b0.val
              · obtain rfl : b0 = c := (Fin.ext hc').symm
                have k := e2 a0 (by omega) (by omega)
                rw [Equiv.swap_apply_left] at k
                exact k
              · have k := e2 c hc1 hc2
                rw [sw c hc hc'] at k
                exact k

theorem p347_adj_lt {n : ℕ} (a0 b0 a b : Fin n) (h : b0.val = a0.val + 1)
    (h1 : ¬(a = a0 ∧ b = b0)) (h2 : ¬(a = b0 ∧ b = a0)) :
    (Equiv.swap a0 b0 a < Equiv.swap a0 b0 b ↔ a < b) := by
  simp only [Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff] at *
  split_ifs <;> omega

theorem p347_core {n : ℕ} (w : Equiv.Perm (Fin n)) (a0 b0 : Fin n) (h : b0.val = a0.val + 1)
    (a b : Fin n) (h1 : ¬(a = a0 ∧ b = b0)) (h2 : ¬(a = b0 ∧ b = a0)) :
    (w a0 < w b0 ∧ a < b ∧
        OMA.S_mo_235052.len (w * Equiv.swap a0 b0 * Equiv.swap a b) + 1 =
          OMA.S_mo_235052.len (w * Equiv.swap a0 b0)) ↔
    (Equiv.swap a0 b0 a < Equiv.swap a0 b0 b ∧
      OMA.S_mo_235052.len (w * Equiv.swap (Equiv.swap a0 b0 a) (Equiv.swap a0 b0 b)) + 1 =
          OMA.S_mo_235052.len w ∧
      (w * Equiv.swap (Equiv.swap a0 b0 a) (Equiv.swap a0 b0 b)) a0 <
        (w * Equiv.swap (Equiv.swap a0 b0 a) (Equiv.swap a0 b0 b)) b0) := by
  have hlt := p347_adj_lt a0 b0 a b h h1 h2
  by_cases hab : a < b
  · have hsab := hlt.mpr hab
    rw [p347_cover (w * Equiv.swap a0 b0) a b hab, p347_cover w _ _ hsab]
    have key := p347_core_aux (fun x => ((w * Equiv.swap a0 b0) x).val)
      (Fin.val_injective.comp (w * Equiv.swap a0 b0).injective) a0 b0 h a b (Fin.lt_def.mp hab) h1
    have hsw : ∀ x : Fin n, (w * Equiv.swap (Equiv.swap a0 b0 a) (Equiv.swap a0 b0 b)) x =
        (w * Equiv.swap a0 b0) (Equiv.swap a b (Equiv.swap a0 b0 x)) := by
      intro x
      rw [Equiv.swap_apply_apply]
      simp only [Equiv.Perm.mul_apply, Equiv.swap_inv]
    rw [hsw a0, hsw b0, Equiv.swap_apply_left, Equiv.swap_apply_right]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_self, Equiv.swap_apply_left,
      Equiv.swap_apply_right] at key
    simp only [Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨e1, -, e2, e3⟩
      obtain ⟨k1, k2, k3⟩ := key.mp ⟨e1, e2, e3⟩
      exact ⟨hsab, ⟨k1, k2⟩, k3⟩
    · rintro ⟨-, ⟨e1, e2⟩, e3⟩
      obtain ⟨k1, k2, k3⟩ := key.mpr ⟨e1, e2, e3⟩
      exact ⟨k1, hab, k2, k3⟩
  · constructor
    · intro e; exact absurd e.2.1 hab
    · intro e; exact absurd (hlt.mp e.1) hab

theorem p347_ite4 (P1 P2 Q1 Q3 : Prop) [Decidable P1] [Decidable P2] [Decidable Q1]
    [Decidable Q3] (X Y : ℤ) (hc : (P1 ∧ P2) ↔ (Q1 ∧ Q3)) :
    (if P1 then (if P2 then X * Y else 0) else 0) =
      (if Q1 then X * (if Q3 then Y else 0) else 0) := by
  by_cases h1 : P1 <;> by_cases h2 : P2 <;> by_cases h3 : Q1 <;> by_cases h4 : Q3 <;>
    simp_all

theorem p347_L {n : ℕ} (r : Fin n → ℤ) (v : Equiv.Perm (Fin n) → ℤ) (a0 b0 : Fin n)
    (h : b0.val = a0.val + 1) (w : Equiv.Perm (Fin n)) :
    p347_D a0 b0 (p347_T r v) w =
      p347_T (fun x => r (Equiv.swap a0 b0 x)) (p347_D a0 b0 v) w + (r a0 - r b0) * v w := by
  have hab : a0 < b0 := by rw [Fin.lt_def]; omega
  have hwne : w a0 ≠ w b0 := fun e => (ne_of_lt hab) (w.injective e)
  have hre : p347_T (fun x => r (Equiv.swap a0 b0 x)) (p347_D a0 b0 v) w =
      ∑ p : Fin n × Fin n,
        (if Equiv.swap a0 b0 p.1 < Equiv.swap a0 b0 p.2 ∧
            OMA.S_mo_235052.len (w * Equiv.swap (Equiv.swap a0 b0 p.1) (Equiv.swap a0 b0 p.2)) + 1
              = OMA.S_mo_235052.len w then
          (r p.1 - r p.2) *
            (if (w * Equiv.swap (Equiv.swap a0 b0 p.1) (Equiv.swap a0 b0 p.2)) a0 <
                (w * Equiv.swap (Equiv.swap a0 b0 p.1) (Equiv.swap a0 b0 p.2)) b0 then
              v (w * Equiv.swap a0 b0 * Equiv.swap p.1 p.2) else 0) else 0) := by
    unfold p347_T p347_D
    rw [← Equiv.sum_comp (Equiv.prodCongr (Equiv.swap a0 b0) (Equiv.swap a0 b0))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have e : w * Equiv.swap (Equiv.swap a0 b0 p.1) (Equiv.swap a0 b0 p.2) * Equiv.swap a0 b0 =
        w * Equiv.swap a0 b0 * Equiv.swap p.1 p.2 := by
      rw [Equiv.swap_apply_apply, Equiv.swap_inv]
      simp only [mul_assoc, Equiv.swap_mul_self, mul_one]
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.swap_apply_self, e]
  have hl : p347_D a0 b0 (p347_T r v) w =
      ∑ p : Fin n × Fin n, (if w a0 < w b0 then
        (if p.1 < p.2 ∧ OMA.S_mo_235052.len (w * Equiv.swap a0 b0 * Equiv.swap p.1 p.2) + 1 =
            OMA.S_mo_235052.len (w * Equiv.swap a0 b0) then
          (r p.1 - r p.2) * v (w * Equiv.swap a0 b0 * Equiv.swap p.1 p.2) else 0) else 0) := by
    by_cases k : w a0 < w b0
    · simp only [p347_D, p347_T, if_pos k]
    · simp only [p347_D, if_neg k, Finset.sum_const_zero]
  rw [hre, hl]
  have hpt : ∀ p : Fin n × Fin n,
      (if w a0 < w b0 then
        (if p.1 < p.2 ∧ OMA.S_mo_235052.len (w * Equiv.swap a0 b0 * Equiv.swap p.1 p.2) + 1 =
            OMA.S_mo_235052.len (w * Equiv.swap a0 b0) then
          (r p.1 - r p.2) * v (w * Equiv.swap a0 b0 * Equiv.swap p.1 p.2) else 0) else 0) =
      (if Equiv.swap a0 b0 p.1 < Equiv.swap a0 b0 p.2 ∧
            OMA.S_mo_235052.len (w * Equiv.swap (Equiv.swap a0 b0 p.1) (Equiv.swap a0 b0 p.2)) + 1
              = OMA.S_mo_235052.len w then
          (r p.1 - r p.2) *
            (if (w * Equiv.swap (Equiv.swap a0 b0 p.1) (Equiv.swap a0 b0 p.2)) a0 <
                (w * Equiv.swap (Equiv.swap a0 b0 p.1) (Equiv.swap a0 b0 p.2)) b0 then
              v (w * Equiv.swap a0 b0 * Equiv.swap p.1 p.2) else 0) else 0) +
      ((if p = (a0, b0) then (if w a0 < w b0 then (r a0 - r b0) * v w else 0) else 0) +
        (if p = (b0, a0) then (if w b0 < w a0 then (r a0 - r b0) * v w else 0) else 0)) := by
    intro p
    obtain ⟨a, b⟩ := p
    dsimp only
    by_cases c1 : a = a0 ∧ b = b0
    · rw [c1.1, c1.2, Equiv.swap_apply_left, Equiv.swap_apply_right]
      have n1 : ¬(b0 < a0 ∧ OMA.S_mo_235052.len (w * Equiv.swap b0 a0) + 1 =
          OMA.S_mo_235052.len w) := fun e => lt_asymm hab e.1
      have n2 : ¬((a0, b0) = (b0, a0)) := fun e => (ne_of_lt hab) (congrArg Prod.fst e)
      rw [if_neg n1, zero_add, if_pos (rfl : (a0, b0) = (a0, b0)), if_neg n2, add_zero,
        mul_assoc w, Equiv.swap_mul_self, mul_one]
      by_cases k : w a0 < w b0
      · rw [if_pos k, if_pos k, if_pos (And.intro hab (p347_adj_up w a0 b0 h k).symm)]
      · rw [if_neg k, if_neg k]
    · by_cases c2 : a = b0 ∧ b = a0
      · rw [c2.1, c2.2, Equiv.swap_apply_left, Equiv.swap_apply_right]
        have n2 : ¬((b0, a0) = (a0, b0)) := fun e => (ne_of_lt hab) (congrArg Prod.snd e)
        rw [if_neg n2, zero_add, if_pos (rfl : (b0, a0) = (b0, a0)),
          Equiv.swap_comm b0 a0, mul_assoc w, Equiv.swap_mul_self, mul_one,
          Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right]
        by_cases k : w b0 < w a0
        · rw [if_neg (lt_asymm k), if_pos (And.intro hab ((p347_adj w a0 b0 h).mpr k)),
            if_pos k, if_pos k]
          ring
        · have k' : w a0 < w b0 := lt_of_le_of_ne (not_lt.mp k) hwne
          have n3 : ¬(b0 < a0 ∧ OMA.S_mo_235052.len w + 1 =
              OMA.S_mo_235052.len (w * Equiv.swap a0 b0)) := fun e => lt_asymm hab e.1
          have n4 : ¬(a0 < b0 ∧ OMA.S_mo_235052.len (w * Equiv.swap a0 b0) + 1 =
              OMA.S_mo_235052.len w) := fun e => k ((p347_adj w a0 b0 h).mp e.2)
          rw [if_pos k', if_neg n3, if_neg n4, if_neg k, add_zero]
      · have n5 : ¬((a, b) = (a0, b0)) :=
          fun e => c1 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
        have n6 : ¬((a, b) = (b0, a0)) :=
          fun e => c2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
        rw [if_neg n5, if_neg n6, add_zero, add_zero]
        exact p347_ite4 _ _ _ _ _ _ ((p347_core w a0 b0 h a b c1 c2).trans and_assoc.symm)
  rw [Finset.sum_congr rfl (fun p _ => hpt p), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  congr 1
  rcases lt_or_gt_of_ne hwne with k | k
  · rw [if_pos k, if_neg (lt_asymm k), add_zero]
  · rw [if_neg (lt_asymm k), if_pos k, zero_add]

def p347_al {n : ℕ} (a0 b0 : Fin n) (x : Fin n) : ℤ :=
  if x = a0 then 1 else if x = b0 then -1 else 0

theorem p347_T_add {n : ℕ} (r : Fin n → ℤ) (v v' : Equiv.Perm (Fin n) → ℤ) :
    p347_T r (v + v') = p347_T r v + p347_T r v' := by
  funext w
  simp only [p347_T, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs
  · ring
  · simp

theorem p347_T_sub {n : ℕ} (r : Fin n → ℤ) (v v' : Equiv.Perm (Fin n) → ℤ) :
    p347_T r (v - v') = p347_T r v - p347_T r v' := by
  funext w
  simp only [p347_T, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs
  · ring
  · simp

theorem p347_T_smul {n : ℕ} (r : Fin n → ℤ) (c : ℤ) (v : Equiv.Perm (Fin n) → ℤ) :
    p347_T r (c • v) = c • p347_T r v := by
  funext w
  simp only [p347_T, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs
  · ring
  · simp

theorem p347_T_r {n : ℕ} (r : Fin n → ℤ) (a0 b0 : Fin n) (hne : a0 ≠ b0)
    (v : Equiv.Perm (Fin n) → ℤ) :
    p347_T r v - p347_T (fun x => r (Equiv.swap a0 b0 x)) v =
      (r a0 - r b0) • p347_T (p347_al a0 b0) v := by
  funext w
  simp only [p347_T, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have k1 : ∀ x : Fin n, r x - r (Equiv.swap a0 b0 x) = (r a0 - r b0) * p347_al a0 b0 x := by
    intro x
    unfold p347_al
    by_cases h1 : x = a0
    · rw [h1, Equiv.swap_apply_left, if_pos rfl]; ring
    · by_cases h2 : x = b0
      · rw [h2, Equiv.swap_apply_right, if_neg (Ne.symm hne), if_pos rfl]; ring
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, if_neg h1, if_neg h2]; ring
  split_ifs
  · linear_combination (v (w * Equiv.swap p.1 p.2)) * k1 p.1 - (v (w * Equiv.swap p.1 p.2)) * k1 p.2
  · simp

theorem p347_L' {n : ℕ} (r : Fin n → ℤ) (v : Equiv.Perm (Fin n) → ℤ) (a0 b0 : Fin n)
    (h : b0.val = a0.val + 1) :
    p347_D a0 b0 (p347_T r v) =
      p347_T (fun x => r (Equiv.swap a0 b0 x)) (p347_D a0 b0 v) + (r a0 - r b0) • v := by
  funext w
  rw [p347_L r v a0 b0 h w]
  rfl

theorem p347_D_sub {n : ℕ} (a b : Fin n) (v v' : Equiv.Perm (Fin n) → ℤ) :
    p347_D a b (v - v') = p347_D a b v - p347_D a b v' := by
  funext w
  simp only [p347_D, Pi.sub_apply]
  split_ifs <;> simp

theorem p347_T_one {n : ℕ} (r : Fin n → ℤ) (v : Equiv.Perm (Fin n) → ℤ) : p347_T r v 1 = 0 := by
  unfold p347_T
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [if_neg]
  rintro ⟨-, e⟩
  rw [p347_len_one] at e
  omega

def p347_X {n : ℕ} (r r' : Fin n → ℤ) (v : Equiv.Perm (Fin n) → ℤ) : Equiv.Perm (Fin n) → ℤ :=
  p347_T r (p347_T r' v) - p347_T r' (p347_T r v)

theorem p347_DX {n : ℕ} (r r' : Fin n → ℤ) (v : Equiv.Perm (Fin n) → ℤ) (a0 b0 : Fin n)
    (h : b0.val = a0.val + 1) :
    p347_D a0 b0 (p347_X r r' v) =
      p347_X (fun x => r (Equiv.swap a0 b0 x)) (fun x => r' (Equiv.swap a0 b0 x))
        (p347_D a0 b0 v) := by
  have hne : a0 ≠ b0 := fun e => by rw [e] at h; omega
  unfold p347_X
  rw [p347_D_sub, p347_L' r _ a0 b0 h, p347_L' r' v a0 b0 h, p347_L' r' _ a0 b0 h,
    p347_L' r v a0 b0 h, p347_T_add, p347_T_add, p347_T_smul, p347_T_smul]
  funext w
  have e1 := congrFun (p347_T_r r a0 b0 hne v) w
  have e2 := congrFun (p347_T_r r' a0 b0 hne v) w
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 ⊢
  linear_combination (-(r' a0 - r' b0)) * e1 + (r a0 - r b0) * e2

theorem p347_X_zero {n : ℕ} : ∀ (k : ℕ) (w : Equiv.Perm (Fin n)), OMA.S_mo_235052.len w = k →
    ∀ (r r' : Fin n → ℤ) (v : Equiv.Perm (Fin n) → ℤ), p347_X r r' v w = 0 := by
  intro k
  induction k with
  | zero =>
    intro w hw r r' v
    by_cases h1 : w = 1
    · subst h1; unfold p347_X; rw [Pi.sub_apply, p347_T_one, p347_T_one, sub_zero]
    · obtain ⟨a0, b0, h, hlt⟩ := p347_descent w h1
      have hl := (p347_adj w a0 b0 h).mpr hlt
      omega
  | succ k ih =>
    intro w hw r r' v
    by_cases h1 : w = 1
    · subst h1; unfold p347_X; rw [Pi.sub_apply, p347_T_one, p347_T_one, sub_zero]
    · obtain ⟨a0, b0, h, hlt⟩ := p347_descent w h1
      have hl := (p347_adj w a0 b0 h).mpr hlt
      have hD : p347_D a0 b0 (p347_X r r' v) (w * Equiv.swap a0 b0) = p347_X r r' v w := by
        unfold p347_D
        have hc : (w * Equiv.swap a0 b0) a0 < (w * Equiv.swap a0 b0) b0 := by
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_right]
          exact hlt
        rw [if_pos hc, mul_assoc, Equiv.swap_mul_self, mul_one]
      rw [← hD, p347_DX r r' v a0 b0 h]
      exact ih (w * Equiv.swap a0 b0) (by omega) _ _ _

theorem p347_comm {n : ℕ} (r r' : Fin n → ℤ) (v : Equiv.Perm (Fin n) → ℤ) :
    p347_T r (p347_T r' v) = p347_T r' (p347_T r v) := by
  funext w
  have h := p347_X_zero _ w rfl r r' v
  unfold p347_X at h
  rw [Pi.sub_apply] at h
  exact sub_eq_zero.mp h

def p347_S {n : ℕ} (a0 b0 : Fin n) (v : Equiv.Perm (Fin n) → ℤ) : Equiv.Perm (Fin n) → ℤ :=
  v - p347_T (p347_al a0 b0) (p347_D a0 b0 v)

theorem p347_S_T {n : ℕ} (r : Fin n → ℤ) (v : Equiv.Perm (Fin n) → ℤ) (a0 b0 : Fin n)
    (h : b0.val = a0.val + 1) :
    p347_S a0 b0 (p347_T r v) =
      p347_T (fun x => r (Equiv.swap a0 b0 x)) (p347_S a0 b0 v) := by
  have hne : a0 ≠ b0 := fun e => by rw [e] at h; omega
  unfold p347_S
  rw [p347_L' r v a0 b0 h, p347_T_add, p347_T_smul, p347_T_sub,
    p347_comm (fun x => r (Equiv.swap a0 b0 x)) (p347_al a0 b0)]
  funext w
  have e1 := congrFun (p347_T_r r a0 b0 hne v) w
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1 ⊢
  linear_combination e1

def p347_delta {n : ℕ} : Equiv.Perm (Fin n) → ℤ := fun w => if w = 1 then 1 else 0

theorem p347_T_zero {n : ℕ} (r : Fin n → ℤ) :
    p347_T r (0 : Equiv.Perm (Fin n) → ℤ) = 0 := by
  funext w
  simp [p347_T]

theorem p347_D_delta {n : ℕ} (a0 b0 : Fin n) (hab : a0 < b0) :
    p347_D a0 b0 (p347_delta : Equiv.Perm (Fin n) → ℤ) = 0 := by
  funext w
  unfold p347_D p347_delta
  split_ifs with k1 k2
  · exfalso
    have e : w = Equiv.swap a0 b0 := by
      rw [mul_eq_one_iff_eq_inv, Equiv.swap_inv] at k2; exact k2
    rw [e, Equiv.swap_apply_left, Equiv.swap_apply_right] at k1
    exact lt_asymm hab k1
  · rfl
  · rfl

theorem p347_S_delta {n : ℕ} (a0 b0 : Fin n) (hab : a0 < b0) :
    p347_S a0 b0 (p347_delta : Equiv.Perm (Fin n) → ℤ) = p347_delta := by
  unfold p347_S
  rw [p347_D_delta a0 b0 hab, p347_T_zero, sub_zero]

def p347_G {n : ℕ} (m : ℕ) (A : Fin m → Fin n → ℤ) (w : Equiv.Perm (Fin n)) : ℤ :=
  ∑ s : Fin m → Fin n × Fin n,
    if OMA.S_mo_235052.IsChain s ∧ OMA.S_mo_235052.prefixProd s m = w then
      ∏ k, (A k (s k).1 - A k (s k).2) else 0

theorem p347_pp_le {n m : ℕ} (s' : Fin m → Fin n × Fin n) (p : Fin n × Fin n) (k : ℕ)
    (hk : k ≤ m) :
    OMA.S_mo_235052.prefixProd (Fin.snoc s' p : Fin (m + 1) → Fin n × Fin n) k =
      OMA.S_mo_235052.prefixProd s' k := by
  unfold OMA.S_mo_235052.prefixProd
  rw [List.finRange_succ_last, List.take_append_of_le_length (by rw [List.length_map, List.length_finRange]; exact hk),
    ← List.map_take, List.map_map]
  congr 2
  funext i
  simp [Fin.snoc_castSucc]

theorem p347_pp_last {n m : ℕ} (s' : Fin m → Fin n × Fin n) (p : Fin n × Fin n) :
    OMA.S_mo_235052.prefixProd (Fin.snoc s' p : Fin (m + 1) → Fin n × Fin n) (m + 1) =
      OMA.S_mo_235052.prefixProd s' m * Equiv.swap p.1 p.2 := by
  unfold OMA.S_mo_235052.prefixProd
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp),
    List.finRange_succ_last, List.map_append, List.prod_append, List.map_map]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Fin.snoc_last]
  congr 3
  funext i
  simp [Fin.snoc_castSucc]

theorem p347_pp_zero {n m : ℕ} (s : Fin m → Fin n × Fin n) :
    OMA.S_mo_235052.prefixProd s 0 = 1 := by
  unfold OMA.S_mo_235052.prefixProd
  simp

theorem p347_chain_len {n : ℕ} : ∀ (m : ℕ) (s : Fin m → Fin n × Fin n),
    OMA.S_mo_235052.IsChain s →
      OMA.S_mo_235052.len (OMA.S_mo_235052.prefixProd s m) = m := by
  intro m
  cases m with
  | zero => intro s _; rw [p347_pp_zero, p347_len_one]
  | succ m => intro s hs; exact hs.2 (Fin.last m)

theorem p347_chain_snoc {n m : ℕ} (s' : Fin m → Fin n × Fin n) (p : Fin n × Fin n) :
    OMA.S_mo_235052.IsChain (Fin.snoc s' p : Fin (m + 1) → Fin n × Fin n) ↔
      (OMA.S_mo_235052.IsChain s' ∧ p.1 < p.2 ∧
        OMA.S_mo_235052.len (OMA.S_mo_235052.prefixProd s' m * Equiv.swap p.1 p.2) = m + 1) := by
  unfold OMA.S_mo_235052.IsChain
  rw [Fin.forall_fin_succ', Fin.forall_fin_succ']
  have e : ∀ i : Fin m,
      OMA.S_mo_235052.prefixProd (Fin.snoc s' p : Fin (m + 1) → Fin n × Fin n) (i.val + 1) =
        OMA.S_mo_235052.prefixProd s' (i.val + 1) := fun i => p347_pp_le s' p _ (by omega)
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last, Fin.val_castSucc, p347_pp_last, e]
  tauto

theorem p347_G_zero {n : ℕ} (A : Fin 0 → Fin n → ℤ) : p347_G 0 A = p347_delta := by
  funext w
  unfold p347_G p347_delta
  rw [Fintype.sum_unique]
  have hc : OMA.S_mo_235052.IsChain (default : Fin 0 → Fin n × Fin n) :=
    ⟨fun k => k.elim0, fun k => k.elim0⟩
  rw [p347_pp_zero]
  simp only [hc, true_and, Finset.univ_eq_empty, Finset.prod_empty]
  by_cases h : w = 1
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun e => h e.symm)]

theorem p347_G_term {n m : ℕ} (A : Fin (m + 1) → Fin n → ℤ) (w : Equiv.Perm (Fin n))
    (p : Fin n × Fin n) (s' : Fin m → Fin n × Fin n) :
    (if OMA.S_mo_235052.IsChain (Fin.snoc s' p : Fin (m + 1) → Fin n × Fin n) ∧
        OMA.S_mo_235052.prefixProd (Fin.snoc s' p : Fin (m + 1) → Fin n × Fin n) (m + 1) = w then
      ∏ k : Fin (m + 1), (A k ((Fin.snoc s' p : Fin (m + 1) → Fin n × Fin n) k).1 -
        A k ((Fin.snoc s' p : Fin (m + 1) → Fin n × Fin n) k).2) else 0) =
    (if p.1 < p.2 ∧
        OMA.S_mo_235052.len (w * Equiv.swap p.1 p.2) + 1 = OMA.S_mo_235052.len w then
      (A (Fin.last m) p.1 - A (Fin.last m) p.2) *
        (if OMA.S_mo_235052.IsChain s' ∧
            OMA.S_mo_235052.prefixProd s' m = w * Equiv.swap p.1 p.2 then
          ∏ k : Fin m, (A k.castSucc (s' k).1 - A k.castSucc (s' k).2) else 0) else 0) := by
  rw [Fin.prod_univ_castSucc]
  simp only [p347_chain_snoc, p347_pp_last, Fin.snoc_castSucc, Fin.snoc_last]
  have hiff : ((OMA.S_mo_235052.IsChain s' ∧ p.1 < p.2 ∧
        OMA.S_mo_235052.len (OMA.S_mo_235052.prefixProd s' m * Equiv.swap p.1 p.2) = m + 1) ∧
        OMA.S_mo_235052.prefixProd s' m * Equiv.swap p.1 p.2 = w) ↔
      ((p.1 < p.2 ∧
        OMA.S_mo_235052.len (w * Equiv.swap p.1 p.2) + 1 = OMA.S_mo_235052.len w) ∧
        (OMA.S_mo_235052.IsChain s' ∧
          OMA.S_mo_235052.prefixProd s' m = w * Equiv.swap p.1 p.2)) := by
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      have h5 : OMA.S_mo_235052.prefixProd s' m = w * Equiv.swap p.1 p.2 := by
        rw [← h4, mul_assoc, Equiv.swap_mul_self, mul_one]
      have h6 := p347_chain_len m s' h1
      refine ⟨⟨h2, ?_⟩, h1, h5⟩
      rw [← h5, h6, ← h4, h3]
    · rintro ⟨⟨h2, h3⟩, h1, h5⟩
      have h4 : OMA.S_mo_235052.prefixProd s' m * Equiv.swap p.1 p.2 = w := by
        rw [h5, mul_assoc, Equiv.swap_mul_self, mul_one]
      have h6 := p347_chain_len m s' h1
      refine ⟨⟨h1, h2, ?_⟩, h4⟩
      rw [h4]
      rw [← h5, h6] at h3
      exact h3.symm
  by_cases hA : ((OMA.S_mo_235052.IsChain s' ∧ p.1 < p.2 ∧
        OMA.S_mo_235052.len (OMA.S_mo_235052.prefixProd s' m * Equiv.swap p.1 p.2) = m + 1) ∧
        OMA.S_mo_235052.prefixProd s' m * Equiv.swap p.1 p.2 = w)
  · obtain ⟨q1, q2⟩ := hiff.mp hA
    rw [if_pos hA, if_pos q1, if_pos q2]
    ring
  · rw [if_neg hA]
    split_ifs with q1 q2
    · exact absurd (hiff.mpr ⟨q1, q2⟩) hA
    · simp
    · rfl

theorem p347_G_succ {n m : ℕ} (A : Fin (m + 1) → Fin n → ℤ) :
    p347_G (m + 1) A = p347_T (A (Fin.last m)) (p347_G m (fun k => A k.castSucc)) := by
  funext w
  unfold p347_T p347_G
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m + 1) => Fin n × Fin n)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine (Finset.sum_congr rfl (fun s' _ => p347_G_term A w p s')).trans ?_
  by_cases hc : p.1 < p.2 ∧
      OMA.S_mo_235052.len (w * Equiv.swap p.1 p.2) + 1 = OMA.S_mo_235052.len w
  · simp only [if_pos hc, Finset.mul_sum]
  · simp only [if_neg hc, Finset.sum_const_zero]

theorem p347_G_supp {n m : ℕ} (A : Fin m → Fin n → ℤ) (w : Equiv.Perm (Fin n))
    (hw : OMA.S_mo_235052.len w ≠ m) : p347_G m A w = 0 := by
  unfold p347_G
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [if_neg]
  rintro ⟨h1, h2⟩
  exact hw (by rw [← h2]; exact p347_chain_len m s h1)

theorem p347_G_fold {n : ℕ} : ∀ (m : ℕ) (A : Fin m → Fin n → ℤ),
    p347_G m A = List.foldl (fun v r => p347_T r v) p347_delta (List.ofFn A) := by
  intro m
  induction m with
  | zero => intro A; rw [p347_G_zero, List.ofFn_zero, List.foldl_nil]
  | succ m ih =>
    intro A
    rw [p347_G_succ, List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih]

theorem p347_alpha_eq (n : ℕ) (A : Matrix (Fin (n * (n - 1) / 2)) (Fin n) ℤ) :
    OMA.S_mo_235052.alpha n A =
      ∑ w : Equiv.Perm (Fin n), p347_G (n * (n - 1) / 2) (fun k i => A k i) w := by
  unfold OMA.S_mo_235052.alpha p347_G
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : OMA.S_mo_235052.IsChain s
  · simp [hs]
  · simp [hs]

theorem p347_rows (n : ℕ) (A : Matrix (Fin (n * (n - 1) / 2)) (Fin n) ℤ)
    (σ : Equiv.Perm (Fin (n * (n - 1) / 2))) :
    OMA.S_mo_235052.alpha n (A.submatrix σ id) = OMA.S_mo_235052.alpha n A := by
  rw [p347_alpha_eq, p347_alpha_eq]
  have e : p347_G (n * (n - 1) / 2) (fun k i => A.submatrix σ id k i) =
      p347_G (n * (n - 1) / 2) (fun k i => A k i) := by
    rw [p347_G_fold, p347_G_fold]
    have hrc : RightCommutative (fun (v : Equiv.Perm (Fin n) → ℤ) (r : Fin n → ℤ) => p347_T r v) :=
      ⟨fun v r r' => p347_comm r' r v⟩
    exact List.Perm.foldl_eq (rcomm := hrc) (Equiv.Perm.ofFn_comp_perm σ (fun k i => A k i)) _
  rw [e]

theorem p347_G_cols {n : ℕ} (a0 b0 : Fin n) (h : b0.val = a0.val + 1) :
    ∀ (m : ℕ) (A : Fin m → Fin n → ℤ),
      p347_G m (fun k x => A k (Equiv.swap a0 b0 x)) = p347_S a0 b0 (p347_G m A) := by
  have hab : a0 < b0 := by rw [Fin.lt_def]; omega
  intro m
  induction m with
  | zero => intro A; rw [p347_G_zero, p347_G_zero, p347_S_delta a0 b0 hab]
  | succ m ih =>
    intro A
    rw [p347_G_succ, p347_G_succ, p347_S_T _ _ a0 b0 h, ← ih]

theorem p347_swap_eq {n : ℕ} (p : Fin n × Fin n) (a0 b0 : Fin n) (hp : p.1 < p.2)
    (hab : a0 < b0) (e : Equiv.swap p.1 p.2 = Equiv.swap a0 b0) : p = (a0, b0) := by
  have e1 : Equiv.swap p.1 p.2 p.1 = Equiv.swap a0 b0 p.1 := by rw [e]
  have e2 : Equiv.swap p.1 p.2 p.2 = Equiv.swap a0 b0 p.2 := by rw [e]
  rw [Equiv.swap_apply_left] at e1
  rw [Equiv.swap_apply_right] at e2
  rw [Equiv.swap_apply_def] at e1 e2
  obtain ⟨x, y⟩ := p
  simp only [Fin.lt_def, Fin.ext_iff, Prod.mk.injEq] at *
  split_ifs at e1 e2 <;> omega

theorem p347_top_TD {n : ℕ} (a0 b0 : Fin n) (h : b0.val = a0.val + 1)
    (v : Equiv.Perm (Fin n) → ℤ)
    (hv : ∀ w, OMA.S_mo_235052.len w ≠ n * (n - 1) / 2 → v w = 0) (w : Equiv.Perm (Fin n)) :
    p347_T (p347_al a0 b0) (p347_D a0 b0 v) w = 2 * v w := by
  have hab : a0 < b0 := by rw [Fin.lt_def]; omega
  unfold p347_T
  rw [Finset.sum_eq_single (a0, b0)]
  · have hal : p347_al a0 b0 a0 - p347_al a0 b0 b0 = 2 := by
      unfold p347_al
      rw [if_pos rfl, if_neg (ne_of_lt hab).symm, if_pos rfl]
      norm_num
    dsimp only
    rw [hal]
    unfold p347_D
    rw [mul_assoc w, Equiv.swap_mul_self, mul_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    by_cases k : w b0 < w a0
    · rw [if_pos (And.intro hab ((p347_adj w a0 b0 h).mpr k)), if_pos k]
    · have n1 : ¬(a0 < b0 ∧ OMA.S_mo_235052.len (w * Equiv.swap a0 b0) + 1 =
          OMA.S_mo_235052.len w) := fun e => k ((p347_adj w a0 b0 h).mp e.2)
      rw [if_neg n1, hv w (fun e => k (p347_top_inv w e a0 b0 hab)), mul_zero]
  · intro p _ hp
    split_ifs with hc
    · have hD : p347_D a0 b0 v (w * Equiv.swap p.1 p.2) = 0 := by
        unfold p347_D
        split_ifs with k
        · by_contra hne
          have l1 : OMA.S_mo_235052.len (w * Equiv.swap p.1 p.2 * Equiv.swap a0 b0) =
              n * (n - 1) / 2 := by
            by_contra e; exact hne (hv _ e)
          have l2 := p347_adj_up (w * Equiv.swap p.1 p.2) a0 b0 h k
          have l3 : OMA.S_mo_235052.len w = n * (n - 1) / 2 := by
            have l4 := hc.2
            omega
          have e := p347_top_unique _ _ l1 l3
          have e3 : Equiv.swap p.1 p.2 * Equiv.swap a0 b0 = 1 := by
            rw [mul_assoc] at e
            exact mul_left_cancel (a := w) (by rw [e, mul_one])
          rw [mul_eq_one_iff_eq_inv, Equiv.swap_inv] at e3
          exact hp (p347_swap_eq p a0 b0 hc.1 hab e3)
        · rfl
      rw [hD, mul_zero]
    · rfl
  · intro hn; exact absurd (Finset.mem_univ _) hn

theorem p347_cols_adj (n : ℕ) (A : Matrix (Fin (n * (n - 1) / 2)) (Fin n) ℤ) (a0 b0 : Fin n)
    (h : b0.val = a0.val + 1) :
    OMA.S_mo_235052.alpha n (A.submatrix id (Equiv.swap a0 b0)) =
      - OMA.S_mo_235052.alpha n A := by
  rw [p347_alpha_eq, p347_alpha_eq]
  have e : p347_G (n * (n - 1) / 2) (fun k i => A.submatrix id (Equiv.swap a0 b0) k i) =
      p347_S a0 b0 (p347_G (n * (n - 1) / 2) (fun k i => A k i)) :=
    p347_G_cols a0 b0 h _ (fun k i => A k i)
  rw [e, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold p347_S
  rw [Pi.sub_apply, p347_top_TD a0 b0 h _ (fun w hw => p347_G_supp _ w hw) w]
  ring

theorem p347_cols (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) :
    ∀ A : Matrix (Fin ((n + 1) * (n + 1 - 1) / 2)) (Fin (n + 1)) ℤ,
      OMA.S_mo_235052.alpha (n + 1) (A.submatrix id π) =
        ((Equiv.Perm.sign π : ℤˣ) : ℤ) * OMA.S_mo_235052.alpha (n + 1) A := by
  have hmem : π ∈ Submonoid.closure
      (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; exact Submonoid.mem_top π
  induction hmem using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro A
    have hne : i.castSucc ≠ i.succ := fun e => by
      have e' := congrArg Fin.val e
      simp at e'
    rw [p347_cols_adj (n + 1) A i.castSucc i.succ (by simp), Equiv.Perm.sign_swap hne]
    simp
  | one =>
    intro A
    simp
  | mul x y _ _ ihx ihy =>
    intro A
    have e : A.submatrix id (x * y) = (A.submatrix id x).submatrix id y := by
      ext k i; rfl
    rw [e, ihy, ihx, Equiv.Perm.sign_mul, Units.val_mul]
    ring

end Mo235052Corrected

open OMA.S_mo_235052 Mo235052Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_235052.main := by
  intro n A
  refine ⟨fun k l => p347_rows n A (Equiv.swap k l), ?_⟩
  intro i j hij
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [p347_cols n (Equiv.swap i j) A, Equiv.Perm.sign_swap hij]
    simp
