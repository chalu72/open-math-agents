import OMAStatements.S_oeis_a270222

import Mathlib

/-!
# OEIS A270222: ON cells at stage 2^n - 1 for Rule 131 and its 16 companion rules

For n ≥ 1 all 17 rules have the same configuration at stage 2^n - 1: a cell is OFF iff x + y is odd and |x| + |y| ≤ 2^n - 1.
The four classes of rules reach it by different dynamics (checkerboard diamond, two Pascal-triangle patterns, and a
self-similar pattern for Rule 131).
-/

namespace OeisA270222Corrected
open OMA.S_oeis_a270222 PowerSeries

/-- The automaton on the whole plane, centred at the origin. -/
def qC (r : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | t + 1 => fun x y => r.testBit ((qC r t x y).toNat + 2 * ((qC r t (x - 1) y).toNat +
      (qC r t (x + 1) y).toNat + (qC r t x (y - 1)).toNat + (qC r t x (y + 1)).toNat))

/-- The uniform exterior. -/
def qE (r : ℕ) : ℕ → Bool
  | 0 => false
  | t + 1 => r.testBit (9 * (qE r t).toNat)

lemma qC_far (r : ℕ) : ∀ (t : ℕ) (x y : ℤ), (x < -(t : ℤ) ∨ (t : ℤ) < x ∨ y < -(t : ℤ) ∨ (t : ℤ) < y) →
    qC r t x y = qE r t
  | 0, x, y, h => by
    simp only [qC, qE]
    exact decide_eq_false (by omega)
  | t + 1, x, y, h => by
    have h1 := qC_far r t x y (by omega)
    have h2 := qC_far r t (x - 1) y (by omega)
    have h3 := qC_far r t (x + 1) y (by omega)
    have h4 := qC_far r t x (y - 1) (by omega)
    have h5 := qC_far r t x (y + 1) (by omega)
    simp only [qC, qE, h1, h2, h3, h4, h5]
    cases qE r t <;> simp

lemma cell_mk (e : Bool) (n : ℕ) (F : ℕ → ℕ → Bool) (x y : ℤ) :
    cell ⟨e, (Array.range n).map fun j => (Array.range n).map fun i => F i j⟩ x y =
      if 0 ≤ x ∧ x < n ∧ 0 ≤ y ∧ y < n then F x.toNat y.toNat else e := by
  unfold cell
  by_cases hx : 0 ≤ x ∧ x < n ∧ 0 ≤ y ∧ y < n
  · have h1 : y.toNat < n := by omega
    have h2 : x.toNat < n := by omega
    rw [if_pos ⟨hx.1, hx.2.2.1⟩, if_pos hx]
    simp [h1, h2]
  · rw [if_neg hx]
    by_cases h0 : 0 ≤ x ∧ 0 ≤ y
    · rw [if_pos h0]
      by_cases h1 : y.toNat < n
      · have h2 : ¬ x.toNat < n := by omega
        simp [h1, h2]
      · simp [h1]
    · rw [if_neg h0]

def qM (r t : ℕ) : Array (Array Bool) :=
  (Array.range (2 * t + 1)).map fun (j : ℕ) => (Array.range (2 * t + 1)).map fun (i : ℕ) =>
    qC r t ((i : ℤ) - t) ((j : ℤ) - t)

lemma qC_shift (r t : ℕ) (X Y : ℤ) :
    r.testBit ((qC r t (X - 1 - t) (Y - 1 - t)).toNat + 2 * ((qC r t (X - 1 - 1 - t) (Y - 1 - t)).toNat +
      (qC r t (X - 1 + 1 - t) (Y - 1 - t)).toNat + (qC r t (X - 1 - t) (Y - 1 - 1 - t)).toNat +
      (qC r t (X - 1 - t) (Y - 1 + 1 - t)).toNat)) = qC r (t + 1) (X - ((t + 1 : ℕ) : ℤ)) (Y - ((t + 1 : ℕ) : ℤ)) := by
  have e1 : X - 1 - t = X - ((t + 1 : ℕ) : ℤ) := by push_cast; ring
  have e2 : X - 1 - 1 - t = X - ((t + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
  have e3 : X - 1 + 1 - t = X - ((t + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
  have f1 : Y - 1 - t = Y - ((t + 1 : ℕ) : ℤ) := by push_cast; ring
  have f2 : Y - 1 - 1 - t = Y - ((t + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
  have f3 : Y - 1 + 1 - t = Y - ((t + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
  rw [e1, e2, e3, f1, f2, f3]
  rfl

lemma stage_eq (r : ℕ) : ∀ t : ℕ, stage r t = ⟨qE r t, qM r t⟩
  | 0 => by
    show (⟨false, #[#[true]]⟩ : Stage) = _
    rw [qM, show Array.range (2 * 0 + 1) = #[0] from rfl]
    simp [qE, qC]
  | t + 1 => by
    have ih := stage_eq r t
    have hc : ∀ X Y : ℤ, cell (stage r t) X Y = qC r t (X - t) (Y - t) := by
      intro X Y
      rw [ih, qM, cell_mk]
      split_ifs with h
      · have e1 : ((X.toNat : ℕ) : ℤ) = X := Int.toNat_of_nonneg h.1
        have e2 : ((Y.toNat : ℕ) : ℤ) = Y := Int.toNat_of_nonneg h.2.2.1
        rw [e1, e2]
      · exact (qC_far r t _ _ (by omega)).symm
    have he : (stage r t).exterior = qE r t := by rw [ih]
    simp only [stage, hc, he, qC_shift]
    rfl

lemma fold_row (g : ℕ → Bool) : ∀ (m : ℕ) (init : ℤ),
    ((Array.range m).map g).foldl (fun s b => s + (b.toNat : ℤ)) init =
      init + ∑ i ∈ Finset.range m, ((g i).toNat : ℤ)
  | 0, init => by
    rw [show Array.range 0 = #[] from rfl]
    simp
  | m + 1, init => by
    rw [Array.range_succ, Array.map_append, Array.foldl_append, fold_row g m init,
      Finset.sum_range_succ]
    simp [add_assoc]

lemma fold_rows (n : ℕ) (F : ℕ → ℕ → Bool) : ∀ (m : ℕ),
    ((Array.range m).map fun j => (Array.range n).map fun i => F i j).foldl
      (fun total row => row.foldl (fun s b => s + (b.toNat : ℤ)) total) 0 =
      ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range n, ((F i j).toNat : ℤ)
  | 0 => by
    rw [show Array.range 0 = #[] from rfl]
    simp
  | m + 1 => by
    rw [Array.range_succ, Array.map_append, Array.foldl_append, fold_rows n F m]
    simpa [Finset.sum_range_succ] using fold_row (fun i => F i m) n _

lemma sampled_eq (r n : ℕ) : sampled r n =
    ∑ j ∈ Finset.range (2 * (2 ^ n - 1) + 1), ∑ i ∈ Finset.range (2 * (2 ^ n - 1) + 1),
      ((qC r (2 ^ n - 1) ((i : ℤ) - ((2 ^ n - 1 : ℕ) : ℤ)) ((j : ℤ) - ((2 ^ n - 1 : ℕ) : ℤ))).toNat : ℤ) := by
  unfold sampled
  rw [stage_eq]
  show Array.foldl _ 0 (qM r (2 ^ n - 1)) = _
  unfold qM
  exact fold_rows _ _ _

/-- The common configuration at stage `T = 2 ^ n - 1`: OFF exactly on the odd cells of the diamond. -/
def qFin (T : ℕ) (x y : ℤ) : Bool :=
  !decide ((x + y) % 2 = 1 ∧ x + y ≤ T ∧ -(T : ℤ) ≤ x + y ∧ x - y ≤ T ∧ y - x ≤ T)

lemma diamond_count (T : ℕ) (hT : T % 2 = 1) :
    ∑ j ∈ Finset.range (2 * T + 1), ∑ i ∈ Finset.range (2 * T + 1),
      ((qFin T ((i : ℤ) - T) ((j : ℤ) - T)).toNat : ℤ) = (2 * (T : ℤ) + 1) ^ 2 - ((T : ℤ) + 1) ^ 2 := by
  have h1 : ∀ j i : ℕ, ((qFin T ((i : ℤ) - T) ((j : ℤ) - T)).toNat : ℤ) = 1 -
      (if (((i : ℤ) - T + ((j : ℤ) - T)) % 2 = 1 ∧ (i : ℤ) - T + ((j : ℤ) - T) ≤ T ∧
        -(T : ℤ) ≤ (i : ℤ) - T + ((j : ℤ) - T) ∧ (i : ℤ) - T - ((j : ℤ) - T) ≤ T ∧
        (j : ℤ) - T - ((i : ℤ) - T) ≤ T) then 1 else 0) := by
    intro j i
    by_cases h : (((i : ℤ) - T + ((j : ℤ) - T)) % 2 = 1 ∧ (i : ℤ) - T + ((j : ℤ) - T) ≤ T ∧
        -(T : ℤ) ≤ (i : ℤ) - T + ((j : ℤ) - T) ∧ (i : ℤ) - T - ((j : ℤ) - T) ≤ T ∧
        (j : ℤ) - T - ((i : ℤ) - T) ≤ T)
    · rw [if_pos h]
      unfold qFin
      rw [decide_eq_true h]
      rfl
    · rw [if_neg h]
      unfold qFin
      rw [decide_eq_false h]
      rfl
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [← Finset.sum_product', Finset.sum_boole]
  have hcard : (Finset.filter (fun p : ℕ × ℕ => (((p.2 : ℤ) - T + ((p.1 : ℤ) - T)) % 2 = 1 ∧
        (p.2 : ℤ) - T + ((p.1 : ℤ) - T) ≤ T ∧ -(T : ℤ) ≤ (p.2 : ℤ) - T + ((p.1 : ℤ) - T) ∧
        (p.2 : ℤ) - T - ((p.1 : ℤ) - T) ≤ T ∧ (p.1 : ℤ) - T - ((p.2 : ℤ) - T) ≤ T))
      (Finset.range (2 * T + 1) ×ˢ Finset.range (2 * T + 1))).card =
      (Finset.range (T + 1) ×ˢ Finset.range (T + 1)).card := by
    apply Finset.card_nbij' (fun p => ((p.1 + p.2 - T) / 2, (p.2 + T - p.1) / 2))
      (fun q => (q.1 + T - q.2, q.1 + q.2))
    · rintro ⟨j, i⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h ⊢
      omega
    · rintro ⟨p, q⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h ⊢
      omega
    · rintro ⟨j, i⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Prod.mk.injEq] at h ⊢
      omega
    · rintro ⟨p, q⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Prod.mk.injEq] at h ⊢
      omega
  rw [hcard, Finset.card_product, Finset.card_range]
  push_cast
  ring

lemma sampled_of_fin (r n : ℕ) (hn : 1 ≤ n)
    (h : ∀ x y : ℤ, qC r (2 ^ n - 1) x y = qFin (2 ^ n - 1) x y) :
    sampled r n = 1 - 2 ^ (2 + n) + 3 * 4 ^ n := by
  rw [sampled_eq]
  simp only [h]
  have hT : (2 ^ n - 1) % 2 = 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ]
    omega
  rw [diamond_count _ hT]
  have h1 : (((2 ^ n - 1 : ℕ) : ℕ) : ℤ) = 2 ^ n - 1 := by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    push_cast [Nat.cast_sub this]
    ring
  have h4 : (4 : ℤ) ^ n = (2 ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h1, h4, pow_add]
  ring

lemma qodd (n : ℕ) (hn : 1 ≤ n) : (2 ^ n - 1) % 2 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [pow_succ]
  omega

lemma qC_succ (r t : ℕ) (x y : ℤ) : qC r (t + 1) x y = r.testBit ((qC r t x y).toNat +
    2 * ((qC r t (x - 1) y).toNat + (qC r t (x + 1) y).toNat + (qC r t x (y - 1)).toNat +
      (qC r t x (y + 1)).toNat)) := rfl

/-! ### Class A1 (163, 171, 227, 235): growing checkerboard diamond -/

def qQ (t : ℕ) (x y : ℤ) : Prop :=
  x + y ≤ (t : ℤ) ∧ -(t : ℤ) ≤ x + y ∧ x - y ≤ (t : ℤ) ∧ y - x ≤ (t : ℤ) ∧ (x + y + (t : ℤ)) % 2 = 0

instance qQ_dec (t : ℕ) (x y : ℤ) : Decidable (qQ t x y) := by
  unfold qQ
  infer_instance

lemma stepA1e0 (r : ℕ) (hb : r.testBit 0 = true ∧ r.testBit 1 = true ∧ r.testBit 2 = false ∧
      r.testBit 4 = false ∧ r.testBit 5 = true ∧ r.testBit 7 = true ∧ r.testBit 8 = false ∧
      r.testBit 9 = false) (t : ℕ)
    (ih : ∀ x y : ℤ, qC r t x y = decide (qQ t x y)) (x y : ℤ) (hp : (x + y + (t : ℤ)) % 2 = 0) :
    qC r (t + 1) x y = !decide (qQ (t + 1) x y) := by
  obtain ⟨b0, b1, b2, b4, b5, b7, b8, b9⟩ := hb
  rw [qC_succ, ih x y, ih (x - 1) y, ih (x + 1) y, ih x (y - 1), ih x (y + 1)]
  rcases (by omega : x + y ≤ -(t : ℤ) - 2 ∨ x + y = -(t : ℤ) - 1 ∨
    (-(t : ℤ) ≤ x + y ∧ x + y ≤ t) ∨ x + y = (t : ℤ) + 1 ∨ (t : ℤ) + 2 ≤ x + y) with
    h1 | h1 | h1 | h1 | h1 <;>
  rcases (by omega : x - y ≤ -(t : ℤ) - 2 ∨ x - y = -(t : ℤ) - 1 ∨
    (-(t : ℤ) ≤ x - y ∧ x - y ≤ t) ∨ x - y = (t : ℤ) + 1 ∨ (t : ℤ) + 2 ≤ x - y) with
    h2 | h2 | h2 | h2 | h2 <;>
  first
  | omega
  | ((first | rw [decide_eq_true (show qQ t x y by unfold qQ; omega)]
            | rw [decide_eq_false (show ¬ qQ t x y by unfold qQ; omega)]);
     (first | rw [decide_eq_true (show qQ t (x - 1) y by unfold qQ; omega)]
            | rw [decide_eq_false (show ¬ qQ t (x - 1) y by unfold qQ; omega)]);
     (first | rw [decide_eq_true (show qQ t (x + 1) y by unfold qQ; omega)]
            | rw [decide_eq_false (show ¬ qQ t (x + 1) y by unfold qQ; omega)]);
     (first | rw [decide_eq_true (show qQ t x (y - 1) by unfold qQ; omega)]
            | rw [decide_eq_false (show ¬ qQ t x (y - 1) by unfold qQ; omega)]);
     (first | rw [decide_eq_true (show qQ t x (y + 1) by unfold qQ; omega)]
            | rw [decide_eq_false (show ¬ qQ t x (y + 1) by unfold qQ; omega)]);
     (first | rw [decide_eq_true (show qQ (t + 1) x y by unfold qQ; push_cast; omega)]
            | rw [decide_eq_false (show ¬ qQ (t + 1) x y by unfold qQ; push_cast; omega)]);
     simp [b0, b1, b2, b4, b5, b7, b8, b9])

lemma stepA1e1 (r : ℕ) (hb : r.testBit 0 = true ∧ r.testBit 1 = true ∧ r.testBit 2 = false ∧
      r.testBit 4 = false ∧ r.testBit 5 = true ∧ r.testBit 7 = true ∧ r.testBit 8 = false ∧
      r.testBit 9 = false) (t : ℕ)
    (ih : ∀ x y : ℤ, qC r t x y = decide (qQ t x y)) (x y : ℤ) (hp : (x + y + (t : ℤ)) % 2 = 1) :
    qC r (t + 1) x y = !decide (qQ (t + 1) x y) := by
  obtain ⟨b0, b1, b2, b4, b5, b7, b8, b9⟩ := hb
  rw [qC_succ, ih x y, ih (x - 1) y, ih (x + 1) y, ih x (y - 1), ih x (y + 1)]
  rcases (by omega : x + y ≤ -(t : ℤ) - 2 ∨ x + y = -(t : ℤ) - 1 ∨
    (-(t : ℤ) ≤ x + y ∧ x + y ≤ t) ∨ x + y = (t : ℤ) + 1 ∨ (t : ℤ) + 2 ≤ x + y) with
    h1 | h1 | h1 | h1 | h1 <;>
  rcases (by omega : x - y ≤ -(t : ℤ) - 2 ∨ x - y = -(t : ℤ) - 1 ∨
    (-(t : ℤ) ≤ x - y ∧ x - y ≤ t) ∨ x - y = (t : ℤ) + 1 ∨ (t : ℤ) + 2 ≤ x - y) with
    h2 | h2 | h2 | h2 | h2 <;>
  first
  | omega
  | ((first | rw [decide_eq_true (show qQ t x y by unfold qQ; omega)]
            | rw [decide_eq_false (show ¬ qQ t x y by unfold qQ; omega)]);
     (first | rw [decide_eq_true (show qQ t (x - 1) y by unfold qQ; omega)]
            | rw [decide_eq_false (show ¬ qQ t (x - 1) y by unfold qQ; omega)]);
     (first | rw [decide_eq_true (show qQ t (x + 1) y by unfold qQ; omega)]
            | rw [decide_eq_false (show ¬ qQ t (x + 1) y by unfold qQ; omega)]);
     (first | rw [decide_eq_true (show qQ t x (y - 1) by unfold qQ; omega)]
            | rw [decide_eq_false (show ¬ qQ t x (y - 1) by unfold qQ; omega)]);
     (first | rw [decide_eq_true (show qQ t x (y + 1) by unfold qQ; omega)]
            | rw [decide_eq_false (show ¬ qQ t x (y + 1) by unfold qQ; omega)]);
     (first | rw [decide_eq_true (show qQ (t + 1) x y by unfold qQ; push_cast; omega)]
            | rw [decide_eq_false (show ¬ qQ (t + 1) x y by unfold qQ; push_cast; omega)]);
     simp [b0, b1, b2, b4, b5, b7, b8, b9])

lemma stepA1e (r : ℕ) (hb : r.testBit 0 = true ∧ r.testBit 1 = true ∧ r.testBit 2 = false ∧
      r.testBit 4 = false ∧ r.testBit 5 = true ∧ r.testBit 7 = true ∧ r.testBit 8 = false ∧
      r.testBit 9 = false) (t : ℕ)
    (ih : ∀ x y : ℤ, qC r t x y = decide (qQ t x y)) (x y : ℤ) :
    qC r (t + 1) x y = !decide (qQ (t + 1) x y) := by
  rcases (by omega : (x + y + (t : ℤ)) % 2 = 0 ∨ (x + y + (t : ℤ)) % 2 = 1) with hp | hp
  · exact stepA1e0 r hb t ih x y hp
  · exact stepA1e1 r hb t ih x y hp

lemma stepA1o0 (r : ℕ) (hb : r.testBit 0 = true ∧ r.testBit 1 = true ∧ r.testBit 2 = false ∧
      r.testBit 4 = false ∧ r.testBit 5 = true ∧ r.testBit 7 = true ∧ r.testBit 8 = false ∧
      r.testBit 9 = false) (t : ℕ)
    (ih : ∀ x y : ℤ, qC r t x y = !decide (qQ t x y)) (x y : ℤ) (hp : (x + y + (t : ℤ)) % 2 = 0) :
    qC r (t + 1) x y = decide (qQ (t + 1) x y) := by
  obtain ⟨b0, b1, b2, b4, b5, b7, b8, b9⟩ := hb
  rw [qC_succ, ih x y, ih (x - 1) y, ih (x + 1) y, ih x (y - 1), ih x (y + 1)]
  rcases (by omega : x + y ≤ -(t : ℤ) - 2 ∨ x + y = -(t : ℤ) - 1 ∨
    (-(t : ℤ) ≤ x + y ∧ x + y ≤ t) ∨ x + y = (t : ℤ) + 1 ∨ (t : ℤ) + 2 ≤ x + y) with
    h1 | h1 | h1 | h1 | h1 <;>
  rcases (by omega : x - y ≤ -(t : ℤ) - 2 ∨ x - y = -(t : ℤ) - 1 ∨
    (-(t : ℤ) ≤ x - y ∧ x - y ≤ t) ∨ x - y = (t : ℤ) + 1 ∨ (t : ℤ) + 2 ≤ x - y) with
    h2 | h2 | h2 | h2 | h2 <;>
  first
  | omega
  | ((first | rw [decide_eq_true (show qQ t x y by unfold qQ; omega)]
            | rw [decide_eq_false (show ¬ qQ t x y by unfold qQ; omega)]);
     (first | rw [decide_eq_true (show qQ t (x - 1) y by unfold qQ; omega)]
            | rw [decide_eq_false (show ¬ qQ t (x - 1) y by unfold qQ; omega)]);
     (first | rw [decide_eq_true (show qQ t (x + 1) y by unfold qQ; omega)]
            | rw [decide_eq_false (show ¬ qQ t (x + 1) y by unfold qQ; omega)]);
     (first | rw [decide_eq_true (show qQ t x (y - 1) by unfold qQ; omega)]
            | rw [decide_eq_false (show ¬ qQ t x (y - 1) by unfold qQ; omega)]);
     (first | rw [decide_eq_true (show qQ t x (y + 1) by unfold qQ; omega)]
            | rw [decide_eq_false (show ¬ qQ t x (y + 1) by unfold qQ; omega)]);
     (first | rw [decide_eq_true (show qQ (t + 1) x y by unfold qQ; push_cast; omega)]
            | rw [decide_eq_false (show ¬ qQ (t + 1) x y by unfold qQ; push_cast; omega)]);
     simp [b0, b1, b2, b4, b5, b7, b8, b9])

lemma stepA1o1 (r : ℕ) (hb : r.testBit 0 = true ∧ r.testBit 1 = true ∧ r.testBit 2 = false ∧
      r.testBit 4 = false ∧ r.testBit 5 = true ∧ r.testBit 7 = true ∧ r.testBit 8 = false ∧
      r.testBit 9 = false) (t : ℕ)
    (ih : ∀ x y : ℤ, qC r t x y = !decide (qQ t x y)) (x y : ℤ) (hp : (x + y + (t : ℤ)) % 2 = 1) :
    qC r (t + 1) x y = decide (qQ (t + 1) x y) := by
  obtain ⟨b0, b1, b2, b4, b5, b7, b8, b9⟩ := hb
  rw [qC_succ, ih x y, ih (x - 1) y, ih (x + 1) y, ih x (y - 1), ih x (y + 1)]
  rcases (by omega : x + y ≤ -(t : ℤ) - 2 ∨ x + y = -(t : ℤ) - 1 ∨
    (-(t : ℤ) ≤ x + y ∧ x + y ≤ t) ∨ x + y = (t : ℤ) + 1 ∨ (t : ℤ) + 2 ≤ x + y) with
    h1 | h1 | h1 | h1 | h1 <;>
  rcases (by omega : x - y ≤ -(t : ℤ) - 2 ∨ x - y = -(t : ℤ) - 1 ∨
    (-(t : ℤ) ≤ x - y ∧ x - y ≤ t) ∨ x - y = (t : ℤ) + 1 ∨ (t : ℤ) + 2 ≤ x - y) with
    h2 | h2 | h2 | h2 | h2 <;>
  first
  | omega
  | ((first | rw [decide_eq_true (show qQ t x y by unfold qQ; omega)]
            | rw [decide_eq_false (show ¬ qQ t x y by unfold qQ; omega)]);
     (first | rw [decide_eq_true (show qQ t (x - 1) y by unfold qQ; omega)]
            | rw [decide_eq_false (show ¬ qQ t (x - 1) y by unfold qQ; omega)]);
     (first | rw [decide_eq_true (show qQ t (x + 1) y by unfold qQ; omega)]
            | rw [decide_eq_false (show ¬ qQ t (x + 1) y by unfold qQ; omega)]);
     (first | rw [decide_eq_true (show qQ t x (y - 1) by unfold qQ; omega)]
            | rw [decide_eq_false (show ¬ qQ t x (y - 1) by unfold qQ; omega)]);
     (first | rw [decide_eq_true (show qQ t x (y + 1) by unfold qQ; omega)]
            | rw [decide_eq_false (show ¬ qQ t x (y + 1) by unfold qQ; omega)]);
     (first | rw [decide_eq_true (show qQ (t + 1) x y by unfold qQ; push_cast; omega)]
            | rw [decide_eq_false (show ¬ qQ (t + 1) x y by unfold qQ; push_cast; omega)]);
     simp [b0, b1, b2, b4, b5, b7, b8, b9])

lemma stepA1o (r : ℕ) (hb : r.testBit 0 = true ∧ r.testBit 1 = true ∧ r.testBit 2 = false ∧
      r.testBit 4 = false ∧ r.testBit 5 = true ∧ r.testBit 7 = true ∧ r.testBit 8 = false ∧
      r.testBit 9 = false) (t : ℕ)
    (ih : ∀ x y : ℤ, qC r t x y = !decide (qQ t x y)) (x y : ℤ) :
    qC r (t + 1) x y = decide (qQ (t + 1) x y) := by
  rcases (by omega : (x + y + (t : ℤ)) % 2 = 0 ∨ (x + y + (t : ℤ)) % 2 = 1) with hp | hp
  · exact stepA1o0 r hb t ih x y hp
  · exact stepA1o1 r hb t ih x y hp

lemma invA1 (r : ℕ) (hb : r.testBit 0 = true ∧ r.testBit 1 = true ∧ r.testBit 2 = false ∧
      r.testBit 4 = false ∧ r.testBit 5 = true ∧ r.testBit 7 = true ∧ r.testBit 8 = false ∧
      r.testBit 9 = false) : ∀ (k : ℕ) (x y : ℤ), qC r (2 * k) x y = decide (qQ (2 * k) x y)
  | 0, x, y => by
    show decide (x = 0 ∧ y = 0) = decide (qQ (2 * 0) x y)
    refine decide_eq_decide.mpr ?_
    unfold qQ
    constructor <;> intro h <;> omega
  | k + 1, x, y =>
    stepA1o r hb (2 * k + 1) (stepA1e r hb (2 * k) (invA1 r hb k)) x y

lemma finA1 (r : ℕ) (hb : r.testBit 0 = true ∧ r.testBit 1 = true ∧ r.testBit 2 = false ∧
      r.testBit 4 = false ∧ r.testBit 5 = true ∧ r.testBit 7 = true ∧ r.testBit 8 = false ∧
      r.testBit 9 = false) (n : ℕ) (hn : 1 ≤ n) (x y : ℤ) :
    qC r (2 ^ n - 1) x y = qFin (2 ^ n - 1) x y := by
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ n - 1 = 2 * k + 1 := ⟨(2 ^ n - 1) / 2, by have := qodd n hn; omega⟩
  rw [hk, stepA1e r hb (2 * k) (invA1 r hb k) x y]
  unfold qFin
  congr 1
  refine decide_eq_decide.mpr ?_
  unfold qQ
  push_cast
  constructor <;> intro h <;> omega

/-! ### The one-dimensional Pascal triangle mod 2 -/

def qP : ℕ → ℤ → Bool
  | 0 => fun m => decide (m = 0)
  | t + 1 => fun m => xor (qP t (m - 1)) (qP t (m + 1))

lemma qP_succ (t : ℕ) (m : ℤ) : qP (t + 1) m = xor (qP t (m - 1)) (qP t (m + 1)) := rfl

lemma qP_par : ∀ (t : ℕ) (m : ℤ), qP t m = true → (m + (t : ℤ)) % 2 = 0
  | 0, m, h => by
    simp only [qP, decide_eq_true_eq] at h
    omega
  | t + 1, m, h => by
    rw [qP_succ] at h
    cases h3 : qP t (m - 1) with
    | true =>
      have := qP_par t (m - 1) h3
      omega
    | false =>
      rw [h3] at h
      have h4 : qP t (m + 1) = true := by simpa using h
      have := qP_par t (m + 1) h4
      omega

lemma qP_adj (t : ℕ) (m : ℤ) (h : qP t m = true) : qP t (m - 1) = false ∧ qP t (m + 1) = false := by
  have h0 := qP_par t m h
  constructor
  · cases h1 : qP t (m - 1) with
    | false => rfl
    | true =>
      have := qP_par t (m - 1) h1
      omega
  · cases h1 : qP t (m + 1) with
    | false => rfl
    | true =>
      have := qP_par t (m + 1) h1
      omega

lemma qP_sym : ∀ (t : ℕ) (m : ℤ), qP t (-m) = qP t m
  | 0, m => by
    show decide (-m = 0) = decide (m = 0)
    refine decide_eq_decide.mpr ?_
    constructor <;> intro h <;> omega
  | t + 1, m => by
    rw [qP_succ, qP_succ, show -m - 1 = -(m + 1) by ring, show -m + 1 = -(m - 1) by ring,
      qP_sym t, qP_sym t, Bool.xor_comm]

lemma qP_two (t : ℕ) (m : ℤ) : qP (t + 2) m = xor (qP t (m - 2)) (qP t (m + 2)) := by
  show xor (xor (qP t (m - 1 - 1)) (qP t (m - 1 + 1))) (xor (qP t (m + 1 - 1)) (qP t (m + 1 + 1))) = _
  rw [show m - 1 - 1 = m - 2 by ring, show m - 1 + 1 = m by ring, show m + 1 - 1 = m by ring,
    show m + 1 + 1 = m + 2 by ring]
  cases qP t (m - 2) <;> cases qP t m <;> cases qP t (m + 2) <;> rfl

lemma qP_dbl : ∀ (t : ℕ) (m : ℤ), qP (2 * t) (2 * m) = qP t m
  | 0, m => by
    show decide (2 * m = 0) = decide (m = 0)
    refine decide_eq_decide.mpr ?_
    constructor <;> intro h <;> omega
  | t + 1, m => by
    rw [show 2 * (t + 1) = 2 * t + 2 by ring, qP_two, show 2 * m - 2 = 2 * (m - 1) by ring,
      show 2 * m + 2 = 2 * (m + 1) by ring, qP_dbl t, qP_dbl t, qP_succ]

lemma qP_odd (t : ℕ) (m : ℤ) : qP (2 * t + 1) (2 * m + 1) = xor (qP t m) (qP t (m + 1)) := by
  rw [qP_succ, show 2 * m + 1 - 1 = 2 * m by ring, show 2 * m + 1 + 1 = 2 * (m + 1) by ring,
    qP_dbl, qP_dbl]

lemma qP_full_step (T : ℕ) (hT : T % 2 = 1)
    (h : ∀ m : ℤ, qP T m = decide (m % 2 = 1 ∧ -(T : ℤ) ≤ m ∧ m ≤ (T : ℤ))) (m : ℤ) :
    qP (2 * T + 1) m = decide (m % 2 = 1 ∧ -((2 * T + 1 : ℕ) : ℤ) ≤ m ∧ m ≤ ((2 * T + 1 : ℕ) : ℤ)) := by
  by_cases hm : m % 2 = 1
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    rw [qP_odd, h k, h (k + 1)]
    by_cases hA : (k % 2 = 1 ∧ -(T : ℤ) ≤ k ∧ k ≤ (T : ℤ)) <;>
    by_cases hB : ((k + 1) % 2 = 1 ∧ -(T : ℤ) ≤ k + 1 ∧ k + 1 ≤ (T : ℤ))
    · omega
    · rw [decide_eq_true hA, decide_eq_false hB]
      exact (decide_eq_true (by push_cast; omega)).symm
    · rw [decide_eq_false hA, decide_eq_true hB]
      exact (decide_eq_true (by push_cast; omega)).symm
    · rw [decide_eq_false hA, decide_eq_false hB]
      exact (decide_eq_false (by push_cast; omega)).symm
  · rw [decide_eq_false (by omega)]
    cases h1 : qP (2 * T + 1) m with
    | false => rfl
    | true =>
      have := qP_par _ _ h1
      push_cast at this
      omega

lemma qP_one (m : ℤ) : qP 1 m = decide (m = 1 ∨ m = -1) := by
  show xor (decide (m - 1 = 0)) (decide (m + 1 = 0)) = _
  by_cases h1 : m - 1 = 0 <;> by_cases h2 : m + 1 = 0
  · omega
  · rw [decide_eq_true h1, decide_eq_false h2]
    exact (decide_eq_true (by omega)).symm
  · rw [decide_eq_false h1, decide_eq_true h2]
    exact (decide_eq_true (by omega)).symm
  · rw [decide_eq_false h1, decide_eq_false h2]
    exact (decide_eq_false (by omega)).symm

lemma qP_full : ∀ n : ℕ, 1 ≤ n → ∀ m : ℤ,
    qP (2 ^ n - 1) m = decide (m % 2 = 1 ∧ -((2 ^ n - 1 : ℕ) : ℤ) ≤ m ∧ m ≤ ((2 ^ n - 1 : ℕ) : ℤ)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro m
    show qP 1 m = decide (m % 2 = 1 ∧ -((1 : ℕ) : ℤ) ≤ m ∧ m ≤ ((1 : ℕ) : ℤ))
    rw [qP_one]
    refine decide_eq_decide.mpr ?_
    constructor <;> intro h <;> omega
  | succ n hn ih =>
    intro m
    have e : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    rw [e]
    exact qP_full_step _ (qodd n hn) ih m

/-- Stage 1 of every rule with bits 0, 1 on and bit 2 off. -/
lemma qC_one (r : ℕ) (b0 : r.testBit 0 = true) (b1 : r.testBit 1 = true) (b2 : r.testBit 2 = false)
    (x y : ℤ) : qC r 1 x y =
      !decide ((x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1)) := by
  rw [qC_succ]
  simp only [qC]
  rcases (by omega : (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨
    (x = 0 ∧ y = -1) ∨ ¬ ((x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨
    (x = 0 ∧ y = -1))) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
  · simp [b1]
  · simp [b2]
  · simp [b2]
  · simp [b2]
  · simp [b2]
  · rw [decide_eq_false (show ¬ (x = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ (x - 1 = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ (x + 1 = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ y - 1 = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ y + 1 = 0) by omega),
      decide_eq_false (show ¬ ((x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨
        (x = 0 ∧ y = -1)) by omega)]
    simp [b0]

/-! ### Class B1 (803, ...): product of two Pascal triangles -/

lemma coreB1 (r : ℕ) (hb : r.testBit 1 = true ∧ r.testBit 5 = true ∧ r.testBit 7 = false ∧
      r.testBit 8 = true ∧ r.testBit 9 = true) (p0 q0 p1 p2 q1 q2 : Bool)
    (hp : p0 = true → p1 = false ∧ p2 = false) (hq : q0 = true → q1 = false ∧ q2 = false) :
    r.testBit ((!(p0 && q0)).toNat + 2 * ((!(p1 && q1)).toNat + (!(p2 && q2)).toNat +
      (!(p1 && q2)).toNat + (!(p2 && q1)).toNat)) = !(xor p1 p2 && xor q1 q2) := by
  obtain ⟨b1, b5, b7, b8, b9⟩ := hb
  revert hp hq
  cases p0 <;> cases q0 <;> cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
    simp [b1, b5, b7, b8, b9]

lemma stepB1 (r : ℕ) (hb : r.testBit 1 = true ∧ r.testBit 5 = true ∧ r.testBit 7 = false ∧
      r.testBit 8 = true ∧ r.testBit 9 = true) (t : ℕ)
    (ih : ∀ x y : ℤ, qC r t x y = !(qP t (x + y) && qP t (x - y))) (x y : ℤ) :
    qC r (t + 1) x y = !(qP (t + 1) (x + y) && qP (t + 1) (x - y)) := by
  rw [qC_succ, ih x y, ih (x - 1) y, ih (x + 1) y, ih x (y - 1), ih x (y + 1), qP_succ, qP_succ,
    show x - 1 + y = x + y - 1 by ring, show x - 1 - y = x - y - 1 by ring,
    show x + 1 + y = x + y + 1 by ring, show x + 1 - y = x - y + 1 by ring,
    show x + (y - 1) = x + y - 1 by ring, show x - (y - 1) = x - y + 1 by ring,
    show x + (y + 1) = x + y + 1 by ring, show x - (y + 1) = x - y - 1 by ring]
  exact coreB1 r hb _ _ _ _ _ _ (qP_adj t (x + y)) (qP_adj t (x - y))

lemma invB1 (r : ℕ) (hb0 : r.testBit 0 = true ∧ r.testBit 2 = false)
    (hb : r.testBit 1 = true ∧ r.testBit 5 = true ∧ r.testBit 7 = false ∧
      r.testBit 8 = true ∧ r.testBit 9 = true) : ∀ (t : ℕ) (x y : ℤ),
    qC r (t + 1) x y = !(qP (t + 1) (x + y) && qP (t + 1) (x - y))
  | 0, x, y => by
    rw [qC_one r hb0.1 hb.1 hb0.2, qP_one, qP_one]
    congr 1
    rw [← Bool.decide_and]
    refine decide_eq_decide.mpr ?_
    constructor <;> intro h <;> omega
  | t + 1, x, y => stepB1 r hb (t + 1) (invB1 r hb0 hb t) x y

lemma finB1 (r : ℕ) (hb0 : r.testBit 0 = true ∧ r.testBit 2 = false)
    (hb : r.testBit 1 = true ∧ r.testBit 5 = true ∧ r.testBit 7 = false ∧
      r.testBit 8 = true ∧ r.testBit 9 = true) (n : ℕ) (hn : 1 ≤ n) (x y : ℤ) :
    qC r (2 ^ n - 1) x y = qFin (2 ^ n - 1) x y := by
  obtain ⟨s, hs⟩ : ∃ s, 2 ^ n - 1 = s + 1 := ⟨2 ^ n - 2, by have := qodd n hn; omega⟩
  have h := invB1 r hb0 hb s x y
  rw [← hs] at h
  rw [h, qP_full n hn, qP_full n hn]
  unfold qFin
  congr 1
  rw [← Bool.decide_and]
  refine decide_eq_decide.mpr ?_
  constructor <;> intro h <;> omega

/-! ### Class B0 (771, ...): rings, Pascal triangle in the radius -/

lemma qabs (x : ℤ) : (|x - 1| = |x| - 1 ∧ |x + 1| = |x| + 1) ∨ (|x - 1| = |x| + 1 ∧ |x + 1| = |x| - 1) ∨
    (x = 0 ∧ |x - 1| = |x| + 1 ∧ |x + 1| = |x| + 1) := by
  rcases lt_trichotomy 0 x with h | h | h
  · left
    constructor
    · rw [abs_of_nonneg (show 0 ≤ x - 1 by omega), abs_of_pos h]
    · rw [abs_of_nonneg (show 0 ≤ x + 1 by omega), abs_of_pos h]
  · right
    right
    subst h
    simp
  · right
    left
    constructor
    · rw [abs_of_neg (show x - 1 < 0 by omega), abs_of_neg h]
      ring
    · rw [abs_of_nonpos (show x + 1 ≤ 0 by omega), abs_of_neg h]
      ring

lemma coreB0 (r : ℕ) (hb : r.testBit 1 = true ∧ r.testBit 3 = false ∧ r.testBit 5 = false ∧
      r.testBit 7 = false ∧ r.testBit 8 = true ∧ r.testBit 9 = true) (zx zy : Prop)
    (p0 pm pp l rr d u : Bool) (hp : p0 = true → pm = false ∧ pp = false)
    (hx : (l = !pm ∧ rr = !pp) ∨ (l = !pp ∧ rr = !pm) ∨ (zx ∧ l = !pp ∧ rr = !pp))
    (hy : (d = !pm ∧ u = !pp) ∨ (d = !pp ∧ u = !pm) ∨ (zy ∧ d = !pp ∧ u = !pp))
    (h0 : zx → zy → pm = pp) :
    r.testBit ((!p0).toNat + 2 * (l.toNat + rr.toNat + d.toNat + u.toNat)) = !(xor pm pp) := by
  obtain ⟨b1, b3, b5, b7, b8, b9⟩ := hb
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hzx, rfl, rfl⟩ <;>
  rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hzy, rfl, rfl⟩ <;>
  first
  | (have h00 := h0 hzx hzy
     subst h00
     revert hp
     cases p0 <;> cases pm <;> simp [b1, b3, b5, b7, b8, b9])
  | (revert hp
     cases p0 <;> cases pm <;> cases pp <;> simp [b1, b3, b5, b7, b8, b9])

lemma stepB0 (r : ℕ) (hb : r.testBit 1 = true ∧ r.testBit 3 = false ∧ r.testBit 5 = false ∧
      r.testBit 7 = false ∧ r.testBit 8 = true ∧ r.testBit 9 = true) (t : ℕ)
    (ih : ∀ x y : ℤ, qC r t x y = !(qP t (|x| + |y|))) (x y : ℤ) :
    qC r (t + 1) x y = !(qP (t + 1) (|x| + |y|)) := by
  rw [qC_succ, ih x y, ih (x - 1) y, ih (x + 1) y, ih x (y - 1), ih x (y + 1), qP_succ]
  refine coreB0 r hb (x = 0) (y = 0) _ _ _ _ _ _ _ (qP_adj t (|x| + |y|)) ?_ ?_ ?_
  · rcases qabs x with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨h0, e1, e2⟩
    · left
      rw [e1, e2, show |x| - 1 + |y| = |x| + |y| - 1 by ring, show |x| + 1 + |y| = |x| + |y| + 1 by ring]
      exact ⟨rfl, rfl⟩
    · right
      left
      rw [e1, e2, show |x| - 1 + |y| = |x| + |y| - 1 by ring, show |x| + 1 + |y| = |x| + |y| + 1 by ring]
      exact ⟨rfl, rfl⟩
    · right
      right
      rw [e1, e2, show |x| + 1 + |y| = |x| + |y| + 1 by ring]
      exact ⟨h0, rfl, rfl⟩
  · rcases qabs y with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨h0, e1, e2⟩
    · left
      rw [e1, e2, show |x| + (|y| - 1) = |x| + |y| - 1 by ring, show |x| + (|y| + 1) = |x| + |y| + 1 by ring]
      exact ⟨rfl, rfl⟩
    · right
      left
      rw [e1, e2, show |x| + (|y| - 1) = |x| + |y| - 1 by ring, show |x| + (|y| + 1) = |x| + |y| + 1 by ring]
      exact ⟨rfl, rfl⟩
    · right
      right
      rw [e1, e2, show |x| + (|y| + 1) = |x| + |y| + 1 by ring]
      exact ⟨h0, rfl, rfl⟩
  · rintro rfl rfl
    rw [show |(0 : ℤ)| + |(0 : ℤ)| - 1 = -(1 : ℤ) by simp, show |(0 : ℤ)| + |(0 : ℤ)| + 1 = 1 by simp,
      qP_sym]

lemma invB0 (r : ℕ) (hb0 : r.testBit 0 = true ∧ r.testBit 2 = false)
    (hb : r.testBit 1 = true ∧ r.testBit 3 = false ∧ r.testBit 5 = false ∧
      r.testBit 7 = false ∧ r.testBit 8 = true ∧ r.testBit 9 = true) : ∀ (t : ℕ) (x y : ℤ),
    qC r (t + 1) x y = !(qP (t + 1) (|x| + |y|))
  | 0, x, y => by
    rw [qC_one r hb0.1 hb.1 hb0.2, qP_one]
    congr 1
    refine decide_eq_decide.mpr ?_
    rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
      rw [hx, hy] <;> constructor <;> intro h <;> omega
  | t + 1, x, y => stepB0 r hb (t + 1) (invB0 r hb0 hb t) x y

lemma finB0 (r : ℕ) (hb0 : r.testBit 0 = true ∧ r.testBit 2 = false)
    (hb : r.testBit 1 = true ∧ r.testBit 3 = false ∧ r.testBit 5 = false ∧
      r.testBit 7 = false ∧ r.testBit 8 = true ∧ r.testBit 9 = true) (n : ℕ) (hn : 1 ≤ n) (x y : ℤ) :
    qC r (2 ^ n - 1) x y = qFin (2 ^ n - 1) x y := by
  obtain ⟨s, hs⟩ : ∃ s, 2 ^ n - 1 = s + 1 := ⟨2 ^ n - 2, by have := qodd n hn; omega⟩
  have h := invB0 r hb0 hb s x y
  rw [← hs] at h
  rw [h, qP_full n hn]
  unfold qFin
  congr 1
  refine decide_eq_decide.mpr ?_
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
    rw [hx, hy] <;> constructor <;> intro h <;> omega

/-! ### Class A0 (rule 131): two-step rule on the lattice of even cells -/

def qhit (a b c d : Bool) : Bool := a || b || c || d

def qsel (c : ℕ) : Bool := decide (c = 1 ∨ c = 4)

/-- The two-step rule in terms of the 3 x 3 neighbourhood (m = -1, p = +1). -/
def qg (n00 nm0 np0 n0m n0p nmm nmp npm npp : Bool) : Bool :=
  qsel ((qhit n00 np0 n0p npp).toNat + (qhit n00 np0 n0m npm).toNat +
    (qhit n00 nm0 n0p nmp).toNat + (qhit n00 nm0 n0m nmm).toNat)

def qG2 (H : ℤ → ℤ → Bool) (u v : ℤ) : Bool :=
  qg (H u v) (H (u - 1) v) (H (u + 1) v) (H u (v - 1)) (H u (v + 1)) (H (u - 1) (v - 1))
    (H (u - 1) (v + 1)) (H (u + 1) (v - 1)) (H (u + 1) (v + 1))

def qF : ℕ → ℤ → ℤ → Bool
  | 0 => fun u v => decide (u = 0 ∧ v = 0)
  | s + 1 => qG2 (qF s)

/-- The face with lower left corner `(u, v)` has a corner in `qF s`. -/
def qFc (s : ℕ) (u v : ℤ) : Bool :=
  qhit (qF s u v) (qF s (u + 1) v) (qF s u (v + 1)) (qF s (u + 1) (v + 1))

lemma stepEO (t : ℕ) (H : ℤ → ℤ → Bool)
    (h1 : ∀ u v : ℤ, qC 131 t (u + v) (u - v) = H u v)
    (h2 : ∀ u v : ℤ, qC 131 t (u + v + 1) (u - v) = false) :
    (∀ u v : ℤ, qC 131 (t + 1) (u + v) (u - v) = true) ∧
    (∀ u v : ℤ, qC 131 (t + 1) (u + v + 1) (u - v) =
      !qhit (H u v) (H (u + 1) v) (H u (v + 1)) (H (u + 1) (v + 1))) := by
  constructor
  · intro u v
    have hl : qC 131 t (u + v - 1) (u - v) = false := by
      have := h2 (u - 1) (v - 1)
      rwa [show u - 1 + (v - 1) + 1 = u + v - 1 by ring, show u - 1 - (v - 1) = u - v by ring] at this
    have hd : qC 131 t (u + v) (u - v - 1) = false := by
      have := h2 (u - 1) v
      rwa [show u - 1 + v + 1 = u + v by ring, show u - 1 - v = u - v - 1 by ring] at this
    have hu : qC 131 t (u + v) (u - v + 1) = false := by
      have := h2 u (v - 1)
      rwa [show u + (v - 1) + 1 = u + v by ring, show u - (v - 1) = u - v + 1 by ring] at this
    rw [qC_succ, h1 u v, hl, h2 u v, hd, hu]
    cases H u v <;> decide
  · intro u v
    have hl : qC 131 t (u + v + 1 - 1) (u - v) = H u v := by
      have := h1 u v
      rwa [show u + v = u + v + 1 - 1 by ring] at this
    have hr : qC 131 t (u + v + 1 + 1) (u - v) = H (u + 1) (v + 1) := by
      have := h1 (u + 1) (v + 1)
      rwa [show u + 1 + (v + 1) = u + v + 1 + 1 by ring, show u + 1 - (v + 1) = u - v by ring] at this
    have hd : qC 131 t (u + v + 1) (u - v - 1) = H u (v + 1) := by
      have := h1 u (v + 1)
      rwa [show u + (v + 1) = u + v + 1 by ring, show u - (v + 1) = u - v - 1 by ring] at this
    have hu : qC 131 t (u + v + 1) (u - v + 1) = H (u + 1) v := by
      have := h1 (u + 1) v
      rwa [show u + 1 + v = u + v + 1 by ring, show u + 1 - v = u - v + 1 by ring] at this
    rw [qC_succ, h2 u v, hl, hr, hd, hu]
    cases H u v <;> cases H (u + 1) v <;> cases H u (v + 1) <;> cases H (u + 1) (v + 1) <;> decide

lemma qg_rule : ∀ n00 nm0 np0 n0m n0p nmm nmp npm npp : Bool,
    Nat.testBit 131 (true.toNat + 2 * ((!qhit nmm n0m nm0 n00).toNat + (!qhit n00 np0 n0p npp).toNat +
      (!qhit nm0 n00 nmp n0p).toNat + (!qhit n0m npm n00 np0).toNat)) =
    qg n00 nm0 np0 n0m n0p nmm nmp npm npp := by
  decide

lemma stepOE (t : ℕ) (H : ℤ → ℤ → Bool)
    (h1 : ∀ u v : ℤ, qC 131 t (u + v) (u - v) = true)
    (h2 : ∀ u v : ℤ, qC 131 t (u + v + 1) (u - v) =
      !qhit (H u v) (H (u + 1) v) (H u (v + 1)) (H (u + 1) (v + 1))) :
    (∀ u v : ℤ, qC 131 (t + 1) (u + v) (u - v) = qG2 H u v) ∧
    (∀ u v : ℤ, qC 131 (t + 1) (u + v + 1) (u - v) = false) := by
  constructor
  · intro u v
    have hl : qC 131 t (u + v - 1) (u - v) =
        !qhit (H (u - 1) (v - 1)) (H u (v - 1)) (H (u - 1) v) (H u v) := by
      have := h2 (u - 1) (v - 1)
      rwa [show u - 1 + (v - 1) + 1 = u + v - 1 by ring, show u - 1 - (v - 1) = u - v by ring,
        show u - 1 + 1 = u by ring, show v - 1 + 1 = v by ring] at this
    have hd : qC 131 t (u + v) (u - v - 1) =
        !qhit (H (u - 1) v) (H u v) (H (u - 1) (v + 1)) (H u (v + 1)) := by
      have := h2 (u - 1) v
      rwa [show u - 1 + v + 1 = u + v by ring, show u - 1 - v = u - v - 1 by ring,
        show u - 1 + 1 = u by ring] at this
    have hu : qC 131 t (u + v) (u - v + 1) =
        !qhit (H u (v - 1)) (H (u + 1) (v - 1)) (H u v) (H (u + 1) v) := by
      have := h2 u (v - 1)
      rwa [show u + (v - 1) + 1 = u + v by ring, show u - (v - 1) = u - v + 1 by ring,
        show v - 1 + 1 = v by ring] at this
    rw [qC_succ, h1 u v, hl, h2 u v, hd, hu]
    exact qg_rule _ _ _ _ _ _ _ _ _
  · intro u v
    have hl : qC 131 t (u + v + 1 - 1) (u - v) = true := by
      have := h1 u v
      rwa [show u + v = u + v + 1 - 1 by ring] at this
    have hr : qC 131 t (u + v + 1 + 1) (u - v) = true := by
      have := h1 (u + 1) (v + 1)
      rwa [show u + 1 + (v + 1) = u + v + 1 + 1 by ring, show u + 1 - (v + 1) = u - v by ring] at this
    have hd : qC 131 t (u + v + 1) (u - v - 1) = true := by
      have := h1 u (v + 1)
      rwa [show u + (v + 1) = u + v + 1 by ring, show u - (v + 1) = u - v - 1 by ring] at this
    have hu : qC 131 t (u + v + 1) (u - v + 1) = true := by
      have := h1 (u + 1) v
      rwa [show u + 1 + v = u + v + 1 by ring, show u + 1 - v = u - v + 1 by ring] at this
    rw [qC_succ, hl, hr, hd, hu]
    cases qC 131 t (u + v + 1) (u - v) <;> decide

lemma invA0 : ∀ s : ℕ, (∀ u v : ℤ, qC 131 (2 * s) (u + v) (u - v) = qF s u v) ∧
    (∀ u v : ℤ, qC 131 (2 * s) (u + v + 1) (u - v) = false)
  | 0 => by
    constructor
    · intro u v
      show decide (u + v = 0 ∧ u - v = 0) = decide (u = 0 ∧ v = 0)
      refine decide_eq_decide.mpr ?_
      constructor <;> intro h <;> omega
    · intro u v
      show decide (u + v + 1 = 0 ∧ u - v = 0) = false
      exact decide_eq_false (by omega)
  | s + 1 => by
    have h := invA0 s
    have h' := stepEO (2 * s) (qF s) h.1 h.2
    exact stepOE (2 * s + 1) (qF s) h'.1 h'.2

/-! #### Boolean facts about the two-step rule -/

lemma qg_stay : ∀ nm0 np0 n0m n0p nmm nmp npm npp : Bool,
    qg true nm0 np0 n0m n0p nmm nmp npm npp = true := by decide

lemma qg_swapu : ∀ n00 nm0 np0 n0m n0p nmm nmp npm npp : Bool,
    qg n00 np0 nm0 n0m n0p npm npp nmm nmp = qg n00 nm0 np0 n0m n0p nmm nmp npm npp := by decide

lemma qg_swapv : ∀ n00 nm0 np0 n0m n0p nmm nmp npm npp : Bool,
    qg n00 nm0 np0 n0p n0m nmp nmm npp npm = qg n00 nm0 np0 n0m n0p nmm nmp npm npp := by decide

lemma qg_mirror_u : ∀ n00 np0 n0m n0p npm npp X Y : Bool,
    qg n00 true np0 n0m n0p X Y npm npp = qg n00 np0 np0 n0m n0p npm npp npm npp := by decide

lemma qg_mirror_v : ∀ n00 nm0 np0 n0p nmp npp X Y : Bool,
    qg n00 nm0 np0 true n0p X nmp Y npp = qg n00 nm0 np0 n0p n0p nmp nmp npp npp := by decide

/-! #### General facts about `qG2` and `qF` -/

lemma qG2_symu (H : ℤ → ℤ → Bool) (hs : ∀ a b : ℤ, H (-a) b = H a b) (u v : ℤ) :
    qG2 H (-u) v = qG2 H u v := by
  unfold qG2
  rw [show -u - 1 = -(u + 1) by ring, show -u + 1 = -(u - 1) by ring]
  simp only [hs]
  exact qg_swapu _ _ _ _ _ _ _ _ _

lemma qG2_symv (H : ℤ → ℤ → Bool) (hs : ∀ a b : ℤ, H a (-b) = H a b) (u v : ℤ) :
    qG2 H u (-v) = qG2 H u v := by
  unfold qG2
  rw [show -v - 1 = -(v + 1) by ring, show -v + 1 = -(v - 1) by ring]
  simp only [hs]
  exact qg_swapv _ _ _ _ _ _ _ _ _

lemma qF_symu : ∀ (s : ℕ) (a b : ℤ), qF s (-a) b = qF s a b
  | 0, a, b => by
    show decide (-a = 0 ∧ b = 0) = decide (a = 0 ∧ b = 0)
    refine decide_eq_decide.mpr ?_
    constructor <;> intro h <;> omega
  | s + 1, a, b => qG2_symu (qF s) (qF_symu s) a b

lemma qF_symv : ∀ (s : ℕ) (a b : ℤ), qF s a (-b) = qF s a b
  | 0, a, b => by
    show decide (a = 0 ∧ -b = 0) = decide (a = 0 ∧ b = 0)
    refine decide_eq_decide.mpr ?_
    constructor <;> intro h <;> omega
  | s + 1, a, b => qG2_symv (qF s) (qF_symv s) a b

lemma qF_supp : ∀ (s : ℕ) (a b : ℤ), (a < -(s : ℤ) ∨ (s : ℤ) < a ∨ b < -(s : ℤ) ∨ (s : ℤ) < b) →
    qF s a b = false
  | 0, a, b, h => decide_eq_false (by omega)
  | s + 1, a, b, h => by
    show qG2 (qF s) a b = false
    unfold qG2
    rw [qF_supp s a b (by omega), qF_supp s (a - 1) b (by omega), qF_supp s (a + 1) b (by omega),
      qF_supp s a (b - 1) (by omega), qF_supp s a (b + 1) (by omega),
      qF_supp s (a - 1) (b - 1) (by omega), qF_supp s (a - 1) (b + 1) (by omega),
      qF_supp s (a + 1) (b - 1) (by omega), qF_supp s (a + 1) (b + 1) (by omega)]
    rfl

lemma qF_org : ∀ s : ℕ, qF s 0 0 = true
  | 0 => rfl
  | s + 1 => by
    show qG2 (qF s) 0 0 = true
    unfold qG2
    rw [qF_org s]
    exact qg_stay _ _ _ _ _ _ _ _

/-! #### Square plus four corner copies -/

def qsq (L u v : ℤ) : Bool := decide (-L < u ∧ u < L ∧ -L < v ∧ v < L)

def qasm (L : ℤ) (H : ℤ → ℤ → Bool) (u v : ℤ) : Bool := qsq L u v || H (|u| - L) (|v| - L)

lemma qasm_symu (L : ℤ) (H : ℤ → ℤ → Bool) (a b : ℤ) : qasm L H (-a) b = qasm L H a b := by
  unfold qasm qsq
  rw [abs_neg]
  congr 1
  refine decide_eq_decide.mpr ?_
  constructor <;> intro h <;> omega

lemma qasm_symv (L : ℤ) (H : ℤ → ℤ → Bool) (a b : ℤ) : qasm L H a (-b) = qasm L H a b := by
  unfold qasm qsq
  rw [abs_neg]
  congr 1
  refine decide_eq_decide.mpr ?_
  constructor <;> intro h <;> omega

lemma qasm_in (L : ℤ) (H : ℤ → ℤ → Bool) (a b : ℤ) (h : -L < a ∧ a < L ∧ -L < b ∧ b < L) :
    qasm L H a b = true := by
  unfold qasm qsq
  rw [decide_eq_true h]
  rfl

lemma qasm_out (L : ℤ) (H : ℤ → ℤ → Bool) (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : L ≤ a ∨ L ≤ b) :
    qasm L H a b = H (a - L) (b - L) := by
  unfold qasm qsq
  rw [abs_of_nonneg ha, abs_of_nonneg hb, decide_eq_false (by omega)]
  rfl

/-- Outside the square, in the open quadrant, the assembled configuration evolves like the copy. -/
lemma qasm_Q (L : ℤ) (H : ℤ → ℤ → Bool) (hL : 1 ≤ L) (hsu : ∀ a b : ℤ, H (-a) b = H a b)
    (hsv : ∀ a b : ℤ, H a (-b) = H a b) (h0 : H 0 0 = true) (u v : ℤ) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (h : L ≤ u ∨ L ≤ v) : qG2 (qasm L H) u v = qG2 H (u - L) (v - L) := by
  rcases (by omega : (L + 1 ≤ u ∨ L + 1 ≤ v) ∨ (u = L ∧ v = L) ∨ (u = L ∧ v < L) ∨ (u < L ∧ v = L))
    with h1 | ⟨hu1, hv1⟩ | ⟨hu1, h1⟩ | ⟨h1, hv1⟩
  · unfold qG2
    rw [qasm_out L H u v (by omega) (by omega) (by omega),
      qasm_out L H (u - 1) v (by omega) (by omega) (by omega),
      qasm_out L H (u + 1) v (by omega) (by omega) (by omega),
      qasm_out L H u (v - 1) (by omega) (by omega) (by omega),
      qasm_out L H u (v + 1) (by omega) (by omega) (by omega),
      qasm_out L H (u - 1) (v - 1) (by omega) (by omega) (by omega),
      qasm_out L H (u - 1) (v + 1) (by omega) (by omega) (by omega),
      qasm_out L H (u + 1) (v - 1) (by omega) (by omega) (by omega),
      qasm_out L H (u + 1) (v + 1) (by omega) (by omega) (by omega),
      show u - 1 - L = u - L - 1 by ring, show u + 1 - L = u - L + 1 by ring,
      show v - 1 - L = v - L - 1 by ring, show v + 1 - L = v - L + 1 by ring]
  · rw [hu1, hv1]
    have e1 : qasm L H L L = true := by
      rw [qasm_out L H L L (by omega) (by omega) (by omega), sub_self, h0]
    have e2 : H (L - L) (L - L) = true := by rw [sub_self, h0]
    unfold qG2
    rw [e1, e2, qg_stay, qg_stay]
  · rw [hu1]
    unfold qG2
    rw [qasm_out L H L v (by omega) (by omega) (by omega),
      qasm_in L H (L - 1) v (by omega),
      qasm_out L H (L + 1) v (by omega) (by omega) (by omega),
      qasm_out L H L (v - 1) (by omega) (by omega) (by omega),
      qasm_out L H L (v + 1) (by omega) (by omega) (by omega),
      qasm_out L H (L + 1) (v - 1) (by omega) (by omega) (by omega),
      qasm_out L H (L + 1) (v + 1) (by omega) (by omega) (by omega),
      qg_mirror_u, sub_self,
      show L + 1 - L = (1 : ℤ) by ring, show (0 : ℤ) - 1 = -1 by ring, show (0 : ℤ) + 1 = 1 by ring,
      show v - 1 - L = v - L - 1 by ring, show v + 1 - L = v - L + 1 by ring]
    simp only [hsu]
  · rw [hv1]
    unfold qG2
    rw [qasm_out L H u L (by omega) (by omega) (by omega),
      qasm_out L H (u - 1) L (by omega) (by omega) (by omega),
      qasm_out L H (u + 1) L (by omega) (by omega) (by omega),
      qasm_in L H u (L - 1) (by omega),
      qasm_out L H u (L + 1) (by omega) (by omega) (by omega),
      qasm_out L H (u - 1) (L + 1) (by omega) (by omega) (by omega),
      qasm_out L H (u + 1) (L + 1) (by omega) (by omega) (by omega),
      qg_mirror_v, sub_self,
      show L + 1 - L = (1 : ℤ) by ring, show (0 : ℤ) - 1 = -1 by ring, show (0 : ℤ) + 1 = 1 by ring,
      show u - 1 - L = u - L - 1 by ring, show u + 1 - L = u - L + 1 by ring]
    simp only [hsv]

lemma qsym_red (f g : ℤ → ℤ → Bool) (fu : ∀ a b : ℤ, f (-a) b = f a b)
    (fv : ∀ a b : ℤ, f a (-b) = f a b) (gu : ∀ a b : ℤ, g (-a) b = g a b)
    (gv : ∀ a b : ℤ, g a (-b) = g a b) (h : ∀ u v : ℤ, 0 ≤ u → 0 ≤ v → f u v = g u v) (u v : ℤ) :
    f u v = g u v := by
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · exact h u v hu hv
  · rw [← fv u v, ← gv u v]
    exact h u (-v) hu (by omega)
  · rw [← fu u v, ← gu u v]
    exact h (-u) v (by omega) hv
  · rw [← fu u v, ← gu u v, ← fv (-u) v, ← gv (-u) v]
    exact h (-u) (-v) (by omega) (by omega)

lemma qG2_far (H : ℤ → ℤ → Bool) (s : ℤ)
    (hsupp : ∀ a b : ℤ, (a < -s ∨ s < a ∨ b < -s ∨ s < b) → H a b = false) (a b : ℤ)
    (h : a < -s - 1 ∨ s + 1 < a ∨ b < -s - 1 ∨ s + 1 < b) : qG2 H a b = false := by
  unfold qG2
  rw [hsupp a b (by omega), hsupp (a - 1) b (by omega), hsupp (a + 1) b (by omega),
    hsupp a (b - 1) (by omega), hsupp a (b + 1) (by omega),
    hsupp (a - 1) (b - 1) (by omega), hsupp (a - 1) (b + 1) (by omega),
    hsupp (a + 1) (b - 1) (by omega), hsupp (a + 1) (b + 1) (by omega)]
  rfl

lemma qasm_ax (L : ℤ) (H : ℤ → ℤ → Bool) (s : ℤ)
    (hsupp : ∀ a b : ℤ, (a < -s ∨ s < a ∨ b < -s ∨ s < b) → H a b = false) (a b : ℤ)
    (ha : 0 ≤ a) (ha' : a - L < -s) : qasm L H a b = qsq L a b := by
  unfold qasm
  rw [abs_of_nonneg ha, hsupp _ _ (Or.inl ha'), Bool.or_false]

lemma qasm_ay (L : ℤ) (H : ℤ → ℤ → Bool) (s : ℤ)
    (hsupp : ∀ a b : ℤ, (a < -s ∨ s < a ∨ b < -s ∨ s < b) → H a b = false) (a b : ℤ)
    (hb : 0 ≤ b) (hb' : b - L < -s) : qasm L H a b = qsq L a b := by
  unfold qasm
  rw [abs_of_nonneg hb, hsupp _ _ (Or.inr (Or.inr (Or.inl hb'))), Bool.or_false]

/-- Copy phase: the square plus four copies evolves into the square plus the four evolved copies. -/
lemma qasm_U (L : ℤ) (H : ℤ → ℤ → Bool) (s : ℤ) (hs : 0 ≤ s) (hsL : s + 2 ≤ L)
    (hsu : ∀ a b : ℤ, H (-a) b = H a b) (hsv : ∀ a b : ℤ, H a (-b) = H a b) (h0 : H 0 0 = true)
    (hsupp : ∀ a b : ℤ, (a < -s ∨ s < a ∨ b < -s ∨ s < b) → H a b = false) (u v : ℤ) :
    qG2 (qasm L H) u v = qasm L (qG2 H) u v := by
  refine qsym_red (qG2 (qasm L H)) (qasm L (qG2 H)) (qG2_symu _ (qasm_symu L H))
    (qG2_symv _ (qasm_symv L H)) (qasm_symu L _) (qasm_symv L _) ?_ u v
  intro u v hu hv
  rcases (by omega : (u < L ∧ v < L) ∨ ((L ≤ u ∨ L ≤ v) ∧ 1 ≤ u ∧ 1 ≤ v) ∨ (u = 0 ∧ L ≤ v) ∨
    (v = 0 ∧ L ≤ u)) with h | ⟨h, hu1, hv1⟩ | ⟨hu0, h⟩ | ⟨hv0, h⟩
  · rw [qasm_in L _ u v (by omega)]
    unfold qG2
    rw [qasm_in L H u v (by omega), qg_stay]
  · rw [qasm_Q L H (by omega) hsu hsv h0 u v hu1 hv1 h, qasm_out L _ u v hu hv h]
  · rw [hu0]
    have hr : qasm L (qG2 H) 0 v = false := by
      unfold qasm qsq
      rw [abs_zero, qG2_far H s hsupp (0 - L) _ (Or.inl (by omega)), decide_eq_false (by omega)]
      rfl
    rw [hr]
    unfold qG2
    rw [show (0 : ℤ) - 1 = -1 by norm_num, show (0 : ℤ) + 1 = 1 by norm_num,
      qasm_symu L H 1 v, qasm_symu L H 1 (v - 1), qasm_symu L H 1 (v + 1),
      qasm_ax L H s hsupp 0 v (by omega) (by omega),
      qasm_ax L H s hsupp 0 (v - 1) (by omega) (by omega),
      qasm_ax L H s hsupp 0 (v + 1) (by omega) (by omega),
      qasm_ax L H s hsupp 1 v (by omega) (by omega),
      qasm_ax L H s hsupp 1 (v - 1) (by omega) (by omega),
      qasm_ax L H s hsupp 1 (v + 1) (by omega) (by omega)]
    unfold qsq
    rw [decide_eq_false (show ¬ (-L < (0 : ℤ) ∧ (0 : ℤ) < L ∧ -L < v ∧ v < L) by omega),
      decide_eq_false (show ¬ (-L < (0 : ℤ) ∧ (0 : ℤ) < L ∧ -L < v + 1 ∧ v + 1 < L) by omega),
      decide_eq_false (show ¬ (-L < (1 : ℤ) ∧ (1 : ℤ) < L ∧ -L < v ∧ v < L) by omega),
      decide_eq_false (show ¬ (-L < (1 : ℤ) ∧ (1 : ℤ) < L ∧ -L < v + 1 ∧ v + 1 < L) by omega)]
    rcases (by omega : v = L ∨ L + 1 ≤ v) with h1 | h1
    · rw [decide_eq_true (show (-L < (0 : ℤ) ∧ (0 : ℤ) < L ∧ -L < v - 1 ∧ v - 1 < L) by omega),
        decide_eq_true (show (-L < (1 : ℤ) ∧ (1 : ℤ) < L ∧ -L < v - 1 ∧ v - 1 < L) by omega)]
      rfl
    · rw [decide_eq_false (show ¬ (-L < (0 : ℤ) ∧ (0 : ℤ) < L ∧ -L < v - 1 ∧ v - 1 < L) by omega),
        decide_eq_false (show ¬ (-L < (1 : ℤ) ∧ (1 : ℤ) < L ∧ -L < v - 1 ∧ v - 1 < L) by omega)]
      rfl
  · rw [hv0]
    have hr : qasm L (qG2 H) u 0 = false := by
      unfold qasm qsq
      rw [abs_zero, qG2_far H s hsupp _ (0 - L) (Or.inr (Or.inr (Or.inl (by omega)))),
        decide_eq_false (by omega)]
      rfl
    rw [hr]
    unfold qG2
    rw [show (0 : ℤ) - 1 = -1 by norm_num, show (0 : ℤ) + 1 = 1 by norm_num,
      qasm_symv L H u 1, qasm_symv L H (u - 1) 1, qasm_symv L H (u + 1) 1,
      qasm_ay L H s hsupp u 0 (by omega) (by omega),
      qasm_ay L H s hsupp (u - 1) 0 (by omega) (by omega),
      qasm_ay L H s hsupp (u + 1) 0 (by omega) (by omega),
      qasm_ay L H s hsupp u 1 (by omega) (by omega),
      qasm_ay L H s hsupp (u - 1) 1 (by omega) (by omega),
      qasm_ay L H s hsupp (u + 1) 1 (by omega) (by omega)]
    unfold qsq
    rw [decide_eq_false (show ¬ (-L < u ∧ u < L ∧ -L < (0 : ℤ) ∧ (0 : ℤ) < L) by omega),
      decide_eq_false (show ¬ (-L < u + 1 ∧ u + 1 < L ∧ -L < (0 : ℤ) ∧ (0 : ℤ) < L) by omega),
      decide_eq_false (show ¬ (-L < u ∧ u < L ∧ -L < (1 : ℤ) ∧ (1 : ℤ) < L) by omega),
      decide_eq_false (show ¬ (-L < u + 1 ∧ u + 1 < L ∧ -L < (1 : ℤ) ∧ (1 : ℤ) < L) by omega)]
    rcases (by omega : u = L ∨ L + 1 ≤ u) with h1 | h1
    · rw [decide_eq_true (show (-L < u - 1 ∧ u - 1 < L ∧ -L < (0 : ℤ) ∧ (0 : ℤ) < L) by omega),
        decide_eq_true (show (-L < u - 1 ∧ u - 1 < L ∧ -L < (1 : ℤ) ∧ (1 : ℤ) < L) by omega)]
      rfl
    · rw [decide_eq_false (show ¬ (-L < u - 1 ∧ u - 1 < L ∧ -L < (0 : ℤ) ∧ (0 : ℤ) < L) by omega),
        decide_eq_false (show ¬ (-L < u - 1 ∧ u - 1 < L ∧ -L < (1 : ℤ) ∧ (1 : ℤ) < L) by omega)]
      rfl

lemma qg_o1 : ∀ X Y : Bool, qg false true false false false X Y false false = false := by decide

lemma qg_o2 : ∀ X Y : Bool, qg false false false true false X false Y false = false := by decide

lemma qg_symhit : ∀ n00 a n0m n0p c d : Bool, (n00 || a || n0p || d) = true →
    (n00 || a || n0m || c) = true → qg n00 a a n0m n0p c d c d = true := by decide

lemma qg_symhit_v : ∀ n00 nm0 np0 b c d : Bool, (n00 || np0 || b || d) = true →
    (n00 || nm0 || b || c) = true → qg n00 nm0 np0 b b c c d d = true := by decide

/-- Outside its square the last configuration of a level only produces the four corner points. -/
lemma qout (L : ℤ) (H : ℤ → ℤ → Bool) (hpar : L = 1 ∨ L % 2 = 0)
    (hsupp : ∀ a b : ℤ, (a < -(L - 1) ∨ L - 1 < a ∨ b < -(L - 1) ∨ L - 1 < b) → H a b = false)
    (hcol : ∀ b : ℤ, -L < b → b < L → H (L - 1) b = decide (b % 2 = 1 ∨ L = 1))
    (hrow : ∀ a : ℤ, -L < a → a < L → H a (L - 1) = decide (a % 2 = 1 ∨ L = 1))
    (a b : ℤ) (ha : -L < a) (hb : -L < b) (h : L ≤ a ∨ L ≤ b) :
    qG2 H a b = decide (a = L ∧ b = L) := by
  rcases (by omega : (L + 1 ≤ a ∨ L + 1 ≤ b) ∨ (a = L ∧ b = L) ∨ (a = L ∧ b < L) ∨ (a < L ∧ b = L))
    with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [qG2_far H (L - 1) hsupp a b (by omega), decide_eq_false (by omega)]
  · rw [h1, h2, decide_eq_true ⟨rfl, rfl⟩]
    unfold qG2
    rw [hsupp L L (by omega), hsupp (L - 1) L (by omega), hsupp (L + 1) L (by omega),
      hsupp L (L - 1) (by omega), hsupp L (L + 1) (by omega),
      hcol (L - 1) (by omega) (by omega), hsupp (L - 1) (L + 1) (by omega),
      hsupp (L + 1) (L - 1) (by omega), hsupp (L + 1) (L + 1) (by omega),
      decide_eq_true (show ((L - 1) % 2 = 1 ∨ L = 1) by omega)]
    rfl
  · rw [h1, decide_eq_false (show ¬ (L = L ∧ b = L) by omega)]
    unfold qG2
    rw [hsupp L b (by omega), hsupp (L + 1) b (by omega), hsupp L (b - 1) (by omega),
      hsupp L (b + 1) (by omega), hsupp (L + 1) (b - 1) (by omega),
      hsupp (L + 1) (b + 1) (by omega), hcol b (by omega) (by omega)]
    rcases (by omega : (b % 2 = 1 ∨ L = 1) ∨ (b % 2 = 0 ∧ L % 2 = 0 ∧ L ≠ 1)) with hh | hh
    · rw [decide_eq_true hh]
      exact qg_o1 _ _
    · rw [decide_eq_false (by omega), hcol (b - 1) (by omega) (by omega),
        hcol (b + 1) (by omega) (by omega),
        decide_eq_true (show ((b - 1) % 2 = 1 ∨ L = 1) by omega),
        decide_eq_true (show ((b + 1) % 2 = 1 ∨ L = 1) by omega)]
      rfl
  · rw [h2, decide_eq_false (show ¬ (a = L ∧ L = L) by omega)]
    unfold qG2
    rw [hsupp a L (by omega), hsupp (a - 1) L (by omega), hsupp (a + 1) L (by omega),
      hsupp a (L + 1) (by omega), hsupp (a - 1) (L + 1) (by omega),
      hsupp (a + 1) (L + 1) (by omega), hrow a (by omega) (by omega)]
    rcases (by omega : (a % 2 = 1 ∨ L = 1) ∨ (a % 2 = 0 ∧ L % 2 = 0 ∧ L ≠ 1)) with hh | hh
    · rw [decide_eq_true hh]
      exact qg_o2 _ _
    · rw [decide_eq_false (by omega), hrow (a - 1) (by omega) (by omega),
        hrow (a + 1) (by omega) (by omega),
        decide_eq_true (show ((a - 1) % 2 = 1 ∨ L = 1) by omega),
        decide_eq_true (show ((a + 1) % 2 = 1 ∨ L = 1) by omega)]
      rfl

/-- Last step of a level: the square plus four copies of the last configuration fills the big
square and produces four new corner points. -/
lemma qasm_A (L : ℤ) (H : ℤ → ℤ → Bool) (hL1 : 1 ≤ L) (hpar : L = 1 ∨ L % 2 = 0)
    (hsu : ∀ a b : ℤ, H (-a) b = H a b) (hsv : ∀ a b : ℤ, H a (-b) = H a b) (h0 : H 0 0 = true)
    (hsupp : ∀ a b : ℤ, (a < -(L - 1) ∨ L - 1 < a ∨ b < -(L - 1) ∨ L - 1 < b) → H a b = false)
    (hG : ∀ a b : ℤ, -L < a → a < L → -L < b → b < L → qG2 H a b = true)
    (hcol : ∀ b : ℤ, -L < b → b < L → H (L - 1) b = decide (b % 2 = 1 ∨ L = 1))
    (hrow : ∀ a : ℤ, -L < a → a < L → H a (L - 1) = decide (a % 2 = 1 ∨ L = 1))
    (u v : ℤ) : qG2 (qasm L H) u v = qasm (2 * L) (qF 0) u v := by
  refine qsym_red (qG2 (qasm L H)) (qasm (2 * L) (qF 0)) (qG2_symu _ (qasm_symu L H))
    (qG2_symv _ (qasm_symv L H)) (qasm_symu _ _) (qasm_symv _ _) ?_ u v
  intro u v hu hv
  rcases (by omega : (u < L ∧ v < L) ∨ ((L ≤ u ∨ L ≤ v) ∧ 1 ≤ u ∧ 1 ≤ v) ∨ (u = 0 ∧ L ≤ v) ∨
    (v = 0 ∧ L ≤ u)) with h | ⟨h, hu1, hv1⟩ | ⟨hu0, h⟩ | ⟨hv0, h⟩
  · rw [qasm_in (2 * L) _ u v (by omega)]
    unfold qG2
    rw [qasm_in L H u v (by omega), qg_stay]
  · rw [qasm_Q L H hL1 hsu hsv h0 u v hu1 hv1 h]
    rcases (by omega : (u < 2 * L ∧ v < 2 * L) ∨ (2 * L ≤ u ∨ 2 * L ≤ v)) with h2 | h2
    · rw [hG _ _ (by omega) (by omega) (by omega) (by omega), qasm_in (2 * L) _ u v (by omega)]
    · rw [qout L H hpar hsupp hcol hrow (u - L) (v - L) (by omega) (by omega) (by omega),
        qasm_out (2 * L) _ u v hu hv h2]
      show decide _ = decide (u - 2 * L = 0 ∧ v - 2 * L = 0)
      exact decide_eq_decide.mpr (by constructor <;> intro h3 <;> omega)
  · rw [hu0]
    have q1 : ∀ b' : ℤ, 0 ≤ b' → qasm L H 1 b' = (qsq L 1 b' || H (L - 1) (b' - L)) := by
      intro b' hb'
      unfold qasm
      rw [abs_of_nonneg (show (0 : ℤ) ≤ 1 by norm_num), abs_of_nonneg hb',
        show (1 : ℤ) - L = -(L - 1) by ring, hsu]
    unfold qG2
    rw [show (0 : ℤ) - 1 = -1 by norm_num, show (0 : ℤ) + 1 = 1 by norm_num,
      qasm_symu L H 1 v, qasm_symu L H 1 (v - 1), qasm_symu L H 1 (v + 1),
      qasm_ax L H (L - 1) hsupp 0 v (by omega) (by omega),
      qasm_ax L H (L - 1) hsupp 0 (v - 1) (by omega) (by omega),
      qasm_ax L H (L - 1) hsupp 0 (v + 1) (by omega) (by omega),
      q1 v (by omega), q1 (v - 1) (by omega), q1 (v + 1) (by omega)]
    rcases (by omega : 2 * L ≤ v ∨ v < 2 * L) with h2 | h2
    · have hr : qasm (2 * L) (qF 0) 0 v = false := by
        unfold qasm qsq
        rw [decide_eq_false (by omega), abs_zero]
        show (false || decide (0 - 2 * L = 0 ∧ _)) = false
        rw [decide_eq_false (by omega)]
        rfl
      rw [hr]
      unfold qsq
      rw [decide_eq_false (show ¬ (-L < (0 : ℤ) ∧ (0 : ℤ) < L ∧ -L < v ∧ v < L) by omega),
        decide_eq_false (show ¬ (-L < (0 : ℤ) ∧ (0 : ℤ) < L ∧ -L < v + 1 ∧ v + 1 < L) by omega),
        decide_eq_false (show ¬ (-L < (0 : ℤ) ∧ (0 : ℤ) < L ∧ -L < v - 1 ∧ v - 1 < L) by omega),
        decide_eq_false (show ¬ (-L < (1 : ℤ) ∧ (1 : ℤ) < L ∧ -L < v ∧ v < L) by omega),
        decide_eq_false (show ¬ (-L < (1 : ℤ) ∧ (1 : ℤ) < L ∧ -L < v + 1 ∧ v + 1 < L) by omega),
        decide_eq_false (show ¬ (-L < (1 : ℤ) ∧ (1 : ℤ) < L ∧ -L < v - 1 ∧ v - 1 < L) by omega),
        hsupp (L - 1) (v - L) (by omega), hsupp (L - 1) (v + 1 - L) (by omega)]
      rcases (by omega : v = 2 * L ∨ 2 * L + 1 ≤ v) with h3 | h3
      · rw [hcol (v - 1 - L) (by omega) (by omega),
          decide_eq_true (show ((v - 1 - L) % 2 = 1 ∨ L = 1) by omega)]
        rfl
      · rw [hsupp (L - 1) (v - 1 - L) (by omega)]
        rfl
    · rw [qasm_in (2 * L) _ 0 v (by omega)]
      apply qg_symhit
      · rcases (by omega : ((v - L) % 2 = 1 ∨ L = 1) ∨ ((v - L) % 2 = 0 ∧ L % 2 = 0 ∧ L ≠ 1))
          with hh | hh
        · rw [hcol (v - L) (by omega) (by omega), decide_eq_true hh]
          simp
        · rw [hcol (v + 1 - L) (by omega) (by omega),
            decide_eq_true (show ((v + 1 - L) % 2 = 1 ∨ L = 1) by omega)]
          simp
      · rcases (by omega : ((v - L) % 2 = 1 ∨ L = 1) ∨ ((v - L) % 2 = 0 ∧ L % 2 = 0 ∧ L ≠ 1))
          with hh | hh
        · rw [hcol (v - L) (by omega) (by omega), decide_eq_true hh]
          simp
        · rcases (by omega : v = L ∨ L + 1 ≤ v) with h4 | h4
          · unfold qsq
            rw [decide_eq_true (show (-L < (0 : ℤ) ∧ (0 : ℤ) < L ∧ -L < v - 1 ∧ v - 1 < L) by omega)]
            simp
          · rw [hcol (v - 1 - L) (by omega) (by omega),
              decide_eq_true (show ((v - 1 - L) % 2 = 1 ∨ L = 1) by omega)]
            simp
  · rw [hv0]
    have q1 : ∀ a' : ℤ, 0 ≤ a' → qasm L H a' 1 = (qsq L a' 1 || H (a' - L) (L - 1)) := by
      intro a' ha'
      unfold qasm
      rw [abs_of_nonneg (show (0 : ℤ) ≤ 1 by norm_num), abs_of_nonneg ha',
        show (1 : ℤ) - L = -(L - 1) by ring, hsv]
    unfold qG2
    rw [show (0 : ℤ) - 1 = -1 by norm_num, show (0 : ℤ) + 1 = 1 by norm_num,
      qasm_symv L H u 1, qasm_symv L H (u - 1) 1, qasm_symv L H (u + 1) 1,
      qasm_ay L H (L - 1) hsupp u 0 (by omega) (by omega),
      qasm_ay L H (L - 1) hsupp (u - 1) 0 (by omega) (by omega),
      qasm_ay L H (L - 1) hsupp (u + 1) 0 (by omega) (by omega),
      q1 u (by omega), q1 (u - 1) (by omega), q1 (u + 1) (by omega)]
    rcases (by omega : 2 * L ≤ u ∨ u < 2 * L) with h2 | h2
    · have hr : qasm (2 * L) (qF 0) u 0 = false := by
        unfold qasm qsq
        rw [decide_eq_false (by omega), abs_zero]
        show (false || decide (_ ∧ 0 - 2 * L = 0)) = false
        rw [decide_eq_false (by omega)]
        rfl
      rw [hr]
      unfold qsq
      rw [decide_eq_false (show ¬ (-L < u ∧ u < L ∧ -L < (0 : ℤ) ∧ (0 : ℤ) < L) by omega),
        decide_eq_false (show ¬ (-L < u + 1 ∧ u + 1 < L ∧ -L < (0 : ℤ) ∧ (0 : ℤ) < L) by omega),
        decide_eq_false (show ¬ (-L < u - 1 ∧ u - 1 < L ∧ -L < (0 : ℤ) ∧ (0 : ℤ) < L) by omega),
        decide_eq_false (show ¬ (-L < u ∧ u < L ∧ -L < (1 : ℤ) ∧ (1 : ℤ) < L) by omega),
        decide_eq_false (show ¬ (-L < u + 1 ∧ u + 1 < L ∧ -L < (1 : ℤ) ∧ (1 : ℤ) < L) by omega),
        decide_eq_false (show ¬ (-L < u - 1 ∧ u - 1 < L ∧ -L < (1 : ℤ) ∧ (1 : ℤ) < L) by omega),
        hsupp (u - L) (L - 1) (by omega), hsupp (u + 1 - L) (L - 1) (by omega)]
      rcases (by omega : u = 2 * L ∨ 2 * L + 1 ≤ u) with h3 | h3
      · rw [hrow (u - 1 - L) (by omega) (by omega),
          decide_eq_true (show ((u - 1 - L) % 2 = 1 ∨ L = 1) by omega)]
        rfl
      · rw [hsupp (u - 1 - L) (L - 1) (by omega)]
        rfl
    · rw [qasm_in (2 * L) _ u 0 (by omega)]
      apply qg_symhit_v
      · rcases (by omega : ((u - L) % 2 = 1 ∨ L = 1) ∨ ((u - L) % 2 = 0 ∧ L % 2 = 0 ∧ L ≠ 1))
          with hh | hh
        · rw [hrow (u - L) (by omega) (by omega), decide_eq_true hh]
          simp
        · rw [hrow (u + 1 - L) (by omega) (by omega),
            decide_eq_true (show ((u + 1 - L) % 2 = 1 ∨ L = 1) by omega)]
          simp
      · rcases (by omega : ((u - L) % 2 = 1 ∨ L = 1) ∨ ((u - L) % 2 = 0 ∧ L % 2 = 0 ∧ L ≠ 1))
          with hh | hh
        · rw [hrow (u - L) (by omega) (by omega), decide_eq_true hh]
          simp
        · rcases (by omega : u = L ∨ L + 1 ≤ u) with h4 | h4
          · unfold qsq
            rw [decide_eq_true (show (-L < u - 1 ∧ u - 1 < L ∧ -L < (0 : ℤ) ∧ (0 : ℤ) < L) by omega)]
            simp
          · rw [hrow (u - 1 - L) (by omega) (by omega),
              decide_eq_true (show ((u - 1 - L) % 2 = 1 ∨ L = 1) by omega)]
            simp

lemma qasm_col (L : ℤ) (H : ℤ → ℤ → Bool) (hL1 : 1 ≤ L) (hpar : L = 1 ∨ L % 2 = 0)
    (hsupp : ∀ a b : ℤ, (a < -(L - 1) ∨ L - 1 < a ∨ b < -(L - 1) ∨ L - 1 < b) → H a b = false)
    (hcol : ∀ b : ℤ, -L < b → b < L → H (L - 1) b = decide (b % 2 = 1 ∨ L = 1))
    (b : ℤ) (hb1 : -(2 * L) < b) (hb2 : b < 2 * L) :
    qasm L H (2 * L - 1) b = decide (b % 2 = 1 ∨ 2 * L = 1) := by
  unfold qasm qsq
  rw [decide_eq_false (by omega), abs_of_nonneg (show (0 : ℤ) ≤ 2 * L - 1 by omega),
    show 2 * L - 1 - L = L - 1 by ring, Bool.false_or]
  rcases abs_cases b with ⟨hb, hb0⟩ | ⟨hb, hb0⟩ <;> rw [hb]
  · by_cases hz : b = 0
    · rw [hsupp _ _ (by omega)]
      exact (decide_eq_false (by omega)).symm
    · rw [hcol (b - L) (by omega) (by omega)]
      exact decide_eq_decide.mpr (by constructor <;> intro h <;> omega)
  · rw [hcol (-b - L) (by omega) (by omega)]
    exact decide_eq_decide.mpr (by constructor <;> intro h <;> omega)

lemma qasm_row (L : ℤ) (H : ℤ → ℤ → Bool) (hL1 : 1 ≤ L) (hpar : L = 1 ∨ L % 2 = 0)
    (hsupp : ∀ a b : ℤ, (a < -(L - 1) ∨ L - 1 < a ∨ b < -(L - 1) ∨ L - 1 < b) → H a b = false)
    (hrow : ∀ a : ℤ, -L < a → a < L → H a (L - 1) = decide (a % 2 = 1 ∨ L = 1))
    (a : ℤ) (ha1 : -(2 * L) < a) (ha2 : a < 2 * L) :
    qasm L H a (2 * L - 1) = decide (a % 2 = 1 ∨ 2 * L = 1) := by
  unfold qasm qsq
  rw [decide_eq_false (by omega), abs_of_nonneg (show (0 : ℤ) ≤ 2 * L - 1 by omega),
    show 2 * L - 1 - L = L - 1 by ring, Bool.false_or]
  rcases abs_cases a with ⟨hb, hb0⟩ | ⟨hb, hb0⟩ <;> rw [hb]
  · by_cases hz : a = 0
    · rw [hsupp _ _ (by omega)]
      exact (decide_eq_false (by omega)).symm
    · rw [hrow (a - L) (by omega) (by omega)]
      exact decide_eq_decide.mpr (by constructor <;> intro h <;> omega)
  · rw [hrow (-a - L) (by omega) (by omega)]
    exact decide_eq_decide.mpr (by constructor <;> intro h <;> omega)

/-- The copy phase of a level. -/
lemma qchain (L : ℕ) (hLv : ∀ u v : ℤ, qF L u v = qasm (L : ℤ) (qF 0) u v) :
    ∀ i : ℕ, i < L → ∀ u v : ℤ, qF (L + i) u v = qasm (L : ℤ) (qF i) u v
  | 0, _, u, v => hLv u v
  | i + 1, hi, u, v => by
    have ih := qchain L hLv i (by omega)
    have e : qF (L + i) = qasm (L : ℤ) (qF i) := funext fun a => funext fun b => ih a b
    show qG2 (qF (L + i)) u v = _
    rw [e]
    exact qasm_U (L : ℤ) (qF i) (i : ℤ) (by omega) (by omega) (qF_symu i) (qF_symv i) (qF_org i)
      (qF_supp i) u v

lemma qF_one (u v : ℤ) : qF 1 u v = qasm 1 (qF 0) u v := by
  show qG2 (qF 0) u v = _
  rcases (by omega : (u < -2 ∨ 2 < u ∨ v < -2 ∨ 2 < v) ∨ (-2 ≤ u ∧ u ≤ 2 ∧ -2 ≤ v ∧ v ≤ 2))
    with h | ⟨h1, h2, h3, h4⟩
  · have hd : ¬ (|u| - 1 = 0 ∧ |v| - 1 = 0) := by
      rcases abs_cases u with hu | hu <;> rcases abs_cases v with hv | hv <;> omega
    rw [qG2_far (qF 0) 0 (fun a b hab => qF_supp 0 a b (by omega)) u v (by omega)]
    unfold qasm qsq
    rw [decide_eq_false (by omega), Bool.false_or]
    exact (decide_eq_false hd).symm
  · interval_cases u <;> interval_cases v <;> decide

/-- Level statement: the configuration at time `2 ^ k` and the boundary of the one before. -/
lemma qlevel : ∀ k : ℕ, (∀ u v : ℤ, qF (2 ^ k) u v = qasm ((2 ^ k : ℕ) : ℤ) (qF 0) u v) ∧
    (∀ b : ℤ, -((2 ^ k : ℕ) : ℤ) < b → b < ((2 ^ k : ℕ) : ℤ) →
      qF (2 ^ k - 1) (((2 ^ k : ℕ) : ℤ) - 1) b = decide (b % 2 = 1 ∨ ((2 ^ k : ℕ) : ℤ) = 1)) ∧
    (∀ a : ℤ, -((2 ^ k : ℕ) : ℤ) < a → a < ((2 ^ k : ℕ) : ℤ) →
      qF (2 ^ k - 1) a (((2 ^ k : ℕ) : ℤ) - 1) = decide (a % 2 = 1 ∨ ((2 ^ k : ℕ) : ℤ) = 1))
  | 0 => by
    refine ⟨fun u v => qF_one u v, ?_, ?_⟩
    · intro b hb1 hb2
      have hb : b = 0 := by
        simp only [pow_zero, Nat.cast_one] at hb1 hb2
        omega
      subst hb
      decide
    · intro a ha1 ha2
      have ha : a = 0 := by
        simp only [pow_zero, Nat.cast_one] at ha1 ha2
        omega
      subst ha
      decide
  | k + 1 => by
    obtain ⟨hLv, hcol, hrow⟩ := qlevel k
    have hL : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpar : ((2 ^ k : ℕ) : ℤ) = 1 ∨ ((2 ^ k : ℕ) : ℤ) % 2 = 0 := by
      rcases k with _ | j
      · left
        rfl
      · right
        rw [pow_succ]
        omega
    have e2 : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by
      rw [pow_succ]
      omega
    have e3 : 2 ^ (k + 1) - 1 = 2 ^ k + (2 ^ k - 1) := by
      rw [pow_succ]
      omega
    have e4 : 2 ^ (k + 1) = 2 ^ k + (2 ^ k - 1) + 1 := by
      rw [pow_succ]
      omega
    have hch := qchain (2 ^ k) hLv (2 ^ k - 1) (by omega)
    have hsupp : ∀ a b : ℤ, (a < -(((2 ^ k : ℕ) : ℤ) - 1) ∨ ((2 ^ k : ℕ) : ℤ) - 1 < a ∨
        b < -(((2 ^ k : ℕ) : ℤ) - 1) ∨ ((2 ^ k : ℕ) : ℤ) - 1 < b) → qF (2 ^ k - 1) a b = false :=
      fun a b hab => qF_supp (2 ^ k - 1) a b (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro u v
      have e : qF (2 ^ k + (2 ^ k - 1)) = qasm ((2 ^ k : ℕ) : ℤ) (qF (2 ^ k - 1)) :=
        funext fun a => funext fun b => hch a b
      rw [e2, e4]
      show qG2 (qF (2 ^ k + (2 ^ k - 1))) u v = _
      rw [e]
      refine qasm_A ((2 ^ k : ℕ) : ℤ) (qF (2 ^ k - 1)) (by omega) hpar (qF_symu _) (qF_symv _)
        (qF_org _) hsupp ?_ hcol hrow u v
      intro a b ha1 ha2 hb1 hb2
      have e5 : qG2 (qF (2 ^ k - 1)) a b = qF (2 ^ k - 1 + 1) a b := rfl
      rw [e5, Nat.sub_add_cancel hL, hLv a b]
      exact qasm_in _ _ a b ⟨ha1, ha2, hb1, hb2⟩
    · intro b hb1 hb2
      rw [e3, hch, e2]
      rw [e2] at hb1 hb2
      exact qasm_col _ _ (by omega) hpar hsupp hcol b hb1 hb2
    · intro a ha1 ha2
      rw [e3, hch, e2]
      rw [e2] at ha1 ha2
      exact qasm_row _ _ (by omega) hpar hsupp hrow a ha1 ha2

lemma qcorner (L u : ℤ) (h1 : -(2 * L) ≤ u) (h2 : u ≤ 2 * L - 1) : ∃ u' : ℤ, (-L ≤ u' ∧ u' ≤ L - 1) ∧
    ((|u| - L = u' ∧ |u + 1| - L = u' + 1) ∨ (|u| - L = u' + 1 ∧ |u + 1| - L = u')) := by
  rcases le_or_gt 0 u with h | h
  · refine ⟨u - L, by omega, Or.inl ⟨?_, ?_⟩⟩
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonneg (by omega)]
      ring
  · refine ⟨-u - 1 - L, by omega, Or.inr ⟨?_, ?_⟩⟩
    · rw [abs_of_neg h]
      ring
    · rw [abs_of_nonpos (by omega)]
      ring

lemma qFc_full : ∀ (k : ℕ) (u v : ℤ), qFc (2 ^ k - 1) u v =
    decide (-((2 ^ k : ℕ) : ℤ) ≤ u ∧ u ≤ ((2 ^ k : ℕ) : ℤ) - 1 ∧ -((2 ^ k : ℕ) : ℤ) ≤ v ∧
      v ≤ ((2 ^ k : ℕ) : ℤ) - 1)
  | 0, u, v => by
    show (decide (u = 0 ∧ v = 0) || decide (u + 1 = 0 ∧ v = 0) || decide (u = 0 ∧ v + 1 = 0) ||
      decide (u + 1 = 0 ∧ v + 1 = 0)) = _
    rw [← Bool.decide_or, ← Bool.decide_or, ← Bool.decide_or]
    refine decide_eq_decide.mpr ?_
    simp only [pow_zero, Nat.cast_one]
    constructor <;> intro h <;> omega
  | k + 1, u, v => by
    obtain ⟨hLv, _, _⟩ := qlevel k
    have hL : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have e2 : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by
      rw [pow_succ]
      omega
    have e3 : 2 ^ (k + 1) - 1 = 2 ^ k + (2 ^ k - 1) := by
      rw [pow_succ]
      omega
    have hch := qchain (2 ^ k) hLv (2 ^ k - 1) (by omega)
    by_cases hin : (-((2 ^ (k + 1) : ℕ) : ℤ) ≤ u ∧ u ≤ ((2 ^ (k + 1) : ℕ) : ℤ) - 1 ∧
        -((2 ^ (k + 1) : ℕ) : ℤ) ≤ v ∧ v ≤ ((2 ^ (k + 1) : ℕ) : ℤ) - 1)
    · rw [decide_eq_true hin]
      rw [e2] at hin
      obtain ⟨u', hu', hux⟩ := qcorner ((2 ^ k : ℕ) : ℤ) u hin.1 hin.2.1
      obtain ⟨v', hv', hvx⟩ := qcorner ((2 ^ k : ℕ) : ℤ) v hin.2.2.1 hin.2.2.2
      have ih := qFc_full k u' v'
      rw [decide_eq_true ⟨hu'.1, hu'.2, hv'.1, hv'.2⟩] at ih
      unfold qFc at ih ⊢
      rw [e3, hch, hch, hch, hch]
      unfold qasm
      revert ih
      unfold qhit
      rcases hux with ⟨e1, e1'⟩ | ⟨e1, e1'⟩ <;> rcases hvx with ⟨f1, f1'⟩ | ⟨f1, f1'⟩ <;>
        rw [e1, e1', f1, f1'] <;>
        cases qF (2 ^ k - 1) u' v' <;> cases qF (2 ^ k - 1) (u' + 1) v' <;>
        cases qF (2 ^ k - 1) u' (v' + 1) <;> cases qF (2 ^ k - 1) (u' + 1) (v' + 1) <;> simp
    · rw [decide_eq_false hin]
      rw [e2] at hin
      unfold qFc
      rw [qF_supp _ u v (by omega), qF_supp _ (u + 1) v (by omega), qF_supp _ u (v + 1) (by omega),
        qF_supp _ (u + 1) (v + 1) (by omega)]
      rfl

lemma finA0 (n : ℕ) (hn : 1 ≤ n) (x y : ℤ) : qC 131 (2 ^ n - 1) x y = qFin (2 ^ n - 1) x y := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have e : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
    rw [pow_succ]
    omega
  have h := invA0 (2 ^ k - 1)
  have h' := stepEO (2 * (2 ^ k - 1)) (qF (2 ^ k - 1)) h.1 h.2
  rw [e]
  unfold qFin
  rcases (by omega : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1) with hp | hp
  · obtain ⟨u, v, rfl, rfl⟩ : ∃ u v : ℤ, x = u + v ∧ y = u - v :=
      ⟨(x + y) / 2, (x - y) / 2, by omega, by omega⟩
    rw [h'.1 u v, decide_eq_false (by omega)]
    rfl
  · obtain ⟨u, v, rfl, rfl⟩ : ∃ u v : ℤ, x = u + v + 1 ∧ y = u - v :=
      ⟨(x + y - 1) / 2, (x - y - 1) / 2, by omega, by omega⟩
    rw [h'.2 u v]
    congr 1
    have hf := qFc_full k u v
    unfold qFc at hf
    rw [hf]
    refine decide_eq_decide.mpr ?_
    constructor <;> intro h0 <;> omega

lemma final_all (r : ℕ) (hr : r ∈ [131, 163, 171, 227, 235, 771, 787, 803, 811, 819, 827, 835, 851,
    867, 875, 883, 891]) (n : ℕ) (hn : 1 ≤ n) (x y : ℤ) :
    qC r (2 ^ n - 1) x y = qFin (2 ^ n - 1) x y := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact finA0 n hn x y
  · exact finA1 163 (by decide) n hn x y
  · exact finA1 171 (by decide) n hn x y
  · exact finA1 227 (by decide) n hn x y
  · exact finA1 235 (by decide) n hn x y
  · exact finB0 771 (by decide) (by decide) n hn x y
  · exact finB0 787 (by decide) (by decide) n hn x y
  · exact finB1 803 (by decide) (by decide) n hn x y
  · exact finB1 811 (by decide) (by decide) n hn x y
  · exact finB1 819 (by decide) (by decide) n hn x y
  · exact finB1 827 (by decide) (by decide) n hn x y
  · exact finB0 835 (by decide) (by decide) n hn x y
  · exact finB0 851 (by decide) (by decide) n hn x y
  · exact finB1 867 (by decide) (by decide) n hn x y
  · exact finB1 875 (by decide) (by decide) n hn x y
  · exact finB1 883 (by decide) (by decide) n hn x y
  · exact finB1 891 (by decide) (by decide) n hn x y

lemma sampled_zero (r : ℕ) : sampled r 0 = 1 := by
  rw [sampled_eq]
  simp [qC]

end OeisA270222Corrected

open OMA.S_oeis_a270222 OeisA270222Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a270222.main := by
  have hcl : ∀ r ∈ [131, 163, 171, 227, 235, 771, 787, 803, 811, 819, 827, 835, 851, 867, 875, 883,
      891], ∀ n : ℕ, 1 ≤ n → sampled r n = 1 - 2 ^ (2 + n) + 3 * 4 ^ n :=
    fun r hr n hn => sampled_of_fin r n hn (final_all r hr n hn)
  have ha : ∀ n : ℕ, 1 ≤ n → a n = 1 - 2 ^ (2 + n) + 3 * 4 ^ n :=
    fun n hn => hcl 131 (List.mem_cons_self) n hn
  have ha0 : a 0 = 1 := sampled_zero 131
  have hrec : ∀ m : ℕ, a (m + 4) = 7 * a (m + 3) - 14 * a (m + 2) + 8 * a (m + 1) := by
    intro m
    rw [ha (m + 4) (by omega), ha (m + 3) (by omega), ha (m + 2) (by omega), ha (m + 1) (by omega)]
    ring
  refine ⟨?_, ha, ?_, ?_⟩
  · intro r hr n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [ha0, sampled_zero]
    · rw [ha n hn, hcl r (List.mem_cons_of_mem _ hr) n hn]
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have e1 : m + 4 - 1 = m + 3 := by omega
    have e2 : m + 4 - 2 = m + 2 := by omega
    have e3 : m + 4 - 3 = m + 1 := by omega
    rw [e1, e2, e3]
    exact hrec m
  · have a1 : a 1 = 5 := by
      rw [ha 1 (by norm_num)]
      norm_num
    have a2 : a 2 = 33 := by
      rw [ha 2 (by norm_num)]
      norm_num
    have a3 : a 3 = 161 := by
      rw [ha 3 (by norm_num)]
      norm_num
    have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : PowerSeries ℤ) = PowerSeries.C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat PowerSeries.C c).symm
    have h1 : ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X) * (1 - 4 * PowerSeries.X) : PowerSeries ℤ) =
        1 - PowerSeries.C 7 * PowerSeries.X ^ 1 + PowerSeries.C 14 * PowerSeries.X ^ 2 -
          PowerSeries.C 8 * PowerSeries.X ^ 3 := by
      rw [← hC 7, ← hC 14, ← hC 8]
      ring
    have h2 : (1 - 2 * PowerSeries.X + 12 * PowerSeries.X ^ 2 - 8 * PowerSeries.X ^ 3 : PowerSeries ℤ) =
        1 - PowerSeries.C 2 * PowerSeries.X ^ 1 + PowerSeries.C 12 * PowerSeries.X ^ 2 -
          PowerSeries.C 8 * PowerSeries.X ^ 3 := by
      rw [← hC 2, ← hC 12, ← hC 8]
      ring
    rw [h1, h2, mul_sub, mul_add, mul_sub, mul_one,
      mul_left_comm (PowerSeries.mk a) (PowerSeries.C 7) (PowerSeries.X ^ 1),
      mul_left_comm (PowerSeries.mk a) (PowerSeries.C 14) (PowerSeries.X ^ 2),
      mul_left_comm (PowerSeries.mk a) (PowerSeries.C 8) (PowerSeries.X ^ 3)]
    ext n
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_one, PowerSeries.coeff_C, PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
    rcases Nat.lt_or_ge n 4 with h | h
    · interval_cases n <;> simp [ha0, a1, a2, a3]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have e1 : m + 4 - 1 = m + 3 := by omega
      have e2 : m + 4 - 2 = m + 2 := by omega
      have e3 : m + 4 - 3 = m + 1 := by omega
      simp only [e1, e2, e3]
      have hr := hrec m
      simp
      linarith
