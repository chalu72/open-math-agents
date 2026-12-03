import OMAStatements.S_oeis_a271489

import Mathlib

/-!
# OEIS A271489: Barker's recurrence for the TRIP-Stern maxima, from n > 13

The level maxima are attained on the word (110)^k and two short extensions; a dominating set of period-3 families bounds all triples.
-/

namespace A271489Corrected
open OMA.S_oeis_a271489 PowerSeries

def f0 (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (t.2.2, t.1 + t.2.2, t.2.1)
def f1 (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (t.1, t.2.1, t.1 + t.2.2)

theorem T_one : T 1 = (1, 1, 1) := by
  rw [T]
  simp

theorem T_even (m : ℕ) (hm : 1 ≤ m) : T (2 * m) = f0 (T m) := by
  rw [T]
  have h1 : ¬ (2 * m ≤ 1) := by omega
  have h2 : 2 * m / 2 = m := by omega
  have h3 : 2 * m % 2 = 0 := by omega
  simp only [dif_neg h1, h2, h3, if_true, f0]

theorem T_odd (m : ℕ) (hm : 1 ≤ m) : T (2 * m + 1) = f1 (T m) := by
  rw [T]
  have h1 : ¬ (2 * m + 1 ≤ 1) := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  have h3 : (2 * m + 1) % 2 = 1 := by omega
  simp only [dif_neg h1, h2, h3, f1]
  simp

def le3 (s t : ℕ × ℕ × ℕ) : Prop := s.1 ≤ t.1 ∧ s.2.1 ≤ t.2.1 ∧ s.2.2 ≤ t.2.2

instance le3Dec (s t : ℕ × ℕ × ℕ) : Decidable (le3 s t) :=
  show Decidable (s.1 ≤ t.1 ∧ s.2.1 ≤ t.2.1 ∧ s.2.2 ≤ t.2.2) from inferInstance

theorem le3_trans {s t u : ℕ × ℕ × ℕ} (h1 : le3 s t) (h2 : le3 t u) : le3 s u := by
  unfold le3 at *
  omega

theorem f0_mono {s t : ℕ × ℕ × ℕ} (h : le3 s t) : le3 (f0 s) (f0 t) := by
  unfold le3 f0 at *
  dsimp only
  omega

theorem f1_mono {s t : ℕ × ℕ × ℕ} (h : le3 s t) : le3 (f1 s) (f1 t) := by
  unfold le3 f1 at *
  dsimp only
  omega

def Dom (n : ℕ) (L : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ l, 2 ^ n ≤ l → l < 2 ^ (n + 1) → ∃ t ∈ L, le3 (T l) t

def Clo (L L' : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ t ∈ L, (∃ u ∈ L', le3 (f0 t) u) ∧ (∃ u ∈ L', le3 (f1 t) u)

instance cloDec (L L' : List (ℕ × ℕ × ℕ)) : Decidable (Clo L L') :=
  show Decidable (∀ t ∈ L, (∃ u ∈ L', le3 (f0 t) u) ∧ (∃ u ∈ L', le3 (f1 t) u)) from inferInstance

theorem dom_step (n : ℕ) (L L' : List (ℕ × ℕ × ℕ)) (h : Dom n L) (c : Clo L L') :
    Dom (n + 1) L' := by
  intro l h1 h2
  have h3 : 2 ^ n ≤ l / 2 := by
    rw [pow_succ] at h1
    omega
  have h4 : l / 2 < 2 ^ (n + 1) := by
    rw [pow_succ] at h2
    omega
  obtain ⟨t, ht, hle⟩ := h (l / 2) h3 h4
  have hpos : 1 ≤ l / 2 := le_trans Nat.one_le_two_pow h3
  rcases Nat.mod_two_eq_zero_or_one l with h5 | h5
  · have e : T l = T (2 * (l / 2)) := by
      congr 1
      omega
    obtain ⟨u, hu, hle2⟩ := (c t ht).1
    refine ⟨u, hu, ?_⟩
    rw [e, T_even _ hpos]
    exact le3_trans (f0_mono hle) hle2
  · have e : T l = T (2 * (l / 2) + 1) := by
      congr 1
      omega
    obtain ⟨u, hu, hle2⟩ := (c t ht).2
    refine ⟨u, hu, ?_⟩
    rw [e, T_odd _ hpos]
    exact le3_trans (f1_mono hle) hle2

def bd3 (t : ℕ × ℕ × ℕ) (x : ℕ) : Prop := t.1 ≤ x ∧ t.2.1 ≤ x ∧ t.2.2 ≤ x

instance bd3Dec (t : ℕ × ℕ × ℕ) (x : ℕ) : Decidable (bd3 t x) :=
  show Decidable (t.1 ≤ x ∧ t.2.1 ≤ x ∧ t.2.2 ≤ x) from inferInstance

theorem a_le (n : ℕ) (L : List (ℕ × ℕ × ℕ)) (x : ℕ) (h : Dom n L) (hb : ∀ t ∈ L, bd3 t x) :
    a n ≤ x := by
  unfold a
  apply Finset.sup_le
  intro l hl
  rw [Finset.mem_Icc] at hl
  have hp : 0 < 2 ^ (n + 1) := by positivity
  obtain ⟨t, ht, hle⟩ := h l hl.1 (by omega)
  have hb2 := hb t ht
  unfold le3 at hle
  unfold bd3 at hb2
  exact max_le (by omega) (max_le (by omega) (by omega))

theorem le_a (n l : ℕ) (h1 : 2 ^ n ≤ l) (h2 : l < 2 ^ (n + 1)) :
    max (T l).1 (max (T l).2.1 (T l).2.2) ≤ a n := by
  unfold a
  exact Finset.le_sup (f := fun l => max (T l).1 (max (T l).2.1 (T l).2.2))
    (Finset.mem_Icc.mpr ⟨h1, by omega⟩)

def E : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => [(1, 1, 1)]
  | 1 => [(1, 2, 1), (1, 1, 2)]
  | 2 => [(2, 3, 1), (1, 2, 2), (1, 1, 3)]
  | 3 => [(3, 4, 1), (2, 3, 3), (1, 1, 4)]
  | 4 => [(4, 5, 1), (3, 5, 3), (3, 4, 4), (2, 3, 5)]
  | 5 => [(5, 7, 3), (4, 7, 4), (4, 5, 5), (3, 6, 5), (3, 5, 6), (3, 4, 7)]
  | 6 => [(7, 10, 4), (6, 9, 5), (5, 8, 6), (5, 7, 8), (4, 8, 7), (4, 5, 9), (3, 4, 10)]
  | 7 => [(10, 13, 4), (9, 13, 5), (8, 13, 7), (7, 11, 8), (7, 10, 11), (5, 11, 9), (5, 7, 13), (4, 11, 10)]
  | 8 => [(13, 18, 7), (11, 18, 10), (10, 14, 11), (10, 13, 14), (8, 15, 11), (8, 13, 15), (7, 15, 13), (7, 10, 18)]
  | 9 => [(18, 25, 10), (15, 23, 13), (14, 24, 13), (13, 20, 15), (13, 18, 20), (11, 21, 14), (11, 18, 21), (10, 21, 18), (10, 13, 24), (7, 10, 25)]
  | 10 => [(25, 32, 10), (24, 34, 13), (21, 32, 18), (20, 33, 18), (18, 28, 21), (18, 25, 28), (13, 28, 23), (13, 27, 24), (13, 18, 33), (10, 28, 25), (10, 13, 34)]
  | 11 => [(34, 44, 13), (33, 46, 18), (28, 46, 25), (25, 35, 28), (25, 32, 35), (24, 37, 27), (24, 34, 37), (23, 36, 28), (21, 39, 28), (21, 32, 39), (20, 33, 38), (18, 39, 32), (18, 38, 33), (18, 25, 46), (13, 37, 34)]
  | 12 => [(46, 64, 25), (39, 60, 32), (38, 58, 33), (37, 61, 34), (34, 47, 37), (34, 44, 47), (33, 51, 38), (33, 46, 51), (32, 50, 39), (28, 53, 35), (28, 46, 53), (25, 53, 46), (25, 32, 60), (24, 34, 61), (18, 25, 64)]
  | 13 => [(64, 82, 25), (61, 85, 34), (53, 81, 46), (51, 84, 46), (46, 71, 53), (46, 64, 71), (34, 71, 61), (34, 44, 81), (33, 46, 84), (25, 71, 64), (25, 32, 85), (24, 34, 85)]
  | 14 => [(85, 110, 32), (85, 109, 34), (84, 117, 46), (71, 117, 64), (64, 89, 71), (64, 82, 89), (61, 95, 71), (61, 85, 95), (53, 99, 71), (53, 81, 99), (51, 84, 97), (46, 99, 81), (46, 97, 84), (46, 64, 117), (34, 95, 85)]
  | 15 => [(117, 163, 64), (99, 152, 81), (97, 148, 84), (95, 156, 85), (85, 119, 95), (85, 110, 117), (85, 109, 119), (84, 130, 97), (84, 117, 130), (81, 127, 99), (71, 135, 89), (71, 132, 95), (71, 117, 135), (64, 135, 117), (64, 82, 153), (61, 85, 156), (46, 64, 163)]
  | _ => []

theorem domE_0 : Dom 0 (E 0) := by
  intro l h1 h2
  have e : l = 1 := by
    norm_num at h1 h2
    omega
  subst e
  rw [T_one]
  exact ⟨(1, 1, 1), by decide, by decide⟩

theorem domE_1 : Dom 1 (E 1) := dom_step 0 _ _ domE_0 (by decide +kernel)
theorem domE_2 : Dom 2 (E 2) := dom_step 1 _ _ domE_1 (by decide +kernel)
theorem domE_3 : Dom 3 (E 3) := dom_step 2 _ _ domE_2 (by decide +kernel)
theorem domE_4 : Dom 4 (E 4) := dom_step 3 _ _ domE_3 (by decide +kernel)
theorem domE_5 : Dom 5 (E 5) := dom_step 4 _ _ domE_4 (by decide +kernel)
theorem domE_6 : Dom 6 (E 6) := dom_step 5 _ _ domE_5 (by decide +kernel)
theorem domE_7 : Dom 7 (E 7) := dom_step 6 _ _ domE_6 (by decide +kernel)
theorem domE_8 : Dom 8 (E 8) := dom_step 7 _ _ domE_7 (by decide +kernel)
theorem domE_9 : Dom 9 (E 9) := dom_step 8 _ _ domE_8 (by decide +kernel)
theorem domE_10 : Dom 10 (E 10) := dom_step 9 _ _ domE_9 (by decide +kernel)
theorem domE_11 : Dom 11 (E 11) := dom_step 10 _ _ domE_10 (by decide +kernel)
theorem domE_12 : Dom 12 (E 12) := dom_step 11 _ _ domE_11 (by decide +kernel)
theorem domE_13 : Dom 13 (E 13) := dom_step 12 _ _ domE_12 (by decide +kernel)
theorem domE_14 : Dom 14 (E 14) := dom_step 13 _ _ domE_13 (by decide +kernel)
theorem domE_15 : Dom 15 (E 15) := dom_step 14 _ _ domE_14 (by decide +kernel)

theorem up_0 : a 0 ≤ 1 := a_le 0 (E 0) 1 domE_0 (by decide +kernel)
theorem up_1 : a 1 ≤ 2 := a_le 1 (E 1) 2 domE_1 (by decide +kernel)
theorem up_2 : a 2 ≤ 3 := a_le 2 (E 2) 3 domE_2 (by decide +kernel)
theorem up_3 : a 3 ≤ 4 := a_le 3 (E 3) 4 domE_3 (by decide +kernel)
theorem up_4 : a 4 ≤ 5 := a_le 4 (E 4) 5 domE_4 (by decide +kernel)
theorem up_5 : a 5 ≤ 7 := a_le 5 (E 5) 7 domE_5 (by decide +kernel)
theorem up_6 : a 6 ≤ 10 := a_le 6 (E 6) 10 domE_6 (by decide +kernel)
theorem up_7 : a 7 ≤ 13 := a_le 7 (E 7) 13 domE_7 (by decide +kernel)
theorem up_8 : a 8 ≤ 18 := a_le 8 (E 8) 18 domE_8 (by decide +kernel)
theorem up_9 : a 9 ≤ 25 := a_le 9 (E 9) 25 domE_9 (by decide +kernel)
theorem up_10 : a 10 ≤ 34 := a_le 10 (E 10) 34 domE_10 (by decide +kernel)
theorem up_11 : a 11 ≤ 46 := a_le 11 (E 11) 46 domE_11 (by decide +kernel)
theorem up_12 : a 12 ≤ 64 := a_le 12 (E 12) 64 domE_12 (by decide +kernel)
theorem up_13 : a 13 ≤ 85 := a_le 13 (E 13) 85 domE_13 (by decide +kernel)
theorem up_14 : a 14 ≤ 117 := a_le 14 (E 14) 117 domE_14 (by decide +kernel)

def comb (t0 t1 t2 : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (2 * t2.1 + t1.1 + t0.1, 2 * t2.2.1 + t1.2.1 + t0.2.1, 2 * t2.2.2 + t1.2.2 + t0.2.2)

def ev (f : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
  (f.2.1, f.2.2, comb f.1 f.2.1 f.2.2)

def g0 (f : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
  (f0 f.1, f0 f.2.1, f0 f.2.2)

def g1 (f : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
  (f1 f.1, f1 f.2.1, f1 f.2.2)

def leF (f g : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Prop :=
  le3 f.1 g.1 ∧ le3 f.2.1 g.2.1 ∧ le3 f.2.2 g.2.2

instance leFDec (f g : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Decidable (leF f g) :=
  show Decidable (le3 f.1 g.1 ∧ le3 f.2.1 g.2.1 ∧ le3 f.2.2 g.2.2) from inferInstance

theorem ev_mono {f g : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)} (h : leF f g) :
    leF (ev f) (ev g) := by
  unfold leF le3 ev comb at *
  dsimp only
  omega

theorem ev_g0 (f : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : g0 (ev f) = ev (g0 f) := by
  unfold g0 ev comb f0
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
    first | rfl | (dsimp only; omega)

theorem ev_g1 (f : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : g1 (ev f) = ev (g1 f) := by
  unfold g1 ev comb f1
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
    first | rfl | (dsimp only; omega)

def CloF (L L' : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) : Prop :=
  ∀ f ∈ L, (∃ g ∈ L', leF (g0 f) g) ∧ (∃ g ∈ L', leF (g1 f) g)

instance cloFDec (L L' : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) : Decidable (CloF L L') :=
  show Decidable (∀ f ∈ L, (∃ g ∈ L', leF (g0 f) g) ∧ (∃ g ∈ L', leF (g1 f) g)) from inferInstance

theorem cloF_ev (L L' : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) (h : CloF L L') :
    CloF (L.map ev) (L'.map ev) := by
  intro f hf
  obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
  obtain ⟨⟨g, hg, h0⟩, ⟨g', hg', h1⟩⟩ := h f' hf'
  refine ⟨⟨ev g, List.mem_map.mpr ⟨g, hg, rfl⟩, ?_⟩, ⟨ev g', List.mem_map.mpr ⟨g', hg', rfl⟩, ?_⟩⟩
  · rw [ev_g0]
    exact ev_mono h0
  · rw [ev_g1]
    exact ev_mono h1

theorem clo_heads (L L' : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) (h : CloF L L') :
    Clo (L.map Prod.fst) (L'.map Prod.fst) := by
  intro t ht
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
  obtain ⟨⟨g, hg, h0⟩, ⟨g', hg', h1⟩⟩ := h f hf
  exact ⟨⟨g.1, List.mem_map.mpr ⟨g, hg, rfl⟩, h0.1⟩, ⟨g'.1, List.mem_map.mpr ⟨g', hg', rfl⟩, h1.1⟩⟩

def W : ℕ → List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))
  | 0 => [((117, 163, 64), (298, 415, 163), (759, 1057, 415)), ((99, 152, 81), (252, 387, 206), (642, 986, 525)), ((97, 148, 84), (247, 377, 214), (629, 960, 545)), ((95, 156, 85), (241, 397, 217), (614, 1011, 553)), ((85, 119, 95), (217, 302, 241), (553, 770, 614)), ((85, 110, 117), (217, 281, 299), (553, 716, 762)), ((85, 109, 119), (217, 278, 302), (553, 709, 770)), ((84, 130, 97), (214, 331, 247), (545, 843, 629)), ((84, 117, 130), (214, 298, 331), (545, 759, 843)), ((81, 127, 99), (206, 323, 252), (525, 823, 642)), ((71, 135, 89), (181, 344, 227), (461, 876, 578)), ((71, 132, 95), (180, 336, 241), (458, 855, 614)), ((71, 117, 135), (181, 298, 344), (461, 759, 876)), ((64, 135, 117), (163, 344, 298), (415, 876, 759)), ((64, 82, 153), (163, 209, 390), (415, 532, 993)), ((61, 85, 156), (156, 217, 397), (397, 553, 1011)), ((46, 64, 163), (117, 163, 415), (298, 415, 1057))]
  | 1 => [((163, 209, 64), (415, 532, 163), (1057, 1355, 415)), ((156, 217, 85), (397, 553, 217), (1011, 1408, 553)), ((135, 206, 117), (344, 525, 298), (876, 1337, 759)), ((130, 214, 117), (331, 545, 298), (843, 1388, 759)), ((117, 181, 135), (298, 461, 344), (759, 1174, 876)), ((117, 163, 181), (298, 415, 461), (759, 1057, 1174)), ((85, 180, 156), (217, 458, 397), (553, 1167, 1011)), ((85, 110, 202), (217, 281, 516), (553, 716, 1315)), ((85, 109, 204), (217, 278, 519), (553, 709, 1323)), ((84, 181, 148), (214, 461, 377), (545, 1174, 960)), ((84, 117, 214), (214, 298, 545), (545, 759, 1388)), ((64, 181, 163), (163, 461, 415), (415, 1174, 1057)), ((64, 82, 217), (163, 209, 553), (415, 532, 1408)), ((61, 85, 217), (156, 217, 553), (397, 553, 1408))]
  | 2 => [((217, 281, 82), (553, 716, 209), (1408, 1823, 532)), ((217, 278, 85), (553, 709, 217), (1408, 1805, 553)), ((214, 298, 117), (545, 759, 298), (1388, 1933, 759)), ((181, 298, 163), (461, 759, 415), (1174, 1933, 1057)), ((163, 227, 181), (415, 578, 461), (1057, 1472, 1174)), ((163, 209, 227), (415, 532, 578), (1057, 1355, 1472)), ((156, 241, 180), (397, 614, 458), (1011, 1564, 1167)), ((156, 217, 241), (397, 553, 614), (1011, 1408, 1564)), ((148, 232, 181), (377, 591, 461), (960, 1505, 1174)), ((135, 252, 181), (344, 642, 461), (876, 1635, 1174)), ((135, 206, 252), (344, 525, 642), (876, 1337, 1635)), ((130, 214, 247), (331, 545, 629), (843, 1388, 1602)), ((117, 252, 206), (298, 642, 525), (759, 1635, 1337)), ((117, 247, 214), (298, 629, 545), (759, 1602, 1388)), ((117, 163, 298), (298, 415, 759), (759, 1057, 1933)), ((85, 241, 217), (217, 614, 553), (553, 1564, 1408))]
  | m + 3 => (W m).map ev

theorem W_add3 (m : ℕ) : W (m + 3) = (W m).map ev := by
  rw [W]

theorem cloW_0 : CloF (W 0) (W 1) := by decide +kernel
theorem cloW_1 : CloF (W 1) (W 2) := by decide +kernel
theorem cloW_2 : CloF (W 2) (W 3) := by decide +kernel

theorem cloW : ∀ m, CloF (W m) (W (m + 1))
  | 0 => cloW_0
  | 1 => cloW_1
  | 2 => cloW_2
  | m + 3 => by
    have h := cloF_ev _ _ (cloW m)
    have e : m + 3 + 1 = m + 1 + 3 := by omega
    rw [e, W_add3, W_add3]
    exact h

theorem E_W : E 15 = (W 0).map Prod.fst := by decide +kernel

theorem domW : ∀ m, Dom (m + 15) ((W m).map Prod.fst)
  | 0 => by
    have h := domE_15
    rw [E_W] at h
    exact h
  | m + 1 => by
    have h := dom_step (m + 15) _ _ (domW m) (clo_heads _ _ (cloW m))
    have e : m + 1 + 15 = m + 15 + 1 := by omega
    rw [e]
    exact h

def mm : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 1, 1)
  | k + 1 => f0 (f1 (f1 (mm k)))

def A3 (k : ℕ) : ℕ := (mm k).2.1
def A2 (k : ℕ) : ℕ := 2 * (mm k).1 + (mm k).2.2
def A1 (k : ℕ) : ℕ := 9 * (mm k).1 + (mm k).2.1 + 3 * (mm k).2.2

theorem A3_rec (k : ℕ) : A3 (k + 3) = 2 * A3 (k + 2) + A3 (k + 1) + A3 k := by
  simp only [A3, mm, f0, f1]
  omega

theorem A2_rec (k : ℕ) : A2 (k + 3) = 2 * A2 (k + 2) + A2 (k + 1) + A2 k := by
  simp only [A2, mm, f0, f1]
  omega

theorem A1_rec (k : ℕ) : A1 (k + 3) = 2 * A1 (k + 2) + A1 (k + 1) + A1 k := by
  simp only [A1, mm, f0, f1]
  omega

def BdL (L : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) (x y z : ℕ) : Prop :=
  ∀ f ∈ L, bd3 f.1 x ∧ bd3 f.2.1 y ∧ bd3 f.2.2 z

instance bdLDec (L : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) (x y z : ℕ) :
    Decidable (BdL L x y z) :=
  show Decidable (∀ f ∈ L, bd3 f.1 x ∧ bd3 f.2.1 y ∧ bd3 f.2.2 z) from inferInstance

theorem bdL_ev (L : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) (x y z w : ℕ)
    (hw : w = 2 * z + y + x) (h : BdL L x y z) : BdL (L.map ev) y z w := by
  intro f hf
  obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
  have h2 := h f' hf'
  unfold bd3 ev comb at *
  dsimp only
  omega

theorem bdL_heads (L : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) (x y z : ℕ)
    (h : BdL L x y z) : ∀ t ∈ L.map Prod.fst, bd3 t x := by
  intro t ht
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
  exact (h f hf).1

theorem bdW0 : ∀ q, BdL (W (3 * q)) (A3 (q + 5)) (A3 (q + 6)) (A3 (q + 7))
  | 0 => by decide +kernel
  | q + 1 => by
    have h := bdL_ev _ _ _ _ (A3 (q + 8)) (A3_rec (q + 5)) (bdW0 q)
    have e : 3 * (q + 1) = 3 * q + 3 := by ring
    rw [e, W_add3]
    exact h

theorem bdW1 : ∀ q, BdL (W (3 * q + 1)) (A1 (q + 3)) (A1 (q + 4)) (A1 (q + 5))
  | 0 => by decide +kernel
  | q + 1 => by
    have h := bdL_ev _ _ _ _ (A1 (q + 6)) (A1_rec (q + 3)) (bdW1 q)
    have e : 3 * (q + 1) + 1 = 3 * q + 1 + 3 := by ring
    rw [e, W_add3]
    exact h

theorem bdW2 : ∀ q, BdL (W (3 * q + 2)) (A2 (q + 5)) (A2 (q + 6)) (A2 (q + 7))
  | 0 => by decide +kernel
  | q + 1 => by
    have h := bdL_ev _ _ _ _ (A2 (q + 8)) (A2_rec (q + 5)) (bdW2 q)
    have e : 3 * (q + 1) + 2 = 3 * q + 2 + 3 := by ring
    rw [e, W_add3]
    exact h

theorem upW0 (q : ℕ) : a (3 * q + 15) ≤ A3 (q + 5) :=
  a_le _ _ _ (domW (3 * q)) (bdL_heads _ _ _ _ (bdW0 q))

theorem upW1 (q : ℕ) : a (3 * q + 16) ≤ A1 (q + 3) :=
  a_le _ _ _ (domW (3 * q + 1)) (bdL_heads _ _ _ _ (bdW1 q))

theorem upW2 (q : ℕ) : a (3 * q + 17) ≤ A2 (q + 5) :=
  a_le _ _ _ (domW (3 * q + 2)) (bdL_heads _ _ _ _ (bdW2 q))

def lk : ℕ → ℕ
  | 0 => 1
  | k + 1 => 8 * lk k + 6

theorem lk_spec : ∀ k, T (lk k) = mm k ∧ 2 ^ (3 * k) ≤ lk k ∧ lk k < 2 ^ (3 * k + 1)
  | 0 => ⟨T_one, by simp [lk], by simp [lk]⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3⟩ := lk_spec k
    have hp : 1 ≤ lk k := le_trans Nat.one_le_two_pow h2
    refine ⟨?_, ?_, ?_⟩
    · have e : lk (k + 1) = 2 * (2 * (2 * lk k + 1) + 1) := by
        simp only [lk]
        omega
      rw [e, T_even _ (by omega), T_odd _ (by omega), T_odd _ hp, h1]
      rfl
    · have e : 2 ^ (3 * (k + 1)) = 8 * 2 ^ (3 * k) := by ring
      simp only [lk]
      omega
    · have e : 2 ^ (3 * (k + 1) + 1) = 8 * 2 ^ (3 * k + 1) := by ring
      simp only [lk]
      omega

theorem low3 (k : ℕ) : A3 k ≤ a (3 * k) := by
  obtain ⟨h1, h2, h3⟩ := lk_spec k
  have h := le_a (3 * k) (lk k) h2 h3
  rw [h1] at h
  exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h

theorem low2 (k : ℕ) : A2 k ≤ a (3 * k + 2) := by
  obtain ⟨h1, h2, h3⟩ := lk_spec k
  have hp : 1 ≤ lk k := le_trans Nat.one_le_two_pow h2
  have e1 : 2 ^ (3 * k + 2) = 4 * 2 ^ (3 * k) := by ring
  have e2 : 2 ^ (3 * k + 2 + 1) = 4 * 2 ^ (3 * k + 1) := by ring
  have h := le_a (3 * k + 2) (2 * (2 * lk k + 1) + 1) (by omega) (by omega)
  rw [T_odd _ (by omega), T_odd _ hp, h1] at h
  refine le_trans ?_ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h)
  simp only [A2, f1]
  omega

theorem low1 (k : ℕ) : A1 k ≤ a (3 * k + 7) := by
  obtain ⟨h1, h2, h3⟩ := lk_spec k
  have hp : 1 ≤ lk k := le_trans Nat.one_le_two_pow h2
  have e1 : 2 ^ (3 * k + 7) = 128 * 2 ^ (3 * k) := by ring
  have e2 : 2 ^ (3 * k + 7 + 1) = 128 * 2 ^ (3 * k + 1) := by ring
  have h := le_a (3 * k + 7)
    (2 * (2 * (2 * (2 * (2 * (2 * (2 * lk k + 1) + 1) + 1)) + 1) + 1) + 1) (by omega) (by omega)
  rw [T_odd _ (by omega), T_odd _ (by omega), T_odd _ (by omega), T_even _ (by omega),
    T_odd _ (by omega), T_odd _ (by omega), T_odd _ hp, h1] at h
  refine le_trans ?_ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h)
  simp only [A1, f0, f1]
  omega

theorem low_1 : 2 ≤ a 1 := by
  have h := le_a 1 (2 * 1) (by norm_num) (by norm_num)
  rw [T_even _ (le_refl 1), T_one] at h
  exact le_trans (by decide) h

theorem low_4 : 5 ≤ a 4 := by
  have h := le_a 4 (2 * (2 * (2 * (2 * 1 + 1) + 1) + 1)) (by norm_num) (by norm_num)
  rw [T_even _ (by norm_num), T_odd _ (by norm_num), T_odd _ (by norm_num), T_odd _ (le_refl 1),
    T_one] at h
  exact le_trans (by decide) h

theorem v_0 : a 0 = 1 := by
  have h := low3 0
  have e : A3 0 = 1 := by decide
  rw [e] at h
  exact le_antisymm up_0 h
theorem v_1 : a 1 = 2 := le_antisymm up_1 low_1
theorem v_2 : a 2 = 3 := by
  have h := low2 0
  have e : A2 0 = 3 := by decide
  rw [e] at h
  exact le_antisymm up_2 h
theorem v_3 : a 3 = 4 := by
  have h := low3 1
  have e : A3 1 = 4 := by decide
  rw [e] at h
  exact le_antisymm up_3 h
theorem v_4 : a 4 = 5 := le_antisymm up_4 low_4
theorem v_5 : a 5 = 7 := by
  have h := low2 1
  have e : A2 1 = 7 := by decide
  rw [e] at h
  exact le_antisymm up_5 h
theorem v_6 : a 6 = 10 := by
  have h := low3 2
  have e : A3 2 = 10 := by decide
  rw [e] at h
  exact le_antisymm up_6 h
theorem v_7 : a 7 = 13 := by
  have h := low1 0
  have e : A1 0 = 13 := by decide
  rw [e] at h
  exact le_antisymm up_7 h
theorem v_8 : a 8 = 18 := by
  have h := low2 2
  have e : A2 2 = 18 := by decide
  rw [e] at h
  exact le_antisymm up_8 h
theorem v_9 : a 9 = 25 := by
  have h := low3 3
  have e : A3 3 = 25 := by decide
  rw [e] at h
  exact le_antisymm up_9 h
theorem v_10 : a 10 = 34 := by
  have h := low1 1
  have e : A1 1 = 34 := by decide
  rw [e] at h
  exact le_antisymm up_10 h
theorem v_11 : a 11 = 46 := by
  have h := low2 3
  have e : A2 3 = 46 := by decide
  rw [e] at h
  exact le_antisymm up_11 h
theorem v_12 : a 12 = 64 := by
  have h := low3 4
  have e : A3 4 = 64 := by decide
  rw [e] at h
  exact le_antisymm up_12 h
theorem v_13 : a 13 = 85 := by
  have h := low1 2
  have e : A1 2 = 85 := by decide
  rw [e] at h
  exact le_antisymm up_13 h
theorem v_14 : a 14 = 117 := by
  have h := low2 4
  have e : A2 4 = 117 := by decide
  rw [e] at h
  exact le_antisymm up_14 h

theorem val3 (k : ℕ) : a (3 * k) = A3 k := by
  rcases Nat.lt_or_ge k 5 with h | h
  · interval_cases k
    · exact v_0.trans (by decide)
    · exact v_3.trans (by decide)
    · exact v_6.trans (by decide)
    · exact v_9.trans (by decide)
    · exact v_12.trans (by decide)
  · obtain ⟨q, rfl⟩ : ∃ q, k = q + 5 := ⟨k - 5, by omega⟩
    have h1 := upW0 q
    have e : 3 * (q + 5) = 3 * q + 15 := by ring
    rw [e]
    exact le_antisymm h1 (by have h2 := low3 (q + 5); rw [e] at h2; exact h2)

theorem val2 (k : ℕ) : a (3 * k + 2) = A2 k := by
  rcases Nat.lt_or_ge k 5 with h | h
  · interval_cases k
    · exact v_2.trans (by decide)
    · exact v_5.trans (by decide)
    · exact v_8.trans (by decide)
    · exact v_11.trans (by decide)
    · exact v_14.trans (by decide)
  · obtain ⟨q, rfl⟩ : ∃ q, k = q + 5 := ⟨k - 5, by omega⟩
    have h1 := upW2 q
    have e : 3 * (q + 5) + 2 = 3 * q + 17 := by ring
    rw [e]
    exact le_antisymm h1 (by have h2 := low2 (q + 5); rw [e] at h2; exact h2)

theorem val1 (k : ℕ) : a (3 * k + 7) = A1 k := by
  rcases Nat.lt_or_ge k 3 with h | h
  · interval_cases k
    · exact v_7.trans (by decide)
    · exact v_10.trans (by decide)
    · exact v_13.trans (by decide)
  · obtain ⟨q, rfl⟩ : ∃ q, k = q + 3 := ⟨k - 3, by omega⟩
    have h1 := upW1 q
    have e : 3 * (q + 3) + 7 = 3 * q + 16 := by ring
    rw [e]
    exact le_antisymm h1 (by have h2 := low1 (q + 3); rw [e] at h2; exact h2)

theorem rec_nat (n : ℕ) (hn : 13 < n) : a n = 2 * a (n - 3) + a (n - 6) + a (n - 9) := by
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h | h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * (k + 3) := ⟨n / 3 - 3, by omega⟩
    have e1 : 3 * (k + 3) - 3 = 3 * (k + 2) := by omega
    have e2 : 3 * (k + 3) - 6 = 3 * (k + 1) := by omega
    have e3 : 3 * (k + 3) - 9 = 3 * k := by omega
    rw [e1, e2, e3, val3, val3, val3, val3]
    exact A3_rec k
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * (k + 3) + 7 := ⟨(n - 7) / 3 - 3, by omega⟩
    have e1 : 3 * (k + 3) + 7 - 3 = 3 * (k + 2) + 7 := by omega
    have e2 : 3 * (k + 3) + 7 - 6 = 3 * (k + 1) + 7 := by omega
    have e3 : 3 * (k + 3) + 7 - 9 = 3 * k + 7 := by omega
    rw [e1, e2, e3, val1, val1, val1, val1]
    exact A1_rec k
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * (k + 3) + 2 := ⟨(n - 2) / 3 - 3, by omega⟩
    have e1 : 3 * (k + 3) + 2 - 3 = 3 * (k + 2) + 2 := by omega
    have e2 : 3 * (k + 3) + 2 - 6 = 3 * (k + 1) + 2 := by omega
    have e3 : 3 * (k + 3) + 2 - 9 = 3 * k + 2 := by omega
    rw [e1, e2, e3, val2, val2, val2, val2]
    exact A2_rec k

end A271489Corrected

open OMA.S_oeis_a271489 A271489Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a271489.main := by
  have hrec : ∀ n : ℕ, 13 < n → (a n : ℤ) = 2 * a (n - 3) + a (n - 6) + a (n - 9) := by
    intro n hn
    have h := rec_nat n hn
    exact_mod_cast h
  refine ⟨hrec, ?_⟩
  have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
    fun c _ => (map_ofNat C c).symm
  have h1 : ((1 - 2 * X ^ 3 - X ^ 6 - X ^ 9) : ℤ⟦X⟧) = 1 - C 2 * X ^ 3 - X ^ 6 - X ^ 9 := by
    rw [← hC 2]
  have h2 : ((1 + 2 * X + 3 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 10 - X ^ 13) : ℤ⟦X⟧) =
      1 + C 2 * X ^ 1 + C 3 * X ^ 2 + C 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 10 - X ^ 13 := by
    rw [← hC 2, ← hC 3]
    ring
  rw [h1, h2, mul_sub, mul_sub, mul_sub, mul_one, mul_left_comm (mk fun n => (a n : ℤ)) (C 2) (X ^ 3)]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
    coeff_mk]
  rcases Nat.lt_or_ge n 14 with h | h
  · interval_cases n <;>
      simp [v_0, v_1, v_2, v_3, v_4, v_5, v_6, v_7, v_8, v_9, v_10, v_11, v_12, v_13]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
    have hr := hrec (m + 14) (by omega)
    have e1 : m + 14 - 3 = m + 11 := by omega
    have e2 : m + 14 - 6 = m + 8 := by omega
    have e3 : m + 14 - 9 = m + 5 := by omega
    simp only [e1, e2, e3] at hr ⊢
    simp only [if_pos (show 3 ≤ m + 14 by omega), if_pos (show 6 ≤ m + 14 by omega),
      if_pos (show 9 ≤ m + 14 by omega), if_neg (show ¬ (m + 14 = 0) by omega),
      if_neg (show ¬ (m + 14 = 4) by omega),
      if_neg (show ¬ (m + 14 = 5) by omega), if_neg (show ¬ (m + 14 = 6) by omega),
      if_neg (show ¬ (m + 14 = 7) by omega), if_neg (show ¬ (m + 14 = 8) by omega),
      if_neg (show ¬ (m + 14 = 10) by omega), if_neg (show ¬ (m + 14 = 13) by omega),
      if_pos (show 1 ≤ m + 14 by omega), if_pos (show 2 ≤ m + 14 by omega),
      if_neg (show ¬ (m + 14 - 1 = 0) by omega), if_neg (show ¬ (m + 14 - 2 = 0) by omega),
      if_neg (show ¬ (m + 11 = 0) by omega)]
    linarith

