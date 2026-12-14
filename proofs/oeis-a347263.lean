import OMAStatements.S_oeis_a347263

import Mathlib

/-!
# OEIS A347263: column k has positive entries exactly at the multiples of 2k − 1 from k(2k − 1) on

So consecutive positive entries are separated by 2k − 2 zeros; the row counts match the representations.
-/

namespace OeisA347263Corrected
open OMA.S_oeis_a347263

def p112_step (n : ℕ) (state : List ℕ × List (ℕ × ℕ)) (i : ℕ) : List ℕ × List (ℕ × ℕ) :=
  if height n (i + 1) = 0 then state
  else if (i + 1) % 2 = 1 then ((i + 1) :: state.1, state.2)
  else match state.1 with
    | [] => state
    | o :: rest => (rest, (o, height n (i + 1)) :: state.2)

lemma p112_cuts_eq (n : ℕ) : cuts n = ((List.range n).foldl (p112_step n) ([], [])).2 := rfl

lemma p112_tri2 (j : ℕ) : 2 * triangle j = j * (j + 1) := by
  unfold triangle
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd

lemma p112_height_lt (n o j : ℕ) (hoj : o < j) (ho : 0 < height n o) (hj : 0 < height n j) :
    height n j < height n o := by
  unfold height at ho hj ⊢
  have co : 0 < o ∧ triangle o ≤ n ∧ (n - triangle o) % o = 0 := by
    by_contra h; rw [if_neg h] at ho; exact absurd ho (lt_irrefl 0)
  have cj : 0 < j ∧ triangle j ≤ n ∧ (n - triangle j) % j = 0 := by
    by_contra h; rw [if_neg h] at hj; exact absurd hj (lt_irrefl 0)
  rw [if_pos co, if_pos cj]
  have ha := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero co.2.2)
  have hb := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero cj.2.2)
  generalize (n - triangle o) / o = a at ha ⊢
  generalize (n - triangle j) / j = b at hb ⊢
  have t1 := p112_tri2 o
  have t2 := p112_tri2 j
  have t3 : o * (o + 1) < j * (j + 1) := Nat.mul_lt_mul'' hoj (by omega)
  by_contra hab
  have t4 : a * o ≤ b * j := Nat.mul_le_mul (by omega) hoj.le
  omega

def p112_inv (n N : ℕ) (s : List ℕ × List (ℕ × ℕ)) : Prop :=
  (∀ o ∈ s.1, 0 < height n o ∧ o ≤ N) ∧ ∀ p ∈ s.2, p.2 < height n p.1

lemma p112_inv_step (n N : ℕ) (s : List ℕ × List (ℕ × ℕ)) (h : p112_inv n N s) :
    p112_inv n (N + 1) (p112_step n s N) := by
  obtain ⟨h1, h2⟩ := h
  unfold p112_step
  by_cases hz : height n (N + 1) = 0
  · rw [if_pos hz]
    exact ⟨fun o ho => ⟨(h1 o ho).1, by have := (h1 o ho).2; omega⟩, h2⟩
  rw [if_neg hz]
  by_cases hodd : (N + 1) % 2 = 1
  · rw [if_pos hodd]
    refine ⟨fun o ho => ?_, h2⟩
    rcases List.mem_cons.mp ho with e | e
    · subst e
      exact ⟨Nat.pos_of_ne_zero hz, le_refl _⟩
    · exact ⟨(h1 o e).1, by have := (h1 o e).2; omega⟩
  rw [if_neg hodd]
  obtain ⟨l1, l2⟩ := s
  rcases l1 with _ | ⟨o, rest⟩
  · exact ⟨fun o ho => absurd ho List.not_mem_nil, h2⟩
  · refine ⟨fun q hq => ?_, fun p hp => ?_⟩
    · have := h1 q (List.mem_cons_of_mem o hq)
      exact ⟨this.1, by omega⟩
    · rcases List.mem_cons.mp hp with e | e
      · subst e
        have ho := h1 o List.mem_cons_self
        exact p112_height_lt n o (N + 1) (by omega) ho.1 (Nat.pos_of_ne_zero hz)
      · exact h2 p e

lemma p112_inv_all (n N : ℕ) : p112_inv n N ((List.range N).foldl (p112_step n) ([], [])) := by
  induction N with
  | zero => exact ⟨fun o ho => absurd ho List.not_mem_nil, fun p hp => absurd hp List.not_mem_nil⟩
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact p112_inv_step n N _ ih

lemma p112_lookup (n j r : ℕ) (h : (cuts n).lookup j = some r) : r < height n j := by
  obtain ⟨l1, l2, hl, -⟩ := List.lookup_eq_some_iff.mp h
  have hm : (j, r) ∈ cuts n := by
    rw [hl]
    exact List.mem_append_right l1 List.mem_cons_self
  rw [p112_cuts_eq] at hm
  exact (p112_inv_all n n).2 (j, r) hm

lemma p112_pol (j m : ℕ) : 0 < polygonal j m ↔ 0 < m := by
  unfold polygonal
  constructor
  · intro h
    by_contra hm
    have : m = 0 := by omega
    subst this
    simp only [Nat.zero_mul, Nat.zero_div, Nat.mul_zero, Nat.add_zero] at h
    exact absurd h (lt_irrefl 0)
  · intro h
    omega

lemma p112_entry_pos (n k : ℕ) : 0 < entry n k ↔ 0 < height n (2 * k - 1) := by
  unfold entry
  dsimp only
  rcases hl : (cuts n).lookup (2 * k - 1) with _ | r
  · dsimp only
    rw [Nat.add_pos_iff_pos_or_pos, p112_pol, p112_pol]
    omega
  · dsimp only
    have := p112_lookup n _ r hl
    rw [Nat.mul_pos_iff_of_pos_left (by norm_num), p112_pol]
    omega

lemma p112_tri_odd (t : ℕ) : triangle (2 * t + 1) = (t + 1) * (2 * t + 1) := by
  have h := p112_tri2 (2 * t + 1)
  have e : (2 * t + 1) * (2 * t + 1 + 1) = 2 * ((t + 1) * (2 * t + 1)) := by ring
  omega

lemma p112_pos (n t : ℕ) : 0 < entry n (t + 1) ↔ (2 * t + 1) ∣ n ∧ (t + 1) * (2 * t + 1) ≤ n := by
  rw [p112_entry_pos, show 2 * (t + 1) - 1 = 2 * t + 1 by omega]
  unfold height
  rw [p112_tri_odd]
  have hd : (2 * t + 1) ∣ (t + 1) * (2 * t + 1) := Dvd.intro_left (t + 1) rfl
  by_cases hc : 0 < 2 * t + 1 ∧ (t + 1) * (2 * t + 1) ≤ n ∧
      (n - (t + 1) * (2 * t + 1)) % (2 * t + 1) = 0
  · rw [if_pos hc]
    refine ⟨fun _ => ⟨?_, hc.2.1⟩, fun _ => Nat.succ_pos _⟩
    have h1 := Nat.dvd_add (Nat.dvd_of_mod_eq_zero hc.2.2) hd
    rwa [Nat.sub_add_cancel hc.2.1] at h1
  · rw [if_neg hc]
    refine ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd ?_ hc⟩
    exact ⟨by omega, h.2, Nat.mod_eq_zero_of_dvd (Nat.dvd_sub h.1 hd)⟩

lemma p112_tri_even (s : ℕ) : triangle (2 * s) = s * (2 * s + 1) := by
  have h := p112_tri2 (2 * s)
  have e : 2 * s * (2 * s + 1) = 2 * (s * (2 * s + 1)) := by ring
  omega

lemma p112_odd (n p1 p2 : ℕ) (h1 : p1 ∣ n) (h2 : p1 * p2 + triangle p1 = n) (hp : 1 ≤ p1) :
    ∃ t, p1 = 2 * t + 1 := by
  obtain ⟨s, hs | hs⟩ := Nat.even_or_odd' p1
  · exfalso
    subst hs
    have hT : 2 * s ∣ triangle (2 * s) :=
      (Nat.dvd_add_right (Dvd.intro p2 rfl)).mp (h2 ▸ h1)
    rw [p112_tri_even, show 2 * s = s * 2 by ring] at hT
    have h3 := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < s) hT
    omega
  · exact ⟨s, hs⟩

end OeisA347263Corrected

open OMA.S_oeis_a347263 OeisA347263Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a347263.main := by
  refine ⟨fun n hn => ?_, fun k n m hk hn hnm hen hem hz => ?_⟩
  · unfold representations
    refine Finset.card_bij' (fun k _ => (2 * k - 1, n / (2 * k - 1) - k)) (fun p _ => (p.1 + 1) / 2)
      ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨hk1, hkn⟩, hpos⟩ := hk
      obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
      rw [p112_pos] at hpos
      obtain ⟨⟨a, rfl⟩, hle⟩ := hpos
      rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega, Nat.mul_div_cancel_left a (by omega)]
      have hta : t + 1 ≤ a := by
        have hle' : (2 * t + 1) * (t + 1) ≤ (2 * t + 1) * a := by
          rw [Nat.mul_comm (2 * t + 1) (t + 1)]
          exact hle
        exact Nat.le_of_mul_le_mul_left hle' (by omega)
      obtain ⟨c, rfl⟩ : ∃ c, a = t + 1 + c := ⟨a - (t + 1), by omega⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range,
        show t + 1 + c - (t + 1) = c by omega, p112_tri_odd]
      have e1 : (2 * t + 1) * (t + 1 + c) = (2 * t + 1) * c + (t + 1) * (2 * t + 1) := by ring
      have e2 : c ≤ (2 * t + 1) * c := Nat.le_mul_of_pos_left c (by omega)
      have e3 : t + 1 ≤ (t + 1) * (2 * t + 1) := Nat.le_mul_of_pos_right (t + 1) (by omega)
      have e4 : 2 * t + 1 ≤ (t + 1) * (2 * t + 1) := Nat.le_mul_of_pos_left _ (by omega)
      dsimp only
      refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, Dvd.intro _ rfl, by omega⟩
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
      obtain ⟨⟨⟨hp1, hpn⟩, hp2⟩, hdvd, heq⟩ := hp
      obtain ⟨t, ht⟩ := p112_odd n p.1 p.2 hdvd heq hp1
      rw [ht, p112_tri_odd] at heq
      rw [Finset.mem_filter, Finset.mem_Icc, ht, show (2 * t + 1 + 1) / 2 = t + 1 by omega, p112_pos]
      have e3 : t + 1 ≤ (t + 1) * (2 * t + 1) := Nat.le_mul_of_pos_right (t + 1) (by omega)
      refine ⟨⟨by omega, by omega⟩, ht ▸ hdvd, by omega⟩
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      dsimp only
      omega
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
      obtain ⟨⟨⟨hp1, hpn⟩, hp2⟩, hdvd, heq⟩ := hp
      obtain ⟨t, ht⟩ := p112_odd n p.1 p.2 hdvd heq hp1
      rw [ht, p112_tri_odd] at heq
      obtain ⟨p1, p2⟩ := p
      dsimp only at ht heq ⊢
      subst ht
      rw [show (2 * t + 1 + 1) / 2 = t + 1 by omega, show 2 * (t + 1) - 1 = 2 * t + 1 by omega]
      have e1 : (2 * t + 1) * p2 + (t + 1) * (2 * t + 1) = (2 * t + 1) * (p2 + (t + 1)) := by ring
      rw [← heq, e1, Nat.mul_div_cancel_left _ (by omega), Nat.add_sub_cancel]
  · obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    rw [p112_pos] at hen hem
    obtain ⟨⟨a, ha⟩, hle⟩ := hen
    obtain ⟨⟨b, hb⟩, -⟩ := hem
    have hz' : ∀ j, n < j → j < m → ¬ (0 < entry j (t + 1)) := fun j h1 h2 h3 => by
      rw [hz j h1 h2] at h3
      exact absurd h3 (lt_irrefl 0)
    simp only [p112_pos] at hz'
    rw [show 2 * (t + 1) - 2 = 2 * t by omega]
    generalize hd : 2 * t + 1 = d at *
    have hab : a < b := by
      by_contra h
      have := Nat.mul_le_mul_left d (not_lt.mp h)
      omega
    have e1 : d * (a + 1) = d * a + d := by ring
    have hb1 : b = a + 1 := by
      by_contra h
      have := Nat.mul_le_mul_left d (show a + 2 ≤ b by omega)
      have e2 : d * (a + 2) = d * a + 2 * d := by ring
      exact hz' (d * (a + 1)) (by omega) (by omega) ⟨Dvd.intro _ rfl, by omega⟩
    subst hb1
    omega
