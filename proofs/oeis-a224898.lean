import OMAStatements.S_oeis_a224898

import Mathlib

/-!
# OEIS A224898, Beck's identity with the index corrected

`coeff n signedGF = #(Parts n 0) - #(Parts n 1)`: the coefficients of
`Sum_m (-1)^m x^(m(m+1)) / ((1-x)...(1-x^m))` count the partitions into parts at least 2
that differ by at least 2, with sign by the number of parts.

Idea: `F m s n` is the finite set of lists of length `m` and sum `n` whose first part is at
least `s + 2` and whose consecutive parts differ by at least 2. Splitting off the first part gives
`#F (m+1) s n = #F (m+1) (s+1) n + #F m (s+2) (n-s-2)`, and the series
`X ^ (m (m+1) + m s) * P m` (with `P m` the product of the first `m` geometric series) obeys the
same rule because `P (m+1) * (1 - X^(m+1)) = P m`.
-/

namespace A224898Corrected
open OMA.S_oeis_a224898 PowerSeries Finset
open scoped PowerSeries
noncomputable section

/-- The product of the first `m` geometric series. -/
def P (m : ℕ) : ℤ⟦X⟧ := ∏ k ∈ range m, ray k

lemma ray_mul (k : ℕ) : ray k * (1 - X ^ (k + 1)) = 1 := by
  have h : (invOneSubPow ℤ 1).val * (1 - X) = 1 := by
    have := (invOneSubPow ℤ 1).val_inv
    rwa [invOneSubPow_inv_eq_one_sub_pow, pow_one] at this
  have := congrArg (expand (k + 1) (by omega)) h
  rw [map_mul, map_sub, map_one, expand_X] at this
  exact this

lemma P_succ (m : ℕ) : P (m + 1) * (1 - X ^ (m + 1)) = P m := by
  unfold P
  rw [Finset.prod_range_succ, mul_assoc, ray_mul, mul_one]

/-- The lists of length `m` and sum `n` whose first part is at least `s + 2` and whose
consecutive parts differ by at least 2. -/
def F : ℕ → ℕ → ℕ → Finset (List ℕ)
  | 0, _, n => if n = 0 then {[]} else ∅
  | m + 1, s, n => (Finset.Icc (s + 2) n).biUnion fun a => (F m a (n - a)).image (List.cons a)

lemma mem_F (m : ℕ) : ∀ s n L, L ∈ F m s n ↔ gaps s L ∧ L.sum = n ∧ L.length = m := by
  induction m with
  | zero =>
    intro s n L
    rw [F]
    constructor
    · intro h
      split_ifs at h with hn
      · rw [Finset.mem_singleton] at h
        subst h; subst hn
        exact ⟨trivial, rfl, rfl⟩
      · simp at h
    · rintro ⟨_, hs, hl⟩
      have : L = [] := List.length_eq_zero_iff.mp hl
      subst this
      simp only [List.sum_nil] at hs
      subst hs
      simp
  | succ m ih =>
    intro s n L
    rw [F]
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨a, ⟨ha1, ha2⟩, L', hL', rfl⟩
      obtain ⟨g, hs, hl⟩ := (ih a (n - a) L').mp hL'
      refine ⟨⟨ha1, g⟩, ?_, ?_⟩
      · simp only [List.sum_cons]; omega
      · simp only [List.length_cons]; omega
    · rintro ⟨g, hs, hl⟩
      cases L with
      | nil => simp at hl
      | cons a L' =>
        obtain ⟨g1, g2⟩ := g
        simp only [List.sum_cons] at hs
        simp only [List.length_cons] at hl
        exact ⟨a, ⟨g1, by omega⟩, L', (ih a (n - a) L').mpr ⟨g2, by omega, by omega⟩, rfl⟩

lemma card_F_succ (m s n : ℕ) :
    (F (m + 1) s n).card = ∑ a ∈ Finset.Icc (s + 2) n, (F m a (n - a)).card := by
  rw [F, Finset.card_biUnion]
  · exact Finset.sum_congr rfl
      (fun a _ => Finset.card_image_of_injective _ (List.cons_injective))
  · intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro L h1 h2
    obtain ⟨L1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨L2, _, h⟩ := Finset.mem_image.mp h2
    exact hab (List.cons.inj h).1.symm

lemma exp_gt (m s n : ℕ) (h : n < s + 2) : ¬ ((m + 1) * (m + 1 + 1) + (m + 1) * s ≤ n) := by
  have h1 : 2 ≤ (m + 1) * (m + 1 + 1) := by nlinarith
  have h2 : s ≤ (m + 1) * s := Nat.le_mul_of_pos_left s (by omega)
  omega

/-- The number of such lists is a coefficient of `X ^ (m (m + 1) + m s) * P m`. -/
lemma card_F (m : ℕ) : ∀ s n, ((F m s n).card : ℤ) = coeff n (X ^ (m * (m + 1) + m * s) * P m) := by
  induction m with
  | zero =>
    intro s n
    rw [F]
    simp only [P, Finset.range_zero, Finset.prod_empty, zero_mul, add_zero, pow_zero, mul_one,
      coeff_one]
    split_ifs <;> simp
  | succ m ih =>
    intro s n
    suffices H : ∀ d s, n ≤ s + d → ((F (m + 1) s n).card : ℤ) =
        coeff n (X ^ ((m + 1) * (m + 1 + 1) + (m + 1) * s) * P (m + 1)) from H n s (by omega)
    intro d
    induction d with
    | zero =>
      intro s hs
      rw [card_F_succ, Finset.Icc_eq_empty (by omega), Finset.sum_empty, coeff_X_pow_mul',
        if_neg (exp_gt m s n (by omega))]
      rfl
    | succ d ihd =>
      intro s hs
      rcases Nat.lt_or_ge n (s + 2) with hlt | hge
      · rw [card_F_succ, Finset.Icc_eq_empty (by omega), Finset.sum_empty, coeff_X_pow_mul',
          if_neg (exp_gt m s n hlt)]
        rfl
      · have step : (F (m + 1) s n).card =
            (F (m + 1) (s + 1) n).card + (F m (s + 2) (n - (s + 2))).card := by
          have hI : Finset.Icc (s + 1 + 2) n = Finset.Ioc (s + 2) n := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_Ioc]
            omega
          rw [card_F_succ, card_F_succ, ← Finset.sum_Ioc_add_eq_sum_Icc hge, hI]
        rw [step]
        push_cast
        rw [ihd (s + 1) (by omega), ih (s + 2) (n - (s + 2))]
        have e : coeff (n - (s + 2)) (X ^ (m * (m + 1) + m * (s + 2)) * P m) =
            coeff n (X ^ ((m + 1) * (m + 1 + 1) + (m + 1) * s) * P m) := by
          have : (X : ℤ⟦X⟧) ^ ((m + 1) * (m + 1 + 1) + (m + 1) * s) * P m =
              X ^ (s + 2) * (X ^ (m * (m + 1) + m * (s + 2)) * P m) := by
            rw [← mul_assoc, ← pow_add]
            congr 2
            ring
          conv_rhs => rw [this, coeff_X_pow_mul', if_pos hge]
        rw [e, ← map_add]
        congr 1
        rw [← P_succ m]
        have : (m + 1) * (m + 1 + 1) + (m + 1) * (s + 1) =
            ((m + 1) * (m + 1 + 1) + (m + 1) * s) + (m + 1) := by ring
        rw [this, pow_add]
        ring

lemma length_le_sum : ∀ (L : List ℕ) (s : ℕ), gaps s L → L.length ≤ L.sum
  | [], _, _ => by simp
  | a :: L, s, h => by
    obtain ⟨h1, h2⟩ := h
    have := length_le_sum L a h2
    simp only [List.length_cons, List.sum_cons]
    omega

lemma card_Parts (n p : ℕ) : Nat.card (Parts n p) =
    ∑ m ∈ (range (n + 1)).filter (fun m => m % 2 = p), (F m 0 n).card := by
  have hd : (((range (n + 1)).filter (fun m => m % 2 = p) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun m => F m 0 n) := by
    intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro L h1 h2
    exact hab (((mem_F a 0 n L).mp h1).2.2.symm.trans ((mem_F b 0 n L).mp h2).2.2)
  rw [← Finset.card_biUnion hd, ← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro L
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, mem_F]
  constructor
  · rintro ⟨g, hs, hp⟩
    exact ⟨L.length, ⟨by have := length_le_sum L 0 g; omega, hp⟩, g, hs, rfl⟩
  · rintro ⟨m, ⟨_, hp⟩, g, hs, hl⟩
    exact ⟨g, hs, by rw [hl]; exact hp⟩

end
end A224898Corrected

open OMA.S_oeis_a224898 A224898Corrected PowerSeries Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a224898.main := by
  intro n
  rw [card_Parts, card_Parts]
  unfold signedGF
  rw [coeff_mk, map_sum]
  have h : ∀ m ∈ range (n + 1),
      coeff n (C ((-1 : ℤ) ^ m) * summand m) = (-1 : ℤ) ^ m * ((F m 0 n).card : ℤ) := by
    intro m _
    rw [coeff_C_mul, card_F m 0 n]
    unfold summand P
    simp
  rw [Finset.sum_congr rfl h]
  push_cast
  rw [← Finset.sum_filter_add_sum_filter_not (range (n + 1)) (fun m => m % 2 = 0)]
  have h0 : ∀ m ∈ (range (n + 1)).filter (fun m => m % 2 = 0),
      (-1 : ℤ) ^ m * ((F m 0 n).card : ℤ) = ((F m 0 n).card : ℤ) := by
    intro m hm
    have : Even m := Nat.even_iff.mpr (Finset.mem_filter.mp hm).2
    rw [this.neg_one_pow, one_mul]
  have h1 : ∀ m ∈ (range (n + 1)).filter (fun m => ¬ m % 2 = 0),
      (-1 : ℤ) ^ m * ((F m 0 n).card : ℤ) = -((F m 0 n).card : ℤ) := by
    intro m hm
    have : Odd m := Nat.odd_iff.mpr (by have := (Finset.mem_filter.mp hm).2; omega)
    rw [this.neg_one_pow]
    ring
  rw [Finset.sum_congr rfl h0, Finset.sum_congr rfl h1, Finset.sum_neg_distrib]
  have hf : (range (n + 1)).filter (fun m => ¬ m % 2 = 0) =
      (range (n + 1)).filter (fun m => m % 2 = 1) := by
    apply Finset.filter_congr
    intro m _
    omega
  rw [hf]
  ring

