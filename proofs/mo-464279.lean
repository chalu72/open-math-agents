import OMAStatements.S_mo_464279

import Mathlib

/-!
# mo-464279: the patterns of T(n,n) and T(n,n−1) for the thickness of 0/1 polynomials

The coefficient of X^j in the square of the polynomial with exponent set S is c(S,j) = #{a ∈ S : j − a ∈ S} ≤ #S,
with equality iff S is symmetric under a ↦ j − a. A set of thickness n or n − 1 inside {0..n} misses one or two
exponents; the symmetric ones are classified and counted.
-/

namespace Mo464279Corrected
open OMA.S_mo_464279 Polynomial

-- MODULE 0: coefficients of the square and the thickness
def p572_c (S : Finset ℕ) (j : ℕ) : ℕ := (S.filter (fun a => a ≤ j ∧ j - a ∈ S)).card

theorem p572_inner (S : Finset ℕ) (i j : ℕ) :
    (∑ k ∈ S, (if j = i + k then (1 : ℤ) else 0)) = if (i ≤ j ∧ j - i ∈ S) then 1 else 0 := by
  by_cases h : i ≤ j ∧ j - i ∈ S
  · rw [if_pos h, Finset.sum_eq_single (j - i)]
    · rw [if_pos (by omega)]
    · intro b _ hb
      rw [if_neg (by omega)]
    · intro hh
      exact absurd h.2 hh
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k hk
    rw [if_neg]
    intro hj
    apply h
    have e : j - i = k := by omega
    rw [e]
    exact ⟨by omega, hk⟩

theorem p572_coeff (S : Finset ℕ) (j : ℕ) : ((OMA.S_mo_464279.poly S) ^ 2).coeff j = (p572_c S j : ℤ) := by
  unfold OMA.S_mo_464279.poly p572_c
  rw [sq, Finset.sum_mul_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_congr rfl (fun i _ => Polynomial.finsetSum_coeff S _ j)]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => by
    rw [← pow_add, Polynomial.coeff_X_pow]))]
  rw [Finset.sum_congr rfl (fun i _ => p572_inner S i j)]
  rw [Finset.sum_boole]

theorem p572_le_iff (S : Finset ℕ) (k : ℕ) : OMA.S_mo_464279.thickness (OMA.S_mo_464279.poly S) ≤ k ↔ ∀ j, p572_c S j ≤ k := by
  unfold OMA.S_mo_464279.thickness
  rw [Finset.sup_le_iff]
  constructor
  · intro h j
    by_cases hj : p572_c S j = 0
    · omega
    · have h1 := h j (by
        rw [Polynomial.mem_support_iff, p572_coeff]
        exact_mod_cast hj)
      rw [p572_coeff, Int.natAbs_natCast] at h1
      exact h1
  · intro h j _
    rw [p572_coeff, Int.natAbs_natCast]
    exact h j

theorem p572_c_le_thick (S : Finset ℕ) (j : ℕ) : p572_c S j ≤ OMA.S_mo_464279.thickness (OMA.S_mo_464279.poly S) :=
  (p572_le_iff S (OMA.S_mo_464279.thickness (OMA.S_mo_464279.poly S))).mp (le_refl _) j

theorem p572_c_le_card (S : Finset ℕ) (j : ℕ) : p572_c S j ≤ S.card :=
  Finset.card_filter_le S _

theorem p572_c_eq_card (S : Finset ℕ) (j : ℕ) : p572_c S j = S.card ↔ ∀ x ∈ S, x ≤ j ∧ j - x ∈ S :=
  Finset.card_filter_eq_iff

theorem p572_thick_le_card (S : Finset ℕ) : OMA.S_mo_464279.thickness (OMA.S_mo_464279.poly S) ≤ S.card :=
  (p572_le_iff S S.card).mpr (p572_c_le_card S)

theorem p572_thick_eq_card (S : Finset ℕ) (h1 : 1 ≤ S.card) :
    OMA.S_mo_464279.thickness (OMA.S_mo_464279.poly S) = S.card ↔ ∃ j, ∀ x ∈ S, x ≤ j ∧ j - x ∈ S := by
  constructor
  · intro h
    by_contra hc
    have h2 : OMA.S_mo_464279.thickness (OMA.S_mo_464279.poly S) ≤ S.card - 1 := by
      rw [p572_le_iff]
      intro j
      have h3 := p572_c_le_card S j
      have h4 : p572_c S j ≠ S.card := fun e => hc ⟨j, (p572_c_eq_card S j).mp e⟩
      omega
    omega
  · rintro ⟨j, hj⟩
    have h2 := (p572_c_eq_card S j).mpr hj
    have h3 := p572_c_le_thick S j
    have h4 := p572_thick_le_card S
    omega

-- MODULE 1: finite sets: range (n + 1) with at most two holes
theorem p572_mem (n a b x : ℕ) : x ∈ Finset.range (n + 1) \ ({a, b} : Finset ℕ) ↔ (x ≤ n ∧ x ≠ a ∧ x ≠ b) := by
  simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem p572_card_one (n a : ℕ) (ha : a ≤ n) : (Finset.range (n + 1) \ ({a, a} : Finset ℕ)).card = n := by
  rw [Finset.pair_eq_singleton,
    Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega))),
    Finset.card_range, Finset.card_singleton]
  omega

theorem p572_card_two (n a b : ℕ) (hab : a < b) (hb : b ≤ n) :
    (Finset.range (n + 1) \ ({a, b} : Finset ℕ)).card = n - 1 := by
  have hs : ({a, b} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    omega
  rw [Finset.card_sdiff_of_subset hs, Finset.card_range, Finset.card_pair (by omega)]
  omega

theorem p572_struct (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range (n + 1)) (hc : n ≤ S.card + 1) :
    S = Finset.range (n + 1) ∨ ∃ a b, a ≤ b ∧ b ≤ n ∧ S = Finset.range (n + 1) \ ({a, b} : Finset ℕ) := by
  have e : Finset.range (n + 1) \ (Finset.range (n + 1) \ S) = S := Finset.sdiff_sdiff_eq_self hS
  have hH : (Finset.range (n + 1) \ S).card = n + 1 - S.card := by
    rw [Finset.card_sdiff_of_subset hS, Finset.card_range]
  have hmem : ∀ x ∈ Finset.range (n + 1) \ S, x ≤ n := by
    intro x hx
    have h1 := (Finset.mem_sdiff.mp hx).1
    rw [Finset.mem_range] at h1
    omega
  have h3 : (Finset.range (n + 1) \ S).card = 0 ∨ (Finset.range (n + 1) \ S).card = 1 ∨
      (Finset.range (n + 1) \ S).card = 2 := by omega
  rcases h3 with h | h | h
  · left
    rw [Finset.card_eq_zero] at h
    rw [h, Finset.sdiff_empty] at e
    exact e.symm
  · right
    obtain ⟨m, hm⟩ := Finset.card_eq_one.mp h
    refine ⟨m, m, le_refl _, hmem m (by rw [hm]; exact Finset.mem_singleton_self m), ?_⟩
    rw [Finset.pair_eq_singleton, ← hm]
    exact e.symm
  · right
    obtain ⟨x, y, hxy, hH2⟩ := Finset.card_eq_two.mp h
    have hx := hmem x (by rw [hH2]; exact Finset.mem_insert_self x _)
    have hy := hmem y (by rw [hH2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    rcases Nat.le_total x y with hle | hle
    · exact ⟨x, y, hle, hy, by rw [← hH2]; exact e.symm⟩
    · exact ⟨y, x, hle, hx, by rw [Finset.pair_comm, ← hH2]; exact e.symm⟩

theorem p572_inj (n a b a' b' : ℕ) (hab : a ≤ b) (hb : b ≤ n) (hab' : a' ≤ b') (hb' : b' ≤ n)
    (h : Finset.range (n + 1) \ ({a, b} : Finset ℕ) = Finset.range (n + 1) \ ({a', b'} : Finset ℕ)) :
    a = a' ∧ b = b' := by
  have key : ∀ x, (x ≤ n ∧ x ≠ a ∧ x ≠ b) ↔ (x ≤ n ∧ x ≠ a' ∧ x ≠ b') := by
    intro x
    rw [← p572_mem, ← p572_mem, h]
  have k1 := key a
  have k2 := key b
  have k3 := key a'
  have k4 := key b'
  omega

theorem p572_full (n : ℕ) : n + 1 ≤ OMA.S_mo_464279.thickness (OMA.S_mo_464279.poly (Finset.range (n + 1))) := by
  have h := (p572_c_eq_card (Finset.range (n + 1)) n).mpr (by
    intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega)
  have h2 := p572_c_le_thick (Finset.range (n + 1)) n
  rw [Finset.card_range] at h
  omega

theorem p572_one_lower (n m : ℕ) :
    n - 1 ≤ OMA.S_mo_464279.thickness (OMA.S_mo_464279.poly (Finset.range (n + 1) \ ({m, m} : Finset ℕ))) := by
  have h2 := p572_c_le_thick (Finset.range (n + 1) \ ({m, m} : Finset ℕ)) n
  have h3 : (Finset.range (n + 1) \ ({m, n - m} : Finset ℕ)).card
      ≤ p572_c (Finset.range (n + 1) \ ({m, m} : Finset ℕ)) n := by
    unfold p572_c
    apply Finset.card_le_card
    intro x hx
    rw [p572_mem] at hx
    simp only [Finset.mem_filter, p572_mem]
    omega
  have h4 := Finset.le_card_sdiff ({m, n - m} : Finset ℕ) (Finset.range (n + 1))
  have h5 : ({m, n - m} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  rw [Finset.card_range] at h4
  omega

-- MODULE 2: the arithmetic of symmetric hole pairs (weakest step, tested first)
theorem p572_sym_one (n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ n) :
    (∃ j, ∀ x, x ≤ n → x ≠ m → (x ≤ j ∧ j - x ≤ n ∧ j - x ≠ m)) ↔ (m = 0 ∨ m = n ∨ 2 * m = n) := by
  constructor
  · rintro ⟨j, h⟩
    by_contra hc
    have h0 := h 0 (by omega) (by omega)
    have h1 := h n (by omega) (by omega)
    have hj : j = n := by omega
    subst hj
    have h2 := h (j - m) (by omega) (by omega)
    omega
  · rintro (h | h | h)
    · exact ⟨n + 1, fun x h1 h2 => by omega⟩
    · exact ⟨n - 1, fun x h1 h2 => by omega⟩
    · exact ⟨n, fun x h1 h2 => by omega⟩

theorem p572_sym_two_fwd (n a b j : ℕ) (hn : 2 ≤ n) (hab : a < b) (hb : b ≤ n)
    (h : ∀ x, x ≤ n → x ≠ a → x ≠ b → (x ≤ j ∧ j - x ≤ n ∧ j - x ≠ a ∧ j - x ≠ b)) :
    a + b = n ∨ (a = 0 ∧ b = 1) ∨ (a + 1 = n ∧ b = n) ∨ (a = 0 ∧ 2 * b = n + 1) ∨ (b = n ∧ 2 * a + 1 = n) := by
  by_cases ha : a = 0
  · by_cases hbn : b = n
    · omega
    · by_cases hb1 : b = 1
      · omega
      · have h1 := h 1 (by omega) (by omega) (by omega)
        have h2 := h n (by omega) (by omega) (by omega)
        have hj : j = n + 1 := by omega
        subst hj
        by_cases e : n + 1 - b = b
        · omega
        · have h3 := h (n + 1 - b) (by omega) (by omega) e
          omega
  · by_cases hbn : b = n
    · by_cases ha1 : a + 1 = n
      · omega
      · have h1 := h 0 (by omega) (by omega) (by omega)
        have h2 := h (n - 1) (by omega) (by omega) (by omega)
        have hj : j = n - 1 := by omega
        subst hj
        by_cases e : n - 1 - a = a
        · omega
        · have h3 := h (n - 1 - a) (by omega) e (by omega)
          omega
    · have h1 := h 0 (by omega) (by omega) (by omega)
      have h2 := h n (by omega) (by omega) (by omega)
      have hj : j = n := by omega
      subst hj
      by_cases e1 : j - a = b
      · omega
      · by_cases e2 : j - a = a
        · have h4 := h (j - b) (by omega) (by omega) (by omega)
          omega
        · have h3 := h (j - a) (by omega) e2 e1
          omega

theorem p572_sym_two_bwd (n a b : ℕ) (hn : 2 ≤ n) (hab : a < b) (hb : b ≤ n)
    (hc : a + b = n ∨ (a = 0 ∧ b = 1) ∨ (a + 1 = n ∧ b = n) ∨ (a = 0 ∧ 2 * b = n + 1) ∨ (b = n ∧ 2 * a + 1 = n)) :
    ∃ j, ∀ x, x ≤ n → x ≠ a → x ≠ b → (x ≤ j ∧ j - x ≤ n ∧ j - x ≠ a ∧ j - x ≠ b) := by
  rcases hc with h | h | h | h | h
  · exact ⟨n, fun x h1 h2 h3 => by omega⟩
  · exact ⟨n + 2, fun x h1 h2 h3 => by omega⟩
  · exact ⟨n - 2, fun x h1 h2 h3 => by omega⟩
  · exact ⟨n + 1, fun x h1 h2 h3 => by omega⟩
  · exact ⟨n - 1, fun x h1 h2 h3 => by omega⟩

-- MODULE 3: classification of the hole pairs and the counting
theorem p572_K1 (n a b : ℕ) (hn : 1 ≤ n) (hab : a ≤ b) (hb : b ≤ n) :
    OMA.S_mo_464279.thickness (OMA.S_mo_464279.poly (Finset.range (n + 1) \ ({a, b} : Finset ℕ))) = n ↔
      (a = b ∧ (a = 0 ∨ a = n ∨ 2 * a = n)) := by
  by_cases e : a = b
  · subst e
    have hc := p572_card_one n a hb
    have h1 := p572_thick_eq_card (Finset.range (n + 1) \ ({a, a} : Finset ℕ)) (by omega)
    rw [hc] at h1
    rw [h1]
    have h2 := p572_sym_one n a hn hb
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨rfl, h2.mp ⟨j, fun x hx1 hx2 => ?_⟩⟩
      have h3 := hj x ((p572_mem n a a x).mpr ⟨hx1, hx2, hx2⟩)
      rw [p572_mem] at h3
      omega
    · rintro ⟨_, h3⟩
      obtain ⟨j, hj⟩ := h2.mpr h3
      refine ⟨j, fun x hx => ?_⟩
      rw [p572_mem] at hx ⊢
      have h4 := hj x hx.1 hx.2.1
      omega
  · have hc := p572_card_two n a b (by omega) hb
    have h1 := p572_thick_le_card (Finset.range (n + 1) \ ({a, b} : Finset ℕ))
    constructor
    · intro h
      omega
    · rintro ⟨h, _⟩
      exact absurd h e

theorem p572_K2 (n a b : ℕ) (hn : 2 ≤ n) (hab : a ≤ b) (hb : b ≤ n) :
    OMA.S_mo_464279.thickness (OMA.S_mo_464279.poly (Finset.range (n + 1) \ ({a, b} : Finset ℕ))) = n - 1 ↔
      ((a = b ∧ 0 < a ∧ a < n ∧ 2 * a ≠ n) ∨ (a < b ∧ (a + b = n ∨ (a = 0 ∧ b = 1) ∨ (a + 1 = n ∧ b = n) ∨
        (a = 0 ∧ 2 * b = n + 1) ∨ (b = n ∧ 2 * a + 1 = n)))) := by
  by_cases e : a = b
  · subst e
    have k1 := p572_K1 n a a (by omega) hab hb
    have lo := p572_one_lower n a
    have hi := p572_thick_le_card (Finset.range (n + 1) \ ({a, a} : Finset ℕ))
    rw [p572_card_one n a hb] at hi
    constructor
    · intro h
      left
      refine ⟨rfl, ?_⟩
      by_contra hcon
      have h5 := k1.mpr ⟨rfl, by omega⟩
      omega
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · by_contra hcon
        have h5 := (k1.mp (by omega)).2
        omega
      · omega
  · have hlt : a < b := by omega
    have hc := p572_card_two n a b hlt hb
    have h1 := p572_thick_eq_card (Finset.range (n + 1) \ ({a, b} : Finset ℕ)) (by omega)
    rw [hc] at h1
    rw [h1]
    constructor
    · rintro ⟨j, hj⟩
      right
      refine ⟨hlt, p572_sym_two_fwd n a b j hn hlt hb (fun x h1 h2 h3 => ?_)⟩
      have h4 := hj x ((p572_mem n a b x).mpr ⟨h1, h2, h3⟩)
      rw [p572_mem] at h4
      omega
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact absurd h e
      · obtain ⟨j, hj⟩ := p572_sym_two_bwd n a b hn hlt hb h
        refine ⟨j, fun x hx => ?_⟩
        rw [p572_mem] at hx ⊢
        have h4 := hj x hx.1 hx.2.1 hx.2.2
        omega

theorem p572_holes (n k : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range (n + 1)) (hk1 : n ≤ k + 1) (hk2 : k ≤ n)
    (h : OMA.S_mo_464279.thickness (OMA.S_mo_464279.poly S) = k) :
    ∃ a b, a ≤ b ∧ b ≤ n ∧ S = Finset.range (n + 1) \ ({a, b} : Finset ℕ) := by
  have h1 := p572_thick_le_card S
  rcases p572_struct n S hS (by omega) with e | e
  · exfalso
    subst e
    have h2 := p572_full n
    omega
  · exact e

theorem p572_count (n k : ℕ) (P : Finset (ℕ × ℕ)) (hk1 : n ≤ k + 1) (hk2 : k ≤ n)
    (hP : ∀ a b, (a, b) ∈ P ↔ (a ≤ b ∧ b ≤ n ∧
      OMA.S_mo_464279.thickness (OMA.S_mo_464279.poly (Finset.range (n + 1) \ ({a, b} : Finset ℕ))) = k)) :
    OMA.S_mo_464279.T n k = P.card := by
  unfold OMA.S_mo_464279.T
  have hinj : Set.InjOn (fun p : ℕ × ℕ => Finset.range (n + 1) \ ({p.1, p.2} : Finset ℕ)) (P : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' heq
    have h1 := (hP a b).mp (Finset.mem_coe.mp hp)
    have h2 := (hP a' b').mp (Finset.mem_coe.mp hp')
    have h3 := p572_inj n a b a' b' h1.1 h1.2.1 h2.1 h2.2.1 heq
    rw [Prod.mk.injEq]
    exact h3
  rw [← Finset.card_image_of_injOn hinj]
  apply congrArg Finset.card
  ext S
  rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
  constructor
  · rintro ⟨hS, hM⟩
    obtain ⟨a, b, hab, hb, rfl⟩ := p572_holes n k S hS hk1 hk2 hM
    exact ⟨(a, b), (hP a b).mpr ⟨hab, hb, hM⟩, rfl⟩
  · rintro ⟨⟨a, b⟩, hp, rfl⟩
    have h1 := (hP a b).mp hp
    exact ⟨Finset.sdiff_subset, h1.2.2⟩

theorem p572_count1 (n : ℕ) (hn : 1 ≤ n) (P : Finset (ℕ × ℕ))
    (hP : ∀ a b, (a, b) ∈ P ↔ (a ≤ b ∧ b ≤ n ∧ (a = b ∧ (a = 0 ∨ a = n ∨ 2 * a = n)))) :
    OMA.S_mo_464279.T n n = P.card :=
  p572_count n n P (by omega) (le_refl n) (fun a b => by
    rw [hP a b]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (p572_K1 n a b hn h1 h2).mpr h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (p572_K1 n a b hn h1 h2).mp h3⟩)

theorem p572_count2 (n : ℕ) (hn : 2 ≤ n) (P : Finset (ℕ × ℕ))
    (hP : ∀ a b, (a, b) ∈ P ↔ (a ≤ b ∧ b ≤ n ∧
      ((a = b ∧ 0 < a ∧ a < n ∧ 2 * a ≠ n) ∨ (a < b ∧ (a + b = n ∨ (a = 0 ∧ b = 1) ∨ (a + 1 = n ∧ b = n) ∨
        (a = 0 ∧ 2 * b = n + 1) ∨ (b = n ∧ 2 * a + 1 = n)))))) :
    OMA.S_mo_464279.T n (n - 1) = P.card :=
  p572_count n (n - 1) P (by omega) (by omega) (fun a b => by
    rw [hP a b]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (p572_K2 n a b hn h1 h2).mpr h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (p572_K2 n a b hn h1 h2).mp h3⟩)

-- MODULE 4: the explicit sets of hole pairs and their cardinalities
theorem p572_T1_even (t : ℕ) (ht : 1 ≤ t) : OMA.S_mo_464279.T (2 * t) (2 * t) = 3 := by
  rw [p572_count1 (2 * t) (by omega) ({(0, 0), (2 * t, 2 * t), (t, t)} : Finset (ℕ × ℕ)) (by
    intro a b
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega)]
  rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_singleton, Prod.mk.injEq]
      omega),
    Finset.card_singleton]

theorem p572_T1_odd (t : ℕ) : OMA.S_mo_464279.T (2 * t + 1) (2 * t + 1) = 2 := by
  rw [p572_count1 (2 * t + 1) (by omega) ({(0, 0), (2 * t + 1, 2 * t + 1)} : Finset (ℕ × ℕ)) (by
    intro a b
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega)]
  rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_singleton, Prod.mk.injEq]
      omega),
    Finset.card_singleton]

def p572_A (lo hi t : ℕ) : Finset (ℕ × ℕ) := ((Finset.Ioo lo hi).erase t).image (fun m : ℕ => (m, m))

def p572_B (lo hi s : ℕ) : Finset (ℕ × ℕ) := (Finset.Ico lo hi).image (fun m : ℕ => (m, s - m))

theorem p572_mem_A (lo hi t a b : ℕ) : (a, b) ∈ p572_A lo hi t ↔ (a = b ∧ a ≠ t ∧ lo < a ∧ a < hi) := by
  unfold p572_A
  rw [Finset.mem_image]
  constructor
  · rintro ⟨m, hm, he⟩
    rw [Finset.mem_erase, Finset.mem_Ioo] at hm
    rw [Prod.mk.injEq] at he
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨a, ?_, ?_⟩
    · rw [Finset.mem_erase, Finset.mem_Ioo]
      exact ⟨h2, h3, h4⟩
    · rw [Prod.mk.injEq]
      exact ⟨rfl, h1⟩

theorem p572_mem_B (lo hi s a b : ℕ) : (a, b) ∈ p572_B lo hi s ↔ (b = s - a ∧ lo ≤ a ∧ a < hi) := by
  unfold p572_B
  rw [Finset.mem_image]
  constructor
  · rintro ⟨m, hm, he⟩
    rw [Finset.mem_Ico] at hm
    rw [Prod.mk.injEq] at he
    omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨a, ?_, ?_⟩
    · rw [Finset.mem_Ico]
      exact ⟨h2, h3⟩
    · rw [Prod.mk.injEq]
      exact ⟨rfl, h1.symm⟩

theorem p572_card_A (lo hi t : ℕ) (h1 : lo < t) (h2 : t < hi) : (p572_A lo hi t).card = hi - lo - 2 := by
  unfold p572_A
  rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.injEq _ _ _ _ ▸ h).1),
    Finset.card_erase_of_mem (Finset.mem_Ioo.mpr ⟨h1, h2⟩), Nat.card_Ioo]
  omega

theorem p572_card_A' (lo hi t : ℕ) (h2 : hi ≤ t) : (p572_A lo hi t).card = hi - lo - 1 := by
  unfold p572_A
  rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.injEq _ _ _ _ ▸ h).1),
    Finset.erase_eq_of_notMem (by rw [Finset.mem_Ioo]; omega), Nat.card_Ioo]

theorem p572_card_B (lo hi s : ℕ) : (p572_B lo hi s).card = hi - lo := by
  unfold p572_B
  rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.injEq _ _ _ _ ▸ h).1), Nat.card_Ico]

theorem p572_T2_even (t : ℕ) (ht : 1 ≤ t) : OMA.S_mo_464279.T (2 * t) (2 * t - 1) = 3 * t := by
  rw [p572_count2 (2 * t) (by omega)
    ((p572_A 0 (2 * t) t ∪ p572_B 1 t (2 * t)) ∪ ({(0, 1), (2 * t - 1, 2 * t), (0, 2 * t)} : Finset (ℕ × ℕ))) (by
    intro a b
    simp only [Finset.mem_union, p572_mem_A, p572_mem_B, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega)]
  rw [Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_union, p572_mem_A, p572_mem_B, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at h1 h2
      omega),
    Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [p572_mem_A, p572_mem_B] at h1 h2
      omega),
    p572_card_A 0 (2 * t) t (by omega) (by omega), p572_card_B,
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_singleton, Prod.mk.injEq]
      omega),
    Finset.card_singleton]
  omega

theorem p572_T2_odd (t : ℕ) (ht : 1 ≤ t) : OMA.S_mo_464279.T (2 * t + 1) (2 * t + 1 - 1) = 3 * t + 5 := by
  rw [p572_count2 (2 * t + 1) (by omega)
    ((p572_A 0 (2 * t + 1) (2 * t + 1) ∪ p572_B 1 (t + 1) (2 * t + 1)) ∪
      ({(0, 1), (2 * t, 2 * t + 1), (0, 2 * t + 1), (0, t + 1), (t, 2 * t + 1)} : Finset (ℕ × ℕ))) (by
    intro a b
    simp only [Finset.mem_union, p572_mem_A, p572_mem_B, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega)]
  rw [Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_union, p572_mem_A, p572_mem_B, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at h1 h2
      omega),
    Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [p572_mem_A, p572_mem_B] at h1 h2
      omega),
    p572_card_A' 0 (2 * t + 1) (2 * t + 1) (le_refl _), p572_card_B,
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_singleton, Prod.mk.injEq]
      omega),
    Finset.card_singleton]
  omega

end Mo464279Corrected

open OMA.S_mo_464279 Mo464279Corrected Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_464279.main := by
  constructor
  · intro n hn
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [if_pos (Nat.even_iff.mpr (by omega))]
      exact p572_T1_even t (by omega)
    · rw [if_neg (fun h => by have h2 := Nat.even_iff.mp h; omega)]
      exact p572_T1_odd t
  · intro n hn
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [if_pos (Nat.even_iff.mpr (by omega)), p572_T2_even t (by omega)]
      omega
    · rw [if_neg (fun h => by have h2 := Nat.even_iff.mp h; omega), p572_T2_odd t (by omega)]
      omega
