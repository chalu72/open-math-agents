import OMAStatements.S_mo_406762

import Mathlib

/-!
# MO 406762: Σ_{τ ⊢ r} d(τ)² ∏ (N + c(u)) = r! N^r for every r

Elementary proof (no RSK, no Schur–Weyl). A partition t with at most k rows is encoded by the k-set
S = {t_i + k − 1 − i}; adding a cell replaces some l ∈ S by l + 1 ∉ S. With vd(S) = ∏_{b<a∈S} (a − b), the hook
product of t is ∏ a! / vd(S), so dim t = F(S) = r! vd(S) / ∏ a!. Lagrange interpolation gives the branching rules
Σ_up F(S⁺)(M + l) = (r + 1)(M + k − 1) F(S) and Σ_down F(S⁻) = F(S), and the content product P satisfies
P(S⁺) = (M + l) P(S). Induction on the size j ≤ k then gives Σ_S F(S)² P(S)(M) = j! (M + k − 1)^j; take k = r and
M = N − r + 1.
-/

namespace Mo406762Corrected
open OMA.S_mo_406762

-- MODULE 0: definitions of the set model
def p477_T (k s B : ℕ) : Finset (Finset ℕ) :=
  (Finset.powersetCard k (Finset.range B)).filter (fun T => ∑ x ∈ T, x = s)

def p477_S : ℕ → List ℕ → Finset ℕ
  | k, [] => Finset.range k
  | 0, _ :: _ => ∅
  | k + 1, a :: t => insert (a + k) (p477_S k t)

def p477_ok : ℕ → List ℕ → Prop
  | _, [] => True
  | m, a :: t => 0 < a ∧ a ≤ m ∧ p477_ok a t

def p477_vd (S : Finset ℕ) : ℚ := ∏ a ∈ S, ∏ b ∈ S, if b < a then ((a : ℚ) - (b : ℚ)) else 1

def p477_F (S : Finset ℕ) : ℚ :=
  (((∑ x ∈ S, x) - S.card.choose 2).factorial : ℚ) * p477_vd S / ∏ a ∈ S, (a.factorial : ℚ)

def p477_P (S : Finset ℕ) (M : ℚ) : ℚ :=
  ∏ a ∈ S, ∏ m ∈ Finset.Ico (S.filter (fun z => z < a)).card a, (M + (m : ℚ))

def p477_ru (S : Finset ℕ) (l : ℕ) : ℚ := ∏ b ∈ S.erase l, ((l : ℚ) + 1 - (b : ℚ)) / ((l : ℚ) - (b : ℚ))

def p477_rd (S : Finset ℕ) (l : ℕ) : ℚ := ∏ b ∈ S.erase l, ((l : ℚ) - 1 - (b : ℚ)) / ((l : ℚ) - (b : ℚ))

def p477_mv (S : Finset ℕ) (l : ℕ) : Finset ℕ := insert (l + 1) (S.erase l)

def p477_dn (S : Finset ℕ) (l : ℕ) : Finset ℕ := insert (l - 1) (S.erase l)

-- MODULE 1: Lagrange sums U1, U2, D
noncomputable def p477_nd (w : ℕ → ℚ) (S : Finset ℕ) : Polynomial ℚ := ∏ a ∈ S, (Polynomial.X - Polynomial.C (w a))

theorem p477_nd_eval (w : ℕ → ℚ) (S : Finset ℕ) (x : ℚ) : (p477_nd w S).eval x = ∏ a ∈ S, (x - w a) := by
  rw [p477_nd, Polynomial.eval_prod]
  exact Finset.prod_congr rfl (fun a _ => by rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C])

theorem p477_top (w : ℕ → ℚ) (S : Finset ℕ) :
    (∀ j, S.card + 2 < j → ((Polynomial.X : Polynomial ℚ) ^ 2 * p477_nd w S).coeff j = 0) ∧
    ((Polynomial.X : Polynomial ℚ) ^ 2 * p477_nd w S).coeff (S.card + 2) = 1 ∧
    ((Polynomial.X : Polynomial ℚ) ^ 2 * p477_nd w S).coeff (S.card + 1) = - ∑ a ∈ S, w a := by
  induction S using Finset.induction_on with
  | empty =>
    rw [p477_nd, Finset.prod_empty, mul_one, Finset.card_empty, Finset.sum_empty, neg_zero]
    refine ⟨fun j hj => ?_, ?_, ?_⟩
    · rw [Polynomial.coeff_X_pow, if_neg (by omega)]
    · rw [Polynomial.coeff_X_pow, if_pos rfl]
    · rw [Polynomial.coeff_X_pow, if_neg (by omega)]
  | insert b S hb ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have e : (Polynomial.X : Polynomial ℚ) ^ 2 * p477_nd w (insert b S)
        = ((Polynomial.X : Polynomial ℚ) ^ 2 * p477_nd w S) * (Polynomial.X - Polynomial.C (w b)) := by
      rw [p477_nd, p477_nd, Finset.prod_insert hb]; ring
    rw [e, Finset.card_insert_of_notMem hb, Finset.sum_insert hb]
    refine ⟨fun j hj => ?_, ?_, ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [Polynomial.coeff_mul_X_sub_C, h1 i (by omega), h1 (i + 1) (by omega)]; ring
    · rw [show S.card + 1 + 2 = (S.card + 2) + 1 from rfl, Polynomial.coeff_mul_X_sub_C, h2, h1 _ (by omega)]; ring
    · rw [show S.card + 1 + 1 = (S.card + 1) + 1 from rfl, Polynomial.coeff_mul_X_sub_C, h3, h2]; ring

theorem p477_pair (S : Finset ℕ) :
    ((Polynomial.X : Polynomial ℚ) ^ 2 * p477_nd (fun a => (a : ℚ) + 1) S).coeff S.card
      - ((Polynomial.X : Polynomial ℚ) ^ 2 * p477_nd (fun a => (a : ℚ)) S).coeff S.card
      = ((S.card : ℚ) - 1) * (∑ a ∈ S, (a : ℚ)) + (S.card : ℚ) * ((S.card : ℚ) - 1) / 2 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [p477_nd, p477_nd, Finset.prod_empty, Finset.prod_empty, Finset.card_empty, Finset.sum_empty, sub_self, Nat.cast_zero]
    ring
  | insert b S hb ih =>
    obtain ⟨-, -, b3⟩ := p477_top (fun a => (a : ℚ) + 1) S
    obtain ⟨-, -, a3⟩ := p477_top (fun a => (a : ℚ)) S
    have e1 : (Polynomial.X : Polynomial ℚ) ^ 2 * p477_nd (fun a => (a : ℚ) + 1) (insert b S)
        = ((Polynomial.X : Polynomial ℚ) ^ 2 * p477_nd (fun a => (a : ℚ) + 1) S)
          * (Polynomial.X - Polynomial.C ((b : ℚ) + 1)) := by
      rw [p477_nd, p477_nd, Finset.prod_insert hb]; ring
    have e2 : (Polynomial.X : Polynomial ℚ) ^ 2 * p477_nd (fun a => (a : ℚ)) (insert b S)
        = ((Polynomial.X : Polynomial ℚ) ^ 2 * p477_nd (fun a => (a : ℚ)) S) * (Polynomial.X - Polynomial.C (b : ℚ)) := by
      rw [p477_nd, p477_nd, Finset.prod_insert hb]; ring
    have hs : ∑ a ∈ S, ((a : ℚ) + 1) = ∑ a ∈ S, (a : ℚ) + (S.card : ℚ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [e1, e2, Finset.card_insert_of_notMem hb, Finset.sum_insert hb, Polynomial.coeff_mul_X_sub_C,
      Polynomial.coeff_mul_X_sub_C, b3, a3, hs, Nat.cast_add, Nat.cast_one]
    linear_combination ih

theorem p477_c2 (P : Polynomial ℚ) (m : ℕ) :
    P.coeff m = ((Polynomial.X : Polynomial ℚ) ^ 2 * P).coeff (m + 2) :=
  (Polynomial.coeff_X_pow_mul P 2 m).symm

theorem p477_lag (S : Finset ℕ) (P : Polynomial ℚ) (hdeg : ∀ m, S.card ≤ m → P.coeff m = 0) :
    P.coeff (S.card - 1) = ∑ l ∈ S, P.eval (l : ℚ) / ∏ b ∈ S.erase l, ((l : ℚ) - (b : ℚ)) :=
  Lagrange.coeff_eq_sum (v := fun a : ℕ => (a : ℚ)) (Nat.cast_injective.injOn)
    ((Polynomial.degree_lt_iff_coeff_zero P S.card).mpr hdeg)

theorem p477_U2 (S : Finset ℕ) : ∑ l ∈ S, p477_ru S l = (S.card : ℚ) := by
  rcases Finset.eq_empty_or_nonempty S with rfl | hne
  · rw [Finset.sum_empty, Finset.card_empty, Nat.cast_zero]
  have hk : 0 < S.card := Finset.card_pos.mpr hne
  obtain ⟨b1, b2, b3⟩ := p477_top (fun a => (a : ℚ) - 1) S
  obtain ⟨a1, a2, a3⟩ := p477_top (fun a => (a : ℚ)) S
  have key := p477_lag S (p477_nd (fun a => (a : ℚ) - 1) S - p477_nd (fun a => (a : ℚ)) S) (by
    intro m hm
    rw [p477_c2, mul_sub, Polynomial.coeff_sub]
    rcases Nat.eq_or_lt_of_le hm with h | h
    · rw [← h, b2, a2, sub_self]
    · rw [b1 _ (by omega), a1 _ (by omega), sub_self])
  have hs : ∑ a ∈ S, ((a : ℚ) - 1) = ∑ a ∈ S, (a : ℚ) - (S.card : ℚ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [p477_c2, mul_sub, Polynomial.coeff_sub, show S.card - 1 + 2 = S.card + 1 by omega, b3, a3, hs] at key
  have hterm : ∀ l ∈ S, (p477_nd (fun a => (a : ℚ) - 1) S - p477_nd (fun a => (a : ℚ)) S).eval (l : ℚ)
      / ∏ b ∈ S.erase l, ((l : ℚ) - (b : ℚ)) = p477_ru S l := by
    intro l hl
    rw [Polynomial.eval_sub, p477_nd_eval, p477_nd_eval, Finset.prod_eq_zero (f := fun a : ℕ => (l : ℚ) - (a : ℚ)) hl (sub_self (l : ℚ)), sub_zero,
      ← Finset.mul_prod_erase S _ hl, p477_ru, Finset.prod_div_distrib]
    congr 1
    rw [show (l : ℚ) - ((l : ℚ) - 1) = 1 by ring, one_mul]
    exact Finset.prod_congr rfl (fun b _ => by ring)
  rw [Finset.sum_congr rfl hterm] at key
  linear_combination (-1 : ℚ) * key

theorem p477_U1 (S : Finset ℕ) (h0 : 0 ∈ S) : ∑ l ∈ S, p477_ru S l / ((l : ℚ) + 1) = 1 := by
  have hk : 0 < S.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hc : (S.erase 0).card = S.card - 1 := Finset.card_erase_of_mem h0
  obtain ⟨b1, b2, -⟩ := p477_top (fun a => (a : ℚ) - 1) (S.erase 0)
  have key := p477_lag S (p477_nd (fun a => (a : ℚ) - 1) (S.erase 0)) (by
    intro m hm
    rw [p477_c2]
    exact b1 _ (by omega))
  rw [p477_c2, show S.card - 1 + 2 = (S.erase 0).card + 2 by omega, b2] at key
  have hterm : ∀ l ∈ S, (p477_nd (fun a => (a : ℚ) - 1) (S.erase 0)).eval (l : ℚ)
      / ∏ b ∈ S.erase l, ((l : ℚ) - (b : ℚ)) = p477_ru S l / ((l : ℚ) + 1) := by
    intro l hl
    have hl1 : (l : ℚ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero l
    have h2 : ((l : ℚ) + 1) * ∏ a ∈ S.erase 0, ((l : ℚ) - ((a : ℚ) - 1)) = ∏ b ∈ S.erase l, ((l : ℚ) + 1 - (b : ℚ)) := by
      have e1 := Finset.mul_prod_erase S (fun a : ℕ => (l : ℚ) - ((a : ℚ) - 1)) h0
      have e2 := Finset.mul_prod_erase S (fun a : ℕ => (l : ℚ) - ((a : ℚ) - 1)) hl
      have e3 : ∏ b ∈ S.erase l, ((l : ℚ) + 1 - (b : ℚ)) = ∏ b ∈ S.erase l, ((l : ℚ) - ((b : ℚ) - 1)) :=
        Finset.prod_congr rfl (fun b _ => by ring)
      rw [e3]
      simp only [Nat.cast_zero] at e1
      linear_combination e1 - e2
    rw [p477_nd_eval, p477_ru, Finset.prod_div_distrib, ← h2, mul_div_assoc, mul_div_cancel_left₀ _ hl1]
  rw [Finset.sum_congr rfl hterm] at key
  exact key.symm

theorem p477_D (S : Finset ℕ) :
    ∑ l ∈ S, (l : ℚ) * p477_rd S l = ((∑ x ∈ S, x : ℕ) : ℚ) - (S.card.choose 2 : ℚ) := by
  rcases Finset.eq_empty_or_nonempty S with rfl | hne
  · rw [Finset.sum_empty, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, Nat.choose_zero_succ, Nat.cast_zero, sub_zero]
  have hk : 0 < S.card := Finset.card_pos.mpr hne
  obtain ⟨b1, b2, b3⟩ := p477_top (fun a => (a : ℚ) + 1) S
  obtain ⟨a1, a2, a3⟩ := p477_top (fun a => (a : ℚ)) S
  have hp := p477_pair S
  have hs : ∑ a ∈ S, ((a : ℚ) + 1) = ∑ a ∈ S, (a : ℚ) + (S.card : ℚ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hs] at b3
  have hW : ∀ m, ((Polynomial.X : Polynomial ℚ) ^ 2 * (Polynomial.X * (p477_nd (fun a => (a : ℚ) + 1) S
      - p477_nd (fun a => (a : ℚ)) S) + Polynomial.C (S.card : ℚ) * p477_nd (fun a => (a : ℚ)) S)).coeff (m + 1)
      = ((Polynomial.X : Polynomial ℚ) ^ 2 * p477_nd (fun a => (a : ℚ) + 1) S).coeff m
        - ((Polynomial.X : Polynomial ℚ) ^ 2 * p477_nd (fun a => (a : ℚ)) S).coeff m
        + (S.card : ℚ) * ((Polynomial.X : Polynomial ℚ) ^ 2 * p477_nd (fun a => (a : ℚ)) S).coeff (m + 1) := by
    intro m
    have e : (Polynomial.X : Polynomial ℚ) ^ 2 * (Polynomial.X * (p477_nd (fun a => (a : ℚ) + 1) S
        - p477_nd (fun a => (a : ℚ)) S) + Polynomial.C (S.card : ℚ) * p477_nd (fun a => (a : ℚ)) S)
        = Polynomial.X * ((Polynomial.X : Polynomial ℚ) ^ 2 * p477_nd (fun a => (a : ℚ) + 1) S
          - (Polynomial.X : Polynomial ℚ) ^ 2 * p477_nd (fun a => (a : ℚ)) S)
          + Polynomial.C (S.card : ℚ) * ((Polynomial.X : Polynomial ℚ) ^ 2 * p477_nd (fun a => (a : ℚ)) S) := by ring
    rw [e, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  have key := p477_lag S (Polynomial.X * (p477_nd (fun a => (a : ℚ) + 1) S
      - p477_nd (fun a => (a : ℚ)) S) + Polynomial.C (S.card : ℚ) * p477_nd (fun a => (a : ℚ)) S) (by
    intro m hm
    rw [p477_c2, show m + 2 = (m + 1) + 1 from rfl, hW]
    rcases Nat.eq_or_lt_of_le hm with h | h
    · rw [← h, b3, a3, a2]; ring
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
      · rw [← h', b2, a2, a1 _ (by omega)]; ring
      · rw [b1 _ (by omega), a1 _ (by omega), a1 _ (by omega)]; ring)
  rw [p477_c2, show S.card - 1 + 2 = S.card + 1 by omega, hW, a3] at key
  have hterm : ∀ l ∈ S, (Polynomial.X * (p477_nd (fun a => (a : ℚ) + 1) S
      - p477_nd (fun a => (a : ℚ)) S) + Polynomial.C (S.card : ℚ) * p477_nd (fun a => (a : ℚ)) S).eval (l : ℚ)
      / ∏ b ∈ S.erase l, ((l : ℚ) - (b : ℚ)) = - ((l : ℚ) * p477_rd S l) := by
    intro l hl
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_sub, p477_nd_eval, p477_nd_eval, Finset.prod_eq_zero (f := fun a : ℕ => (l : ℚ) - (a : ℚ)) hl (sub_self (l : ℚ)), sub_zero, mul_zero,
      add_zero, ← Finset.mul_prod_erase S _ hl, p477_rd, Finset.prod_div_distrib]
    have e3 : ∏ x ∈ S.erase l, ((l : ℚ) - 1 - (x : ℚ)) = ∏ x ∈ S.erase l, ((l : ℚ) - ((x : ℚ) + 1)) :=
      Finset.prod_congr rfl (fun b _ => by ring)
    rw [e3]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib] at key
  rw [Nat.cast_sum, Nat.cast_choose_two]
  linear_combination key - hp

-- MODULE 2: sets of naturals with given cardinality and sum
theorem p477_mem_T (k s B : ℕ) (T : Finset ℕ) :
    T ∈ p477_T k s B ↔ T ⊆ Finset.range B ∧ T.card = k ∧ ∑ x ∈ T, x = s := by
  rw [p477_T, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

theorem p477_choose_succ (k : ℕ) : (k + 1).choose 2 = k + k.choose 2 :=
  (Nat.choose_succ_succ' k 1).trans (by rw [Nat.choose_one_right])

theorem p477_lb_aux : ∀ (B k : ℕ) (T : Finset ℕ), T ⊆ Finset.range B → T.card = k →
    k.choose 2 ≤ ∑ x ∈ T, x ∧ (∑ x ∈ T, x = k.choose 2 → T = Finset.range k) := by
  intro B
  induction B with
  | zero =>
    intro k T hT hc
    have hT0 : T = ∅ := Finset.subset_empty.mp (by rw [Finset.range_zero] at hT; exact hT)
    subst hT0
    rw [Finset.card_empty] at hc
    subst hc
    exact ⟨Nat.zero_le _, fun _ => Finset.range_zero.symm⟩
  | succ B ih =>
    intro k T hT hc
    by_cases hB : B ∈ T
    · have hc' : (T.erase B).card = k - 1 := by rw [Finset.card_erase_of_mem hB, hc]
      have hk : 0 < k := by rw [← hc]; exact Finset.card_pos.mpr ⟨B, hB⟩
      have hsub : T.erase B ⊆ Finset.range B := by
        intro x hx
        have h1 := Finset.mem_erase.mp hx
        have h2 := Finset.mem_range.mp (hT h1.2)
        exact Finset.mem_range.mpr (by omega)
      obtain ⟨i1, i2⟩ := ih (k - 1) (T.erase B) hsub hc'
      have hle : k - 1 ≤ B := by
        have := Finset.card_le_card hsub
        rw [hc', Finset.card_range] at this
        exact this
      have hsum : B + ∑ x ∈ T.erase B, x = ∑ x ∈ T, x := Finset.add_sum_erase T (fun x => x) hB
      have hch : k.choose 2 = (k - 1) + (k - 1).choose 2 := by
        have := p477_choose_succ (k - 1)
        rw [show k - 1 + 1 = k by omega] at this
        exact this
      refine ⟨by omega, fun heq => ?_⟩
      have hBk : B = k - 1 := by omega
      have hT' := i2 (by omega)
      rw [← Finset.insert_erase hB, hT', hBk, ← Finset.range_add_one, show k - 1 + 1 = k by omega]
    · refine ih k T ?_ hc
      intro x hx
      have h2 := Finset.mem_range.mp (hT hx)
      have h3 : x ≠ B := fun h => hB (h ▸ hx)
      exact Finset.mem_range.mpr (by omega)

theorem p477_lb (T : Finset ℕ) : T.card.choose 2 ≤ ∑ x ∈ T, x :=
  (p477_lb_aux _ T.card T (Finset.subset_range_sup_succ T) rfl).1

theorem p477_lb_eq (T : Finset ℕ) (h : ∑ x ∈ T, x = T.card.choose 2) : T = Finset.range T.card :=
  (p477_lb_aux _ T.card T (Finset.subset_range_sup_succ T) rfl).2 h

theorem p477_sum_range (k : ℕ) : ∑ x ∈ Finset.range k, x = k.choose 2 := by
  rw [Finset.sum_range_id, Nat.choose_two_right]

theorem p477_T_zero (k B : ℕ) (hB : k ≤ B) : p477_T k (k.choose 2) B = {Finset.range k} := by
  ext T
  rw [p477_mem_T, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h2, h3⟩
    have := p477_lb_eq T (by rw [h2]; exact h3)
    rw [h2] at this
    exact this
  · intro h
    subst h
    exact ⟨Finset.range_subset_range.mpr hB, Finset.card_range k, p477_sum_range k⟩

theorem p477_mem_T' (k j B : ℕ) (hB : j + k ≤ B) (T : Finset ℕ) :
    T ∈ p477_T k (j + k.choose 2) B ↔ T.card = k ∧ ∑ x ∈ T, x = j + k.choose 2 := by
  rw [p477_mem_T]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  intro x hx
  have hc' : (T.erase x).card = k - 1 := by rw [Finset.card_erase_of_mem hx, h.1]
  have hk : 0 < k := by rw [← h.1]; exact Finset.card_pos.mpr ⟨x, hx⟩
  have hsum : x + ∑ y ∈ T.erase x, y = ∑ y ∈ T, y := Finset.add_sum_erase T (fun y => y) hx
  have hlb := p477_lb (T.erase x)
  rw [hc'] at hlb
  have hch : k.choose 2 = (k - 1) + (k - 1).choose 2 := by
    have := p477_choose_succ (k - 1)
    rw [show k - 1 + 1 = k by omega] at this
    exact this
  have h2 := h.2
  exact Finset.mem_range.mpr (by omega)

theorem p477_zero_mem (S : Finset ℕ) (k j : ℕ) (hc : S.card = k) (hs : ∑ x ∈ S, x = j + k.choose 2) (hj : j < k) :
    0 ∈ S := by
  by_contra h0
  have hpos : ∀ x ∈ S, 0 < x := fun x hx => Nat.pos_of_ne_zero (fun h => h0 (h ▸ hx))
  have hinj : Set.InjOn (fun x : ℕ => x - 1) (S : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := hpos x (Finset.mem_coe.mp hx)
    have h2 := hpos y (Finset.mem_coe.mp hy)
    have h3 : x - 1 = y - 1 := hxy
    omega
  have hcard : (S.image (fun x : ℕ => x - 1)).card = k := by rw [Finset.card_image_of_injOn hinj, hc]
  have hsum : ∑ x ∈ S.image (fun x : ℕ => x - 1), x + k = ∑ x ∈ S, x := by
    rw [Finset.sum_image hinj, ← hc, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x hx => by have := hpos x hx; omega)
  have hlb := p477_lb (S.image (fun x : ℕ => x - 1))
  rw [hcard] at hlb
  omega

theorem p477_T_succ (g : Finset ℕ → ℚ) (k s B : ℕ) :
    ∑ T ∈ p477_T (k + 1) s (B + 1), g T
      = ∑ T ∈ p477_T (k + 1) s B, g T + if B ≤ s then ∑ T ∈ p477_T k (s - B) B, g (insert B T) else 0 := by
  have hB : B ∉ Finset.range B := Finset.notMem_range_self
  have hdisj : Disjoint ((Finset.powersetCard (k + 1) (Finset.range B)).filter (fun T => ∑ x ∈ T, x = s))
      (((Finset.powersetCard k (Finset.range B)).image (insert B)).filter (fun T => ∑ x ∈ T, x = s)) := by
    rw [Finset.disjoint_left]
    intro T h1 h2
    have h3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).1
    obtain ⟨T', -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).1
    exact hB (h3 (Finset.mem_insert_self B T'))
  have hinj : Set.InjOn (insert B) ((Finset.powersetCard k (Finset.range B) : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro T1 h1 T2 h2 h12
    have n1 : B ∉ T1 := fun h => hB ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp h1)).1 h)
    have n2 : B ∉ T2 := fun h => hB ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp h2)).1 h)
    have h3 : insert B T1 = insert B T2 := h12
    rw [← Finset.erase_insert n1, h3, Finset.erase_insert n2]
  rw [p477_T, Finset.range_add_one, Finset.powersetCard_succ_insert hB, Finset.filter_union, Finset.sum_union hdisj,
    ← p477_T, Finset.sum_filter, Finset.sum_image hinj]
  congr 1
  by_cases hs : B ≤ s
  · rw [if_pos hs, p477_T, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun T hT => ?_)
    have n1 : B ∉ T := fun h => hB ((Finset.mem_powersetCard.mp hT).1 h)
    rw [Finset.sum_insert n1]
    by_cases h : ∑ x ∈ T, x = s - B
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  · rw [if_neg hs]
    refine Finset.sum_eq_zero (fun T hT => ?_)
    have n1 : B ∉ T := fun h => hB ((Finset.mem_powersetCard.mp hT).1 h)
    rw [Finset.sum_insert n1, if_neg (by omega)]

theorem p477_T_sum (g : Finset ℕ → ℚ) (k s : ℕ) : ∀ B : ℕ, ∑ T ∈ p477_T (k + 1) s B, g T
    = ∑ b ∈ Finset.range B, if b ≤ s then ∑ T ∈ p477_T k (s - b) b, g (insert b T) else 0 := by
  intro B
  induction B with
  | zero =>
    rw [Finset.sum_range_zero]
    refine Finset.sum_eq_zero (fun T hT => ?_)
    exfalso
    rw [p477_mem_T] at hT
    have := Finset.card_le_card hT.1
    rw [Finset.card_range, hT.2.1] at this
    omega
  | succ B ih => rw [p477_T_succ, ih, Finset.sum_range_succ]

-- MODULE 3: ratio formulas for F under the moves l -> l+1 and l+1 -> l
theorem p477_vd_insert (T : Finset ℕ) (x : ℕ) (hx : x ∉ T) :
    p477_vd (insert x T) = p477_vd T * ∏ b ∈ T, |(x : ℚ) - (b : ℚ)| := by
  have h1 : ∀ a ∈ T, (∏ b ∈ insert x T, if b < a then ((a : ℚ) - (b : ℚ)) else 1)
      = (if x < a then ((a : ℚ) - (x : ℚ)) else 1) * ∏ b ∈ T, if b < a then ((a : ℚ) - (b : ℚ)) else 1 :=
    fun a _ => Finset.prod_insert hx
  have E1 : ∏ b ∈ T, |(x : ℚ) - (b : ℚ)| = (∏ b ∈ T, if b < x then ((x : ℚ) - (b : ℚ)) else 1)
      * ∏ a ∈ T, if x < a then ((a : ℚ) - (x : ℚ)) else 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun b hb => ?_)
    have hne : b ≠ x := fun h => hx (h ▸ hb)
    rcases lt_or_gt_of_ne hne with h | h
    · rw [if_pos h, if_neg (by omega), mul_one, abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr h))]
    · rw [if_neg (by omega), if_pos h, one_mul, abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr h)), neg_sub]
  rw [p477_vd, Finset.prod_insert hx, Finset.prod_insert hx, if_neg (lt_irrefl x), one_mul,
    Finset.prod_congr rfl h1, Finset.prod_mul_distrib, E1, p477_vd]
  ring

theorem p477_F_insert (T : Finset ℕ) (x : ℕ) (hx : x ∉ T) :
    p477_F (insert x T) = (((x + ∑ y ∈ T, y) - (T.card + 1).choose 2).factorial : ℚ)
      * (p477_vd T * ∏ b ∈ T, |(x : ℚ) - (b : ℚ)|) / ((x.factorial : ℚ) * ∏ a ∈ T, (a.factorial : ℚ)) := by
  rw [p477_F, p477_vd_insert T x hx, Finset.sum_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]

theorem p477_abs_ratio (T : Finset ℕ) (x l : ℚ) (hl : ∀ b ∈ T, l - (b : ℚ) ≠ 0)
    (h : ∀ b ∈ T, 0 ≤ (x - (b : ℚ)) / (l - (b : ℚ))) :
    ∏ b ∈ T, |x - (b : ℚ)| = (∏ b ∈ T, |l - (b : ℚ)|) * ∏ b ∈ T, (x - (b : ℚ)) / (l - (b : ℚ)) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun b hb => ?_)
  have e : |l - (b : ℚ)| * ((x - (b : ℚ)) / (l - (b : ℚ))) = |l - (b : ℚ)| * |(x - (b : ℚ)) / (l - (b : ℚ))| := by
    rw [abs_of_nonneg (h b hb)]
  rw [e, ← abs_mul, ← mul_div_assoc, mul_div_cancel_left₀ _ (hl b hb)]

theorem p477_nn (l b : ℕ) (h : b ≠ l) : 0 ≤ ((l : ℚ) + 1 - (b : ℚ)) / ((l : ℚ) - (b : ℚ)) := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · have : (b : ℚ) + 1 ≤ (l : ℚ) := by exact_mod_cast h1
    exact div_nonneg (by linarith) (by linarith)
  · have : (l : ℚ) + 1 ≤ (b : ℚ) := by exact_mod_cast h1
    exact div_nonneg_of_nonpos (by linarith) (by linarith)

theorem p477_nn' (l b : ℕ) (h : b ≠ l + 1) : 0 ≤ ((l : ℚ) - (b : ℚ)) / ((l : ℚ) + 1 - (b : ℚ)) := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · have : (b : ℚ) ≤ (l : ℚ) := by exact_mod_cast Nat.lt_succ_iff.mp h1
    exact div_nonneg (by linarith) (by linarith)
  · have : (l : ℚ) + 1 + 1 ≤ (b : ℚ) := by exact_mod_cast h1
    exact div_nonneg_of_nonpos (by linarith) (by linarith)

theorem p477_fa_ne (T : Finset ℕ) : ∏ a ∈ T, (a.factorial : ℚ) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun a _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a))

theorem p477_F_up' (T : Finset ℕ) (l : ℕ) (h1 : l ∉ T) (h2 : l + 1 ∉ T) :
    p477_F (insert (l + 1) T) * ((l : ℚ) + 1)
      = p477_F (insert l T) * ((((l + ∑ x ∈ T, x) - (T.card + 1).choose 2 : ℕ) : ℚ) + 1)
        * ∏ b ∈ T, ((l : ℚ) + 1 - (b : ℚ)) / ((l : ℚ) - (b : ℚ)) := by
  have hlb := p477_lb (insert l T)
  rw [Finset.card_insert_of_notMem h1, Finset.sum_insert h1] at hlb
  have hne : ∀ b ∈ T, (l : ℚ) - (b : ℚ) ≠ 0 := fun b hb => sub_ne_zero.mpr (Nat.cast_injective.ne (fun h => h1 (h ▸ hb)))
  have hab := p477_abs_ratio T ((l : ℚ) + 1) (l : ℚ) hne (fun b hb => p477_nn l b (fun h => h1 (h ▸ hb)))
  have hf1 : (((l + 1 + ∑ x ∈ T, x) - (T.card + 1).choose 2).factorial : ℚ)
      = ((((l + ∑ x ∈ T, x) - (T.card + 1).choose 2 : ℕ) : ℚ) + 1) * (((l + ∑ x ∈ T, x) - (T.card + 1).choose 2).factorial : ℚ) := by
    rw [show l + 1 + ∑ x ∈ T, x - (T.card + 1).choose 2 = (l + ∑ x ∈ T, x - (T.card + 1).choose 2) + 1 by omega,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf2 : ((l + 1).factorial : ℚ) = ((l : ℚ) + 1) * (l.factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hl1 : (l : ℚ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero l
  have hl2 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hfa := p477_fa_ne T
  rw [p477_F_insert T (l + 1) h2, p477_F_insert T l h1, hf1, hf2, Nat.cast_add, Nat.cast_one, hab,
    div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero (mul_ne_zero hl1 hl2) hfa)
      (mul_ne_zero hl2 hfa)]
  ring

theorem p477_F_dn' (T : Finset ℕ) (l : ℕ) (h1 : l ∉ T) (h2 : l + 1 ∉ T) :
    p477_F (insert l T) * (((l + 1 + ∑ x ∈ T, x) - (T.card + 1).choose 2 : ℕ) : ℚ)
      = p477_F (insert (l + 1) T) * ((l : ℚ) + 1)
        * ∏ b ∈ T, ((l : ℚ) + 1 - 1 - (b : ℚ)) / ((l : ℚ) + 1 - (b : ℚ)) := by
  have hlb := p477_lb (insert l T)
  rw [Finset.card_insert_of_notMem h1, Finset.sum_insert h1] at hlb
  have hne : ∀ b ∈ T, (l : ℚ) + 1 - (b : ℚ) ≠ 0 := by
    intro b hb h
    have h3 : ((l + 1 : ℕ) : ℚ) = (b : ℚ) := by rw [Nat.cast_add, Nat.cast_one]; exact sub_eq_zero.mp h
    have h4 : l + 1 = b := Nat.cast_injective h3
    exact h2 (h4 ▸ hb)
  have hab := p477_abs_ratio T (l : ℚ) ((l : ℚ) + 1) hne (fun b hb => p477_nn' l b (fun h => h2 (h ▸ hb)))
  have hf1 : (((l + 1 + ∑ x ∈ T, x) - (T.card + 1).choose 2).factorial : ℚ)
      = (((l + 1 + ∑ x ∈ T, x) - (T.card + 1).choose 2 : ℕ) : ℚ) * (((l + ∑ x ∈ T, x) - (T.card + 1).choose 2).factorial : ℚ) := by
    have e : l + 1 + ∑ x ∈ T, x - (T.card + 1).choose 2 = (l + ∑ x ∈ T, x - (T.card + 1).choose 2) + 1 := by omega
    rw [e, Nat.factorial_succ, Nat.cast_mul]
  have hf2 : ((l + 1).factorial : ℚ) = ((l : ℚ) + 1) * (l.factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hl1 : (l : ℚ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero l
  have hl2 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hfa := p477_fa_ne T
  have e3 : ∏ b ∈ T, ((l : ℚ) + 1 - 1 - (b : ℚ)) / ((l : ℚ) + 1 - (b : ℚ))
      = ∏ b ∈ T, ((l : ℚ) - (b : ℚ)) / ((l : ℚ) + 1 - (b : ℚ)) :=
    Finset.prod_congr rfl (fun b _ => by rw [add_sub_cancel_right])
  rw [p477_F_insert T (l + 1) h2, p477_F_insert T l h1, hf1, hf2, Nat.cast_add, Nat.cast_one, hab, e3,
    div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hl2 hfa)
      (mul_ne_zero (mul_ne_zero hl1 hl2) hfa)]
  ring

theorem p477_F_up (S : Finset ℕ) (l : ℕ) (hl : l ∈ S) (hl1 : l + 1 ∉ S) :
    p477_F (p477_mv S l) * ((l : ℚ) + 1)
      = p477_F S * ((((∑ x ∈ S, x) - S.card.choose 2 : ℕ) : ℚ) + 1) * p477_ru S l := by
  have key := p477_F_up' (S.erase l) l (Finset.notMem_erase l S) (fun h => hl1 (Finset.mem_of_mem_erase h))
  have hsum : l + ∑ x ∈ S.erase l, x = ∑ x ∈ S, x := Finset.add_sum_erase S (fun x => x) hl
  rw [Finset.insert_erase hl, hsum, Finset.card_erase_add_one hl] at key
  exact key

theorem p477_F_dn (S : Finset ℕ) (l : ℕ) (hl : l + 1 ∈ S) (hl0 : l ∉ S) :
    p477_F (p477_dn S (l + 1)) * (((∑ x ∈ S, x) - S.card.choose 2 : ℕ) : ℚ)
      = p477_F S * ((l + 1 : ℕ) : ℚ) * p477_rd S (l + 1) := by
  have key := p477_F_dn' (S.erase (l + 1)) l (fun h => hl0 (Finset.mem_of_mem_erase h)) (Finset.notMem_erase (l + 1) S)
  have hsum : l + 1 + ∑ x ∈ S.erase (l + 1), x = ∑ x ∈ S, x := Finset.add_sum_erase S (fun x => x) hl
  rw [Finset.insert_erase hl, hsum, Finset.card_erase_add_one hl] at key
  rw [p477_dn, p477_rd, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  exact key

theorem p477_prod_refl (k : ℕ) : ∏ b ∈ Finset.range k, |(k : ℚ) - (b : ℚ)| = (k.factorial : ℚ) := by
  have e : ∀ b ∈ Finset.range k, |(k : ℚ) - (b : ℚ)| = (((k - 1 - b) + 1 : ℕ) : ℚ) := by
    intro b hb
    have hb' := Finset.mem_range.mp hb
    rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hb')), show k - 1 - b + 1 = k - b by omega, Nat.cast_sub hb'.le]
  rw [Finset.prod_congr rfl e, ← Nat.cast_prod, Finset.prod_range_reflect (fun j => j + 1) k,
    Finset.prod_range_add_one_eq_factorial]

theorem p477_vd_range (k : ℕ) : p477_vd (Finset.range k) = ∏ a ∈ Finset.range k, (a.factorial : ℚ) := by
  induction k with
  | zero => rw [Finset.range_zero, Finset.prod_empty, p477_vd, Finset.prod_empty]
  | succ k ih =>
    rw [Finset.range_add_one, p477_vd_insert _ k Finset.notMem_range_self, ih, p477_prod_refl,
      Finset.prod_insert Finset.notMem_range_self, mul_comm]

theorem p477_F_range (k : ℕ) : p477_F (Finset.range k) = 1 := by
  rw [p477_F, p477_sum_range, Finset.card_range, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul, p477_vd_range,
    div_self (p477_fa_ne _)]

-- MODULE 4: up-sum, down-sum, P under an up move, integrality of F
theorem p477_ru_zero (S : Finset ℕ) (l : ℕ) (h : l + 1 ∈ S) : p477_ru S l = 0 :=
  Finset.prod_eq_zero (i := l + 1) (Finset.mem_erase.mpr ⟨Nat.succ_ne_self l, h⟩)
    (by rw [Nat.cast_add, Nat.cast_one, sub_self, zero_div])

theorem p477_rd_zero (S : Finset ℕ) (l : ℕ) (h0 : 0 < l) (h : l - 1 ∈ S) : p477_rd S l = 0 :=
  Finset.prod_eq_zero (i := l - 1) (Finset.mem_erase.mpr ⟨by omega, h⟩)
    (by rw [Nat.cast_pred h0, sub_self, zero_div])

theorem p477_up_sum (S : Finset ℕ) (h0 : 0 ∈ S) (M : ℚ) :
    ∑ l ∈ S.filter (fun l => l + 1 ∉ S), p477_F (p477_mv S l) * (M + (l : ℚ))
      = ((((∑ x ∈ S, x) - S.card.choose 2 : ℕ) : ℚ) + 1) * (M + (S.card : ℚ) - 1) * p477_F S := by
  have hterm : ∀ l ∈ S.filter (fun l => l + 1 ∉ S), p477_F (p477_mv S l) * (M + (l : ℚ))
      = p477_F S * ((((∑ x ∈ S, x) - S.card.choose 2 : ℕ) : ℚ) + 1)
        * ((M - 1) * (p477_ru S l / ((l : ℚ) + 1)) + p477_ru S l) := by
    intro l hl
    obtain ⟨hl, hl1⟩ := Finset.mem_filter.mp hl
    have key := p477_F_up S l hl hl1
    have hne : (l : ℚ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero l
    have e : p477_F (p477_mv S l)
        = p477_F S * ((((∑ x ∈ S, x) - S.card.choose 2 : ℕ) : ℚ) + 1) * (p477_ru S l / ((l : ℚ) + 1)) := by
      rw [← mul_div_assoc, eq_div_iff hne]; exact key
    have hq : p477_ru S l / ((l : ℚ) + 1) * ((l : ℚ) + 1) = p477_ru S l := div_mul_cancel₀ _ hne
    rw [e]
    linear_combination (p477_F S * ((((∑ x ∈ S, x) - S.card.choose 2 : ℕ) : ℚ) + 1)) * hq
  have hz : ∀ l ∈ S, p477_F S * ((((∑ x ∈ S, x) - S.card.choose 2 : ℕ) : ℚ) + 1)
      * ((M - 1) * (p477_ru S l / ((l : ℚ) + 1)) + p477_ru S l) ≠ 0 → l + 1 ∉ S := by
    intro l _ hne h
    apply hne
    rw [p477_ru_zero S l h, zero_div, mul_zero, add_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_filter_of_ne hz, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    p477_U1 S h0, p477_U2]
  ring

theorem p477_dn_sum (S : Finset ℕ) (hr : S.card.choose 2 < ∑ x ∈ S, x) :
    ∑ l ∈ S.filter (fun l => 0 < l ∧ l - 1 ∉ S), p477_F (p477_dn S l) = p477_F S := by
  have hrne : (((∑ x ∈ S, x) - S.card.choose 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ l ∈ S.filter (fun l => 0 < l ∧ l - 1 ∉ S), p477_F (p477_dn S l)
      = p477_F S * (((∑ x ∈ S, x) - S.card.choose 2 : ℕ) : ℚ)⁻¹ * ((l : ℚ) * p477_rd S l) := by
    intro l hl
    obtain ⟨hl, hpos, hn⟩ := Finset.mem_filter.mp hl
    obtain ⟨l0, rfl⟩ : ∃ l0, l = l0 + 1 := ⟨l - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hn
    have key := p477_F_dn S l0 hl hn
    have e : p477_F (p477_dn S (l0 + 1))
        = (p477_F S * ((l0 + 1 : ℕ) : ℚ) * p477_rd S (l0 + 1)) * (((∑ x ∈ S, x) - S.card.choose 2 : ℕ) : ℚ)⁻¹ := by
      rw [← key, mul_assoc, mul_inv_cancel₀ hrne, mul_one]
    rw [e]
    ring
  have hz : ∀ l ∈ S, p477_F S * (((∑ x ∈ S, x) - S.card.choose 2 : ℕ) : ℚ)⁻¹ * ((l : ℚ) * p477_rd S l) ≠ 0
      → 0 < l ∧ l - 1 ∉ S := by
    intro l _ hne
    by_contra hcon
    apply hne
    by_cases h0 : 0 < l
    · have h1 : l - 1 ∈ S := by
        by_contra h1
        exact hcon ⟨h0, h1⟩
      rw [p477_rd_zero S l h0 h1, mul_zero, mul_zero]
    · have h2 : l = 0 := by omega
      rw [h2, Nat.cast_zero, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_filter_of_ne hz, ← Finset.mul_sum, p477_D, ← Nat.cast_sub hr.le, mul_assoc,
    inv_mul_cancel₀ hrne, mul_one]

theorem p477_rank_insert (T : Finset ℕ) (x y : ℕ) (hx : x ∉ T) :
    ((insert x T).filter (fun z => z < y)).card = (T.filter (fun z => z < y)).card + if x < y then 1 else 0 := by
  rw [Finset.filter_insert]
  by_cases h : x < y
  · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (fun hh => hx (Finset.mem_of_mem_filter x hh))]
  · rw [if_neg h, if_neg h, add_zero]

theorem p477_P_insert (T : Finset ℕ) (x : ℕ) (hx : x ∉ T) (M : ℚ) :
    p477_P (insert x T) M = (∏ m ∈ Finset.Ico (T.filter (fun z => z < x)).card x, (M + (m : ℚ)))
      * ∏ y ∈ T, ∏ m ∈ Finset.Ico ((T.filter (fun z => z < y)).card + if x < y then 1 else 0) y, (M + (m : ℚ)) := by
  rw [p477_P, Finset.prod_insert hx, p477_rank_insert T x x hx, if_neg (lt_irrefl x), add_zero]
  congr 1
  exact Finset.prod_congr rfl (fun y _ => by rw [p477_rank_insert T x y hx])

theorem p477_P_mv (S : Finset ℕ) (l : ℕ) (hl : l ∈ S) (hl1 : l + 1 ∉ S) (M : ℚ) :
    p477_P (p477_mv S l) M = (M + (l : ℚ)) * p477_P S M := by
  have hT1 : l ∉ S.erase l := Finset.notMem_erase l S
  have hT2 : l + 1 ∉ S.erase l := fun h => hl1 (Finset.mem_of_mem_erase h)
  have e := p477_P_insert (S.erase l) l hT1 M
  rw [Finset.insert_erase hl] at e
  have hA : ((S.erase l).filter (fun z => z < l + 1)).card = ((S.erase l).filter (fun z => z < l)).card := by
    congr 1
    refine Finset.filter_congr (fun z hz => ?_)
    have : z ≠ l := fun h => hT1 (h ▸ hz)
    omega
  have hρ : ((S.erase l).filter (fun z => z < l)).card ≤ l := by
    have hsub : (S.erase l).filter (fun z => z < l) ⊆ Finset.range l := by
      intro z hz
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hz).2
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    exact this
  have hR : ∏ y ∈ S.erase l, ∏ m ∈ Finset.Ico (((S.erase l).filter (fun z => z < y)).card
        + if l + 1 < y then 1 else 0) y, (M + (m : ℚ))
      = ∏ y ∈ S.erase l, ∏ m ∈ Finset.Ico (((S.erase l).filter (fun z => z < y)).card
        + if l < y then 1 else 0) y, (M + (m : ℚ)) := by
    refine Finset.prod_congr rfl (fun y hy => ?_)
    have hy1 : y ≠ l + 1 := fun h => hT2 (h ▸ hy)
    have hB : (if l + 1 < y then 1 else 0) = (if l < y then 1 else 0) := if_congr (by omega) rfl rfl
    rw [hB]
  rw [p477_mv, p477_P_insert (S.erase l) (l + 1) hT2 M, e, hA, Finset.prod_Ico_succ_top hρ, hR]
  ring

theorem p477_P_range (k : ℕ) (M : ℚ) : p477_P (Finset.range k) M = 1 := by
  rw [p477_P]
  refine Finset.prod_eq_one (fun a ha => ?_)
  have ha' := Finset.mem_range.mp ha
  have hf : (Finset.range k).filter (fun z => z < a) = Finset.range a := by
    ext z
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [hf, Finset.card_range, Finset.Ico_self, Finset.prod_empty]

theorem p477_dn_cs (S : Finset ℕ) (l : ℕ) (hl : l ∈ S) (h0 : 0 < l) (hn : l - 1 ∉ S) :
    (p477_dn S l).card = S.card ∧ ∑ x ∈ p477_dn S l, x + 1 = ∑ x ∈ S, x := by
  have hT : l - 1 ∉ S.erase l := fun h => hn (Finset.mem_of_mem_erase h)
  have hsum : l + ∑ x ∈ S.erase l, x = ∑ x ∈ S, x := Finset.add_sum_erase S (fun x => x) hl
  rw [p477_dn, Finset.card_insert_of_notMem hT, Finset.sum_insert hT, Finset.card_erase_add_one hl]
  exact ⟨rfl, by omega⟩

theorem p477_mv_cs (S : Finset ℕ) (l : ℕ) (hl : l ∈ S) (hn : l + 1 ∉ S) :
    (p477_mv S l).card = S.card ∧ ∑ x ∈ p477_mv S l, x = ∑ x ∈ S, x + 1 := by
  have hT : l + 1 ∉ S.erase l := fun h => hn (Finset.mem_of_mem_erase h)
  have hsum : l + ∑ x ∈ S.erase l, x = ∑ x ∈ S, x := Finset.add_sum_erase S (fun x => x) hl
  rw [p477_mv, Finset.card_insert_of_notMem hT, Finset.sum_insert hT, Finset.card_erase_add_one hl]
  exact ⟨rfl, by omega⟩

theorem p477_F_nat : ∀ (n : ℕ) (S : Finset ℕ), (∑ x ∈ S, x) - S.card.choose 2 = n → ∃ m : ℕ, p477_F S = (m : ℚ) := by
  intro n
  induction n with
  | zero =>
    intro S h
    have hlb := p477_lb S
    have hS := p477_lb_eq S (by omega)
    refine ⟨1, ?_⟩
    rw [hS, p477_F_range, Nat.cast_one]
  | succ n ih =>
    intro S h
    rw [← p477_dn_sum S (by omega)]
    refine Finset.sum_induction _ (fun q : ℚ => ∃ m : ℕ, q = (m : ℚ)) ?_ ⟨0, Nat.cast_zero.symm⟩ ?_
    · rintro a b ⟨m1, rfl⟩ ⟨m2, rfl⟩
      exact ⟨m1 + m2, (Nat.cast_add m1 m2).symm⟩
    · intro l hl
      obtain ⟨hl, hpos, hn⟩ := Finset.mem_filter.mp hl
      obtain ⟨c1, c2⟩ := p477_dn_cs S l hl hpos hn
      exact ih (p477_dn S l) (by rw [c1]; omega)

-- MODULE 5: the identity in the set model
theorem p477_mv_dn (S : Finset ℕ) (l : ℕ) (hl : l ∈ S) (h0 : 0 < l) (hn : l - 1 ∉ S) :
    p477_mv (p477_dn S l) (l - 1) = S := by
  have hT : l - 1 ∉ S.erase l := fun h => hn (Finset.mem_of_mem_erase h)
  rw [p477_mv, p477_dn, Finset.erase_insert hT, show l - 1 + 1 = l by omega, Finset.insert_erase hl]

theorem p477_dn_mv (S : Finset ℕ) (l : ℕ) (hl : l ∈ S) (hn : l + 1 ∉ S) :
    p477_dn (p477_mv S l) (l + 1) = S := by
  have hT : l + 1 ∉ S.erase l := fun h => hn (Finset.mem_of_mem_erase h)
  rw [p477_dn, p477_mv, Finset.erase_insert hT, Nat.add_sub_cancel, Finset.insert_erase hl]

theorem p477_swap (k j B : ℕ) (hB : j + 1 + k ≤ B) (M : ℚ) :
    ∑ S' ∈ p477_T k (j + 1 + k.choose 2) B, ∑ l ∈ S'.filter (fun l => 0 < l ∧ l - 1 ∉ S'),
        p477_F (p477_dn S' l) * (p477_F S' * p477_P S' M)
      = ∑ S ∈ p477_T k (j + k.choose 2) B, ∑ l ∈ S.filter (fun l => l + 1 ∉ S),
        p477_F S * (p477_F (p477_mv S l) * p477_P (p477_mv S l) M) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨p477_dn x.1 x.2, x.2 - 1⟩) (fun y _ => ⟨p477_mv y.1 y.2, y.2 + 1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S', l⟩ hx
    obtain ⟨hS', hl⟩ := Finset.mem_sigma.mp hx
    dsimp only at hS' hl ⊢
    obtain ⟨hl, hpos, hn⟩ := Finset.mem_filter.mp hl
    obtain ⟨hc, hs⟩ := (p477_mem_T' k (j + 1) B hB S').mp hS'
    obtain ⟨c1, c2⟩ := p477_dn_cs S' l hl hpos hn
    refine Finset.mem_sigma.mpr ⟨(p477_mem_T' k j B (by omega) (p477_dn S' l)).mpr ⟨by rw [c1, hc], by omega⟩, ?_⟩
    dsimp only
    refine Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, ?_⟩
    rw [show l - 1 + 1 = l by omega, p477_dn, Finset.mem_insert]
    rintro (h | h)
    · omega
    · exact Finset.notMem_erase l S' h
  · rintro ⟨S, l⟩ hy
    obtain ⟨hS, hl⟩ := Finset.mem_sigma.mp hy
    dsimp only at hS hl ⊢
    obtain ⟨hl, hn⟩ := Finset.mem_filter.mp hl
    obtain ⟨hc, hs⟩ := (p477_mem_T' k j B (by omega) S).mp hS
    obtain ⟨c1, c2⟩ := p477_mv_cs S l hl hn
    refine Finset.mem_sigma.mpr ⟨(p477_mem_T' k (j + 1) B hB (p477_mv S l)).mpr ⟨by rw [c1, hc], by omega⟩, ?_⟩
    dsimp only
    refine Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, Nat.succ_pos l, ?_⟩
    rw [Nat.add_sub_cancel, p477_mv, Finset.mem_insert]
    rintro (h | h)
    · omega
    · exact Finset.notMem_erase l S h
  · rintro ⟨S', l⟩ hx
    obtain ⟨hS', hl⟩ := Finset.mem_sigma.mp hx
    dsimp only at hS' hl ⊢
    obtain ⟨hl, hpos, hn⟩ := Finset.mem_filter.mp hl
    rw [p477_mv_dn S' l hl hpos hn, show l - 1 + 1 = l by omega]
  · rintro ⟨S, l⟩ hy
    obtain ⟨hS, hl⟩ := Finset.mem_sigma.mp hy
    dsimp only at hS hl ⊢
    obtain ⟨hl, hn⟩ := Finset.mem_filter.mp hl
    rw [p477_dn_mv S l hl hn, Nat.add_sub_cancel]
  · rintro ⟨S', l⟩ hx
    obtain ⟨hS', hl⟩ := Finset.mem_sigma.mp hx
    dsimp only at hS' hl ⊢
    obtain ⟨hl, hpos, hn⟩ := Finset.mem_filter.mp hl
    rw [p477_mv_dn S' l hl hpos hn]

theorem p477_G (k : ℕ) (M : ℚ) : ∀ j : ℕ, j ≤ k → ∀ B : ℕ, j + k ≤ B →
    ∑ S ∈ p477_T k (j + k.choose 2) B, p477_F S ^ 2 * p477_P S M = (j.factorial : ℚ) * (M + (k : ℚ) - 1) ^ j := by
  intro j
  induction j with
  | zero =>
    intro _ B hB
    rw [Nat.zero_add, p477_T_zero k B (by omega), Finset.sum_singleton, p477_F_range, p477_P_range, Nat.factorial_zero,
      Nat.cast_one, pow_zero, one_pow, mul_one]
  | succ j ih =>
    intro hj B hB
    have h1 : ∀ S' ∈ p477_T k (j + 1 + k.choose 2) B, p477_F S' ^ 2 * p477_P S' M
        = ∑ l ∈ S'.filter (fun l => 0 < l ∧ l - 1 ∉ S'), p477_F (p477_dn S' l) * (p477_F S' * p477_P S' M) := by
      intro S' hS'
      obtain ⟨hc, hs⟩ := (p477_mem_T' k (j + 1) B hB S').mp hS'
      rw [← Finset.sum_mul, p477_dn_sum S' (by rw [hc, hs]; omega)]
      ring
    have h3 : ∀ S ∈ p477_T k (j + k.choose 2) B, ∑ l ∈ S.filter (fun l => l + 1 ∉ S),
        p477_F S * (p477_F (p477_mv S l) * p477_P (p477_mv S l) M)
        = (((j : ℚ) + 1) * (M + (k : ℚ) - 1)) * (p477_F S ^ 2 * p477_P S M) := by
      intro S hS
      obtain ⟨hc, hs⟩ := (p477_mem_T' k j B (by omega) S).mp hS
      have h0 := p477_zero_mem S k j hc hs (by omega)
      have up := p477_up_sum S h0 M
      rw [hc, hs, Nat.add_sub_cancel] at up
      have e : ∀ l ∈ S.filter (fun l => l + 1 ∉ S), p477_F S * (p477_F (p477_mv S l) * p477_P (p477_mv S l) M)
          = (p477_F S * p477_P S M) * (p477_F (p477_mv S l) * (M + (l : ℚ))) := by
        intro l hl
        obtain ⟨hl, hn⟩ := Finset.mem_filter.mp hl
        rw [p477_P_mv S l hl hn M]
        ring
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum, up]
      ring
    rw [Finset.sum_congr rfl h1, p477_swap k j B hB M, Finset.sum_congr rfl h3, ← Finset.mul_sum, ih (by omega) B (by omega),
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

-- MODULE 6: the list of partitions against the set model
theorem p477_parts_ok : ∀ (f n m : ℕ) (t : List ℕ), t ∈ OMA.S_mo_406762.partsAux f n m → p477_ok m t ∧ t.sum = n := by
  intro f
  induction f with
  | zero =>
    intro n m t ht
    rw [OMA.S_mo_406762.partsAux] at ht
    by_cases h : n = 0
    · rw [if_pos h, List.mem_singleton] at ht
      subst ht
      exact ⟨trivial, by rw [List.sum_nil]; exact h.symm⟩
    · rw [if_neg h] at ht
      cases ht
  | succ f ih =>
    intro n m t ht
    rw [OMA.S_mo_406762.partsAux] at ht
    by_cases h : n = 0
    · rw [if_pos h, List.mem_singleton] at ht
      subst ht
      exact ⟨trivial, by rw [List.sum_nil]; exact h.symm⟩
    · rw [if_neg h, List.mem_flatMap] at ht
      obtain ⟨j, hj, ht⟩ := ht
      rw [List.mem_map] at ht
      obtain ⟨t', ht', rfl⟩ := ht
      have hj' := List.mem_range.mp hj
      obtain ⟨o1, o2⟩ := ih _ _ t' ht'
      refine ⟨⟨Nat.succ_pos j, by omega, o1⟩, ?_⟩
      rw [List.sum_cons, o2]
      omega

theorem p477_ok_len : ∀ (t : List ℕ) (m : ℕ), p477_ok m t → t.length ≤ t.sum := by
  intro t
  induction t with
  | nil => intro m _; exact Nat.le_refl _
  | cons a t ih =>
    intro m h
    obtain ⟨h1, -, h3⟩ := h
    have := ih a h3
    rw [List.length_cons, List.sum_cons]
    omega

theorem p477_ok_le : ∀ (t : List ℕ) (m : ℕ), p477_ok m t → ∀ x ∈ t, x ≤ m := by
  intro t
  induction t with
  | nil => intro m _ x hx; cases hx
  | cons a t ih =>
    intro m h x hx
    obtain ⟨-, h2, h3⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h2
    · exact le_trans (ih a h3 x hx') h2

theorem p477_S_props : ∀ (t : List ℕ) (m k : ℕ), p477_ok m t → t.length ≤ k →
    (∀ x ∈ p477_S k t, x < m + k) ∧ (p477_S k t).card = k ∧ ∑ x ∈ p477_S k t, x = t.sum + k.choose 2 := by
  intro t
  induction t with
  | nil =>
    intro m k _ _
    rw [p477_S]
    refine ⟨fun x hx => ?_, Finset.card_range k, ?_⟩
    · have := Finset.mem_range.mp hx
      omega
    · rw [p477_sum_range, List.sum_nil, Nat.zero_add]
  | cons a t ih =>
    intro m k hok hlen
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by rw [List.length_cons] at hlen; omega⟩
    obtain ⟨ha0, ham, hok'⟩ := hok
    obtain ⟨b1, b2, b3⟩ := ih a k' hok' (by rw [List.length_cons] at hlen; omega)
    have hnot : a + k' ∉ p477_S k' t := fun h => Nat.lt_irrefl _ (b1 _ h)
    rw [p477_S]
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx'
      · omega
      · have := b1 x hx'
        omega
    · rw [Finset.card_insert_of_notMem hnot, b2]
    · rw [Finset.sum_insert hnot, b3, List.sum_cons, p477_choose_succ k']
      omega

theorem p477_sum_flatMap {α β : Type} (L : List α) (F : α → List β) (h : β → ℚ) :
    ((L.flatMap F).map h).sum = (L.map (fun x => ((F x).map h).sum)).sum := by
  induction L with
  | nil => rw [List.flatMap_nil, List.map_nil, List.map_nil]
  | cons a L ih => rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

theorem p477_sum_range_list (n : ℕ) (φ : ℕ → ℚ) : ((List.range n).map φ).sum = ∑ i ∈ Finset.range n, φ i := by
  induction n with
  | zero => rw [List.range_zero, List.map_nil, List.sum_nil, Finset.sum_range_zero]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Finset.sum_range_succ, ih]

theorem p477_parts_zero (g : Finset ℕ → ℚ) (m k : ℕ) :
    (([[]] : List (List ℕ)).map (fun t => g (p477_S k t))).sum = ∑ T ∈ p477_T k (0 + k.choose 2) (m + k), g T := by
  rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, p477_S, Nat.zero_add,
    p477_T_zero k (m + k) (by omega), Finset.sum_singleton]

theorem p477_parts_sum : ∀ (f : ℕ) (g : Finset ℕ → ℚ) (n m k : ℕ), n ≤ f → n ≤ k →
    ((OMA.S_mo_406762.partsAux f n m).map (fun t => g (p477_S k t))).sum
      = ∑ T ∈ p477_T k (n + k.choose 2) (m + k), g T := by
  intro f
  induction f with
  | zero =>
    intro g n m k hn _
    have h : n = 0 := by omega
    subst h
    rw [OMA.S_mo_406762.partsAux, if_pos rfl]
    exact p477_parts_zero g m k
  | succ f ih =>
    intro g n m k hn hk
    by_cases h : n = 0
    · subst h
      rw [OMA.S_mo_406762.partsAux, if_pos rfl]
      exact p477_parts_zero g m k
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hch := p477_choose_succ k'
    have hj : ∀ j ∈ Finset.range (min m n),
        (((OMA.S_mo_406762.partsAux f (n - (j + 1)) (j + 1)).map (fun t => (j + 1) :: t)).map
          (fun t => g (p477_S (k' + 1) t))).sum
        = ∑ T ∈ p477_T k' (n - (j + 1) + k'.choose 2) (j + 1 + k'), g (insert (j + 1 + k') T) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [List.map_map]
      exact ih (fun T => g (insert (j + 1 + k') T)) (n - (j + 1)) (j + 1) k' (by omega) (by omega)
    rw [OMA.S_mo_406762.partsAux, if_neg h, p477_sum_flatMap, p477_sum_range_list, Finset.sum_congr rfl hj,
      p477_T_sum g k' (n + (k' + 1).choose 2) (m + (k' + 1)), Nat.add_comm m (k' + 1), Finset.sum_range_add]
    have hfirst : ∑ b ∈ Finset.range (k' + 1), (if b ≤ n + (k' + 1).choose 2 then
        ∑ T ∈ p477_T k' (n + (k' + 1).choose 2 - b) b, g (insert b T) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun b hb => ?_)
      have hb' := Finset.mem_range.mp hb
      by_cases hbs : b ≤ n + (k' + 1).choose 2
      · rw [if_pos hbs]
        refine Finset.sum_eq_zero (fun T hT => ?_)
        exfalso
        obtain ⟨t1, t2, t3⟩ := (p477_mem_T _ _ _ T).mp hT
        have c1 := Finset.card_le_card t1
        rw [Finset.card_range, t2] at c1
        have c2 := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) t1
        rw [p477_sum_range] at c2
        have c3 : b = k' := by omega
        rw [c3] at c2
        have c4 : ∑ x ∈ T, x = n + (k' + 1).choose 2 - b := t3
        omega
      · rw [if_neg hbs]
    rw [hfirst, zero_add]
    have hsub : Finset.range (min m n) ⊆ Finset.range m := Finset.range_subset_range.mpr (Nat.min_le_left m n)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' := Finset.mem_range.mp hj
      have e1 : n + (k' + 1).choose 2 - (k' + 1 + j) = n - (j + 1) + k'.choose 2 := by omega
      have e2 : k' + 1 + j = j + 1 + k' := by omega
      rw [if_pos (by omega), e1, e2]
    · intro x hx hx2
      have hx' := Finset.mem_range.mp hx
      have hx2' : ¬ x < min m n := fun hh => hx2 (Finset.mem_range.mpr hh)
      by_cases hbs : k' + 1 + x ≤ n + (k' + 1).choose 2
      · rw [if_pos hbs]
        refine Finset.sum_eq_zero (fun T hT => ?_)
        exfalso
        obtain ⟨t1, t2, t3⟩ := (p477_mem_T _ _ _ T).mp hT
        have c1 := p477_lb T
        rw [t2] at c1
        have c4 : ∑ x ∈ T, x = n + (k' + 1).choose 2 - (k' + 1 + x) := t3
        omega
      · rw [if_neg hbs]

-- MODULE 7: hook lengths of a list against the set model
theorem p477_desc_Ico (A b : ℕ) : ∀ d : ℕ, b + d ≤ A →
    (∏ j ∈ Finset.Ico b (b + d), (A - j)) * (A - (b + d)).factorial = (A - b).factorial := by
  intro d
  induction d with
  | zero => intro _; rw [Nat.add_zero, Finset.Ico_self, Finset.prod_empty, one_mul]
  | succ d ih =>
    intro h
    rw [← Nat.add_assoc, Finset.prod_Ico_succ_top (Nat.le_add_right b d), ← ih (by omega),
      show A - (b + d) = (A - (b + d + 1)) + 1 by omega, Nat.factorial_succ]
    ring

theorem p477_desc (A w : ℕ) (h : w ≤ A) : (∏ j ∈ Finset.range w, (A - j)) * (A - w).factorial = A.factorial := by
  have := p477_desc_Ico A 0 w (by omega)
  rw [Nat.zero_add, Nat.Ico_zero_eq_range, Nat.sub_zero] at this
  exact this

theorem p477_psi : ∀ (t : List ℕ) (A w k : ℕ), p477_ok w t → w ≤ A → t.length ≤ k →
    (∏ j ∈ Finset.range w, (A - j + t.countP (fun x => decide (j < x)))) * (∏ x ∈ p477_S k t, (A + k - x))
      * (A - w).factorial = (A + k).factorial := by
  intro t
  induction t with
  | nil =>
    intro A w k _ hw _
    have h1 := p477_desc A w hw
    have h2 := p477_desc (A + k) k (by omega)
    rw [Nat.add_sub_cancel] at h2
    have e : ∏ j ∈ Finset.range w, (A - j + ([] : List ℕ).countP (fun x => decide (j < x)))
        = ∏ j ∈ Finset.range w, (A - j) :=
      Finset.prod_congr rfl (fun j _ => by rw [List.countP_nil, Nat.add_zero])
    rw [e, p477_S, ← h2, ← h1]
    ring
  | cons b t ih =>
    intro A w k hok hw hlen
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by rw [List.length_cons] at hlen; omega⟩
    obtain ⟨hb0, hbw, hok'⟩ := hok
    have hlen' : t.length ≤ k' := by rw [List.length_cons] at hlen; omega
    obtain ⟨b1, -, -⟩ := p477_S_props t b k' hok' hlen'
    have hnot : b + k' ∉ p477_S k' t := fun h => Nat.lt_irrefl _ (b1 _ h)
    have hle := p477_ok_le t b hok'
    have IH := ih (A + 1) b k' hok' (by omega) hlen'
    have hQ1 : ∏ j ∈ Finset.range b, (A - j + (b :: t).countP (fun x => decide (j < x)))
        = ∏ j ∈ Finset.range b, (A + 1 - j + t.countP (fun x => decide (j < x))) := by
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have hj' := Finset.mem_range.mp hj
      rw [List.countP_cons, if_pos (decide_eq_true hj')]
      omega
    have hQ2 : ∏ j ∈ Finset.Ico b w, (A - j + (b :: t).countP (fun x => decide (j < x)))
        = ∏ j ∈ Finset.Ico b w, (A - j) := by
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have hj' := Finset.mem_Ico.mp hj
      have hz : t.countP (fun x => decide (j < x)) = 0 :=
        List.countP_eq_zero.mpr (fun x hx => by have := hle x hx; simp only [decide_eq_true_eq]; omega)
      have hnb : ¬ (decide (j < b) = true) := by simp only [decide_eq_true_eq]; omega
      rw [List.countP_cons, hz, if_neg hnb, Nat.add_zero]
    have hQ3 : ∏ x ∈ p477_S k' t, (A + (k' + 1) - x) = ∏ x ∈ p477_S k' t, (A + 1 + k' - x) :=
      Finset.prod_congr rfl (fun x _ => by omega)
    have hd := p477_desc_Ico A b (w - b) (by omega)
    rw [show b + (w - b) = w by omega] at hd
    have hfac : (A + 1 - b).factorial = (A + 1 - b) * (A - b).factorial := by
      rw [show A + 1 - b = (A - b) + 1 by omega, Nat.factorial_succ]
    rw [p477_S, Finset.prod_insert hnot, ← Finset.prod_range_mul_prod_Ico _ hbw, hQ1, hQ2, hQ3,
      show A + (k' + 1) - (b + k') = A + 1 - b by omega, show A + (k' + 1) = A + 1 + k' by omega, ← IH, hfac, ← hd]
    ring

theorem p477_prod_flatMap_range {M : Type} [CommMonoid M] (n : ℕ) (F : ℕ → List M) :
    ((List.range n).flatMap F).prod = ∏ i ∈ Finset.range n, (F i).prod := by
  induction n with
  | zero => rw [List.range_zero, List.flatMap_nil, List.prod_nil, Finset.prod_range_zero]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.prod_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, ih,
      Finset.prod_range_succ]

theorem p477_prod_map_range {M : Type} [CommMonoid M] (n : ℕ) (φ : ℕ → M) :
    ((List.range n).map φ).prod = ∏ i ∈ Finset.range n, φ i := by
  induction n with
  | zero => rw [List.range_zero, List.map_nil, List.prod_nil, Finset.prod_range_zero]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, ih, Finset.prod_range_succ]

theorem p477_hooks_prod (t : List ℕ) : (OMA.S_mo_406762.hooks t).prod
    = ∏ i ∈ Finset.range t.length, ∏ j ∈ Finset.range (t.getD i 0),
        (t.getD i 0 - j + t.countP (fun x => decide (j < x)) - i - 1) := by
  rw [OMA.S_mo_406762.hooks, p477_prod_flatMap_range]
  exact Finset.prod_congr rfl (fun i _ => p477_prod_map_range _ _)

theorem p477_getD_le (a : ℕ) : ∀ (t : List ℕ), (∀ x ∈ t, x ≤ a) → ∀ i, t.getD i 0 ≤ a := by
  intro t
  induction t with
  | nil => intro _ i; rw [List.getD_nil]; exact Nat.zero_le a
  | cons b t ih =>
    intro h i
    cases i with
    | zero => rw [List.getD_cons_zero]; exact h b (List.mem_cons.mpr (Or.inl rfl))
    | succ i => rw [List.getD_cons_succ]; exact ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx))) i

theorem p477_hooks_cons (a : ℕ) (t : List ℕ) (hle : ∀ x ∈ t, x ≤ a) :
    (OMA.S_mo_406762.hooks (a :: t)).prod = (OMA.S_mo_406762.hooks t).prod
      * ∏ j ∈ Finset.range a, (a - j + t.countP (fun x => decide (j < x))) := by
  rw [p477_hooks_prod, p477_hooks_prod, List.length_cons, Finset.prod_range_succ']
  congr 1
  · refine Finset.prod_congr rfl (fun i hi => ?_)
    rw [List.getD_cons_succ]
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hj' := Finset.mem_range.mp hj
    have h1 := p477_getD_le a t hle i
    rw [List.countP_cons, if_pos (decide_eq_true (show j < a by omega))]
    omega
  · rw [List.getD_cons_zero]
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hj' := Finset.mem_range.mp hj
    rw [List.countP_cons, if_pos (decide_eq_true hj')]
    omega

theorem p477_hooks : ∀ (t : List ℕ) (m k : ℕ), p477_ok m t → t.length ≤ k →
    ((OMA.S_mo_406762.hooks t).prod : ℚ) * p477_vd (p477_S k t) = ∏ a ∈ p477_S k t, (a.factorial : ℚ) := by
  intro t
  induction t with
  | nil =>
    intro m k _ _
    rw [p477_hooks_prod, List.length_nil, Finset.prod_range_zero, Nat.cast_one, one_mul, p477_S, p477_vd_range]
  | cons a t ih =>
    intro m k hok hlen
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by rw [List.length_cons] at hlen; omega⟩
    obtain ⟨ha0, ham, hok'⟩ := hok
    have hlen' : t.length ≤ k' := by rw [List.length_cons] at hlen; omega
    obtain ⟨b1, -, -⟩ := p477_S_props t a k' hok' hlen'
    have hnot : a + k' ∉ p477_S k' t := fun h => Nat.lt_irrefl _ (b1 _ h)
    have hI := ih a k' hok' hlen'
    have hpsi := p477_psi t a a k' hok' (Nat.le_refl a) hlen'
    rw [Nat.sub_self, Nat.factorial_zero, Nat.mul_one] at hpsi
    have habs : ∏ b ∈ p477_S k' t, |((a + k' : ℕ) : ℚ) - (b : ℚ)|
        = ((∏ x ∈ p477_S k' t, (a + k' - x) : ℕ) : ℚ) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl (fun b hb => ?_)
      have hb' := b1 b hb
      rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hb')), Nat.cast_sub hb'.le]
    have hpsi' : (((∏ j ∈ Finset.range a, (a - j + t.countP (fun x => decide (j < x)))) : ℕ) : ℚ)
        * ((∏ x ∈ p477_S k' t, (a + k' - x) : ℕ) : ℚ) = ((a + k').factorial : ℚ) := by
      rw [← Nat.cast_mul, hpsi]
    rw [p477_S, p477_hooks_cons a t (p477_ok_le t a hok'), p477_vd_insert _ _ hnot, Finset.prod_insert hnot, habs,
      Nat.cast_mul, ← hI, ← hpsi']
    ring

-- MODULE 8: contents, dim, and the identity for the list encoding over ℚ
theorem p477_contents_prod (t : List ℕ) (N : ℤ) : ((OMA.S_mo_406762.contents t).map (fun c => N + c)).prod
    = ∏ i ∈ Finset.range t.length, ∏ j ∈ Finset.range (t.getD i 0), (N + ((j : ℤ) - (i : ℤ))) := by
  rw [OMA.S_mo_406762.contents, List.map_flatMap, p477_prod_flatMap_range]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hcoe : ∀ L : List ℕ, (L >>= fun a : ℕ => (pure (a : ℤ) : List ℤ)) = L.map (fun a : ℕ => (a : ℤ)) :=
    fun L => (List.bind_eq_flatMap _ L).trans (List.flatMap_pure_eq_map (fun a : ℕ => (a : ℤ)) L)
  rw [hcoe, List.map_map, List.map_map]
  exact p477_prod_map_range (M := ℤ) _ _

theorem p477_contents_cons (a : ℕ) (t : List ℕ) (N : ℤ) :
    ((OMA.S_mo_406762.contents (a :: t)).map (fun c => N + c)).prod
      = ((OMA.S_mo_406762.contents t).map (fun c => (N - 1) + c)).prod * ∏ j ∈ Finset.range a, (N + (j : ℤ)) := by
  rw [p477_contents_prod, p477_contents_prod, List.length_cons, Finset.prod_range_succ']
  congr 1
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [List.getD_cons_succ]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [Nat.cast_add, Nat.cast_one]
    ring

theorem p477_contents : ∀ (t : List ℕ) (m0 k : ℕ) (N : ℤ), p477_ok m0 t → t.length ≤ k →
    ((((OMA.S_mo_406762.contents t).map (fun c => N + c)).prod : ℤ) : ℚ)
      = p477_P (p477_S k t) ((N : ℚ) - (k : ℚ) + 1) := by
  intro t
  induction t with
  | nil =>
    intro m0 k N _ _
    rw [p477_contents_prod, List.length_nil, Finset.prod_range_zero, Int.cast_one, p477_S, p477_P_range]
  | cons a t ih =>
    intro m0 k N hok hlen
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by rw [List.length_cons] at hlen; omega⟩
    obtain ⟨ha0, ham, hok'⟩ := hok
    have hlen' : t.length ≤ k' := by rw [List.length_cons] at hlen; omega
    obtain ⟨b1, b2, -⟩ := p477_S_props t a k' hok' hlen'
    have hnot : a + k' ∉ p477_S k' t := fun h => Nat.lt_irrefl _ (b1 _ h)
    have hI := ih a k' (N - 1) hok' hlen'
    have hM : (((N - 1 : ℤ)) : ℚ) - (k' : ℚ) + 1 = (N : ℚ) - ((k' + 1 : ℕ) : ℚ) + 1 := by
      rw [Int.cast_sub, Int.cast_one, Nat.cast_add, Nat.cast_one]
      ring
    rw [hM] at hI
    have hfil : (p477_S k' t).filter (fun z => z < a + k') = p477_S k' t := Finset.filter_true_of_mem b1
    have hR : ∏ y ∈ p477_S k' t, ∏ i ∈ Finset.Ico (((p477_S k' t).filter (fun z => z < y)).card
          + if a + k' < y then 1 else 0) y, (((N : ℚ) - ((k' + 1 : ℕ) : ℚ) + 1) + (i : ℚ))
        = p477_P (p477_S k' t) ((N : ℚ) - ((k' + 1 : ℕ) : ℚ) + 1) := by
      rw [p477_P]
      refine Finset.prod_congr rfl (fun y hy => ?_)
      have hy' := b1 y hy
      rw [if_neg (by omega), Nat.add_zero]
    have hrow : ((∏ j ∈ Finset.range a, (N + (j : ℤ)) : ℤ) : ℚ)
        = ∏ i ∈ Finset.Ico k' (a + k'), (((N : ℚ) - ((k' + 1 : ℕ) : ℚ) + 1) + (i : ℚ)) := by
      rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel, Int.cast_prod]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [Int.cast_add, Int.cast_natCast, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      ring
    rw [p477_S, p477_contents_cons, Int.cast_mul, hI, hrow, p477_P_insert _ _ hnot, hfil, b2, hR]
    ring

theorem p477_dim (t : List ℕ) (m0 k : ℕ) (hok : p477_ok m0 t) (hlen : t.length ≤ k) :
    ((OMA.S_mo_406762.dim t : ℤ) : ℚ) = p477_F (p477_S k t) := by
  obtain ⟨-, c2, c3⟩ := p477_S_props t m0 k hok hlen
  have hH := p477_hooks t m0 k hok hlen
  obtain ⟨n, hn⟩ := p477_F_nat _ (p477_S k t) rfl
  have hfa := p477_fa_ne (p477_S k t)
  rw [← hH] at hfa
  have hhp : ((OMA.S_mo_406762.hooks t).prod : ℚ) ≠ 0 := left_ne_zero_of_mul hfa
  have hvd : p477_vd (p477_S k t) ≠ 0 := right_ne_zero_of_mul hfa
  have e : (n : ℚ) * ((OMA.S_mo_406762.hooks t).prod : ℚ) = (t.sum.factorial : ℚ) := by
    rw [← hn, p477_F, c3, c2, Nat.add_sub_cancel, ← hH, div_mul_eq_mul_div, div_eq_iff hfa]
    ring
  have e' : t.sum.factorial = n * (OMA.S_mo_406762.hooks t).prod := by exact_mod_cast e.symm
  have hpos : 0 < (OMA.S_mo_406762.hooks t).prod := Nat.pos_of_ne_zero (fun h => hhp (by rw [h, Nat.cast_zero]))
  rw [hn, OMA.S_mo_406762.dim, Nat.div_eq_of_eq_mul_left hpos e', Int.cast_natCast]

theorem p477_cast_sum (L : List (List ℕ)) (f : List ℕ → ℤ) :
    (((L.map f).sum : ℤ) : ℚ) = (L.map (fun t => (f t : ℚ))).sum := by
  induction L with
  | nil => rw [List.map_nil, List.map_nil, List.sum_nil, List.sum_nil, Int.cast_zero]
  | cons a L ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Int.cast_add, ih]

theorem p477_main_q (r : ℕ) (N : ℤ) :
    ((((OMA.S_mo_406762.partitions r).map (fun t => ((OMA.S_mo_406762.dim t : ℤ)) ^ 2
      * ((OMA.S_mo_406762.contents t).map (fun c => N + c)).prod)).sum : ℤ) : ℚ)
      = (((r.factorial : ℤ) * N ^ r : ℤ) : ℚ) := by
  have hterm : ∀ t ∈ OMA.S_mo_406762.partitions r,
      ((((OMA.S_mo_406762.dim t : ℤ)) ^ 2 * ((OMA.S_mo_406762.contents t).map (fun c => N + c)).prod : ℤ) : ℚ)
        = p477_F (p477_S r t) ^ 2 * p477_P (p477_S r t) ((N : ℚ) - (r : ℚ) + 1) := by
    intro t ht
    rw [OMA.S_mo_406762.partitions] at ht
    obtain ⟨hok, hs⟩ := p477_parts_ok r r r t ht
    have hlen : t.length ≤ r := by
      have := p477_ok_len t r hok
      omega
    rw [Int.cast_mul, Int.cast_pow, p477_dim t r r hok hlen, p477_contents t r r N hok hlen]
  have h2 : (OMA.S_mo_406762.partitions r).map (fun t => ((((OMA.S_mo_406762.dim t : ℤ)) ^ 2
        * ((OMA.S_mo_406762.contents t).map (fun c => N + c)).prod : ℤ) : ℚ))
      = (OMA.S_mo_406762.partitions r).map
        (fun t => (fun T : Finset ℕ => p477_F T ^ 2 * p477_P T ((N : ℚ) - (r : ℚ) + 1)) (p477_S r t)) :=
    List.map_congr_left hterm
  have h3 := p477_parts_sum r (fun T : Finset ℕ => p477_F T ^ 2 * p477_P T ((N : ℚ) - (r : ℚ) + 1)) r r r
    (Nat.le_refl r) (Nat.le_refl r)
  rw [← OMA.S_mo_406762.partitions] at h3
  rw [p477_cast_sum, h2, h3, p477_G r _ r (Nat.le_refl r) (r + r) (Nat.le_refl _), Int.cast_mul, Int.cast_pow,
    Int.cast_natCast, show (N : ℚ) - (r : ℚ) + 1 + (r : ℚ) - 1 = (N : ℚ) by ring]

end Mo406762Corrected

open OMA.S_mo_406762 Mo406762Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_406762.main := by
  intro r N
  exact Int.cast_injective (p477_main_q r N)
