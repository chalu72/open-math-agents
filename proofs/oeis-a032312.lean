import OMAStatements.S_oeis_a032312

import Mathlib

/-!
# OEIS A032312 with squared factors: the Gauss congruences hold

Expanding the product, a(N) is the sum, over sets t of pairs (block size, colour) with total size N, of the
multinomial coefficient N!/∏ (sizes)!; so a(N) is a natural number A(N). For a prime p split the sets for p·N: if
some size is not divisible by p and p^k divides the total, the multinomial coefficient is divisible by p^k; the sets
with all sizes divisible by p correspond to the sets for N with sizes multiplied by p, and for these
multinomial(p·w) − multinomial(w) is divisible by p^(v_p(total)+1). The last fact follows by induction on the
number of parts from the congruence C(pm, pb) ≡ C(m, b) (mod p^(j+1)) for p^j | m, which comes from
(1+X)^p ≡ 1+X^p (mod p) raised to the power m.
-/

namespace OeisA032312Corrected
open OMA.S_oeis_a032312 Polynomial

/-- Lemma A: `C(p m, p b) ≡ C(m, b)` modulo `p ^ (j + 1)` whenever `p ^ j ∣ m`. -/
lemma p253_lemA (p : ℕ) (hp : p.Prime) (j m b : ℕ) (hm : p ^ j ∣ m) :
    ((p : ℤ) ^ (j + 1)) ∣ ((Nat.choose (p * m) (p * b) : ℤ) - (Nat.choose m b : ℤ)) := by
  obtain ⟨c, rfl⟩ := hm
  have h1 : ((p : ℕ) : Polynomial ℤ) ∣
      (1 + Polynomial.X) ^ p - (1 + Polynomial.X ^ p) := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (1 : Polynomial ℤ) Polynomial.X
    refine ⟨1 * Polynomial.X * r, ?_⟩
    rw [hr, one_pow]
    ring
  have h2 := dvd_sub_pow_of_dvd_sub h1 j
  have h3 : ((p : Polynomial ℤ) ^ (j + 1)) ∣
      (((1 + Polynomial.X) ^ p) ^ p ^ j) ^ c - ((1 + Polynomial.X ^ p) ^ p ^ j) ^ c :=
    dvd_trans h2 (sub_dvd_pow_sub_pow _ _ c)
  have h4 : (((1 + Polynomial.X : Polynomial ℤ) ^ p) ^ p ^ j) ^ c
      = (1 + Polynomial.X) ^ (p * (p ^ j * c)) := by
    simp only [← pow_mul, mul_assoc]
  have h5 : ((1 + Polynomial.X ^ p : Polynomial ℤ) ^ p ^ j) ^ c
      = Polynomial.expand ℤ p ((1 + Polynomial.X) ^ (p ^ j * c)) := by
    simp only [map_pow, map_add, map_one, Polynomial.expand_X, ← pow_mul]
  have hC : (Polynomial.C ((p : ℤ) ^ (j + 1)) : Polynomial ℤ) = (p : Polynomial ℤ) ^ (j + 1) := by
    rw [map_pow, map_natCast]
  rw [h4, h5, ← hC] at h3
  have h7 := (Polynomial.C_dvd_iff_dvd_coeff _ _).1 h3 (p * b)
  rw [Polynomial.coeff_sub, Polynomial.coeff_one_add_X_pow, Polynomial.coeff_expand_mul' hp.pos,
    Polynomial.coeff_one_add_X_pow] at h7
  exact h7

/-- Lemma B: `v_p(T) ≤ v_p(C(T, S)) + v_p(S)` for `1 ≤ S ≤ T`. -/
lemma p253_lemB (p : ℕ) [Fact p.Prime] (S T : ℕ) (hS : S ≠ 0) (h : S ≤ T) :
    padicValNat p T ≤ padicValNat p (T.choose S) + padicValNat p S := by
  obtain ⟨t, rfl⟩ : ∃ t, S = t + 1 := ⟨S - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  have h1 := Nat.add_one_mul_choose_eq n t
  have h2 : n.choose t ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h3 : (n + 1).choose (t + 1) ≠ 0 := (Nat.choose_pos h).ne'
  have h4 := congrArg (padicValNat p) h1
  rw [padicValNat.mul (by omega : n + 1 ≠ 0) h2, padicValNat.mul h3 (by omega : t + 1 ≠ 0)] at h4
  omega

/-- The multinomial congruence `M(p T; p w) ≡ M(T; w)` modulo `p ^ (v_p(T) + 1)`. -/
lemma p253_mcong (p : ℕ) (hp : p.Prime) {α : Type*} [DecidableEq α] (w : α → ℕ) (U : Finset α) :
    (∑ i ∈ U, w i) ≠ 0 →
    ((p : ℤ) ^ (padicValNat p (∑ i ∈ U, w i) + 1)) ∣
      ((Nat.multinomial U (fun x => p * w x) : ℤ) - (Nat.multinomial U w : ℤ)) := by
  have hfact : Fact p.Prime := ⟨hp⟩
  induction U using Finset.induction_on with
  | empty => intro h; exact absurd Finset.sum_empty h
  | insert i U hi ih =>
    intro hT
    have e1 : Nat.multinomial (insert i U) (fun x => p * w x)
        = (p * (w i + ∑ x ∈ U, w x)).choose (p * w i) * Nat.multinomial U (fun x => p * w x) := by
      rw [Nat.multinomial_insert hi, ← Finset.mul_sum, ← mul_add]
    have e2 : Nat.multinomial (insert i U) w
        = (w i + ∑ x ∈ U, w x).choose (w i) * Nat.multinomial U w := Nat.multinomial_insert hi w
    rw [Finset.sum_insert hi] at hT ⊢
    rw [e1, e2]
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ x ∈ U, w x := ⟨_, rfl⟩
    rw [← hS] at hT ih ⊢
    have hA := p253_lemA p hp (padicValNat p (w i + S)) (w i + S) (w i) pow_padicValNat_dvd
    have hsplit : ((((p * (w i + S)).choose (p * w i) * Nat.multinomial U (fun x => p * w x) : ℕ) : ℤ)
          - (((w i + S).choose (w i) * Nat.multinomial U w : ℕ) : ℤ))
        = (((p * (w i + S)).choose (p * w i) : ℤ) - ((w i + S).choose (w i) : ℤ))
            * (Nat.multinomial U (fun x => p * w x) : ℤ)
          + ((w i + S).choose (w i) : ℤ)
            * ((Nat.multinomial U (fun x => p * w x) : ℤ) - (Nat.multinomial U w : ℤ)) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      ring
    rw [hsplit]
    refine dvd_add (Dvd.dvd.mul_right hA _) ?_
    by_cases hS0 : S = 0
    · have hz : ∀ x ∈ U, w x = 0 := by
        intro x hx
        have h1 := Finset.single_le_sum (f := w) (fun y _ => Nat.zero_le _) hx
        omega
      have hc : Nat.multinomial U (fun x => p * w x) = Nat.multinomial U w :=
        Nat.multinomial_congr (fun x hx => by rw [hz x hx, mul_zero])
      rw [hc, sub_self, mul_zero]
      exact dvd_zero _
    · have hih := ih hS0
      have hB := p253_lemB p S (w i + S) hS0 (Nat.le_add_left _ _)
      have hsym : (w i + S).choose (w i) = (w i + S).choose S := Nat.choose_symm_add
      have hY : ((p : ℤ) ^ padicValNat p ((w i + S).choose (w i))) ∣
          (((w i + S).choose (w i) : ℕ) : ℤ) := by
        rw [← Nat.cast_pow]
        exact Int.natCast_dvd_natCast.2 pow_padicValNat_dvd
      have hm := mul_dvd_mul hY hih
      rw [← pow_add] at hm
      refine dvd_trans (pow_dvd_pow _ ?_) hm
      rw [hsym]
      omega

/-- A multinomial with a part not divisible by `p` is divisible by every power of `p` dividing the total. -/
lemma p253_nondiv (p : ℕ) (hp : p.Prime) (k N : ℕ) (hN : p ^ k ∣ N) {α : Type*} [DecidableEq α]
    (w : α → ℕ) (U : Finset α) (hU : ∑ i ∈ U, w i = N) (i : α) (hi : i ∈ U) (hd : ¬ p ∣ w i) :
    p ^ k ∣ Nat.multinomial U w := by
  have h1 : U = insert i (U.erase i) := (Finset.insert_erase hi).symm
  have h2 : w i + ∑ x ∈ U.erase i, w x = N := by
    rw [Finset.add_sum_erase U w hi]
    exact hU
  rw [h1, Nat.multinomial_insert (Finset.notMem_erase i U), h2]
  apply Dvd.dvd.mul_right
  have hw : w i ≠ 0 := fun h => hd (h ▸ dvd_zero p)
  obtain ⟨t, ht⟩ : ∃ t, w i = t + 1 := ⟨w i - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h3 := Nat.add_one_mul_choose_eq n t
  rw [ht, hn]
  have h4 : p ^ k ∣ (n + 1).choose (t + 1) * (t + 1) := by
    rw [← h3, ← hn]
    exact Dvd.dvd.mul_right hN _
  have hc : Nat.Coprime (p ^ k) (t + 1) :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [← ht]; exact hd))
  exact Nat.Coprime.dvd_of_dvd_mul_right hc h4

/-- weight of an index `(k, c)`: the block size `k + 1`. -/
def p253_w (x : ℕ × Bool) : ℕ := x.1 + 1

/-- index set of the factors: two copies of `range N`. -/
def p253_I (N : ℕ) : Finset (ℕ × Bool) := Finset.range N ×ˢ (Finset.univ : Finset Bool)

/-- the sets of factors of total weight `N`. -/
def p253_F (N : ℕ) : Finset (Finset (ℕ × Bool)) :=
  (p253_I N).powerset.filter (fun t => ∑ i ∈ t, p253_w i = N)

/-- the sequence as a sum of multinomial coefficients. -/
def p253_A (N : ℕ) : ℕ := ∑ t ∈ p253_F N, Nat.multinomial t p253_w

lemma p253_mem_F (N : ℕ) (t : Finset (ℕ × Bool)) :
    t ∈ p253_F N ↔ ∑ i ∈ t, p253_w i = N := by
  unfold p253_F p253_I
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun h => h.2, fun h => ⟨fun x hx => ?_, h⟩⟩
  rw [Finset.mem_product, Finset.mem_range]
  have h1 : p253_w x ≤ ∑ i ∈ t, p253_w i :=
    Finset.single_le_sum (f := p253_w) (fun i _ => Nat.zero_le _) hx
  refine ⟨?_, Finset.mem_univ _⟩
  rw [h] at h1
  unfold p253_w at h1
  omega

lemma p253_prod (N : ℕ) :
    (∏ k ∈ Finset.range N,
      (1 + Polynomial.C (1 / ((k + 1).factorial : ℚ)) * Polynomial.X ^ (k + 1) : Polynomial ℚ) ^ 2)
    = ∑ t ∈ (p253_I N).powerset,
        Polynomial.C (∏ i ∈ t, (1 / ((p253_w i).factorial : ℚ)))
          * Polynomial.X ^ (∑ i ∈ t, p253_w i) := by
  have h1 : (∏ k ∈ Finset.range N,
      (1 + Polynomial.C (1 / ((k + 1).factorial : ℚ)) * Polynomial.X ^ (k + 1) : Polynomial ℚ) ^ 2)
      = ∏ x ∈ p253_I N,
        (1 + Polynomial.C (1 / ((p253_w x).factorial : ℚ)) * Polynomial.X ^ (p253_w x) :
          Polynomial ℚ) := by
    unfold p253_I
    rw [Finset.prod_product]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    rw [Fintype.prod_bool, sq]
    rfl
  rw [h1, Finset.prod_one_add]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_prod]

/-- Expansion: `a N` is the natural number `p253_A N`. -/
lemma p253_expand (N : ℕ) : a N = (p253_A N : ℚ) := by
  unfold a
  rw [p253_prod, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  unfold p253_A p253_F
  rw [Nat.cast_sum, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  by_cases h : ∑ i ∈ t, p253_w i = N
  · rw [if_pos h.symm, if_pos h]
    have hs := Nat.multinomial_spec t p253_w
    rw [h] at hs
    have hs' : ((∏ i ∈ t, (p253_w i).factorial : ℕ) : ℚ) * (Nat.multinomial t p253_w : ℚ)
        = (N.factorial : ℚ) := by
      rw [← Nat.cast_mul, hs]
    have hne : ((∏ i ∈ t, (p253_w i).factorial : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 (fun i _ => Nat.factorial_ne_zero _))
    have hP : (∏ i ∈ t, (1 / ((p253_w i).factorial : ℚ)))
        = 1 / ((∏ i ∈ t, (p253_w i).factorial : ℕ) : ℚ) := by
      rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
    rw [hP, ← hs', mul_one_div]
    exact mul_div_cancel_left₀ _ hne
  · rw [if_neg (fun h' => h h'.symm), if_neg h, mul_zero]

/-- the map `(k, c) ↦ (p (k + 1) - 1, c)` multiplying the weight by `p`. -/
def p253_phi (p : ℕ) (x : ℕ × Bool) : ℕ × Bool := (p * (x.1 + 1) - 1, x.2)

/-- its inverse on weights divisible by `p`. -/
def p253_psi (p : ℕ) (x : ℕ × Bool) : ℕ × Bool := ((x.1 + 1) / p - 1, x.2)

lemma p253_w_phi (p : ℕ) (hp : 0 < p) (x : ℕ × Bool) :
    p253_w (p253_phi p x) = p * p253_w x := by
  have h0 : 1 ≤ p * (x.1 + 1) := Nat.mul_pos hp (Nat.succ_pos _)
  show p * (x.1 + 1) - 1 + 1 = p * (x.1 + 1)
  omega

lemma p253_psi_phi (p : ℕ) (hp : 0 < p) (x : ℕ × Bool) : p253_psi p (p253_phi p x) = x := by
  have h0 : 1 ≤ p * (x.1 + 1) := Nat.mul_pos hp (Nat.succ_pos _)
  have h1 : (p * (x.1 + 1) - 1 + 1) / p = x.1 + 1 := by
    rw [Nat.sub_add_cancel h0]
    exact Nat.mul_div_cancel_left _ hp
  refine Prod.ext ?_ rfl
  show (p * (x.1 + 1) - 1 + 1) / p - 1 = x.1
  omega

lemma p253_phi_psi (p : ℕ) (x : ℕ × Bool) (h : p ∣ p253_w x) : p253_phi p (p253_psi p x) = x := by
  obtain ⟨q, hq⟩ := h
  unfold p253_w at hq
  have hp : 0 < p := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hq; omega)
  have hq0 : 0 < q := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hq; omega)
  have h1 : (x.1 + 1) / p = q := by
    rw [hq]
    exact Nat.mul_div_cancel_left q hp
  have h2 : p * ((x.1 + 1) / p - 1 + 1) = x.1 + 1 := by
    rw [h1, Nat.sub_add_cancel hq0]
    exact hq.symm
  refine Prod.ext ?_ rfl
  show p * ((x.1 + 1) / p - 1 + 1) - 1 = x.1
  omega

/-- The sets with all weights divisible by `p` correspond to the sets of total weight `N`. -/
lemma p253_div_part (p : ℕ) (hp : 0 < p) (N : ℕ) :
    ∑ t ∈ (p253_F (p * N)).filter (fun t => ∀ i ∈ t, p ∣ p253_w i), Nat.multinomial t p253_w
    = ∑ t ∈ p253_F N, Nat.multinomial t (fun i => p * p253_w i) := by
  have hinj : Function.Injective (p253_phi p) :=
    Function.LeftInverse.injective (p253_psi_phi p hp)
  symm
  refine Finset.sum_nbij' (fun t => t.image (p253_phi p)) (fun t => t.image (p253_psi p))
    ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [p253_mem_F] at ht
    rw [Finset.mem_filter, p253_mem_F]
    constructor
    · rw [Finset.sum_image hinj.injOn]
      simp only [p253_w_phi p hp]
      rw [← Finset.mul_sum, ht]
    · intro i hi
      rw [Finset.mem_image] at hi
      obtain ⟨x, _, rfl⟩ := hi
      rw [p253_w_phi p hp]
      exact dvd_mul_right _ _
  · intro t ht
    rw [Finset.mem_filter, p253_mem_F] at ht
    obtain ⟨hs, hd⟩ := ht
    rw [p253_mem_F]
    have hinj2 : Set.InjOn (p253_psi p) (t : Set (ℕ × Bool)) := by
      intro x hx y hy h
      calc x = p253_phi p (p253_psi p x) := (p253_phi_psi p x (hd x (Finset.mem_coe.1 hx))).symm
        _ = p253_phi p (p253_psi p y) := by rw [h]
        _ = y := p253_phi_psi p y (hd y (Finset.mem_coe.1 hy))
    rw [Finset.sum_image hinj2]
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [Finset.mul_sum, ← hs]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [← p253_w_phi p hp, p253_phi_psi p x (hd x hx)]
  · intro t _
    show (t.image (p253_phi p)).image (p253_psi p) = t
    have hid : p253_psi p ∘ p253_phi p = id := _root_.funext (p253_psi_phi p hp)
    rw [Finset.image_image, hid, Finset.image_id]
  · intro t ht
    rw [Finset.mem_filter] at ht
    show (t.image (p253_psi p)).image (p253_phi p) = t
    have hid : t.image (p253_phi p ∘ p253_psi p) = t.image id :=
      Finset.image_congr (fun x hx => p253_phi_psi p x (ht.2 x (Finset.mem_coe.1 hx)))
    rw [Finset.image_image, hid, Finset.image_id]
  · intro t _
    show Nat.multinomial t (fun i => p * p253_w i)
      = Nat.multinomial (t.image (p253_phi p)) p253_w
    unfold Nat.multinomial
    rw [Finset.sum_image hinj.injOn, Finset.prod_image hinj.injOn]
    simp only [p253_w_phi p hp]

/-- The Gauss congruence for the natural-number sequence. -/
lemma p253_gauss (p : ℕ) (hp : p.Prime) (n j : ℕ) (hn : 1 ≤ n) :
    ((p : ℤ) ^ (j + 1)) ∣ ((p253_A (n * p ^ (j + 1)) : ℤ) - (p253_A (n * p ^ j) : ℤ)) := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have hNe : n * p ^ (j + 1) = p * (n * p ^ j) := by
    rw [pow_succ]
    ring
  rw [hNe]
  generalize hN : n * p ^ j = N
  have hN0 : N ≠ 0 := by
    rw [← hN]
    exact Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)
  have hjN : p ^ j ∣ N := ⟨n, by rw [← hN, mul_comm]⟩
  have hjN1 : p ^ (j + 1) ∣ p * N := ⟨n, by rw [← hN, pow_succ]; ring⟩
  have h1 : ((p : ℤ) ^ (j + 1)) ∣ ∑ t ∈ p253_F N,
      ((Nat.multinomial t (fun i => p * p253_w i) : ℤ) - (Nat.multinomial t p253_w : ℤ)) := by
    refine Finset.dvd_sum (fun t ht => ?_)
    rw [p253_mem_F] at ht
    have h := p253_mcong p hp p253_w t (by rw [ht]; exact hN0)
    rw [ht] at h
    refine dvd_trans (pow_dvd_pow _ ?_) h
    have hv := (padicValNat_dvd_iff_le hN0).1 hjN
    omega
  have h2 : ((p : ℤ) ^ (j + 1)) ∣
      ∑ t ∈ (p253_F (p * N)).filter (fun t => ¬ ∀ i ∈ t, p ∣ p253_w i),
        (Nat.multinomial t p253_w : ℤ) := by
    refine Finset.dvd_sum (fun t ht => ?_)
    rw [Finset.mem_filter, p253_mem_F] at ht
    obtain ⟨hs, hd⟩ := ht
    have hd' : ∃ i ∈ t, ¬ p ∣ p253_w i := by
      by_contra hc
      exact hd (fun i hi => by
        by_contra hx
        exact hc ⟨i, hi, hx⟩)
    obtain ⟨i, hi, hid⟩ := hd'
    have h := p253_nondiv p hp (j + 1) (p * N) hjN1 p253_w t hs i hi hid
    rw [← Nat.cast_pow]
    exact Int.natCast_dvd_natCast.2 h
  have key : ((p253_A (p * N) : ℤ) - (p253_A N : ℤ))
      = (∑ t ∈ p253_F N,
          ((Nat.multinomial t (fun i => p * p253_w i) : ℤ) - (Nat.multinomial t p253_w : ℤ)))
        + ∑ t ∈ (p253_F (p * N)).filter (fun t => ¬ ∀ i ∈ t, p ∣ p253_w i),
            (Nat.multinomial t p253_w : ℤ) := by
    unfold p253_A
    rw [← Finset.sum_filter_add_sum_filter_not (p253_F (p * N)) (fun t => ∀ i ∈ t, p ∣ p253_w i),
      p253_div_part p hp.pos N, Finset.sum_sub_distrib, Nat.cast_add, Nat.cast_sum, Nat.cast_sum,
      Nat.cast_sum]
    ring
  rw [key]
  exact dvd_add h1 h2

end OeisA032312Corrected

open OMA.S_oeis_a032312 OeisA032312Corrected Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a032312.main := by
  intro p n k hp hn hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨z, hz⟩ := p253_gauss p hp n j hn
  refine ⟨z, ?_⟩
  rw [Nat.add_sub_cancel, p253_expand, p253_expand]
  have h := congrArg (fun x : ℤ => (x : ℚ)) hz
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_pow] at h
  exact h
