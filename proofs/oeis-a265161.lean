import OMAStatements.S_oeis_a265161

import Mathlib

/-!
# A265161: Conjecture 2 with the exponent k + 1

A005836(m+1) is the binary expansion of m read in base 3, and A191107(n) = 3*A005836(n) + 1; the rest is
arithmetic with powers of 3.
-/

namespace A265161Corrected
open OMA.S_oeis_a265161

def p141B (m : ℕ) : ℕ := Nat.ofDigits 3 (Nat.digits 2 m)

lemma p141B_zero : p141B 0 = 0 := by
  simp only [p141B, Nat.digits_zero, Nat.ofDigits_nil]

lemma p141B_bit (r m : ℕ) (hr : r < 2) : p141B (r + 2 * m) = r + 3 * p141B m := by
  by_cases h : r = 0 ∧ m = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp only [p141B, mul_zero, add_zero, Nat.digits_zero, Nat.ofDigits_nil]
  · unfold p141B
    rw [Nat.digits_add 2 (by norm_num) r m hr (by omega), Nat.ofDigits_cons]

lemma p141B_two_mul (m : ℕ) : p141B (2 * m) = 3 * p141B m := by
  have h := p141B_bit 0 m (by norm_num)
  simpa only [zero_add] using h

lemma p141B_two_mul_add_one (m : ℕ) : p141B (2 * m + 1) = 3 * p141B m + 1 := by
  have h := p141B_bit 1 m (by norm_num)
  rw [add_comm 1 (2 * m), add_comm 1 (3 * p141B m)] at h
  exact h

lemma p141B_succ_lt (j : ℕ) : p141B j < p141B (j + 1) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    obtain ⟨i, hi | hi⟩ := Nat.even_or_odd' j
    · subst hi
      rw [p141B_two_mul, p141B_two_mul_add_one]
      omega
    · subst hi
      have e : 2 * i + 1 + 1 = 2 * (i + 1) := by ring
      rw [e, p141B_two_mul, p141B_two_mul_add_one]
      have := ih i (by omega)
      omega

lemma p141B_strictMono : StrictMono p141B := strictMono_nat_of_lt_succ p141B_succ_lt

lemma p141_digits3 (m : ℕ) (hm : 0 < m) : Nat.digits 3 m = (m % 3) :: Nat.digits 3 (m / 3) := by
  have e : m = m % 3 + 3 * (m / 3) := (Nat.mod_add_div m 3).symm
  conv_lhs => rw [e]
  exact Nat.digits_add 3 (by norm_num) _ _ (Nat.mod_lt _ (by norm_num))
    (by omega)

lemma p141_P_B (j : ℕ) : 2 ∉ Nat.digits 3 (p141B j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      simp only [p141B_zero, Nat.digits_zero, List.not_mem_nil, not_false_eq_true]
    obtain ⟨i, hi | hi⟩ := Nat.even_or_odd' j
    · subst hi
      rw [p141B_two_mul]
      rcases Nat.eq_zero_or_pos (p141B i) with h0 | h0
      · rw [h0]; simp only [mul_zero, Nat.digits_zero, List.not_mem_nil, not_false_eq_true]
      · rw [p141_digits3 _ (by omega)]
        have e1 : 3 * p141B i % 3 = 0 := by omega
        have e2 : 3 * p141B i / 3 = p141B i := by omega
        rw [e1, e2, List.mem_cons, not_or]
        exact ⟨by norm_num, ih i (by omega)⟩
    · subst hi
      rw [p141B_two_mul_add_one, p141_digits3 _ (by omega)]
      have e1 : (3 * p141B i + 1) % 3 = 1 := by omega
      have e2 : (3 * p141B i + 1) / 3 = p141B i := by omega
      rw [e1, e2, List.mem_cons, not_or]
      exact ⟨by norm_num, ih i (by omega)⟩

lemma p141_B_of_P (m : ℕ) (hm : 2 ∉ Nat.digits 3 m) : ∃ j, p141B j = m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact ⟨0, by rw [h0, p141B_zero]⟩
    rw [p141_digits3 m h0, List.mem_cons, not_or] at hm
    obtain ⟨i, hi⟩ := ih (m / 3) (by omega) hm.2
    have hd : m % 3 < 2 := by have := hm.1; omega
    refine ⟨m % 3 + 2 * i, ?_⟩
    rw [p141B_bit _ _ hd, hi]
    omega

lemma p141_range_B : Set.range p141B = Set.ofPred (fun m => 2 ∉ Nat.digits 3 m) := by
  ext m
  constructor
  · rintro ⟨j, rfl⟩
    exact p141_P_B j
  · intro hm
    exact p141_B_of_P m hm

lemma p141_nth_P : Nat.nth (fun m => 2 ∉ Nat.digits 3 m) = p141B := by
  have hinf : (Set.ofPred (fun m => 2 ∉ Nat.digits 3 m)).Infinite := by
    rw [← p141_range_B]
    exact Set.infinite_range_of_injective p141B_strictMono.injective
  refine (StrictMono.range_inj (Nat.nth_strictMono hinf) p141B_strictMono).1 ?_
  rw [Nat.range_nth_of_infinite hinf, p141_range_B]

lemma p141_In_iff (x : ℕ) : InA191107 x ↔ ∃ j, x = 3 * p141B j + 1 := by
  constructor
  · intro h
    induction h with
    | base => exact ⟨0, by rw [p141B_zero]⟩
    | step1 _ ih =>
      obtain ⟨j, rfl⟩ := ih
      exact ⟨2 * j, by rw [p141B_two_mul]; omega⟩
    | step2 _ ih =>
      obtain ⟨j, rfl⟩ := ih
      exact ⟨2 * j + 1, by rw [p141B_two_mul_add_one]⟩
  · rintro ⟨j, rfl⟩
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        rw [p141B_zero]
        exact InA191107.base
      obtain ⟨i, hi | hi⟩ := Nat.even_or_odd' j
      · subst hi
        have h := InA191107.step1 (ih i (by omega))
        rw [p141B_two_mul]
        have e : 3 * (3 * p141B i + 1) - 2 = 3 * (3 * p141B i) + 1 := by omega
        rwa [e] at h
      · subst hi
        have h := InA191107.step2 (ih i (by omega))
        rw [p141B_two_mul_add_one]
        exact h

lemma p141_nth_In : Nat.nth InA191107 = fun j => 3 * p141B j + 1 := by
  have hsm : StrictMono (fun j => 3 * p141B j + 1) := by
    intro a b hab
    have := p141B_strictMono hab
    simp only
    omega
  have hr : Set.range (fun j => 3 * p141B j + 1) = Set.ofPred InA191107 := by
    ext x
    rw [Set.mem_range]
    change _ ↔ InA191107 x
    rw [p141_In_iff]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j, hj.symm⟩
    · rintro ⟨j, hj⟩; exact ⟨j, hj.symm⟩
  have hinf : (Set.ofPred InA191107).Infinite := by
    rw [← hr]
    exact Set.infinite_range_of_injective hsm.injective
  refine (StrictMono.range_inj (Nat.nth_strictMono hinf) hsm).1 ?_
  rw [Nat.range_nth_of_infinite hinf, hr]

lemma p141B_shift (k : ℕ) : ∀ q r : ℕ, r < 2 ^ k →
    p141B (r + 2 ^ k * q) = p141B r + 3 ^ k * p141B q := by
  induction k with
  | zero =>
    intro q r hr
    have : r = 0 := by rw [pow_zero] at hr; omega
    subst this
    simp only [pow_zero, one_mul, zero_add, p141B_zero]
  | succ k ih =>
    intro q r hr
    have hr' : r % 2 + 2 * (r / 2) = r := Nat.mod_add_div r 2
    have hlt : r / 2 < 2 ^ k := by rw [pow_succ] at hr; omega
    have e : r + 2 ^ (k + 1) * q = r % 2 + 2 * (r / 2 + 2 ^ k * q) := by
      rw [pow_succ]; nth_rewrite 1 [← hr']; ring
    rw [e, p141B_bit _ _ (Nat.mod_lt _ (by norm_num)), ih q _ hlt]
    conv_rhs => rw [← hr', p141B_bit _ _ (Nat.mod_lt _ (by norm_num))]
    ring

lemma p141B_ones (k : ℕ) : 2 * p141B (2 ^ k - 1) + 1 = 3 ^ k := by
  induction k with
  | zero => simp only [pow_zero, Nat.sub_self, p141B_zero, mul_zero, zero_add]
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have e : 2 ^ (k + 1) - 1 = 1 + 2 * (2 ^ k - 1) := by rw [pow_succ]; omega
    rw [e, p141B_bit 1 _ (by norm_num), pow_succ, ← ih]
    ring

/-- core: the A005836 term at 2^K (2(N+1)-1). -/
lemma p141_core (N K : ℕ) :
    A005836 (2 ^ K * (2 * (N + 1) - 1)) =
      p141B (2 ^ K - 1) + 3 ^ (K + 1) * p141B N := by
  unfold A005836
  rw [p141_nth_P]
  have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have e : 2 ^ K * (2 * (N + 1) - 1) - 1 = (2 ^ K - 1) + 2 ^ (K + 1) * N := by
    have e2 : 2 * (N + 1) - 1 = 2 * N + 1 := by omega
    rw [e2, pow_succ]
    have : 2 ^ K * (2 * N + 1) = 2 ^ K * 2 * N + 2 ^ K := by ring
    omega
  rw [e, p141B_shift (K + 1) N _ (by rw [pow_succ]; omega)]

end A265161Corrected

open OMA.S_oeis_a265161 A265161Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a265161.main := by
  intro n hn k hk
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  have hc := p141B_ones K
  have hA : A (N + 1) (K + 1) =
      18 * p141B (2 ^ K - 1) + 8 + 9 * (3 ^ (K + 1) * p141B N) := by
    unfold A A265159
    rw [Nat.add_sub_cancel, p141_core N K]
    generalize 3 ^ (K + 1) * p141B N = u
    rw [pow_succ 3 K, ← hc]
    omega
  have hB : A191107 (N + 1) = 3 * p141B N + 1 := by
    unfold A191107
    rw [Nat.add_sub_cancel, p141_nth_In]
  have h3 : (3 : ℤ) ^ (K + 1) = 3 * (2 * (p141B (2 ^ K - 1) : ℤ) + 1) := by
    have h := congrArg (Nat.cast (R := ℤ)) hc
    push_cast at h
    rw [pow_succ, ← h]
    ring
  rw [hA, hB]
  push_cast
  rw [pow_succ (3 : ℤ) (K + 1), h3]
  ring
