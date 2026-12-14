import OMAStatements.S_mo_359217

import Mathlib

/-!
# MathOverflow 359217: the asker's formula counts the residues n modulo the primorial P with gcd(n^2 + 1, P) = 1

The count is multiplicative over coprime moduli (Chinese remainder theorem), and for a prime p the congruence
x^2 = -1 has 1, 0 or 2 solutions modulo p according to p = 2, p = 3 mod 4, p = 1 mod 4.
-/

namespace MO359217Corrected
open OMA.S_mo_359217

theorem p81_crt_count (a b : ℕ) (hab : Nat.Coprime a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (A B : ℕ → Prop) [DecidablePred A] [DecidablePred B]
    (hA : ∀ n, A n ↔ A (n % a)) (hB : ∀ n, B n ↔ B (n % b)) :
    ((Finset.range (a * b)).filter (fun n => A n ∧ B n)).card
      = ((Finset.range a).filter A).card * ((Finset.range b).filter B).card := by
  rw [← Finset.card_product, ← Finset.filter_product]
  apply Finset.card_bij (fun n _ => (n % a, n % b))
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hn ⊢
    exact ⟨⟨Nat.mod_lt _ (Nat.pos_of_ne_zero ha), Nat.mod_lt _ (Nat.pos_of_ne_zero hb)⟩,
      (hA n).mp hn.2.1, (hB n).mp hn.2.2⟩
  · intro n1 h1 n2 h2 he
    simp only [Finset.mem_filter, Finset.mem_range] at h1 h2
    simp only [Prod.mk.injEq] at he
    have hm : n1 ≡ n2 [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨he.1, he.2⟩
    unfold Nat.ModEq at hm
    rwa [Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] at hm
  · rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hxy
    obtain ⟨⟨hx, hy⟩, hAx, hBy⟩ := hxy
    obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hab x y
    have e1 : k % a = x := by unfold Nat.ModEq at hk1; rw [hk1, Nat.mod_eq_of_lt hx]
    have e2 : k % b = y := by unfold Nat.ModEq at hk2; rw [hk2, Nat.mod_eq_of_lt hy]
    refine ⟨k % (a * b), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ (Nat.pos_of_ne_zero (Nat.mul_ne_zero ha hb)), ?_, ?_⟩
      · rw [hA, Nat.mod_mul_right_mod, e1]; exact hAx
      · rw [hB, Nat.mod_mul_left_mod, e2]; exact hBy
    · simp only [Prod.mk.injEq]
      exact ⟨by rw [Nat.mod_mul_right_mod, e1], by rw [Nat.mod_mul_left_mod, e2]⟩

theorem p81_cop_mod (n M : ℕ) :
    Nat.Coprime (n ^ 2 + 1) M ↔ Nat.Coprime ((n % M) ^ 2 + 1) M := by
  have h : (n ^ 2 + 1) % M = ((n % M) ^ 2 + 1) % M := by
    rw [Nat.add_mod, Nat.pow_mod]; conv_rhs => rw [Nat.add_mod, Nat.pow_mod, Nat.mod_mod]
  unfold Nat.Coprime
  rw [Nat.gcd_comm, Nat.gcd_rec, h, ← Nat.gcd_rec, Nat.gcd_comm]

def p81C (M : ℕ) : ℕ := ((Finset.range M).filter (fun n => Nat.Coprime (n ^ 2 + 1) M)).card

theorem p81_C_mul (M p : ℕ) (h : Nat.Coprime M p) (hM : M ≠ 0) (hp : p ≠ 0) :
    p81C (M * p) = p81C M * p81C p := by
  unfold p81C
  rw [← p81_crt_count M p h hM hp]
  · congr 1
    apply Finset.filter_congr
    intro n _
    exact Nat.coprime_mul_iff_right
  · intro n; exact p81_cop_mod n M
  · intro n; exact p81_cop_mod n p

theorem p81_prim_step (n : ℕ) :
    primorial (n + 1) = if (n + 1).Prime then primorial n * (n + 1) else primorial n := by
  unfold primorial
  rw [Finset.range_add_one (n := n + 1), Finset.filter_insert]
  split_ifs with h
  · rw [Finset.prod_insert (by simp), mul_comm]
  · rfl

theorem p81_formula_step (n : ℕ) :
    formula (n + 1) = formula n * (if (n + 1).Prime ∧ (n + 1) % 4 = 3 then n + 1 else 1)
      * (if (n + 1).Prime ∧ (n + 1) % 4 = 1 then n + 1 - 2 else 1) := by
  unfold formula
  rw [Finset.range_add_one (n := n + 1), Finset.filter_insert, Finset.filter_insert]
  split_ifs with h1 h2 h2
  · omega
  · rw [Finset.prod_insert (by simp)]; ring
  · rw [Finset.prod_insert (by simp)]; ring
  · ring

theorem p81_cop_prim (n : ℕ) (hp : (n + 1).Prime) : Nat.Coprime (primorial n) (n + 1) := by
  unfold primorial
  apply Nat.Coprime.prod_left
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_range] at hq
  exact (Nat.coprime_primes hq.2 hp).mpr (by omega)

theorem p81_C_prime (p : ℕ) (hp : p.Prime) :
    p81C p = if p % 4 = 3 then p else if p % 4 = 1 then p - 2 else 1 := by
  have := Fact.mk hp
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.range p) (fun r => p ∣ r ^ 2 + 1)
  have hC : p81C p = ((Finset.range p).filter (fun r => ¬ p ∣ r ^ 2 + 1)).card := by
    unfold p81C
    congr 1
    apply Finset.filter_congr
    intro r _
    exact Nat.coprime_comm.trans hp.coprime_iff_not_dvd
  rw [Finset.card_range] at hsplit
  have hroot : ∀ r : ℕ, p ∣ r ^ 2 + 1 ↔ ((r : ZMod p)) ^ 2 = -1 := by
    intro r
    rw [← ZMod.natCast_eq_zero_iff, eq_neg_iff_add_eq_zero]
    push_cast; rfl
  have h2 := hp.two_le
  split_ifs with h3 h1
  · have hD : (Finset.range p).filter (fun r => p ∣ r ^ 2 + 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _ hr
      exact ZMod.mod_four_ne_three_of_sq_eq_neg_one ((hroot r).mp hr) h3
    rw [hD, Finset.card_empty] at hsplit
    omega
  · obtain ⟨y, hy⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
    have hy2 : y ^ 2 = -1 := by rw [hy]; ring
    have hD : (Finset.range p).filter (fun r => p ∣ r ^ 2 + 1) = {y.val, (-y).val} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hr, hd⟩
        have h := (hroot r).mp hd
        rw [← hy2, sq_eq_sq_iff_eq_or_eq_neg] at h
        rcases h with h | h
        · left; rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt hr]
        · right; rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt hr]
      · rintro (h | h)
        · subst h; exact ⟨ZMod.val_lt y, by rw [hroot, ZMod.natCast_zmod_val]; exact hy2⟩
        · subst h; exact ⟨ZMod.val_lt _, by rw [hroot, ZMod.natCast_zmod_val, neg_sq]; exact hy2⟩
    have hne : y.val ≠ (-y).val := by
      intro h
      have h' : y = -y := ZMod.val_injective p h
      have h0 : (2 : ZMod p) * y = 0 := by linear_combination h'
      rcases mul_eq_zero.mp h0 with h0 | h0
      · have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
        rw [ZMod.natCast_eq_zero_iff] at this
        have := Nat.le_of_dvd (by norm_num) this
        omega
      · rw [h0] at hy2; norm_num at hy2
    rw [hD, Finset.card_pair hne] at hsplit
    omega
  · rcases hp.eq_two_or_odd with h | h
    · subst h; decide
    · omega

theorem p81_C_prim (n : ℕ) : p81C (primorial n) = formula n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [p81_prim_step, p81_formula_step]
    by_cases hp : (n + 1).Prime
    · rw [if_pos hp, p81_C_mul _ _ (p81_cop_prim n hp) (primorial_ne_zero n) (by omega), ih,
        p81_C_prime _ hp]
      by_cases h3 : (n + 1) % 4 = 3
      · rw [if_pos h3, if_pos ⟨hp, h3⟩, if_neg (fun h => by have := h.2; omega)]; ring
      · by_cases h1 : (n + 1) % 4 = 1
        · rw [if_neg h3, if_pos h1, if_neg (fun h => h3 h.2), if_pos ⟨hp, h1⟩]; ring
        · rw [if_neg h3, if_neg h1, if_neg (fun h => h3 h.2), if_neg (fun h => h1 h.2)]; ring
    · rw [if_neg hp, if_neg (fun h => hp h.1), if_neg (fun h => hp h.1), ih]; ring

end MO359217Corrected

open OMA.S_mo_359217 MO359217Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_359217.main := by
  intro q _
  rw [← p81_C_prim]
  unfold N p81C
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2, h1⟩
