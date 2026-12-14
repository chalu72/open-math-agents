import OMAStatements.S_oeis_a363415

import Mathlib

/-!
# OEIS A363415: the primes up to 197 that divide no term are Bala's list together with 139

Modulo p the product is multiplied by a fixed constant when n grows by p; for the fourteen primes of the list this
constant is a nonzero element of the prime field and no residue n < p gives a term divisible by p, and for every
other prime up to 197 an explicit term divisible by p is exhibited.
-/

namespace A363415Corrected
open OMA.S_oeis_a363415

theorem p86_val_succ (R : Type*) [CommRing R] (n : ℕ) :
    value R (n + 1) = value R n * factor R ((n + 1 : ℕ) : R) := by
  unfold value
  rw [Finset.prod_range_succ]

theorem p86_cast (p n : ℕ) :
    ((A n : ℤ) : ZMod p) = (value (ZMod p) n).re ∧
      ((B n : ℤ) : ZMod p) = (value (ZMod p) n).im := by
  induction n with
  | zero => exact ⟨by simp [A, value, QuadraticAlgebra.re_one], by simp [B, value, QuadraticAlgebra.im_one]⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [A, B] at h1 h2 ⊢
    rw [p86_val_succ, p86_val_succ]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, factor]
    push_cast
    rw [h1, h2]
    constructor <;> ring

def p86step (p k : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 + 5 * k * x.2 * (p - 1)) % p, (x.2 + k * x.1) % p)

def p86g (p : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 => p86step p (n + 1) (p86g p n)

theorem p86_spec (p : ℕ) (hp : 1 ≤ p) (n : ℕ) :
    (value (ZMod p) n).re = ((p86g p n).1 : ZMod p) ∧
      (value (ZMod p) n).im = ((p86g p n).2 : ZMod p) := by
  induction n with
  | zero => exact ⟨by simp [value, p86g, QuadraticAlgebra.re_one],
      by simp [value, p86g, QuadraticAlgebra.im_one]⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [p86_val_succ]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, factor, p86g, p86step,
      ZMod.natCast_mod]
    have hp1 : (((p - 1 : ℕ)) : ZMod p) = -1 := by
      rw [Nat.cast_sub hp, ZMod.natCast_self, Nat.cast_one, _root_.zero_sub]
    push_cast [hp1]
    rw [h1, h2]
    constructor <;> ring

theorem p86_period (p n : ℕ) :
    value (ZMod p) (n + p) = value (ZMod p) n * value (ZMod p) p := by
  induction n with
  | zero => rw [_root_.zero_add, show value (ZMod p) 0 = 1 by simp [value], _root_.one_mul]
  | succ n ih =>
    rw [show n + 1 + p = (n + p) + 1 by omega, p86_val_succ, ih, p86_val_succ,
      show (((n + p + 1 : ℕ)) : ZMod p) = ((n + 1 : ℕ) : ZMod p) by
        push_cast [ZMod.natCast_self]; ring]
    ring

theorem p86_iter (p r : ℕ) (c : ZMod p) (hc : value (ZMod p) p = ⟨c, 0⟩) (q : ℕ) :
    (value (ZMod p) (r + q * p)).re = c ^ q * (value (ZMod p) r).re ∧
      (value (ZMod p) (r + q * p)).im = c ^ q * (value (ZMod p) r).im := by
  induction q with
  | zero => simp
  | succ q ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [show r + (q + 1) * p = (r + q * p) + p by ring, p86_period, hc]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    rw [h1, h2]
    constructor <;> ring

theorem p86_typeone (p : ℕ) [hp : Fact p.Prime] (hc : ¬ p ∣ (p86g p p).1)
    (hi : p ∣ (p86g p p).2) (hr : ∀ r < p, ¬ p ∣ (p86g p r).1) : TypeOne p := by
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  intro n hdiv
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (A n) p).mpr hdiv
  rw [(p86_cast p n).1] at h0
  have hv : value (ZMod p) p = ⟨((p86g p p).1 : ZMod p), 0⟩ := by
    ext
    · exact (p86_spec p hp1 p).1
    · rw [(p86_spec p hp1 p).2]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hi
  have hn : n = n % p + (n / p) * p := by
    have := Nat.mod_add_div n p
    rw [_root_.mul_comm] at this
    omega
  rw [hn, (p86_iter p (n % p) _ hv (n / p)).1, (p86_spec p hp1 (n % p)).1] at h0
  rcases _root_.mul_eq_zero.mp h0 with h | h
  · exact hc ((ZMod.natCast_eq_zero_iff _ _).mp (_root_.pow_eq_zero_iff'.mp h).1)
  · exact hr (n % p) (Nat.mod_lt n (by omega)) ((ZMod.natCast_eq_zero_iff _ _).mp h)

theorem p86_witness (p n : ℕ) (hp : 1 ≤ p) (h : p ∣ (p86g p n).1) : ¬ TypeOne p := by
  intro ht
  apply ht n
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, (p86_cast p n).1, (p86_spec p hp n).1]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr h

theorem p86_w2 : ¬ TypeOne 2 := p86_witness 2 3 (by norm_num) (by decide +kernel)

theorem p86_w3 : ¬ TypeOne 3 := p86_witness 3 2 (by norm_num) (by decide +kernel)

theorem p86_t5 : TypeOne 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact p86_typeone 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p86_w7 : ¬ TypeOne 7 := p86_witness 7 5 (by norm_num) (by decide +kernel)

theorem p86_t11 : TypeOne 11 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact p86_typeone 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p86_t13 : TypeOne 13 := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  exact p86_typeone 13 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p86_w17 : ¬ TypeOne 17 := p86_witness 17 5 (by norm_num) (by decide +kernel)

theorem p86_w19 : ¬ TypeOne 19 := p86_witness 19 6 (by norm_num) (by decide +kernel)

theorem p86_w23 : ¬ TypeOne 23 := p86_witness 23 20 (by norm_num) (by decide +kernel)

theorem p86_w29 : ¬ TypeOne 29 := p86_witness 29 20 (by norm_num) (by decide +kernel)

theorem p86_t31 : TypeOne 31 := by
  have : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  exact p86_typeone 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p86_w37 : ¬ TypeOne 37 := p86_witness 37 8 (by norm_num) (by decide +kernel)

theorem p86_w41 : ¬ TypeOne 41 := p86_witness 41 34 (by norm_num) (by decide +kernel)

theorem p86_w43 : ¬ TypeOne 43 := p86_witness 43 24 (by norm_num) (by decide +kernel)

theorem p86_w47 : ¬ TypeOne 47 := p86_witness 47 34 (by norm_num) (by decide +kernel)

theorem p86_t53 : TypeOne 53 := by
  have : Fact (Nat.Prime 53) := ⟨by norm_num⟩
  exact p86_typeone 53 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p86_w59 : ¬ TypeOne 59 := p86_witness 59 11 (by norm_num) (by decide +kernel)

theorem p86_w61 : ¬ TypeOne 61 := p86_witness 61 45 (by norm_num) (by decide +kernel)

theorem p86_w67 : ¬ TypeOne 67 := p86_witness 67 43 (by norm_num) (by decide +kernel)

theorem p86_w71 : ¬ TypeOne 71 := p86_witness 71 4 (by norm_num) (by decide +kernel)

theorem p86_w73 : ¬ TypeOne 73 := p86_witness 73 31 (by norm_num) (by decide +kernel)

theorem p86_t79 : TypeOne 79 := by
  have : Fact (Nat.Prime 79) := ⟨by norm_num⟩
  exact p86_typeone 79 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p86_w83 : ¬ TypeOne 83 := p86_witness 83 45 (by norm_num) (by decide +kernel)

theorem p86_w89 : ¬ TypeOne 89 := p86_witness 89 10 (by norm_num) (by decide +kernel)

theorem p86_t97 : TypeOne 97 := by
  have : Fact (Nat.Prime 97) := ⟨by norm_num⟩
  exact p86_typeone 97 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p86_w101 : ¬ TypeOne 101 := p86_witness 101 90 (by norm_num) (by decide +kernel)

theorem p86_w103 : ¬ TypeOne 103 := p86_witness 103 91 (by norm_num) (by decide +kernel)

theorem p86_w107 : ¬ TypeOne 107 := p86_witness 107 99 (by norm_num) (by decide +kernel)

theorem p86_w109 : ¬ TypeOne 109 := p86_witness 109 95 (by norm_num) (by decide +kernel)

theorem p86_t113 : TypeOne 113 := by
  have : Fact (Nat.Prime 113) := ⟨by norm_num⟩
  exact p86_typeone 113 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p86_w127 : ¬ TypeOne 127 := p86_witness 127 87 (by norm_num) (by decide +kernel)

theorem p86_w131 : ¬ TypeOne 131 := p86_witness 131 8 (by norm_num) (by decide +kernel)

theorem p86_t137 : TypeOne 137 := by
  have : Fact (Nat.Prime 137) := ⟨by norm_num⟩
  exact p86_typeone 137 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p86_t139 : TypeOne 139 := by
  have : Fact (Nat.Prime 139) := ⟨by norm_num⟩
  exact p86_typeone 139 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p86_w149 : ¬ TypeOne 149 := p86_witness 149 87 (by norm_num) (by decide +kernel)

theorem p86_w151 : ¬ TypeOne 151 := p86_witness 151 66 (by norm_num) (by decide +kernel)

theorem p86_t157 : TypeOne 157 := by
  have : Fact (Nat.Prime 157) := ⟨by norm_num⟩
  exact p86_typeone 157 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p86_w163 : ¬ TypeOne 163 := p86_witness 163 18 (by norm_num) (by decide +kernel)

theorem p86_w167 : ¬ TypeOne 167 := p86_witness 167 157 (by norm_num) (by decide +kernel)

theorem p86_w173 : ¬ TypeOne 173 := p86_witness 173 70 (by norm_num) (by decide +kernel)

theorem p86_t179 : TypeOne 179 := by
  have : Fact (Nat.Prime 179) := ⟨by norm_num⟩
  exact p86_typeone 179 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p86_w181 : ¬ TypeOne 181 := p86_witness 181 175 (by norm_num) (by decide +kernel)

theorem p86_w191 : ¬ TypeOne 191 := p86_witness 191 87 (by norm_num) (by decide +kernel)

theorem p86_t193 : TypeOne 193 := by
  have : Fact (Nat.Prime 193) := ⟨by norm_num⟩
  exact p86_typeone 193 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p86_t197 : TypeOne 197 := by
  have : Fact (Nat.Prime 197) := ⟨by norm_num⟩
  exact p86_typeone 197 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p86_primes (p : ℕ) (hp : p.Prime) (h : p ≤ 197) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61 ∨ p = 67 ∨ p = 71 ∨ p = 73 ∨ p = 79 ∨ p = 83 ∨ p = 89 ∨ p = 97 ∨ p = 101 ∨ p = 103 ∨ p = 107 ∨ p = 109 ∨ p = 113 ∨ p = 127 ∨ p = 131 ∨ p = 137 ∨ p = 139 ∨ p = 149 ∨ p = 151 ∨ p = 157 ∨ p = 163 ∨ p = 167 ∨ p = 173 ∨ p = 179 ∨ p = 181 ∨ p = 191 ∨ p = 193 ∨ p = 197 := by
  interval_cases p <;> first | decide | (exfalso; norm_num at hp)

end A363415Corrected

open OMA.S_oeis_a363415 A363415Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a363415.main := by
  intro p hp hle
  rcases p86_primes p hp hle with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false p86_w2 (by decide)
  · exact iff_of_false p86_w3 (by decide)
  · exact iff_of_true p86_t5 (by decide)
  · exact iff_of_false p86_w7 (by decide)
  · exact iff_of_true p86_t11 (by decide)
  · exact iff_of_true p86_t13 (by decide)
  · exact iff_of_false p86_w17 (by decide)
  · exact iff_of_false p86_w19 (by decide)
  · exact iff_of_false p86_w23 (by decide)
  · exact iff_of_false p86_w29 (by decide)
  · exact iff_of_true p86_t31 (by decide)
  · exact iff_of_false p86_w37 (by decide)
  · exact iff_of_false p86_w41 (by decide)
  · exact iff_of_false p86_w43 (by decide)
  · exact iff_of_false p86_w47 (by decide)
  · exact iff_of_true p86_t53 (by decide)
  · exact iff_of_false p86_w59 (by decide)
  · exact iff_of_false p86_w61 (by decide)
  · exact iff_of_false p86_w67 (by decide)
  · exact iff_of_false p86_w71 (by decide)
  · exact iff_of_false p86_w73 (by decide)
  · exact iff_of_true p86_t79 (by decide)
  · exact iff_of_false p86_w83 (by decide)
  · exact iff_of_false p86_w89 (by decide)
  · exact iff_of_true p86_t97 (by decide)
  · exact iff_of_false p86_w101 (by decide)
  · exact iff_of_false p86_w103 (by decide)
  · exact iff_of_false p86_w107 (by decide)
  · exact iff_of_false p86_w109 (by decide)
  · exact iff_of_true p86_t113 (by decide)
  · exact iff_of_false p86_w127 (by decide)
  · exact iff_of_false p86_w131 (by decide)
  · exact iff_of_true p86_t137 (by decide)
  · exact iff_of_true p86_t139 (by decide)
  · exact iff_of_false p86_w149 (by decide)
  · exact iff_of_false p86_w151 (by decide)
  · exact iff_of_true p86_t157 (by decide)
  · exact iff_of_false p86_w163 (by decide)
  · exact iff_of_false p86_w167 (by decide)
  · exact iff_of_false p86_w173 (by decide)
  · exact iff_of_true p86_t179 (by decide)
  · exact iff_of_false p86_w181 (by decide)
  · exact iff_of_false p86_w191 (by decide)
  · exact iff_of_true p86_t193 (by decide)
  · exact iff_of_true p86_t197 (by decide)
