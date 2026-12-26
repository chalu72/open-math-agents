import OMAStatements.S_oeis_a088164

import Mathlib

/-!
# A088164: a composite n with n^3 dividing S_{n-2}(n)

N = 409407431 = 59 · 1559 · 4451 is composite, and N³ divides Σ_{j=1}^{N−1} j^(N−2). So at n = N the right side
of the equivalence holds and the left side (n is a Wolstenholme prime) fails.
1. Expansion: (x + y)^(k+2) = x^(k+2) + x^(k+1)·(u·y) + x^k·(d·y²) + c·y³ with natural numbers u, d that
   depend only on k and a natural number c.
2. Block lemma: write A(i) = Σ_{a<p} a^i. If p³ | A(k+2), p² | A(k+1) and p | A(k), then
   p³ | Σ_{j<p·M} j^(k+2) for every M (induction on M, step 1 with y = p·b).
3. For p = 59, 1559, 4451 and k + 2 = N − 2 the nine divisibilities p³ | A(N−2), p² | A(N−3), p | A(N−4) are
   evaluated by the kernel: modular powers by repeated squaring along the binary digits of the exponent and a
   running sum, each with a proved specification, in chunks of at most 780 terms.
4. N = p·(N/p) for each of the three primes, the three cubes are pairwise coprime and their product is N³;
   the sum over 1 ≤ j < N equals the sum over j < N; and 59 divides N.
-/

namespace OeisA088164Corrected
open OMA.S_oeis_a088164

/-- Value of a little-endian list of bits. -/
def p365_val : List Bool → ℕ
  | [] => 0
  | b :: bs => cond b 1 0 + 2 * p365_val bs

/-- `a ^ (p365_val bs) % m` by repeated squaring along the bit list. -/
def p365_pw (m : ℕ) : List Bool → ℕ → ℕ
  | [], _ => 1 % m
  | b :: bs, a => cond b (a * p365_pw m bs (a * a % m) % m) (p365_pw m bs (a * a % m))

theorem p365_pw_spec (m : ℕ) :
    ∀ (bs : List Bool) (a : ℕ), p365_pw m bs a = a ^ p365_val bs % m
  | [], a => by
    rw [p365_pw, p365_val, pow_zero]
  | b :: bs, a => by
    have ih := p365_pw_spec m bs (a * a % m)
    cases b
    · rw [p365_pw, p365_val, cond_false, cond_false, zero_add, ih, ← Nat.pow_mod, pow_mul,
        pow_two]
    · rw [p365_pw, p365_val, cond_true, cond_true, ih, ← Nat.pow_mod, Nat.mul_mod_mod, pow_add,
        pow_one, pow_mul, pow_two]

/-- Running sum modulo `m` of `n` consecutive powers starting at `a`, added to `s`. -/
def p365_acc (m : ℕ) (bs : List Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, s => s
  | n + 1, a, s => p365_acc m bs n (a + 1) ((s + p365_pw m bs a) % m)

theorem p365_acc_spec (m : ℕ) (bs : List Bool) : ∀ (n a s : ℕ),
    p365_acc m bs n a s ≡ s + (∑ i ∈ Finset.range n, (a + i) ^ p365_val bs) [MOD m]
  | 0, a, s => by
    rw [p365_acc, Finset.sum_range_zero, add_zero]
  | n + 1, a, s => by
    have ih := p365_acc_spec m bs n (a + 1) ((s + p365_pw m bs a) % m)
    rw [p365_acc]
    refine ih.trans ?_
    rw [Finset.sum_range_succ', p365_pw_spec, add_zero]
    have h1 : (s + a ^ p365_val bs % m) % m ≡ s + a ^ p365_val bs [MOD m] :=
      (Nat.mod_modEq _ _).trans (Nat.ModEq.add_left s (Nat.mod_modEq _ _))
    have h2 : (∑ i ∈ Finset.range n, (a + 1 + i) ^ p365_val bs) =
        ∑ i ∈ Finset.range n, (a + (i + 1)) ^ p365_val bs :=
      Finset.sum_congr rfl (fun i _ => by rw [add_assoc, add_comm 1 i])
    rw [h2, add_comm (∑ i ∈ Finset.range n, (a + (i + 1)) ^ p365_val bs), ← add_assoc]
    exact Nat.ModEq.add_right _ h1

/-- One more chunk: from the sum below `a` to the sum below `b = a + n`. -/
theorem p365_chain (m : ℕ) (bs : List Bool) (n a s s' b : ℕ) (hb : a + n = b)
    (h : (∑ j ∈ Finset.range a, j ^ p365_val bs) ≡ s [MOD m])
    (hc : p365_acc m bs n a s = s') :
    (∑ j ∈ Finset.range b, j ^ p365_val bs) ≡ s' [MOD m] := by
  rw [← hb, Finset.sum_range_add, ← hc]
  exact (Nat.ModEq.add_right _ h).trans (p365_acc_spec m bs n a s).symm

theorem p365_start (m e : ℕ) : (∑ j ∈ Finset.range 0, j ^ e) ≡ 0 [MOD m] := by
  rw [Finset.sum_range_zero]

/-- The first three terms of the binomial expansion, with unspecified coefficients. -/
theorem p365_expand (k : ℕ) : ∃ u d : ℕ, ∀ x y : ℕ, ∃ c : ℕ,
    (x + y) ^ (k + 2) = x ^ (k + 2) + x ^ (k + 1) * (u * y) + x ^ k * (d * y ^ 2) + c * y ^ 3 := by
  induction k with
  | zero => exact ⟨2, 1, fun x y => ⟨0, by ring⟩⟩
  | succ k ih =>
    obtain ⟨u, d, h⟩ := ih
    refine ⟨u + 1, d + u, fun x y => ?_⟩
    obtain ⟨c, hc⟩ := h x y
    refine ⟨c * x + d * x ^ k + c * y, ?_⟩
    have h1 : (x + y) ^ (k + 1 + 2) = (x + y) ^ (k + 2) * (x + y) := by ring
    rw [h1, hc]
    ring

/-- Block lemma: three divisibilities of the power sums below `p` give `p ^ 3 ∣` the power sum
below any multiple of `p`. -/
theorem p365_block (p k : ℕ)
    (h3 : p ^ 3 ∣ ∑ a ∈ Finset.range p, a ^ (k + 2))
    (h2 : p ^ 2 ∣ ∑ a ∈ Finset.range p, a ^ (k + 1))
    (h1 : p ∣ ∑ a ∈ Finset.range p, a ^ k) (M : ℕ) :
    p ^ 3 ∣ ∑ j ∈ Finset.range (p * M), j ^ (k + 2) := by
  obtain ⟨u, d, hud⟩ := p365_expand k
  induction M with
  | zero => rw [Nat.mul_zero, Finset.sum_range_zero]; exact dvd_zero _
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_add]
    refine dvd_add ih ?_
    choose c hc using fun a => hud a (p * M)
    have hs : (∑ a ∈ Finset.range p, (p * M + a) ^ (k + 2)) =
        (∑ a ∈ Finset.range p, a ^ (k + 2))
        + (∑ a ∈ Finset.range p, a ^ (k + 1)) * (u * (p * M))
        + (∑ a ∈ Finset.range p, a ^ k) * (d * (p * M) ^ 2)
        + (∑ a ∈ Finset.range p, c a) * (p * M) ^ 3 := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun a _ => by rw [add_comm (p * M) a, hc a])
    rw [hs]
    refine dvd_add (dvd_add (dvd_add h3 ?_) ?_) ?_
    · rw [pow_succ p 2]
      exact mul_dvd_mul h2 (dvd_mul_of_dvd_right (dvd_mul_right p M) u)
    · rw [pow_succ' p 2]
      exact mul_dvd_mul h1 (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_mul_right p M) 2) d)
    · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_mul_right p M) 3) _

theorem p365_block' (p k M N E1 E : ℕ) (hN : p * M = N) (hE1 : k + 1 = E1) (hE : k + 2 = E)
    (h3 : p ^ 3 ∣ ∑ a ∈ Finset.range p, a ^ E)
    (h2 : p ^ 2 ∣ ∑ a ∈ Finset.range p, a ^ E1)
    (h1 : p ∣ ∑ a ∈ Finset.range p, a ^ k) :
    p ^ 3 ∣ ∑ j ∈ Finset.range N, j ^ E := by
  subst hN hE1 hE
  exact p365_block p k h3 h2 h1 M

/-- Passage from a chain result to a divisibility with the exponent and the modulus as numerals. -/
theorem p365_fin1 (m e p : ℕ) (bs : List Bool) (he : p365_val bs = e)
    (h : (∑ j ∈ Finset.range p, j ^ p365_val bs) ≡ 0 [MOD m]) :
    m ∣ ∑ j ∈ Finset.range p, j ^ e := by
  rw [← he]
  exact (Nat.modEq_zero_iff_dvd).mp h

theorem p365_fin (m q i e p : ℕ) (bs : List Bool) (hm : q ^ i = m) (he : p365_val bs = e)
    (h : (∑ j ∈ Finset.range p, j ^ p365_val bs) ≡ 0 [MOD m]) :
    q ^ i ∣ ∑ j ∈ Finset.range p, j ^ e := by
  rw [hm]
  exact p365_fin1 m e p bs he h

/-- The bits of `409407429`, least significant first. -/
def p365_b3 : List Bool :=
  [true, false, true, false, false, false, true, true, true, true,
   true, true, false, false, false, false, true, true, true, false,
   false, true, true, false, false, false, false, true, true]

theorem p365_val3 : p365_val p365_b3 = 409407429 := by decide

/-- The bits of `409407428`, least significant first. -/
def p365_b2 : List Bool :=
  [false, false, true, false, false, false, true, true, true, true,
   true, true, false, false, false, false, true, true, true, false,
   false, true, true, false, false, false, false, true, true]

theorem p365_val2 : p365_val p365_b2 = 409407428 := by decide

/-- The bits of `409407427`, least significant first. -/
def p365_b1 : List Bool :=
  [true, true, false, false, false, false, true, true, true, true,
   true, true, false, false, false, false, true, true, true, false,
   false, true, true, false, false, false, false, true, true]

theorem p365_val1 : p365_val p365_b1 = 409407427 := by decide

theorem p365_c59_3_0 : p365_acc 205379 p365_b3 59 0 0 = 0 := by
  decide +kernel

theorem p365_s59_3_0 :
    (∑ j ∈ Finset.range 59, j ^ p365_val p365_b3) ≡ 0 [MOD 205379] :=
  p365_chain 205379 p365_b3 59 0 0 0 59 (by norm_num)
    (p365_start 205379 (p365_val p365_b3)) p365_c59_3_0

theorem p365_d59_3 : 59 ^ 3 ∣ ∑ j ∈ Finset.range 59, j ^ 409407429 :=
  p365_fin 205379 59 3 409407429 59 p365_b3 (by norm_num) p365_val3 p365_s59_3_0

theorem p365_c59_2_0 : p365_acc 3481 p365_b2 59 0 0 = 0 := by
  decide +kernel

theorem p365_s59_2_0 :
    (∑ j ∈ Finset.range 59, j ^ p365_val p365_b2) ≡ 0 [MOD 3481] :=
  p365_chain 3481 p365_b2 59 0 0 0 59 (by norm_num)
    (p365_start 3481 (p365_val p365_b2)) p365_c59_2_0

theorem p365_d59_2 : 59 ^ 2 ∣ ∑ j ∈ Finset.range 59, j ^ 409407428 :=
  p365_fin 3481 59 2 409407428 59 p365_b2 (by norm_num) p365_val2 p365_s59_2_0

theorem p365_c59_1_0 : p365_acc 59 p365_b1 59 0 0 = 0 := by
  decide +kernel

theorem p365_s59_1_0 :
    (∑ j ∈ Finset.range 59, j ^ p365_val p365_b1) ≡ 0 [MOD 59] :=
  p365_chain 59 p365_b1 59 0 0 0 59 (by norm_num)
    (p365_start 59 (p365_val p365_b1)) p365_c59_1_0

theorem p365_d59_1 : 59 ∣ ∑ j ∈ Finset.range 59, j ^ 409407427 :=
  p365_fin1 59 409407427 59 p365_b1 p365_val1 p365_s59_1_0

theorem p365_d59 : 59 ^ 3 ∣ ∑ j ∈ Finset.range 409407431, j ^ 409407429 :=
  p365_block' 59 409407427 6939109 409407431 409407428 409407429
    (by norm_num) (by norm_num) (by norm_num) p365_d59_3 p365_d59_2 p365_d59_1

theorem p365_c1559_3_0 : p365_acc 3789119879 p365_b3 779 0 0 = 1461455839 := by
  decide +kernel

theorem p365_s1559_3_0 :
    (∑ j ∈ Finset.range 779, j ^ p365_val p365_b3) ≡ 1461455839 [MOD 3789119879] :=
  p365_chain 3789119879 p365_b3 779 0 0 1461455839 779 (by norm_num)
    (p365_start 3789119879 (p365_val p365_b3)) p365_c1559_3_0

theorem p365_c1559_3_1 : p365_acc 3789119879 p365_b3 780 779 1461455839 = 0 := by
  decide +kernel

theorem p365_s1559_3_1 :
    (∑ j ∈ Finset.range 1559, j ^ p365_val p365_b3) ≡ 0 [MOD 3789119879] :=
  p365_chain 3789119879 p365_b3 780 779 1461455839 0 1559 (by norm_num)
    (p365_s1559_3_0) p365_c1559_3_1

theorem p365_d1559_3 : 1559 ^ 3 ∣ ∑ j ∈ Finset.range 1559, j ^ 409407429 :=
  p365_fin 3789119879 1559 3 409407429 1559 p365_b3 (by norm_num) p365_val3 p365_s1559_3_1

theorem p365_c1559_2_0 : p365_acc 2430481 p365_b2 779 0 0 = 452898 := by
  decide +kernel

theorem p365_s1559_2_0 :
    (∑ j ∈ Finset.range 779, j ^ p365_val p365_b2) ≡ 452898 [MOD 2430481] :=
  p365_chain 2430481 p365_b2 779 0 0 452898 779 (by norm_num)
    (p365_start 2430481 (p365_val p365_b2)) p365_c1559_2_0

theorem p365_c1559_2_1 : p365_acc 2430481 p365_b2 780 779 452898 = 0 := by
  decide +kernel

theorem p365_s1559_2_1 :
    (∑ j ∈ Finset.range 1559, j ^ p365_val p365_b2) ≡ 0 [MOD 2430481] :=
  p365_chain 2430481 p365_b2 780 779 452898 0 1559 (by norm_num)
    (p365_s1559_2_0) p365_c1559_2_1

theorem p365_d1559_2 : 1559 ^ 2 ∣ ∑ j ∈ Finset.range 1559, j ^ 409407428 :=
  p365_fin 2430481 1559 2 409407428 1559 p365_b2 (by norm_num) p365_val2 p365_s1559_2_1

theorem p365_c1559_1_0 : p365_acc 1559 p365_b1 779 0 0 = 1542 := by
  decide +kernel

theorem p365_s1559_1_0 :
    (∑ j ∈ Finset.range 779, j ^ p365_val p365_b1) ≡ 1542 [MOD 1559] :=
  p365_chain 1559 p365_b1 779 0 0 1542 779 (by norm_num)
    (p365_start 1559 (p365_val p365_b1)) p365_c1559_1_0

theorem p365_c1559_1_1 : p365_acc 1559 p365_b1 780 779 1542 = 0 := by
  decide +kernel

theorem p365_s1559_1_1 :
    (∑ j ∈ Finset.range 1559, j ^ p365_val p365_b1) ≡ 0 [MOD 1559] :=
  p365_chain 1559 p365_b1 780 779 1542 0 1559 (by norm_num)
    (p365_s1559_1_0) p365_c1559_1_1

theorem p365_d1559_1 : 1559 ∣ ∑ j ∈ Finset.range 1559, j ^ 409407427 :=
  p365_fin1 1559 409407427 1559 p365_b1 p365_val1 p365_s1559_1_1

theorem p365_d1559 : 1559 ^ 3 ∣ ∑ j ∈ Finset.range 409407431, j ^ 409407429 :=
  p365_block' 1559 409407427 262609 409407431 409407428 409407429
    (by norm_num) (by norm_num) (by norm_num) p365_d1559_3 p365_d1559_2 p365_d1559_1

theorem p365_c4451_3_0 : p365_acc 88180545851 p365_b3 741 0 0 = 18668289629 := by
  decide +kernel

theorem p365_s4451_3_0 :
    (∑ j ∈ Finset.range 741, j ^ p365_val p365_b3) ≡ 18668289629 [MOD 88180545851] :=
  p365_chain 88180545851 p365_b3 741 0 0 18668289629 741 (by norm_num)
    (p365_start 88180545851 (p365_val p365_b3)) p365_c4451_3_0

theorem p365_c4451_3_1 : p365_acc 88180545851 p365_b3 742 741 18668289629 = 19777743728 := by
  decide +kernel

theorem p365_s4451_3_1 :
    (∑ j ∈ Finset.range 1483, j ^ p365_val p365_b3) ≡ 19777743728 [MOD 88180545851] :=
  p365_chain 88180545851 p365_b3 742 741 18668289629 19777743728 1483 (by norm_num)
    (p365_s4451_3_0) p365_c4451_3_1

theorem p365_c4451_3_2 : p365_acc 88180545851 p365_b3 742 1483 19777743728 = 55710098689 := by
  decide +kernel

theorem p365_s4451_3_2 :
    (∑ j ∈ Finset.range 2225, j ^ p365_val p365_b3) ≡ 55710098689 [MOD 88180545851] :=
  p365_chain 88180545851 p365_b3 742 1483 19777743728 55710098689 2225 (by norm_num)
    (p365_s4451_3_1) p365_c4451_3_2

theorem p365_c4451_3_3 : p365_acc 88180545851 p365_b3 742 2225 55710098689 = 78739712551 := by
  decide +kernel

theorem p365_s4451_3_3 :
    (∑ j ∈ Finset.range 2967, j ^ p365_val p365_b3) ≡ 78739712551 [MOD 88180545851] :=
  p365_chain 88180545851 p365_b3 742 2225 55710098689 78739712551 2967 (by norm_num)
    (p365_s4451_3_2) p365_c4451_3_3

theorem p365_c4451_3_4 : p365_acc 88180545851 p365_b3 742 2967 78739712551 = 22547307328 := by
  decide +kernel

theorem p365_s4451_3_4 :
    (∑ j ∈ Finset.range 3709, j ^ p365_val p365_b3) ≡ 22547307328 [MOD 88180545851] :=
  p365_chain 88180545851 p365_b3 742 2967 78739712551 22547307328 3709 (by norm_num)
    (p365_s4451_3_3) p365_c4451_3_4

theorem p365_c4451_3_5 : p365_acc 88180545851 p365_b3 742 3709 22547307328 = 0 := by
  decide +kernel

theorem p365_s4451_3_5 :
    (∑ j ∈ Finset.range 4451, j ^ p365_val p365_b3) ≡ 0 [MOD 88180545851] :=
  p365_chain 88180545851 p365_b3 742 3709 22547307328 0 4451 (by norm_num)
    (p365_s4451_3_4) p365_c4451_3_5

theorem p365_d4451_3 : 4451 ^ 3 ∣ ∑ j ∈ Finset.range 4451, j ^ 409407429 :=
  p365_fin 88180545851 4451 3 409407429 4451 p365_b3 (by norm_num) p365_val3 p365_s4451_3_5

theorem p365_c4451_2_0 : p365_acc 19811401 p365_b2 741 0 0 = 4618277 := by
  decide +kernel

theorem p365_s4451_2_0 :
    (∑ j ∈ Finset.range 741, j ^ p365_val p365_b2) ≡ 4618277 [MOD 19811401] :=
  p365_chain 19811401 p365_b2 741 0 0 4618277 741 (by norm_num)
    (p365_start 19811401 (p365_val p365_b2)) p365_c4451_2_0

theorem p365_c4451_2_1 : p365_acc 19811401 p365_b2 742 741 4618277 = 15094108 := by
  decide +kernel

theorem p365_s4451_2_1 :
    (∑ j ∈ Finset.range 1483, j ^ p365_val p365_b2) ≡ 15094108 [MOD 19811401] :=
  p365_chain 19811401 p365_b2 742 741 4618277 15094108 1483 (by norm_num)
    (p365_s4451_2_0) p365_c4451_2_1

theorem p365_c4451_2_2 : p365_acc 19811401 p365_b2 742 1483 15094108 = 9488205 := by
  decide +kernel

theorem p365_s4451_2_2 :
    (∑ j ∈ Finset.range 2225, j ^ p365_val p365_b2) ≡ 9488205 [MOD 19811401] :=
  p365_chain 19811401 p365_b2 742 1483 15094108 9488205 2225 (by norm_num)
    (p365_s4451_2_1) p365_c4451_2_2

theorem p365_c4451_2_3 : p365_acc 19811401 p365_b2 742 2225 9488205 = 6698608 := by
  decide +kernel

theorem p365_s4451_2_3 :
    (∑ j ∈ Finset.range 2967, j ^ p365_val p365_b2) ≡ 6698608 [MOD 19811401] :=
  p365_chain 19811401 p365_b2 742 2225 9488205 6698608 2967 (by norm_num)
    (p365_s4451_2_2) p365_c4451_2_3

theorem p365_c4451_2_4 : p365_acc 19811401 p365_b2 742 2967 6698608 = 8463652 := by
  decide +kernel

theorem p365_s4451_2_4 :
    (∑ j ∈ Finset.range 3709, j ^ p365_val p365_b2) ≡ 8463652 [MOD 19811401] :=
  p365_chain 19811401 p365_b2 742 2967 6698608 8463652 3709 (by norm_num)
    (p365_s4451_2_3) p365_c4451_2_4

theorem p365_c4451_2_5 : p365_acc 19811401 p365_b2 742 3709 8463652 = 0 := by
  decide +kernel

theorem p365_s4451_2_5 :
    (∑ j ∈ Finset.range 4451, j ^ p365_val p365_b2) ≡ 0 [MOD 19811401] :=
  p365_chain 19811401 p365_b2 742 3709 8463652 0 4451 (by norm_num)
    (p365_s4451_2_4) p365_c4451_2_5

theorem p365_d4451_2 : 4451 ^ 2 ∣ ∑ j ∈ Finset.range 4451, j ^ 409407428 :=
  p365_fin 19811401 4451 2 409407428 4451 p365_b2 (by norm_num) p365_val2 p365_s4451_2_5

theorem p365_c4451_1_0 : p365_acc 4451 p365_b1 741 0 0 = 2426 := by
  decide +kernel

theorem p365_s4451_1_0 :
    (∑ j ∈ Finset.range 741, j ^ p365_val p365_b1) ≡ 2426 [MOD 4451] :=
  p365_chain 4451 p365_b1 741 0 0 2426 741 (by norm_num)
    (p365_start 4451 (p365_val p365_b1)) p365_c4451_1_0

theorem p365_c4451_1_1 : p365_acc 4451 p365_b1 742 741 2426 = 3237 := by
  decide +kernel

theorem p365_s4451_1_1 :
    (∑ j ∈ Finset.range 1483, j ^ p365_val p365_b1) ≡ 3237 [MOD 4451] :=
  p365_chain 4451 p365_b1 742 741 2426 3237 1483 (by norm_num)
    (p365_s4451_1_0) p365_c4451_1_1

theorem p365_c4451_1_2 : p365_acc 4451 p365_b1 742 1483 3237 = 2654 := by
  decide +kernel

theorem p365_s4451_1_2 :
    (∑ j ∈ Finset.range 2225, j ^ p365_val p365_b1) ≡ 2654 [MOD 4451] :=
  p365_chain 4451 p365_b1 742 1483 3237 2654 2225 (by norm_num)
    (p365_s4451_1_1) p365_c4451_1_2

theorem p365_c4451_1_3 : p365_acc 4451 p365_b1 742 2225 2654 = 568 := by
  decide +kernel

theorem p365_s4451_1_3 :
    (∑ j ∈ Finset.range 2967, j ^ p365_val p365_b1) ≡ 568 [MOD 4451] :=
  p365_chain 4451 p365_b1 742 2225 2654 568 2967 (by norm_num)
    (p365_s4451_1_2) p365_c4451_1_3

theorem p365_c4451_1_4 : p365_acc 4451 p365_b1 742 2967 568 = 3034 := by
  decide +kernel

theorem p365_s4451_1_4 :
    (∑ j ∈ Finset.range 3709, j ^ p365_val p365_b1) ≡ 3034 [MOD 4451] :=
  p365_chain 4451 p365_b1 742 2967 568 3034 3709 (by norm_num)
    (p365_s4451_1_3) p365_c4451_1_4

theorem p365_c4451_1_5 : p365_acc 4451 p365_b1 742 3709 3034 = 0 := by
  decide +kernel

theorem p365_s4451_1_5 :
    (∑ j ∈ Finset.range 4451, j ^ p365_val p365_b1) ≡ 0 [MOD 4451] :=
  p365_chain 4451 p365_b1 742 3709 3034 0 4451 (by norm_num)
    (p365_s4451_1_4) p365_c4451_1_5

theorem p365_d4451_1 : 4451 ∣ ∑ j ∈ Finset.range 4451, j ^ 409407427 :=
  p365_fin1 4451 409407427 4451 p365_b1 p365_val1 p365_s4451_1_5

theorem p365_d4451 : 4451 ^ 3 ∣ ∑ j ∈ Finset.range 409407431, j ^ 409407429 :=
  p365_block' 4451 409407427 91981 409407431 409407428 409407429
    (by norm_num) (by norm_num) (by norm_num) p365_d4451_3 p365_d4451_2 p365_d4451_1

theorem p365_cop1 : Nat.Coprime (59 ^ 3) (1559 ^ 3) := by norm_num

theorem p365_cop2 : Nat.Coprime (59 ^ 3 * 1559 ^ 3) (4451 ^ 3) := by norm_num

theorem p365_cube : (409407431 : ℕ) ^ 3 = 59 ^ 3 * 1559 ^ 3 * 4451 ^ 3 := by norm_num

/-- `N ^ 3` divides the power sum below `N = 409407431` with exponent `N - 2`. -/
theorem p365_key : 409407431 ^ 3 ∣ ∑ j ∈ Finset.range 409407431, j ^ 409407429 := by
  rw [p365_cube]
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd p365_cop2
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd p365_cop1 p365_d59 p365_d1559) p365_d4451

theorem p365_ico (N e : ℕ) (hN : 0 < N) (he : e ≠ 0) :
    (∑ j ∈ Finset.Ico 1 N, j ^ e) = ∑ j ∈ Finset.range N, j ^ e := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN, zero_pow he, zero_add, zero_add]

/-- The right side of the equivalence at `n = 409407431`. -/
theorem p365_rhs :
    (∑ j ∈ Finset.Ico 1 409407431, j ^ (409407431 - 2)) ≡ 0 [MOD 409407431 ^ 3] := by
  have e : (409407431 - 2 : ℕ) = 409407429 := by norm_num
  rw [e, p365_ico 409407431 409407429 (by norm_num) (by norm_num)]
  exact (Nat.modEq_zero_iff_dvd).mpr p365_key

theorem p365_not_prime : ¬ Nat.Prime 409407431 := by
  intro hp
  have h := Nat.Prime.eq_one_or_self_of_dvd hp 59 ⟨6939109, by norm_num⟩
  omega

end OeisA088164Corrected

open OMA.S_oeis_a088164 OeisA088164Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088164.main) := by
  intro h
  exact p365_not_prime ((h 409407431 (by norm_num)).mpr p365_rhs).1
