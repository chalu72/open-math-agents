import OMAStatements.S_oeis_a122270

import Mathlib

/-!
# A122270: all three sentences of Adamchuk's conjecture

Write B_m = N/D. Faulhaber's formula and the permutation j -> ja mod n of the residues give, with denominators cleared,
a congruence between (a^m − 1)·N and D·m·T(a, p^M, m−1) modulo high powers of p, where T(a,n,e) = Σ (ja mod n)^e ⌊ja/n⌋.
For (p−1) ∤ m and a a primitive root this gives p^v | m ⇒ p^v | N (sentence 1). T is periodic in e modulo p−1 (mod p), so
p^(k+1) | N with p^k ∥ m would give p | N_r for r = m mod (p−1), against regularity: hence p^k | N ⇒ p^k | m. If (p−1) | m,
then p divides D (von Staudt–Clausen), so p ∤ N. Sentences 2 and 3 follow since m is even and p is odd.
-/

namespace OeisA122270Corrected
open OMA.S_oeis_a122270

-- MODULE 1: Faulhaber in integer form
theorem p519_den_prod (m : ℕ) : ∃ P : ℕ, 0 < P ∧ ∀ i : ℕ, i ∈ Finset.range m →
    ∃ z : ℤ, (P : ℚ) * bernoulli i = (z : ℚ) := by
  refine ⟨∏ l ∈ Finset.range m, (bernoulli l).den, Finset.prod_pos (fun l _ => Rat.den_pos _), ?_⟩
  intro i hi
  obtain ⟨w, hw⟩ := Finset.dvd_prod_of_mem (fun l => (bernoulli l).den) hi
  refine ⟨(w : ℤ) * (bernoulli i).num, ?_⟩
  have h := Rat.mul_den_eq_num (bernoulli i)
  rw [hw]
  push_cast
  linear_combination (w : ℚ) * h

theorem p519_faulhaber (m : ℕ) : ∃ L : ℕ, 0 < L ∧ ∀ n : ℕ, ∃ Z : ℤ,
    (L : ℤ) * ((bernoulli m).den : ℤ) * ∑ j ∈ Finset.range n, (j : ℤ) ^ m
      = (L : ℤ) * (bernoulli m).num * (n : ℤ) + (n : ℤ) ^ 2 * Z := by
  obtain ⟨P, hP, hz⟩ := p519_den_prod m
  have hz' : ∀ i : ℕ, ∃ z : ℤ, i ∈ Finset.range m → (P : ℚ) * bernoulli i = (z : ℚ) := by
    intro i
    by_cases hi : i ∈ Finset.range m
    · obtain ⟨z, h⟩ := hz i hi
      exact ⟨z, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose z hzz using hz'
  refine ⟨(m + 1) * P, Nat.mul_pos (Nat.succ_pos m) hP, fun n =>
    ⟨((bernoulli m).den : ℤ) * ∑ i ∈ Finset.range m, z i * ((m + 1).choose i : ℤ) * (n : ℤ) ^ (m - 1 - i), ?_⟩⟩
  have hm1 : ((m : ℚ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  have hinv : ((m : ℚ) + 1) * ((m : ℚ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hm1
  have key : ((m : ℚ) + 1) * P * ∑ j ∈ Finset.range n, (j : ℚ) ^ m
      = ((m : ℚ) + 1) * P * bernoulli m * n
        + (n : ℚ) ^ 2 * ∑ i ∈ Finset.range m, (z i : ℚ) * ((m + 1).choose i : ℚ) * (n : ℚ) ^ (m - 1 - i) := by
    rw [sum_range_pow, Finset.sum_range_succ, mul_add, Finset.mul_sum, Finset.mul_sum, add_comm]
    congr 1
    · rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one]
      push_cast
      rw [div_eq_mul_inv]
      linear_combination (((m : ℚ) + 1) * P * bernoulli m * n) * hinv
    · apply Finset.sum_congr rfl
      intro i hi
      have e : m + 1 - i = (m - 1 - i) + 2 := by
        have := Finset.mem_range.mp hi
        omega
      rw [e, pow_add, ← hzz i hi, div_eq_mul_inv]
      linear_combination ((P : ℚ) * bernoulli i * ((m + 1).choose i : ℚ) * (n : ℚ) ^ (m - 1 - i) * (n : ℚ) ^ 2) * hinv
  have hB : ((bernoulli m).den : ℚ) * bernoulli m = (bernoulli m).num := by
    rw [mul_comm]
    exact Rat.mul_den_eq_num _
  have fin : (((m + 1) * P : ℕ) : ℚ) * ((bernoulli m).den : ℚ) * ∑ j ∈ Finset.range n, (j : ℚ) ^ m
      = (((m + 1) * P : ℕ) : ℚ) * (bernoulli m).num * (n : ℚ) + (n : ℚ) ^ 2 * (((bernoulli m).den : ℚ)
        * ∑ i ∈ Finset.range m, (z i : ℚ) * ((m + 1).choose i : ℚ) * (n : ℚ) ^ (m - 1 - i)) := by
    push_cast
    linear_combination ((bernoulli m).den : ℚ) * key + ((m : ℚ) + 1) * P * n * hB
  exact_mod_cast fin

-- MODULE 2: permutation of residues and the binomial expansion modulo n^2
theorem p519_binom (x y : ℤ) (e : ℕ) :
    ∃ Z : ℤ, (x + y) ^ (e + 1) = x ^ (e + 1) + ((e : ℤ) + 1) * x ^ e * y + y ^ 2 * Z := by
  induction e with
  | zero => exact ⟨0, by ring⟩
  | succ e ih =>
    obtain ⟨Z, hZ⟩ := ih
    refine ⟨((e : ℤ) + 1) * x ^ e + (x + y) * Z, ?_⟩
    rw [pow_succ, hZ]
    push_cast
    ring

theorem p519_perm (n a : ℕ) (hn : 0 < n) (ha : Nat.Coprime a n) (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range n, f (j * a % n) = ∑ j ∈ Finset.range n, f j := by
  have hinj : Set.InjOn (fun j : ℕ => j * a % n) (Finset.range n : Set ℕ) := by
    intro j hj j' hj' h
    have h1 : j ≡ j' [MOD n] := Nat.ModEq.cancel_right_of_coprime (c := a) ha.symm h
    exact Nat.ModEq.eq_of_lt_of_lt h1 (Finset.mem_range.mp (Finset.mem_coe.mp hj))
      (Finset.mem_range.mp (Finset.mem_coe.mp hj'))
  have himg : (Finset.range n).image (fun j : ℕ => j * a % n) = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Nat.mod_lt _ hn)
    · rw [Finset.card_image_of_injOn hinj]
  calc ∑ j ∈ Finset.range n, f (j * a % n)
      = ∑ x ∈ (Finset.range n).image (fun j : ℕ => j * a % n), f x := (Finset.sum_image hinj).symm
    _ = ∑ j ∈ Finset.range n, f j := by rw [himg]

theorem p519_perm_binom (n a e : ℕ) (hn : 0 < n) (ha : Nat.Coprime a n) : ∃ Z : ℤ,
    ((a : ℤ) ^ (e + 1) - 1) * ∑ j ∈ Finset.range n, (j : ℤ) ^ (e + 1)
      = ((e : ℤ) + 1) * (n : ℤ) * (∑ j ∈ Finset.range n, ((j * a % n : ℕ) : ℤ) ^ e * ((j * a / n : ℕ) : ℤ))
        + (n : ℤ) ^ 2 * Z := by
  have hb : ∀ j : ℕ, ∃ Z : ℤ, ((j : ℤ) * (a : ℤ)) ^ (e + 1) = ((j * a % n : ℕ) : ℤ) ^ (e + 1)
      + ((e : ℤ) + 1) * ((j * a % n : ℕ) : ℤ) ^ e * ((n : ℤ) * ((j * a / n : ℕ) : ℤ))
      + ((n : ℤ) * ((j * a / n : ℕ) : ℤ)) ^ 2 * Z := by
    intro j
    obtain ⟨Z, hZ⟩ := p519_binom ((j * a % n : ℕ) : ℤ) ((n : ℤ) * ((j * a / n : ℕ) : ℤ)) e
    refine ⟨Z, ?_⟩
    rw [← hZ]
    have h := Nat.mod_add_div (j * a) n
    have h2 : ((j : ℤ) * (a : ℤ)) = ((j * a % n : ℕ) : ℤ) + (n : ℤ) * ((j * a / n : ℕ) : ℤ) := by
      exact_mod_cast h.symm
    rw [h2]
  choose Zf hZf using hb
  have hp := p519_perm n a hn ha (fun x => (x : ℤ) ^ (e + 1))
  beta_reduce at hp
  refine ⟨∑ j ∈ Finset.range n, ((j * a / n : ℕ) : ℤ) ^ 2 * Zf j, ?_⟩
  have hs : ∑ j ∈ Finset.range n, ((j : ℤ) * (a : ℤ)) ^ (e + 1)
      = ∑ j ∈ Finset.range n, ((j * a % n : ℕ) : ℤ) ^ (e + 1)
        + ∑ j ∈ Finset.range n, ((e : ℤ) + 1) * ((j * a % n : ℕ) : ℤ) ^ e * ((n : ℤ) * ((j * a / n : ℕ) : ℤ))
        + ∑ j ∈ Finset.range n, ((n : ℤ) * ((j * a / n : ℕ) : ℤ)) ^ 2 * Zf j := by
    rw [Finset.sum_congr rfl (fun j _ => hZf j), Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hl : ∑ j ∈ Finset.range n, ((j : ℤ) * (a : ℤ)) ^ (e + 1)
      = (a : ℤ) ^ (e + 1) * ∑ j ∈ Finset.range n, (j : ℤ) ^ (e + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hT : ∑ j ∈ Finset.range n, ((e : ℤ) + 1) * ((j * a % n : ℕ) : ℤ) ^ e * ((n : ℤ) * ((j * a / n : ℕ) : ℤ))
      = ((e : ℤ) + 1) * (n : ℤ) * (∑ j ∈ Finset.range n, ((j * a % n : ℕ) : ℤ) ^ e * ((j * a / n : ℕ) : ℤ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hZ2 : ∑ j ∈ Finset.range n, ((n : ℤ) * ((j * a / n : ℕ) : ℤ)) ^ 2 * Zf j
      = (n : ℤ) ^ 2 * ∑ j ∈ Finset.range n, ((j * a / n : ℕ) : ℤ) ^ 2 * Zf j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  linear_combination hs - hl + hp + hT + hZ2

-- MODULE 3: periodicity of powers modulo p and of the sum T
theorem p519_pow_per (p : ℕ) [Fact p.Prime] (x : ZMod p) (e t : ℕ) (he : 1 ≤ e) :
    x ^ (e + t * (p - 1)) = x ^ e := by
  induction t with
  | zero => rw [Nat.zero_mul, Nat.add_zero]
  | succ t ih =>
    have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    rw [Nat.add_mul, Nat.one_mul]
    generalize t * (p - 1) = u at ih ⊢
    have h : e + (u + (p - 1)) = (e - 1 + u) + p := by omega
    have h2 : e - 1 + u + 1 = e + u := by omega
    rw [h, pow_add, ZMod.pow_card, ← pow_succ, h2, ih]

theorem p519_T_per (p : ℕ) [Fact p.Prime] (a n e t : ℕ) (he : 1 ≤ e) :
    (p : ℤ) ∣ (∑ j ∈ Finset.range n, ((j * a % n : ℕ) : ℤ) ^ (e + t * (p - 1)) * ((j * a / n : ℕ) : ℤ))
      - ∑ j ∈ Finset.range n, ((j * a % n : ℕ) : ℤ) ^ e * ((j * a / n : ℕ) : ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [Int.cast_sub, Int.cast_sum, Int.cast_sum, sub_eq_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow, p519_pow_per p _ e t he]

-- MODULE 4: a primitive root
theorem p519_prim (p : ℕ) [Fact p.Prime] :
    ∃ a : ℕ, Nat.Coprime a p ∧ ∀ m : ℕ, ¬ (p - 1 ∣ m) → ¬ (p : ℤ) ∣ (a : ℤ) ^ m - 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have ho : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hp := (Fact.out : p.Prime)
  refine ⟨(g : ZMod p).val, ?_, ?_⟩
  · apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have h0 : (((g : ZMod p).val : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [ZMod.natCast_zmod_val] at h0
    exact g.ne_zero h0
  · intro m hm hd
    apply hm
    rw [← ho, orderOf_dvd_iff_pow_eq_one]
    have h1 : (((((g : ZMod p).val : ℕ) : ℤ) ^ m - 1 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    rw [Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one, ZMod.natCast_zmod_val, sub_eq_zero] at h1
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, h1, Units.val_one]

-- MODULE 5: the congruence (*) between the Bernoulli numerator and the sum T
theorem p519_cop (p : ℕ) (hp : p.Prime) (x y : ℤ) (N : ℕ) (hx : ¬ (p : ℤ) ∣ x) (h : (p : ℤ) ^ N ∣ x * y) :
    (p : ℤ) ^ N ∣ y := by
  have hc : IsCoprime ((p : ℤ) ^ N) x :=
    IsCoprime.pow_left ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hx)
  exact hc.dvd_of_dvd_mul_left h

theorem p519_star_aux (n a e L : ℕ) (hn : 0 < n) (ha : Nat.Coprime a n)
    (hF : ∃ Z : ℤ, (L : ℤ) * ((bernoulli (e + 1)).den : ℤ) * ∑ j ∈ Finset.range n, (j : ℤ) ^ (e + 1)
      = (L : ℤ) * (bernoulli (e + 1)).num * (n : ℤ) + (n : ℤ) ^ 2 * Z) :
    ∃ W : ℤ, (L : ℤ) * (((bernoulli (e + 1)).den : ℤ) * ((e : ℤ) + 1)
        * (∑ j ∈ Finset.range n, ((j * a % n : ℕ) : ℤ) ^ e * ((j * a / n : ℕ) : ℤ))
        - ((a : ℤ) ^ (e + 1) - 1) * (bernoulli (e + 1)).num) = (n : ℤ) * W := by
  obtain ⟨Z1, h1⟩ := hF
  obtain ⟨Z2, h2⟩ := p519_perm_binom n a e hn ha
  refine ⟨((a : ℤ) ^ (e + 1) - 1) * Z1 - (L : ℤ) * ((bernoulli (e + 1)).den : ℤ) * Z2, ?_⟩
  have hn' : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
  apply mul_left_cancel₀ hn'
  linear_combination ((a : ℤ) ^ (e + 1) - 1) * h1 - (L : ℤ) * ((bernoulli (e + 1)).den : ℤ) * h2

theorem p519_star (p a e : ℕ) (hp : p.Prime) (ha : Nat.Coprime a p) : ∃ c : ℕ, ∀ N M : ℕ, c + N ≤ M →
    (p : ℤ) ^ N ∣ ((bernoulli (e + 1)).den : ℤ) * ((e : ℤ) + 1)
        * (∑ j ∈ Finset.range (p ^ M), ((j * a % p ^ M : ℕ) : ℤ) ^ e * ((j * a / p ^ M : ℕ) : ℤ))
        - ((a : ℤ) ^ (e + 1) - 1) * (bernoulli (e + 1)).num := by
  obtain ⟨L, hL, hF⟩ := p519_faulhaber (e + 1)
  obtain ⟨c, L', hL', hLe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hL.ne' p hp.ne_one
  refine ⟨c, fun N M hNM => ?_⟩
  obtain ⟨W, hW⟩ := p519_star_aux (p ^ M) a e L (pow_pos hp.pos M) (Nat.Coprime.pow_right M ha) (hF (p ^ M))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hNM
  generalize ((bernoulli (e + 1)).den : ℤ) * ((e : ℤ) + 1)
        * (∑ j ∈ Finset.range (p ^ M), ((j * a % p ^ M : ℕ) : ℤ) ^ e * ((j * a / p ^ M : ℕ) : ℤ))
        - ((a : ℤ) ^ (e + 1) - 1) * (bernoulli (e + 1)).num = X at hW ⊢
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hL'' : ¬ (p : ℤ) ∣ (L' : ℤ) := fun h => hL' (Int.natCast_dvd_natCast.mp h)
  apply p519_cop p hp (L' : ℤ) X N hL''
  refine ⟨(p : ℤ) ^ d * W, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero c hp0)
  rw [hLe, hd] at hW
  push_cast at hW
  rw [pow_add, pow_add] at hW
  linear_combination hW

-- MODULE 6: Adams' divisibility and the Kummer-type step for regular primes
theorem p519_num_den (p m : ℕ) (hp : p.Prime) (hN : (p : ℤ) ∣ (bernoulli m).num) :
    ¬ (p : ℤ) ∣ ((bernoulli m).den : ℤ) := by
  intro hD
  have h1 : p ∣ (bernoulli m).num.natAbs := Int.natCast_dvd.mp hN
  have h2 : p ∣ (bernoulli m).den := Int.natCast_dvd_natCast.mp hD
  have h3 := Nat.dvd_gcd h1 h2
  have hg : Nat.gcd (bernoulli m).num.natAbs (bernoulli m).den = 1 := (bernoulli m).reduced
  rw [hg] at h3
  exact hp.ne_one (Nat.dvd_one.mp h3)

theorem p519_adams (p m v : ℕ) (hp : p.Prime) (hm : 0 < m) (hpm : ¬ (p - 1 ∣ m)) (hv : p ^ v ∣ m) :
    (p : ℤ) ^ v ∣ (bernoulli m).num := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha, hpr⟩ := p519_prim p
  obtain ⟨e, rfl⟩ : ∃ e : ℕ, m = e + 1 := ⟨m - 1, by omega⟩
  obtain ⟨c, hc⟩ := p519_star p a e hp ha
  have h := hc v (c + v) le_rfl
  have hv' : (p : ℤ) ^ v ∣ ((e : ℤ) + 1) := by
    have h0 := Int.natCast_dvd_natCast.mpr hv
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one] at h0
    exact h0
  have h3 := Dvd.dvd.mul_right (Dvd.dvd.mul_left hv' ((bernoulli (e + 1)).den : ℤ))
    (∑ j ∈ Finset.range (p ^ (c + v)), ((j * a % p ^ (c + v) : ℕ) : ℤ) ^ e * ((j * a / p ^ (c + v) : ℕ) : ℤ))
  have h2 := dvd_sub h3 h
  rw [sub_sub_cancel] at h2
  exact p519_cop p hp _ _ v (hpr (e + 1) hpm) h2

theorem p519_kummer (p m : ℕ) (hreg : IsRegularPrime p) (h3 : 3 < p) (hm : 0 < m) (hev : Even m)
    (hpm : ¬ (p - 1 ∣ m)) : ∀ k : ℕ, (p : ℤ) ^ k ∣ (bernoulli m).num → p ^ k ∣ m := by
  have hp := hreg.1
  have : Fact p.Prime := ⟨hp⟩
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  intro k
  induction k with
  | zero =>
    intro _
    rw [pow_zero]
    exact one_dvd m
  | succ k ih =>
    intro hk
    have hk0 : (p : ℤ) ^ k ∣ (bernoulli m).num := dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ k)) hk
    have hk1 : (p : ℤ) ∣ (bernoulli m).num := dvd_trans (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero k)) hk
    obtain ⟨m', hm'⟩ := ih hk0
    by_contra hcon
    have hpm' : ¬ p ∣ m' := by
      intro hd
      apply hcon
      rw [hm', pow_succ]
      exact Nat.mul_dvd_mul_left _ hd
    obtain ⟨a, ha, hpr⟩ := p519_prim p
    have hpe : Even (p - 1) := by
      rcases hp.eq_two_or_odd' with h | h
      · omega
      · obtain ⟨w, hw⟩ := h
        exact ⟨w, by omega⟩
    have hmd := Nat.mod_add_div m (p - 1)
    have hrev : Even (m % (p - 1)) := by
      have h0 : Even (m % (p - 1) + (p - 1) * (m / (p - 1))) := by
        rw [hmd]
        exact hev
      exact (Nat.even_add.mp h0).mpr (Even.mul_right hpe _)
    have hrlt : m % (p - 1) < p - 1 := Nat.mod_lt _ (by omega)
    have hr0 : m % (p - 1) ≠ 0 := fun h => hpm (Nat.dvd_of_mod_eq_zero h)
    generalize m % (p - 1) = r at hmd hrev hrlt hr0
    generalize m / (p - 1) = t at hmd
    have hr2 : 2 ≤ r ∧ r ≤ p - 3 := by
      obtain ⟨x, hx⟩ := hrev
      obtain ⟨w, hw⟩ := hpe
      omega
    have hrp : ¬ (p - 1 ∣ r) := Nat.not_dvd_of_pos_of_lt (by omega) hrlt
    obtain ⟨cm, hcm⟩ := p519_star p a (m - 1) hp ha
    obtain ⟨cr, hcr⟩ := p519_star p a (r - 1) hp ha
    obtain ⟨M, hM⟩ : ∃ M : ℕ, M = cm + cr + (k + 1) := ⟨_, rfl⟩
    have hA := hcm (k + 1) M (by omega)
    have hB := hcr 1 M (by omega)
    have hper := p519_T_per p a (p ^ M) (r - 1) t (by omega)
    have hm1 : m - 1 + 1 = m := by omega
    have hmc : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by omega
    have hr1 : r - 1 + 1 = r := by omega
    have hrc : ((r - 1 : ℕ) : ℤ) + 1 = (r : ℤ) := by omega
    have he : m - 1 = r - 1 + t * (p - 1) := by
      rw [Nat.mul_comm t (p - 1)]
      omega
    rw [hm1, hmc, he] at hA
    rw [hr1, hrc, pow_one] at hB
    generalize (∑ j ∈ Finset.range (p ^ M), ((j * a % p ^ M : ℕ) : ℤ) ^ (r - 1 + t * (p - 1))
      * ((j * a / p ^ M : ℕ) : ℤ)) = Tm at hA hper
    generalize (∑ j ∈ Finset.range (p ^ M), ((j * a % p ^ M : ℕ) : ℤ) ^ (r - 1)
      * ((j * a / p ^ M : ℕ) : ℤ)) = Tr at hB hper
    have hA2 := dvd_add hA (Dvd.dvd.mul_left hk ((a : ℤ) ^ m - 1))
    rw [sub_add_cancel] at hA2
    have hmcast : (m : ℤ) = (p : ℤ) ^ k * (m' : ℤ) := by
      rw [hm']
      push_cast
      ring
    have hA3 : (p : ℤ) ^ k * (p : ℤ) ∣ (p : ℤ) ^ k * (((bernoulli m).den : ℤ) * (m' : ℤ) * Tm) := by
      have e1 : (p : ℤ) ^ k * (p : ℤ) = (p : ℤ) ^ (k + 1) := (pow_succ _ _).symm
      have e2 : (p : ℤ) ^ k * (((bernoulli m).den : ℤ) * (m' : ℤ) * Tm) = ((bernoulli m).den : ℤ) * (m : ℤ) * Tm := by
        rw [hmcast]
        ring
      rw [e1, e2]
      exact hA2
    have hA4 : (p : ℤ) ∣ ((bernoulli m).den : ℤ) * (m' : ℤ) * Tm :=
      (mul_dvd_mul_iff_left (pow_ne_zero k hp0)).mp hA3
    have hTm : (p : ℤ) ∣ Tm := by
      rcases hpi.dvd_or_dvd hA4 with h | h
      · rcases hpi.dvd_or_dvd h with h' | h'
        · exact absurd h' (p519_num_den p m hp hk1)
        · exact absurd (Int.natCast_dvd_natCast.mp h') hpm'
      · exact h
    have hTr := dvd_sub hTm hper
    rw [sub_sub_cancel] at hTr
    have hB2 := dvd_sub (Dvd.dvd.mul_left hTr (((bernoulli r).den : ℤ) * (r : ℤ))) hB
    rw [sub_sub_cancel] at hB2
    rcases hpi.dvd_or_dvd hB2 with h | h
    · exact hpr r hrp h
    · exact hreg.2 r (Finset.mem_Icc.mpr hr2) hrev h

-- MODULE 7: the p-part of von Staudt-Clausen
theorem p519_sum_inv (F : Finset ℕ) (hF : ∀ q ∈ F, q ≠ 0) :
    ∃ z : ℤ, (∏ q ∈ F, (q : ℚ)) * ∑ q ∈ F, (1 : ℚ) / (q : ℚ) = (z : ℚ) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by rw [Finset.sum_empty, mul_zero, Int.cast_zero]⟩
  | insert b s hb ih =>
    obtain ⟨z, hz⟩ := ih (fun q hq => hF q (Finset.mem_insert_of_mem hq))
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hF b (Finset.mem_insert_self b s))
    have h1 : (b : ℚ) * (1 / (b : ℚ)) = 1 := mul_one_div_cancel hb0
    refine ⟨((∏ q ∈ s, q : ℕ) : ℤ) + (b : ℤ) * z, ?_⟩
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    push_cast
    linear_combination (∏ q ∈ s, (q : ℚ)) * h1 + (b : ℚ) * hz

theorem p519_vsc (k : ℕ) : ∃ F : Finset ℕ, (∃ z : ℤ, (z : ℚ) = bernoulli (2 * k) + ∑ q ∈ F, (1 : ℚ) / (q : ℚ))
    ∧ (∀ q ∈ F, q.Prime) ∧ (∀ q : ℕ, q.Prime → (q - 1) ∣ 2 * k → q < 2 * k + 2 → q ∈ F) := by
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  exact ⟨_, ⟨z, hz⟩, fun q hq => (Finset.mem_filter.mp hq).2.1,
    fun q h1 h2 h3 => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h3, h1, h2⟩⟩

theorem p519_staudt (p m : ℕ) (hp : p.Prime) (hm : 0 < m) (hev : Even m) (hpm : p - 1 ∣ m) :
    ¬ (p : ℤ) ∣ (bernoulli m).num := by
  classical
  intro hN
  obtain ⟨k0, hk0⟩ := hev
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = 2 * k := ⟨k0, by omega⟩
  obtain ⟨F, ⟨z, hz⟩, hFp, hFm⟩ := p519_vsc k
  have hpF : p ∈ F := by
    have hle := Nat.le_of_dvd hm hpm
    exact hFm p hp hpm (by omega)
  rw [← Finset.add_sum_erase F _ hpF] at hz
  obtain ⟨w, hw⟩ := p519_sum_inv (F.erase p) (fun q hq => (hFp q (Finset.mem_of_mem_erase hq)).ne_zero)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hB : bernoulli (2 * k) * ((bernoulli (2 * k)).den : ℚ) = ((bernoulli (2 * k)).num : ℚ) :=
    Rat.mul_den_eq_num _
  have hz' : (z : ℚ) * p = bernoulli (2 * k) * p + 1 + (∑ q ∈ F.erase p, (1 : ℚ) / (q : ℚ)) * p := by
    linear_combination (p : ℚ) * hz + one_div_mul_cancel hp0
  have hQ : ((∏ q ∈ F.erase p, q : ℕ) : ℚ) = ∏ q ∈ F.erase p, (q : ℚ) := Nat.cast_prod _ _
  rw [← hQ] at hw
  have hp' : p ∣ ∏ q ∈ F.erase p, q → False := by
    intro h
    obtain ⟨q, hq, hpq⟩ := Prime.exists_mem_finset_dvd hp.prime h
    have hqp := (Nat.prime_dvd_prime_iff_eq hp (hFp q (Finset.mem_of_mem_erase hq))).mp hpq
    exact Finset.ne_of_mem_erase hq hqp.symm
  generalize (∏ q ∈ F.erase p, q) = Q at hw hp'
  generalize (∑ q ∈ F.erase p, (1 : ℚ) / (q : ℚ)) = s at hw hz'
  have hq : (Q : ℚ) * ((bernoulli (2 * k)).num : ℚ) * (p : ℚ) + (Q : ℚ) * ((bernoulli (2 * k)).den : ℚ)
      = ((Q : ℚ) * (z : ℚ) - (w : ℚ)) * ((bernoulli (2 * k)).den : ℚ) * (p : ℚ) := by
    linear_combination (-(Q : ℚ) * p) * hB + (-(Q : ℚ) * ((bernoulli (2 * k)).den : ℚ)) * hz'
      + (-((bernoulli (2 * k)).den : ℚ) * p) * hw
  have hi : (Q : ℤ) * (bernoulli (2 * k)).num * (p : ℤ) + (Q : ℤ) * ((bernoulli (2 * k)).den : ℤ)
      = ((Q : ℤ) * z - w) * ((bernoulli (2 * k)).den : ℤ) * (p : ℤ) := by
    exact_mod_cast hq
  have hdv : (p : ℤ) ∣ (Q : ℤ) * ((bernoulli (2 * k)).den : ℤ) :=
    ⟨((Q : ℤ) * z - w) * ((bernoulli (2 * k)).den : ℤ) - (Q : ℤ) * (bernoulli (2 * k)).num, by
      linear_combination hi⟩
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdv with h | h
  · exact hp' (Int.natCast_dvd_natCast.mp h)
  · exact p519_num_den p (2 * k) hp hN h

end OeisA122270Corrected

open OMA.S_oeis_a122270 OeisA122270Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a122270.main := by
  have key : ∀ p k m : ℕ, IsRegularPrime p → 3 < p → 0 < k → 0 < m → Even m →
      (p : ℤ) ^ k ∣ (bernoulli m).num → 2 * p ^ k ∣ m := by
    intro p k m hreg h3 hk hm hev hd
    have hp := hreg.1
    have hpm : ¬ (p - 1 ∣ m) := by
      intro h
      exact p519_staudt p m hp hm hev h (dvd_trans (dvd_pow_self (p : ℤ) hk.ne') hd)
    have h1 := p519_kummer p m hreg h3 hm hev hpm k hd
    have hc : Nat.Coprime 2 (p ^ k) :=
      Nat.Coprime.pow_right k ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega))
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hc hev.two_dvd h1
  refine ⟨?_, ?_, ?_⟩
  · intro p k hreg h3 hk
    have hp := hreg.1
    apply p519_adams p (2 * p ^ k) k hp (Nat.mul_pos (by omega) (pow_pos hp.pos k)) ?_ (Dvd.intro_left 2 rfl)
    intro h
    have hc0 : ¬ p ∣ p - 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hc : Nat.Coprime (p - 1) (p ^ k) :=
      Nat.Coprime.pow_right k (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hc0))
    have hle := Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_right h)
    omega
  · intro p k m hreg h3 hk hm hev hd
    exact Nat.le_of_dvd hm (key p k m hreg h3 hk hm hev hd)
  · intro p k m hreg h3 hk hm hev hd
    obtain ⟨s, hs⟩ := key p k m hreg h3 hk hm hev hd
    refine ⟨s, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos s with h | h
      · rw [h, Nat.mul_zero] at hs
        omega
      · exact h
    · rw [hs]
      ring
