import OMAStatements.S_mo_435850

import Mathlib

/-!
# MathOverflow 435850 for a non-degenerate recurrence: the odd-indexed Fibonacci numbers

a = 1, 2, 5, 13, 34, … (a_i = F_{2i+1}), a_{i+2} = 3a_{i+1} − a_i, and Q = 2. The characteristic roots x, y satisfy
xⁿ − yⁿ = (x − y)·Uₙ with U = 0, 1, 3, 8, 21, … positive for n > 0, so no ratio is a root of unity; the sequence is strictly
increasing, so it is not eventually periodic. Modulo any M the map (u, v) ↦ (v, 3v − u) is a permutation of finite order P,
so the sequence is purely periodic with period P. Extended backwards it is a palindrome (a_{−1−i} = a_i), hence
a_{K−1−i} ≡ a_i (mod M) for every even multiple K of P with K > i. The indices i and K − 1 − i have opposite parity, so every
nonempty fibre contains indices of both parities.
-/

namespace Mo435850Changed
open OMA.S_mo_435850
open scoped BigOperators

/-- The odd-indexed Fibonacci numbers 1, 2, 5, 13, 34, ... -/
def p192A : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | (n + 2) => 3 * p192A (n + 1) - p192A n

/-- The even-indexed Fibonacci numbers 0, 1, 3, 8, 21, ... -/
def p192U : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (n + 2) => 3 * p192U (n + 1) - p192U n

theorem p192A_rec (n : ℕ) : p192A (n + 2) = 3 * p192A (n + 1) - p192A n := by
  rw [p192A]

theorem p192U_rec (n : ℕ) : p192U (n + 2) = 3 * p192U (n + 1) - p192U n := by
  rw [p192U]

theorem p192A_grow (n : ℕ) : 0 < p192A n ∧ p192A n < p192A (n + 1) := by
  induction n with
  | zero => exact ⟨by norm_num [p192A], by norm_num [p192A]⟩
  | succ n ih =>
    have h := p192A_rec n
    exact ⟨by linarith [ih.1, ih.2], by rw [h]; linarith [ih.1, ih.2]⟩

theorem p192U_grow (n : ℕ) : 0 ≤ p192U n ∧ p192U n < p192U (n + 1) := by
  induction n with
  | zero => exact ⟨by norm_num [p192U], by norm_num [p192U]⟩
  | succ n ih =>
    have h := p192U_rec n
    exact ⟨by linarith [ih.1, ih.2], by rw [h]; linarith [ih.1, ih.2]⟩

theorem p192_pow_sub (x y : ℂ) (hx : x ^ 2 = 3 * x - 1) (hy : y ^ 2 = 3 * y - 1) (n : ℕ) :
    x ^ n - y ^ n = (x - y) * (p192U n : ℂ) ∧
      x ^ (n + 1) - y ^ (n + 1) = (x - y) * (p192U (n + 1) : ℂ) := by
  induction n with
  | zero => constructor <;> simp [p192U]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [p192U_rec n]
    push_cast
    have e1 : x ^ (n + 1 + 1) = 3 * x ^ (n + 1) - x ^ n := by
      linear_combination x ^ n * hx
    have e2 : y ^ (n + 1 + 1) = 3 * y ^ (n + 1) - y ^ n := by
      linear_combination y ^ n * hy
    rw [e1, e2]
    linear_combination 3 * ih.2 - ih.1

theorem p192_roots (x y : ℂ) (hx : x ^ 2 = 3 * x - 1) (hy : y ^ 2 = 3 * y - 1) (hxy : x ≠ y)
    (m : ℕ) (hm : 0 < m) : x ^ m ≠ y ^ m := by
  intro h
  have h1 := (p192_pow_sub x y hx hy m).1
  rw [h, sub_self] at h1
  rcases mul_eq_zero.mp h1.symm with h2 | h2
  · exact hxy (sub_eq_zero.mp h2)
  · have h3 : p192U m = 0 := by exact_mod_cast h2
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h4 := p192U_grow k
    linarith [h4.1, h4.2]

/-- One step of the recurrence, as a permutation of pairs of residues. -/
def p192T (M : ℕ) : Equiv.Perm (ZMod M × ZMod M) where
  toFun p := (p.2, 3 * p.2 - p.1)
  invFun p := (3 * p.1 - p.2, p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

theorem p192T_pow (M n : ℕ) :
    ((p192T M) ^ n) (1, 2) = ((p192A n : ZMod M), (p192A (n + 1) : ZMod M)) := by
  induction n with
  | zero => simp [p192A]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, p192A_rec n]
    simp [p192T]

/-- If the state returns after K steps, the sequence read backwards from K - 1 repeats itself. -/
theorem p192_palin (M K : ℕ) (h0 : (p192A K : ZMod M) = 1) (h1 : (p192A (K + 1) : ZMod M) = 2)
    (i : ℕ) : ∀ j : ℕ, i + j + 1 = K →
      (p192A j : ZMod M) = p192A i ∧
        (p192A (j + 1) : ZMod M) = 3 * p192A i - p192A (i + 1) := by
  have back : ∀ j : ℕ, (p192A j : ZMod M) = 3 * p192A (j + 1) - p192A (j + 2) := by
    intro j
    rw [p192A_rec j]
    push_cast
    ring
  have a0 : (p192A 0 : ZMod M) = 1 := by simp [p192A]
  have a1 : (p192A (0 + 1) : ZMod M) = 2 := by simp [p192A]
  induction i with
  | zero =>
    intro j hj
    obtain rfl : K = j + 1 := by omega
    refine ⟨?_, ?_⟩
    · rw [back j, h0, h1, a0]; ring
    · rw [h0, a0, a1]; ring
  | succ i ih =>
    intro j hj
    obtain ⟨e1, e2⟩ := ih (j + 1) (by omega)
    refine ⟨?_, ?_⟩
    · rw [back j, e1, e2]; ring
    · rw [e1, back i]

/-- Every index has a partner of the other parity with the same residue. -/
theorem p192_partner (M : ℕ) (hM : 0 < M) (i : ℕ) :
    ∃ j : ℕ, (i + j) % 2 = 1 ∧ (p192A j : ZMod M) = p192A i := by
  have : NeZero M := ⟨hM.ne'⟩
  have hP : 0 < orderOf (p192T M) := orderOf_pos (p192T M)
  have hK : (p192T M) ^ (orderOf (p192T M) * (2 * (i + 1))) = 1 := by
    rw [pow_mul, pow_orderOf_eq_one, one_pow]
  have hle : 2 * (i + 1) ≤ orderOf (p192T M) * (2 * (i + 1)) := Nat.le_mul_of_pos_left _ hP
  have hev : (orderOf (p192T M) * (2 * (i + 1))) % 2 = 0 := by
    rw [show orderOf (p192T M) * (2 * (i + 1)) = 2 * (orderOf (p192T M) * (i + 1)) by ring]
    exact Nat.mul_mod_right 2 _
  generalize orderOf (p192T M) * (2 * (i + 1)) = K at hK hle hev
  have h := p192T_pow M K
  rw [hK, Equiv.Perm.one_apply] at h
  have h0 : (p192A K : ZMod M) = 1 := (congrArg Prod.fst h).symm
  have h1 : (p192A (K + 1) : ZMod M) = 2 := (congrArg Prod.snd h).symm
  exact ⟨K - 1 - i, by omega, (p192_palin M K h0 h1 i (K - 1 - i) (by omega)).1⟩

end Mo435850Changed

open scoped BigOperators in
open OMA.S_mo_435850 Mo435850Changed in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435850.main) := by
  intro H
  have root : ∀ z : ℂ, z ^ 2 = ∑ k : Fin 2, ((![-1, 3] : Fin 2 → ℤ) k : ℂ) * z ^ (k : ℕ) →
      z ^ 2 = 3 * z - 1 := by
    intro z hz
    rw [Fin.sum_univ_two] at hz
    have hz' : z ^ 2 = ((-1 : ℤ) : ℂ) * z ^ 0 + ((3 : ℤ) : ℂ) * z ^ 1 := hz
    rw [hz']
    push_cast
    ring
  obtain ⟨M, r, hM, ⟨i, hi⟩, hall⟩ := H 2 ![-1, 3] p192A (by norm_num) (Or.inr rfl)
    (by
      intro i
      rw [Fin.sum_univ_two, p192A_rec i]
      change _ = (-1) * p192A i + 3 * p192A (i + 1)
      ring)
    (fun x y hx hy hxy m hm => p192_roots x y (root x hx) (root y hy) hxy m hm)
    (by
      rintro ⟨N, p, hp, h⟩
      have hmono : StrictMono p192A := strictMono_nat_of_lt_succ (fun n => (p192A_grow n).2)
      exact absurd (h N le_rfl) (hmono (Nat.lt_add_of_pos_right hp)).ne')
    2 (by norm_num)
  obtain ⟨j, hodd, hj⟩ := p192_partner M hM i
  have hji : Int.ModEq (M : ℤ) (p192A j) (p192A i) := (ZMod.intCast_eq_intCast_iff _ _ M).mp hj
  have hpar : i % 2 = j % 2 := hall i j hi (hji.trans hi)
  omega
