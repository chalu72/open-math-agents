import OMAStatements.S_oeis_a007655

import Mathlib

/-!
# OEIS A007655: Dement's three identities, with the index of A098301 corrected

Let `(u j, v j)` be the solutions of `x² = 3 y² + 1` in natural numbers:
`(1, 0), (2, 1), (7, 4), (26, 15), ...`, `u (j+1) = 2 u j + 3 v j`, `v (j+1) = u j + 2 v j`.
A descent (`pell_sol`) shows that there are no other solutions. From this:

* the terms of A007654 are the numbers `3 (v j)²` (`isA007654_iff`), so `4 A007655(n+1) = 2 u n v n`;
* the terms of A046184 are the numbers `(u j + v j)²` (`isA046184_iff`);
* the terms of A055793 are `0` and the numbers `(u j)²` (`isA055793_iff`);
* `A098301(n) = (T_n(7) - 1)/6 = (v n)²` (`A098301_eq`), since `T_n(7) = u (2n) = 6 (v n)² + 1`.

`Nat.nth` of a predicate whose solutions are enumerated by a strictly increasing function is
that function (`nth_eq_of_range`). The three identities then become polynomial identities in
`u n`, `v n`:
`2uv + (u' + v')² = u² + v²` (with `u = 2u' + 3v'`, `v = u' + 2v'`), `2uv + v² + u² = (u + v)²`,
`(2uv)² = (v (2n))²`.
-/

namespace A007655Corrected
open OMA.S_oeis_a007655


/-! ### The solutions of `x² = 3 y² + 1` -/

def uv : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | j + 1 => (2 * (uv j).1 + 3 * (uv j).2, (uv j).1 + 2 * (uv j).2)

def u (j : ℕ) : ℕ := (uv j).1
def v (j : ℕ) : ℕ := (uv j).2

lemma u_zero : u 0 = 1 := rfl
lemma v_zero : v 0 = 0 := rfl
lemma u_succ (j : ℕ) : u (j + 1) = 2 * u j + 3 * v j := rfl
lemma v_succ (j : ℕ) : v (j + 1) = u j + 2 * v j := rfl

lemma pell (j : ℕ) : u j ^ 2 = 3 * v j ^ 2 + 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [u_succ, v_succ]
    nlinarith [ih]

lemma u_pos (j : ℕ) : 1 ≤ u j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [u_succ]
    omega

lemma u_lt (j : ℕ) : u j < u (j + 1) := by
  rw [u_succ]
  have := u_pos j
  omega

lemma v_lt (j : ℕ) : v j < v (j + 1) := by
  rw [v_succ]
  have := u_pos j
  omega

lemma u_strictMono : StrictMono u := strictMono_nat_of_lt_succ u_lt
lemma v_strictMono : StrictMono v := strictMono_nat_of_lt_succ v_lt

/-- Descent: every solution of `x² = 3 y² + 1` in natural numbers is `(u j, v j)`. -/
lemma pell_sol : ∀ (y x : ℕ), x ^ 2 = 3 * y ^ 2 + 1 → ∃ j, x = u j ∧ y = v j := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro x h
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · refine ⟨0, ?_, rfl⟩
      have h1 : x ^ 2 = 1 := by simpa using h
      rcases Nat.pow_eq_one.mp h1 with h2 | h2
      · exact h2
      · omega
    · have h1 : x ≤ 2 * y := by
        by_contra hc
        rw [not_le] at hc
        nlinarith
      have h2 : 3 * y ≤ 2 * x := by
        by_contra hc
        rw [not_le] at hc
        nlinarith
      have h3 : y < x := by
        by_contra hc
        rw [not_lt] at hc
        nlinarith
      obtain ⟨j, hj1, hj2⟩ := ih (2 * y - x) (by omega) (2 * x - 3 * y) (by
        zify [h1, h2]
        have h' : (x : ℤ) ^ 2 = 3 * (y : ℤ) ^ 2 + 1 := by exact_mod_cast h
        linear_combination h')
      refine ⟨j + 1, ?_, ?_⟩
      · rw [u_succ, ← hj1, ← hj2]
        omega
      · rw [v_succ, ← hj1, ← hj2]
        omega

lemma u_two_mul (j : ℕ) : u (2 * j) = 6 * v j ^ 2 + 1 ∧ v (2 * j) = 2 * (u j * v j) := by
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have e : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
    have hp := pell j
    have a1 : u (2 * j + 1) = 2 * u (2 * j) + 3 * v (2 * j) := u_succ _
    have b1 : v (2 * j + 1) = u (2 * j) + 2 * v (2 * j) := v_succ _
    have a2 : u (2 * j + 1 + 1) = 2 * u (2 * j + 1) + 3 * v (2 * j + 1) := u_succ _
    have b2 : v (2 * j + 1 + 1) = u (2 * j + 1) + 2 * v (2 * j + 1) := v_succ _
    have a3 : u (j + 1) = 2 * u j + 3 * v j := u_succ _
    have b3 : v (j + 1) = u j + 2 * v j := v_succ _
    rw [e, a2, b2, a1, b1, ih1, ih2, a3, b3]
    constructor <;> nlinarith [hp]

lemma u_double (j : ℕ) : u (2 * j) = 6 * v j ^ 2 + 1 := (u_two_mul j).1
lemma v_double (j : ℕ) : v (2 * j) = 2 * (u j * v j) := (u_two_mul j).2

lemma u_odd_idx (j : ℕ) : u (2 * j + 1) + 1 = 3 * (u j + v j) ^ 2 := by
  have hp := pell j
  rw [u_succ, u_double, v_double]
  nlinarith [hp]

lemma v_odd_idx (j : ℕ) : v (2 * j + 1) = 6 * v j ^ 2 + 1 + 4 * (u j * v j) := by
  rw [v_succ, u_double, v_double]
  ring

/-- `u j * v j` is even. -/
lemma uv_even (j : ℕ) : ∃ w, u j * v j = 2 * w := by
  have hp := pell j
  rcases Nat.even_or_odd' (u j) with ⟨a, ha | ha⟩
  · exact ⟨a * v j, by rw [ha]; ring⟩
  · rcases Nat.even_or_odd' (v j) with ⟨b, hb | hb⟩
    · exact ⟨u j * b, by rw [hb]; ring⟩
    · exfalso
      rw [ha, hb] at hp
      ring_nf at hp
      omega

/-! ### `Nat.nth` of a predicate whose solutions are enumerated increasingly -/

lemma nth_eq_of_range {p : ℕ → Prop} {f : ℕ → ℕ} (hf : StrictMono f)
    (hp : ∀ k, p k ↔ ∃ j, f j = k) : Nat.nth p = f := by
  have hrange : Set.range f = {k | p k} := by
    ext k
    simp only [Set.mem_range, Set.mem_ofPred_eq, hp]
  have hinf : ({k | p k} : Set ℕ).Infinite := by
    rw [← hrange]
    exact Set.infinite_range_of_injective hf.injective
  exact ((Nat.nth_strictMono hinf).range_inj hf).mp
    ((Nat.range_nth_of_infinite hinf).trans hrange.symm)

/-! ### A007654 -/

lemma isA007654_iff (k : ℕ) : IsA007654 k ↔ ∃ j, 3 * v j ^ 2 = k := by
  constructor
  · rintro ⟨hdiv, m, hm⟩
    obtain ⟨q, hq⟩ := hdiv
    rw [hq, Nat.mul_div_cancel_left _ (by norm_num : 0 < 12)] at hm
    have h1 : (2 * k + 1) ^ 2 = 3 * (4 * m) ^ 2 + 1 := by nlinarith
    obtain ⟨i, hi1, hi2⟩ := pell_sol (4 * m) (2 * k + 1) h1
    rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · refine ⟨j, ?_⟩
      rw [u_double] at hi1
      omega
    · exfalso
      rw [u_succ, u_double, v_double] at hi1
      omega
  · rintro ⟨j, rfl⟩
    have hp := pell j
    obtain ⟨w, hw⟩ := uv_even j
    have h1 : 3 * v j ^ 2 * (3 * v j ^ 2 + 1) = 12 * (w * w) := by
      rw [← hp]
      have : 3 * v j ^ 2 * u j ^ 2 = 3 * (u j * v j) ^ 2 := by ring
      rw [this, hw]
      ring
    refine ⟨⟨w * w, h1⟩, w, ?_⟩
    rw [h1, Nat.mul_div_cancel_left _ (by norm_num : 0 < 12)]

lemma f1_strictMono : StrictMono (fun j => 3 * v j ^ 2) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have := v_lt j
  have h2 : v j ^ 2 < v (j + 1) ^ 2 := Nat.pow_lt_pow_left this (by norm_num)
  show 3 * v j ^ 2 < 3 * v (j + 1) ^ 2
  omega

lemma nth_A007654 (j : ℕ) : Nat.nth IsA007654 j = 3 * v j ^ 2 :=
  congrFun (nth_eq_of_range f1_strictMono isA007654_iff) j

/-! ### A046184 -/

lemma isA046184_iff (m : ℕ) : IsA046184 m ↔ ∃ j, (u j + v j) ^ 2 = m := by
  constructor
  · rintro ⟨hm1, y, hy⟩
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    have e : 3 * (t + 1) - 2 = 3 * t + 1 := by omega
    rw [e] at hy
    have h1 : (3 * t + 2) ^ 2 = 3 * y ^ 2 + 1 := by nlinarith
    obtain ⟨i, hi1, hi2⟩ := pell_sol y (3 * t + 2) h1
    rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · exfalso
      rw [u_double] at hi1
      omega
    · refine ⟨j, ?_⟩
      have := u_odd_idx j
      omega
  · rintro ⟨j, rfl⟩
    have h0 := u_pos j
    have hU := u_odd_idx j
    have hp := pell (2 * j + 1)
    constructor
    · have : 1 ≤ u j + v j := by omega
      exact Nat.one_le_pow _ _ this
    · refine ⟨v (2 * j + 1), ?_⟩
      obtain ⟨U', hU'⟩ : ∃ U', u (2 * j + 1) = U' + 1 := ⟨u (2 * j + 1) - 1, by
        have := u_pos (2 * j + 1); omega⟩
      have e : 3 * (u j + v j) ^ 2 - 2 = U' := by omega
      rw [e]
      rw [hU'] at hp hU
      nlinarith

lemma f2_strictMono : StrictMono (fun j => (u j + v j) ^ 2) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h1 := u_lt j
  have h2 := v_lt j
  exact Nat.pow_lt_pow_left (by omega) (by norm_num)

lemma nth_A046184 (j : ℕ) : Nat.nth IsA046184 j = (u j + v j) ^ 2 :=
  congrFun (nth_eq_of_range f2_strictMono isA046184_iff) j

/-! ### A055793 -/

/-- `0` followed by the squares `u j ^ 2`. -/
def g : ℕ → ℕ
  | 0 => 0
  | j + 1 => u j ^ 2

lemma sqrt_three : ∀ x y : ℕ, x * x = 3 * (y * y) → x = 0 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y h
    by_contra hx
    have hx0 : 0 < x := Nat.pos_of_ne_zero hx
    have h3 : 3 ∣ x * x := ⟨y * y, h⟩
    have h3x : 3 ∣ x := by
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h' | h' <;> exact h'
    obtain ⟨a, rfl⟩ := h3x
    have hy : y * y = 3 * (a * a) := by nlinarith
    have h3y : 3 ∣ y := by
      have : 3 ∣ y * y := ⟨a * a, hy⟩
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp this with h' | h' <;> exact h'
    obtain ⟨b, rfl⟩ := h3y
    have hab : a * a = 3 * (b * b) := by nlinarith
    have := ih a (by omega) b hab
    omega

lemma isA055793_iff (k : ℕ) : IsA055793 k ↔ ∃ j, g j = k := by
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    have hmod : x * x % 3 ≠ 2 := by
      have := Nat.mod_lt x (by norm_num : 0 < 3)
      rw [Nat.mul_mod]
      interval_cases (x % 3) <;> simp
    have hcase : x * x = 3 * (y * y) ∨ x * x = 3 * (y * y) + 1 := by omega
    rcases hcase with h | h
    · have := sqrt_three x y h
      subst this
      exact ⟨0, rfl⟩
    · obtain ⟨j, hj1, -⟩ := pell_sol y x (by nlinarith)
      exact ⟨j + 1, by rw [hj1]; show u j ^ 2 = u j * u j; ring⟩
  · rintro ⟨j, rfl⟩
    cases j with
    | zero => exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
    | succ j =>
      have hp := pell j
      refine ⟨⟨u j, by show u j ^ 2 = u j * u j; ring⟩, ⟨v j, ?_⟩⟩
      show u j ^ 2 / 3 = v j * v j
      rw [hp]
      have : v j ^ 2 = v j * v j := by ring
      omega

lemma g_strictMono : StrictMono g := by
  apply strictMono_nat_of_lt_succ
  intro j
  cases j with
  | zero => show 0 < u 0 ^ 2; rw [u_zero]; norm_num
  | succ j => exact Nat.pow_lt_pow_left (u_lt j) (by norm_num)

lemma nth_A055793 (j : ℕ) : Nat.nth IsA055793 (j + 1) = u j ^ 2 :=
  congrFun (nth_eq_of_range g_strictMono isA055793_iff) (j + 1)

/-! ### A098301 -/

lemma cheb (n : ℕ) : (Polynomial.Chebyshev.T ℤ (n : ℤ)).eval 7 = (u (2 * n) : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [u_zero]
  | one =>
    have : u (2 * 1) = 7 := rfl
    simp [this]
  | more n ih1 ih2 =>
    have e2 : 2 * (n + 2) = 2 * n + 1 + 1 + 1 + 1 := by ring
    have e1 : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    have hT := Polynomial.Chebyshev.T_add_two ℤ (n : ℤ)
    have hc : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    have hc1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [hc1] at ih2
    rw [hc, hT, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, ih1, ih2]
    simp only [Polynomial.eval_ofNat, Polynomial.eval_X]
    have s1 : u (2 * n + 1) = 2 * u (2 * n) + 3 * v (2 * n) := u_succ _
    have t1 : v (2 * n + 1) = u (2 * n) + 2 * v (2 * n) := v_succ _
    have s2 : u (2 * n + 1 + 1) = 2 * u (2 * n + 1) + 3 * v (2 * n + 1) := u_succ _
    have t2 : v (2 * n + 1 + 1) = u (2 * n + 1) + 2 * v (2 * n + 1) := v_succ _
    have s3 : u (2 * n + 1 + 1 + 1) = 2 * u (2 * n + 1 + 1) + 3 * v (2 * n + 1 + 1) := u_succ _
    have t3 : v (2 * n + 1 + 1 + 1) = u (2 * n + 1 + 1) + 2 * v (2 * n + 1 + 1) := v_succ _
    have s4 : u (2 * n + 1 + 1 + 1 + 1) =
        2 * u (2 * n + 1 + 1 + 1) + 3 * v (2 * n + 1 + 1 + 1) := u_succ _
    rw [e2, e1, s4, s3, t3, s2, t2, s1, t1]
    push_cast
    ring

lemma A098301_eq (n : ℕ) : A098301 n = (v n : ℤ) ^ 2 := by
  unfold A098301
  rw [cheb, u_double]
  push_cast
  have : (6 * (v n : ℤ) ^ 2 + 1 - 1) = 6 * (v n : ℤ) ^ 2 := by ring
  rw [this, Int.mul_ediv_cancel_left _ (by norm_num : (6 : ℤ) ≠ 0)]

/-! ### A007655 -/

lemma four_A007655 (n : ℕ) : 4 * A007655 (n + 1) = 2 * (u n * v n) := by
  unfold A007655 A007654
  rw [Nat.add_sub_cancel, nth_A007654]
  have hp := pell n
  obtain ⟨w, hw⟩ := uv_even n
  have h1 : 3 * v n ^ 2 * (3 * v n ^ 2 + 1) = 12 * (w * w) := by
    rw [← hp]
    have : 3 * v n ^ 2 * u n ^ 2 = 3 * (u n * v n) ^ 2 := by ring
    rw [this, hw]
    ring
  rw [h1, Nat.mul_div_cancel_left _ (by norm_num : 0 < 12), Nat.sqrt_eq, hw]
  ring

end A007655Corrected

open OMA.S_oeis_a007655 A007655Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a007655.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h4 : (4 * (A007655 (m + 1 + 1) : ℤ)) = 2 * ((u (m + 1) : ℤ) * v (m + 1)) := by
    exact_mod_cast four_A007655 (m + 1)
  have ha : (A046184 (m + 1) : ℤ) = ((u m : ℤ) + v m) ^ 2 := by
    unfold A046184
    rw [Nat.add_sub_cancel, nth_A046184]
    push_cast
    ring
  have hb : (A046184 (m + 1 + 1) : ℤ) = ((u (m + 1) : ℤ) + v (m + 1)) ^ 2 := by
    unfold A046184
    rw [Nat.add_sub_cancel, nth_A046184]
    push_cast
    ring
  have hc : (A055793 (m + 1 + 2) : ℤ) = (u (m + 1) : ℤ) ^ 2 := by
    unfold A055793
    have : m + 1 + 2 - 1 = m + 1 + 1 := by omega
    rw [this, nth_A055793]
    push_cast
    ring
  have hd : A098301 (m + 1) = (v (m + 1) : ℤ) ^ 2 := A098301_eq _
  have he : A098301 (2 * (m + 1)) = (2 * ((u (m + 1) : ℤ) * v (m + 1))) ^ 2 := by
    rw [A098301_eq, v_double]
    push_cast
    ring
  rw [h4, ha, hb, hc, hd, he]
  refine ⟨?_, ?_, rfl⟩
  · rw [u_succ, v_succ]
    push_cast
    ring
  · ring

