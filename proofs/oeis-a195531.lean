import OMAStatements.S_oeis_a195531

import Mathlib

/-!
# OEIS A195531 with the entry's construction: Barker's recurrence and generating function

Let (x_k, y_k) be (2, 1) iterated by (x, y) ↦ (2x + 3y, x + 2y).
1. By induction the convergents are conv(2k) = ((y, 2y − x), (x + y, x − y)) and
   conv(2k+1) = ((x + y, x − y), (x + 2y, y)).
2. By induction x and y are coprime and x + y is odd.
3. Hence gcd((x+y)² − (x−y)², 2(x+y)(x−y)) = gcd(4xy, 2(x² − y²)) = 2 and gcd((x+2y)² − y², 2(x+2y)y) = 1.
4. So b(2k) = x² + y² and b(2k+1) = x² + 4xy + 5y².
5. The recurrence b(m+3) = 3b(m+2) + 3b(m+1) − b(m) is a polynomial identity in (x, y) in each parity.
6. The generating-function identity follows coefficientwise: 0, 5, 2, −1, then the recurrence.
-/

namespace OeisA195531Corrected
open OMA.S_oeis_a195531 PowerSeries

/-- The pairs (x_k, y_k): (2, 1) iterated by (x, y) ↦ (2x + 3y, x + 2y). -/
def pyP : ℕ → ℤ × ℤ
  | 0 => (2, 1)
  | k+1 => (2 * (pyP k).1 + 3 * (pyP k).2, (pyP k).1 + 2 * (pyP k).2)

def pyx (k : ℕ) : ℤ := (pyP k).1
def pyy (k : ℕ) : ℤ := (pyP k).2

lemma pyx_zero : pyx 0 = 2 := rfl
lemma pyy_zero : pyy 0 = 1 := rfl
lemma pyx_succ (k : ℕ) : pyx (k+1) = 2 * pyx k + 3 * pyy k := rfl
lemma pyy_succ (k : ℕ) : pyy (k+1) = pyx k + 2 * pyy k := rfl

lemma py_conv_zero : conv 0 = ((1, 0), (3, 1)) := rfl

lemma py_conv_succ (n : ℕ) : conv (n+1) =
    ((conv n).2, ((if n % 2 = 0 then (1:ℤ) else 2) * (conv n).2.1 + (conv n).1.1,
      (if n % 2 = 0 then (1:ℤ) else 2) * (conv n).2.2 + (conv n).1.2)) := rfl

lemma py_conv_step_even (n : ℕ) (h : n % 2 = 0) : conv (n+1) =
    ((conv n).2, ((conv n).2.1 + (conv n).1.1, (conv n).2.2 + (conv n).1.2)) := by
  rw [py_conv_succ, if_pos h, one_mul, one_mul]

lemma py_conv_step_odd (n : ℕ) (h : n % 2 = 1) : conv (n+1) =
    ((conv n).2, (2 * (conv n).2.1 + (conv n).1.1, 2 * (conv n).2.2 + (conv n).1.2)) := by
  rw [py_conv_succ, if_neg (by omega)]

/-- Step 1: the convergents in terms of (x_k, y_k). -/
lemma py_conv (k : ℕ) :
    conv (2*k) = ((pyy k, 2 * pyy k - pyx k), (pyx k + pyy k, pyx k - pyy k)) ∧
    conv (2*k+1) = ((pyx k + pyy k, pyx k - pyy k), (pyx k + 2 * pyy k, pyy k)) := by
  induction k with
  | zero =>
    have h0 : conv (2*0) = ((pyy 0, 2 * pyy 0 - pyx 0), (pyx 0 + pyy 0, pyx 0 - pyy 0)) := by
      rw [pyx_zero, pyy_zero]
      exact py_conv_zero
    refine ⟨h0, ?_⟩
    rw [py_conv_step_even _ (by omega), h0]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show pyx 0 + pyy 0 + pyy 0 = pyx 0 + 2 * pyy 0
      ring
    · show pyx 0 - pyy 0 + (2 * pyy 0 - pyx 0) = pyy 0
      ring
  | succ k ih =>
    obtain ⟨_, h1⟩ := ih
    have h2 : conv (2*(k+1)) =
        ((pyy (k+1), 2 * pyy (k+1) - pyx (k+1)), (pyx (k+1) + pyy (k+1), pyx (k+1) - pyy (k+1))) := by
      have e : 2*(k+1) = (2*k+1)+1 := by ring
      rw [e, py_conv_step_odd _ (by omega), h1, pyx_succ, pyy_succ]
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · show pyx k + 2 * pyy k = pyx k + 2 * pyy k
        rfl
      · show pyy k = 2 * (pyx k + 2 * pyy k) - (2 * pyx k + 3 * pyy k)
        ring
      · show 2 * (pyx k + 2 * pyy k) + (pyx k + pyy k) = 2 * pyx k + 3 * pyy k + (pyx k + 2 * pyy k)
        ring
      · show 2 * pyy k + (pyx k - pyy k) = 2 * pyx k + 3 * pyy k - (pyx k + 2 * pyy k)
        ring
    refine ⟨h2, ?_⟩
    rw [py_conv_step_even _ (by omega), h2]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show pyx (k+1) + pyy (k+1) + pyy (k+1) = pyx (k+1) + 2 * pyy (k+1)
      ring
    · show pyx (k+1) - pyy (k+1) + (2 * pyy (k+1) - pyx (k+1)) = pyy (k+1)
      ring

/-- Step 2a: x_k and y_k are coprime. -/
lemma py_cop (k : ℕ) : IsCoprime (pyx k) (pyy k) := by
  induction k with
  | zero =>
    rw [pyx_zero, pyy_zero]
    exact ⟨1, -1, by norm_num⟩
  | succ k ih =>
    obtain ⟨u, v, h⟩ := ih
    rw [pyx_succ, pyy_succ]
    exact ⟨2*u - v, -3*u + 2*v, by linear_combination h⟩

/-- Step 2b: x_k + y_k is odd. -/
lemma py_par (k : ℕ) : (pyx k + pyy k) % 2 = 1 := by
  induction k with
  | zero =>
    rw [pyx_zero, pyy_zero]
    rfl
  | succ k ih =>
    rw [pyx_succ, pyy_succ]
    omega

lemma py_odd_cop (n : ℤ) (h : n % 2 = 1) : IsCoprime (2:ℤ) n :=
  ⟨-(n/2), 1, by omega⟩

lemma py_cop_sq_left (x y : ℤ) (h : IsCoprime x y) : IsCoprime x (x^2 - y^2) := by
  obtain ⟨u, v, h⟩ := h
  exact ⟨u^2*x + 2*u*v*y + v^2*x, -v^2, by linear_combination (u*x + v*y + 1) * h⟩

lemma py_cop_sq_right (x y : ℤ) (h : IsCoprime x y) : IsCoprime y (x^2 - y^2) := by
  obtain ⟨u, v, h⟩ := h
  exact ⟨2*u*v*x + v^2*y + u^2*y, u^2, by linear_combination (u*x + v*y + 1) * h⟩

/-- Step 3a: the gcd of the Euclid legs of the convergent (x + y)/(x - y) is 2. -/
lemma py_gcd_even (x y : ℤ) (h : IsCoprime x y) (hp : (x + y) % 2 = 1) :
    Int.gcd ((x + y)^2 - (x - y)^2) (2 * (x + y) * (x - y)) = 2 := by
  have hodd : (x^2 - y^2) % 2 = 1 := by
    have e : x^2 - y^2 = (x + y) * (x - y) := by ring
    have hm : (x - y) % 2 = 1 := by omega
    rw [e, Int.mul_emod, hp, hm]
    rfl
  have hc : IsCoprime (2 * x * y) (x^2 - y^2) :=
    IsCoprime.mul_left (IsCoprime.mul_left (py_odd_cop _ hodd) (py_cop_sq_left x y h))
      (py_cop_sq_right x y h)
  have e1 : (x + y)^2 - (x - y)^2 = 2 * (2 * x * y) := by ring
  have e2 : 2 * (x + y) * (x - y) = 2 * (x^2 - y^2) := by ring
  rw [e1, e2, Int.gcd_mul_left, Int.isCoprime_iff_gcd_eq_one.mp hc]
  rfl

/-- Step 3b: the gcd of the Euclid legs of the convergent (x + 2y)/y is 1. -/
lemma py_gcd_odd (x y : ℤ) (h : IsCoprime x y) (hp : (x + y) % 2 = 1) :
    Int.gcd ((x + 2 * y)^2 - y^2) (2 * (x + 2 * y) * y) = 1 := by
  obtain ⟨u, v, huv⟩ := h
  have c1 : IsCoprime (x + y) (2:ℤ) := (py_odd_cop _ hp).symm
  have c2 : IsCoprime (x + y) (x + 2 * y) := ⟨2*u - v, -u + v, by linear_combination huv⟩
  have c3 : IsCoprime (x + y) y := ⟨u, v - u, by linear_combination huv⟩
  have c4 : IsCoprime (x + 3 * y) (2:ℤ) := (py_odd_cop _ (by omega)).symm
  have c5 : IsCoprime (x + 3 * y) (x + 2 * y) := ⟨-2*u + v, 3*u - v, by linear_combination huv⟩
  have c6 : IsCoprime (x + 3 * y) y := ⟨u, v - 3*u, by linear_combination huv⟩
  have hc : IsCoprime ((x + y) * (x + 3 * y)) (2 * (x + 2 * y) * y) :=
    IsCoprime.mul_left (IsCoprime.mul_right (IsCoprime.mul_right c1 c2) c3)
      (IsCoprime.mul_right (IsCoprime.mul_right c4 c5) c6)
  have e1 : (x + 2 * y)^2 - y^2 = (x + y) * (x + 3 * y) := by ring
  rw [e1]
  exact Int.isCoprime_iff_gcd_eq_one.mp hc

/-- Step 4a: b(2k) = x² + y². -/
lemma py_bE (k : ℕ) : b (2*k) = pyx k ^ 2 + pyy k ^ 2 := by
  have h : b (2*k) = ((pyx k + pyy k)^2 + (pyx k - pyy k)^2) /
      ((Int.gcd ((pyx k + pyy k)^2 - (pyx k - pyy k)^2)
        (2 * (pyx k + pyy k) * (pyx k - pyy k)) : ℕ) : ℤ) := by
    rw [b, hyp, (py_conv k).1]
  have e : (pyx k + pyy k)^2 + (pyx k - pyy k)^2 = 2 * (pyx k ^ 2 + pyy k ^ 2) := by ring
  rw [h, py_gcd_even _ _ (py_cop k) (py_par k), e]
  exact Int.mul_ediv_cancel_left _ (by norm_num)

/-- Step 4b: b(2k+1) = x² + 4xy + 5y². -/
lemma py_bO (k : ℕ) : b (2*k+1) = pyx k ^ 2 + 4 * pyx k * pyy k + 5 * pyy k ^ 2 := by
  have h : b (2*k+1) = ((pyx k + 2 * pyy k)^2 + (pyy k)^2) /
      ((Int.gcd ((pyx k + 2 * pyy k)^2 - (pyy k)^2)
        (2 * (pyx k + 2 * pyy k) * pyy k) : ℕ) : ℤ) := by
    rw [b, hyp, (py_conv k).2]
  rw [h, py_gcd_odd _ _ (py_cop k) (py_par k), Nat.cast_one, Int.ediv_one]
  ring

/-- Step 5: the recurrence for b. -/
lemma py_rec (n : ℕ) : b (n+3) = 3 * b (n+2) + 3 * b (n+1) - b n := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have e3 : 2*k+3 = 2*(k+1)+1 := by ring
    have e2 : 2*k+2 = 2*(k+1) := by ring
    rw [e3, e2, py_bO (k+1), py_bE (k+1), py_bO k, py_bE k, pyx_succ k, pyy_succ k]
    ring
  · have e3 : 2*k+1+3 = 2*(k+1+1) := by ring
    have e2 : 2*k+1+2 = 2*(k+1)+1 := by ring
    have e1 : 2*k+1+1 = 2*(k+1) := by ring
    rw [e3, e2, e1, py_bE (k+1+1), py_bO (k+1), py_bE (k+1), py_bO k,
      pyx_succ (k+1), pyy_succ (k+1), pyx_succ k, pyy_succ k]
    ring

lemma py_a_zero : a 0 = 0 := by
  rw [a, if_pos rfl]

lemma py_a_succ (n : ℕ) : a (n+1) = b n := by
  rw [a, if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]

lemma py_a_one : a 1 = 5 := by
  have h := py_bE 0
  rw [pyx_zero, pyy_zero] at h
  have h1 : a 1 = b 0 := py_a_succ 0
  rw [h1]
  exact h

lemma py_a_two : a 2 = 17 := by
  have h := py_bO 0
  rw [pyx_zero, pyy_zero] at h
  have h1 : a 2 = b 1 := py_a_succ 1
  rw [h1]
  exact h

lemma py_a_three : a 3 = 65 := by
  have h := py_bE 1
  have hx : pyx 1 = 7 := rfl
  have hy : pyy 1 = 4 := rfl
  rw [hx, hy] at h
  have h1 : a 3 = b 2 := py_a_succ 2
  rw [h1]
  exact h

lemma py_a_rec (n : ℕ) : a (n+4) = 3 * a (n+3) + 3 * a (n+2) - a (n+1) := by
  have h4 : a (n+4) = b (n+3) := py_a_succ (n+3)
  have h3 : a (n+3) = b (n+2) := py_a_succ (n+2)
  have h2 : a (n+2) = b (n+1) := py_a_succ (n+1)
  rw [h4, h3, h2, py_a_succ n]
  exact py_rec n

end OeisA195531Corrected

open OMA.S_oeis_a195531 OeisA195531Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a195531.main := by
  refine ⟨py_a_rec, ?_⟩
  have hC : ∀ c : ℕ, [c.AtLeastTwo] →
      (OfNat.ofNat c : PowerSeries ℤ) = PowerSeries.C (OfNat.ofNat c) :=
    fun c _ => (map_ofNat PowerSeries.C c).symm
  have h1 : ((1-3*X-3*X^2+X^3) : PowerSeries ℤ) =
      1 - PowerSeries.C 3 * PowerSeries.X ^ 1 - PowerSeries.C 3 * PowerSeries.X ^ 2
        + PowerSeries.X ^ 3 := by
    rw [← hC 3]
    ring
  have h2 : (X*(5+2*X-X^2) : PowerSeries ℤ) =
      PowerSeries.C 5 * PowerSeries.X ^ 1 + PowerSeries.C 2 * PowerSeries.X ^ 2
        - PowerSeries.X ^ 3 := by
    rw [← hC 5, ← hC 2]
    ring
  rw [h1, h2, mul_comm]
  simp only [mul_add, mul_sub, mul_one,
    mul_left_comm (PowerSeries.mk a) (PowerSeries.C (3 : ℤ))]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_C, PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> simp [py_a_zero, py_a_one, py_a_two, py_a_three]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have hr := py_a_rec m
    have e1 : m + 4 - 1 = m + 3 := by omega
    have e2 : m + 4 - 2 = m + 2 := by omega
    have e3 : m + 4 - 3 = m + 1 := by omega
    simp only [e1, e2, e3]
    simp only [if_pos (show 1 ≤ m + 4 by omega), if_pos (show 2 ≤ m + 4 by omega),
      if_pos (show 3 ≤ m + 4 by omega), if_neg (show ¬ m + 3 = 0 by omega),
      if_neg (show ¬ m + 2 = 0 by omega), if_neg (show ¬ m + 4 = 3 by omega)]
    linarith
