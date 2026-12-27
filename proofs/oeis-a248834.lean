import OMAStatements.S_oeis_a248834

import Mathlib

/-!
# A248834: the curvatures of the chain of touching circles have numerators a(n) and denominators 3^(n-1)

The second-order recurrence for the curvatures and the fact that the numerators are prime to 3 are from a
comment by joce in issue 98269 (derived there with hyperbolic functions); the proof here is algebraic.
Tangency to the containing circle gives x² = 2/75 − 2R/5. For two touching circles of the family with
curvatures k, k' this yields H(k, k') = k² + k'² − (14/3) k k' + 20 (k + k') + 100 = 0. From k_0 = 15, H(15, k) =
(k − 25)², so k_1 = 25. Subtracting H(k_n, k_(n+1)) and H(k_(n+1), k_(n+2)) gives (k_n − k_(n+2)) (k_n + k_(n+2) −
(14/3) k_(n+1) + 20) = 0; the first factor is excluded by the condition that circle n + 2 is not circle n
(the remaining case x_(n+2) = −x_n forces the same relation). Hence k_(n+2) = (14/3) k_(n+1) − k_n − 20. The
integers a satisfy a(m+3) = 14 a(m+2) − 9 a(m+1) − 20·3^(m+2) and 3 does not divide a(m+1); so k_(m+1) =
a(m+1)/3^m in lowest terms.
-/

namespace OeisA248834Corrected
open OMA.S_oeis_a248834

theorem p472_xsq (x u : ℝ) (h : x ^ 2 + (u + 1 / 30) ^ 2 = (1 / 6 - u) ^ 2) : x ^ 2 = 2 / 75 - 2 * u / 5 := by
  linear_combination h

theorem p472_H (x y u v : ℝ) (hu : 0 < u) (hv : 0 < v) (hx : x ^ 2 = 2 / 75 - 2 * u / 5)
    (hy : y ^ 2 = 2 / 75 - 2 * v / 5) (ht : (y - x) ^ 2 + (v - u) ^ 2 = (v + u) ^ 2) :
    (1 / u) ^ 2 + (1 / v) ^ 2 - 14 / 3 * (1 / u) * (1 / v) + 20 * (1 / u + 1 / v) + 100 = 0 := by
  have h2 : 2 * x * y = x ^ 2 + y ^ 2 - 4 * u * v := by linear_combination -ht
  have h3 : (x ^ 2 + y ^ 2 - 4 * u * v) ^ 2 = 4 * x ^ 2 * y ^ 2 := by
    linear_combination (-(2 * x * y + (x ^ 2 + y ^ 2 - 4 * u * v))) * h2
  rw [hx, hy] at h3
  have hE : 225 / 4 * (u + v) ^ 2 - 375 * u * v + 1125 * u * v * (u + v) + 5625 * u ^ 2 * v ^ 2 = 0 := by
    linear_combination (75 / 4) ^ 2 * h3
  have hu0 : u ≠ 0 := ne_of_gt hu
  have hv0 : v ≠ 0 := ne_of_gt hv
  have hG : (1 / u) ^ 2 + (1 / v) ^ 2 - 14 / 3 * (1 / u) * (1 / v) + 20 * (1 / u + 1 / v) + 100
      = (225 / 4 * (u + v) ^ 2 - 375 * u * v + 1125 * u * v * (u + v) + 5625 * u ^ 2 * v ^ 2) * (4 / 225) / (u ^ 2 * v ^ 2) := by
    field_simp
    ring
  rw [hG, hE, zero_mul, zero_div]

theorem p472_step (x0 x1 x2 u0 u1 u2 : ℝ) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2)
    (hx0 : x0 ^ 2 = 2 / 75 - 2 * u0 / 5) (hx1 : x1 ^ 2 = 2 / 75 - 2 * u1 / 5) (hx2 : x2 ^ 2 = 2 / 75 - 2 * u2 / 5)
    (ht01 : (x1 - x0) ^ 2 + (u1 - u0) ^ 2 = (u1 + u0) ^ 2) (ht12 : (x2 - x1) ^ 2 + (u2 - u1) ^ 2 = (u2 + u1) ^ 2)
    (hne : (x2, u2) ≠ (x0, u0)) : 1 / u2 = 14 / 3 * (1 / u1) - 1 / u0 - 20 := by
  have H01 := p472_H x0 x1 u0 u1 hu0 hu1 hx0 hx1 ht01
  have H12 := p472_H x1 x2 u1 u2 hu1 hu2 hx1 hx2 ht12
  by_cases hk : u2 = u0
  · have hxx : (x2 - x0) * (x2 + x0) = 0 := by
      rw [hk] at hx2
      linear_combination hx2 - hx0
    have hxne : x2 - x0 ≠ 0 := by
      intro h
      apply hne
      rw [Prod.mk.injEq]
      exact ⟨by linarith, hk⟩
    have hx20 : x2 + x0 = 0 := by
      rcases mul_eq_zero.mp hxx with h | h
      · exact absurd h hxne
      · exact h
    have hx2e : x2 = -x0 := by linarith
    rw [hx2e, hk] at ht12
    have hx00 : x0 ≠ 0 := by
      intro h
      apply hxne
      rw [hx2e, h]
      norm_num
    have hp : x0 * x1 = 0 := by linear_combination (1 / 4 : ℝ) * (ht12 - ht01)
    have hx10 : x1 = 0 := by
      rcases mul_eq_zero.mp hp with h | h
      · exact absurd h hx00
      · exact h
    have hu1e : u1 = 1 / 15 := by
      rw [hx10] at hx1
      linarith
    have hk1 : 1 / u1 = 15 := by
      rw [hu1e]
      norm_num
    rw [hk1] at H01
    have hsq : (1 / u0 - 25) ^ 2 = 0 := by linear_combination H01
    have h25 : 1 / u0 - 25 = 0 := by
      rcases mul_eq_zero.mp (by rw [← hsq]; ring : (1 / u0 - 25) * (1 / u0 - 25) = 0) with h | h
      · exact h
      · exact h
    rw [hk1, hk]
    linarith
  · have hd : (1 / u0 - 1 / u2) * (1 / u0 + 1 / u2 - 14 / 3 * (1 / u1) + 20) = 0 := by linear_combination H01 - H12
    rcases mul_eq_zero.mp hd with h | h
    · exfalso
      apply hk
      have h' : 1 / u2 = 1 / u0 := by linarith
      rw [← one_div_one_div u2, h', one_div_one_div]
    · linarith

theorem p472_krec (x R : ℕ → ℝ) (hpos : ∀ n, 0 < R n) (h0 : R 0 = 1 / 15)
    (hin : ∀ n, x n ^ 2 + (R n + 1 / 30) ^ 2 = (1 / 6 - R n) ^ 2)
    (htan : ∀ n, (x (n + 1) - x n) ^ 2 + (R (n + 1) - R n) ^ 2 = (R (n + 1) + R n) ^ 2)
    (hne : ∀ n, (x (n + 2), R (n + 2)) ≠ (x n, R n)) :
    1 / R 0 = 15 ∧ 1 / R 1 = 25 ∧ ∀ n, 1 / R (n + 2) = 14 / 3 * (1 / R (n + 1)) - 1 / R n - 20 := by
  have hx : ∀ n, x n ^ 2 = 2 / 75 - 2 * R n / 5 := fun n => p472_xsq (x n) (R n) (hin n)
  have hk0 : 1 / R 0 = 15 := by
    rw [h0]
    norm_num
  refine ⟨hk0, ?_, ?_⟩
  · have H := p472_H (x 0) (x 1) (R 0) (R 1) (hpos 0) (hpos 1) (hx 0) (hx 1) (htan 0)
    rw [hk0] at H
    have hsq : (1 / R 1 - 25) * (1 / R 1 - 25) = 0 := by linear_combination H
    rcases mul_eq_zero.mp hsq with h | h
    · linarith
    · linarith
  · intro n
    exact p472_step (x n) (x (n + 1)) (x (n + 2)) (R n) (R (n + 1)) (R (n + 2)) (hpos n) (hpos (n + 1)) (hpos (n + 2))
      (hx n) (hx (n + 1)) (hx (n + 2)) (htan n) (htan (n + 1)) (hne n)

theorem p472_adef (m : ℕ) : a (m + 4) = 17 * a (m + 3) - 51 * a (m + 2) + 27 * a (m + 1) := by
  simp only [a]

theorem p472_arec (m : ℕ) : a (m + 3) = 14 * a (m + 2) - 9 * a (m + 1) - 20 * 3 ^ (m + 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h := p472_adef m
    have e : (3 : ℤ) ^ (m + 1 + 2) = 3 * 3 ^ (m + 2) := by ring
    show a (m + 4) = 14 * a (m + 3) - 9 * a (m + 2) - 20 * 3 ^ (m + 1 + 2)
    rw [e]
    linarith

theorem p472_amod3 (m : ℕ) : a (m + 3) % 3 ≠ 0 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h := p472_adef m
    show a (m + 4) % 3 ≠ 0
    omega

theorem p472_amod (m : ℕ) : ¬ (3 : ℤ) ∣ a (m + 1) := by
  have h1 : a 1 = 25 := by decide
  have h2 : a 2 = 245 := by decide
  rcases m with _ | _ | m
  · show ¬ (3 : ℤ) ∣ a 1
    omega
  · show ¬ (3 : ℤ) ∣ a 2
    omega
  · have h := p472_amod3 m
    show ¬ (3 : ℤ) ∣ a (m + 3)
    omega

theorem p472_kval (k : ℕ → ℝ) (h0 : k 0 = 15) (h1 : k 1 = 25)
    (hrec : ∀ n, k (n + 2) = 14 / 3 * k (n + 1) - k n - 20) (m : ℕ) :
    k (m + 1) = (a (m + 1) : ℝ) / 3 ^ m ∧ k (m + 2) = (a (m + 2) : ℝ) / 3 ^ (m + 1) := by
  induction m with
  | zero =>
    have e1 : a 1 = 25 := by decide
    have e2 : a 2 = 245 := by decide
    refine ⟨?_, ?_⟩
    · show k 1 = (a 1 : ℝ) / 3 ^ 0
      rw [h1, e1]
      norm_num
    · show k 2 = (a 2 : ℝ) / 3 ^ 1
      rw [hrec 0, h1, h0, e2]
      norm_num
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have hA : (a (m + 3) : ℝ) = 14 * (a (m + 2) : ℝ) - 9 * (a (m + 1) : ℝ) - 20 * 3 ^ (m + 2) := by
      rw [p472_arec m]
      push_cast
      ring
    have h3 : (3 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    show k (m + 3) = (a (m + 3) : ℝ) / 3 ^ (m + 2)
    rw [hrec (m + 1), ih.1, ih.2, hA]
    field_simp
    ring

theorem p472_rat (m : ℕ) (A : ℤ) (hA : ¬ (3 : ℤ) ∣ A) :
    ((A : ℚ) / (((3 : ℤ) ^ m : ℤ) : ℚ)).num = A ∧ ((A : ℚ) / (((3 : ℤ) ^ m : ℤ) : ℚ)).den = 3 ^ m := by
  have hpos : (0 : ℤ) < (3 : ℤ) ^ m := pow_pos (by norm_num) m
  have hnd : ¬ (3 : ℕ) ∣ A.natAbs := by
    intro h
    apply hA
    exact Int.natCast_dvd.mpr h
  have hc3 : Nat.Coprime A.natAbs 3 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnd).symm
  have hc : Nat.Coprime A.natAbs ((3 : ℤ) ^ m).natAbs := by
    rw [Int.natAbs_pow]
    exact Nat.Coprime.pow_right m hc3
  refine ⟨Rat.num_div_eq_of_coprime hpos hc, ?_⟩
  have hd := Rat.den_div_eq_of_coprime hpos hc
  have hd' : ((((A : ℚ) / (((3 : ℤ) ^ m : ℤ) : ℚ)).den : ℕ) : ℤ) = ((3 ^ m : ℕ) : ℤ) := by
    rw [hd]
    push_cast
    ring
  exact Int.natCast_inj.mp hd'

end OeisA248834Corrected

open OMA.S_oeis_a248834 OeisA248834Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a248834.main := by
  refine ⟨p472_adef, ?_⟩
  intro x R hpos h0 hin htan hne n
  obtain ⟨hk0, hk1, hrec⟩ := p472_krec x R hpos h0 hin htan hne
  rcases n with _ | m
  · refine ⟨((15 : ℤ) : ℚ), ?_, ?_, ?_⟩
    · rw [hk0]
      norm_num
    · rw [Rat.num_intCast]
      decide
    · intro h
      exact absurd h (by norm_num)
  · have hv := (p472_kval (fun j => 1 / R j) hk0 hk1 hrec m).1
    have hr := p472_rat m (a (m + 1)) (p472_amod m)
    refine ⟨(a (m + 1) : ℚ) / (((3 : ℤ) ^ m : ℤ) : ℚ), ?_, hr.1, ?_⟩
    · have hv' : 1 / R (m + 1) = (a (m + 1) : ℝ) / 3 ^ m := hv
      rw [hv']
      push_cast
      ring
    · intro _
      rw [Nat.add_sub_cancel]
      exact hr.2
