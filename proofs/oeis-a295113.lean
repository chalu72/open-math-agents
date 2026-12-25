import OMAStatements.S_oeis_a295113

import Mathlib

/-!
# A295113: integrality and the congruence modulo p

W_n := A295112(n) = Σ_k C(n,2k)·c_k with the integers c_0 = −1, c_{k+1} = 2·Catalan(k).
1. Recurrence (m+3)·W_{m+3} = (3m+7)·W_{m+2} − (5−m)·W_{m+1} − 3(m+1)·W_m, by a telescoping certificate,
   termwise in k.
2. Closed form 2·Σ_{k<m+2} (8k+9)·W_k² = (m+2)·Q_m with an explicit quadratic form Q_m in
   W_{m+2}, W_{m+1}, W_m; induction with step 1. All W_n are odd, so Q_m is even and a(m+2) = Q_m/2 is an
   integer; a(1) = 9.
3. Residues at an odd prime p, m = (p−1)/2, ε = (−1)^m, η = (−3)^m: W_p ≡ −1, W_{p−1} ≡ 3η − 4ε,
   W_{p−2} ≡ 7η − 8ε (mod p), from C(p−1,j) ≡ (−1)^j, C(p−2,j) ≡ (−1)^j·(j+1), C(2k,k) ≡ (−4)^k·C(m,k) and the
   binomial theorem.
4. Hence 2·a(p) = Q_p ≡ 48 + 20ε − 18η − 36εη; ε and η are the Jacobi symbols (−1|p) and (p|3) by Euler's
   criterion and quadratic reciprocity, and (3|p) = ε·η.
-/

namespace OeisA295113Corrected
open OMA.S_oeis_a295113

/-- The integers `c k = C(2k,k)/(2k-1)`: `c 0 = -1`, `c (k+1) = 2 * catalan k`. -/
def p352_c : ℕ → ℤ
  | 0 => -1
  | (k + 1) => 2 * (catalan k : ℤ)

theorem p352_c_mul (k : ℕ) : (2 * (k : ℤ) - 1) * p352_c k = ((2 * k).choose k : ℤ) := by
  cases k with
  | zero =>
    rw [show p352_c 0 = -1 from rfl, Nat.mul_zero, Nat.choose_zero_right]
    norm_num
  | succ i =>
    have h1 : ((i : ℤ) + 1) * (catalan i : ℤ) = (Nat.centralBinom i : ℤ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom i
    have h2 : ((i : ℤ) + 1) * (Nat.centralBinom (i + 1) : ℤ)
        = 2 * (2 * (i : ℤ) + 1) * (Nat.centralBinom i : ℤ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ i
    have h3 : ((i : ℤ) + 1) ≠ 0 := by positivity
    rw [← Nat.centralBinom_eq_two_mul_choose]
    apply mul_left_cancel₀ h3
    rw [show p352_c (i + 1) = 2 * (catalan i : ℤ) from rfl]
    push_cast
    linear_combination (2 * (2 * (i : ℤ) + 1)) * h1 - h2

theorem p352_c_succ (k : ℕ) :
    ((k : ℤ) + 1) * p352_c (k + 1) = 2 * (2 * (k : ℤ) - 1) * p352_c k := by
  have h1 : ((k : ℤ) + 1) * (catalan k : ℤ) = (Nat.centralBinom k : ℤ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom k
  have h2 := p352_c_mul k
  rw [← Nat.centralBinom_eq_two_mul_choose] at h2
  rw [show p352_c (k + 1) = 2 * (catalan k : ℤ) from rfl]
  linear_combination 2 * h1 - 2 * h2

/-- The integer version of `A295112`. -/
def p352_W (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (n.choose (2 * k) : ℤ) * p352_c k

theorem p352_W_range (n N : ℕ) (h : n < 2 * N) :
    p352_W n = ∑ k ∈ Finset.range N, (n.choose (2 * k) : ℤ) * p352_c k := by
  have hz : ∀ k ≥ n / 2 + 1, (n.choose (2 * k) : ℤ) * p352_c k = 0 := by
    intro k hk
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  unfold p352_W
  rw [Finset.eventually_constant_sum hz (by omega : n / 2 + 1 ≤ n + 1),
    Finset.eventually_constant_sum hz (by omega : n / 2 + 1 ≤ N)]

theorem p352_bridge (n : ℕ) : OMA.S_oeis_a295113.A295112 n = (p352_W n : ℚ) := by
  unfold OMA.S_oeis_a295113.A295112 p352_W
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have h' : (2 * (k : ℚ) - 1) * (p352_c k : ℚ) = ((2 * k).choose k : ℚ) := by
    exact_mod_cast p352_c_mul k
  have hne : (2 * (k : ℚ) - 1) ≠ 0 := by
    intro h0
    have h1 : (2 * (k : ℤ) - 1 : ℤ) = 0 := by exact_mod_cast h0
    omega
  rw [Int.cast_mul, Int.cast_natCast, mul_div_assoc, ← h', mul_div_cancel_left₀ _ hne]

theorem p352_choose_rel (n k : ℕ) :
    (n.choose (k + 1) : ℤ) * ((k : ℤ) + 1) = (n.choose k : ℤ) * ((n : ℤ) - k) := by
  rcases Nat.lt_or_ge n k with h | h
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt h), Nat.cast_zero,
      zero_mul, zero_mul]
  · have h1 := Nat.choose_succ_right_eq n k
    have h2 : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := Nat.cast_sub h
    rw [← h2]
    exact_mod_cast h1

theorem p352_choose_rel2 (n k : ℕ) :
    (n.choose k : ℤ) * ((n : ℤ) + 1) = ((n + 1).choose k : ℤ) * ((n : ℤ) + 1 - k) := by
  rcases Nat.lt_or_ge (n + 1) k with h | h
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul,
      zero_mul]
  · have h1 := Nat.choose_mul_succ_eq n k
    have h2 : ((n + 1 - k : ℕ) : ℤ) = (n : ℤ) + 1 - k := by
      rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_one]
    rw [← h2]
    exact_mod_cast h1

theorem p352_binom_id (m i : ℕ) :
    ((m : ℤ) + 3) * ((m + 3).choose (i + 2) : ℤ) - (3 * (m : ℤ) + 7) * ((m + 2).choose (i + 2) : ℤ)
      + (5 - (m : ℤ)) * ((m + 1).choose (i + 2) : ℤ) + 3 * ((m : ℤ) + 1) * (m.choose (i + 2) : ℤ)
    = -(4 * (i : ℤ) + 4) * ((m + 1).choose (i + 2) : ℤ)
      + ((i : ℤ) + 2) * ((m + 1).choose i : ℤ) := by
  have e1 : ((m + 2).choose (i + 2) : ℤ)
      = ((m + 1).choose (i + 1) : ℤ) + ((m + 1).choose (i + 2) : ℤ) := by
    exact_mod_cast Nat.choose_succ_succ' (m + 1) (i + 1)
  have e2 : ((m + 2).choose (i + 1) : ℤ)
      = ((m + 1).choose i : ℤ) + ((m + 1).choose (i + 1) : ℤ) := by
    exact_mod_cast Nat.choose_succ_succ' (m + 1) i
  have e3 : ((m + 3).choose (i + 2) : ℤ)
      = ((m + 2).choose (i + 1) : ℤ) + ((m + 2).choose (i + 2) : ℤ) := by
    exact_mod_cast Nat.choose_succ_succ' (m + 2) (i + 1)
  have r1 := p352_choose_rel (m + 1) (i + 1)
  have r2 := p352_choose_rel (m + 1) i
  have r3 := p352_choose_rel2 m (i + 2)
  push_cast at r1 r2 r3
  rw [e3, e2, e1]
  linear_combination r1 - r2 + 3 * r3

/-- The summand of the telescoping certificate. -/
def p352_term (m k : ℕ) : ℤ :=
  (((m : ℤ) + 3) * ((m + 3).choose (2 * k) : ℤ) - (3 * (m : ℤ) + 7) * ((m + 2).choose (2 * k) : ℤ)
    + (5 - (m : ℤ)) * ((m + 1).choose (2 * k) : ℤ) + 3 * ((m : ℤ) + 1) * (m.choose (2 * k) : ℤ))
    * p352_c k

theorem p352_cert (m N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), p352_term m k
      = -4 * (2 * (N : ℤ) - 1) * p352_c N * ((m + 1).choose (2 * N) : ℤ) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    unfold p352_term
    rw [show p352_c 0 = -1 from rfl]
    simp only [Nat.mul_zero, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hb := p352_binom_id m (2 * N)
    have hc := p352_c_succ N
    have e : 2 * (N + 1) = 2 * N + 2 := by ring
    unfold p352_term
    rw [e, hb]
    push_cast
    linear_combination (2 * ((m + 1).choose (2 * N) : ℤ)) * hc

theorem p352_rec (m : ℕ) :
    ((m : ℤ) + 3) * p352_W (m + 3)
      = (3 * (m : ℤ) + 7) * p352_W (m + 2) - (5 - (m : ℤ)) * p352_W (m + 1)
        - 3 * ((m : ℤ) + 1) * p352_W m := by
  have h := p352_cert m (m + 2)
  rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 < 2 * (m + 2)), Nat.cast_zero, mul_zero] at h
  have hs : ∑ k ∈ Finset.range (m + 2 + 1), p352_term m k
      = ((m : ℤ) + 3) * ∑ k ∈ Finset.range (m + 2 + 1), ((m + 3).choose (2 * k) : ℤ) * p352_c k
        - (3 * (m : ℤ) + 7)
          * ∑ k ∈ Finset.range (m + 2 + 1), ((m + 2).choose (2 * k) : ℤ) * p352_c k
        + (5 - (m : ℤ)) * ∑ k ∈ Finset.range (m + 2 + 1), ((m + 1).choose (2 * k) : ℤ) * p352_c k
        + 3 * ((m : ℤ) + 1)
          * ∑ k ∈ Finset.range (m + 2 + 1), (m.choose (2 * k) : ℤ) * p352_c k := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold p352_term
    ring
  rw [p352_W_range (m + 3) (m + 2 + 1) (by omega), p352_W_range (m + 2) (m + 2 + 1) (by omega),
    p352_W_range (m + 1) (m + 2 + 1) (by omega), p352_W_range m (m + 2 + 1) (by omega)]
  linear_combination h - hs
/-- `Q m` is twice `a (m + 2)`. -/
def p352_Q (m : ℕ) : ℤ :=
  ((m : ℤ) + 1) * p352_W (m + 2) * p352_W (m + 1) - 3 * ((m : ℤ) + 1) * p352_W (m + 2) * p352_W m
    + 3 * (5 - (m : ℤ)) * p352_W (m + 1) ^ 2 + 9 * ((m : ℤ) + 1) * p352_W (m + 1) * p352_W m

theorem p352_Q_step_aux (m w3 w2 w1 w0 : ℤ)
    (h : (m + 3) * w3 = (3 * m + 7) * w2 - (5 - m) * w1 - 3 * (m + 1) * w0) :
    (m + 3) * ((m + 1 + 1) * w3 * w2 - 3 * (m + 1 + 1) * w3 * w1 + 3 * (5 - (m + 1)) * w2 ^ 2
        + 9 * (m + 1 + 1) * w2 * w1)
      - (m + 2) * ((m + 1) * w2 * w1 - 3 * (m + 1) * w2 * w0 + 3 * (5 - m) * w1 ^ 2
        + 9 * (m + 1) * w1 * w0)
      = 2 * (8 * (m + 2) + 9) * w2 ^ 2 := by
  linear_combination ((m + 2) * w2 - 3 * (m + 2) * w1) * h

theorem p352_Q_step (m : ℕ) :
    ((m : ℤ) + 3) * p352_Q (m + 1) - ((m : ℤ) + 2) * p352_Q m
      = 2 * (8 * ((m : ℤ) + 2) + 9) * p352_W (m + 2) ^ 2 := by
  have h := p352_Q_step_aux (m : ℤ) _ _ _ _ (p352_rec m)
  have e : (((m + 1 : ℕ) : ℤ)) = (m : ℤ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
  unfold p352_Q
  rw [e]
  exact h

theorem p352_W0 : p352_W 0 = -1 := by
  rw [p352_W_range 0 1 (by norm_num), Finset.sum_range_one, show p352_c 0 = -1 from rfl,
    Nat.mul_zero, Nat.choose_zero_right]
  norm_num

theorem p352_W1 : p352_W 1 = -1 := by
  rw [p352_W_range 1 1 (by norm_num), Finset.sum_range_one, show p352_c 0 = -1 from rfl,
    Nat.mul_zero, Nat.choose_zero_right]
  norm_num

theorem p352_W2 : p352_W 2 = 1 := by
  rw [p352_W_range 2 2 (by norm_num), Finset.sum_range_succ, Finset.sum_range_one,
    show p352_c 0 = -1 from rfl, show p352_c 1 = 2 * (catalan 0 : ℤ) from rfl, catalan_zero,
    Nat.mul_zero, Nat.choose_zero_right, Nat.mul_one, Nat.choose_self]
  norm_num

theorem p352_closed (m : ℕ) :
    2 * ∑ k ∈ Finset.range (m + 2), (8 * (k : ℤ) + 9) * p352_W k ^ 2
      = ((m : ℤ) + 2) * p352_Q m := by
  induction m with
  | zero =>
    show 2 * ∑ k ∈ Finset.range 2, (8 * (k : ℤ) + 9) * p352_W k ^ 2
      = (((0 : ℕ) : ℤ) + 2) * p352_Q 0
    unfold p352_Q
    rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.zero_add, Nat.zero_add, p352_W0, p352_W1,
      p352_W2]
    norm_num
  | succ m ih =>
    have e : Finset.range (m + 1 + 2) = Finset.range (m + 2 + 1) := rfl
    rw [e, Finset.sum_range_succ, mul_add, ih]
    have h := p352_Q_step m
    push_cast
    linear_combination (-1 : ℤ) * h

theorem p352_W_odd (n : ℕ) : ∃ v : ℤ, p352_W n = 2 * v + 1 := by
  unfold p352_W
  rw [Finset.sum_range_succ']
  have h1 : ∀ k : ℕ, (n.choose (2 * (k + 1)) : ℤ) * p352_c (k + 1)
      = 2 * ((n.choose (2 * (k + 1)) : ℤ) * (catalan k : ℤ)) := by
    intro k
    rw [show p352_c (k + 1) = 2 * (catalan k : ℤ) from rfl]
    ring
  simp only [h1, ← Finset.mul_sum]
  refine ⟨∑ k ∈ Finset.range n, (n.choose (2 * (k + 1)) : ℤ) * (catalan k : ℤ) - 1, ?_⟩
  rw [show p352_c 0 = -1 from rfl, Nat.mul_zero, Nat.choose_zero_right, Nat.cast_one]
  ring

theorem p352_Q_even (m : ℕ) : ∃ z : ℤ, p352_Q m = 2 * z := by
  obtain ⟨A, hA⟩ := p352_W_odd (m + 2)
  obtain ⟨B, hB⟩ := p352_W_odd (m + 1)
  obtain ⟨C, hC⟩ := p352_W_odd m
  refine ⟨((m : ℤ) + 1) * (2 * A * B + A + B) - 3 * ((m : ℤ) + 1) * (2 * A * C + A + C)
    + 3 * (5 - (m : ℤ)) * (2 * B * B + 2 * B) + 9 * ((m : ℤ) + 1) * (2 * B * C + B + C)
    + (2 * (m : ℤ) + 11), ?_⟩
  unfold p352_Q
  rw [hA, hB, hC]
  ring

theorem p352_a_eq (m : ℕ) (z : ℤ) (hz : p352_Q m = 2 * z) :
    OMA.S_oeis_a295113.a (m + 2) = (z : ℚ) := by
  have h := p352_closed m
  rw [hz] at h
  have h2 : ∑ k ∈ Finset.range (m + 2), (8 * (k : ℤ) + 9) * p352_W k ^ 2 = ((m : ℤ) + 2) * z := by
    linarith
  have h3 : ∑ k ∈ Finset.range (m + 2), (8 * (k : ℚ) + 9) * (OMA.S_oeis_a295113.A295112 k) ^ 2
      = ((m : ℚ) + 2) * (z : ℚ) := by
    simp only [p352_bridge]
    exact_mod_cast h2
  have hne : ((m : ℚ) + 2) ≠ 0 := by positivity
  unfold OMA.S_oeis_a295113.a
  rw [h3, Nat.cast_add, Nat.cast_ofNat, one_div, inv_mul_cancel_left₀ hne]

theorem p352_a_one : OMA.S_oeis_a295113.a 1 = ((9 : ℤ) : ℚ) := by
  unfold OMA.S_oeis_a295113.a
  rw [Finset.sum_range_one, p352_bridge, p352_W0]
  norm_num

theorem p352_choose_p (p : ℕ) [Fact p.Prime] (j : ℕ) (h0 : j ≠ 0) (h1 : j < p) :
    ((p.choose j : ℕ) : ZMod p) = 0 :=
  (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.Prime.dvd_choose_self Fact.out h0 h1)

theorem p352_choose_pm1 (p q : ℕ) [Fact p.Prime] (hq : p = q + 1) (j : ℕ) (hj : j ≤ q) :
    ((q.choose j : ℕ) : ZMod p) = (-1) ^ j := by
  induction j with
  | zero => rw [Nat.choose_zero_right, Nat.cast_one, pow_zero]
  | succ j ih =>
    have h := p352_choose_p p (j + 1) (Nat.succ_ne_zero j) (by omega)
    have e : p.choose (j + 1) = q.choose j + q.choose (j + 1) := by
      rw [hq]
      exact Nat.choose_succ_succ' q j
    rw [e, Nat.cast_add, ih (by omega)] at h
    rw [pow_succ]
    linear_combination h

theorem p352_choose_pm2 (p r : ℕ) [Fact p.Prime] (hr : p = r + 2) (j : ℕ) (hj : j ≤ r + 1) :
    ((r.choose j : ℕ) : ZMod p) = (-1) ^ j * ((j : ZMod p) + 1) := by
  induction j with
  | zero => rw [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.cast_zero, zero_add, one_mul]
  | succ j ih =>
    have h := p352_choose_pm1 p (r + 1) hr (j + 1) hj
    rw [Nat.choose_succ_succ' r j, Nat.cast_add, ih (by omega)] at h
    rw [pow_succ] at h ⊢
    push_cast
    linear_combination h

theorem p352_ratio (p : ℕ) [Fact p.Prime] (u v f : ℕ → ZMod p) (h0 : u 0 = v 0)
    (hu : ∀ k : ℕ, ((k : ZMod p) + 1) * u (k + 1) = f k * u k)
    (hv : ∀ k : ℕ, ((k : ZMod p) + 1) * v (k + 1) = f k * v k) (k : ℕ) (hk : k < p) :
    u k = v k := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    have hne : ((k : ZMod p) + 1) ≠ 0 := by
      have h1 : (((k + 1 : ℕ)) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hk
      rwa [Nat.cast_add, Nat.cast_one] at h1
    apply mul_left_cancel₀ hne
    rw [hu, hv, ih (by omega)]

theorem p352_two_m (p m : ℕ) [Fact p.Prime] (hm : p = 2 * m + 1) :
    (2 : ZMod p) * (m : ZMod p) + 1 = 0 := by
  have h : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by
    rw [← hm]
    exact ZMod.natCast_self p
  rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h

theorem p352_cb_mod (p m : ℕ) [Fact p.Prime] (hm : p = 2 * m + 1) (k : ℕ) (hk : k < p) :
    (((2 * k).choose k : ℕ) : ZMod p) = (-4) ^ k * ((m.choose k : ℕ) : ZMod p) := by
  have h2m := p352_two_m p m hm
  have h0 : (((2 * 0).choose 0 : ℕ) : ZMod p) = (-4) ^ 0 * ((m.choose 0 : ℕ) : ZMod p) := by
    simp only [Nat.mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
  have hu : ∀ k : ℕ, ((k : ZMod p) + 1) * (((2 * (k + 1)).choose (k + 1) : ℕ) : ZMod p)
      = 2 * (2 * (k : ZMod p) + 1) * (((2 * k).choose k : ℕ) : ZMod p) := by
    intro k
    have h := Nat.succ_mul_centralBinom_succ k
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
    have h' := congrArg (Nat.cast : ℕ → ZMod p) h
    push_cast at h'
    linear_combination h'
  have hv : ∀ k : ℕ, ((k : ZMod p) + 1) * ((-4) ^ (k + 1) * ((m.choose (k + 1) : ℕ) : ZMod p))
      = 2 * (2 * (k : ZMod p) + 1) * ((-4) ^ k * ((m.choose k : ℕ) : ZMod p)) := by
    intro k
    have h' := congrArg (Int.cast : ℤ → ZMod p) (p352_choose_rel m k)
    push_cast at h'
    rw [pow_succ]
    linear_combination (-4) * (-4) ^ k * h' - 2 * (-4) ^ k * ((m.choose k : ℕ) : ZMod p) * h2m
  exact p352_ratio p (fun k => (((2 * k).choose k : ℕ) : ZMod p))
    (fun k => (-4) ^ k * ((m.choose k : ℕ) : ZMod p)) (fun k => 2 * (2 * (k : ZMod p) + 1))
    h0 hu hv k hk

theorem p352_c_mod (p m : ℕ) [Fact p.Prime] (hm : p = 2 * m + 1) (k : ℕ) (hk : k < p) :
    ((p352_c k : ℤ) : ZMod p) = -((-4) ^ k * (((m + 1).choose k : ℕ) : ZMod p)) := by
  have h2m := p352_two_m p m hm
  have h0 : ((p352_c 0 : ℤ) : ZMod p) = -((-4) ^ 0 * (((m + 1).choose 0 : ℕ) : ZMod p)) := by
    rw [show p352_c 0 = -1 from rfl]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Int.cast_neg, Int.cast_one]
  have hu : ∀ k : ℕ, ((k : ZMod p) + 1) * ((p352_c (k + 1) : ℤ) : ZMod p)
      = 2 * (2 * (k : ZMod p) - 1) * ((p352_c k : ℤ) : ZMod p) := by
    intro k
    have h' := congrArg (Int.cast : ℤ → ZMod p) (p352_c_succ k)
    push_cast at h'
    linear_combination h'
  have hv : ∀ k : ℕ,
      ((k : ZMod p) + 1) * (-((-4) ^ (k + 1) * (((m + 1).choose (k + 1) : ℕ) : ZMod p)))
      = 2 * (2 * (k : ZMod p) - 1) * (-((-4) ^ k * (((m + 1).choose k : ℕ) : ZMod p))) := by
    intro k
    have h' := congrArg (Int.cast : ℤ → ZMod p) (p352_choose_rel (m + 1) k)
    push_cast at h'
    rw [pow_succ]
    linear_combination 4 * (-4) ^ k * h'
      + 2 * (-4) ^ k * (((m + 1).choose k : ℕ) : ZMod p) * h2m
  exact p352_ratio p (fun k => ((p352_c k : ℤ) : ZMod p))
    (fun k => -((-4) ^ k * (((m + 1).choose k : ℕ) : ZMod p)))
    (fun k => 2 * (2 * (k : ZMod p) - 1)) h0 hu hv k hk

theorem p352_sum_cb (p m : ℕ) [Fact p.Prime] (hm : p = 2 * m + 1) :
    ∑ k ∈ Finset.range (m + 1), (((2 * k).choose k : ℕ) : ZMod p) = (-3) ^ m := by
  have h := add_pow (-4 : ZMod p) 1 m
  rw [show (-4 : ZMod p) + 1 = -3 by norm_num] at h
  rw [h]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' := Finset.mem_range.mp hk
  rw [p352_cb_mod p m hm k (by omega), one_pow, mul_one]

theorem p352_sum_c (p m : ℕ) [Fact p.Prime] (hm : p = 2 * m + 1) :
    ∑ k ∈ Finset.range (m + 1), ((p352_c k : ℤ) : ZMod p) = 3 * (-3) ^ m - 4 * (-4) ^ m := by
  have h := add_pow (-4 : ZMod p) 1 (m + 1)
  rw [show (-4 : ZMod p) + 1 = -3 by norm_num, Finset.sum_range_succ] at h
  have h2 : ∑ k ∈ Finset.range (m + 1), ((p352_c k : ℤ) : ZMod p)
      = -∑ k ∈ Finset.range (m + 1),
          (-4 : ZMod p) ^ k * 1 ^ (m + 1 - k) * (((m + 1).choose k : ℕ) : ZMod p) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    rw [p352_c_mod p m hm k (by omega), one_pow, mul_one]
  rw [h2]
  rw [Nat.choose_self, Nat.cast_one, one_pow, mul_one, mul_one, pow_succ, pow_succ] at h
  linear_combination h

theorem p352_Wp (p m : ℕ) [Fact p.Prime] (hm : p = 2 * m + 1) :
    ((p352_W p : ℤ) : ZMod p) = -1 := by
  unfold p352_W
  rw [Finset.sum_range_succ', Int.cast_add, Int.cast_sum, Finset.sum_eq_zero]
  · rw [show p352_c 0 = -1 from rfl, Nat.mul_zero, Nat.choose_zero_right]
    norm_num
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [Int.cast_mul, Int.cast_natCast]
    rcases Nat.lt_or_ge (2 * (k + 1)) p with h | h
    · rw [p352_choose_p p _ (by omega) h, zero_mul]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

theorem p352_Wp1 (p m : ℕ) [Fact p.Prime] (hm : p = 2 * m + 1) :
    ((p352_W (2 * m) : ℤ) : ZMod p) = 3 * (-3) ^ m - 4 * (-4) ^ m := by
  rw [p352_W_range (2 * m) (m + 1) (by omega), Int.cast_sum, ← p352_sum_c p m hm]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' := Finset.mem_range.mp hk
  rw [Int.cast_mul, Int.cast_natCast, p352_choose_pm1 p (2 * m) hm (2 * k) (by omega), pow_mul,
    neg_one_sq, one_pow, one_mul]

theorem p352_Wp2 (p s : ℕ) [Fact p.Prime] (hs : p = 2 * s + 3) :
    ((p352_W (2 * s + 1) : ℤ) : ZMod p) = 7 * (-3) ^ (s + 1) - 8 * (-4) ^ (s + 1) := by
  have hm : p = 2 * (s + 1) + 1 := by omega
  have h1 := p352_sum_c p (s + 1) hm
  have h2 := p352_sum_cb p (s + 1) hm
  rw [p352_W_range (2 * s + 1) (s + 1 + 1) (by omega), Int.cast_sum]
  have h3 : ∑ k ∈ Finset.range (s + 1 + 1),
        (((((2 * s + 1).choose (2 * k) : ℕ) : ℤ) * p352_c k : ℤ) : ZMod p)
      = ∑ k ∈ Finset.range (s + 1 + 1),
        ((((2 * k).choose k : ℕ) : ZMod p) + 2 * ((p352_c k : ℤ) : ZMod p)) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    have hc := congrArg (Int.cast : ℤ → ZMod p) (p352_c_mul k)
    push_cast at hc
    rw [Int.cast_mul, Int.cast_natCast,
      p352_choose_pm2 p (2 * s + 1) (by omega) (2 * k) (by omega), pow_mul, neg_one_sq, one_pow,
      one_mul]
    push_cast
    linear_combination hc
  rw [h3, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
  ring

theorem p352_two_ne (p m : ℕ) [Fact p.Prime] (hm : p = 2 * m + 1) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h1 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h1
  have h2 := Nat.le_of_dvd (by norm_num) h1
  have h3 := (Fact.out : p.Prime).two_le
  omega

theorem p352_neg_four_pow (p m : ℕ) [Fact p.Prime] (hm : p = 2 * m + 1) :
    (-4 : ZMod p) ^ m = (-1) ^ m := by
  have h := ZMod.pow_card_sub_one_eq_one (p352_two_ne p m hm)
  rw [show p - 1 = 2 * m by omega, pow_mul] at h
  rw [neg_pow, show (4 : ZMod p) = 2 ^ 2 by norm_num, h, mul_one]

theorem p352_Qalg (p : ℕ) (x η ε : ZMod p) (hx : 2 * x + 3 = 0) (he : ε ^ 2 = 1) :
    (2 * x + 1 + 1) * (-1) * (3 * η - 4 * ε) - 3 * (2 * x + 1 + 1) * (-1) * (7 * η - 8 * ε)
      + 3 * (5 - (2 * x + 1)) * (3 * η - 4 * ε) ^ 2
      + 9 * (2 * x + 1 + 1) * (3 * η - 4 * ε) * (7 * η - 8 * ε)
    = 48 + 20 * ε - 18 * η - 36 * (η * ε) := by
  linear_combination ((-1) * (3 * η - 4 * ε) - 3 * (-1) * (7 * η - 8 * ε)
    - 3 * (3 * η - 4 * ε) ^ 2 + 9 * (3 * η - 4 * ε) * (7 * η - 8 * ε)) * hx + 48 * he

theorem p352_Qp (p s : ℕ) [Fact p.Prime] (hs : p = 2 * s + 3) :
    ((p352_Q (2 * s + 1) : ℤ) : ZMod p)
      = 48 + 20 * (-1) ^ (s + 1) - 18 * (-3) ^ (s + 1)
        - 36 * ((-3) ^ (s + 1) * (-1) ^ (s + 1)) := by
  have hm : p = 2 * (s + 1) + 1 := by omega
  have he := p352_neg_four_pow p (s + 1) hm
  have hW0 : ((p352_W (2 * s + 1 + 2) : ℤ) : ZMod p) = -1 := by
    rw [show 2 * s + 1 + 2 = p by omega]
    exact p352_Wp p (s + 1) hm
  have hW1 : ((p352_W (2 * s + 1 + 1) : ℤ) : ZMod p)
      = 3 * (-3) ^ (s + 1) - 4 * (-1) ^ (s + 1) := by
    rw [show 2 * s + 1 + 1 = 2 * (s + 1) by ring, p352_Wp1 p (s + 1) hm, he]
  have hW2 : ((p352_W (2 * s + 1) : ℤ) : ZMod p) = 7 * (-3) ^ (s + 1) - 8 * (-1) ^ (s + 1) := by
    rw [p352_Wp2 p s hs, he]
  have he2 : ((-1 : ZMod p) ^ (s + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hp0 : (2 : ZMod p) * (s : ZMod p) + 3 = 0 := by
    have h : ((2 * s + 3 : ℕ) : ZMod p) = 0 := by
      rw [← hs]
      exact ZMod.natCast_self p
    rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at h
  have key : ∀ w0 w1 w2 : ℤ, ((w0 : ℤ) : ZMod p) = -1 →
      ((w1 : ℤ) : ZMod p) = 3 * (-3) ^ (s + 1) - 4 * (-1) ^ (s + 1) →
      ((w2 : ℤ) : ZMod p) = 7 * (-3) ^ (s + 1) - 8 * (-1) ^ (s + 1) →
      (((((2 * s + 1 : ℕ) : ℤ) + 1) * w0 * w1 - 3 * (((2 * s + 1 : ℕ) : ℤ) + 1) * w0 * w2
        + 3 * (5 - ((2 * s + 1 : ℕ) : ℤ)) * w1 ^ 2
        + 9 * (((2 * s + 1 : ℕ) : ℤ) + 1) * w1 * w2 : ℤ) : ZMod p)
      = 48 + 20 * (-1) ^ (s + 1) - 18 * (-3) ^ (s + 1)
        - 36 * ((-3) ^ (s + 1) * (-1) ^ (s + 1)) := by
    intro w0 w1 w2 h0 h1 h2
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      h0, h1, h2]
    linear_combination p352_Qalg p (s : ZMod p) ((-3) ^ (s + 1)) ((-1) ^ (s + 1)) hp0 he2
  exact key _ _ _ hW0 hW1 hW2

theorem p352_J_euler (p : ℕ) [Fact p.Prime] (x : ℤ) :
    ((jacobiSym x p : ℤ) : ZMod p) = (x : ZMod p) ^ (p / 2) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow]

theorem p352_recip (p : ℕ) (hodd : p % 2 = 1) : jacobiSym (p : ℤ) 3 = jacobiSym (-3) p := by
  have hodd' : Odd p := Nat.odd_iff.mpr hodd
  rw [show (-3 : ℤ) = (-1) * ((3 : ℕ) : ℤ) by norm_num, jacobiSym.mul_left,
    jacobiSym.at_neg_one hodd']
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four h (⟨1, rfl⟩ : Odd 3)]
  · rw [ZMod.χ₄_nat_three_mod_four h,
      jacobiSym.quadratic_reciprocity_three_mod_four (by norm_num : 3 % 4 = 3) h]
    ring

theorem p352_cong (p s : ℕ) [Fact p.Prime] (hs : p = 2 * s + 3) (z : ℤ)
    (hz : p352_Q (2 * s + 1) = 2 * z) :
    z ≡ 24 + 10 * jacobiSym (-1) p - 18 * jacobiSym 3 p - 9 * jacobiSym (p : ℤ) 3
      [ZMOD (p : ℤ)] := by
  have hm : p = 2 * (s + 1) + 1 := by omega
  have hhalf : p / 2 = s + 1 := by omega
  have hQ := p352_Qp p s hs
  rw [hz] at hQ
  have hJ1 : ((jacobiSym (-1) p : ℤ) : ZMod p) = (-1) ^ (s + 1) := by
    rw [p352_J_euler, hhalf, Int.cast_neg, Int.cast_one]
  have hJ3 : ((jacobiSym 3 p : ℤ) : ZMod p) = 3 ^ (s + 1) := by
    rw [p352_J_euler, hhalf, Int.cast_ofNat]
  have hJp : ((jacobiSym (p : ℤ) 3 : ℤ) : ZMod p) = (-3) ^ (s + 1) := by
    rw [p352_recip p (by omega), p352_J_euler, hhalf, Int.cast_neg, Int.cast_ofNat]
  have he2 : ((-1 : ZMod p) ^ (s + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hη : (-3 : ZMod p) ^ (s + 1) = (-1) ^ (s + 1) * 3 ^ (s + 1) := neg_pow 3 (s + 1)
  rw [← ZMod.intCast_eq_intCast_iff]
  apply mul_left_cancel₀ (p352_two_ne p (s + 1) hm)
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hQ ⊢
  linear_combination hQ - 36 * (-1 : ZMod p) ^ (s + 1) * hη - 36 * (3 : ZMod p) ^ (s + 1) * he2
    - 20 * hJ1 + 36 * hJ3 + 18 * hJp

end OeisA295113Corrected

open OMA.S_oeis_a295113 OeisA295113Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a295113.main := by
  refine ⟨fun n hn => ?_, fun p hp hp2 => ?_⟩
  · rcases Nat.lt_or_ge n 2 with h | h
    · have h1 : n = 1 := by omega
      subst h1
      exact ⟨9, p352_a_one⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      obtain ⟨z, hz⟩ := p352_Q_even m
      exact ⟨z, p352_a_eq m z hz⟩
  · have hfact : Fact p.Prime := ⟨hp⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · exact absurd h hp2
      · exact h
    have h2 := hp.two_le
    obtain ⟨s, rfl⟩ : ∃ s, p = 2 * s + 3 := ⟨(p - 3) / 2, by omega⟩
    obtain ⟨z, hz⟩ := p352_Q_even (2 * s + 1)
    exact ⟨z, p352_a_eq (2 * s + 1) z hz, p352_cong (2 * s + 3) s rfl z hz⟩
