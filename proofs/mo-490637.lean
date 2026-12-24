import OMAStatements.S_mo_490637

import Mathlib

/-!
# MathOverflow 490637: 2 E[C(n-1-2K, K)] ≥ E[C(n-2K, K)] for every n ≥ 7

With w_k = C(2k-1, k), x_k = w_k C(n-2k, k), y_k = w_k C(n-1-2k, k), A = Σ y_k, B = Σ x_k (1 ≤ k ≤ n/3) the claim is
B ≤ 2A. A termwise comparison fails: x_k / y_k = (n-2k)/(n-3k) crosses 2 at k = n/4, where the terms peak.
Instead x_k is compared with a mixture of y_k and y_{k-1}. Put Q_m = 4n² - 21nm + 28m² (> 0) and
S_m = Σ_{k ≤ m} (2 y_k - x_k). Invariant, for n ≥ 16 and 1 ≤ m ≤ n/3 (`p294_inv`):
    Q_m (1 + 2 S_m) ≥ 8 (n - 3m)² y_m.
Base m = 1: Q_1 (2n - 7) - 8 (n - 3)³ = (2n - 5)(n - 4) ≥ 0. Step: y_k (n-2k) = x_k (n-3k) and
y_{k-1} · 2(2k-1)(n+2-3k)(n+1-3k) = x_k · k² (n+1-2k) reduce it to a polynomial identity (`p294_core`) and to
P(j, k) ≥ 0 for an explicit polynomial P in j = n - 3k and k (`p294_Ppos`: eight substitutions after which all
coefficients are nonnegative; P is negative at a few points with n ≤ 15, hence the threshold 16).
At m = n/3 the invariant gives 1 + 2(2A - B) ≥ 0, so 2A ≥ B since both are integers. The cases n = 7, ..., 15 are
evaluated directly.
-/

namespace Mo490637Corrected
open OMA.S_mo_490637

/-- The certificate polynomial `P(j, k)` (with `n = 3 k + j`). -/
def p294P (j k : ℚ) : ℚ :=
  4*j^5 - 3*j^4*k - 4*j^3*k^2 + 13*j^2*k^3 + 6*j*k^4 + 33*j^4 - 29*j^3*k - 71*j^2*k^2 + 29*j*k^3
    + 14*k^4 + 99*j^3 - 54*j^2*k - 197*j*k^2 - 8*k^3 + 126*j^2 + 28*j*k - 98*k^2 + 56*j + 56*k

/-- `x_k = w_k * C(n - 2k, k)`. -/
def p294X (n k : ℕ) : ℚ := w k * ((n - 2 * k).choose k : ℚ)
/-- `y_k = w_k * C(n - 1 - 2k, k)`. -/
def p294Y (n k : ℕ) : ℚ := w k * ((n - 1 - 2 * k).choose k : ℚ)
/-- `U_m = 1 + 2 * (2 * sum y - sum x)` over `k = 1..m`. -/
def p294U (n m : ℕ) : ℚ :=
  1 + 2 * (2 * (∑ k ∈ Finset.Icc 1 m, p294Y n k) - ∑ k ∈ Finset.Icc 1 m, p294X n k)
/-- `Q_m = 4 n^2 - 21 n m + 28 m^2`. -/
def p294Q (n m : ℚ) : ℚ := 4*n^2 - 21*n*m + 28*m^2
/-- The invariant. -/
def p294Inv (n m : ℕ) : Prop :=
  p294Q (n : ℚ) (m : ℚ) * p294U n m ≥ 8 * ((n : ℚ) - 3 * (m : ℚ))^2 * p294Y n m

lemma p294_w_nonneg (k : ℕ) : 0 ≤ w k := by
  unfold w
  exact Nat.cast_nonneg _

/-- L5: positivity of the certificate polynomial. -/
lemma p294_Ppos (j k : ℕ) (hk : 2 ≤ k) (hn : 16 ≤ 3 * k + j) : 0 ≤ p294P (j : ℚ) (k : ℚ) := by
  unfold p294P
  rcases Nat.lt_or_ge k 4 with h4 | h4
  · interval_cases k
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show 10 ≤ j by omega)
      push_cast
      ring_nf
      positivity
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show 7 ≤ j by omega)
      push_cast
      ring_nf
      positivity
  · rcases Nat.lt_or_ge j k with hjk | hjk
    · rcases Nat.lt_or_ge j 4 with hj4 | hj4
      · interval_cases j
        · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ k by omega)
          push_cast
          ring_nf
          positivity
        · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ k by omega)
          push_cast
          ring_nf
          positivity
        · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ k by omega)
          push_cast
          ring_nf
          positivity
        · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ k by omega)
          push_cast
          ring_nf
          positivity
      · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hj4
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
        push_cast
        ring_nf
        positivity
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h4
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjk
      push_cast
      ring_nf
      positivity

/-- L2 (a): `(m + 2) * w (m + 2) = 2 * (2 m + 3) * w (m + 1)`. -/
lemma p294_w_succ (m : ℕ) : w (m + 2) * ((m : ℚ) + 2) = 2 * (2 * (m : ℚ) + 3) * w (m + 1) := by
  unfold w
  have e1 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
  have e2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [e1, e2]
  have h1 : (2 * m + 3) * (2 * m + 2).choose (m + 1) = (2 * m + 3).choose (m + 2) * (m + 2) :=
    Nat.add_one_mul_choose_eq (2 * m + 2) (m + 1)
  have h2 : (2 * m + 2).choose (m + 1) = (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) :=
    Nat.choose_succ_succ' (2 * m + 1) m
  have h3 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := Nat.choose_symm_half m
  have h1' := congrArg (Nat.cast : ℕ → ℚ) h1
  have h2' := congrArg (Nat.cast : ℕ → ℚ) h2
  have h3' := congrArg (Nat.cast : ℕ → ℚ) h3
  push_cast at h1' h2' h3'
  linear_combination (-1 : ℚ) * h1' + (2 * (m : ℚ) + 3) * h2' - (2 * (m : ℚ) + 3) * h3'

/-- L1 in the coordinates `k = m + 2`, `n = 3 k + j`. -/
lemma p294_c1 (m j : ℕ) :
    (m + 1 + j).choose (m + 2) * (m + 2 + j) = (m + 2 + j).choose (m + 2) * j := by
  have h := Nat.choose_mul_succ_eq (m + 1 + j) (m + 2)
  have e : m + 1 + j + 1 - (m + 2) = j := by omega
  have e2 : m + 1 + j + 1 = m + 2 + j := by omega
  rw [e, e2] at h
  exact h

/-- L2 (b) in the coordinates `k = m + 2`, `n = 3 k + j`. -/
lemma p294_c2 (m j : ℕ) :
    (m + 2 + j).choose (m + 2) * (m + 2) * (m + 3 + j)
      = (m + 3 + j).choose (m + 1) * (j + 2) * (j + 1) := by
  have h1 := Nat.choose_succ_right_eq (m + 2 + j) (m + 1)
  have e1 : m + 2 + j - (m + 1) = j + 1 := by omega
  rw [e1] at h1
  have h2 := Nat.choose_mul_succ_eq (m + 2 + j) (m + 1)
  have e2 : m + 2 + j + 1 - (m + 1) = j + 2 := by omega
  have e3 : m + 2 + j + 1 = m + 3 + j := by omega
  rw [e2, e3] at h2
  have h1' : (m + 2 + j).choose (m + 2) * (m + 2) = (m + 2 + j).choose (m + 1) * (j + 1) := h1
  calc (m + 2 + j).choose (m + 2) * (m + 2) * (m + 3 + j)
      = (m + 2 + j).choose (m + 1) * (j + 1) * (m + 3 + j) := by rw [h1']
    _ = ((m + 2 + j).choose (m + 1) * (m + 3 + j)) * (j + 1) := by ring
    _ = ((m + 3 + j).choose (m + 1) * (j + 2)) * (j + 1) := by rw [h2]
    _ = (m + 3 + j).choose (m + 1) * (j + 2) * (j + 1) := by ring

/-- L4 + L6 step, pure algebra over the rationals (`k = m + 2`, `n = 3 k + j`). -/
lemma p294_core (m j : ℕ) (hn : 16 ≤ 3 * (m + 2) + j) (U xk yk ym : ℚ) (hx : 0 ≤ xk)
    (R1 : yk * ((m : ℚ) + 2 + (j : ℚ)) = xk * (j : ℚ))
    (R2 : ym * (2 * (2 * (m : ℚ) + 3) * ((j : ℚ) + 2) * ((j : ℚ) + 1))
      = xk * (((m : ℚ) + 2)^2 * ((m : ℚ) + 3 + (j : ℚ))))
    (hI : (((m : ℚ) + 1)^2 + 3 * ((m : ℚ) + 1) * ((j : ℚ) + 3) + 4 * ((j : ℚ) + 3)^2) * U
      ≥ 8 * ((j : ℚ) + 3)^2 * ym) :
    (((m : ℚ) + 2)^2 + 3 * ((m : ℚ) + 2) * (j : ℚ) + 4 * (j : ℚ)^2) * (U + 4 * yk - 2 * xk)
      ≥ 8 * (j : ℚ)^2 * yk := by
  have hP := p294_Ppos j (m + 2) (by omega) hn
  push_cast at hP
  have hA : (0 : ℚ) < ((m : ℚ) + 2 + (j : ℚ)) * (2 * (2 * (m : ℚ) + 3) * ((j : ℚ) + 2) * ((j : ℚ) + 1))
      * (((m : ℚ) + 1)^2 + 3 * ((m : ℚ) + 1) * ((j : ℚ) + 3) + 4 * ((j : ℚ) + 3)^2) := by
    positivity
  have h1 : (0 : ℚ) ≤ (((m : ℚ) + 2)^2 + 3 * ((m : ℚ) + 2) * (j : ℚ) + 4 * (j : ℚ)^2)
      * ((m : ℚ) + 2 + (j : ℚ)) * (2 * (2 * (m : ℚ) + 3) * ((j : ℚ) + 2) * ((j : ℚ) + 1))
      * ((((m : ℚ) + 1)^2 + 3 * ((m : ℚ) + 1) * ((j : ℚ) + 3) + 4 * ((j : ℚ) + 3)^2) * U
        - 8 * ((j : ℚ) + 3)^2 * ym) := by
    apply mul_nonneg
    · positivity
    · linarith
  have h2 : (0 : ℚ) ≤ 4 * ((m : ℚ) + 2) * ((m : ℚ) + 2 + (j : ℚ))
      * p294P (j : ℚ) ((m : ℚ) + 2) * xk := by
    apply mul_nonneg
    · apply mul_nonneg
      · positivity
      · exact hP
    · exact hx
  have key : ((m : ℚ) + 2 + (j : ℚ)) * (2 * (2 * (m : ℚ) + 3) * ((j : ℚ) + 2) * ((j : ℚ) + 1))
      * (((m : ℚ) + 1)^2 + 3 * ((m : ℚ) + 1) * ((j : ℚ) + 3) + 4 * ((j : ℚ) + 3)^2)
      * ((((m : ℚ) + 2)^2 + 3 * ((m : ℚ) + 2) * (j : ℚ) + 4 * (j : ℚ)^2) * (U + 4 * yk - 2 * xk)
        - 8 * (j : ℚ)^2 * yk)
      = (((m : ℚ) + 2)^2 + 3 * ((m : ℚ) + 2) * (j : ℚ) + 4 * (j : ℚ)^2)
      * ((m : ℚ) + 2 + (j : ℚ)) * (2 * (2 * (m : ℚ) + 3) * ((j : ℚ) + 2) * ((j : ℚ) + 1))
      * ((((m : ℚ) + 1)^2 + 3 * ((m : ℚ) + 1) * ((j : ℚ) + 3) + 4 * ((j : ℚ) + 3)^2) * U
        - 8 * ((j : ℚ) + 3)^2 * ym)
      + 4 * ((m : ℚ) + 2) * ((m : ℚ) + 2 + (j : ℚ))
      * p294P (j : ℚ) ((m : ℚ) + 2) * xk := by
    unfold p294P
    linear_combination
      (4 * (((m : ℚ) + 2)^2 + 3 * ((m : ℚ) + 2) * (j : ℚ) + 4 * (j : ℚ)^2)
          * (2 * (2 * (m : ℚ) + 3) * ((j : ℚ) + 2) * ((j : ℚ) + 1))
          * (((m : ℚ) + 1)^2 + 3 * ((m : ℚ) + 1) * ((j : ℚ) + 3) + 4 * ((j : ℚ) + 3)^2)
        - 8 * (j : ℚ)^2 * (2 * (2 * (m : ℚ) + 3) * ((j : ℚ) + 2) * ((j : ℚ) + 1))
          * (((m : ℚ) + 1)^2 + 3 * ((m : ℚ) + 1) * ((j : ℚ) + 3) + 4 * ((j : ℚ) + 3)^2)) * R1
      + (8 * (((m : ℚ) + 2)^2 + 3 * ((m : ℚ) + 2) * (j : ℚ) + 4 * (j : ℚ)^2)
          * ((m : ℚ) + 2 + (j : ℚ)) * ((j : ℚ) + 3)^2) * R2
  have h3 : (0 : ℚ) ≤ ((m : ℚ) + 2 + (j : ℚ)) * (2 * (2 * (m : ℚ) + 3) * ((j : ℚ) + 2) * ((j : ℚ) + 1))
      * (((m : ℚ) + 1)^2 + 3 * ((m : ℚ) + 1) * ((j : ℚ) + 3) + 4 * ((j : ℚ) + 3)^2)
      * ((((m : ℚ) + 2)^2 + 3 * ((m : ℚ) + 2) * (j : ℚ) + 4 * (j : ℚ)^2) * (U + 4 * yk - 2 * xk)
        - 8 * (j : ℚ)^2 * yk) := by
    rw [key]
    exact add_nonneg h1 h2
  by_contra hneg
  have hlt := lt_of_not_ge hneg
  have h4 : (((m : ℚ) + 2)^2 + 3 * ((m : ℚ) + 2) * (j : ℚ) + 4 * (j : ℚ)^2) * (U + 4 * yk - 2 * xk)
        - 8 * (j : ℚ)^2 * yk < 0 := by linarith
  have h5 := mul_neg_of_pos_of_neg hA h4
  linarith

/-- L7: the invariant at `m = 1`. -/
lemma p294_base (t : ℕ) : p294Inv (4 + t) 1 := by
  unfold p294Inv p294U p294X p294Y p294Q
  rw [Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton]
  have e1 : 4 + t - 2 * 1 = t + 2 := by omega
  have e2 : 4 + t - 1 - 2 * 1 = t + 1 := by omega
  have hw1 : w 1 = 1 := by
    unfold w
    norm_num
  rw [e1, e2, Nat.choose_one_right, Nat.choose_one_right, hw1]
  push_cast
  have ht : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg t
  nlinarith [mul_nonneg ht ht]

/-- L6 step: `Inv (m + 1) -> Inv (m + 2)` for `n = 3 (m + 2) + j >= 16`. -/
lemma p294_step (m j : ℕ) (hn : 16 ≤ 3 * (m + 2) + j) (h : p294Inv (3 * (m + 2) + j) (m + 1)) :
    p294Inv (3 * (m + 2) + j) (m + 2) := by
  unfold p294Inv at h ⊢
  have eX : ∑ k ∈ Finset.Icc 1 (m + 2), p294X (3 * (m + 2) + j) k
      = ∑ k ∈ Finset.Icc 1 (m + 1), p294X (3 * (m + 2) + j) k + p294X (3 * (m + 2) + j) (m + 2) :=
    Finset.sum_Icc_succ_top (show 1 ≤ m + 1 + 1 by omega) (fun k => p294X (3 * (m + 2) + j) k)
  have eY : ∑ k ∈ Finset.Icc 1 (m + 2), p294Y (3 * (m + 2) + j) k
      = ∑ k ∈ Finset.Icc 1 (m + 1), p294Y (3 * (m + 2) + j) k + p294Y (3 * (m + 2) + j) (m + 2) :=
    Finset.sum_Icc_succ_top (show 1 ≤ m + 1 + 1 by omega) (fun k => p294Y (3 * (m + 2) + j) k)
  have hU : p294U (3 * (m + 2) + j) (m + 2) = p294U (3 * (m + 2) + j) (m + 1)
      + 4 * p294Y (3 * (m + 2) + j) (m + 2) - 2 * p294X (3 * (m + 2) + j) (m + 2) := by
    unfold p294U
    rw [eX, eY]
    ring
  have e1 : 3 * (m + 2) + j - 2 * (m + 2) = m + 2 + j := by omega
  have e2 : 3 * (m + 2) + j - 1 - 2 * (m + 2) = m + 1 + j := by omega
  have e3 : 3 * (m + 2) + j - 1 - 2 * (m + 1) = m + 3 + j := by omega
  have hX : p294X (3 * (m + 2) + j) (m + 2) = w (m + 2) * ((m + 2 + j).choose (m + 2) : ℚ) := by
    unfold p294X
    rw [e1]
  have hYk : p294Y (3 * (m + 2) + j) (m + 2) = w (m + 2) * ((m + 1 + j).choose (m + 2) : ℚ) := by
    unfold p294Y
    rw [e2]
  have hYm : p294Y (3 * (m + 2) + j) (m + 1) = w (m + 1) * ((m + 3 + j).choose (m + 1) : ℚ) := by
    unfold p294Y
    rw [e3]
  have c1 := congrArg (Nat.cast : ℕ → ℚ) (p294_c1 m j)
  have c2 := congrArg (Nat.cast : ℕ → ℚ) (p294_c2 m j)
  push_cast at c1 c2
  have hw := p294_w_succ m
  have hx : 0 ≤ p294X (3 * (m + 2) + j) (m + 2) := by
    rw [hX]
    exact mul_nonneg (p294_w_nonneg _) (Nat.cast_nonneg _)
  have R1 : p294Y (3 * (m + 2) + j) (m + 2) * ((m : ℚ) + 2 + (j : ℚ))
      = p294X (3 * (m + 2) + j) (m + 2) * (j : ℚ) := by
    rw [hYk, hX]
    linear_combination (w (m + 2)) * c1
  have R2 : p294Y (3 * (m + 2) + j) (m + 1) * (2 * (2 * (m : ℚ) + 3) * ((j : ℚ) + 2) * ((j : ℚ) + 1))
      = p294X (3 * (m + 2) + j) (m + 2) * (((m : ℚ) + 2)^2 * ((m : ℚ) + 3 + (j : ℚ))) := by
    rw [hYm, hX]
    linear_combination
      (-(((m + 2 + j).choose (m + 2) : ℚ) * ((m : ℚ) + 2) * ((m : ℚ) + 3 + (j : ℚ)))) * hw
      - (2 * (2 * (m : ℚ) + 3) * w (m + 1)) * c2
  have q1 : p294Q ((3 * (m + 2) + j : ℕ) : ℚ) ((m + 1 : ℕ) : ℚ)
      = ((m : ℚ) + 1)^2 + 3 * ((m : ℚ) + 1) * ((j : ℚ) + 3) + 4 * ((j : ℚ) + 3)^2 := by
    unfold p294Q
    push_cast
    ring
  have q2 : ((3 * (m + 2) + j : ℕ) : ℚ) - 3 * ((m + 1 : ℕ) : ℚ) = (j : ℚ) + 3 := by
    push_cast
    ring
  have q3 : p294Q ((3 * (m + 2) + j : ℕ) : ℚ) ((m + 2 : ℕ) : ℚ)
      = ((m : ℚ) + 2)^2 + 3 * ((m : ℚ) + 2) * (j : ℚ) + 4 * (j : ℚ)^2 := by
    unfold p294Q
    push_cast
    ring
  have q4 : ((3 * (m + 2) + j : ℕ) : ℚ) - 3 * ((m + 2 : ℕ) : ℚ) = (j : ℚ) := by
    push_cast
    ring
  rw [q1, q2] at h
  rw [q3, q4, hU]
  exact p294_core m j hn _ _ _ _ hx R1 R2 h

/-- L6: the invariant for all `1 <= m <= n / 3`, `n >= 16`. -/
lemma p294_inv (n : ℕ) (hn : 16 ≤ n) : ∀ m : ℕ, 3 * (m + 1) ≤ n → p294Inv n (m + 1) := by
  intro m
  induction m with
  | zero =>
    intro _
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
    exact p294_base t
  | succ m ih =>
    intro h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 3 * (m + 2) ≤ n by omega)
    exact p294_step m j hn (ih (by omega))

/-- The inequality between the two integer sums. -/
lemma p294_key (n : ℕ) (hn : 7 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n / 3), (2 * k - 1).choose k * (n - 2 * k).choose k
      ≤ 2 * ∑ k ∈ Finset.Icc 1 (n / 3), (2 * k - 1).choose k * (n - 1 - 2 * k).choose k := by
  rcases Nat.lt_or_ge n 16 with hlt | h16
  · have small : ∀ n ∈ Finset.Icc 7 15,
        ∑ k ∈ Finset.Icc 1 (n / 3), (2 * k - 1).choose k * (n - 2 * k).choose k
          ≤ 2 * ∑ k ∈ Finset.Icc 1 (n / 3), (2 * k - 1).choose k * (n - 1 - 2 * k).choose k := by
      decide +kernel
    exact small n (Finset.mem_Icc.mpr ⟨hn, by omega⟩)
  · have hI := p294_inv n h16 (n / 3 - 1) (by omega)
    have e : n / 3 - 1 + 1 = n / 3 := by omega
    rw [e] at hI
    unfold p294Inv at hI
    have hm : (0 : ℚ) < ((n / 3 : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < n / 3 by omega)
    have hQ : 0 < p294Q (n : ℚ) ((n / 3 : ℕ) : ℚ) := by
      unfold p294Q
      nlinarith [sq_nonneg (8 * (n : ℚ) - 21 * ((n / 3 : ℕ) : ℚ)), mul_pos hm hm]
    have hY0 : 0 ≤ p294Y n (n / 3) := by
      unfold p294Y
      exact mul_nonneg (p294_w_nonneg _) (Nat.cast_nonneg _)
    have hR : 0 ≤ 8 * ((n : ℚ) - 3 * ((n / 3 : ℕ) : ℚ))^2 * p294Y n (n / 3) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hY0
    have hQU : 0 ≤ p294Q (n : ℚ) ((n / 3 : ℕ) : ℚ) * p294U n (n / 3) := le_trans hR hI
    have hU0 : 0 ≤ p294U n (n / 3) := by
      by_contra hneg
      have h5 := mul_neg_of_pos_of_neg hQ (not_le.mp hneg)
      linarith
    have hSX : ∑ k ∈ Finset.Icc 1 (n / 3), p294X n k
        = ((∑ k ∈ Finset.Icc 1 (n / 3), (2 * k - 1).choose k * (n - 2 * k).choose k : ℕ) : ℚ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      unfold p294X w
      exact (Nat.cast_mul _ _).symm
    have hSY : ∑ k ∈ Finset.Icc 1 (n / 3), p294Y n k
        = ((∑ k ∈ Finset.Icc 1 (n / 3), (2 * k - 1).choose k * (n - 1 - 2 * k).choose k : ℕ) : ℚ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      unfold p294Y w
      exact (Nat.cast_mul _ _).symm
    unfold p294U at hU0
    rw [hSX, hSY] at hU0
    have h6 : ((∑ k ∈ Finset.Icc 1 (n / 3), (2 * k - 1).choose k * (n - 2 * k).choose k : ℕ) : ℚ)
        < 2 * ((∑ k ∈ Finset.Icc 1 (n / 3), (2 * k - 1).choose k * (n - 1 - 2 * k).choose k : ℕ) : ℚ)
          + 1 := by linarith
    have h7 : ∑ k ∈ Finset.Icc 1 (n / 3), (2 * k - 1).choose k * (n - 2 * k).choose k
        < 2 * (∑ k ∈ Finset.Icc 1 (n / 3), (2 * k - 1).choose k * (n - 1 - 2 * k).choose k) + 1 := by
      exact_mod_cast h6
    omega

/-- `E` as a quotient of an integer sum. -/
lemma p294_E (m : ℕ) (f : ℕ → ℕ) :
    E m f = ((∑ k ∈ Finset.Icc 1 m, (2 * k - 1).choose k * f k : ℕ) : ℚ)
      / ∑ k ∈ Finset.Icc 1 m, w k := by
  unfold E
  congr 1
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold w
  exact (Nat.cast_mul _ _).symm

end Mo490637Corrected

open OMA.S_mo_490637 Mo490637Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_490637.main := by
  intro n hn
  have hk := p294_key n hn
  rw [p294_E, p294_E, ge_iff_le, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg (fun k _ => p294_w_nonneg k))
  exact_mod_cast hk
