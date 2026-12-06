import OMAStatements.S_oeis_a238879

import Mathlib

/-!
# OEIS A238879: row sums of A238762 are Catalan(n+1) and A002054(n+1)

Even rows are ballot numbers, odd rows are multiples of them; the row sums follow by the hockey-stick identity.
-/

namespace A238879Corrected
open OMA.S_oeis_a238879

/-- One unfolding of the recursion. -/
lemma gb_unf (p q : ℕ) : T p q = if p = 0 ∧ q = 0 then 1
    else if q < p then 0
    else (if _h : 2 ≤ p then T (p - 2) q else 0) +
      q % 2 * (if _h : 1 ≤ p then T (p - 1) (q - 1) else 0) +
      (if _h : 2 ≤ q then T p (q - 2) else 0) := by
  rw [T]

lemma gb_00 : T 0 0 = 1 := by
  rw [gb_unf]
  simp

lemma gb_gt (p q : ℕ) (h : q < p) : T p q = 0 := by
  rw [gb_unf, if_neg (by omega), if_pos h]

/-- `T p q = 0` when `p + q` is odd. -/
lemma gb_par : ∀ N p q : ℕ, p + q = N → (p + q) % 2 = 1 → T p q = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro p q hN hodd
    by_cases hlt : q < p
    · exact gb_gt p q hlt
    · rw [gb_unf, if_neg (by omega), if_neg hlt]
      have A : (if _h : 2 ≤ p then T (p - 2) q else 0) = 0 := by
        split_ifs with h
        · exact ih (p - 2 + q) (by omega) _ _ rfl (by omega)
        · rfl
      have B : (if _h : 1 ≤ p then T (p - 1) (q - 1) else 0) = 0 := by
        split_ifs with h
        · exact ih (p - 1 + (q - 1)) (by omega) _ _ rfl (by omega)
        · rfl
      have C : (if _h : 2 ≤ q then T p (q - 2) else 0) = 0 := by
        split_ifs with h
        · exact ih (p + (q - 2)) (by omega) _ _ rfl (by omega)
        · rfl
      rw [A, B, C]
      simp

lemma gb_E0 (m : ℕ) : T 0 (2 * m) = 1 := by
  induction m with
  | zero => exact gb_00
  | succ m ih =>
    rw [gb_unf 0 (2 * (m + 1)), if_neg (by omega), if_neg (by omega),
      dif_neg (show ¬ 2 ≤ 0 by omega), dif_neg (show ¬ 1 ≤ 0 by omega),
      dif_pos (show 2 ≤ 2 * (m + 1) by omega)]
    have e : 2 * (m + 1) - 2 = 2 * m := by omega
    rw [e, ih, mul_zero]
    norm_num

lemma gb_Erec (m k : ℕ) (h : k ≤ m) :
    T (2 * (k + 1)) (2 * (m + 1)) = T (2 * k) (2 * (m + 1)) + T (2 * (k + 1)) (2 * m) := by
  rw [gb_unf (2 * (k + 1)) (2 * (m + 1)), if_neg (by omega), if_neg (by omega),
    dif_pos (show 2 ≤ 2 * (k + 1) by omega), dif_pos (show 1 ≤ 2 * (k + 1) by omega),
    dif_pos (show 2 ≤ 2 * (m + 1) by omega)]
  have e1 : 2 * (k + 1) - 2 = 2 * k := by omega
  have e2 : 2 * (m + 1) - 2 = 2 * m := by omega
  have e3 : 2 * (m + 1) % 2 = 0 := by omega
  rw [e1, e2, e3, zero_mul, add_zero]

lemma gb_Urec (m k : ℕ) (h : k ≤ m) :
    T (2 * (k + 1) + 1) (2 * (m + 1) + 1) = T (2 * k + 1) (2 * (m + 1) + 1) +
      T (2 * (k + 1)) (2 * (m + 1)) + T (2 * (k + 1) + 1) (2 * m + 1) := by
  rw [gb_unf (2 * (k + 1) + 1) (2 * (m + 1) + 1), if_neg (by omega), if_neg (by omega),
    dif_pos (show 2 ≤ 2 * (k + 1) + 1 by omega), dif_pos (show 1 ≤ 2 * (k + 1) + 1 by omega),
    dif_pos (show 2 ≤ 2 * (m + 1) + 1 by omega)]
  have e1 : 2 * (k + 1) + 1 - 2 = 2 * k + 1 := by omega
  have e2 : 2 * (m + 1) + 1 - 2 = 2 * m + 1 := by omega
  have e3 : (2 * (m + 1) + 1) % 2 = 1 := by omega
  have e4 : 2 * (k + 1) + 1 - 1 = 2 * (k + 1) := by omega
  have e5 : 2 * (m + 1) + 1 - 1 = 2 * (m + 1) := by omega
  rw [e1, e2, e3, e4, e5, one_mul]

lemma gb_11 : T 1 1 = 1 := by
  rw [gb_unf 1 1]
  simp [gb_00]

lemma gb_U0 (m : ℕ) : T 1 (2 * m + 1) = m + 1 := by
  induction m with
  | zero => exact gb_11
  | succ m ih =>
    rw [gb_unf 1 (2 * (m + 1) + 1), if_neg (by omega), if_neg (by omega),
      dif_neg (show ¬ 2 ≤ 1 by omega), dif_pos (show 1 ≤ 1 by omega),
      dif_pos (show 2 ≤ 2 * (m + 1) + 1 by omega)]
    have e2 : 2 * (m + 1) + 1 - 2 = 2 * m + 1 := by omega
    have e3 : (2 * (m + 1) + 1) % 2 = 1 := by omega
    have e5 : 2 * (m + 1) + 1 - 1 = 2 * (m + 1) := by omega
    have e6 : 1 - 1 = 0 := rfl
    rw [e2, e3, e5, e6, gb_E0, ih]
    ring

/-- The odd rows are multiples of the even rows. -/
lemma gb_UE : ∀ m k : ℕ, T (2 * k + 1) (2 * m + 1) = (m + k + 1) * T (2 * k) (2 * m) := by
  intro m
  induction m with
  | zero =>
    intro k
    rcases k with _ | k
    · rw [gb_11, gb_00]
    · rw [gb_gt _ _ (by omega), gb_gt _ _ (by omega), mul_zero]
  | succ m ih =>
    intro k
    induction k with
    | zero =>
      have h := gb_U0 (m + 1)
      have e := gb_E0 (m + 1)
      rw [h, e]
      ring
    | succ k ihk =>
      by_cases hk : k ≤ m
      · rw [gb_Urec m k hk, gb_Erec m k hk, ihk, ih (k + 1)]
        ring
      · rw [gb_gt _ _ (by omega), gb_gt _ _ (by omega), mul_zero]

/-- The even rows are the ballot numbers. -/
lemma gb_Ecl : ∀ m k : ℕ, k ≤ m + 1 →
    T (2 * k) (2 * m) + Nat.choose (m + k) (m + 1) = Nat.choose (m + k) m := by
  intro m
  induction m with
  | zero =>
    intro k hk
    interval_cases k
    · simp [gb_00]
    · rw [gb_gt _ _ (by omega)]
      simp
  | succ m ih =>
    intro k
    induction k with
    | zero =>
      intro _
      have h0 := gb_E0 (m + 1)
      rw [h0]
      simp
    | succ k ihk =>
      intro hk
      by_cases hkm : k ≤ m
      · have h1 := ihk (by omega)
        have h2 := ih (k + 1) (by omega)
        rw [gb_Erec m k hkm]
        have e1 : m + 1 + (k + 1) = m + k + 1 + 1 := by omega
        have e2 : m + 1 + k = m + k + 1 := by omega
        have e3 : m + (k + 1) = m + k + 1 := by omega
        rw [e2] at h1
        rw [e3] at h2
        rw [e1]
        have p1 : Nat.choose (m + k + 1 + 1) (m + 1 + 1) =
            Nat.choose (m + k + 1) (m + 1) + Nat.choose (m + k + 1) (m + 1 + 1) :=
          Nat.choose_succ_succ' (m + k + 1) (m + 1)
        have p2 : Nat.choose (m + k + 1 + 1) (m + 1) =
            Nat.choose (m + k + 1) m + Nat.choose (m + k + 1) (m + 1) :=
          Nat.choose_succ_succ' (m + k + 1) m
        omega
      · have hk' : k = m + 1 := by omega
        subst hk'
        rw [gb_gt _ _ (by omega)]
        have hs := Nat.choose_symm_half (m + 1)
        rw [show m + 1 + (m + 1 + 1) = 2 * (m + 1) + 1 by omega, zero_add]
        exact hs

lemma gb_par_sum (f : ℕ → ℕ) (M : ℕ) : ∑ p ∈ Finset.range (2 * M), f p =
    ∑ k ∈ Finset.range M, f (2 * k) + ∑ k ∈ Finset.range M, f (2 * k + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

lemma gb_par_T (q M : ℕ) : ∑ p ∈ Finset.range (2 * M), T p q =
    ∑ k ∈ Finset.range M, T (2 * k) q + ∑ k ∈ Finset.range M, T (2 * k + 1) q :=
  gb_par_sum (fun p => T p q) M

/-- The hockey stick identity. -/
lemma gb_hock (r s n : ℕ) : ∑ k ∈ Finset.range n, Nat.choose (r + k) s + Nat.choose r (s + 1) =
    Nat.choose (r + n) (s + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have p : Nat.choose (r + n + 1) (s + 1) = Nat.choose (r + n) s + Nat.choose (r + n) (s + 1) :=
      Nat.choose_succ_succ' (r + n) s
    rw [show r + (n + 1) = r + n + 1 by omega]
    omega

lemma gb_a_even (m : ℕ) : a (2 * m) = ∑ k ∈ Finset.range (m + 1), T (2 * k) (2 * m) := by
  unfold a
  rw [Finset.sum_range_succ, gb_par_T, Finset.sum_range_succ]
  have z : ∑ k ∈ Finset.range m, T (2 * k + 1) (2 * m) = 0 :=
    Finset.sum_eq_zero (fun k _ => gb_par _ _ _ rfl (by omega))
  rw [z, add_zero]

lemma gb_a_odd (m : ℕ) : a (2 * m + 1) = ∑ k ∈ Finset.range (m + 1), T (2 * k + 1) (2 * m + 1) := by
  unfold a
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, gb_par_T]
  have z : ∑ k ∈ Finset.range (m + 1), T (2 * k) (2 * m + 1) = 0 :=
    Finset.sum_eq_zero (fun k _ => gb_par _ _ _ rfl (by omega))
  rw [z, zero_add]

lemma gb_mainE (m : ℕ) : a (2 * m) = catalan (m + 1) := by
  rw [gb_a_even]
  have h1 : ∑ k ∈ Finset.range (m + 1), T (2 * k) (2 * m) +
      ∑ k ∈ Finset.range (m + 1), Nat.choose (m + k) (m + 1) =
      ∑ k ∈ Finset.range (m + 1), Nat.choose (m + k) m := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k hk => gb_Ecl m k (by have := Finset.mem_range.mp hk; omega))
  have h2 := gb_hock m m (m + 1)
  have h3 := gb_hock m (m + 1) (m + 1)
  rw [Nat.choose_succ_self] at h2
  rw [Nat.choose_eq_zero_of_lt (show m < m + 1 + 1 by omega)] at h3
  have h4 := Nat.choose_succ_right_eq (m + (m + 1)) (m + 1)
  have e : m + (m + 1) - (m + 1) = m := by omega
  rw [e] at h4
  have h5 := succ_mul_catalan_eq_centralBinom (m + 1)
  have h6 : (m + 1).centralBinom = 2 * Nat.choose (m + (m + 1)) (m + 1) := by
    have hs := Nat.choose_symm_half m
    have p : Nat.choose (2 * m + 1 + 1) (m + 1) = Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) :=
      Nat.choose_succ_succ' (2 * m + 1) m
    show Nat.choose (2 * (m + 1)) (m + 1) = _
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, p,
      show m + (m + 1) = 2 * m + 1 by omega]
    omega
  rw [h6] at h5
  generalize ∑ k ∈ Finset.range (m + 1), T (2 * k) (2 * m) = S at h1 ⊢
  generalize ∑ k ∈ Finset.range (m + 1), Nat.choose (m + k) (m + 1) = S1 at h1 h3
  generalize ∑ k ∈ Finset.range (m + 1), Nat.choose (m + k) m = S2 at h1 h2
  generalize Nat.choose (m + (m + 1)) (m + 1) = c at h2 h4 h5
  generalize Nat.choose (m + (m + 1)) (m + 1 + 1) = d at h3 h4
  generalize catalan (m + 1) = K at h5 ⊢
  have h7 : S + d = c := by omega
  have h8 : (m + 2) * (S + d) = (m + 2) * c := by rw [h7]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < m + 2 by omega)
  linarith

lemma gb_mainO (m : ℕ) : a (2 * m + 1) = A002054 (m + 1) := by
  rw [gb_a_odd]
  have hU : ∀ k ∈ Finset.range (m + 1), T (2 * k + 1) (2 * m + 1) +
      (m + 1 + 1) * Nat.choose (m + 1 + k) (m + 1 + 1) = (m + 1) * Nat.choose (m + 1 + k) (m + 1) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [gb_UE]
    have h := gb_Ecl m k (by omega)
    have q1 : (m + k + 1) * Nat.choose (m + k) m = Nat.choose (m + k + 1) (m + 1) * (m + 1) :=
      Nat.add_one_mul_choose_eq (m + k) m
    have q2 : (m + k + 1) * Nat.choose (m + k) (m + 1) = Nat.choose (m + k + 1) (m + 1 + 1) * (m + 1 + 1) :=
      Nat.add_one_mul_choose_eq (m + k) (m + 1)
    have h' : (m + k + 1) * (T (2 * k) (2 * m) + Nat.choose (m + k) (m + 1)) =
        (m + k + 1) * Nat.choose (m + k) m := by rw [h]
    rw [show m + 1 + k = m + k + 1 by omega]
    linarith
  have hS : ∑ k ∈ Finset.range (m + 1), T (2 * k + 1) (2 * m + 1) +
      (m + 1 + 1) * ∑ k ∈ Finset.range (m + 1), Nat.choose (m + 1 + k) (m + 1 + 1) =
      (m + 1) * ∑ k ∈ Finset.range (m + 1), Nat.choose (m + 1 + k) (m + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hU
  have h2 := gb_hock (m + 1) (m + 1) (m + 1)
  have h3 := gb_hock (m + 1) (m + 1 + 1) (m + 1)
  rw [Nat.choose_succ_self] at h2
  rw [Nat.choose_eq_zero_of_lt (show m + 1 < m + 1 + 1 + 1 by omega)] at h3
  have h4 := Nat.choose_succ_right_eq (m + 1 + (m + 1)) (m + 1 + 1)
  have e : m + 1 + (m + 1) - (m + 1 + 1) = m := by omega
  rw [e] at h4
  have g : A002054 (m + 1) = Nat.choose (m + 1 + (m + 1)) (m + 1 + 1) +
      Nat.choose (m + 1 + (m + 1)) (m + 1 + 1 + 1) := by
    unfold A002054
    rw [show m + 1 - 1 = m by omega,
      Nat.choose_symm_of_eq_add (show 2 * (m + 1) + 1 = m + (m + 1 + 1 + 1) by omega),
      show 2 * (m + 1) + 1 = m + 1 + (m + 1) + 1 by omega]
    exact Nat.choose_succ_succ' (m + 1 + (m + 1)) (m + 1 + 1)
  rw [g]
  generalize ∑ k ∈ Finset.range (m + 1), T (2 * k + 1) (2 * m + 1) = S at hS ⊢
  generalize ∑ k ∈ Finset.range (m + 1), Nat.choose (m + 1 + k) (m + 1 + 1) = S1 at hS h3
  generalize ∑ k ∈ Finset.range (m + 1), Nat.choose (m + 1 + k) (m + 1) = S2 at hS h2
  generalize Nat.choose (m + 1 + (m + 1)) (m + 1 + 1) = x at h2 h4 ⊢
  generalize Nat.choose (m + 1 + (m + 1)) (m + 1 + 1 + 1) = y at h3 h4 ⊢
  have i1 : S1 = y := by omega
  have i2 : S2 = x := by omega
  rw [i1, i2] at hS
  linarith

end A238879Corrected

open OMA.S_oeis_a238879 A238879Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a238879.main := by
  exact ⟨gb_mainE, fun n _ => gb_mainO n⟩

