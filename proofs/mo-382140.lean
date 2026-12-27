import OMAStatements.S_mo_382140

import Mathlib

/-!
# Total variation minimisers are the increments of the taut string

Y = cumulative y, φ(d) = √(1 + d²).

* Existence: the tube is non-empty (it contains Y), closed and bounded, and `length` is continuous, so a
  shortest string in the tube exists.
* φ is strictly convex: for a < b and 0 < e < b - a, φ(a + e) + φ(b - e) < φ(a) + φ(b).
* If s is shortest in the tube and x are its increments, put u_k = s_k - Y_k. Moving one interior node within the
  tube changes two terms of the length; by strict convexity u_k = lam where x jumps up and u_k = -lam where it
  jumps down, i.e. u_k (x_k - x_(k-1)) = lam |x_k - x_(k-1)|. For any z,
  (1/2)(y - z)² - (1/2)(y - x)² ≥ (x - y)(z - x) and x - y is the increment of u with u_0 = u_n = 0; summation by
  parts and |u| ≤ lam give F(z) ≥ F(x). So x minimises F.
* F has at most one minimiser (midpoint inequality).
* Main: (→) the increments of a shortest string minimise F, so they equal x, and cumulative x is that string;
  (←) apply the third point to cumulative x.
-/

namespace Mo382140Corrected
open OMA.S_mo_382140

theorem p414_phi_pos (a : ℝ) : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)

theorem p414_phi_mul (a b : ℝ) (hab : a ≠ b) :
    1 + a * b < Real.sqrt (1 + a ^ 2) * Real.sqrt (1 + b ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  by_cases h : 0 ≤ 1 + a * b
  · rw [Real.lt_sqrt h]
    have h2 : 0 < (a - b) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hab)))
    nlinarith
  · have h3 := Real.sqrt_nonneg ((1 + a ^ 2) * (1 + b ^ 2))
    linarith

theorem p414_phi_strict (a b t : ℝ) (hab : a ≠ b) (h0 : 0 < t) (h1 : t < 1) :
    Real.sqrt (1 + (t * a + (1 - t) * b) ^ 2) <
      t * Real.sqrt (1 + a ^ 2) + (1 - t) * Real.sqrt (1 + b ^ 2) := by
  have hA := p414_phi_pos a
  have hB := p414_phi_pos b
  have hA2 : Real.sqrt (1 + a ^ 2) ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hB2 : Real.sqrt (1 + b ^ 2) ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hm := p414_phi_mul a b hab
  have hpos : 0 < t * Real.sqrt (1 + a ^ 2) + (1 - t) * Real.sqrt (1 + b ^ 2) := by
    have h2 := mul_pos h0 hA
    have h3 := mul_pos (sub_pos.mpr h1) hB
    linarith
  rw [Real.sqrt_lt' hpos]
  have ht : 0 < t * (1 - t) := mul_pos h0 (sub_pos.mpr h1)
  have key : (t * Real.sqrt (1 + a ^ 2) + (1 - t) * Real.sqrt (1 + b ^ 2)) ^ 2 =
      t ^ 2 * Real.sqrt (1 + a ^ 2) ^ 2 + (1 - t) ^ 2 * Real.sqrt (1 + b ^ 2) ^ 2 +
        2 * (t * (1 - t)) * (Real.sqrt (1 + a ^ 2) * Real.sqrt (1 + b ^ 2)) := by ring
  rw [key, hA2, hB2]
  nlinarith [mul_lt_mul_of_pos_left hm ht]

theorem p414_swap (a b e : ℝ) (h0 : 0 < e) (h1 : e < b - a) :
    Real.sqrt (1 + (a + e) ^ 2) + Real.sqrt (1 + (b - e) ^ 2) <
      Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2) := by
  have hba : 0 < b - a := by linarith
  have hab : a ≠ b := ne_of_lt (by linarith)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t * (b - a) = e := ⟨e / (b - a), div_mul_cancel₀ e (ne_of_gt hba)⟩
  have ht0 : 0 < t := by
    by_contra hneg
    have h2 : t * (b - a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hba.le
    linarith
  have ht1 : t < 1 := by
    by_contra hneg
    have h2 : 1 * (b - a) ≤ t * (b - a) := mul_le_mul_of_nonneg_right (not_lt.mp hneg) hba.le
    linarith
  have e1 : (1 - t) * a + (1 - (1 - t)) * b = a + e := by linear_combination ht
  have e2 : t * a + (1 - t) * b = b - e := by linear_combination (-1 : ℝ) * ht
  have s1 := p414_phi_strict a b (1 - t) hab (by linarith) (by linarith)
  have s2 := p414_phi_strict a b t hab ht0 ht1
  rw [e1] at s1
  rw [e2] at s2
  linarith

theorem p414_sum_two (n j : ℕ) (hj : j + 1 < n) (g : ℕ → ℝ)
    (hg : ∀ i, i ≠ j → i ≠ j + 1 → g i = 0) :
    ∑ i ∈ Finset.range n, g i = g j + g (j + 1) := by
  have hsub : ({j, j + 1} : Finset ℕ) ⊆ Finset.range n := by
    intro i hi
    rw [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub, Finset.sum_pair (by omega)]
  intro i _ hi
  rw [Finset.mem_insert, Finset.mem_singleton] at hi
  exact hg i (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h))

theorem p414_perturb (n : ℕ) (C S : ℕ → ℝ) (lam : ℝ)
    (hmin : ∀ R : ℕ → ℝ, R 0 = 0 → R n = C n → (∀ k, k ≤ n → |R k - C k| ≤ lam) →
      ∑ i ∈ Finset.range n, Real.sqrt (1 + (S (i + 1) - S i) ^ 2) ≤
        ∑ i ∈ Finset.range n, Real.sqrt (1 + (R (i + 1) - R i) ^ 2))
    (h0 : S 0 = 0) (hn : S n = C n) (hb : ∀ k, k ≤ n → |S k - C k| ≤ lam)
    (j : ℕ) (hj : j + 1 + 1 ≤ n) (e : ℝ) (he : |S (j + 1) + e - C (j + 1)| ≤ lam) :
    Real.sqrt (1 + (S (j + 1) - S j) ^ 2) + Real.sqrt (1 + (S (j + 1 + 1) - S (j + 1)) ^ 2) ≤
      Real.sqrt (1 + (S (j + 1) + e - S j) ^ 2) +
        Real.sqrt (1 + (S (j + 1 + 1) - (S (j + 1) + e)) ^ 2) := by
  have hu1 : Function.update S (j + 1) (S (j + 1) + e) (j + 1) = S (j + 1) + e :=
    Function.update_self _ _ _
  have hu0 : Function.update S (j + 1) (S (j + 1) + e) j = S j :=
    Function.update_of_ne (show j ≠ j + 1 by omega) _ _
  have hu2 : Function.update S (j + 1) (S (j + 1) + e) (j + 1 + 1) = S (j + 1 + 1) :=
    Function.update_of_ne (show j + 1 + 1 ≠ j + 1 by omega) _ _
  have hR := hmin (Function.update S (j + 1) (S (j + 1) + e))
    (by rw [Function.update_of_ne (show (0 : ℕ) ≠ j + 1 by omega)]; exact h0)
    (by rw [Function.update_of_ne (show n ≠ j + 1 by omega)]; exact hn)
    (by
      intro k hk
      by_cases hkj : k = j + 1
      · rw [hkj, hu1]; exact he
      · rw [Function.update_of_ne hkj]; exact hb k hk)
  have hsum := p414_sum_two n j (by omega)
    (fun i => Real.sqrt (1 + (Function.update S (j + 1) (S (j + 1) + e) (i + 1) -
        Function.update S (j + 1) (S (j + 1) + e) i) ^ 2) -
          Real.sqrt (1 + (S (i + 1) - S i) ^ 2))
    (by
      intro i h1 h2
      show Real.sqrt (1 + (Function.update S (j + 1) (S (j + 1) + e) (i + 1) -
        Function.update S (j + 1) (S (j + 1) + e) i) ^ 2) -
          Real.sqrt (1 + (S (i + 1) - S i) ^ 2) = 0
      rw [Function.update_of_ne (show i + 1 ≠ j + 1 by omega), Function.update_of_ne h2]
      exact sub_self _)
  rw [Finset.sum_sub_distrib] at hsum
  rw [hu1, hu0, hu2] at hsum
  linarith

theorem p414_cert (n : ℕ) (C S : ℕ → ℝ) (lam : ℝ)
    (hmin : ∀ R : ℕ → ℝ, R 0 = 0 → R n = C n → (∀ k, k ≤ n → |R k - C k| ≤ lam) →
      ∑ i ∈ Finset.range n, Real.sqrt (1 + (S (i + 1) - S i) ^ 2) ≤
        ∑ i ∈ Finset.range n, Real.sqrt (1 + (R (i + 1) - R i) ^ 2))
    (h0 : S 0 = 0) (hn : S n = C n) (hb : ∀ k, k ≤ n → |S k - C k| ≤ lam)
    (j : ℕ) (hj : j + 1 + 1 ≤ n) :
    (S (j + 1) - C (j + 1)) * ((S (j + 1 + 1) - S (j + 1)) - (S (j + 1) - S j)) =
      lam * |(S (j + 1 + 1) - S (j + 1)) - (S (j + 1) - S j)| := by
  have hu := abs_le.mp (hb (j + 1) (by omega))
  have hP := p414_perturb n C S lam hmin h0 hn hb j hj
  rcases lt_trichotomy (S (j + 1) - S j) (S (j + 1 + 1) - S (j + 1)) with hlt | heq | hgt
  · rw [abs_of_pos (by linarith)]
    by_cases hu1 : S (j + 1) - C (j + 1) = lam
    · rw [hu1]
    · exfalso
      have hlt' : S (j + 1) - C (j + 1) < lam := lt_of_le_of_ne hu.2 hu1
      obtain ⟨e, he0, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ lam - (S (j + 1) - C (j + 1)) ∧
          e ≤ ((S (j + 1 + 1) - S (j + 1)) - (S (j + 1) - S j)) / 2 :=
        ⟨min (lam - (S (j + 1) - C (j + 1))) (((S (j + 1 + 1) - S (j + 1)) - (S (j + 1) - S j)) / 2),
          lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
      have h1 := hP e (abs_le.mpr ⟨by linarith, by linarith⟩)
      have h2 := p414_swap (S (j + 1) - S j) (S (j + 1 + 1) - S (j + 1)) e he0 (by linarith)
      have e1 : S (j + 1) + e - S j = S (j + 1) - S j + e := by ring
      have e2 : S (j + 1 + 1) - (S (j + 1) + e) = S (j + 1 + 1) - S (j + 1) - e := by ring
      rw [e1, e2] at h1
      linarith
  · have hz : (S (j + 1 + 1) - S (j + 1)) - (S (j + 1) - S j) = 0 := by linarith
    rw [hz, mul_zero, abs_zero, mul_zero]
  · rw [abs_of_neg (by linarith)]
    by_cases hu1 : S (j + 1) - C (j + 1) = -lam
    · rw [hu1]; ring
    · exfalso
      have hlt' : -lam < S (j + 1) - C (j + 1) := lt_of_le_of_ne hu.1 (Ne.symm hu1)
      obtain ⟨e, he0, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ (S (j + 1) - C (j + 1)) + lam ∧
          e ≤ ((S (j + 1) - S j) - (S (j + 1 + 1) - S (j + 1))) / 2 :=
        ⟨min ((S (j + 1) - C (j + 1)) + lam) (((S (j + 1) - S j) - (S (j + 1 + 1) - S (j + 1))) / 2),
          lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
      have h1 := hP (-e) (abs_le.mpr ⟨by linarith, by linarith⟩)
      have h2 := p414_swap (S (j + 1 + 1) - S (j + 1)) (S (j + 1) - S j) e he0 (by linarith)
      have e1 : S (j + 1) + -e - S j = S (j + 1) - S j - e := by ring
      have e2 : S (j + 1 + 1) - (S (j + 1) + -e) = S (j + 1 + 1) - S (j + 1) + e := by ring
      rw [e1, e2] at h1
      linarith

theorem p414_parts (u d : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (u (i + 1) - u i) * d i =
      u (m + 1) * d m - u 0 * d 0 - ∑ j ∈ Finset.range m, u (j + 1) * (d (j + 1) - d j) := by
  induction m with
  | zero => rw [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_range_zero]; ring
  | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

theorem p414_coreN (n : ℕ) (C S Yn Xn : ℕ → ℝ) (lam : ℝ)
    (hmin : ∀ R : ℕ → ℝ, R 0 = 0 → R n = C n → (∀ k, k ≤ n → |R k - C k| ≤ lam) →
      ∑ i ∈ Finset.range n, Real.sqrt (1 + (S (i + 1) - S i) ^ 2) ≤
        ∑ i ∈ Finset.range n, Real.sqrt (1 + (R (i + 1) - R i) ^ 2))
    (hC0 : C 0 = 0) (h0 : S 0 = 0) (hn : S n = C n) (hb : ∀ k, k ≤ n → |S k - C k| ≤ lam)
    (hy : ∀ i, i < n → Yn i = C (i + 1) - C i) (hx : ∀ i, i < n → Xn i = S (i + 1) - S i)
    (Z : ℕ → ℝ) :
    (1 / 2) * ∑ i ∈ Finset.range n, (Yn i - Xn i) ^ 2 +
        lam * ∑ j ∈ Finset.range (n - 1), |Xn (j + 1) - Xn j| ≤
      (1 / 2) * ∑ i ∈ Finset.range n, (Yn i - Z i) ^ 2 +
        lam * ∑ j ∈ Finset.range (n - 1), |Z (j + 1) - Z j| := by
  have hq : ∑ i ∈ Finset.range n, ((S (i + 1) - C (i + 1)) - (S i - C i)) * (Z i - Xn i) ≤
      (1 / 2) * ∑ i ∈ Finset.range n, (Yn i - Z i) ^ 2 -
        (1 / 2) * ∑ i ∈ Finset.range n, (Yn i - Xn i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [hy i hi', hx i hi']
    nlinarith [sq_nonneg (Z i - (S (i + 1) - S i))]
  have hp : ∑ i ∈ Finset.range n, ((S (i + 1) - C (i + 1)) - (S i - C i)) * (Z i - Xn i) =
      -∑ j ∈ Finset.range (n - 1),
        (S (j + 1) - C (j + 1)) * ((Z (j + 1) - Xn (j + 1)) - (Z j - Xn j)) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [Nat.zero_sub, Finset.sum_range_zero, Finset.sum_range_zero, neg_zero]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hpp := p414_parts (fun k => S k - C k) (fun i => Z i - Xn i) m
      rw [Nat.add_sub_cancel, hpp, hn, h0, hC0]
      ring
  have ht : ∑ j ∈ Finset.range (n - 1),
        (S (j + 1) - C (j + 1)) * ((Z (j + 1) - Xn (j + 1)) - (Z j - Xn j)) ≤
      lam * ∑ j ∈ Finset.range (n - 1), |Z (j + 1) - Z j| -
        lam * ∑ j ∈ Finset.range (n - 1), |Xn (j + 1) - Xn j| := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hc := p414_cert n C S lam hmin h0 hn hb j (by omega)
    rw [hx (j + 1) (by omega), hx j (by omega)]
    have hu := hb (j + 1) (by omega)
    have hz : (S (j + 1) - C (j + 1)) * (Z (j + 1) - Z j) ≤ lam * |Z (j + 1) - Z j| :=
      calc (S (j + 1) - C (j + 1)) * (Z (j + 1) - Z j)
          ≤ |(S (j + 1) - C (j + 1)) * (Z (j + 1) - Z j)| := le_abs_self _
        _ = |S (j + 1) - C (j + 1)| * |Z (j + 1) - Z j| := abs_mul _ _
        _ ≤ lam * |Z (j + 1) - Z j| := mul_le_mul_of_nonneg_right hu (abs_nonneg _)
    linarith
  linarith

def p414_ext {m : ℕ} (f : Fin m → ℝ) (i : ℕ) : ℝ := if h : i < m then f ⟨i, h⟩ else 0

theorem p414_ext_val {m : ℕ} (f : Fin m → ℝ) (i : ℕ) (h : i < m) : p414_ext f i = f ⟨i, h⟩ :=
  dif_pos h

theorem p414_ext_fin {m : ℕ} (f : Fin m → ℝ) (k : Fin m) : p414_ext f k.val = f k :=
  dif_pos k.isLt

theorem p414_ext_zero {n : ℕ} (f : Fin (n + 1) → ℝ) : p414_ext f 0 = f 0 := by
  have h := p414_ext_fin f 0
  rw [Fin.val_zero] at h
  exact h

theorem p414_ext_last {n : ℕ} (f : Fin (n + 1) → ℝ) : p414_ext f n = f (Fin.last n) :=
  p414_ext_fin f (Fin.last n)

theorem p414_cum_zero {n : ℕ} (x : Fin n → ℝ) : OMA.S_mo_382140.cumulative x 0 = 0 := by
  unfold OMA.S_mo_382140.cumulative
  apply Finset.sum_eq_zero
  intro i _
  rw [Fin.val_zero]
  exact if_neg (Nat.not_lt_zero _)

theorem p414_cum_succ {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    OMA.S_mo_382140.cumulative x i.succ = OMA.S_mo_382140.cumulative x i.castSucc + x i := by
  unfold OMA.S_mo_382140.cumulative
  have h : ∀ j : Fin n, (if j.val < i.succ.val then x j else 0) =
      (if j.val < i.castSucc.val then x j else 0) + (if j = i then x j else 0) := by
    intro j
    rw [Fin.val_succ, Fin.val_castSucc]
    by_cases h1 : j.val < i.val
    · have h2 : j ≠ i := fun h => absurd (congrArg Fin.val h) (by omega)
      rw [if_pos h1, if_pos (show j.val < i.val + 1 by omega), if_neg h2, add_zero]
    · by_cases h2 : j = i
      · rw [if_neg h1, if_pos (show j.val < i.val + 1 by rw [h2]; omega), if_pos h2, zero_add]
      · have h3 : j.val ≠ i.val := fun h => h2 (Fin.ext h)
        rw [if_neg h1, if_neg (show ¬ j.val < i.val + 1 by omega), if_neg h2, add_zero]
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_add_distrib, Fintype.sum_ite_eq']

theorem p414_diff_cum {n : ℕ} (x : Fin n → ℝ) :
    (fun i : Fin n => OMA.S_mo_382140.cumulative x i.succ -
      OMA.S_mo_382140.cumulative x i.castSucc) = x := by
  funext i
  rw [p414_cum_succ]
  ring

theorem p414_cum_diff {n : ℕ} (s : Fin (n + 1) → ℝ) (h0 : s 0 = 0) :
    OMA.S_mo_382140.cumulative (fun i : Fin n => s i.succ - s i.castSucc) = s := by
  funext k
  induction k using Fin.induction with
  | zero => rw [p414_cum_zero, h0]
  | succ i ih => rw [p414_cum_succ, ih]; ring

theorem p414_len_ext {n : ℕ} (s : Fin (n + 1) → ℝ) :
    OMA.S_mo_382140.length s =
      ∑ i ∈ Finset.range n, Real.sqrt (1 + (p414_ext s (i + 1) - p414_ext s i) ^ 2) := by
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => Real.sqrt (1 + (p414_ext s (i + 1) - p414_ext s i) ^ 2)) n]
  unfold OMA.S_mo_382140.length
  apply Finset.sum_congr rfl
  intro i _
  have e1 : p414_ext s (i.val + 1) = s i.succ := p414_ext_fin s i.succ
  have e2 : p414_ext s i.val = s i.castSucc := p414_ext_fin s i.castSucc
  rw [e1, e2]

theorem p414_tv_ext {n : ℕ} (y x : Fin n → ℝ) (lam : ℝ) :
    OMA.S_mo_382140.tvObjective y x lam =
      (1 / 2) * ∑ i ∈ Finset.range n, (p414_ext y i - p414_ext x i) ^ 2 +
        lam * ∑ j ∈ Finset.range (n - 1), |p414_ext x (j + 1) - p414_ext x j| := by
  have h1 : ∑ i ∈ Finset.range n, (p414_ext y i - p414_ext x i) ^ 2 =
      ∑ i : Fin n, (y i - x i) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (p414_ext y i - p414_ext x i) ^ 2) n]
    apply Finset.sum_congr rfl
    intro i _
    rw [p414_ext_fin y i, p414_ext_fin x i]
  have h2 : ∑ j ∈ Finset.range (n - 1), |p414_ext x (j + 1) - p414_ext x j| =
      ∑ i : Fin (n - 1), |x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩| := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => |p414_ext x (j + 1) - p414_ext x j|) (n - 1)]
    apply Finset.sum_congr rfl
    intro i _
    rw [p414_ext_val x (i.val + 1) (by omega), p414_ext_val x i.val (by omega)]
  rw [h1, h2]
  rfl

theorem p414_coreFin (n : ℕ) (y : Fin n → ℝ) (lam : ℝ) (s : Fin (n + 1) → ℝ)
    (hs : OMA.S_mo_382140.tube y lam s)
    (hmin : ∀ r, OMA.S_mo_382140.tube y lam r →
      OMA.S_mo_382140.length s ≤ OMA.S_mo_382140.length r) (z : Fin n → ℝ) :
    OMA.S_mo_382140.tvObjective y (fun i => s i.succ - s i.castSucc) lam ≤
      OMA.S_mo_382140.tvObjective y z lam := by
  rw [p414_tv_ext, p414_tv_ext]
  obtain ⟨hs0, hsn, hsb⟩ := hs
  refine p414_coreN n (p414_ext (OMA.S_mo_382140.cumulative y)) (p414_ext s) (p414_ext y)
    (p414_ext (fun i => s i.succ - s i.castSucc)) lam ?_ ?_ ?_ ?_ ?_ ?_ ?_ (p414_ext z)
  · intro R hR0 hRn hRb
    have hr : OMA.S_mo_382140.tube y lam (fun k : Fin (n + 1) => R k.val) := by
      refine ⟨?_, ?_, ?_⟩
      · show R (0 : Fin (n + 1)).val = 0
        rw [Fin.val_zero]
        exact hR0
      · show R n = OMA.S_mo_382140.cumulative y (Fin.last n)
        rw [hRn, p414_ext_last]
      · intro k
        have h := hRb k.val (by omega)
        rw [p414_ext_fin] at h
        exact h
    have hl := hmin _ hr
    rw [p414_len_ext, p414_len_ext] at hl
    refine le_trans hl (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [p414_ext_val (fun k : Fin (n + 1) => R k.val) (i + 1) (by omega),
      p414_ext_val (fun k : Fin (n + 1) => R k.val) i (by omega)]
  · rw [p414_ext_zero]
    exact p414_cum_zero y
  · rw [p414_ext_zero]
    exact hs0
  · rw [p414_ext_last, p414_ext_last]
    exact hsn
  · intro k hk
    have h := hsb ⟨k, by omega⟩
    rw [p414_ext_val s k (by omega), p414_ext_val (OMA.S_mo_382140.cumulative y) k (by omega)]
    exact h
  · intro i hi
    have h := p414_cum_succ y ⟨i, hi⟩
    have e1 : p414_ext (OMA.S_mo_382140.cumulative y) (i + 1) =
        OMA.S_mo_382140.cumulative y (Fin.succ ⟨i, hi⟩) :=
      p414_ext_fin (OMA.S_mo_382140.cumulative y) (Fin.succ ⟨i, hi⟩)
    have e2 : p414_ext (OMA.S_mo_382140.cumulative y) i =
        OMA.S_mo_382140.cumulative y (Fin.castSucc ⟨i, hi⟩) :=
      p414_ext_fin (OMA.S_mo_382140.cumulative y) (Fin.castSucc ⟨i, hi⟩)
    rw [e1, e2, h, p414_ext_val y i hi]
    ring
  · intro i hi
    have e1 : p414_ext s (i + 1) = s (Fin.succ ⟨i, hi⟩) := p414_ext_fin s (Fin.succ ⟨i, hi⟩)
    have e2 : p414_ext s i = s (Fin.castSucc ⟨i, hi⟩) := p414_ext_fin s (Fin.castSucc ⟨i, hi⟩)
    rw [e1, e2, p414_ext_val (fun i : Fin n => s i.succ - s i.castSucc) i hi]

theorem p414_exists (n : ℕ) (y : Fin n → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ s, OMA.S_mo_382140.tube y lam s ∧ ∀ r, OMA.S_mo_382140.tube y lam r →
      OMA.S_mo_382140.length s ≤ OMA.S_mo_382140.length r := by
  have hne : ({s | OMA.S_mo_382140.tube y lam s} : Set (Fin (n + 1) → ℝ)).Nonempty := by
    refine ⟨OMA.S_mo_382140.cumulative y, p414_cum_zero y, rfl, ?_⟩
    intro k
    rw [sub_self, abs_zero]
    exact hlam
  have hcl : IsClosed ({s | OMA.S_mo_382140.tube y lam s} : Set (Fin (n + 1) → ℝ)) := by
    have h1 : IsClosed {s : Fin (n + 1) → ℝ | s 0 = 0} :=
      isClosed_eq (continuous_apply 0) continuous_const
    have h2 : IsClosed {s : Fin (n + 1) → ℝ |
        s (Fin.last n) = OMA.S_mo_382140.cumulative y (Fin.last n)} :=
      isClosed_eq (continuous_apply _) continuous_const
    have h3 : IsClosed {s : Fin (n + 1) → ℝ |
        ∀ k, |s k - OMA.S_mo_382140.cumulative y k| ≤ lam} := by
      have e : {s : Fin (n + 1) → ℝ | ∀ k, |s k - OMA.S_mo_382140.cumulative y k| ≤ lam} =
          ⋂ k, {s : Fin (n + 1) → ℝ | |s k - OMA.S_mo_382140.cumulative y k| ≤ lam} := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rw [e]
      exact isClosed_iInter (fun k => isClosed_le (by fun_prop) continuous_const)
    exact h1.inter (h2.inter h3)
  have hcomp : IsCompact ({s | OMA.S_mo_382140.tube y lam s} : Set (Fin (n + 1) → ℝ)) := by
    have hbox : IsCompact (Set.Icc (fun k => OMA.S_mo_382140.cumulative y k - lam)
        (fun k => OMA.S_mo_382140.cumulative y k + lam)) := isCompact_Icc
    apply hbox.of_isClosed_subset hcl
    intro s hs
    rw [Set.mem_Icc]
    constructor
    · intro k
      have h := abs_le.mp (hs.2.2 k)
      show OMA.S_mo_382140.cumulative y k - lam ≤ s k
      linarith
    · intro k
      have h := abs_le.mp (hs.2.2 k)
      show s k ≤ OMA.S_mo_382140.cumulative y k + lam
      linarith
  have hcont : ContinuousOn (fun s : Fin (n + 1) → ℝ => OMA.S_mo_382140.length s)
      {s | OMA.S_mo_382140.tube y lam s} := by
    apply Continuous.continuousOn
    show Continuous (fun s : Fin (n + 1) → ℝ =>
      ∑ i : Fin n, Real.sqrt (1 + (s i.succ - s i.castSucc) ^ 2))
    fun_prop
  obtain ⟨s, hs, hmin⟩ := hcomp.exists_isMinOn hne hcont
  exact ⟨s, hs, fun r hr => (isMinOn_iff.mp hmin) r hr⟩

theorem p414_absmid (a a' b b' : ℝ) :
    |(a + a') / 2 - (b + b') / 2| ≤ (1 / 2) * |a - b| + (1 / 2) * |a' - b'| := by
  have h1 := neg_abs_le (a - b)
  have h2 := le_abs_self (a - b)
  have h3 := neg_abs_le (a' - b')
  have h4 := le_abs_self (a' - b')
  rw [abs_le]
  constructor <;> linarith

theorem p414_unique (n : ℕ) (y x x' : Fin n → ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (h1 : ∀ z, OMA.S_mo_382140.tvObjective y x lam ≤ OMA.S_mo_382140.tvObjective y z lam)
    (h2 : ∀ z, OMA.S_mo_382140.tvObjective y x' lam ≤ OMA.S_mo_382140.tvObjective y z lam) :
    x = x' := by
  have hm1 := h1 (fun i => (x i + x' i) / 2)
  have hm2 := h2 (fun i => (x i + x' i) / 2)
  unfold OMA.S_mo_382140.tvObjective at hm1 hm2
  have hsq : ∑ i, (y i - (x i + x' i) / 2) ^ 2 =
      (1 / 2) * ∑ i, (y i - x i) ^ 2 + (1 / 2) * ∑ i, (y i - x' i) ^ 2 -
        (1 / 4) * ∑ i, (x i - x' i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have htv : ∑ i : Fin (n - 1), |(x ⟨i.val + 1, by omega⟩ + x' ⟨i.val + 1, by omega⟩) / 2 -
        (x ⟨i.val, by omega⟩ + x' ⟨i.val, by omega⟩) / 2| ≤
      (1 / 2) * ∑ i : Fin (n - 1), |x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩| +
        (1 / 2) * ∑ i : Fin (n - 1), |x' ⟨i.val + 1, by omega⟩ - x' ⟨i.val, by omega⟩| := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact p414_absmid _ _ _ _
  have htv' := mul_le_mul_of_nonneg_left htv hlam
  have hsum : ∑ i, (x i - x' i) ^ 2 ≤ 0 := by linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i - x' i))).mp
    (le_antisymm hsum (Finset.sum_nonneg (fun i _ => sq_nonneg (x i - x' i))))
  funext i
  have h3 : x i - x' i = 0 := (pow_eq_zero_iff two_ne_zero).mp (hz i (Finset.mem_univ i))
  exact sub_eq_zero.mp h3

end Mo382140Corrected

open OMA.S_mo_382140 Mo382140Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_382140.main := by
  intro n y x lam hlam
  constructor
  · intro hx
    obtain ⟨s, hs, hmin⟩ := p414_exists n y lam hlam
    have hx' := p414_coreFin n y lam s hs hmin
    have he := p414_unique n y x _ lam hlam hx hx'
    have hc : OMA.S_mo_382140.cumulative x = s := by
      rw [he]
      exact p414_cum_diff s hs.1
    rw [hc]
    exact ⟨hs, hmin⟩
  · rintro ⟨hs, hmin⟩ z
    have h := p414_coreFin n y lam (OMA.S_mo_382140.cumulative x) hs hmin z
    rw [p414_diff_cum] at h
    exact h
