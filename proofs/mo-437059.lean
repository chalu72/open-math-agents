import OMAStatements.S_mo_437059

import Mathlib

/-!
# MO 437059: the quartic root identity, classical and exceptional types

Write p_k = Σ x_i^k. Sums over sign patterns: Σ_ε (c + ε·x)^4 = 2^n (c^4 + 6 c² p_2 + 3 p_2² − 2 p_4) (induction on n),
and the sums twisted by ∏ε of (c + ε·x)^k vanish for k < n; hence for n ≥ 5 the even and the odd half are each
half of the full sum. With quarticD = (4n−16) p_4 + 12 p_2² this gives E₈: 16 p_4 + 12 p_2² + 8 (3 p_2² − 2 p_4) = 36 p_2²,
F₄: 12 p_2² + 2 p_4 + (3 p_2² − 2 p_4) = 15 p_2², and E₇, E₆ after substituting the subspace equations; G₂ by direct
expansion. One weight of nonzero norm pins N. Classical types: test vectors (1,0,…,0), (1,…,1), (1,−1,0,…),
(n−1,−1,…,−1) leave only A₁, A₂, D₄.
-/

namespace Mo437059Corrected
open OMA.S_mo_437059

theorem p489_peel (n : ℕ) (F : (Fin (n + 1) → ℤˣ) → ℝ) :
    ∑ ε, F ε = ∑ ε : Fin n → ℤˣ, (F (Fin.cons 1 ε) + F (Fin.cons (-1) ε)) := by
  calc ∑ ε, F ε = ∑ p : ℤˣ × (Fin n → ℤˣ), F (Fin.consEquiv (fun _ => ℤˣ) p) :=
        (Equiv.sum_comp (Fin.consEquiv (fun _ => ℤˣ)) F).symm
    _ = ∑ a : ℤˣ, ∑ ε : Fin n → ℤˣ, F (Fin.cons a ε) := Fintype.sum_prod_type _
    _ = _ := by
        rw [UnitsInt.univ, Finset.sum_pair (by decide)]
        exact Finset.sum_add_distrib.symm

theorem p489_ss_cons {n : ℕ} (a : ℤˣ) (ε : Fin n → ℤˣ) (x : Fin (n + 1) → ℝ) :
    signSum (Fin.cons a ε) x = ((a : ℤ) : ℝ) * x 0 + signSum ε (fun i => x i.succ) := by
  simp only [signSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem p489_pr_cons {n : ℕ} (a : ℤˣ) (ε : Fin n → ℤˣ) :
    ∏ i, (Fin.cons a ε : Fin (n + 1) → ℤˣ) i = a * ∏ i, ε i := by
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem p489_all (n : ℕ) : ∀ (x : Fin n → ℝ) (c : ℝ),
    ∑ ε : Fin n → ℤˣ, (c + signSum ε x) ^ 4 =
      2 ^ n * (c ^ 4 + 6 * c ^ 2 * (∑ i, x i ^ 2) + 3 * (∑ i, x i ^ 2) ^ 2 - 2 * ∑ i, x i ^ 4) := by
  induction n with
  | zero =>
    intro x c
    simp only [signSum, Finset.univ_eq_empty, Finset.sum_empty, Finset.univ_unique,
      Finset.sum_singleton]
    ring
  | succ n ih =>
    intro x c
    rw [p489_peel]
    have h : ∀ ε : Fin n → ℤˣ, (c + signSum (Fin.cons 1 ε) x) ^ 4 + (c + signSum (Fin.cons (-1) ε) x) ^ 4
        = (c + x 0 + signSum ε (fun i => x i.succ)) ^ 4 + (c - x 0 + signSum ε (fun i => x i.succ)) ^ 4 := by
      intro ε
      rw [p489_ss_cons, p489_ss_cons]
      simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]
      ring
    rw [Finset.sum_congr rfl (fun ε _ => h ε), Finset.sum_add_distrib, ih, ih,
      Fin.sum_univ_succ (fun i => x i ^ 2), Fin.sum_univ_succ (fun i => x i ^ 4)]
    ring

theorem p489_tw_step (n : ℕ) (G : (Fin (n + 1) → ℤˣ) → ℝ) :
    ∑ ε, (((∏ i, ε i : ℤˣ) : ℤ) : ℝ) * G ε =
      ∑ ε : Fin n → ℤˣ, (((∏ i, ε i : ℤˣ) : ℤ) : ℝ) * (G (Fin.cons 1 ε) - G (Fin.cons (-1) ε)) := by
  rw [p489_peel]
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  rw [p489_pr_cons, p489_pr_cons]
  simp only [one_mul, neg_mul, Units.val_neg, Int.cast_neg]
  ring

theorem p489_tw0 (n : ℕ) (hn : 0 < n) : ∑ ε : Fin n → ℤˣ, (((∏ i, ε i : ℤˣ) : ℤ) : ℝ) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := p489_tw_step m (fun _ => 1)
  simp only [mul_one, sub_self, mul_zero, Finset.sum_const_zero] at h
  exact h

theorem p489_tw1 (n : ℕ) (hn : 1 < n) (x : Fin n → ℝ) (c : ℝ) :
    ∑ ε : Fin n → ℤˣ, (((∏ i, ε i : ℤˣ) : ℤ) : ℝ) * (c + signSum ε x) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [p489_tw_step m (fun ε => c + signSum ε x)]
  have h : ∀ ε : Fin m → ℤˣ, (((∏ i, ε i : ℤˣ) : ℤ) : ℝ) *
      ((c + signSum (Fin.cons 1 ε) x) - (c + signSum (Fin.cons (-1) ε) x))
        = (2 * x 0) * (((∏ i, ε i : ℤˣ) : ℤ) : ℝ) := by
    intro ε
    rw [p489_ss_cons, p489_ss_cons]
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]
    ring
  rw [Finset.sum_congr rfl (fun ε _ => h ε), ← Finset.mul_sum, p489_tw0 m (by omega), mul_zero]

theorem p489_tw2 (n : ℕ) (hn : 2 < n) (x : Fin n → ℝ) (c : ℝ) :
    ∑ ε : Fin n → ℤˣ, (((∏ i, ε i : ℤˣ) : ℤ) : ℝ) * (c + signSum ε x) ^ 2 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [p489_tw_step m (fun ε => (c + signSum ε x) ^ 2)]
  have h : ∀ ε : Fin m → ℤˣ, (((∏ i, ε i : ℤˣ) : ℤ) : ℝ) *
      ((c + signSum (Fin.cons 1 ε) x) ^ 2 - (c + signSum (Fin.cons (-1) ε) x) ^ 2)
        = (4 * x 0) * ((((∏ i, ε i : ℤˣ) : ℤ) : ℝ) * (c + signSum ε (fun i => x i.succ))) := by
    intro ε
    rw [p489_ss_cons, p489_ss_cons]
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]
    ring
  rw [Finset.sum_congr rfl (fun ε _ => h ε), ← Finset.mul_sum, p489_tw1 m (by omega), mul_zero]

theorem p489_tw3 (n : ℕ) (hn : 3 < n) (x : Fin n → ℝ) (c : ℝ) :
    ∑ ε : Fin n → ℤˣ, (((∏ i, ε i : ℤˣ) : ℤ) : ℝ) * (c + signSum ε x) ^ 3 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [p489_tw_step m (fun ε => (c + signSum ε x) ^ 3)]
  have h : ∀ ε : Fin m → ℤˣ, (((∏ i, ε i : ℤˣ) : ℤ) : ℝ) *
      ((c + signSum (Fin.cons 1 ε) x) ^ 3 - (c + signSum (Fin.cons (-1) ε) x) ^ 3)
        = (6 * x 0) * ((((∏ i, ε i : ℤˣ) : ℤ) : ℝ) * (c + signSum ε (fun i => x i.succ)) ^ 2)
          + (2 * x 0 ^ 3) * (((∏ i, ε i : ℤˣ) : ℤ) : ℝ) := by
    intro ε
    rw [p489_ss_cons, p489_ss_cons]
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]
    ring
  rw [Finset.sum_congr rfl (fun ε _ => h ε), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    p489_tw2 m (by omega), p489_tw0 m (by omega), mul_zero, mul_zero, add_zero]

theorem p489_tw4 (n : ℕ) (hn : 4 < n) (x : Fin n → ℝ) (c : ℝ) :
    ∑ ε : Fin n → ℤˣ, (((∏ i, ε i : ℤˣ) : ℤ) : ℝ) * (c + signSum ε x) ^ 4 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [p489_tw_step m (fun ε => (c + signSum ε x) ^ 4)]
  have h : ∀ ε : Fin m → ℤˣ, (((∏ i, ε i : ℤˣ) : ℤ) : ℝ) *
      ((c + signSum (Fin.cons 1 ε) x) ^ 4 - (c + signSum (Fin.cons (-1) ε) x) ^ 4)
        = (8 * x 0) * ((((∏ i, ε i : ℤˣ) : ℤ) : ℝ) * (c + signSum ε (fun i => x i.succ)) ^ 3)
          + (8 * x 0 ^ 3) * ((((∏ i, ε i : ℤˣ) : ℤ) : ℝ) * (c + signSum ε (fun i => x i.succ))) := by
    intro ε
    rw [p489_ss_cons, p489_ss_cons]
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]
    ring
  rw [Finset.sum_congr rfl (fun ε _ => h ε), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    p489_tw3 m (by omega), p489_tw1 m (by omega), mul_zero, mul_zero, add_zero]

theorem p489_ite_one (u : ℤˣ) (f : ℝ) :
    (if u = 1 then f else 0) = (1 / 2) * f + (1 / 2) * (((u : ℤ) : ℝ) * f) := by
  rcases Int.units_eq_one_or u with h | h
  · rw [if_pos h, h, Units.val_one, Int.cast_one]; ring
  · rw [if_neg (by rw [h]; decide), h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]; ring

theorem p489_ite_neg (u : ℤˣ) (f : ℝ) :
    (if u = -1 then f else 0) = (1 / 2) * f - (1 / 2) * (((u : ℤ) : ℝ) * f) := by
  rcases Int.units_eq_one_or u with h | h
  · rw [if_neg (by rw [h]; decide), h, Units.val_one, Int.cast_one]; ring
  · rw [if_pos h, h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]; ring

theorem p489_even (n : ℕ) (hn : 4 < n) (x : Fin n → ℝ) (c : ℝ) :
    ∑ ε : Fin n → ℤˣ, (if ∏ i, ε i = 1 then (c + signSum ε x) ^ 4 else 0) =
      2 ^ n * (c ^ 4 + 6 * c ^ 2 * (∑ i, x i ^ 2) + 3 * (∑ i, x i ^ 2) ^ 2 - 2 * ∑ i, x i ^ 4) / 2 := by
  rw [Finset.sum_congr rfl (fun ε _ => p489_ite_one (∏ i, ε i) ((c + signSum ε x) ^ 4)),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p489_all, p489_tw4 n hn]
  ring

theorem p489_odd (n : ℕ) (hn : 4 < n) (x : Fin n → ℝ) (c : ℝ) :
    ∑ ε : Fin n → ℤˣ, (if ∏ i, ε i = -1 then (c + signSum ε x) ^ 4 else 0) =
      2 ^ n * (c ^ 4 + 6 * c ^ 2 * (∑ i, x i ^ 2) + 3 * (∑ i, x i ^ 2) ^ 2 - 2 * ∑ i, x i ^ 4) / 2 := by
  rw [Finset.sum_congr rfl (fun ε _ => p489_ite_neg (∏ i, ε i) ((c + signSum ε x) ^ 4)),
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p489_all, p489_tw4 n hn]
  ring

theorem p489_qA {n : ℕ} (x : Fin n → ℝ) :
    quarticA x = 2 * (n : ℝ) * (∑ i, x i ^ 4) - 8 * ((∑ i, x i ^ 3) * (∑ i, x i)) + 6 * (∑ i, x i ^ 2) ^ 2 := by
  have h : ∀ i j, (x i - x j) ^ 4
      = x i ^ 4 - 4 * (x i ^ 3 * x j) + 6 * (x i ^ 2 * x j ^ 2) - 4 * (x i * x j ^ 3) + x j ^ 4 := by
    intro i j; ring
  simp only [quarticA, h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem p489_qA0 {n : ℕ} (x : Fin n → ℝ) (hs : (∑ i, x i) = 0) :
    quarticA x = 2 * (n : ℝ) * (∑ i, x i ^ 4) + 6 * (∑ i, x i ^ 2) ^ 2 := by
  rw [p489_qA, hs]; ring

theorem p489_qD {n : ℕ} (x : Fin n → ℝ) :
    quarticD x = (4 * (n : ℝ) - 16) * (∑ i, x i ^ 4) + 12 * (∑ i, x i ^ 2) ^ 2 := by
  have h : ∀ i j : Fin n, (if i = j then (0 : ℝ) else (x i + x j) ^ 4 + (x i - x j) ^ 4)
      = (2 * x i ^ 4 + 12 * (x i ^ 2 * x j ^ 2) + 2 * x j ^ 4) - (if i = j then 16 * x i ^ 4 else 0) := by
    intro i j
    split_ifs with hij
    · subst hij; ring
    · ring
  simp only [quarticD, h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

theorem p489_qB {n : ℕ} (x : Fin n → ℝ) :
    quarticB x = (4 * (n : ℝ) - 14) * (∑ i, x i ^ 4) + 12 * (∑ i, x i ^ 2) ^ 2 := by
  rw [quarticB, p489_qD, ← Finset.mul_sum]; ring

theorem p489_qC {n : ℕ} (x : Fin n → ℝ) :
    quarticC x = ((4 * (n : ℝ) + 16) * (∑ i, x i ^ 4) + 12 * (∑ i, x i ^ 2) ^ 2) / 16 := by
  have h : ∑ i, 2 * (2 * x i) ^ 4 = 32 * ∑ i, x i ^ 4 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [quarticC, p489_qD, h]; ring

theorem p489_cons_sum {m : ℕ} (u : ℝ) (y : Fin m → ℝ) (k : ℕ) :
    ∑ i : Fin (m + 1), (Fin.cons u y : Fin (m + 1) → ℝ) i ^ k = u ^ k + ∑ i, y i ^ k := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem p489_cons_sum1 {m : ℕ} (u : ℝ) (y : Fin m → ℝ) :
    ∑ i : Fin (m + 1), (Fin.cons u y : Fin (m + 1) → ℝ) i = u + ∑ i, y i := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem p489_const_sum {m : ℕ} (t : ℝ) : ∑ _i : Fin m, t = (m : ℝ) * t := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem p489_int_add {a b : ℝ} (ha : Integral a) (hb : Integral b) : Integral (a + b) := by
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  exact ⟨p + q, by push_cast; ring⟩

theorem p489_int_sub {a b : ℝ} (ha : Integral a) (hb : Integral b) : Integral (a - b) := by
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  exact ⟨p - q, by push_cast; ring⟩

theorem p489_wD_of_int {n : ℕ} (x : Fin n → ℝ) (h : ∀ i, Integral (x i)) : weightD x :=
  fun i j _ => ⟨p489_int_add (h i) (h j), p489_int_sub (h i) (h j)⟩

theorem p489_wB_of_int {n : ℕ} (x : Fin n → ℝ) (h : ∀ i, Integral (x i)) : weightB x :=
  ⟨p489_wD_of_int x h, fun i => by
    have h2 := p489_int_add (h i) (h i)
    rw [← two_mul] at h2
    exact h2⟩

theorem p489_cons_int {m : ℕ} {u : ℝ} {y : Fin m → ℝ} (hu : Integral u) (hy : ∀ i, Integral (y i)) :
    ∀ i, Integral ((Fin.cons u y : Fin (m + 1) → ℝ) i) := by
  intro i
  refine Fin.cases ?_ ?_ i
  · rw [Fin.cons_zero]; exact hu
  · intro j; rw [Fin.cons_succ]; exact hy j

theorem p489_int_one : Integral 1 := ⟨1, by norm_num⟩
theorem p489_int_zero : Integral 0 := ⟨0, by norm_num⟩
theorem p489_int_neg_one : Integral (-1) := ⟨-1, by norm_num⟩

theorem p489_clsD (n : ℕ) (hn : 4 ≤ n) (N : ℝ) :
    (∀ x : Fin n → ℝ, weightD x → quarticD x = N * squaredNorm x ^ 2) ↔ n = 4 ∧ N = 12 := by
  constructor
  · intro h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := h (Fin.cons 1 (fun _ => 0))
      (p489_wD_of_int _ (p489_cons_int p489_int_one (fun _ => p489_int_zero)))
    have h2 := h (Fin.cons 1 (fun _ => 1))
      (p489_wD_of_int _ (p489_cons_int p489_int_one (fun _ => p489_int_one)))
    rw [p489_qD, squaredNorm, p489_cons_sum, p489_cons_sum, p489_const_sum, p489_const_sum] at h1 h2
    push_cast at h1 h2
    have hN : N = 4 * (m : ℝ) := by linear_combination (-1) * h1
    subst hN
    have h3 : ((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) - 3) = 0 := by linear_combination (-1 / 4) * h2
    have hm : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
    have h4 : (m : ℝ) = 3 := by
      rcases mul_eq_zero.mp h3 with h5 | h5
      · rcases mul_eq_zero.mp h5 with h6 | h6
        · linarith
        · linarith
      · linarith
    have h5 : m = 3 := by exact_mod_cast h4
    subst h5
    exact ⟨rfl, by norm_num⟩
  · rintro ⟨rfl, rfl⟩ x _
    rw [p489_qD, squaredNorm]
    simp only [Nat.cast_ofNat]
    ring

theorem p489_clsB (n : ℕ) (hn : 2 ≤ n) (N : ℝ) :
    ¬ (∀ x : Fin n → ℝ, weightB x → quarticB x = N * squaredNorm x ^ 2) := by
  intro h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := h (Fin.cons 1 (fun _ => 0))
    (p489_wB_of_int _ (p489_cons_int p489_int_one (fun _ => p489_int_zero)))
  have h2 := h (Fin.cons 1 (fun _ => 1))
    (p489_wB_of_int _ (p489_cons_int p489_int_one (fun _ => p489_int_one)))
  rw [p489_qB, squaredNorm, p489_cons_sum, p489_cons_sum, p489_const_sum, p489_const_sum] at h1 h2
  push_cast at h1 h2
  have hN : N = 4 * (m : ℝ) + 2 := by linear_combination (-1) * h1
  subst hN
  have h3 : ((m : ℝ) + 1) * (m : ℝ) * (2 * (m : ℝ)) = ((m : ℝ) + 1) * (m : ℝ) * 5 := by
    linear_combination (-1 / 2) * h2
  have h4 : (m + 1) * m * (2 * m) = (m + 1) * m * 5 := by exact_mod_cast h3
  have h5 : 0 < (m + 1) * m := Nat.mul_pos (by omega) (by omega)
  have h6 := Nat.eq_of_mul_eq_mul_left h5 h4
  omega

theorem p489_clsC (n : ℕ) (hn : 2 ≤ n) (N : ℝ) :
    ¬ (∀ x : Fin n → ℝ, weightC x → quarticC x = N * (squaredNorm x / 2) ^ 2) := by
  intro h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := h (Fin.cons 1 (fun _ => 0)) (p489_cons_int p489_int_one (fun _ => p489_int_zero))
  have h2 := h (Fin.cons 1 (fun _ => 1)) (p489_cons_int p489_int_one (fun _ => p489_int_one))
  rw [p489_qC, squaredNorm, p489_cons_sum, p489_cons_sum, p489_const_sum, p489_const_sum] at h1 h2
  push_cast at h1 h2
  have hN : N = (m : ℝ) + 8 := by linear_combination (-4) * h1
  subst hN
  have h3 : ((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) + 5) = 0 := by linear_combination (-4) * h2
  have hm : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have h4 : 0 < ((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) + 5) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  linarith

theorem p489_clsA (n : ℕ) (hn : 2 ≤ n) (N : ℝ) :
    (∀ x : Fin n → ℝ, weightA x → quarticA x = N * squaredNorm x ^ 2) ↔
      (n = 2 ∧ N = 8) ∨ (n = 3 ∧ N = 9) := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + 1 := ⟨n - 2, by omega⟩
    have hi1 : ∀ i, Integral ((Fin.cons 1 (Fin.cons (-1) (fun _ => 0)) : Fin (k + 1 + 1) → ℝ) i) :=
      p489_cons_int p489_int_one (p489_cons_int p489_int_neg_one (fun _ => p489_int_zero))
    have hs1 : ∑ i, (Fin.cons 1 (Fin.cons (-1) (fun _ => 0)) : Fin (k + 1 + 1) → ℝ) i = 0 := by
      rw [p489_cons_sum1, p489_cons_sum1, p489_const_sum]; ring
    have h1 := h _ ⟨hs1, fun i j => p489_int_sub (hi1 i) (hi1 j)⟩
    have hu : Integral ((k : ℝ) + 1) := ⟨(k : ℤ) + 1, by push_cast; ring⟩
    have hi3 : ∀ i, Integral ((Fin.cons ((k : ℝ) + 1) (fun _ => -1) : Fin (k + 1 + 1) → ℝ) i) :=
      p489_cons_int hu (fun _ => p489_int_neg_one)
    have hs3 : ∑ i, (Fin.cons ((k : ℝ) + 1) (fun _ => -1) : Fin (k + 1 + 1) → ℝ) i = 0 := by
      rw [p489_cons_sum1, p489_const_sum]; push_cast; ring
    have h3 := h _ ⟨hs3, fun i j => p489_int_sub (hi3 i) (hi3 j)⟩
    rw [p489_qA0 _ hs1, squaredNorm, p489_cons_sum, p489_cons_sum, p489_cons_sum, p489_cons_sum,
      p489_const_sum, p489_const_sum] at h1
    rw [p489_qA0 _ hs3, squaredNorm, p489_cons_sum, p489_cons_sum, p489_const_sum, p489_const_sum] at h3
    push_cast at h1 h3
    have hN : N = (k : ℝ) + 8 := by linear_combination (-1 / 4) * h1
    subst hN
    have h5 : ((k : ℝ) + 1) * ((k : ℝ) + 2) ^ 2 * ((k : ℝ) * ((k : ℝ) - 1)) = 0 := by
      linear_combination h3
    have hp : ((k : ℝ) + 1) * ((k : ℝ) + 2) ^ 2 ≠ 0 := by positivity
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h5).resolve_left hp) with h6 | h6
    · have h7 : k = 0 := by exact_mod_cast h6
      subst h7
      exact Or.inl ⟨rfl, by norm_num⟩
    · have h7 : k = 1 := by
        have h8 : (k : ℝ) = 1 := by linarith
        exact_mod_cast h8
      subst h7
      exact Or.inr ⟨rfl, by norm_num⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x ⟨hs, _⟩
    · rw [p489_qA0 x hs, squaredNorm]
      simp only [Fin.sum_univ_two] at hs ⊢
      have h1 : x 1 = -x 0 := by linarith
      rw [h1]
      simp only [Nat.cast_ofNat]
      ring
    · rw [p489_qA0 x hs, squaredNorm]
      simp only [Fin.sum_univ_three] at hs ⊢
      have h1 : x 2 = -x 0 - x 1 := by linarith
      rw [h1]
      simp only [Nat.cast_ofNat]
      ring

theorem p489_classical :
    (∀ n : ℕ, 2 ≤ n → ∀ N : ℝ,
      ((∀ x : Fin n → ℝ, weightA x → quarticA x = N * squaredNorm x ^ 2) ↔
        (n = 2 ∧ N = 8) ∨ (n = 3 ∧ N = 9)) ∧
      ¬ (∀ x : Fin n → ℝ, weightB x → quarticB x = N * squaredNorm x ^ 2) ∧
      ¬ (∀ x : Fin n → ℝ, weightC x → quarticC x = N * (squaredNorm x / 2) ^ 2)) ∧
    (∀ n : ℕ, 4 ≤ n → ∀ N : ℝ,
      (∀ x : Fin n → ℝ, weightD x → quarticD x = N * squaredNorm x ^ 2) ↔
        n = 4 ∧ N = 12) :=
  ⟨fun n hn N => ⟨p489_clsA n hn N, p489_clsB n hn N, p489_clsC n hn N⟩, p489_clsD⟩

theorem p489_split6 (f : Fin 8 → ℝ) :
    ∑ i, f i = (∑ i : Fin 6, f (Fin.castAdd 2 i)) + f 6 + f 7 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl

theorem p489_split5 (f : Fin 8 → ℝ) :
    ∑ i, f i = (∑ i : Fin 5, f (Fin.castAdd 3 i)) + f 5 + f 6 + f 7 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl

theorem p489_idE8 (x : Fin 8 → ℝ) : quarticE8 x = 36 * squaredNorm x ^ 2 := by
  have h : ∀ ε : Fin 8 → ℤˣ, (if ∏ i, ε i = 1 then (signSum ε x / 2) ^ 4 else 0)
      = (1 / 16) * (if ∏ i, ε i = 1 then (0 + signSum ε x) ^ 4 else 0) := by
    intro ε
    split_ifs <;> ring
  rw [quarticE8, p489_qD, Finset.sum_congr rfl (fun ε _ => h ε), ← Finset.mul_sum,
    p489_even 8 (by norm_num), squaredNorm]
  simp only [Nat.cast_ofNat]
  ring

theorem p489_idF4 (x : Fin 4 → ℝ) : quarticF4 x = 15 * squaredNorm x ^ 2 := by
  have h : ∀ ε : Fin 4 → ℤˣ, (signSum ε x / 2) ^ 4 = (1 / 16) * (0 + signSum ε x) ^ 4 := by
    intro ε
    ring
  rw [quarticF4, p489_qB, Finset.sum_congr rfl (fun ε _ => h ε), ← Finset.mul_sum, p489_all, squaredNorm]
  simp only [Nat.cast_ofNat]
  ring

theorem p489_idE7 (x : Fin 8 → ℝ) (h67 : x 6 + x 7 = 0) : quarticE7 x = 24 * squaredNorm x ^ 2 := by
  have h : ∀ ε : Fin 6 → ℤˣ,
      (if ∏ i, ε i = -1 then 2 * ((x 6 - x 7 + signSum ε (firstCoords 2 x)) / 2) ^ 4 else 0)
      = (1 / 8) * (if ∏ i, ε i = -1 then (x 6 - x 7 + signSum ε (firstCoords 2 x)) ^ 4 else 0) := by
    intro ε
    split_ifs <;> ring
  rw [quarticE7, p489_qD, Finset.sum_congr rfl (fun ε _ => h ε), ← Finset.mul_sum,
    p489_odd 6 (by norm_num), squaredNorm, p489_split6 (fun i => x i ^ 2)]
  simp only [firstCoords, Nat.cast_ofNat]
  have h7 : x 7 = -x 6 := by linarith
  rw [h7]
  ring

theorem p489_idE6 (x : Fin 8 → ℝ) (h67 : x 6 + x 7 = 0) (h57 : x 5 + x 7 = 0) :
    quarticE6 x = 18 * squaredNorm x ^ 2 := by
  have h : ∀ ε : Fin 5 → ℤˣ,
      (if ∏ i, ε i = 1 then 2 * ((x 7 - x 6 - x 5 + signSum ε (firstCoords 3 x)) / 2) ^ 4 else 0)
      = (1 / 8) * (if ∏ i, ε i = 1 then (x 7 - x 6 - x 5 + signSum ε (firstCoords 3 x)) ^ 4 else 0) := by
    intro ε
    split_ifs <;> ring
  rw [quarticE6, p489_qD, Finset.sum_congr rfl (fun ε _ => h ε), ← Finset.mul_sum,
    p489_even 5 (by norm_num), squaredNorm, p489_split5 (fun i => x i ^ 2)]
  simp only [firstCoords, Nat.cast_ofNat]
  have h6 : x 6 = -x 7 := by linarith
  have h5 : x 5 = -x 7 := by linarith
  rw [h6, h5]
  ring

theorem p489_idG2 (x : Fin 3 → ℝ) (hs : (∑ i, x i) = 0) :
    quarticG2 x = 10 * (squaredNorm x / 3) ^ 2 := by
  rw [quarticG2, p489_qA0 x hs, squaredNorm]
  simp only [hs, sub_zero]
  simp only [Fin.sum_univ_three] at hs ⊢
  have h2 : x 2 = -x 0 - x 1 := by linarith
  rw [h2]
  simp only [Nat.cast_ofNat]
  ring

theorem p489_pin {q s N N0 : ℝ} (h0 : q = N0 * s ^ 2) (h : q = N * s ^ 2) (hs : s ≠ 0) : N = N0 := by
  have h1 : N * s ^ 2 = N0 * s ^ 2 := by rw [← h, ← h0]
  exact mul_right_cancel₀ (pow_ne_zero 2 hs) h1

theorem p489_norm_ne {n : ℕ} (x : Fin n → ℝ) (j : Fin n) (hj : x j ≠ 0) : squaredNorm x ≠ 0 := by
  have h1 : x j ^ 2 ≤ squaredNorm x :=
    Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
  have h2 : 0 < x j ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj))
  linarith

theorem p489_clE8 : ∀ N : ℝ,
    (∀ x : Fin 8 → ℝ, weightE8 x → quarticE8 x = N * squaredNorm x ^ 2) ↔ N = 36 := by
  intro N
  constructor
  · intro h
    have hw : weightE8 (fun _ => 2) :=
      ⟨fun i j _ => ⟨⟨4, by norm_num⟩, ⟨0, by norm_num⟩⟩, fun ε _ => ⟨∑ i, (ε i : ℤ), by
        simp only [signSum]
        push_cast
        rw [← Finset.sum_mul]
        ring⟩⟩
    exact p489_pin (p489_idE8 _) (h _ hw) (p489_norm_ne _ 0 (by norm_num))
  · rintro rfl x _
    exact p489_idE8 x

theorem p489_clF4 : ∀ N : ℝ,
    (∀ x : Fin 4 → ℝ, weightF4 x → quarticF4 x = N * squaredNorm x ^ 2) ↔ N = 15 := by
  intro N
  constructor
  · intro h
    have hw : weightF4 (fun _ => 2) :=
      ⟨p489_wB_of_int _ (fun _ => ⟨2, by norm_num⟩), fun ε => ⟨2 * ∑ i, (ε i : ℤ), by
        simp only [signSum]
        push_cast
        rw [← Finset.sum_mul]
        ring⟩⟩
    exact p489_pin (p489_idF4 _) (h _ hw) (p489_norm_ne _ 0 (by norm_num))
  · rintro rfl x _
    exact p489_idF4 x

noncomputable def p489_w7 : Fin 8 → ℝ := fun i => if i = 6 then 1 else if i = 7 then -1 else 0

theorem p489_w7_6 : p489_w7 6 = 1 := by
  show (if (6 : Fin 8) = 6 then (1 : ℝ) else if (6 : Fin 8) = 7 then -1 else 0) = 1
  rw [if_pos rfl]

theorem p489_w7_7 : p489_w7 7 = -1 := by
  show (if (7 : Fin 8) = 6 then (1 : ℝ) else if (7 : Fin 8) = 7 then -1 else 0) = -1
  rw [if_neg (by decide), if_pos rfl]

theorem p489_w7_f : firstCoords 2 p489_w7 = fun _ => 0 := by
  funext i
  show (if Fin.castAdd 2 i = (6 : Fin 8) then (1 : ℝ) else if Fin.castAdd 2 i = (7 : Fin 8) then -1 else 0) = 0
  rw [if_neg ((by decide : ∀ i : Fin 6, Fin.castAdd 2 i ≠ (6 : Fin 8)) i),
    if_neg ((by decide : ∀ i : Fin 6, Fin.castAdd 2 i ≠ (7 : Fin 8)) i)]

theorem p489_clE7 : ∀ N : ℝ,
    (∀ x : Fin 8 → ℝ, weightE7 x → quarticE7 x = N * squaredNorm x ^ 2) ↔ N = 24 := by
  intro N
  constructor
  · intro h
    have h0 : p489_w7 6 + p489_w7 7 = 0 := by rw [p489_w7_6, p489_w7_7]; norm_num
    have hw : weightE7 p489_w7 := by
      refine ⟨h0, ?_, ?_, ?_⟩
      · rw [p489_w7_f]; exact p489_wD_of_int _ (fun _ => p489_int_zero)
      · rw [p489_w7_6, p489_w7_7]; exact ⟨2, by norm_num⟩
      · intro ε _
        rw [p489_w7_6, p489_w7_7, p489_w7_f]
        refine ⟨1, ?_⟩
        simp only [signSum, mul_zero, Finset.sum_const_zero]
        norm_num
    exact p489_pin (p489_idE7 _ h0) (h _ hw) (p489_norm_ne _ 6 (by rw [p489_w7_6]; norm_num))
  · rintro rfl x hx
    exact p489_idE7 x hx.1

noncomputable def p489_w6 : Fin 8 → ℝ :=
  fun i => if i = 5 then 2 else if i = 6 then 2 else if i = 7 then -2 else 0

theorem p489_w6_5 : p489_w6 5 = 2 := by
  show (if (5 : Fin 8) = 5 then (2 : ℝ) else if (5 : Fin 8) = 6 then 2 else if (5 : Fin 8) = 7 then -2 else 0) = 2
  rw [if_pos rfl]

theorem p489_w6_6 : p489_w6 6 = 2 := by
  show (if (6 : Fin 8) = 5 then (2 : ℝ) else if (6 : Fin 8) = 6 then 2 else if (6 : Fin 8) = 7 then -2 else 0) = 2
  rw [if_neg (by decide), if_pos rfl]

theorem p489_w6_7 : p489_w6 7 = -2 := by
  show (if (7 : Fin 8) = 5 then (2 : ℝ) else if (7 : Fin 8) = 6 then 2 else if (7 : Fin 8) = 7 then -2 else 0) = -2
  rw [if_neg (by decide), if_neg (by decide), if_pos rfl]

theorem p489_w6_f : firstCoords 3 p489_w6 = fun _ => 0 := by
  funext i
  show (if Fin.castAdd 3 i = (5 : Fin 8) then (2 : ℝ) else if Fin.castAdd 3 i = (6 : Fin 8) then 2
    else if Fin.castAdd 3 i = (7 : Fin 8) then -2 else 0) = 0
  rw [if_neg ((by decide : ∀ i : Fin 5, Fin.castAdd 3 i ≠ (5 : Fin 8)) i),
    if_neg ((by decide : ∀ i : Fin 5, Fin.castAdd 3 i ≠ (6 : Fin 8)) i),
    if_neg ((by decide : ∀ i : Fin 5, Fin.castAdd 3 i ≠ (7 : Fin 8)) i)]

theorem p489_clE6 : ∀ N : ℝ,
    (∀ x : Fin 8 → ℝ, weightE6 x → quarticE6 x = N * squaredNorm x ^ 2) ↔ N = 18 := by
  intro N
  constructor
  · intro h
    have h0 : p489_w6 6 + p489_w6 7 = 0 := by rw [p489_w6_6, p489_w6_7]; norm_num
    have h1 : p489_w6 5 + p489_w6 7 = 0 := by rw [p489_w6_5, p489_w6_7]; norm_num
    have hw : weightE6 p489_w6 := by
      refine ⟨h0, h1, ?_, ?_⟩
      · rw [p489_w6_f]; exact p489_wD_of_int _ (fun _ => p489_int_zero)
      · intro ε _
        rw [p489_w6_5, p489_w6_6, p489_w6_7, p489_w6_f]
        refine ⟨-3, ?_⟩
        simp only [signSum, mul_zero, Finset.sum_const_zero]
        norm_num
    exact p489_pin (p489_idE6 _ h0 h1) (h _ hw) (p489_norm_ne _ 5 (by rw [p489_w6_5]; norm_num))
  · rintro rfl x hx
    exact p489_idE6 x hx.1 hx.2.1

noncomputable def p489_wG : Fin 3 → ℝ := Fin.cons (-1) (Fin.cons 0 (fun _ => 1))

theorem p489_wG_sum : ∑ i, p489_wG i = 0 := by
  unfold p489_wG
  rw [p489_cons_sum1, p489_cons_sum1, p489_const_sum]
  norm_num

theorem p489_wG_int : ∀ i, Integral (p489_wG i) :=
  p489_cons_int p489_int_neg_one (p489_cons_int p489_int_zero (fun _ => p489_int_one))

theorem p489_clG2 : ∀ N : ℝ,
    (∀ x : Fin 3 → ℝ, weightG2 x → quarticG2 x = N * (squaredNorm x / 3) ^ 2) ↔ N = 10 := by
  intro N
  constructor
  · intro h
    have hw : weightG2 p489_wG := by
      refine ⟨⟨p489_wG_sum, fun i j => p489_int_sub (p489_wG_int i) (p489_wG_int j)⟩, fun i => ?_⟩
      rw [p489_wG_sum]
      obtain ⟨z, hz⟩ := p489_wG_int i
      exact ⟨z, by rw [hz]; ring⟩
    have h0 : p489_wG 0 ≠ 0 := by
      unfold p489_wG
      rw [Fin.cons_zero]
      norm_num
    exact p489_pin (p489_idG2 _ p489_wG_sum) (h _ hw)
      (div_ne_zero (p489_norm_ne _ 0 h0) (by norm_num))
  · rintro rfl x hx
    exact p489_idG2 x hx.1.1

end Mo437059Corrected

open OMA.S_mo_437059 Mo437059Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_437059.main := by
  exact ⟨p489_classical, p489_clG2, p489_clF4, p489_clE6, p489_clE7, p489_clE8⟩
