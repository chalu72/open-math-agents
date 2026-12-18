import OMAStatements.S_oeis_a105183

import Mathlib

/-!
# A105183: McGarvey's expansion in powers of d = c^(2^(n+2))

With b = a + 1/2 the recurrence is b(n+1) = b(n)^2 + 5/4; c is the limit of b(n)^(1/2^(n+2)), the
coefficients solve F(d^2) = F(d)^2 + 5/4 formally, and the remainder is bounded by a bootstrap.
-/

namespace A105183Corrected
open OMA.S_oeis_a105183 Filter
open scoped Topology

theorem p144_w1 : 2 * decimalDigits ^ 1024 ≤ (2 * a 8 + 1) * 10 ^ (102 * 1024) := by
  decide +kernel

theorem p144_w2 : (2 * a 8 + 3) * 10 ^ (102 * 1024) < 2 * (decimalDigits + 1) ^ 1024 := by
  decide +kernel

noncomputable def p144b (n : ℕ) : ℝ := (a n : ℝ) + 1 / 2

theorem p144_a_ge (n : ℕ) : n + 2 ≤ a n := by
  induction n with
  | zero => show 0 + 2 ≤ 2; omega
  | succ n ih =>
    show n + 1 + 2 ≤ 1 + a n * (a n + 1)
    nlinarith

theorem p144_b_succ (n : ℕ) : p144b (n + 1) = p144b n ^ 2 + 5 / 4 := by
  have h : (a (n + 1) : ℝ) = 1 + (a n : ℝ) * ((a n : ℝ) + 1) := by
    rw [show a (n + 1) = 1 + a n * (a n + 1) from rfl]
    push_cast
    ring
  unfold p144b
  rw [h]
  ring

theorem p144_b_ge (n : ℕ) : (n : ℝ) + 5 / 2 ≤ p144b n := by
  have h := p144_a_ge n
  have h' : ((n + 2 : ℕ) : ℝ) ≤ (a n : ℝ) := by exact_mod_cast h
  push_cast at h'
  unfold p144b
  linarith

theorem p144_const : ∃ c : ℝ, 0 ≤ c ∧
    ∀ n : ℕ, p144b n ≤ c ^ (2 ^ (n + 2)) ∧ c ^ (2 ^ (n + 2)) ≤ p144b n + 1 := by
  have hb0 : ∀ n, 0 ≤ p144b n := fun n => by
    have h1 := p144_b_ge n
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hN : ∀ n : ℕ, (2 ^ (n + 2) : ℕ) ≠ 0 := fun n => pow_ne_zero _ (by norm_num)
  obtain ⟨u, hu_def⟩ : ∃ u : ℕ → ℝ, u = fun n => p144b n ^ (((2 ^ (n + 2) : ℕ) : ℝ)⁻¹) := ⟨_, rfl⟩
  obtain ⟨w, hw_def⟩ : ∃ w : ℕ → ℝ,
      w = fun n => (p144b n + 1) ^ (((2 ^ (n + 2) : ℕ) : ℝ)⁻¹) := ⟨_, rfl⟩
  have hu : ∀ n, u n ^ (2 ^ (n + 2)) = p144b n := fun n => by
    rw [hu_def]
    exact Real.rpow_inv_natCast_pow (hb0 n) (hN n)
  have hw : ∀ n, w n ^ (2 ^ (n + 2)) = p144b n + 1 := fun n => by
    rw [hw_def]
    exact Real.rpow_inv_natCast_pow (by linarith [hb0 n]) (hN n)
  have hu0 : ∀ n, 0 ≤ u n := fun n => by
    rw [hu_def]
    exact Real.rpow_nonneg (hb0 n) _
  have hw0 : ∀ n, 0 ≤ w n := fun n => by
    rw [hw_def]
    exact Real.rpow_nonneg (by linarith [hb0 n]) _
  have hsq : ∀ (x : ℝ) (n : ℕ), x ^ (2 ^ (n + 1 + 2)) = (x ^ (2 ^ (n + 2))) ^ 2 := by
    intro x n
    rw [← pow_mul]
    congr 1
  have hmono : Monotone u := by
    refine monotone_nat_of_le_succ (fun n => ?_)
    refine (pow_le_pow_iff_left₀ (hu0 n) (hu0 (n + 1)) (hN (n + 1))).mp ?_
    rw [hsq (u n) n, hu n, hu (n + 1), p144_b_succ]
    linarith
  have hanti : Antitone w := by
    refine antitone_nat_of_succ_le (fun n => ?_)
    refine (pow_le_pow_iff_left₀ (hw0 (n + 1)) (hw0 n) (hN (n + 1))).mp ?_
    rw [hsq (w n) n, hw n, hw (n + 1), p144_b_succ]
    nlinarith [p144_b_ge n, hb0 n]
  have huw : ∀ n, u n ≤ w n := fun n =>
    (pow_le_pow_iff_left₀ (hu0 n) (hw0 n) (hN n)).mp (by rw [hu n, hw n]; linarith)
  have hall : ∀ m n, u m ≤ w n := by
    intro m n
    rcases le_total m n with h | h
    · exact (hmono h).trans (huw n)
    · exact (huw m).trans (hanti h)
  have hbdd : BddAbove (Set.range u) := ⟨w 0, by rintro _ ⟨m, rfl⟩; exact hall m 0⟩
  have hc0 : 0 ≤ ⨆ n, u n := (hu0 0).trans (le_ciSup hbdd 0)
  refine ⟨⨆ n, u n, hc0, fun n => ⟨?_, ?_⟩⟩
  · rw [← hu n]
    exact pow_le_pow_left₀ (hu0 n) (le_ciSup hbdd n) _
  · rw [← hw n]
    exact pow_le_pow_left₀ hc0 (ciSup_le (fun m => hall m n)) _

theorem p144_win_lo (c : ℝ) (hc0 : 0 ≤ c) (h : p144b 8 ≤ c ^ 1024) :
    (decimalDigits : ℝ) / 10 ^ 102 ≤ c := by
  have h' : (2 : ℝ) * (decimalDigits : ℝ) ^ 1024 ≤ (2 * (a 8 : ℝ) + 1) * (10 : ℝ) ^ (102 * 1024) := by
    exact_mod_cast p144_w1
  rw [pow_mul] at h'
  refine (pow_le_pow_iff_left₀ (by positivity) hc0 (by norm_num : (1024 : ℕ) ≠ 0)).mp ?_
  rw [div_pow, div_le_iff₀ (by positivity)]
  have hP0 : (0 : ℝ) < ((10 : ℝ) ^ 102) ^ 1024 := by positivity
  unfold p144b at h
  generalize ((10 : ℝ) ^ 102) ^ 1024 = P at h' hP0 ⊢
  generalize (decimalDigits : ℝ) ^ 1024 = X at h' ⊢
  have h2 := mul_le_mul_of_nonneg_right h hP0.le
  linarith

theorem p144_win_hi (c : ℝ) (_hc0 : 0 ≤ c) (h : c ^ 1024 ≤ p144b 8 + 1) :
    c < ((decimalDigits : ℝ) + 1) / 10 ^ 102 := by
  have h' : (2 * (a 8 : ℝ) + 3) * (10 : ℝ) ^ (102 * 1024) < 2 * ((decimalDigits : ℝ) + 1) ^ 1024 := by
    exact_mod_cast p144_w2
  rw [pow_mul] at h'
  refine lt_of_pow_lt_pow_left₀ 1024 (by positivity) ?_
  rw [div_pow, lt_div_iff₀ (by positivity)]
  have hP0 : (0 : ℝ) < ((10 : ℝ) ^ 102) ^ 1024 := by positivity
  unfold p144b at h
  generalize ((10 : ℝ) ^ 102) ^ 1024 = P at h' hP0 ⊢
  generalize ((decimalDigits : ℝ) + 1) ^ 1024 = X at h' ⊢
  have h2 := mul_le_mul_of_nonneg_right h hP0.le
  linarith

noncomputable def p144cf : ℕ → ℝ
  | 0 => 5 / 8
  | m + 1 => ((∑ i : Fin (m + 1), p144cf i * p144cf (m - i)) +
      (if 2 ∣ m then p144cf (m / 2) else 0)) / 2
decreasing_by
  all_goals first
    | omega

theorem p144cf_zero : p144cf 0 = 5 / 8 := by
  rw [p144cf]

theorem p144cf_succ (m : ℕ) : p144cf (m + 1) =
    ((∑ i ∈ Finset.range (m + 1), p144cf i * p144cf (m - i)) +
      (if 2 ∣ m then p144cf (m / 2) else 0)) / 2 := by
  conv_lhs => rw [p144cf]
  rw [Fin.sum_univ_eq_sum_range (fun i => p144cf i * p144cf (m - i)) (m + 1)]

theorem p144cf_anti (m : ℕ) : 2 * p144cf (m + 1) =
    (∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, p144cf x.1 * p144cf x.2) +
      (if 2 ∣ m then p144cf (m / 2) else 0) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, p144cf_succ]
  ring

theorem p144cf_vals : p144cf 0 = 5 / 2 ^ 3 ∧ p144cf 1 = 65 / 2 ^ 7 ∧ p144cf 2 = 650 / 2 ^ 11 ∧
    p144cf 3 = 19045 / 2 ^ 15 ∧ p144cf 4 = 274950 / 2 ^ 19 ∧ p144cf 5 = 6979050 / 2 ^ 23 ∧
    p144cf 6 = 130292500 / 2 ^ 27 := by
  have h0 : p144cf 0 = 5 / 2 ^ 3 := by rw [p144cf_zero]; norm_num
  have h1 : p144cf 1 = 65 / 2 ^ 7 := by
    rw [p144cf_succ]
    norm_num [Finset.sum_range_succ, h0]
  have h2 : p144cf 2 = 650 / 2 ^ 11 := by
    rw [p144cf_succ]
    norm_num [Finset.sum_range_succ, h0, h1]
  have h3 : p144cf 3 = 19045 / 2 ^ 15 := by
    rw [p144cf_succ]
    norm_num [Finset.sum_range_succ, h0, h1, h2]
  have h4 : p144cf 4 = 274950 / 2 ^ 19 := by
    rw [p144cf_succ]
    norm_num [Finset.sum_range_succ, h0, h1, h2, h3]
  have h5 : p144cf 5 = 6979050 / 2 ^ 23 := by
    rw [p144cf_succ]
    norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4]
  have h6 : p144cf 6 = 130292500 / 2 ^ 27 := by
    rw [p144cf_succ]
    norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5]
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

noncomputable def p144q (K : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range K, Polynomial.C (p144cf j) * Polynomial.X ^ j

noncomputable def p144EP (K : ℕ) : Polynomial ℝ :=
  Polynomial.C 2 * p144q K - Polynomial.X * Polynomial.expand ℝ 2 (p144q K)
    - Polynomial.X * (p144q K * p144q K) - Polynomial.C (5 / 4)

theorem p144q_coeff (K n : ℕ) : (p144q K).coeff n = if n < K then p144cf n else 0 := by
  unfold p144q
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]

theorem p144EP_eval (K : ℕ) (y : ℝ) : (p144EP K).eval y =
    2 * (p144q K).eval y - y * (p144q K).eval (y ^ 2)
      - y * ((p144q K).eval y * (p144q K).eval y) - 5 / 4 := by
  simp only [p144EP, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.expand_eval]

theorem p144EP_coeff (K n : ℕ) (hn : n < K) : (p144EP K).coeff n = 0 := by
  unfold p144EP
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_C]
  rcases n with _ | m
  · rw [Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_mul_zero, p144q_coeff, if_pos hn,
      p144cf_zero, if_pos rfl]
    norm_num
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_expand (by norm_num),
      Polynomial.coeff_mul, p144q_coeff, if_pos hn, if_neg (Nat.succ_ne_zero m)]
    have hs : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, (p144q K).coeff x.1 * (p144q K).coeff x.2
        = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, p144cf x.1 * p144cf x.2 := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [p144q_coeff, p144q_coeff, if_pos (by omega), if_pos (by omega)]
    have he : (if 2 ∣ m then (p144q K).coeff (m / 2) else 0)
        = if 2 ∣ m then p144cf (m / 2) else 0 := by
      split_ifs
      · rw [p144q_coeff, if_pos (by omega)]
      · rfl
    rw [hs, he, p144cf_anti]
    ring

theorem p144_poly_bdd (P : Polynomial ℝ) :
    ∃ M : ℝ, ∀ y : ℝ, 0 ≤ y → y ≤ 1 → |P.eval y| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    P.continuous.continuousOn
  refine ⟨M, fun y h0 h1 => ?_⟩
  have h := hM y ⟨h0, h1⟩
  rwa [Real.norm_eq_abs] at h

theorem p144_E_bdd (K : ℕ) :
    ∃ M : ℝ, ∀ d : ℝ, 1 ≤ d → |(p144EP K).eval (d ^ 2)⁻¹| * d ^ (2 * K) ≤ M := by
  obtain ⟨S, hS⟩ := Polynomial.X_pow_dvd_iff.mpr (fun n hn => p144EP_coeff K n hn)
  obtain ⟨M, hM⟩ := p144_poly_bdd S
  refine ⟨M, fun d hd => ?_⟩
  have hd0 : 0 < d := by linarith
  have hy0 : 0 ≤ (d ^ 2)⁻¹ := by positivity
  have hy1 : (d ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  rw [hS, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, abs_mul,
    abs_of_nonneg (pow_nonneg hy0 K)]
  have hk : ((d ^ 2)⁻¹) ^ K * d ^ (2 * K) = 1 := by
    rw [inv_pow, ← pow_mul]
    exact inv_mul_cancel₀ (by positivity)
  calc (d ^ 2)⁻¹ ^ K * |S.eval (d ^ 2)⁻¹| * d ^ (2 * K)
      = |S.eval (d ^ 2)⁻¹| * ((d ^ 2)⁻¹ ^ K * d ^ (2 * K)) := by ring
    _ = |S.eval (d ^ 2)⁻¹| := by rw [hk, mul_one]
    _ ≤ M := hM _ hy0 hy1

theorem p144_boot (d e E : ℕ → ℝ) (K : ℕ) (B M : ℝ) (N1 : ℕ)
    (hd1 : ∀ n, 1 ≤ d n) (hsq : ∀ n, d (n + 1) = d n ^ 2)
    (hB : ∀ n, |e n| ≤ B) (hE : ∀ n, |E n| * d n ^ (2 * K) ≤ M)
    (hrec : ∀ n, N1 ≤ n → |e n| * d n ≤ |e (n + 1)| + |E n|) :
    ∀ s, s ≤ 2 * K + 1 → ∃ C : ℝ, ∃ N : ℕ, ∀ n, N ≤ n → |e n| * d n ^ s ≤ C := by
  intro s
  induction s with
  | zero =>
    intro _
    exact ⟨B, 0, fun n _ => by rw [pow_zero, mul_one]; exact hB n⟩
  | succ s ih =>
    intro hs
    obtain ⟨C, N, hC⟩ := ih (by omega)
    refine ⟨C + M, max N N1, fun n hn => ?_⟩
    have hd0 : 0 ≤ d n := by linarith [hd1 n]
    have h1 : |e (n + 1)| * d n ^ s ≤ C := by
      have h := hC (n + 1) (by omega)
      have hle : d n ^ s ≤ d (n + 1) ^ s := by
        rw [hsq n]
        exact pow_le_pow_left₀ hd0 (by nlinarith [hd1 n]) s
      exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans h
    have h2 : |E n| * d n ^ s ≤ M := by
      have hle : d n ^ s ≤ d n ^ (2 * K) := pow_le_pow_right₀ (hd1 n) (by omega)
      exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans (hE n)
    have h3 := hrec n (by omega)
    calc |e n| * d n ^ (s + 1) = (|e n| * d n) * d n ^ s := by ring
      _ ≤ (|e (n + 1)| + |E n|) * d n ^ s :=
          mul_le_mul_of_nonneg_right h3 (pow_nonneg hd0 s)
      _ = |e (n + 1)| * d n ^ s + |E n| * d n ^ s := by ring
      _ ≤ C + M := add_le_add h1 h2

theorem p144_ident (b x Q Q' : ℝ) (hx : x ≠ 0) :
    (b - (x - Q / x)) * ((x - Q / x) + b) =
      (b ^ 2 + 5 / 4 - (x ^ 2 - Q' / x ^ 2)) +
        (2 * Q - (x ^ 2)⁻¹ * Q' - (x ^ 2)⁻¹ * (Q * Q) - 5 / 4) := by
  field_simp
  ring

theorem p144_asym (d : ℕ → ℝ) (hsq : ∀ n, d (n + 1) = d n ^ 2)
    (hstar : ∀ n, p144b n ≤ d n ∧ d n ≤ p144b n + 1) (K : ℕ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n, N ≤ n →
      |p144b n - (d n - (p144q K).eval (d n ^ 2)⁻¹ / d n)| * d n ^ (2 * K + 1) ≤ C := by
  have hd1 : ∀ n, 1 ≤ d n := fun n => by
    linarith [(hstar n).1, p144_b_ge n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hd0 : ∀ n, 0 < d n := fun n => by linarith [hd1 n]
  have hy0 : ∀ n, 0 ≤ (d n ^ 2)⁻¹ := fun n => by have := hd0 n; positivity
  have hy1 : ∀ n, (d n ^ 2)⁻¹ ≤ 1 := fun n => inv_le_one_of_one_le₀ (by nlinarith [hd1 n])
  obtain ⟨MQ, hMQ⟩ := p144_poly_bdd (p144q K)
  obtain ⟨ME, hME⟩ := p144_E_bdd K
  obtain ⟨N1, hN1⟩ := exists_nat_ge MQ
  have hQd : ∀ n, |(p144q K).eval (d n ^ 2)⁻¹ / d n| ≤ MQ := fun n => by
    rw [abs_div, abs_of_pos (hd0 n)]
    exact (div_le_self (abs_nonneg _) (hd1 n)).trans (hMQ _ (hy0 n) (hy1 n))
  refine p144_boot d (fun n => p144b n - (d n - (p144q K).eval (d n ^ 2)⁻¹ / d n))
    (fun n => (p144EP K).eval (d n ^ 2)⁻¹) K (1 + MQ) ME N1 hd1 hsq ?_
    (fun n => hME (d n) (hd1 n)) ?_ (2 * K + 1) le_rfl
  · intro n
    have h1 := hstar n
    have h2 := abs_le.mp (hQd n)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · intro n hn
    have hQ' : (p144q K).eval (d (n + 1) ^ 2)⁻¹ = (p144q K).eval ((d n ^ 2)⁻¹ ^ 2) := by
      rw [hsq n, inv_pow]
    have hT : d n ≤ (d n - (p144q K).eval (d n ^ 2)⁻¹ / d n) + p144b n := by
      have h2 := abs_le.mp (hQd n)
      have h3 : (N1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [p144_b_ge n]
    rw [hQ', hsq n, p144_b_succ, p144EP_eval]
    have hid := p144_ident (p144b n) (d n) ((p144q K).eval (d n ^ 2)⁻¹)
      ((p144q K).eval ((d n ^ 2)⁻¹ ^ 2)) (hd0 n).ne'
    calc |p144b n - (d n - (p144q K).eval (d n ^ 2)⁻¹ / d n)| * d n
        ≤ |p144b n - (d n - (p144q K).eval (d n ^ 2)⁻¹ / d n)| *
            ((d n - (p144q K).eval (d n ^ 2)⁻¹ / d n) + p144b n) :=
          mul_le_mul_of_nonneg_left hT (abs_nonneg _)
      _ = |(p144b n - (d n - (p144q K).eval (d n ^ 2)⁻¹ / d n)) *
            ((d n - (p144q K).eval (d n ^ 2)⁻¹ / d n) + p144b n)| := by
          rw [abs_mul, abs_of_nonneg (by linarith [hd0 n] :
            (0 : ℝ) ≤ (d n - (p144q K).eval (d n ^ 2)⁻¹ / d n) + p144b n)]
      _ = |(p144b n ^ 2 + 5 / 4 - (d n ^ 2 - (p144q K).eval ((d n ^ 2)⁻¹ ^ 2) / d n ^ 2)) +
            (2 * (p144q K).eval (d n ^ 2)⁻¹ - (d n ^ 2)⁻¹ * (p144q K).eval ((d n ^ 2)⁻¹ ^ 2)
              - (d n ^ 2)⁻¹ * ((p144q K).eval (d n ^ 2)⁻¹ * (p144q K).eval (d n ^ 2)⁻¹)
              - 5 / 4)| := by rw [hid]
      _ ≤ _ := abs_add_le _ _

theorem p144_sum (x : ℝ) (f : ℕ → ℝ) (hf : ∀ j, f j = p144cf j) (k : ℕ) :
    ∑ j ∈ Finset.range k, f j / x ^ (2 * j + 1) = (p144q k).eval (x ^ 2)⁻¹ / x := by
  unfold p144q
  rw [Polynomial.eval_finsetSum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [hf, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, inv_pow,
    ← pow_mul, pow_succ, div_mul_eq_div_div, div_eq_mul_inv (p144cf j) (x ^ (2 * j))]

theorem p144_final (d : ℕ → ℝ) (hdn : ∀ n : ℕ, (n : ℝ) ≤ d n) (hd1 : ∀ n, 1 ≤ d n)
    (f : ℕ → ℝ) (hf : ∀ j, f j = p144cf j) (k : ℕ) (C : ℝ) (N : ℕ)
    (hCN : ∀ n, N ≤ n →
      |p144b n - (d n - (p144q k).eval (d n ^ 2)⁻¹ / d n)| * d n ^ (2 * k + 1) ≤ C) :
    Filter.Tendsto (fun n : ℕ =>
      ((a n : ℝ) - (d n - 1 / 2 - ∑ j ∈ Finset.range k, f j / d n ^ (2 * j + 1))) *
        d n ^ (2 * k - 1)) Filter.atTop (nhds 0) := by
  have hd0 : ∀ n, 0 < d n := fun n => by linarith [hd1 n]
  have htop : Filter.Tendsto d Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono hdn tendsto_natCast_atTop_atTop
  have hlim : Filter.Tendsto (fun n => C / d n) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop htop
  refine squeeze_zero_norm' ?_ hlim
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  rw [p144_sum (d n) f hf k, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (hd0 n) _),
    le_div_iff₀ (hd0 n)]
  have h1 : (a n : ℝ) - (d n - 1 / 2 - (p144q k).eval (d n ^ 2)⁻¹ / d n)
      = p144b n - (d n - (p144q k).eval (d n ^ 2)⁻¹ / d n) := by
    unfold p144b
    ring
  rw [h1, mul_assoc, ← pow_succ]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hd1 n) (by omega)) (abs_nonneg _)).trans
    (hCN n hn)

end A105183Corrected

open scoped Topology in
open OMA.S_oeis_a105183 A105183Corrected Filter in
theorem OMA.solution : type_of% @OMA.S_oeis_a105183.main := by
  obtain ⟨c, hc0, hstar⟩ := p144_const
  have h8 := hstar 8
  rw [show (2 : ℕ) ^ (8 + 2) = 1024 by norm_num] at h8
  have hsq : ∀ n : ℕ, c ^ (2 ^ (n + 1 + 2)) = (c ^ (2 ^ (n + 2))) ^ 2 := by
    intro n
    rw [← pow_mul]
    congr 1
  have hcoef : ∀ j, coeff (fun j => p144cf (j + 7)) j = p144cf j := by
    obtain ⟨v0, v1, v2, v3, v4, v5, v6⟩ := p144cf_vals
    intro j
    match j with
    | 0 => simp only [coeff]; exact v0.symm
    | 1 => simp only [coeff]; exact v1.symm
    | 2 => simp only [coeff]; exact v2.symm
    | 3 => simp only [coeff]; exact v3.symm
    | 4 => simp only [coeff]; exact v4.symm
    | 5 => simp only [coeff]; exact v5.symm
    | 6 => simp only [coeff]; exact v6.symm
    | j + 7 => rfl
  refine ⟨c, p144_win_lo c hc0 h8.1, p144_win_hi c hc0 h8.2, fun j => p144cf (j + 7),
    fun k => ?_⟩
  obtain ⟨C, N, hCN⟩ := p144_asym (fun n => c ^ (2 ^ (n + 2))) hsq hstar k
  have hdn : ∀ n : ℕ, (n : ℝ) ≤ c ^ (2 ^ (n + 2)) := fun n => by
    linarith [(hstar n).1, p144_b_ge n]
  have hd1 : ∀ n : ℕ, 1 ≤ c ^ (2 ^ (n + 2)) := fun n => by
    linarith [(hstar n).1, p144_b_ge n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  unfold scale truncation
  exact p144_final (fun n => c ^ (2 ^ (n + 2))) hdn hd1 _ hcoef k C N hCN
