import OMAStatements.S_mo_331466

import Mathlib

/-!
# MathOverflow 331466: Zudilin's identity with the correct sign, A_n = −B_n

Creative telescoping in n: with Apéry's operator Λ both Λ(R′_n) and Λ(b_n) are differences V(t+1) − V(t) of explicit
rational functions vanishing at t = 1 and at infinity, so S_n = A_n + B_n satisfies ΛS = 0; S_0 = S_1 = 0.
-/

namespace MO331466Corrected
open OMA.S_mo_331466

noncomputable def zP (m : ℕ) (t : ℝ) : ℝ := ∏ k ∈ Finset.Icc 1 m, (t - (k : ℝ))
noncomputable def zD (m : ℕ) (t : ℝ) : ℝ := ∏ k ∈ Finset.range (m + 1), (t + (k : ℝ))
noncomputable def zF (m : ℕ) (t : ℝ) : ℝ := zP m t / zD m t
noncomputable def zE (m : ℕ) (t : ℝ) : ℝ := ∏ k ∈ Finset.Icc 1 m, (t + (m : ℝ) + (k : ℝ))
noncomputable def zX (m : ℕ) (t : ℝ) : ℝ := ∏ x ∈ Finset.range m, (t + (m : ℝ) + 2 + (x : ℝ))
noncomputable def zb (m : ℕ) (t : ℝ) : ℝ :=
  (((m.factorial : ℝ) ^ 2) * (2 * t + (m : ℝ)) * zP m t * zE m t) / (zD m t ^ 4)
noncomputable def zc (n : ℕ) : ℝ := 34 * (n : ℝ) ^ 3 + 153 * (n : ℝ) ^ 2 + 231 * (n : ℝ) + 117
noncomputable def zV (n : ℕ) (s : ℝ) : ℝ :=
  4 * (2 * (n : ℝ) + 3) * ((2 * (n : ℝ) + 3) ^ 2 + s - 2 * s ^ 2) * R (n + 1) s
noncomputable def zW (n : ℕ) (s : ℝ) : ℝ :=
  4 * (2 * (n : ℝ) + 3) * ((1 - 4 * s) * R (n + 1) s
    + ((2 * (n : ℝ) + 3) ^ 2 + s - 2 * s ^ 2) * deriv (R (n + 1)) s)

lemma zR_eq (m : ℕ) (t : ℝ) : R m t = zF m t ^ 2 := rfl
lemma zR_fun (m : ℕ) : R m = fun t => zF m t ^ 2 := rfl
lemma zB_eq (n : ℕ) : B n = ∑' t : ℕ, zb n ((t + 1 : ℕ) : ℝ) := rfl

lemma zP_succ (m : ℕ) (t : ℝ) : zP (m + 1) t = zP m t * (t - ((m : ℝ) + 1)) := by
  unfold zP
  rw [Finset.prod_Icc_succ_top (by omega)]
  push_cast
  ring

lemma zD_succ (m : ℕ) (t : ℝ) : zD (m + 1) t = zD m t * (t + ((m : ℝ) + 1)) := by
  unfold zD
  rw [Finset.prod_range_succ]
  push_cast
  ring

lemma zP_zero (t : ℝ) : zP 0 t = 1 := by simp [zP]
lemma zD_zero (t : ℝ) : zD 0 t = t := by simp [zD]
lemma zE_zero (t : ℝ) : zE 0 t = 1 := by simp [zE]

lemma zP_shift (m : ℕ) (t : ℝ) : zP m (t + 1) * (t - m) = t * zP m t := by
  induction m with
  | zero => simp [zP_zero]
  | succ m ih =>
    rw [zP_succ, zP_succ]
    push_cast
    linear_combination (t - (m : ℝ) - 1) * ih

lemma zD_shift (m : ℕ) (t : ℝ) : zD m (t + 1) * t = zD m t * (t + m + 1) := by
  induction m with
  | zero => rw [zD_zero, zD_zero]; push_cast; ring
  | succ m ih =>
    rw [zD_succ, zD_succ]
    push_cast
    linear_combination (t + (m : ℝ) + 2) * ih

lemma zD_pos (m : ℕ) (t : ℝ) (ht : 0 < t) : 0 < zD m t := by
  unfold zD
  apply Finset.prod_pos
  intro k _
  have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  linarith

lemma zP_one (m : ℕ) : zP (m + 1) 1 = 0 := by
  induction m with
  | zero => rw [zP_succ, zP_zero]; push_cast; ring
  | succ m ih => rw [zP_succ, ih]; ring

lemma zIcc (f : ℕ → ℝ) : ∀ m : ℕ, ∏ k ∈ Finset.Icc 1 m, f k = ∏ x ∈ Finset.range m, f (x + 1)
  | 0 => by simp
  | m + 1 => by rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_range_succ, zIcc f m]

lemma zE_range (m : ℕ) (t : ℝ) :
    zE m t = ∏ x ∈ Finset.range m, (t + (m : ℝ) + 1 + (x : ℝ)) := by
  unfold zE
  rw [zIcc]
  refine Finset.prod_congr rfl (fun x _ => ?_)
  push_cast
  ring

lemma zE_X1 (m : ℕ) (t : ℝ) : zE m t * (t + 2 * (m : ℝ) + 1) = zX m t * (t + (m : ℝ) + 1) := by
  have h1 := Finset.prod_range_succ (fun x : ℕ => t + (m : ℝ) + 1 + (x : ℝ)) m
  have h2 := Finset.prod_range_succ' (fun x : ℕ => t + (m : ℝ) + 1 + (x : ℝ)) m
  have h3 : ∏ x ∈ Finset.range m, (t + (m : ℝ) + 1 + ((x + 1 : ℕ) : ℝ)) = zX m t := by
    unfold zX
    refine Finset.prod_congr rfl (fun x _ => ?_)
    push_cast
    ring
  rw [h3] at h2
  rw [zE_range]
  push_cast at h1 h2
  linear_combination h2 - h1

lemma zE_X2 (m : ℕ) (t : ℝ) : zE (m + 1) t = zX m t * (t + 2 * (m : ℝ) + 2) := by
  rw [zE_range, Finset.prod_range_succ]
  unfold zX
  congr 1
  · refine Finset.prod_congr rfl (fun x _ => ?_)
    push_cast
    ring
  · push_cast
    ring

lemma zE_X3 (m : ℕ) (t : ℝ) : zE m (t + 1) = zX m t := by
  rw [zE_range]
  unfold zX
  refine Finset.prod_congr rfl (fun x _ => ?_)
  ring

lemma zE_succ (m : ℕ) (t : ℝ) :
    zE (m + 1) t * (t + (m : ℝ) + 1) = zE m t * (t + 2 * (m : ℝ) + 1) * (t + 2 * (m : ℝ) + 2) := by
  rw [zE_X2]
  linear_combination (t + 2 * (m : ℝ) + 2) * (zE_X1 m t).symm

lemma zE_shift (m : ℕ) (t : ℝ) :
    zE m (t + 1) * (t + (m : ℝ) + 1) = zE m t * (t + 2 * (m : ℝ) + 1) := by
  rw [zE_X3]
  linear_combination (zE_X1 m t).symm

lemma zE_pos (m : ℕ) (t : ℝ) (ht : 0 < t) : 0 < zE m t := by
  unfold zE
  apply Finset.prod_pos
  intro k _
  have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  linarith

lemma zkeyR (n : ℕ) (t : ℝ) (ht : 0 < t) :
    ((n : ℝ) + 1) ^ 3 * R n t - zc n * R (n + 1) t + ((n : ℝ) + 2) ^ 3 * R (n + 2) t
      = zV n (t + 1) - zV n t := by
  have hd := zD_pos n t ht
  have hx := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hP0 : zP n t = zP n (t + 1) * (t - n) / t := by
    rw [eq_div_iff ht.ne']
    linear_combination (-1 : ℝ) * zP_shift n t
  have hD0 : zD n (t + 1) = zD n t * (t + n + 1) / t := by
    rw [eq_div_iff ht.ne']
    linear_combination zD_shift n t
  have e0 : R n t = (zP n (t + 1) * (t - n) / t / zD n t) ^ 2 := by
    rw [zR_eq, zF, hP0]
  have e1 : R (n + 1) t = (zP n (t + 1) * (t - n) / t * (t - ((n : ℝ) + 1))
      / (zD n t * (t + ((n : ℝ) + 1)))) ^ 2 := by
    rw [zR_eq, zF, zP_succ, zD_succ, hP0]
  have e2 : R (n + 2) t = (zP n (t + 1) * (t - n) / t * (t - ((n : ℝ) + 1)) * (t - ((n : ℝ) + 2))
      / (zD n t * (t + ((n : ℝ) + 1)) * (t + ((n : ℝ) + 2)))) ^ 2 := by
    rw [zR_eq, zF, show n + 2 = n + 1 + 1 from rfl, zP_succ, zP_succ, zD_succ, zD_succ, hP0]
    push_cast
    ring
  have e3 : R (n + 1) (t + 1) = (zP n (t + 1) * (t + 1 - ((n : ℝ) + 1))
      / (zD n t * (t + n + 1) / t * (t + 1 + ((n : ℝ) + 1)))) ^ 2 := by
    rw [zR_eq, zF, zP_succ, zD_succ, hD0]
  unfold zV zc
  rw [e0, e1, e2, e3]
  field_simp
  ring

lemma zF_succ_fun (m : ℕ) :
    zF (m + 1) = fun s => zF m s * ((s - ((m : ℝ) + 1)) / (s + ((m : ℝ) + 1))) := by
  funext s
  unfold zF
  rw [zP_succ, zD_succ, mul_div_mul_comm]

lemma zF_zero_fun : zF 0 = fun s => s⁻¹ := by
  funext s
  simp [zF, zP_zero, zD_zero]

lemma zF_deriv (m : ℕ) : ∀ t : ℝ, 0 < t → |zF m t| ≤ 1 / t ∧
    ∃ F' : ℝ, HasDerivAt (zF m) F' t ∧ |F'| ≤ (2 * (m : ℝ) + 1) / t ^ 2 := by
  induction m with
  | zero =>
    intro t ht
    rw [zF_zero_fun]
    refine ⟨?_, -(t ^ 2)⁻¹, hasDerivAt_inv ht.ne', ?_⟩
    · rw [abs_of_pos (inv_pos.mpr ht), one_div]
    · rw [abs_neg, abs_of_pos (by positivity)]
      apply le_of_eq
      push_cast
      ring
  | succ m ih =>
    intro t ht
    obtain ⟨hF, F', hF', hb⟩ := ih t ht
    have hc0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hden : t + ((m : ℝ) + 1) ≠ 0 := by positivity
    have hg : HasDerivAt (fun s => (s - ((m : ℝ) + 1)) / (s + ((m : ℝ) + 1)))
        (2 * ((m : ℝ) + 1) / (t + ((m : ℝ) + 1)) ^ 2) t := by
      have := ((hasDerivAt_id' t).sub_const ((m : ℝ) + 1)).div
        ((hasDerivAt_id' t).add_const ((m : ℝ) + 1)) hden
      exact this.congr_deriv (by ring)
    have hgb : |(t - ((m : ℝ) + 1)) / (t + ((m : ℝ) + 1))| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < t + ((m : ℝ) + 1)),
        div_le_one (by positivity)]
      rw [abs_le]
      constructor <;> linarith
    have hg' : 0 ≤ 2 * ((m : ℝ) + 1) / (t + ((m : ℝ) + 1)) ^ 2 := by positivity
    have key : (1 / t) * (2 * ((m : ℝ) + 1) / (t + ((m : ℝ) + 1)) ^ 2) ≤ 2 / t ^ 2 := by
      rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos (mul_pos ht ht) ht, mul_pos (mul_pos ht ht) hc0,
        mul_pos (mul_pos ht hc0) hc0]
    rw [zF_succ_fun]
    refine ⟨?_, F' * ((t - ((m : ℝ) + 1)) / (t + ((m : ℝ) + 1)))
      + zF m t * (2 * ((m : ℝ) + 1) / (t + ((m : ℝ) + 1)) ^ 2), hF'.mul hg, ?_⟩
    · rw [abs_mul]
      calc |zF m t| * |(t - ((m : ℝ) + 1)) / (t + ((m : ℝ) + 1))| ≤ (1 / t) * 1 :=
            mul_le_mul hF hgb (abs_nonneg _) (by positivity)
        _ = 1 / t := mul_one _
    · calc |F' * ((t - ((m : ℝ) + 1)) / (t + ((m : ℝ) + 1)))
            + zF m t * (2 * ((m : ℝ) + 1) / (t + ((m : ℝ) + 1)) ^ 2)|
          ≤ |F' * ((t - ((m : ℝ) + 1)) / (t + ((m : ℝ) + 1)))|
            + |zF m t * (2 * ((m : ℝ) + 1) / (t + ((m : ℝ) + 1)) ^ 2)| := abs_add_le _ _
        _ = |F'| * |(t - ((m : ℝ) + 1)) / (t + ((m : ℝ) + 1))|
            + |zF m t| * (2 * ((m : ℝ) + 1) / (t + ((m : ℝ) + 1)) ^ 2) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hg']
        _ ≤ (2 * (m : ℝ) + 1) / t ^ 2 * 1
            + (1 / t) * (2 * ((m : ℝ) + 1) / (t + ((m : ℝ) + 1)) ^ 2) := by
          gcongr
        _ ≤ (2 * (m : ℝ) + 1) / t ^ 2 * 1 + 2 / t ^ 2 := by linarith
        _ = (2 * ((m + 1 : ℕ) : ℝ) + 1) / t ^ 2 := by push_cast; ring

lemma zdR (m : ℕ) (t : ℝ) (ht : 0 < t) : HasDerivAt (R m) (deriv (R m) t) t ∧
    |deriv (R m) t| ≤ 2 * (2 * (m : ℝ) + 1) / t ^ 3 ∧ |R m t| ≤ 1 / t ^ 2 := by
  obtain ⟨hF, F', hF', hb⟩ := zF_deriv m t ht
  have hR : HasDerivAt (R m) (2 * zF m t * F') t := by
    have e : R m = fun s => zF m s * zF m s := by
      funext s
      rw [zR_eq]
      ring
    rw [e]
    exact (hF'.mul hF').congr_deriv (by ring)
  rw [hR.deriv]
  refine ⟨hR, ?_, ?_⟩
  · rw [abs_mul, abs_mul, abs_two]
    calc 2 * |zF m t| * |F'| ≤ 2 * (1 / t) * ((2 * (m : ℝ) + 1) / t ^ 2) := by gcongr
      _ = 2 * (2 * (m : ℝ) + 1) / t ^ 3 := by field_simp
  · rw [zR_eq, abs_pow]
    calc |zF m t| ^ 2 ≤ (1 / t) ^ 2 := by gcongr
      _ = 1 / t ^ 2 := by ring

lemma zV_deriv (n : ℕ) (s : ℝ) (hs : 0 < s) : HasDerivAt (zV n) (zW n s) s := by
  have hq : HasDerivAt (fun s : ℝ => 4 * (2 * (n : ℝ) + 3) * ((2 * (n : ℝ) + 3) ^ 2 + s - 2 * s ^ 2))
      (4 * (2 * (n : ℝ) + 3) * (1 - 4 * s)) s := by
    have hA : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have h1 := ((hasDerivAt_id' s).const_add ((2 * (n : ℝ) + 3) ^ 2)).sub (hA.const_mul 2)
    have h2 := h1.const_mul (4 * (2 * (n : ℝ) + 3))
    exact h2.congr_deriv (by ring)
  have := hq.mul (zdR (n + 1) s hs).1
  unfold zW
  exact this.congr_deriv (by ring)

lemma zkeyR' (n : ℕ) (t : ℝ) (ht : 0 < t) :
    ((n : ℝ) + 1) ^ 3 * deriv (R n) t - zc n * deriv (R (n + 1)) t
      + ((n : ℝ) + 2) ^ 3 * deriv (R (n + 2)) t = zW n (t + 1) - zW n t := by
  have hL : HasDerivAt (fun s => ((n : ℝ) + 1) ^ 3 * R n s - zc n * R (n + 1) s
      + ((n : ℝ) + 2) ^ 3 * R (n + 2) s)
      (((n : ℝ) + 1) ^ 3 * deriv (R n) t - zc n * deriv (R (n + 1)) t
      + ((n : ℝ) + 2) ^ 3 * deriv (R (n + 2)) t) t :=
    (((zdR n t ht).1.const_mul _).sub ((zdR (n + 1) t ht).1.const_mul _)).add
      ((zdR (n + 2) t ht).1.const_mul _)
  have hM : HasDerivAt (fun s => zV n (s + 1) - zV n s) (zW n (t + 1) - zW n t) t :=
    (HasDerivAt.comp_add_const t 1 (zV_deriv n (t + 1) (by linarith))).sub (zV_deriv n t ht)
  have heq : (fun s => ((n : ℝ) + 1) ^ 3 * R n s - zc n * R (n + 1) s
      + ((n : ℝ) + 2) ^ 3 * R (n + 2) s) =ᶠ[nhds t] (fun s => zV n (s + 1) - zV n s) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact zkeyR n s hs

  exact hL.unique (hM.congr_of_eventuallyEq heq)

lemma zsum (f : ℝ → ℝ) (K : ℝ) (h : ∀ s : ℝ, 1 ≤ s → |f s| ≤ K / s ^ 2) :
    Summable (fun t : ℕ => f ((t + 1 : ℕ) : ℝ)) := by
  have h1 : Summable (fun t : ℕ => K * (1 / ((t + 1 : ℕ) : ℝ) ^ 2)) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    exact this.mul_left K
  refine Summable.of_norm_bounded h1 (fun t => ?_)
  rw [Real.norm_eq_abs]
  have ht : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  calc |f ((t + 1 : ℕ) : ℝ)| ≤ K / ((t + 1 : ℕ) : ℝ) ^ 2 := h _ ht
    _ = K * (1 / ((t + 1 : ℕ) : ℝ) ^ 2) := by ring

lemma zlim (g : ℝ → ℝ) (K : ℝ) (h : ∀ s : ℝ, 1 ≤ s → |g s| ≤ K / s) :
    Filter.Tendsto (fun t : ℕ => g ((t + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
  have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
  rw [mul_zero] at h2
  refine squeeze_zero_norm (fun t => ?_) h2
  rw [Real.norm_eq_abs]
  have ht : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  calc |g ((t + 1 : ℕ) : ℝ)| ≤ K / ((t + 1 : ℕ) : ℝ) := h _ ht
    _ = K * (1 / ((t : ℝ) + 1)) := by push_cast; ring

lemma ztele (g : ℕ → ℝ) (hg : Filter.Tendsto g Filter.atTop (nhds 0))
    (hs : Summable (fun t => g (t + 1) - g t)) : ∑' t, (g (t + 1) - g t) = - g 0 := by
  have h1 := hs.hasSum.tendsto_sum_nat
  have h2 : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, (g (i + 1) - g i)) Filter.atTop
      (nhds (0 - g 0)) := by
    simp_rw [Finset.sum_range_sub]
    exact hg.sub tendsto_const_nhds
  have := tendsto_nhds_unique h1 h2
  linarith

lemma zA_summable (m : ℕ) : Summable (fun t : ℕ => deriv (R m) ((t + 1 : ℕ) : ℝ)) := by
  apply zsum (deriv (R m)) (2 * (2 * (m : ℝ) + 1))
  intro s hs
  have h := (zdR m s (by linarith)).2.1
  calc |deriv (R m) s| ≤ 2 * (2 * (m : ℝ) + 1) / s ^ 3 := h
    _ ≤ 2 * (2 * (m : ℝ) + 1) / s ^ 2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [pow_le_pow_right₀ hs (by norm_num : 2 ≤ 3)]

lemma zW_bound (n : ℕ) (s : ℝ) (hs : 1 ≤ s) :
    |zW n s| ≤ 4 * (2 * (n : ℝ) + 3) * (5 + ((2 * (n : ℝ) + 3) ^ 2 + 3) * (2 * (2 * (n : ℝ) + 3))) / s := by
  have hs0 : 0 < s := by linarith
  obtain ⟨-, hd, hr⟩ := zdR (n + 1) s hs0
  have hx := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hd' : |deriv (R (n + 1)) s| ≤ 2 * (2 * (n : ℝ) + 3) / s ^ 3 := by
    calc _ ≤ 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) / s ^ 3 := hd
      _ = _ := by push_cast; ring
  have h1 : |(1 - 4 * s) * R (n + 1) s| ≤ 5 / s := by
    rw [abs_mul]
    have : |1 - 4 * s| ≤ 5 * s := by rw [abs_le]; constructor <;> linarith
    calc |1 - 4 * s| * |R (n + 1) s| ≤ (5 * s) * (1 / s ^ 2) :=
          mul_le_mul this hr (abs_nonneg _) (by positivity)
      _ = 5 / s := by field_simp
  have h2 : |((2 * (n : ℝ) + 3) ^ 2 + s - 2 * s ^ 2) * deriv (R (n + 1)) s|
      ≤ ((2 * (n : ℝ) + 3) ^ 2 + 3) * (2 * (2 * (n : ℝ) + 3)) / s := by
    rw [abs_mul]
    have : |(2 * (n : ℝ) + 3) ^ 2 + s - 2 * s ^ 2| ≤ ((2 * (n : ℝ) + 3) ^ 2 + 3) * s ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (2 * (n : ℝ) + 3), mul_le_mul hs hs (by norm_num) hs0.le]
    calc _ ≤ (((2 * (n : ℝ) + 3) ^ 2 + 3) * s ^ 2) * (2 * (2 * (n : ℝ) + 3) / s ^ 3) :=
          mul_le_mul this hd' (abs_nonneg _) (by positivity)
      _ = _ := by field_simp; try ring
  unfold zW
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * (2 * (n : ℝ) + 3))]
  calc 4 * (2 * (n : ℝ) + 3) * |(1 - 4 * s) * R (n + 1) s
        + ((2 * (n : ℝ) + 3) ^ 2 + s - 2 * s ^ 2) * deriv (R (n + 1)) s|
      ≤ 4 * (2 * (n : ℝ) + 3) * (5 / s + ((2 * (n : ℝ) + 3) ^ 2 + 3) * (2 * (2 * (n : ℝ) + 3)) / s) := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

lemma zW_one (n : ℕ) : zW n 1 = 0 := by
  obtain ⟨hR, -, -⟩ := zdR (n + 1) 1 one_pos
  have hF : zF (n + 1) 1 = 0 := by rw [zF, zP_one, zero_div]
  have h0 : R (n + 1) 1 = 0 := by rw [zR_eq, hF]; ring
  have hR2 : HasDerivAt (R (n + 1)) 0 1 := by
    obtain ⟨F', hF', -⟩ := (zF_deriv (n + 1) 1 one_pos).2
    have e : R (n + 1) = fun s => zF (n + 1) s * zF (n + 1) s := by
      funext s
      rw [zR_eq]
      ring
    rw [e]
    exact (hF'.mul hF').congr_deriv (by rw [hF]; ring)
  unfold zW
  rw [h0, hR2.deriv]
  ring

lemma zA_rec (n : ℕ) :
    ((n : ℝ) + 1) ^ 3 * A n - zc n * A (n + 1) + ((n : ℝ) + 2) ^ 3 * A (n + 2) = 0 := by
  have hW := zlim (zW n) _ (zW_bound n)
  have hsum : Summable (fun t : ℕ => zW n ((t + 1 + 1 : ℕ) : ℝ) - zW n ((t + 1 : ℕ) : ℝ)) := by
    have := (((zA_summable n).mul_left (((n : ℝ) + 1) ^ 3)).sub
      ((zA_summable (n + 1)).mul_left (zc n))).add ((zA_summable (n + 2)).mul_left (((n : ℝ) + 2) ^ 3))
    refine this.congr (fun t => ?_)
    have h := zkeyR' n ((t + 1 : ℕ) : ℝ) (by positivity)
    rw [h]
    push_cast
    ring_nf
  have ht := ztele (fun t : ℕ => zW n ((t + 1 : ℕ) : ℝ)) hW hsum
  unfold A
  rw [← (zA_summable n).tsum_mul_left, ← (zA_summable (n + 1)).tsum_mul_left,
    ← (zA_summable (n + 2)).tsum_mul_left,
    ← ((zA_summable n).mul_left _).tsum_sub ((zA_summable (n + 1)).mul_left _),
    ← (((zA_summable n).mul_left _).sub ((zA_summable (n + 1)).mul_left _)).tsum_add
      ((zA_summable (n + 2)).mul_left _)]
  have e : (fun t : ℕ => ((n : ℝ) + 1) ^ 3 * deriv (R n) ((t + 1 : ℕ) : ℝ)
      - zc n * deriv (R (n + 1)) ((t + 1 : ℕ) : ℝ)
      + ((n : ℝ) + 2) ^ 3 * deriv (R (n + 2)) ((t + 1 : ℕ) : ℝ))
      = fun t : ℕ => zW n ((t + 1 + 1 : ℕ) : ℝ) - zW n ((t + 1 : ℕ) : ℝ) := by
    funext t
    rw [zkeyR' n ((t + 1 : ℕ) : ℝ) (by positivity)]
    push_cast
    ring_nf
  rw [e, ht]
  simp only [zero_add, Nat.cast_one]
  rw [zW_one]
  ring

noncomputable def zNr (x s : ℝ) : ℝ :=
  (330 + 1895 * x + 4313 * x ^ 2 + 5060 * x ^ 3 + 3260 * x ^ 4 + 1101 * x ^ 5 + 153 * x ^ 6)
    + (829 + 3720 * x + 6478 * x ^ 2 + 5521 * x ^ 3 + 2316 * x ^ 4 + 384 * x ^ 5) * s
    + (763 + 2594 * x + 3241 * x ^ 2 + 1771 * x ^ 3 + 358 * x ^ 4) * s ^ 2
    + (306 + 716 * x + 544 * x ^ 2 + 134 * x ^ 3) * s ^ 3
    + (36 + 35 * x + 4 * x ^ 2) * s ^ 4 - (7 + 8 * x) * s ^ 5 - s ^ 6

noncomputable def zN (n : ℕ) (s : ℝ) : ℝ := zNr (n : ℝ) s

noncomputable def zG (n : ℕ) (s : ℝ) : ℝ :=
  zN n s / ((s + 2 * (n : ℝ) + 1) * (s + 2 * (n : ℝ) + 2) * (2 * s + (n : ℝ) + 1)) * zb (n + 1) s

lemma zalgB (t x : ℝ) (ht : 0 < t) (hx : 0 ≤ x) :
    (x + 1) ^ 3 * ((2 * t + x) * (t - x))
    - (34 * x ^ 3 + 153 * x ^ 2 + 231 * x + 117) * ((x + 1) ^ 2 * (2 * t + x + 1) * (t - x)
        * (t - x - 1) * (t + 2 * x + 1) * (t + 2 * x + 2) / (t + x + 1) ^ 5)
    + (x + 2) ^ 3 * ((x + 1) ^ 2 * (x + 2) ^ 2 * (2 * t + x + 2) * (t - x) * (t - x - 1)
        * (t - x - 2) * (t + 2 * x + 1) * (t + 2 * x + 2) * (t + 2 * x + 3) * (t + 2 * x + 4)
        / ((t + x + 1) ^ 5 * (t + x + 2) ^ 5))
    = zNr x (t + 1) / ((t + 1 + 2 * x + 1) * (t + 1 + 2 * x + 2) * (2 * (t + 1) + x + 1))
        * ((x + 1) ^ 2 * (2 * t + x + 3) * t ^ 5 * (t - x) * (t + 2 * x + 1) * (t + 2 * x + 2)
          * (t + 2 * x + 3) / ((t + x + 1) ^ 5 * (t + x + 2) ^ 5))
      - zNr x t / ((t + 2 * x + 1) * (t + 2 * x + 2) * (2 * t + x + 1))
        * ((x + 1) ^ 2 * (2 * t + x + 1) * (t - x) * (t - x - 1) * (t + 2 * x + 1)
          * (t + 2 * x + 2) / (t + x + 1) ^ 5) := by
  unfold zNr
  field_simp
  ring

lemma zkeyB (n : ℕ) (t : ℝ) (ht : 0 < t) :
    ((n : ℝ) + 1) ^ 3 * zb n t - zc n * zb (n + 1) t + ((n : ℝ) + 2) ^ 3 * zb (n + 2) t
      = zG n (t + 1) - zG n t := by
  have hd := zD_pos n t ht
  have he := zE_pos n t ht
  have hx := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hP0 : zP n t = zP n (t + 1) * (t - n) / t := by
    rw [eq_div_iff ht.ne']
    linear_combination (-1 : ℝ) * zP_shift n t
  have hD0 : zD n (t + 1) = zD n t * (t + n + 1) / t := by
    rw [eq_div_iff ht.ne']
    linear_combination zD_shift n t
  have hE1 : zE (n + 1) t = zE n t * (t + 2 * (n : ℝ) + 1) * (t + 2 * (n : ℝ) + 2)
      / (t + (n : ℝ) + 1) := by
    rw [eq_div_iff (by positivity)]
    exact zE_succ n t
  have hE2 : zE (n + 1 + 1) t = zE (n + 1) t * (t + 2 * (n : ℝ) + 3) * (t + 2 * (n : ℝ) + 4)
      / (t + (n : ℝ) + 2) := by
    rw [eq_div_iff (by positivity)]
    have := zE_succ (n + 1) t
    push_cast at this
    linear_combination this
  have hE1' : zE (n + 1) (t + 1) = zE (n + 1) t * (t + 2 * (n : ℝ) + 3) / (t + (n : ℝ) + 2) := by
    rw [eq_div_iff (by positivity)]
    have := zE_shift (n + 1) t
    push_cast at this
    linear_combination this
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  set K : ℝ := (n.factorial : ℝ) ^ 2 * zP n (t + 1) * zE n t / (zD n t ^ 4 * t) with hK
  set x : ℝ := (n : ℝ) with hxdef
  have hb0 : zb n t = K * ((2 * t + x) * (t - x)) := by
    unfold zb
    rw [hP0, hK]
    field_simp
    ring
  have hb1 : zb (n + 1) t = K * ((x + 1) ^ 2 * (2 * t + x + 1) * (t - x)
        * (t - x - 1) * (t + 2 * x + 1) * (t + 2 * x + 2) / (t + x + 1) ^ 5) := by
    unfold zb
    rw [zP_succ, zD_succ, hE1, hP0, Nat.factorial_succ, hK]
    push_cast
    field_simp
    ring
  have hb2 : zb (n + 2) t = K * ((x + 1) ^ 2 * (x + 2) ^ 2 * (2 * t + x + 2) * (t - x) * (t - x - 1)
        * (t - x - 2) * (t + 2 * x + 1) * (t + 2 * x + 2) * (t + 2 * x + 3) * (t + 2 * x + 4)
        / ((t + x + 1) ^ 5 * (t + x + 2) ^ 5)) := by
    rw [show n + 2 = n + 1 + 1 from rfl]
    unfold zb
    rw [zP_succ (n + 1) t, zP_succ n t, zD_succ (n + 1) t, zD_succ n t, hE2, hE1, hP0,
      Nat.factorial_succ (n + 1), Nat.factorial_succ n, hK]
    push_cast
    field_simp
    ring
  have hb3 : zb (n + 1) (t + 1) = K * ((x + 1) ^ 2 * (2 * t + x + 3) * t ^ 5 * (t - x)
        * (t + 2 * x + 1) * (t + 2 * x + 2) * (t + 2 * x + 3) / ((t + x + 1) ^ 5 * (t + x + 2) ^ 5)) := by
    unfold zb
    rw [zP_succ n (t + 1), zD_succ n (t + 1), hE1', hE1, hD0, Nat.factorial_succ, hK]
    push_cast
    field_simp
    ring
  have hal := zalgB t x ht hx
  unfold zG zc zN
  rw [hb0, hb1, hb2, hb3]
  linear_combination K * hal

lemma zP_abs (m : ℕ) (s : ℝ) (hs : 0 < s) : s * |zP m s| ≤ zD m s := by
  induction m with
  | zero => rw [zP_zero, zD_zero, abs_one, mul_one]
  | succ m ih =>
    rw [zP_succ, zD_succ, abs_mul, ← mul_assoc]
    have hm := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    have h1 : |s - ((m : ℝ) + 1)| ≤ s + ((m : ℝ) + 1) := by
      rw [abs_le]; constructor <;> linarith
    exact mul_le_mul ih h1 (abs_nonneg _) (zD_pos m s hs).le

lemma zE_le (m : ℕ) (s : ℝ) (hs : 1 ≤ s) : s * zE m s ≤ ((m : ℝ) + 1) ^ m * zD m s := by
  have hm := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have hD : zD m s = (∏ x ∈ Finset.range m, (s + ((x + 1 : ℕ) : ℝ))) * s := by
    unfold zD
    rw [Finset.prod_range_succ']
    push_cast
    ring
  have hle : zE m s ≤ ∏ x ∈ Finset.range m, (((m : ℝ) + 1) * (s + ((x + 1 : ℕ) : ℝ))) := by
    rw [zE_range]
    apply Finset.prod_le_prod
    · intro x _
      have := (Nat.cast_nonneg x : (0 : ℝ) ≤ x)
      linarith
    · intro x _
      have hx := (Nat.cast_nonneg x : (0 : ℝ) ≤ x)
      push_cast
      nlinarith [mul_nonneg hm (by linarith : (0 : ℝ) ≤ s - 1 + x)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at hle
  rw [hD]
  have hs0 : 0 < s := by linarith
  calc s * zE m s ≤ s * (((m : ℝ) + 1) ^ m * ∏ x ∈ Finset.range m, (s + ((x + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hle hs0.le
    _ = _ := by ring

lemma zD_ge (m : ℕ) (s : ℝ) (hs : 1 ≤ s) : s ^ (m + 1) ≤ zD m s := by
  unfold zD
  have h : ∏ k ∈ Finset.range (m + 1), s = s ^ (m + 1) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [← h]
  apply Finset.prod_le_prod
  · intro k _; linarith
  · intro k _
    have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    linarith

lemma zb_bound (m : ℕ) (s : ℝ) (hs : 1 ≤ s) :
    |zb m s| ≤ ((m.factorial : ℝ) ^ 2 * ((m : ℝ) + 1) ^ m * ((m : ℝ) + 2)) / s ^ (2 * m + 3) := by
  have hs0 : 0 < s := by linarith
  have hm := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have hD := zD_pos m s hs0
  have hE := zE_pos m s hs0
  have hP := zP_abs m s hs0
  have hEl := zE_le m s hs
  have hDg := zD_ge m s hs
  have hf : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  unfold zb
  rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < zD m s ^ 4),
    abs_of_pos (by positivity : (0 : ℝ) < (m.factorial : ℝ) ^ 2),
    abs_of_pos (by positivity : (0 : ℝ) < 2 * s + m), abs_of_pos hE,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (s * |zP m s|) * (s * zE m s) ≤ zD m s * (((m : ℝ) + 1) ^ m * zD m s) :=
    mul_le_mul hP hEl (by positivity) hD.le
  have h2 : (2 * s + m) ≤ ((m : ℝ) + 2) * s := by nlinarith
  have h3 : (s ^ (m + 1)) ^ 2 ≤ zD m s ^ 2 := by gcongr
  have e1 : s ^ (2 * m + 3) = s ^ (m + 1) * s ^ (m + 1) * s := by ring
  rw [e1]
  have hc : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ m := by positivity
  calc (m.factorial : ℝ) ^ 2 * (2 * s + m) * |zP m s| * zE m s * (s ^ (m + 1) * s ^ (m + 1) * s)
      = (m.factorial : ℝ) ^ 2 * (2 * s + m) * ((s * |zP m s|) * (s * zE m s))
        * (s ^ (m + 1) * s ^ (m + 1)) / s := by field_simp; try ring
    _ ≤ (m.factorial : ℝ) ^ 2 * (((m : ℝ) + 2) * s) * (zD m s * (((m : ℝ) + 1) ^ m * zD m s))
        * (zD m s * zD m s) / s := by
      gcongr
    _ = (m.factorial : ℝ) ^ 2 * ((m : ℝ) + 1) ^ m * ((m : ℝ) + 2) * zD m s ^ 4 := by
      field_simp; try ring

lemma zb_summable (m : ℕ) : Summable (fun t : ℕ => zb m ((t + 1 : ℕ) : ℝ)) := by
  apply zsum (zb m) ((m.factorial : ℝ) ^ 2 * ((m : ℝ) + 1) ^ m * ((m : ℝ) + 2))
  intro s hs
  calc |zb m s| ≤ _ := zb_bound m s hs
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_right₀ hs (by omega)

noncomputable def zMN (n : ℕ) : ℝ :=
  (330 + 1895 * (n : ℝ) + 4313 * (n : ℝ) ^ 2 + 5060 * (n : ℝ) ^ 3 + 3260 * (n : ℝ) ^ 4
      + 1101 * (n : ℝ) ^ 5 + 153 * (n : ℝ) ^ 6)
    + (829 + 3720 * (n : ℝ) + 6478 * (n : ℝ) ^ 2 + 5521 * (n : ℝ) ^ 3 + 2316 * (n : ℝ) ^ 4
      + 384 * (n : ℝ) ^ 5)
    + (763 + 2594 * (n : ℝ) + 3241 * (n : ℝ) ^ 2 + 1771 * (n : ℝ) ^ 3 + 358 * (n : ℝ) ^ 4)
    + (306 + 716 * (n : ℝ) + 544 * (n : ℝ) ^ 2 + 134 * (n : ℝ) ^ 3)
    + (36 + 35 * (n : ℝ) + 4 * (n : ℝ) ^ 2) + (7 + 8 * (n : ℝ)) + 1

lemma zN_bound (n : ℕ) (s : ℝ) (hs : 1 ≤ s) : |zN n s| ≤ zMN n * s ^ 6 := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = 1 + u := ⟨s - 1, by linarith, by ring⟩
  rw [abs_le]
  constructor
  · have : 0 ≤ zMN n * (1 + u) ^ 6 + zN n (1 + u) := by
      unfold zMN zN zNr
      ring_nf
      positivity
    linarith
  · have : 0 ≤ zMN n * (1 + u) ^ 6 - zN n (1 + u) := by
      unfold zMN zN zNr
      ring_nf
      positivity
    linarith

lemma zG_bound (n : ℕ) (s : ℝ) (hs : 1 ≤ s) :
    |zG n s| ≤ zMN n * (((n + 1).factorial : ℝ) ^ 2 * (((n + 1 : ℕ) : ℝ) + 1) ^ (n + 1)
      * (((n + 1 : ℕ) : ℝ) + 2)) / s := by
  have hs0 : 0 < s := by linarith
  have hx := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hb := zb_bound (n + 1) s hs
  have hN := zN_bound n s hs
  have hden : s ^ 3 ≤ (s + 2 * (n : ℝ) + 1) * (s + 2 * (n : ℝ) + 2) * (2 * s + (n : ℝ) + 1) := by
    have h1 : s ≤ s + 2 * (n : ℝ) + 1 := by linarith
    have h2 : s ≤ s + 2 * (n : ℝ) + 2 := by linarith
    have h3 : s ≤ 2 * s + (n : ℝ) + 1 := by linarith
    calc s ^ 3 = s * s * s := by ring
      _ ≤ _ := by gcongr
  set K := ((n + 1).factorial : ℝ) ^ 2 * (((n + 1 : ℕ) : ℝ) + 1) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) + 2)
    with hK
  have hK0 : 0 ≤ K := by positivity
  have hMN : 0 ≤ zMN n := by unfold zMN; positivity
  unfold zG
  rw [abs_mul, abs_div, abs_of_pos (by positivity :
    (0 : ℝ) < (s + 2 * (n : ℝ) + 1) * (s + 2 * (n : ℝ) + 2) * (2 * s + (n : ℝ) + 1))]
  have hp : s ^ 4 ≤ s ^ (2 * (n + 1) + 3) := pow_le_pow_right₀ hs (by omega)
  calc |zN n s| / ((s + 2 * (n : ℝ) + 1) * (s + 2 * (n : ℝ) + 2) * (2 * s + (n : ℝ) + 1))
        * |zb (n + 1) s|
      ≤ (zMN n * s ^ 6) / s ^ 3 * (K / s ^ (2 * (n + 1) + 3)) := by
        gcongr
    _ ≤ (zMN n * s ^ 6) / s ^ 3 * (K / s ^ 4) := by
        gcongr
    _ = zMN n * K / s := by field_simp; try ring

lemma zG_one (n : ℕ) : zG n 1 = 0 := by
  unfold zG zb
  rw [zP_one]
  ring

lemma zB_rec (n : ℕ) :
    ((n : ℝ) + 1) ^ 3 * B n - zc n * B (n + 1) + ((n : ℝ) + 2) ^ 3 * B (n + 2) = 0 := by
  have hW := zlim (zG n) _ (zG_bound n)
  have e : (fun t : ℕ => ((n : ℝ) + 1) ^ 3 * zb n ((t + 1 : ℕ) : ℝ)
      - zc n * zb (n + 1) ((t + 1 : ℕ) : ℝ)
      + ((n : ℝ) + 2) ^ 3 * zb (n + 2) ((t + 1 : ℕ) : ℝ))
      = fun t : ℕ => zG n ((t + 1 + 1 : ℕ) : ℝ) - zG n ((t + 1 : ℕ) : ℝ) := by
    funext t
    rw [zkeyB n ((t + 1 : ℕ) : ℝ) (by positivity)]
    push_cast
    ring_nf
  have hsum : Summable (fun t : ℕ => zG n ((t + 1 + 1 : ℕ) : ℝ) - zG n ((t + 1 : ℕ) : ℝ)) := by
    rw [← e]
    exact (((zb_summable n).mul_left _).sub ((zb_summable (n + 1)).mul_left _)).add
      ((zb_summable (n + 2)).mul_left _)
  have ht := ztele (fun t : ℕ => zG n ((t + 1 : ℕ) : ℝ)) hW hsum
  rw [zB_eq, zB_eq, zB_eq]
  rw [← (zb_summable n).tsum_mul_left, ← (zb_summable (n + 1)).tsum_mul_left,
    ← (zb_summable (n + 2)).tsum_mul_left,
    ← ((zb_summable n).mul_left _).tsum_sub ((zb_summable (n + 1)).mul_left _),
    ← (((zb_summable n).mul_left _).sub ((zb_summable (n + 1)).mul_left _)).tsum_add
      ((zb_summable (n + 2)).mul_left _)]
  rw [e, ht]
  simp only [zero_add, Nat.cast_one]
  rw [zG_one]
  ring

lemma zS0 : A 0 + B 0 = 0 := by
  have e : ∀ s : ℝ, 0 < s → deriv (R 0) s + zb 0 s = 0 := by
    intro s hs
    have h : HasDerivAt (R 0) (2 * s⁻¹ * (-(s ^ 2)⁻¹)) s := by
      have e0 : R 0 = fun x => x⁻¹ * x⁻¹ := by
        funext x
        rw [zR_eq, zF_zero_fun]
        ring
      rw [e0]
      exact ((hasDerivAt_inv hs.ne').mul (hasDerivAt_inv hs.ne')).congr_deriv (by ring)
    rw [h.deriv]
    unfold zb
    rw [zP_zero, zE_zero, zD_zero]
    simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero]
    field_simp
    ring
  unfold A
  rw [zB_eq, ← (zA_summable 0).tsum_add (zb_summable 0)]
  have : (fun t : ℕ => deriv (R 0) ((t + 1 : ℕ) : ℝ) + zb 0 ((t + 1 : ℕ) : ℝ)) = fun _ => 0 := by
    funext t
    exact e _ (by positivity)
  rw [this, tsum_zero]

noncomputable def zG1 (s : ℝ) : ℝ := (s - 1) * (s - 2) / s ^ 4

lemma zS1 : A 1 + B 1 = 0 := by
  have e : ∀ s : ℝ, 0 < s → deriv (R 1) s + zb 1 s = zG1 (s + 1) - zG1 s := by
    intro s hs
    have hs1 : s + 1 ≠ 0 := by positivity
    have hF : zF 1 = fun x => x⁻¹ * ((x - 1) / (x + 1)) := by
      rw [zF_succ_fun, zF_zero_fun]
      funext x
      push_cast
      ring
    have hg : HasDerivAt (fun x : ℝ => (x - 1) / (x + 1)) (2 / (s + 1) ^ 2) s := by
      have := ((hasDerivAt_id' s).sub_const 1).div ((hasDerivAt_id' s).add_const 1) hs1
      exact this.congr_deriv (by ring)
    have hF' := (hasDerivAt_inv hs.ne').mul hg
    have h : HasDerivAt (R 1) (2 * (s⁻¹ * ((s - 1) / (s + 1)))
        * (-(s ^ 2)⁻¹ * ((s - 1) / (s + 1)) + s⁻¹ * (2 / (s + 1) ^ 2))) s := by
      have e0 : R 1 = fun x => (x⁻¹ * ((x - 1) / (x + 1))) * (x⁻¹ * ((x - 1) / (x + 1))) := by
        funext x
        rw [zR_eq, hF]
        ring
      rw [e0]
      exact (hF'.mul hF').congr_deriv (by simp only [Pi.mul_apply]; ring)
    rw [h.deriv]
    have hP1 : zP 1 s = s - 1 := by rw [zP_succ, zP_zero]; push_cast; ring
    have hD1 : zD 1 s = s * (s + 1) := by rw [zD_succ, zD_zero]; push_cast; ring
    have hE1 : zE 1 s = s + 2 := by
      rw [zE_X2]
      unfold zX
      simp
    unfold zb zG1
    rw [hP1, hD1, hE1]
    simp only [Nat.factorial_one, Nat.cast_one]
    field_simp
    ring
  have hlim : Filter.Tendsto (fun t : ℕ => zG1 ((t + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    apply zlim zG1 1
    intro s hs
    have hs0 : 0 < s := by linarith
    unfold zG1
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < s ^ 4), div_le_div_iff₀ (by positivity) hs0,
      abs_mul]
    have h1 : |s - 1| ≤ s := by rw [abs_le]; constructor <;> linarith
    have h2 : |s - 2| ≤ s := by rw [abs_le]; constructor <;> linarith
    have h3 : |s - 1| * |s - 2| ≤ s * s := mul_le_mul h1 h2 (abs_nonneg _) hs0.le
    have h4 : s ^ 2 ≤ s ^ 4 := pow_le_pow_right₀ hs (by norm_num)
    nlinarith
  have hs2 : Summable (fun t : ℕ => zG1 ((t + 1 + 1 : ℕ) : ℝ) - zG1 ((t + 1 : ℕ) : ℝ)) := by
    have := (zA_summable 1).add (zb_summable 1)
    refine this.congr (fun t => ?_)
    rw [e _ (by positivity)]
    push_cast
    ring_nf
  have ht := ztele (fun t : ℕ => zG1 ((t + 1 : ℕ) : ℝ)) hlim hs2
  unfold A
  rw [zB_eq, ← (zA_summable 1).tsum_add (zb_summable 1)]
  have : (fun t : ℕ => deriv (R 1) ((t + 1 : ℕ) : ℝ) + zb 1 ((t + 1 : ℕ) : ℝ))
      = fun t : ℕ => zG1 ((t + 1 + 1 : ℕ) : ℝ) - zG1 ((t + 1 : ℕ) : ℝ) := by
    funext t
    rw [e _ (by positivity)]
    push_cast
    ring_nf
  rw [this, ht]
  simp only [zero_add, Nat.cast_one]
  unfold zG1
  ring

lemma zS_all (n : ℕ) : A n + B n = 0 ∧ A (n + 1) + B (n + 1) = 0 := by
  induction n with
  | zero => exact ⟨zS0, zS1⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h := zA_rec n
    have h' := zB_rec n
    have hpos : (0 : ℝ) < ((n : ℝ) + 2) ^ 3 := by positivity
    have : ((n : ℝ) + 2) ^ 3 * (A (n + 2) + B (n + 2)) = 0 := by
      linear_combination h + h' - ((n : ℝ) + 1) ^ 3 * ih.1 + zc n * ih.2
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hpos.ne'
    · exact h0

end MO331466Corrected

open OMA.S_mo_331466 MO331466Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_331466.main := by
  intro n _
  have := (zS_all n).1
  linarith
