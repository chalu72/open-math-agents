import OMAStatements.S_mo_344266

import Mathlib

/-!
# MO 344266: the discrete decomposition space equals (E₀, E₁)_{α,∞}, with equivalent norms

Upper bound: for an admissible M, K(t,u) ≤ (B⁴/α + B²/(1−α))·M·t^α, by cutting the series at the first index with
θ > 1/t. Lower bound: if K(t,u) ≤ S·t^α, choose near-minimisers at t = 2^(−m), interpolate them linearly on the dyadic
levels and take difference quotients along θ; this gives the admissible constant 6(‖i‖+1)·S′ for every S′ > S.
The essential supremum is turned into a pointwise bound by the monotonicity of K in t.
-/

namespace Mo344266Corrected
open OMA.S_mo_344266 OMA.S_mo_344266

theorem p208_scale {x y B β : ℝ} (_hx : 0 < x) (hy : 0 < y) (hB : 1 ≤ B) (hyx : y ≤ B * x)
    (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) : x ^ (-β) ≤ B ^ 2 * y ^ (-β) := by
  have hB0 : 0 < B := by linarith
  have h1 : y / B ≤ x := by rw [div_le_iff₀ hB0]; linarith
  have h2 : x ^ (-β) ≤ (y / B) ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
  have h3 : (y / B) ^ (-β) = y ^ (-β) * B ^ β := by
    rw [Real.div_rpow hy.le hB0.le, Real.rpow_neg hB0.le β, div_inv_eq_mul]
  have h4 : B ^ β ≤ B ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le hB hβ2
  have h5 : B ^ (2:ℝ) = B ^ 2 := Real.rpow_two B
  have h6 : 0 < y ^ (-β) := Real.rpow_pos_of_pos hy _
  calc x ^ (-β) ≤ y ^ (-β) * B ^ β := by rw [← h3]; exact h2
    _ ≤ y ^ (-β) * B ^ 2 := by rw [← h5]; exact mul_le_mul_of_nonneg_left h4 h6.le
    _ = B ^ 2 * y ^ (-β) := by ring

theorem p208_bern {x y p : ℝ} (hx : 0 < x) (hy : 0 < y) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    x ^ p ≤ y ^ p * (1 + p * (x / y - 1)) := by
  have h := _root_.rpow_one_add_le_one_add_mul_self (s := x / y - 1)
    (by have := div_pos hx hy; linarith) hp0 hp1
  have e : 1 + (x / y - 1) = x / y := by ring
  rw [e, Real.div_rpow hx.le hy.le] at h
  have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy _
  rw [div_le_iff₀ hyp] at h
  linarith

theorem p208_R1 {x y B α : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hB : 1 ≤ B) (hyx : y ≤ B * x)
    (hα0 : 0 < α) (hα1 : α < 1) :
    (y - x) * x ^ (-α) ≤ B ^ 2 / (1 - α) * (y ^ (1 - α) - x ^ (1 - α)) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have h1 := p208_bern (p := 1 - α) hx hy (by linarith) (by linarith)
  have h2 : y ^ (1 - α) = y * y ^ (-α) := by
    rw [sub_eq_add_neg, Real.rpow_add hy, Real.rpow_one]
  have h3 := p208_scale (β := α) hx hy hB hyx hα0.le (by linarith)
  have h4 : 0 < y ^ (-α) := Real.rpow_pos_of_pos hy _
  have h5 : (1 - α) * ((y - x) * y ^ (-α)) ≤ y ^ (1 - α) - x ^ (1 - α) := by
    have : y ^ (1 - α) * (1 + (1 - α) * (x / y - 1))
        = y ^ (1 - α) - (1 - α) * ((y - x) * y ^ (-α)) := by
      rw [h2]; field_simp; ring
    linarith
  have h6 : (y - x) * x ^ (-α) ≤ B ^ 2 * ((y - x) * y ^ (-α)) := by
    have : 0 ≤ y - x := by linarith
    linarith [mul_le_mul_of_nonneg_left h3 this]
  have h7 : 0 < 1 - α := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h7]
  have hB2 : 0 ≤ B ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_left h5 hB2, mul_le_mul_of_nonneg_left h6 h7.le]

theorem p208_R2 {x y B α : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hB : 1 ≤ B) (hyx : y ≤ B * x)
    (hα0 : 0 < α) (hα1 : α < 1) :
    (y - x) * x ^ (-α - 1) ≤ B ^ 2 / α * (x ^ (-α) - y ^ (-α)) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have h1 := p208_bern (p := α) hx hy hα0.le hα1.le
  have hxa : 0 < x ^ α := Real.rpow_pos_of_pos hx _
  have hya : 0 < y ^ α := Real.rpow_pos_of_pos hy _
  have hr : 0 < x / y := div_pos hx hy
  have hr1 : x / y ≤ 1 := (div_le_one hy).2 hxy
  have hq0 : 0 < 1 + α * (x / y - 1) := by linarith [mul_pos hα0 hr]
  have hq1 : 1 + α * (x / y - 1) ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left hr1 hα0.le]
  have e1 : x ^ (-α) = (x ^ α)⁻¹ := Real.rpow_neg hx.le _
  have e2 : y ^ (-α) = (y ^ α)⁻¹ := Real.rpow_neg hy.le _
  have hk : (2 - (1 + α * (x / y - 1))) * x ^ α ≤ y ^ α := by
    linarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 2 - (1 + α * (x / y - 1))),
      mul_nonneg hya.le (sq_nonneg ((1 + α * (x / y - 1)) - 1))]
  have h2 : (y ^ α)⁻¹ * (2 - (1 + α * (x / y - 1))) ≤ (x ^ α)⁻¹ := by
    rw [inv_mul_le_iff₀ hya, ← div_eq_mul_inv, le_div_iff₀ hxa]
    exact hk
  have e3 : y ^ (-α - 1) = y ^ (-α) / y := Real.rpow_sub_one hy.ne' _
  have h3 := p208_scale (β := α + 1) hx hy hB hyx (by linarith) (by linarith)
  have e4 : -(α + 1) = -α - 1 := by ring
  rw [e4] at h3
  have h5 : α * ((y - x) * y ^ (-α - 1)) ≤ x ^ (-α) - y ^ (-α) := by
    have : α * ((y - x) * y ^ (-α - 1)) = (y ^ α)⁻¹ * (1 - (1 + α * (x / y - 1))) := by
      rw [e3, e2]; field_simp; ring
    rw [this, e1, e2]; linarith
  have h6 : (y - x) * x ^ (-α - 1) ≤ B ^ 2 * ((y - x) * y ^ (-α - 1)) := by
    have : 0 ≤ y - x := by linarith
    linarith [mul_le_mul_of_nonneg_left h3 this]
  rw [div_mul_eq_mul_div, le_div_iff₀ hα0]
  have hB2 : 0 ≤ B ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_left h5 hB2, mul_le_mul_of_nonneg_left h6 hα0.le]

theorem p208_scale1 {x y B β : ℝ} (hy : 0 < y) (hB : 1 ≤ B) (hyx : y ≤ B * x)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : x ^ (-β) ≤ B * y ^ (-β) := by
  have hB0 : 0 < B := by linarith
  have h1 : y / B ≤ x := by rw [div_le_iff₀ hB0]; linarith
  have h2 : x ^ (-β) ≤ (y / B) ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
  have h3 : (y / B) ^ (-β) = y ^ (-β) * B ^ β := by
    rw [Real.div_rpow hy.le hB0.le, Real.rpow_neg hB0.le β, div_inv_eq_mul]
  have h4 : B ^ β ≤ B ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hB hβ1
  rw [Real.rpow_one] at h4
  have h6 : 0 < y ^ (-β) := Real.rpow_pos_of_pos hy _
  calc x ^ (-β) ≤ y ^ (-β) * B ^ β := by rw [← h3]; exact h2
    _ ≤ y ^ (-β) * B := mul_le_mul_of_nonneg_left h4 h6.le
    _ = B * y ^ (-β) := by ring

theorem p208_K_bdd {R X Y : Type*} [RCLike R] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace R X] [NormedSpace R Y] (i : Y →L[R] X) {t : ℝ} (ht : 0 ≤ t) (u : X) :
    BddBelow (Set.range fun v : Y => ‖u - i v‖ + t * ‖v‖) :=
  ⟨0, by rintro _ ⟨v, rfl⟩; exact add_nonneg (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))⟩

theorem p208_K_le {R X Y : Type*} [RCLike R] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace R X] [NormedSpace R Y] (i : Y →L[R] X) {t : ℝ} (ht : 0 ≤ t) (u : X) (v : Y) :
    kFunctional i t u ≤ ‖u - i v‖ + t * ‖v‖ :=
  ciInf_le (p208_K_bdd i ht u) v

theorem p208_K_nonneg {R X Y : Type*} [RCLike R] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace R X] [NormedSpace R Y] (i : Y →L[R] X) {t : ℝ} (ht : 0 ≤ t) (u : X) :
    0 ≤ kFunctional i t u :=
  le_ciInf fun _ => add_nonneg (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))

theorem p208_K_mono {R X Y : Type*} [RCLike R] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace R X] [NormedSpace R Y] (i : Y →L[R] X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (u : X) : kFunctional i s u ≤ kFunctional i t u :=
  ciInf_mono (p208_K_bdd i hs u) fun v =>
    add_le_add_right (mul_le_mul_of_nonneg_right hst (norm_nonneg v)) _

theorem p208_tel {X : Type*} [NormedAddCommGroup X] (a : ℕ → X) (f : ℕ → ℝ)
    (h : ∀ j, ‖a j‖ ≤ f (j + 1) - f j) (n k : ℕ) :
    ‖(Finset.range (n + k)).sum a - (Finset.range n).sum a‖ ≤ f (n + k) - f n := by
  induction k with
  | zero => simp only [Nat.add_zero, sub_self, norm_zero, le_refl]
  | succ k ih =>
    have e : (Finset.range (n + (k + 1))).sum a - (Finset.range n).sum a
        = ((Finset.range (n + k)).sum a - (Finset.range n).sum a) + a (n + k) := by
      rw [← add_assoc, Finset.sum_range_succ]; abel
    rw [e]
    have h1 := h (n + k)
    have h2 := norm_add_le ((Finset.range (n + k)).sum a - (Finset.range n).sum a) (a (n + k))
    have e2 : n + (k + 1) = n + k + 1 := rfl
    rw [e2]
    linarith

theorem p208_basic {R X Y : Type*} [RCLike R] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace R X] [NormedSpace R Y] (i : Y →L[R] X) (θ : ℕ → ℝ) (hθ : StrictMono θ)
    (h0 : θ 0 = 1) (B : ℝ) (hB : ∀ j : ℕ, θ (j + 1) / θ j ≤ B) :
    (∀ j, 1 ≤ θ j) ∧ 1 ≤ B ∧ (∀ j, θ (j + 1) ≤ B * θ j) ∧
      ∀ (α : ℝ) (u : X) (M : ℝ), M ∈ admissibleBounds i θ α u → 0 ≤ M := by
  have hpos : ∀ j, 1 ≤ θ j := fun j => by
    have := hθ.monotone (Nat.zero_le j); rw [h0] at this; exact this
  refine ⟨hpos, ?_, fun j => ?_, ?_⟩
  · have h1 := hB 0
    have h2 := hθ (Nat.lt_succ_self 0)
    rw [h0] at h1 h2
    rw [div_one] at h1
    linarith
  · have := hB j
    rwa [div_le_iff₀ (by linarith [hpos j])] at this
  · rintro α u M ⟨v, -, hb⟩
    have := (hb 0).2
    rw [h0] at this
    simp only [Real.rpow_eq_pow, Real.one_rpow, mul_one] at this
    exact le_trans (norm_nonneg _) this

theorem p208_upper_n {R X Y : Type*} [RCLike R] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace R X] [NormedSpace R Y] (i : Y →L[R] X) (θ : ℕ → ℝ) (hθ : StrictMono θ)
    (h0 : θ 0 = 1) (B : ℝ) (hB : ∀ j : ℕ, θ (j + 1) / θ j ≤ B) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α < 1) (u : X) (M : ℝ) (hM : M ∈ admissibleBounds i θ α u) (t : ℝ) (ht : 0 ≤ t)
    (n : ℕ) :
    kFunctional i t u ≤ M * (B ^ 2 / α) * θ n ^ (-α)
      + t * (M * (B ^ 2 / (1 - α)) * (θ n ^ (1 - α) - 1)) := by
  obtain ⟨hge, hB1, hBj, hM0'⟩ := p208_basic i θ hθ h0 B hB
  have hM0 : 0 ≤ M := hM0' α u M hM
  have hpos : ∀ j, 0 < θ j := fun j => by linarith [hge j]
  obtain ⟨v, hv, hb⟩ := hM
  have hd : ∀ j, 0 ≤ θ (j + 1) - θ j := fun j => by
    have := hθ (Nat.lt_succ_self j); linarith
  have hstep : ∀ j, ‖(algebraMap ℝ R (θ (j + 1) - θ j)) • v j‖
      ≤ M * (B ^ 2 / (1 - α)) * θ (j + 1) ^ (1 - α) - M * (B ^ 2 / (1 - α)) * θ j ^ (1 - α) :=
    fun j => by
    rw [norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_of_nonneg (hd j)]
    have h1 := (hb j).2
    simp only [Real.rpow_eq_pow] at h1
    have h2 := p208_R1 (hpos j) (by linarith [hd j]) hB1 (hBj j) hα0 hα1
    calc (θ (j + 1) - θ j) * ‖v j‖ ≤ (θ (j + 1) - θ j) * (M * θ j ^ (-α)) :=
          mul_le_mul_of_nonneg_left h1 (hd j)
      _ = M * ((θ (j + 1) - θ j) * θ j ^ (-α)) := by ring
      _ ≤ M * (B ^ 2 / (1 - α) * (θ (j + 1) ^ (1 - α) - θ j ^ (1 - α))) :=
          mul_le_mul_of_nonneg_left h2 hM0
      _ = _ := by ring
  have hstep' : ∀ j, ‖(algebraMap ℝ R (θ (j + 1) - θ j)) • i (v j)‖
      ≤ -(M * (B ^ 2 / α) * θ (j + 1) ^ (-α)) - -(M * (B ^ 2 / α) * θ j ^ (-α)) :=
    fun j => by
    rw [norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_of_nonneg (hd j)]
    have h1 := (hb j).1
    simp only [Real.rpow_eq_pow] at h1
    have h2 := p208_R2 (hpos j) (by linarith [hd j]) hB1 (hBj j) hα0 hα1
    calc (θ (j + 1) - θ j) * ‖i (v j)‖ ≤ (θ (j + 1) - θ j) * (M * θ j ^ (-α - 1)) :=
          mul_le_mul_of_nonneg_left h1 (hd j)
      _ = M * ((θ (j + 1) - θ j) * θ j ^ (-α - 1)) := by ring
      _ ≤ M * (B ^ 2 / α * (θ j ^ (-α) - θ (j + 1) ^ (-α))) :=
          mul_le_mul_of_nonneg_left h2 hM0
      _ = _ := by ring
  have hw : ‖(Finset.range n).sum fun j => (algebraMap ℝ R (θ (j + 1) - θ j)) • v j‖
      ≤ M * (B ^ 2 / (1 - α)) * (θ n ^ (1 - α) - 1) := by
    have h := p208_tel (fun j => (algebraMap ℝ R (θ (j + 1) - θ j)) • v j)
      (fun j => M * (B ^ 2 / (1 - α)) * θ j ^ (1 - α)) hstep 0 n
    simp only [Nat.zero_add, Finset.range_zero, Finset.sum_empty, sub_zero, h0,
      Real.one_rpow] at h
    linarith
  have hlim : ‖u - (Finset.range n).sum fun j => (algebraMap ℝ R (θ (j + 1) - θ j)) • i (v j)‖
      ≤ M * (B ^ 2 / α) * θ n ^ (-α) := by
    refine le_of_tendsto ((hv.sub_const _).norm) (Filter.eventually_atTop.2 ⟨n, fun N hN => ?_⟩)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    have h := p208_tel (fun j => (algebraMap ℝ R (θ (j + 1) - θ j)) • i (v j))
      (fun j => -(M * (B ^ 2 / α) * θ j ^ (-α))) hstep' n k
    have h3 : 0 ≤ M * (B ^ 2 / α) * θ (n + k) ^ (-α) :=
      mul_nonneg (mul_nonneg hM0 (by positivity)) (Real.rpow_nonneg (hpos _).le _)
    have h' : ‖((Finset.range (n + k)).sum fun j => (algebraMap ℝ R (θ (j + 1) - θ j)) • i (v j))
        - (Finset.range n).sum fun j => (algebraMap ℝ R (θ (j + 1) - θ j)) • i (v j)‖
        ≤ -(M * (B ^ 2 / α) * θ (n + k) ^ (-α)) - -(M * (B ^ 2 / α) * θ n ^ (-α)) := h
    exact le_trans h' (by linarith)
  have hiw : i ((Finset.range n).sum fun j => (algebraMap ℝ R (θ (j + 1) - θ j)) • v j)
      = (Finset.range n).sum fun j => (algebraMap ℝ R (θ (j + 1) - θ j)) • i (v j) := by
    simp only [map_sum, map_smul]
  calc kFunctional i t u
      ≤ ‖u - i ((Finset.range n).sum fun j => (algebraMap ℝ R (θ (j + 1) - θ j)) • v j)‖
        + t * ‖(Finset.range n).sum fun j => (algebraMap ℝ R (θ (j + 1) - θ j)) • v j‖ :=
        p208_K_le i ht u _
    _ ≤ _ := by
        rw [hiw]
        exact add_le_add hlim (mul_le_mul_of_nonneg_left hw ht)

theorem p208_upper {R X Y : Type*} [RCLike R] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace R X] [NormedSpace R Y] (i : Y →L[R] X) (θ : ℕ → ℝ) (hθ : StrictMono θ)
    (h0 : θ 0 = 1) (B : ℝ) (hB : ∀ j : ℕ, θ (j + 1) / θ j ≤ B)
    (hT : Filter.Tendsto θ Filter.atTop Filter.atTop) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α < 1) (u : X) (M : ℝ) (hM : M ∈ admissibleBounds i θ α u) (t : ℝ) (ht : 0 < t) :
    kFunctional i t u ≤ (B ^ 4 / α + B ^ 2 / (1 - α)) * M * t ^ α := by
  obtain ⟨hge, hB1, hBj, hM0'⟩ := p208_basic i θ hθ h0 B hB
  have hM0 : 0 ≤ M := hM0' α u M hM
  have hpos : ∀ j, 0 < θ j := fun j => by linarith [hge j]
  have hta : 0 < t ^ α := Real.rpow_pos_of_pos ht _
  have hB2 : (0:ℝ) ≤ B ^ 2 := by positivity
  have hc1 : 0 ≤ B ^ 2 / α := div_nonneg hB2 hα0.le
  have hc2 : 0 ≤ B ^ 2 / (1 - α) := div_nonneg hB2 (by linarith)
  have hB24 : B ^ 2 ≤ B ^ 4 := pow_le_pow_right₀ hB1 (by norm_num)
  have hc3 : B ^ 2 / α ≤ B ^ 4 / α := div_le_div_of_nonneg_right hB24 hα0.le
  rcases le_or_gt 1 t with h1 | h1
  · have h := p208_upper_n i θ hθ h0 B hB α hα0 hα1 u M hM t ht.le 0
    rw [h0, Real.one_rpow, Real.one_rpow, sub_self, mul_zero, mul_zero, add_zero, mul_one] at h
    have h2 : 1 ≤ t ^ α := Real.one_le_rpow h1 hα0.le
    have h4 : 0 ≤ (B ^ 4 / α + B ^ 2 / (1 - α)) * M :=
      mul_nonneg (by linarith) hM0
    calc kFunctional i t u ≤ M * (B ^ 2 / α) := h
      _ ≤ (B ^ 4 / α + B ^ 2 / (1 - α)) * M * 1 := by
          linarith [mul_le_mul_of_nonneg_left hc3 hM0, mul_nonneg hc2 hM0]
      _ ≤ (B ^ 4 / α + B ^ 2 / (1 - α)) * M * t ^ α := mul_le_mul_of_nonneg_left h2 h4
  · have hex : ∃ n, 1 / t < θ (n + 1) := by
      obtain ⟨m, hm⟩ := (hT.eventually (Filter.eventually_gt_atTop (1 / t))).exists
      exact ⟨m, lt_trans hm (hθ (Nat.lt_succ_self m))⟩
    classical
    have hn := Nat.find_spec hex
    have hmin : θ (Nat.find hex) ≤ 1 / t := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with hz | hz
      · rw [hz, h0, le_div_iff₀ ht]; linarith
      · have := Nat.find_min hex (Nat.sub_lt hz Nat.one_pos)
        rw [Nat.sub_add_cancel hz] at this
        exact not_lt.1 this
    generalize Nat.find hex = n at hn hmin
    have h := p208_upper_n i θ hθ h0 B hB α hα0 hα1 u M hM t ht.le n
    have ht1 : 0 < 1 / t := by positivity
    have e1 : (1 / t) ^ (-α) = t ^ α := by
      rw [one_div, Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv]
    have h2 : θ n ^ (-α) ≤ B ^ 2 * t ^ α := by
      rw [← e1]
      exact p208_scale (hpos n) ht1 hB1 (le_trans hn.le (hBj n)) hα0.le (by linarith)
    have h3 : θ n ^ (1 - α) ≤ (1 / t) ^ (1 - α) :=
      Real.rpow_le_rpow (hpos n).le hmin (by linarith)
    have e2 : t * (1 / t) ^ (1 - α) = t ^ α := by
      rw [one_div, Real.inv_rpow ht.le, Real.rpow_sub ht, Real.rpow_one]; field_simp
    have h4 : t * (θ n ^ (1 - α) - 1) ≤ t ^ α := by
      rw [← e2]; linarith [mul_le_mul_of_nonneg_left h3 ht.le]
    calc kFunctional i t u ≤ M * (B ^ 2 / α) * θ n ^ (-α)
          + t * (M * (B ^ 2 / (1 - α)) * (θ n ^ (1 - α) - 1)) := h
      _ = M * (B ^ 2 / α) * θ n ^ (-α)
          + M * (B ^ 2 / (1 - α)) * (t * (θ n ^ (1 - α) - 1)) := by ring
      _ ≤ M * (B ^ 2 / α) * (B ^ 2 * t ^ α) + M * (B ^ 2 / (1 - α)) * t ^ α :=
          add_le_add (mul_le_mul_of_nonneg_left h2 (mul_nonneg hM0 hc1))
            (mul_le_mul_of_nonneg_left h4 (mul_nonneg hM0 hc2))
      _ = (B ^ 4 / α + B ^ 2 / (1 - α)) * M * t ^ α := by ring

noncomputable def p208_g (R : Type*) {F : Type*} [RCLike R] [NormedAddCommGroup F]
    [NormedSpace R F] (e : ℕ → F) (x : ℝ) : F :=
  e (Nat.log 2 ⌊x⌋₊) + (algebraMap ℝ R (x / 2 ^ (Nat.log 2 ⌊x⌋₊) - 1)) •
    (e (Nat.log 2 ⌊x⌋₊ + 1) - e (Nat.log 2 ⌊x⌋₊))

theorem p208_level {x : ℝ} (hx : 1 ≤ x) :
    (2:ℝ) ^ (Nat.log 2 ⌊x⌋₊) ≤ x ∧ x < 2 ^ (Nat.log 2 ⌊x⌋₊ + 1) := by
  have hx0 : 0 ≤ x := by linarith
  have hf : ⌊x⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; exact hx)
    omega
  constructor
  · have h1 := Nat.pow_log_le_self 2 hf
    have h2 : ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
    have h3 := Nat.floor_le hx0
    push_cast at h2
    linarith
  · have h1 : ⌊x⌋₊ < 2 ^ (Nat.log 2 ⌊x⌋₊ + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) ⌊x⌋₊
    have h2 := (Nat.floor_lt hx0).1 h1
    push_cast at h2
    exact h2

theorem p208_g_eq (R : Type*) {F : Type*} [RCLike R] [NormedAddCommGroup F] [NormedSpace R F]
    (e : ℕ → F) (m : ℕ) {x : ℝ} (h1 : (2:ℝ) ^ m ≤ x) (h2 : x ≤ 2 ^ (m + 1)) :
    p208_g R e x = e m + (algebraMap ℝ R (x / 2 ^ m - 1)) • (e (m + 1) - e m) := by
  have hx0 : 0 ≤ x := le_trans (by positivity) h1
  rcases lt_or_eq_of_le h2 with h | h
  · have hl : Nat.log 2 ⌊x⌋₊ = m := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · apply Nat.le_floor
        push_cast
        exact h1
      · rw [Nat.floor_lt hx0]
        push_cast
        exact h
    unfold p208_g
    rw [hl]
  · have hc : ((2 ^ (m + 1) : ℕ) : ℝ) = (2:ℝ) ^ (m + 1) := by push_cast; rfl
    have hl : Nat.log 2 ⌊x⌋₊ = m + 1 := by
      rw [h, ← hc, Nat.floor_natCast]
      exact Nat.log_pow (by norm_num) _
    unfold p208_g
    rw [hl, h]
    have hp : (2:ℝ) ^ (m + 1) ≠ 0 := by positivity
    have e1 : (2:ℝ) ^ (m + 1) / 2 ^ (m + 1) - 1 = 0 := by rw [div_self hp]; ring
    have e2 : (2:ℝ) ^ (m + 1) / 2 ^ m - 1 = 1 := by
      rw [pow_succ, mul_div_cancel_left₀ _ (by positivity)]; ring
    rw [e1, e2, map_zero, zero_smul, map_one, one_smul]
    abel

theorem p208_lip (R : Type*) {F : Type*} [RCLike R] [NormedAddCommGroup F] [NormedSpace R F]
    (e : ℕ → F) (D β : ℝ) (hD : 0 ≤ D) (hβ : 0 ≤ β)
    (he : ∀ m, ‖e (m + 1) - e m‖ ≤ D * 2 ^ m * ((2:ℝ) ^ (m + 1)) ^ (-β)) (n : ℕ) :
    ∀ (m : ℕ) (x y : ℝ), (2:ℝ) ^ m ≤ x → x ≤ y → y ≤ 2 ^ (m + n) →
      ‖p208_g R e y - p208_g R e x‖ ≤ D * (y - x) * x ^ (-β) := by
  induction n with
  | zero =>
    intro m x y h1 h2 h3
    have : x = y := le_antisymm h2 (le_trans h3 (by rw [Nat.add_zero]; exact h1))
    subst this
    simp only [sub_self, norm_zero, mul_zero, zero_mul, le_refl]
  | succ n ih =>
    intro m x y h1 h2 h3
    have hx : 0 < x := lt_of_lt_of_le (by positivity) h1
    have single : ∀ a b : ℝ, (2:ℝ) ^ (m + n) ≤ a → a ≤ b → b ≤ 2 ^ (m + n + 1) →
        ‖p208_g R e b - p208_g R e a‖ ≤ D * (b - a) * a ^ (-β) := by
      intro a b ha hab hb
      have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
      rw [p208_g_eq R e (m + n) (le_trans ha hab) hb, p208_g_eq R e (m + n) ha (le_trans hab hb)]
      have e1 : e (m + n) + (algebraMap ℝ R (b / 2 ^ (m + n) - 1)) • (e (m + n + 1) - e (m + n))
          - (e (m + n) + (algebraMap ℝ R (a / 2 ^ (m + n) - 1)) • (e (m + n + 1) - e (m + n)))
          = (algebraMap ℝ R ((b - a) / 2 ^ (m + n))) • (e (m + n + 1) - e (m + n)) := by
        rw [add_sub_add_left_eq_sub, ← sub_smul, ← map_sub]
        congr 2
        ring
      have hp : (0:ℝ) < 2 ^ (m + n) := by positivity
      have hba : 0 ≤ b - a := by linarith
      rw [e1, norm_smul, norm_algebraMap', Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hba hp.le)]
      have h4 := he (m + n)
      have h5 : ((2:ℝ) ^ (m + n + 1)) ^ (-β) ≤ a ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos ha0 (le_trans hab hb) (by linarith)
      calc (b - a) / 2 ^ (m + n) * ‖e (m + n + 1) - e (m + n)‖
          ≤ (b - a) / 2 ^ (m + n) * (D * 2 ^ (m + n) * ((2:ℝ) ^ (m + n + 1)) ^ (-β)) :=
            mul_le_mul_of_nonneg_left h4 (div_nonneg hba hp.le)
        _ = D * (b - a) * ((2:ℝ) ^ (m + n + 1)) ^ (-β) := by
            rw [div_mul_eq_mul_div, div_eq_iff hp.ne']; ring
        _ ≤ D * (b - a) * a ^ (-β) := mul_le_mul_of_nonneg_left h5 (mul_nonneg hD hba)
    rcases le_total y ((2:ℝ) ^ (m + n)) with hy | hy
    · exact ih m x y h1 h2 hy
    · rcases le_total ((2:ℝ) ^ (m + n)) x with hx2 | hx2
      · exact single x y hx2 h2 h3
      · have hz := ih m x ((2:ℝ) ^ (m + n)) h1 hx2 le_rfl
        have hs := single ((2:ℝ) ^ (m + n)) y le_rfl hy h3
        have h6 : ((2:ℝ) ^ (m + n)) ^ (-β) ≤ x ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos hx hx2 (by linarith)
        have eq1 : p208_g R e y - p208_g R e x
            = (p208_g R e y - p208_g R e ((2:ℝ) ^ (m + n)))
              + (p208_g R e ((2:ℝ) ^ (m + n)) - p208_g R e x) := by abel
        rw [eq1]
        have h7 := norm_add_le (p208_g R e y - p208_g R e ((2:ℝ) ^ (m + n)))
          (p208_g R e ((2:ℝ) ^ (m + n)) - p208_g R e x)
        have h8 := mul_le_mul_of_nonneg_left h6 (mul_nonneg hD (sub_nonneg.2 hy))
        linarith

theorem p208_lower_core {R X Y : Type*} [RCLike R] [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace R X] [NormedSpace R Y] (i : Y →L[R] X) (θ : ℕ → ℝ)
    (hθ : StrictMono θ) (h0 : θ 0 = 1) (hT : Filter.Tendsto θ Filter.atTop Filter.atTop)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (u : X) (A : ℝ) (hA : 0 ≤ A) (c : ℕ → Y)
    (hc0 : c 0 = 0) (h1 : ∀ m, ‖u - i (c m)‖ ≤ A * ((2:ℝ) ^ m) ^ (-α))
    (h2 : ∀ m, ‖c m‖ ≤ A * 2 ^ m * ((2:ℝ) ^ m) ^ (-α)) :
    6 * A ∈ admissibleBounds i θ α u := by
  have hge : ∀ j, 1 ≤ θ j := fun j => by
    have := hθ.monotone (Nat.zero_le j); rw [h0] at this; exact this
  have hd : ∀ j, 0 < θ (j + 1) - θ j := fun j => by
    have := hθ (Nat.lt_succ_self j); linarith
  have hP : ∀ m : ℕ, 0 ≤ ((2:ℝ) ^ m) ^ (-α) := fun m => Real.rpow_nonneg (by positivity) _
  have hP01 : ∀ m : ℕ, ((2:ℝ) ^ m) ^ (-α) ≤ 2 * ((2:ℝ) ^ (m + 1)) ^ (-α) := fun m =>
    p208_scale1 (by positivity) (by norm_num) (by rw [pow_succ]; linarith) hα0.le hα1.le
  have hP10 : ∀ m : ℕ, ((2:ℝ) ^ (m + 1)) ^ (-α) ≤ ((2:ℝ) ^ m) ^ (-α) := fun m =>
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)) (by linarith)
  have h6A : 0 ≤ 6 * A := by linarith
  have hd1 : ∀ m, ‖c (m + 1) - c m‖ ≤ 6 * A * 2 ^ m * ((2:ℝ) ^ (m + 1)) ^ (-α) := fun m => by
    have k0 := norm_sub_le (c (m + 1)) (c m)
    have k1 := h2 (m + 1)
    have k2 := h2 m
    have ha : (0:ℝ) < 2 ^ m := by positivity
    have k3 : A * 2 ^ m * ((2:ℝ) ^ m) ^ (-α) ≤ A * 2 ^ m * (2 * ((2:ℝ) ^ (m + 1)) ^ (-α)) :=
      mul_le_mul_of_nonneg_left (hP01 m) (mul_nonneg hA ha.le)
    have k4 : 0 ≤ A * 2 ^ m * ((2:ℝ) ^ (m + 1)) ^ (-α) :=
      mul_nonneg (mul_nonneg hA ha.le) (hP (m + 1))
    have k5 : ∀ P : ℝ, A * 2 ^ (m + 1) * P = 2 * (A * 2 ^ m * P) := fun P => by
      rw [pow_succ]; ring
    rw [k5] at k1
    linarith
  have hd0 : ∀ m, ‖i (c (m + 1)) - i (c m)‖
      ≤ 6 * A * 2 ^ m * ((2:ℝ) ^ (m + 1)) ^ (-(α + 1)) := fun m => by
    have e1 : i (c (m + 1)) - i (c m) = (u - i (c m)) - (u - i (c (m + 1))) := by abel
    have k0 := norm_sub_le (u - i (c m)) (u - i (c (m + 1)))
    rw [← e1] at k0
    have k1 := h1 (m + 1)
    have k2 := h1 m
    have ha : (0:ℝ) < 2 ^ (m + 1) := by positivity
    have e2 : ((2:ℝ) ^ (m + 1)) ^ (-(α + 1)) = ((2:ℝ) ^ (m + 1)) ^ (-α) / 2 ^ (m + 1) := by
      rw [neg_add', Real.rpow_sub_one ha.ne']
    have e3 : ∀ P : ℝ, 6 * A * 2 ^ m * (P / 2 ^ (m + 1)) = 3 * (A * P) := fun P => by
      have hm : (2:ℝ) ^ m ≠ 0 := by positivity
      rw [pow_succ, mul_div_assoc', div_eq_iff (by positivity)]; ring
    have k3 := mul_le_mul_of_nonneg_left (hP01 m) hA
    rw [e2, e3]
    linarith
  have hlipY : ∀ x y : ℝ, 1 ≤ x → x ≤ y →
      ‖p208_g R c y - p208_g R c x‖ ≤ 6 * A * (y - x) * x ^ (-α) := fun x y hx hxy => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt y (by norm_num : (1:ℝ) < 2)
    exact p208_lip R c (6 * A) α h6A hα0.le hd1 n 0 x y (by rw [pow_zero]; exact hx) hxy
      (by rw [Nat.zero_add]; exact hn.le)
  have hlipX : ∀ x y : ℝ, 1 ≤ x → x ≤ y →
      ‖p208_g R (fun m => i (c m)) y - p208_g R (fun m => i (c m)) x‖
        ≤ 6 * A * (y - x) * x ^ (-(α + 1)) := fun x y hx hxy => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt y (by norm_num : (1:ℝ) < 2)
    exact p208_lip R (fun m => i (c m)) (6 * A) (α + 1) h6A (by linarith) hd0 n 0 x y
      (by rw [pow_zero]; exact hx) hxy (by rw [Nat.zero_add]; exact hn.le)
  have hig : ∀ x : ℝ, i (p208_g R c x) = p208_g R (fun m => i (c m)) x := fun x => by
    simp only [p208_g, map_add, map_smul, map_sub]
  have hg0 : p208_g R c (θ 0) = 0 := by
    rw [h0, p208_g_eq R c 0 (by norm_num) (by norm_num), hc0]
    simp only [pow_zero, div_one, sub_self, map_zero, zero_smul, add_zero]
  have hb : ∀ x : ℝ, 1 ≤ x → ‖i (p208_g R c x) - u‖ ≤ 6 * A * x ^ (-α) := by
    intro x hx
    obtain ⟨l1, l2⟩ := p208_level hx
    generalize Nat.log 2 ⌊x⌋₊ = m at l1 l2
    rw [p208_g_eq R c m l1 l2.le]
    have hx0 : 0 < x := by linarith
    have hm : (0:ℝ) < 2 ^ m := by positivity
    rw [pow_succ] at l2
    have hl0 : 0 ≤ x / 2 ^ m - 1 := by rw [sub_nonneg, le_div_iff₀ hm]; linarith
    have hl1 : x / 2 ^ m - 1 ≤ 1 := by rw [sub_le_iff_le_add, div_le_iff₀ hm]; linarith
    have e1 : i (c m + (algebraMap ℝ R (x / 2 ^ m - 1)) • (c (m + 1) - c m)) - u
        = (algebraMap ℝ R (x / 2 ^ m - 1)) • ((u - i (c m)) - (u - i (c (m + 1))))
          - (u - i (c m)) := by
      have e0 : (u - i (c m)) - (u - i (c (m + 1))) = i (c (m + 1)) - i (c m) := by abel
      rw [map_add, map_smul, i.map_sub, e0]
      abel
    rw [e1]
    have k0 := norm_sub_le
      ((algebraMap ℝ R (x / 2 ^ m - 1)) • ((u - i (c m)) - (u - i (c (m + 1))))) (u - i (c m))
    have k1 : ‖(algebraMap ℝ R (x / 2 ^ m - 1)) • ((u - i (c m)) - (u - i (c (m + 1))))‖
        ≤ 1 * ‖(u - i (c m)) - (u - i (c (m + 1)))‖ := by
      rw [norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_of_nonneg hl0]
      exact mul_le_mul_of_nonneg_right hl1 (norm_nonneg _)
    have k2 := norm_sub_le (u - i (c m)) (u - i (c (m + 1)))
    have k3 := h1 m
    have k4 := h1 (m + 1)
    have k5 := mul_le_mul_of_nonneg_left (hP10 m) hA
    have k6 : ((2:ℝ) ^ m) ^ (-α) ≤ 2 * x ^ (-α) :=
      p208_scale1 hx0 (by norm_num) (by linarith) hα0.le hα1.le
    have k7 := mul_le_mul_of_nonneg_left k6 hA
    linarith
  refine ⟨fun j => (algebraMap ℝ R (1 / (θ (j + 1) - θ j))) •
    (p208_g R c (θ (j + 1)) - p208_g R c (θ j)), ?_, fun j => ⟨?_, ?_⟩⟩
  · have hsum : ∀ n : ℕ, ((Finset.range n).sum fun j => (algebraMap ℝ R (θ (j + 1) - θ j)) •
        i ((algebraMap ℝ R (1 / (θ (j + 1) - θ j))) •
          (p208_g R c (θ (j + 1)) - p208_g R c (θ j))))
        = i (p208_g R c (θ n)) := by
      intro n
      have e : ∀ j, (algebraMap ℝ R (θ (j + 1) - θ j)) •
          i ((algebraMap ℝ R (1 / (θ (j + 1) - θ j))) •
            (p208_g R c (θ (j + 1)) - p208_g R c (θ j)))
          = i (p208_g R c (θ (j + 1))) - i (p208_g R c (θ j)) := fun j => by
        rw [map_smul, smul_smul, ← map_mul, mul_one_div_cancel (hd j).ne', map_one, one_smul,
          map_sub]
      simp only [e]
      rw [Finset.sum_range_sub (fun j => i (p208_g R c (θ j))), hg0, map_zero, sub_zero]
    refine (Filter.tendsto_congr hsum).2 ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => hb (θ n) (hge n)) ?_
    have := ((tendsto_rpow_neg_atTop hα0).comp hT).const_mul (6 * A)
    rw [mul_zero] at this
    exact this
  · show ‖i ((algebraMap ℝ R (1 / (θ (j + 1) - θ j))) •
      (p208_g R c (θ (j + 1)) - p208_g R c (θ j)))‖ ≤ 6 * A * (θ j) ^ (-α - 1)
    rw [map_smul, map_sub, hig, hig, norm_smul, norm_algebraMap', Real.norm_eq_abs,
      abs_of_nonneg (one_div_nonneg.2 (hd j).le), one_div, inv_mul_le_iff₀ (hd j)]
    have k := hlipX (θ j) (θ (j + 1)) (hge j) (by linarith [hd j])
    have e : -(α + 1) = -α - 1 := by ring
    rw [e] at k
    linarith
  · show ‖(algebraMap ℝ R (1 / (θ (j + 1) - θ j))) •
      (p208_g R c (θ (j + 1)) - p208_g R c (θ j))‖ ≤ 6 * A * (θ j) ^ (-α)
    rw [norm_smul, norm_algebraMap', Real.norm_eq_abs,
      abs_of_nonneg (one_div_nonneg.2 (hd j).le), one_div, inv_mul_le_iff₀ (hd j)]
    have k := hlipY (θ j) (θ (j + 1)) (hge j) (by linarith [hd j])
    linarith

theorem p208_lower {R X Y : Type*} [RCLike R] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace R X] [NormedSpace R Y] (i : Y →L[R] X) (θ : ℕ → ℝ) (hθ : StrictMono θ)
    (h0 : θ 0 = 1) (hT : Filter.Tendsto θ Filter.atTop Filter.atTop) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α < 1) (u : X) (S S' : ℝ) (hS0 : 0 ≤ S) (hS : S < S')
    (hK : ∀ t : ℝ, 0 < t → kFunctional i t u ≤ S * t ^ α) :
    6 * ((‖i‖ + 1) * S') ∈ admissibleBounds i θ α u := by
  have hR : 1 ≤ ‖i‖ + 1 := by linarith [norm_nonneg i]
  have hS'0 : 0 < S' := lt_of_le_of_lt hS0 hS
  have hRS : S' ≤ (‖i‖ + 1) * S' := by
    linarith [mul_nonneg (norm_nonneg i) hS'0.le]
  have hu : ‖u‖ ≤ (‖i‖ + 1) * S' := by
    have k1 : ‖u‖ ≤ kFunctional i (‖i‖ + 1) u := by
      refine le_ciInf fun v => ?_
      have e : u = (u - i v) + i v := by abel
      have k := norm_add_le (u - i v) (i v)
      rw [← e] at k
      have k' := i.le_opNorm v
      linarith [norm_nonneg v]
    have k2 := hK (‖i‖ + 1) (by linarith)
    have k3 : (‖i‖ + 1) ^ α ≤ ‖i‖ + 1 := by
      have := Real.rpow_le_rpow_of_exponent_le hR hα1.le
      rwa [Real.rpow_one] at this
    linarith [mul_le_mul_of_nonneg_left k3 hS0,
      mul_le_mul_of_nonneg_left hS.le (by linarith : (0:ℝ) ≤ ‖i‖ + 1)]
  have hb : ∀ m : ℕ, ∃ b : Y,
      ‖u - i b‖ + ((2:ℝ) ^ m)⁻¹ * ‖b‖ < S' * ((2:ℝ) ^ m) ^ (-α) := by
    intro m
    have hp : (0:ℝ) < 2 ^ m := by positivity
    have k := hK ((2:ℝ) ^ m)⁻¹ (inv_pos.2 hp)
    rw [Real.inv_rpow hp.le, ← Real.rpow_neg hp.le] at k
    have hP : 0 < ((2:ℝ) ^ m) ^ (-α) := Real.rpow_pos_of_pos hp _
    have k2 : kFunctional i ((2:ℝ) ^ m)⁻¹ u < S' * ((2:ℝ) ^ m) ^ (-α) :=
      lt_of_le_of_lt k (mul_lt_mul_of_pos_right hS hP)
    unfold kFunctional at k2
    exact exists_lt_of_ciInf_lt k2
  choose b hb using hb
  refine p208_lower_core i θ hθ h0 hT α hα0 hα1 u ((‖i‖ + 1) * S')
    (mul_nonneg (by linarith) hS'0.le) (fun m => if m = 0 then 0 else b m) (if_pos rfl)
    (fun m => ?_) (fun m => ?_)
  · have hp : (0:ℝ) < 2 ^ m := by positivity
    have hP : 0 < ((2:ℝ) ^ m) ^ (-α) := Real.rpow_pos_of_pos hp _
    by_cases hm : m = 0
    · subst hm
      simp only [if_pos, map_zero, sub_zero, pow_zero, Real.one_rpow, mul_one]
      exact hu
    · simp only [if_neg hm]
      have k := hb m
      have k1 : 0 ≤ ((2:ℝ) ^ m)⁻¹ * ‖b m‖ := mul_nonneg (inv_nonneg.2 hp.le) (norm_nonneg _)
      have k2 := mul_le_mul_of_nonneg_right hRS hP.le
      linarith
  · have hp : (0:ℝ) < 2 ^ m := by positivity
    have hP : 0 < ((2:ℝ) ^ m) ^ (-α) := Real.rpow_pos_of_pos hp _
    by_cases hm : m = 0
    · subst hm
      simp only [if_pos, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hS'0.le) hp.le) hP.le
    · simp only [if_neg hm]
      have k := hb m
      have k0 := norm_nonneg (u - i (b m))
      have k4 : ((2:ℝ) ^ m)⁻¹ * ‖b m‖ < S' * ((2:ℝ) ^ m) ^ (-α) := by linarith
      rw [inv_mul_lt_iff₀ hp] at k4
      have k2 := mul_le_mul_of_nonneg_right hRS (mul_nonneg hp.le hP.le)
      linarith

theorem p208_ae {R X Y : Type*} [RCLike R] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace R X] [NormedSpace R Y] (i : Y →L[R] X) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (u : X) (h : interpolationNorm i α u < ⊤) (t : ℝ) (ht : 0 < t) :
    kFunctional i t u ≤ (interpolationNorm i α u).toReal * t ^ α := by
  have hae : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))),
      ‖Real.rpow s (-α) * kFunctional i s u‖ₑ ≤ interpolationNorm i α u := by
    unfold interpolationNorm
    rw [MeasureTheory.eLpNorm_exponent_top]
    exact MeasureTheory.ae_le_eLpNormEssSup
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi] at hae
  have hnull : MeasureTheory.volume {s : ℝ | ¬ (s ∈ Set.Ioi (0:ℝ) →
      ‖Real.rpow s (-α) * kFunctional i s u‖ₑ ≤ interpolationNorm i α u)} = 0 :=
    MeasureTheory.ae_iff.1 hae
  have hS0 : 0 ≤ (interpolationNorm i α u).toReal := ENNReal.toReal_nonneg
  have hta : 0 < t ^ α := Real.rpow_pos_of_pos ht _
  have key : ∀ δ : ℝ, 0 < δ →
      kFunctional i t u ≤ (interpolationNorm i α u).toReal * t ^ α * (1 + δ) := by
    intro δ hδ
    have hex : ∃ s ∈ Set.Ioo t (t * (1 + δ)),
        ‖Real.rpow s (-α) * kFunctional i s u‖ₑ ≤ interpolationNorm i α u := by
      by_contra hcon0
      have hcon : ∀ s ∈ Set.Ioo t (t * (1 + δ)),
          interpolationNorm i α u < ‖Real.rpow s (-α) * kFunctional i s u‖ₑ :=
        fun s hs => not_le.1 fun hle => hcon0 ⟨s, hs, hle⟩
      have hsub : Set.Ioo t (t * (1 + δ)) ⊆ {s : ℝ | ¬ (s ∈ Set.Ioi (0:ℝ) →
          ‖Real.rpow s (-α) * kFunctional i s u‖ₑ ≤ interpolationNorm i α u)} := by
        intro s hs himp
        exact absurd (himp (lt_trans ht hs.1)) (not_le.2 (hcon s hs))
      have h1 := MeasureTheory.measure_mono_null hsub hnull
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
      linarith [mul_pos ht hδ]
    obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := hex
    have hs0 : 0 < s := lt_trans ht hs1
    have hKs := p208_K_nonneg i hs0.le u
    have hsa : 0 < s ^ α := Real.rpow_pos_of_pos hs0 _
    have e : Real.rpow s (-α) = (s ^ α)⁻¹ := Real.rpow_neg hs0.le α
    rw [e, Real.enorm_eq_ofReal (mul_nonneg (inv_nonneg.2 hsa.le) hKs),
      ENNReal.ofReal_le_iff_le_toReal h.ne, inv_mul_le_iff₀ hsa] at hs
    have k1 := p208_K_mono i ht.le hs1.le u
    have k2 : s ^ α ≤ (t * (1 + δ)) ^ α := Real.rpow_le_rpow hs0.le hs2.le hα0.le
    have k3 : (t * (1 + δ)) ^ α = t ^ α * (1 + δ) ^ α :=
      Real.mul_rpow ht.le (by linarith)
    have k4 : (1 + δ) ^ α ≤ 1 + δ := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ 1 + δ) hα1.le
      rwa [Real.rpow_one] at this
    rw [k3] at k2
    have k5 := le_trans k2 (mul_le_mul_of_nonneg_left k4 hta.le)
    have k6 := mul_le_mul_of_nonneg_right k5 hS0
    linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  have hST : 0 ≤ (interpolationNorm i α u).toReal * t ^ α := mul_nonneg hS0 hta.le
  have hden : 0 < (interpolationNorm i α u).toReal * t ^ α + 1 := by linarith
  have k := key (ε / ((interpolationNorm i α u).toReal * t ^ α + 1)) (div_pos hε hden)
  have k2 : (interpolationNorm i α u).toReal * t ^ α
      * (ε / ((interpolationNorm i α u).toReal * t ^ α + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hden]
    linarith [mul_pos hε hden]
  linarith

end Mo344266Corrected

open OMA.S_mo_344266 Mo344266Corrected OMA.S_mo_344266 in
theorem OMA.solution : type_of% @OMA.S_mo_344266.main := by
  intro 𝕜 E₀ E₁ _ _ _ _ _
  intro _ _ i _ θ hθ h0 ⟨B, hB⟩ hT α hα0 hα1
  obtain ⟨hge, hB1, hBj, hM0⟩ := p208_basic i θ hθ h0 B hB
  have hBpos : 0 < B := by linarith
  have hC : 0 < B ^ 4 / α + B ^ 2 / (1 - α) :=
    add_pos_of_pos_of_nonneg (div_pos (pow_pos hBpos 4) hα0)
      (div_nonneg (sq_nonneg B) (by linarith))
  have hfin : ∀ (u : E₀) (M : ℝ), M ∈ admissibleBounds i θ α u →
      interpolationNorm i α u ≤ ENNReal.ofReal ((B ^ 4 / α + B ^ 2 / (1 - α)) * M) := by
    intro u M hM
    unfold interpolationNorm
    rw [MeasureTheory.eLpNorm_exponent_top]
    apply MeasureTheory.eLpNormEssSup_le_of_ae_bound
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht' : (0:ℝ) < t := ht
    have hK := p208_upper i θ hθ h0 B hB hT α hα0 hα1 u M hM t ht'
    have hK0 := p208_K_nonneg i ht'.le u
    have hta : 0 < t ^ α := Real.rpow_pos_of_pos ht' α
    have e : Real.rpow t (-α) = (t ^ α)⁻¹ := Real.rpow_neg ht'.le α
    rw [e, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.2 hta.le) hK0),
      inv_mul_le_iff₀ hta]
    linarith
  have hlow : ∀ (u : E₀), interpolationNorm i α u < ⊤ → ∀ S' : ℝ,
      (interpolationNorm i α u).toReal < S' →
      6 * ((‖i‖ + 1) * S') ∈ admissibleBounds i θ α u := fun u hu S' hS' =>
    p208_lower i θ hθ h0 hT α hα0 hα1 u _ S' ENNReal.toReal_nonneg hS'
      (fun t ht => p208_ae i α hα0 hα1 u hu t ht)
  have hR : 0 < 6 * (‖i‖ + 1) := by linarith [norm_nonneg i]
  refine ⟨?_, 1 / (6 * (‖i‖ + 1)), B ^ 4 / α + B ^ 2 / (1 - α), one_div_pos.2 hR, hC,
    fun u hne => ?_⟩
  · ext u
    constructor
    · intro hu
      show (admissibleBounds i θ α u).Nonempty
      exact ⟨_, hlow u hu _ (lt_add_one _)⟩
    · intro hu
      obtain ⟨M, hM⟩ : (admissibleBounds i θ α u).Nonempty := hu
      show interpolationNorm i α u < ⊤
      exact lt_of_le_of_lt (hfin u M hM) ENNReal.ofReal_lt_top
  · obtain ⟨M0, hM0mem⟩ := hne
    have hu : interpolationNorm i α u < ⊤ :=
      lt_of_le_of_lt (hfin u M0 hM0mem) ENNReal.ofReal_lt_top
    have hbdd : BddBelow (admissibleBounds i θ α u) := ⟨0, fun M hM => hM0 α u M hM⟩
    constructor
    · rw [one_div, inv_mul_le_iff₀ hR]
      apply le_of_forall_pos_le_add
      intro ε hε
      have hmem := hlow u hu ((interpolationNorm i α u).toReal + ε / (6 * (‖i‖ + 1)))
        (by linarith [div_pos hε hR])
      have h1 := csInf_le hbdd hmem
      have e : 6 * ((‖i‖ + 1) * ((interpolationNorm i α u).toReal + ε / (6 * (‖i‖ + 1))))
          = 6 * (‖i‖ + 1) * (interpolationNorm i α u).toReal + ε := by
        field_simp
      rw [e] at h1
      exact h1
    · have h1 : (interpolationNorm i α u).toReal / (B ^ 4 / α + B ^ 2 / (1 - α))
          ≤ sInf (admissibleBounds i θ α u) := by
        apply le_csInf ⟨M0, hM0mem⟩
        intro M hM
        rw [div_le_iff₀ hC]
        have := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC.le (hM0 α u M hM)) (hfin u M hM)
        linarith
      rw [div_le_iff₀ hC] at h1
      have e : decompositionNorm i θ α u = sInf (admissibleBounds i θ α u) := rfl
      rw [e]
      linarith
